/-
The theorems over defect data hold over the data of the source.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.Proofs.GrayCategory
import Canon.Lemmas.DefectTQFT.SmoothBord.Proofs.ManifoldOrbifold
import Canon.Lemmas.DefectTQFT.SmoothBord.Proofs.SourceTheories
import Canon.Lemmas.DefectTQFT.SmoothBord.Proofs.SpannedData

/-!
# Defect data of complexes and of manifolds with smooth strata

The spheres of defect data are piecewise linear complexes.  In the source they are topological
manifolds with smooth strata, whose classes are finer for data of dimension eight, and perhaps from
dimension five on.  No theorem over defect data depends on this difference.

## Main result

* `DefectTQFT.ManifoldDefectData.comparison`
-/

open CategoryTheory

universe v w u

namespace DefectTQFT

/-- **The theorems over defect data hold over the source's own data**, whose spheres are topological
manifolds with smooth strata. They are those on Gray categories, on Reshetikhin–Turaev theories with
surface defects, on Turaev–Viro theories as orbifolds and on generalised orbifolds.
* Up to dimension four the data are the same: exactly one bijection keeps the labels and takes data
  to those whose spheres they triangulate.
* In dimensions up to three the theories are the same: some symmetric monoidal equivalence `G` takes
  each bordism of complexes to one of manifolds with smooth strata that it triangulates, and
  `Z ↦ G ⋙ Z` is an equivalence of the categories of symmetric monoidal functors.
* In dimension three, `T'_Z` is a linear Gray category and `T_Z` one with duals, for each theory `Z`
  on manifolds with smooth strata.
* In every dimension, the data spanned by an orbifold datum are the same: the spheres around its
  labels triangulate those of exactly one system of adjacency maps with which they are compatible.
* In every dimension, each theory `Z` on manifolds with smooth strata has a closed theory as its
  generalised orbifold, for all labels that are compatible with the adjacency maps and invariant
  under Pachner moves. Among the data are some with an exotic sphere around a point, if there is
  one (`DefectTQFT.ManifoldDefectData.exists_smoothSphere`). -/
theorem ManifoldDefectData.comparison :
    (∀ n ≤ 4, ∃! e : {D : DefectData.{u} n // Nonempty (D.Label (Fin.last n))} ≃
      ManifoldDefectData.{u} n, ∀ D, (e D).Label = D.1.Label ∧
        ∀ F, D.1.IsTriangulationOf F ↔ e D = ⟨D.1.Label, D.2, F⟩) ∧
    (∀ n ≤ 2, ∀ {D : DefectData.{u} (n + 1)} {F}, D.IsTriangulationOf F →
      ∃ (G : DefectObj D ⥤ DecoratedClosed F) (_ : G.Braided)
        (a : ∀ M, Triangulation M (G.obj M)), G.IsEquivalence ∧
        (∀ {M N : DefectObj D} (f : M ⟶ N), Triangulates (a M) (a N) f (G.map f)) ∧
        ∀ (𝒞 : Type w) [Category.{v} 𝒞] [MonoidalCategory 𝒞] [BraidedCategory 𝒞],
          (BraidedFunctor.precomp 𝒞 G).IsEquivalence) ∧
    (∀ {k : Type v} [Field k] {E : ManifoldDefectData.{u} 3}
      (Z : DecoratedClosed E.adjacency ⥤ ModuleCat.{v} k) [Z.Braided] (O : Set ℤˣ),
      (smoothTPrime O Z).IsLinearGrayCategory ∧ (smoothTZ Z).IsLinearGrayCategoryWithDuals) ∧
    (∀ {m : ℕ} {D : DefectData.{u} (m + 1)} {k : Type v} [Field k]
      {Z : DefectObj D ⥤ ModuleCat.{v} k} [Z.Braided] (A : OrbifoldDatum Z),
      ∃! F : (adjacencyLevel.{u} (m + 1)).Maps A.restrictedData.Label,
        A.restrictedLabels.toDualLabels.IsCompatible F ∧ A.restrictedData.IsTriangulationOf F) ∧
    ∀ {m : ℕ} {k : Type v} [Field k] {E : ManifoldDefectData.{u} (m + 1)}
      (Z : DecoratedClosed E.adjacency ⥤ ModuleCat.{v} k) [Z.Braided] {A : DualLabels E.Label}
      (hE : A.IsCompatible E.adjacency), DualLabels.IsInvariant hE.hasDualModels Z →
        ∃ (T : BordismB.TQFT m (ModuleCat.{v} k))
          (ι : ∀ {X : BordismB.ClosedOrientedManifold m} (s : SmoothedTriangulation X),
            T.obj X ⟶ Z.obj (s.dual hE.hasDualModels)),
          hE.hasDualModels.IsOrbifoldTheory Z T ι :=
  ⟨fun _ h => existsUnique_equiv_manifoldDefectData h,
    fun _ h => fun {_ _} hF => hF.isEquivalence_precomp (Nat.succ_le_succ h),
    fun Z _ O => DecoratedClosed.isLinearGrayCategory Z O,
    fun A => A.existsUnique_isTriangulationOf,
    fun Z _ _ hE hZ => exists_orbifoldTheory Z hE hZ⟩

end DefectTQFT
