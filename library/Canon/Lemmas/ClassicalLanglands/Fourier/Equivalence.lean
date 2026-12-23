import Canon.Lemmas.ClassicalLanglands.Fourier.InducedDModule
import Canon.Lemmas.ClassicalLanglands.Fourier.InducedSquare
import Canon.Lemmas.ClassicalLanglands.Fourier.Reduction
import Canon.Lemmas.SatakeTheory.RankOne.Algebra.Homology.DerivedCategory.QuasiIsoSquare
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape

/-!
# The Fourier transform of D-modules on an abelian variety as an equivalence

Let `C` be a connection on `P` along `Z ⟶ A` linear over `Z ⟶ S`, `π : S ⟶ B` flat and affine,
`T` a functor of complexes computing the transform of `C` and `M₀` a functor from complexes of
quasi-coherent modules on `A` to those on `B`, compared through a natural map `e`. If `M₀` induces
an equivalence and `e` and its mate are quasi-isomorphisms at induced complexes, the derived
transform of `C` is an equivalence of derived infinity-categories, and it sends the module induced
from `M` to the inverse image of the value of `M₀` at `M`.

## Main results

* `ClassicalLanglands.exists_fourierEquivalence`
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

noncomputable section

universe w₁ w₂ w₃ w₄ w₅ u

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry Simplicial Opposite SSet
open SatakeTheory.RankOne (IsQuasiIsoSquare)

namespace ClassicalLanglands

-- These keep the instance paths of the lemmas used, which the kernel would compare by unfolding.
attribute [local instance high] SemilatticeInf.toPartialOrder Lattice.toSemilatticeInf
  instLatticeInt TopologicalSpace.Opens.instPartialOrder instHasWeakSheafifyOfHasSheafify

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {A B Z S : Over (Spec (CommRingCat.of k))} [GrpObj A] [IsAbelianVariety A] [Smooth A.hom]
  {p : Z ⟶ A} {q : Z ⟶ S} {P : Z.left.Modules}
  {π : S ⟶ B} [IsAffineHom π.left] [Flat π.left]
  [HasDerivedCategory.{w₁} (Scheme.Modules.qcProp A.left).FullSubcategory]
  [HasDerivedCategory.{w₂} (DModule A)]
  [HasDerivedCategory.{w₃} (Scheme.Modules.qcProp B.left).FullSubcategory]
  [HasDerivedCategory.{w₄} (Scheme.Modules.qcProp S.left).FullSubcategory]
  [HasDerivedCategory.{w₅} S.left.Modules]
  [IsGrothendieckAbelian.{u} (Scheme.Modules.qcProp S.left).FullSubcategory]
  [CompactSpace S.left] [S.left.IsSeparated]

/-- **The transform with kernel `P` is an equivalence**, and sends the module induced from `M` to
the inverse image of the transform of `M` with kernel `Pd`. -/
theorem exists_fourierEquivalence (C : ConnectionAlong p q P) (n : ℕ)
    [SmoothOfRelativeDimension n A.hom] [Flat p.left] (hP : P.IsInvertible)
    {T : CochainComplex (DModule A) ℤ ⥤
      CochainComplex (Scheme.Modules.qcProp S.left).FullSubcategory ℤ}
    [T.CommShift ℤ] [CochainComplex.MapsQuasiIsos T] [CochainComplex.MapsConeTriangles T]
    [T.PreservesMonomorphisms] [T.IsLeftAdjoint]
    {M₀ : CochainComplex (Scheme.Modules.qcProp A.left).FullSubcategory ℤ ⥤
      CochainComplex (Scheme.Modules.qcProp B.left).FullSubcategory ℤ}
    [CochainComplex.MapsQuasiIsos M₀] [(CochainComplex.descend M₀).IsEquivalence]
    {e : (forgetQuasicoherent A).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ M₀ ⟶
      T ⋙ (Scheme.Modules.qcPushforward π.left).mapHomologicalComplex (ComplexShape.up ℤ)}
    (he : IsQuasiIsoSquare (induceQuasicoherentAdjunction A)
      (Scheme.Modules.qcPullbackPushforwardAdjunction π.left) e)
    (hπ : ObjectProperty.TriangulatedGenerates
      (Scheme.Modules.qcPullback π.left).mapDerivedCategory.essImage)
    (hq : ∀ ⦃M N : CochainComplex (DModule A) ℤ⦄ (f : M ⟶ N),
      QuasiIso (((isQuasicoherentDModule A).ι.mapHomologicalComplex (ComplexShape.up ℤ)).map f) →
        QuasiIso ((C.totalDeRham n).map f))
    (hcomp : ∀ (R : CochainComplex (SheafOfModules.{u} (pulledBackSheaf q.left)) ℤ ⥤
        CochainComplex (SheafOfModules.{u} (pulledBackSheaf q.left)) ℤ) (η : 𝟭 _ ⟶ R),
      (∀ K, QuasiIso (η.app K) ∧ (R.obj K).IsKInjective) →
      ∃ (G : CochainComplex (DModule A) ℤ ⥤ CochainComplex S.left.Modules ℤ)
        (a : C.totalDeRham n ⋙ R ⋙
          (relativePushforward q.left).mapHomologicalComplex (ComplexShape.up ℤ) ⟶ G)
        (b : T ⋙
          (Scheme.Modules.qcProp S.left).ι.mapHomologicalComplex (ComplexShape.up ℤ) ⟶ G),
        ∀ K, QuasiIso (a.app K) ∧ QuasiIso (b.app K)) :
    ∃ (D Dq D' : SSet.{u + 1}) (L : nerve (CochainComplex (DModule A) ℤ) ⟶ D)
      (Lq : nerve (CochainComplex (ObjectProperty.FullSubcategory
        fun G : S.left.Modules => G.IsQuasicoherent) ℤ) ⟶ Dq)
      (L' : nerve (CochainComplex S.left.Modules ℤ) ⟶ D') (incl : Dq ⟶ D') (Φ : D ⟶ Dq),
      IsDerivedCategoryOfDModules A L ∧ IsDerivedCategoryOfQuasicoherent S.left Lq L' incl ∧
        C.IsDerivedTransform n L L' (Φ ≫ incl) ∧ InfinityCat.IsEquivalence Φ ∧
        ∀ (M : (Scheme.Modules.qcProp A.left).FullSubcategory)
          (J : CochainComplex S.left.Modules ℤ),
          (DerivedCategory.Q.obj (((Scheme.Modules.qcPullback π.left ⋙
              (Scheme.Modules.qcProp S.left).ι).mapHomologicalComplex (ComplexShape.up ℤ)).obj
            (M₀.obj
              ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M))) ≅
            DerivedCategory.Q.obj J) →
          ∃ N : DModule A, IsInducedDModule M.obj N ∧
            ∃ x : SSet.Edge ((Φ ≫ incl).app _ (L.app _ (nerveEquiv.symm
                ((HomologicalComplex.single (DModule A) (ComplexShape.up ℤ) 0).obj N))))
              (L'.app _ (nerveEquiv.symm J)), InfinityCat.IsInvertibleEdge x := by
  have : (CochainComplex.descend T).IsEquivalence := by
    first
      | exact isEquivalence_descend_of_induced he hπ
      | exact isEquivalence_descend_of_induced e he.mate he.app hπ
  obtain ⟨D, Dq, D', L, Lq, L', incl, Φ, hL, hLq, hT, hΦ, hedge⟩ :=
    C.exists_derivedTransform_equivalence n hP T hq hcomp
  have : (Scheme.Modules.qcProp S.left).ι.PreservesHomology := by
    have := (Scheme.Modules.qcProp S.left).preservesKernels_ι
    have := (Scheme.Modules.qcProp S.left).preservesCokernels_ι
    have := Functor.preservesFiniteLimits_of_preservesKernels (Scheme.Modules.qcProp S.left).ι
    have := Functor.preservesFiniteColimits_of_preservesCokernels (Scheme.Modules.qcProp S.left).ι
    exact inferInstance
  exact ⟨D, Dq, D', L, Lq, L', incl, Φ, hL, hLq, hT, hΦ, fun M J ψ =>
    ⟨_, isInducedDModule_induceQuasicoherent A M, hedge _ J
      ((he.nonempty_iso_single (Scheme.Modules.qcProp S.left).ι M).some ≪≫ ψ)⟩⟩

end ClassicalLanglands

end
