/-
Excision for factorization homology of surfaces.
-/
import Canon.FactorizationHomology.IntervalAlgebra
import Canon.FactorizationHomology.SurfaceExcision
import Canon.FactorizationHomology.SurfaceFinitary
import Canon.FactorizationHomology.SurfaceHomologyFunctor
import Canon.FactorizationHomology.SurfacePreimage
import Canon.InfinityCat.EquivalentOver
import Canon.InfinityCat.TensorColimits

/-!
# Factorization homology of surfaces: excision

* `FactorizationHomology.surface_factorizationHomology_excision`: for a cocomplete symmetric
  monoidal ∞-category whose tensor product preserves small colimits in each variable and an
  `E₂`-algebra `A` in it (a framed `E₂`-algebra for oriented surfaces), factorization homology
  with coefficients in `A` exists; it restricts to `A` on the disks and takes the embeddings of
  the plane in contractible surfaces to equivalences, it gives the products `Y × ℝ` well
  defined `E₁`-algebras, and it satisfies excision for collar-gluings; and a symmetric monoidal
  functor on surfaces with these three properties is equivalent to it on the finitary surfaces.
-/

universe u

open CategoryTheory SSet Simplicial InfinityCat

namespace FactorizationHomology

/-- **Excision for factorization homology of surfaces** (Theorem 2.5).  Let the surfaces be
framed (`s` is `true`) or oriented (`s` is `false`), let `q : V ⟶ N(Fin_*)` be a symmetric
monoidal ∞-category that is compatible with `K`-indexed colimits for every small `K` (its
underlying ∞-category has these colimits and the tensor products preserve them separately in
each variable), and let `A` be an algebra over the disks `ℝ²` with their standard framing (an
`E₂`-algebra, for framed surfaces) or orientation (a framed `E₂`-algebra, for oriented
surfaces).

Factorization homology `M ↦ ∫_M A` exists: there is a functor `F` from surfaces to `V` that is a
factorization homology functor with coefficients in `A`. The source extends, from the disks with
corners, the algebra that takes the half-plane and the quadrant to `A` as well; that algebra is the
left Kan extension of `A` from the disks `ℝ²`, and left Kan extensions compose, so the functor is
the same. Every such `F` has the three properties below, and it is determined by them on the
finitary surfaces: a symmetric monoidal functor from surfaces to `V` that has the three properties
is equivalent to `F` on the finitary surfaces. The three properties of a functor `G`, together the
predicate `P`, are:

1. the restriction of `G` to the disks is equivalent to `A`, and for every contractible
   surface `U` there is an embedding of the plane in `U`, an edge from the plane to `U` over
   the identity of `⟨1⟩`, and every such embedding `e` is taken by `G` to an equivalence: the
   arrow `G(e)` is equivalent to the identity arrow of `G(U)`; so the value on `U` is
   equivalent to the value on the plane, which is that of `A`;
2. for every surface `M`, every manifold with corners `Y` of dimension one and every
   homeomorphism `h` from `M` onto `Y × ℝ`, the values of `G` on the open subsets
   `h ⁻¹' (Y × I)`, for `I` a finite disjoint union of open intervals, and the maps that `G`
   assigns to their inclusions, are an `E₁`-algebra, with underlying object the value on `M`;
   a second such homeomorphism `h'` gives an equivalent `E₁`-algebra: for oriented surfaces
   always (also when `h'` is `h` with the coordinate in `ℝ` reversed: the algebra is then
   equivalent to its opposite), and for framed surfaces if, on every component of `M` that is
   not contractible, an open annulus, the coordinates in `ℝ` of `h` and of `h'` tend to `+∞`
   at the same end (the coordinate of `h` is bounded above on the part of the component where
   that of `h'` is not positive);
3. for every collar-gluing `f` of a surface `M` and every trivialisation `g` of its collar, a
   homeomorphism onto `Y × ℝ`, the values of `G` on the open subsets `f ⁻¹' I` of `M`, for `I`
   a disc-like open subset of `[-1, 1]`, are a left module `G (f ⁻¹' [-1, 1))` and a right
   module `G (f ⁻¹' (-1, 1])` over the `E₁`-algebra that `g` gives the collar by 2, and the
   cocone of the maps `G (f ⁻¹' I) ⟶ G M` exhibits `G M` as the relative tensor product of the
   right module and the left module over it: on the `I` that contain both end points it is the
   colimit cocone of the two-sided bar construction, pulled back along the count of gaps; the
   leg at the empty set is the map from the unit object, so that this is an equivalence of
   pointed objects.

In the notation of Definition 2.4 of the source, `X₊ = f ⁻¹' [-1, 1)` carries the left
module and `X₋ = f ⁻¹' (-1, 1]` the right module.  The equivalences of functors are natural
equivalences over the nerve of pointed finite sets.  Smallness of `K` is relative to the
universe of the surfaces.

The properties hold on all surfaces, and three points are made precise; without them the wider claim,
as we formalise it, fails.  In 1 the equivalence with `A` on the disks is an equivalence of algebras:
an equivalence of the values alone does not determine the functor, since over a field the
factorization homology of the polynomial algebra in two variables has the three properties
for the polynomial algebra in one variable when the values on the disks are only compared as
vector spaces.  The functor is determined by the three properties on the finitary surfaces,
those of Ayala and Francis, on whose work the theorem rests, and not beyond them: over a
field `k` of characteristic zero, the functor `M ↦ Sym ((∏_ℕ C_*(M; k)) / (⨁_ℕ C_*(M; k)))` to
chain complexes with their tensor product has the three properties on all surfaces, and on a
disjoint union of countably many planes it is not the factorization homology of its
restriction to the disks.  In 2, for framed surfaces, the condition on the ends cannot be
dropped: on the annulus `ℂ ∖ {0}` with the framing of the plane, reversing the coordinate in
`ℝ` replaces the `E₁`-algebra by its opposite, and for the free braided monoidal category on
an object `x` and an endomorphism of `x ⊗ x`, an `E₂`-algebra in categories with their
cartesian product, the two are not equivalent.  The condition loses no case: where a framed
automorphism `ψ` of `M` exchanges the two ends of an annulus, as one does for the product
framing, `h' ∘ ψ` satisfies the condition, and `G` applied to `ψ` identifies the algebra of
`h' ∘ ψ` with that of `h'`.

Catalogue: qt-thm-excision-property-of-factorization-homology
First proved or stated (we believe): Ayala, Francis (2015), Factorization homology of topological manifolds; Ayala, Francis, Tanaka (2017), Factorization homology of stratified spaces.
See more: bzbj-integrating-quantum-groups p.16
Convention: `s`: `true` framed. X₊, the part f < 1, is the left module (Definition 2.4). In 1 the equivalences are induced by embeddings of the plane. Else a claim fails as we read it: on the disks the equivalence is one of algebras; uniqueness is on finitary surfaces; in 2, if framed, h and h' tend to +∞ at the same end. -/
theorem surface_factorizationHomology_excision (s : Bool)
    {V : SSet.{u + 1}} (q : V ⟶ NFin.{u + 1}) [IsSymmetricMonoidal q]
    (hV : ∀ K : SSet.{u + 1}, (∀ m, Small.{u} (K.obj m)) →
      IsCompatibleWithColimitsOfShape K (𝟙 _) q)
    (A : (Disk2Op.{u} s false : SSet.{u + 1}) ⟶ V) (hA : IsDiskAlgebra s false q A) :
    let P : ((Mfld2Op.{u} s).1 ⟶ V) → Prop := fun G =>
      (AreNaturallyEquivalentOver q ((Disk2Op.{u} s false).ι ≫ G) A ∧
          ∀ U : Surface.{u} s, ContractibleSpace U →
            (∃ e : SSet.Edge (Mfld2Op.pt (Surface.plane s)) (Mfld2Op.pt U),
              yonedaEquiv.symm e.edge ≫ (Mfld2Op s).2 =
                SSet.const (Mfld2Op.pt U) ≫ (Mfld2Op s).2) ∧
            ∀ e : SSet.Edge (Mfld2Op.pt (Surface.plane s)) (Mfld2Op.pt U),
              yonedaEquiv.symm e.edge ≫ (Mfld2Op s).2 =
                  SSet.const (Mfld2Op.pt U) ≫ (Mfld2Op s).2 →
                AreNaturallyEquivalentOver q (yonedaEquiv.symm e.edge ≫ G)
                  (SSet.const (Mfld2Op.pt U) ≫ G)) ∧
        (∀ (M : Surface.{u} s) (Y : Type u) [TopologicalSpace Y],
          IsManifoldWithCorners 1 Y → ∀ h : M ≃ₜ Y × ℝ,
            IsE1Algebra q
                ((Mfld2Op.preimage M Set.univ (ContinuousMap.snd.comp (h : C(M, Y × ℝ)))
                  (fun _ => Set.mem_univ _)).1.1 ≫ G) ∧
              ∀ h' : M ≃ₜ Y × ℝ,
                (s = false ∨ ∀ x₀ : M, ContractibleSpace (connectedComponent x₀) ∨
                    ∃ t : ℝ, ∀ x ∈ connectedComponent x₀, (h' x).2 ≤ 0 → (h x).2 ≤ t) →
                AreNaturallyEquivalentOver q
                  ((Mfld2Op.preimage M Set.univ (ContinuousMap.snd.comp (h : C(M, Y × ℝ)))
                    (fun _ => Set.mem_univ _)).1.1 ≫ G)
                  ((Mfld2Op.preimage M Set.univ (ContinuousMap.snd.comp (h' : C(M, Y × ℝ)))
                    (fun _ => Set.mem_univ _)).1.1 ≫ G)) ∧
        ∀ (M : Surface.{u} s) (f : C(M, ℝ)) (hf : M.IsCollarGluing f) (Y : Type u)
          [TopologicalSpace Y] (g : M.collar hf ≃ₜ Y × ℝ), M.IsCollarTrivialization f g →
          IsModulePair q
            ((Mfld2Op.preimage (M.collar hf) Set.univ
              (ContinuousMap.snd.comp (g : C(M.collar hf, Y × ℝ)))
              (fun _ => Set.mem_univ _)).1.1 ≫ G)
            ((Mfld2Op.preimage M (Set.Icc (-1) 1) f hf.1).1.1 ≫ G) ∧
          IsRelativeTensorProduct q
            ((Mfld2Op.preimage (M.collar hf) Set.univ
              (ContinuousMap.snd.comp (g : C(M.collar hf, Y × ℝ)))
              (fun _ => Set.mem_univ _)).1.1 ≫ G)
            ((Mfld2Op.preimage M (Set.Icc (-1) 1) f hf.1).1.1 ≫ G)
            ((Mfld2Op.preimage M (Set.Icc (-1) 1) f hf.1).2.1 ≫ G)
    (∃ F : (Mfld2Op.{u} s).1 ⟶ V,
        IsSurfaceFactorizationHomologyFunctor.{u, u} s false q A F) ∧
      ∀ F : (Mfld2Op.{u} s).1 ⟶ V,
        IsSurfaceFactorizationHomologyFunctor.{u, u} s false q A F →
        P F ∧ ∀ G : (Mfld2Op.{u} s).1 ⟶ V, IsSymMonFunctor (Mfld2Op s).2 q G → P G →
          AreNaturallyEquivalentOver q ((Mfld2Op.finitary.{u} s).ι ≫ G)
            ((Mfld2Op.finitary.{u} s).ι ≫ F) :=
  sorry

end FactorizationHomology
