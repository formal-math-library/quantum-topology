import Canon.InfinityCat.ProjectionMap

/-!
# Projection maps of left adjoints

Let `f : C → D` be a symmetric monoidal functor and suppose that its functor `R` of underlying
infinity-categories has a left adjoint `L`.  Then there is a natural map
`L (M ⊗ R N) → L M ⊗ N`.  For pullback along a map of spaces with a pushforward `f_!` left adjoint
to it this is the map of the projection formula `f_! (M ⊗ f^* N) ≃ f_! M ⊗ N`.

## Main definition

* `InfinityCat.SymmetricMonoidalInfinityCategory.IsLeftProjectionMap`: an edge is this map at two
  objects.
* `InfinityCat.SymmetricMonoidalInfinityCategory.SatisfiesLeftProjectionFormula`: all these maps
  exist and are equivalences.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

namespace SymmetricMonoidalInfinityCategory

/-- The symmetric monoidal functor `f` from `C` to `D` has on underlying infinity-categories the
functor `R`, with left adjoint `L`.  An edge `d` from `L P` to `Q` is the *left projection map* at
`M` in `D` and `N` in `C` if `P` is a tensor product `M ⊗ R N`, `Q` is a tensor product
`L M ⊗ N`, and `d` is adjoint to the map `M ⊗ R N → R (L M) ⊗ R N ≅ R (L M ⊗ N)` that the unit
at `M` gives.

In the total spaces this reads: some edge `v` from the pair `(M, R N)` to the image of the pair
`(L M, N)` lies over the identity and has the unit at `M` and the identity of `R N` as components,
and the edge of `P`, followed by the composite `e` of the unit at `P` with the image of `d`, is
homotopic to `v` followed by the image of the edge of `Q`.

See more: standard notion (projection formula; Hoyois–Scherotzke–Sibilla; Gaitsgory, Contractibility, 1.5)
Convention: tensor products being determined up to equivalence, this is a condition on an edge between any choices of the two products; with these choices fixed it determines the edge up to homotopy. -/
def IsLeftProjectionMap {C D : SymmetricMonoidalInfinityCategory.{u}} {f : C.total ⟶ D.total}
    (hf : IsSymmetricMonoidalFunctor C D f) {L : underlyingQCat D ⟶ underlyingQCat C}
    (adj : Adjunction L (underlyingFunctor hf)) (M : (underlyingQCat D).obj _⦋0⦌)
    (N : (underlyingQCat C).obj _⦋0⦌) {P : (underlyingQCat D).obj _⦋0⦌}
    {Q : (underlyingQCat C).obj _⦋0⦌} (d : Edge (L.hom.app _ P) Q) : Prop :=
  let η := fun X => TwoCells.componentEdge (f := 𝟙 _) (g := L ≫ underlyingFunctor hf) adj.unit
    adj.ι₀_unit adj.ι₁_unit X
  ∃ (y : D.total _⦋0⦌) (s₀ : Edge y M.1) (s₁ : Edge y (f.app _ N.1)) (t' : Edge y P.1)
    (x : C.total _⦋0⦌) (r₀ : Edge x (L.hom.app _ M).1) (r₁ : Edge x N.1) (t : Edge x Q.1)
    (v : Edge y (f.app _ x)) (c : Edge y (f.app _ (L.hom.app _ M).1))
    (e : Edge P.1 (f.app _ Q.1)) (m : Edge y (f.app _ Q.1)),
    D.IsTensorTriple s₀ s₁ t' ∧ C.IsTensorTriple r₀ r₁ t ∧
      D.proj.app _ v.edge = (Edge.id (NFin.pt 2)).edge ∧
      Nonempty (Edge.CompStruct s₀ ((η M).map (underlying D.proj).ι) c) ∧
      Nonempty (Edge.CompStruct v (r₀.map f) c) ∧
      Nonempty (Edge.CompStruct v (r₁.map f) s₁) ∧
      Nonempty (Edge.CompStruct ((η P).map (underlying D.proj).ι)
        ((d.map (underlying C.proj).ι).map f) e) ∧
      Nonempty (Edge.CompStruct t' e m) ∧
      Nonempty (Edge.CompStruct v (t.map f) m)

/-- A symmetric monoidal functor `f` with a left adjoint `L` of its functor `R` of underlying
infinity-categories *satisfies the left projection formula* if at all objects `M` and `N` a left
projection map `L (M ⊗ R N) → L M ⊗ N` exists and all of them are equivalences.

See more: standard notion (projection formula; Gaitsgory, Contractibility, 1.5) -/
def SatisfiesLeftProjectionFormula {C D : SymmetricMonoidalInfinityCategory.{u}}
    {f : C.total ⟶ D.total} (hf : IsSymmetricMonoidalFunctor C D f)
    {L : underlyingQCat D ⟶ underlyingQCat C} (adj : Adjunction L (underlyingFunctor hf)) : Prop :=
  ∀ (M : (underlyingQCat D).obj _⦋0⦌) (N : (underlyingQCat C).obj _⦋0⦌),
    (∃ (P : (underlyingQCat D).obj _⦋0⦌) (Q : (underlyingQCat C).obj _⦋0⦌)
      (d : Edge (L.hom.app _ P) Q), IsLeftProjectionMap hf adj M N d) ∧
      ∀ (P : (underlyingQCat D).obj _⦋0⦌) (Q : (underlyingQCat C).obj _⦋0⦌)
        (d : Edge (L.hom.app _ P) Q), IsLeftProjectionMap hf adj M N d → IsInvertibleEdge d

end SymmetricMonoidalInfinityCategory

end InfinityCat
