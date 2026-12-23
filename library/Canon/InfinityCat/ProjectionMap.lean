import Canon.InfinityCat.Adjunction
import Canon.InfinityCat.SymmetricMonoidalFunctor
import Canon.Lemmas.InfinityCat.TwoCells
import Canon.Lemmas.InfinityCat.UnderlyingMap

/-!
# Projection maps

For a symmetric monoidal functor `f` whose functor `F` of underlying infinity-categories has a
right adjoint `G`, the projection map at objects `M` of the target and `N` of the source goes
from `G M ⊗ N` to `G (M ⊗ F N)`.

## Main definitions

* `InfinityCat.SymmetricMonoidalInfinityCategory.underlyingQCat`: the underlying
  infinity-category as a quasicategory.
* `InfinityCat.SymmetricMonoidalInfinityCategory.IsTensorTriple`: edges that exhibit an object
  as the tensor product of two others.
* `InfinityCat.SymmetricMonoidalInfinityCategory.IsProjectionMap`: an edge is the projection map
  at two objects.
* `InfinityCat.SymmetricMonoidalInfinityCategory.SatisfiesProjectionFormula`: all projection maps
  of an adjunction exist and are equivalences.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

namespace SymmetricMonoidalInfinityCategory

/-- The underlying infinity-category of a symmetric monoidal infinity-category, as a
quasicategory. -/
noncomputable abbrev underlyingQCat (C : SymmetricMonoidalInfinityCategory.{u}) : SSet.QCat.{u} :=
  ⟨(underlying C.proj : SSet.{u}),
    @quasicategory_fibre _ _ C.proj C.isSymmetricMonoidal.isCoCartesianFibration.1 _⟩

/-- The functor of underlying infinity-categories of a symmetric monoidal functor. -/
noncomputable abbrev underlyingFunctor {C D : SymmetricMonoidalInfinityCategory.{u}}
    {f : C.total ⟶ D.total} (hf : IsSymmetricMonoidalFunctor C D f) :
    underlyingQCat C ⟶ underlyingQCat D :=
  ObjectProperty.homMk (underlyingMap f hf.1)

/-- The edges `r₀`, `r₁` and `t` out of `x` exhibit `w` as the tensor product of `a` and `b`:
they are coCartesian over the maps from `{*, 1, 2}` to `{*, 1}` that keep the point `1`, that
keep the point `2`, and that send both points to `1`. -/
def IsTensorTriple (C : SymmetricMonoidalInfinityCategory.{u}) {x a b w : C.total _⦋0⦌}
    (r₀ : Edge x a) (r₁ : Edge x b) (t : Edge x w) : Prop :=
  (C.proj.app _ r₀.edge = (NFin.rho 2 0).edge ∧ IsCoCartesianEdge C.proj r₀.edge) ∧
    (C.proj.app _ r₁.edge = (NFin.rho 2 1).edge ∧ IsCoCartesianEdge C.proj r₁.edge) ∧
    (C.proj.app _ t.edge = (NFin.fold 2).edge ∧ IsCoCartesianEdge C.proj t.edge)

/-- Let `f` be a symmetric monoidal functor from `C` to `D` whose functor `F` of underlying
infinity-categories is left adjoint to `G`, and let `M` be an object of `D` and `N` one of `C`.
An edge `d` from `P` to `G Q` is the *projection map* at `M` and `N` if `P` is exhibited as
`G M ⊗ N` and `Q` as `M ⊗ F N`, and `d` corresponds under the adjunction to the composite
`F (G M ⊗ N) ≅ F (G M) ⊗ F N → M ⊗ F N` given by the counit at `M`.  In the total spaces: an
edge `v` from the image of the pair `(G M, N)` to the pair `(M, F N)` lies over the identity and
has as components the counit at `M` and the identity of `F N`; the composite `e` of `F d` and
the counit at `Q` satisfies that the image of the tensor edge followed by `e` is homotopic to
`v` followed by the tensor edge.

See more: ben-zvi-francis-nadler-integral-transforms p.20
Convention: tensor products are determined up to equivalence only, so the map is given as a condition on an edge between any choices of the two tensor products; its homotopy class is determined by these choices. -/
def IsProjectionMap {C D : SymmetricMonoidalInfinityCategory.{u}} {f : C.total ⟶ D.total}
    (hf : IsSymmetricMonoidalFunctor C D f) {G : underlyingQCat D ⟶ underlyingQCat C}
    (adj : Adjunction (underlyingFunctor hf) G) (M : (underlyingQCat D).obj _⦋0⦌)
    (N : (underlyingQCat C).obj _⦋0⦌) {P : (underlyingQCat C).obj _⦋0⦌}
    {Q : (underlyingQCat D).obj _⦋0⦌} (d : Edge P (G.hom.app _ Q)) : Prop :=
  let ε := fun X => TwoCells.componentEdge (f := G ≫ underlyingFunctor hf) (g := 𝟙 _) adj.counit
    adj.ι₀_counit adj.ι₁_counit X
  ∃ (x : C.total _⦋0⦌) (r₀ : Edge x (G.hom.app _ M).1) (r₁ : Edge x N.1) (t : Edge x P.1)
    (y : D.total _⦋0⦌) (s₀ : Edge y M.1) (s₁ : Edge y (f.app _ N.1)) (t' : Edge y Q.1)
    (v : Edge (f.app _ x) y) (c : Edge (f.app _ x) M.1)
    (e : Edge (f.app _ P.1) Q.1) (m : Edge (f.app _ x) Q.1),
    C.IsTensorTriple r₀ r₁ t ∧ D.IsTensorTriple s₀ s₁ t' ∧
      D.proj.app _ v.edge = (Edge.id (NFin.pt 2)).edge ∧
      Nonempty (Edge.CompStruct (r₀.map f) ((ε M).map (underlying D.proj).ι) c) ∧
      Nonempty (Edge.CompStruct v s₀ c) ∧
      Nonempty (Edge.CompStruct v s₁ (r₁.map f)) ∧
      Nonempty (Edge.CompStruct ((d.map (underlying C.proj).ι).map f)
        ((ε Q).map (underlying D.proj).ι) e) ∧
      Nonempty (Edge.CompStruct (t.map f) e m) ∧
      Nonempty (Edge.CompStruct v t' m)

/-- A symmetric monoidal functor `f` with an adjunction `adj` between its functor `F` of
underlying infinity-categories and `G` *satisfies the projection formula* if at all objects `M`
and `N` a projection map `G M ⊗ N → G (M ⊗ F N)` exists and every projection map is an
equivalence.

See more: ben-zvi-francis-nadler-integral-transforms p.20
Convention: the formula is stated for an abstract symmetric monoidal functor with a chosen right adjoint, the source's case being pullback and pushforward of quasi-coherent sheaves. -/
def SatisfiesProjectionFormula {C D : SymmetricMonoidalInfinityCategory.{u}}
    {f : C.total ⟶ D.total} (hf : IsSymmetricMonoidalFunctor C D f)
    {G : underlyingQCat D ⟶ underlyingQCat C} (adj : Adjunction (underlyingFunctor hf) G) : Prop :=
  ∀ (M : (underlyingQCat D).obj _⦋0⦌) (N : (underlyingQCat C).obj _⦋0⦌),
    (∃ (P : (underlyingQCat C).obj _⦋0⦌) (Q : (underlyingQCat D).obj _⦋0⦌)
      (d : Edge P (G.hom.app _ Q)), IsProjectionMap hf adj M N d) ∧
      ∀ (P : (underlyingQCat C).obj _⦋0⦌) (Q : (underlyingQCat D).obj _⦋0⦌)
        (d : Edge P (G.hom.app _ Q)), IsProjectionMap hf adj M N d → IsInvertibleEdge d

end SymmetricMonoidalInfinityCategory

end InfinityCat
