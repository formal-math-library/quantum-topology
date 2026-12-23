/-
Tests for the functor ∞-category `SSet.Fun`.
-/
import Canon.AlgebraicTopology.Quasicategory.FunctorCategory
import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex

/-!
# Tests for `SSet.Fun`

The functor ∞-category is a quasi-category when its target is one; its vertices are the maps of
simplicial sets, and composition with a map of targets acts on them by composition; maps into it
are the maps out of a product; functors from the point are the objects of the target; there is
exactly one functor from the empty simplicial set, and none from a non-empty simplicial set to
the empty one.
-/

namespace SSet.FunSanity

universe u

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Limits Opposite

/-- The bijection between the maps `X ⟶ C` and the vertices of `Fun X C`: a map `f` goes to the
vertex that the map `𝟙_ ⟶ Fun X C` corresponding to `X ⊗ 𝟙_ ≅ X ⟶ C` picks out. -/
noncomputable def vertexEquiv (X C : SSet.{u}) : (X ⟶ C) ≃ (Fun X C) _⦋0⦌ :=
  ((Iso.homCongr (ρ_ X).symm (Iso.refl C)).trans
    ((ihom.adjunction X).homEquiv (𝟙_ SSet.{u}) C)).trans (unitHomEquiv (Fun X C))

/-- The functor ∞-category into a quasi-category is a quasi-category, for every simplicial set
`X`. -/
theorem quasicategory_fun (X C : SSet.{u}) [Quasicategory C] : Quasicategory (Fun X C) :=
  inferInstance

/-- Maps `K ⟶ Fun X C` correspond to maps `X ⊗ K ⟶ C`: uncurrying, which composes `X ◁ g` with
the evaluation map, is a bijection. -/
theorem bijective_uncurry (X K C : SSet.{u}) :
    Function.Bijective fun g : K ⟶ Fun X C => (uncurry g : X ⊗ K ⟶ C) :=
  ((ihom.adjunction X).homEquiv K C).symm.bijective

/-- The `n`-simplices of `Fun X C` are the maps `X ⊗ Δ[n] ⟶ C`. -/
theorem nonempty_simplex_equiv (X C : SSet.{u}) (n : ℕ) :
    Nonempty ((Fun X C) _⦋n⦌ ≃ (X ⊗ Δ[n] ⟶ C)) :=
  ⟨(yonedaEquiv (X := Fun X C)).symm.trans ((ihom.adjunction X).homEquiv Δ[n] C).symm⟩

/-- Composition with a map `g : C ⟶ D` of targets acts on the vertices of the functor
∞-categories as composition of maps with `g`. -/
theorem vertexEquiv_comp {X C D : SSet.{u}} (f : X ⟶ C) (g : C ⟶ D) :
    vertexEquiv X D (f ≫ g) = ((ihom X).map g).app (op ⦋0⦌) (vertexEquiv X C f) := by
  simp only [vertexEquiv, Equiv.trans_apply, Iso.homCongr_apply, Iso.symm_inv, Iso.refl_hom,
    Category.comp_id]
  rw [← Category.assoc, Adjunction.homEquiv_naturality_right]
  rfl

/-- Functors from the point are the objects: `Fun(Δ[0], C)` is isomorphic to `C`. -/
theorem nonempty_fun_point_iso (C : SSet.{u}) : Nonempty (Fun (Δ[0] : SSet.{u}) C ≅ C) :=
  ⟨(internalHom.mapIso (stdSimplex.isTerminalObj₀.{u}.uniqueUpToIso
      CartesianMonoidalCategory.isTerminalTensorUnit).symm.op).app C ≪≫
    (unitNatIso.app C).symm⟩

/-- There is exactly one functor from the empty simplicial set to `C`: `Fun(∅, C)` has exactly
one vertex. -/
theorem nonempty_unique_vertex_of_isInitial {X : SSet.{u}} (hX : IsInitial X) (C : SSet.{u}) :
    Nonempty (Unique ((Fun X C) _⦋0⦌)) :=
  ⟨@Equiv.unique _ _ (isInitialEquivUnique (Functor.empty.{0} SSet.{u}) X hX C)
    (vertexEquiv X C).symm⟩

/-- There is no functor from a non-empty simplicial set to the empty one: `Fun(X, ∅)` has no
vertex when `X` has one. -/
theorem isEmpty_vertex_of_isInitial {X E : SSet.{u}} (hE : IsInitial E) (x : X _⦋0⦌) :
    IsEmpty ((Fun X E) _⦋0⦌) := by
  refine ⟨fun v => ?_⟩
  have y : ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) _⦋0⦌ :=
    (hE.to _).app _ (((vertexEquiv X E).symm v).app _ x)
  exact y.2

end SSet.FunSanity
