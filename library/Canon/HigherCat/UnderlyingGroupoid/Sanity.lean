import Canon.HigherCat.UnderlyingGroupoid
import Canon.HigherCat.Core.Sanity
import Canon.Lemmas.HigherCat.OneFold
import Canon.Lemmas.HigherCat.OrderSpaceComplete
import Mathlib.CategoryTheory.CodiscreteCategory

/-!
# Tests of the underlying `∞`-groupoid

* The form: the source is the constant n-uple simplicial space at the space of objects, its
  objects are the objects of `X`, and the inclusion is the identity at the level `(0, …, 0)`.
* The universal property: a map from a constant n-uple simplicial space to `X` factors through
  the underlying `∞`-groupoid in exactly one way.
* An `∞`-groupoid is its own underlying `∞`-groupoid, and `X` is essentially constant exactly
  when the inclusion is a weak homotopy equivalence at every level.
* Which morphisms are kept: in a complete Segal space with discrete levels the arrows of the
  underlying `∞`-groupoid are exactly the invertible ones. In a partial order these are the
  identities, so the arrow of `0 < 1` is discarded. In the category with two isomorphic
  objects, which is not complete, the invertible arrow between them is discarded as well.
* The inclusion is natural in `X`.
-/

namespace HigherCat

universe u

open CategoryTheory Simplicial Opposite NUpleSimplicialSpace

variable {n : ℕ}

/-! ### The form of the definition -/

/-- The underlying `∞`-groupoid is the constant n-uple simplicial space at the space of
objects. -/
theorem underlyingGroupoid_left (X : NUpleSimplicialSpace.{u} n) :
    (underlyingGroupoid X).left = NUpleSimplicialSpace.const n X.core :=
  rfl

/-- The objects of the underlying `∞`-groupoid are the objects of `X`. -/
theorem underlyingGroupoid_left_obj (X : NUpleSimplicialSpace.{u} n) :
    (underlyingGroupoid X).left.Obj = X.Obj :=
  rfl

/-- The component of the inclusion at a multi-index `k` is the degeneracy map from the level
`(0, …, 0)` to the level `k`. -/
theorem underlyingGroupoid_hom_app (X : NUpleSimplicialSpace.{u} n)
    (k : (Fin n → SimplexCategory)ᵒᵖ) :
    (underlyingGroupoid X).hom.app k = X.map (toZero k.unop).op :=
  rfl

/-- The inclusion is the one used in the tests of the space of objects. -/
theorem underlyingGroupoid_hom_eq_coreInclusion (X : NUpleSimplicialSpace.{u} n) :
    (underlyingGroupoid X).hom = CoreSanity.coreInclusion X :=
  rfl

/-- At the multi-index `(0, …, 0)` the inclusion is the identity of the space of objects. -/
theorem underlyingGroupoid_hom_app_zero (X : NUpleSimplicialSpace.{u} n) :
    (underlyingGroupoid X).hom.app (op (zeroIndex n)) = 𝟙 X.core :=
  CoreSanity.coreInclusion_app_zero X

/-! ### The universal property -/

/-- Every map from a constant n-uple simplicial space to `X` factors through the underlying
`∞`-groupoid, in exactly one way. -/
theorem existsUnique_comp_underlyingGroupoid_hom (K : SSet.{u}) (X : NUpleSimplicialSpace.{u} n)
    (g : NUpleSimplicialSpace.const n K ⟶ X) :
    ∃! f : NUpleSimplicialSpace.const n K ⟶ (underlyingGroupoid X).left,
      f ≫ (underlyingGroupoid X).hom = g := by
  obtain ⟨f₀, hf₀, -⟩ :=
    (CoreSanity.bijective_const_map_comp_coreInclusion K X).existsUnique g
  refine ⟨(Functor.const _).map f₀, hf₀, fun f hf => ?_⟩
  ext k : 2
  have hz : f.app (op (zeroIndex n)) = f₀ := by
    have e := congrArg (fun t : NUpleSimplicialSpace.const n K ⟶ X => t.app (op (zeroIndex n)))
      (hf.trans hf₀.symm)
    change f.app (op (zeroIndex n)) ≫ (underlyingGroupoid X).hom.app (op (zeroIndex n)) =
      f₀ ≫ (underlyingGroupoid X).hom.app (op (zeroIndex n)) at e
    rw [underlyingGroupoid_hom_app_zero] at e
    exact ((Category.comp_id _).symm.trans e).trans (Category.comp_id _)
  have hn := f.naturality (toZero k.unop).op
  change 𝟙 K ≫ f.app k = f.app (op (zeroIndex n)) ≫ 𝟙 X.core at hn
  exact ((Category.id_comp _).symm.trans hn).trans ((Category.comp_id _).trans hz)

/-! ### `∞`-groupoids -/

/-- An `∞`-groupoid is its own underlying `∞`-groupoid: for a constant n-uple simplicial space
the inclusion is the identity. -/
theorem underlyingGroupoid_const_hom (K : SSet.{u}) :
    (underlyingGroupoid (NUpleSimplicialSpace.const n K)).hom =
      𝟙 (NUpleSimplicialSpace.const n K) :=
  rfl

/-- The inclusion of the underlying `∞`-groupoid of an `∞`-groupoid is an isomorphism. -/
theorem isIso_underlyingGroupoid_const_hom (K : SSet.{u}) :
    IsIso (underlyingGroupoid (NUpleSimplicialSpace.const n K)).hom := by
  rw [underlyingGroupoid_const_hom]
  exact IsIso.id _

/-- An n-uple simplicial space `X` is essentially constant, a model of an `∞`-groupoid, exactly
when the inclusion of its underlying `∞`-groupoid is a weak homotopy equivalence at every
level. -/
theorem isEssentiallyConstant_iff_underlyingGroupoid (X : NUpleSimplicialSpace.{u} n) :
    IsEssentiallyConstant X ↔ ∀ k : (Fin n → SimplexCategory)ᵒᵖ,
      IsWeakEquivalence ((underlyingGroupoid X).hom.app k) :=
  CoreSanity.isEssentiallyConstant_iff_coreInclusion X

/-! ### Which morphisms are kept -/

/-- In the simplicial space with discrete levels of a simplicial set `Y`, the arrows of the
underlying `∞`-groupoid are the degenerate edges of `Y`. -/
theorem exists_underlyingGroupoid_hom_app_eq_iff (Y : SSet.{u}) (e : Y _⦋1⦌) :
    (∃ v, ((underlyingGroupoid (ofSimplicial.obj (Y ⋙ discrete))).hom.app
        (op fun _ => ⦋1⦌)).app (op ⦋0⦌) v = e) ↔ ∃ v, Y.σ (0 : Fin 1) v = e := by
  have hc : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) :=
    SimplexCategory.isTerminalZero.hom_ext _ _
  refine exists_congr fun v => iff_of_eq (congrArg (· = e) ?_)
  change Y.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v = _
  rw [hc]
  rfl

/-- In a complete Segal space with discrete levels, the arrows of the underlying `∞`-groupoid
are exactly the invertible arrows. -/
theorem isInvertible_iff_exists_underlyingGroupoid_hom_app_eq (Y : SSet.{u})
    (hY : IsCompleteSegalSpace (Y ⋙ discrete)) (e : Y _⦋1⦌) :
    IsInvertible (Y ⋙ discrete) e ↔
      ∃ v, ((underlyingGroupoid (ofSimplicial.obj (Y ⋙ discrete))).hom.app
        (op fun _ => ⦋1⦌)).app (op ⦋0⦌) v = e :=
  (((isCompleteSegalSpace_comp_discrete_iff_forall_isInvertible Y).1 hY).2 e).trans
    (exists_underlyingGroupoid_hom_app_eq_iff Y e).symm

/-- In a partial order, the arrow of an inequality `p ≤ q` is an arrow of the underlying
`∞`-groupoid exactly when `p = q`. -/
theorem exists_underlyingGroupoid_hom_app_eq_edge_iff {P : Type u} [PartialOrder P] (p q : P)
    (hpq : p ≤ q) :
    (∃ v, ((underlyingGroupoid (ofSimplicial.obj (orderSpace P))).hom.app
        (op fun _ => ⦋1⦌)).app (op ⦋0⦌) v = orderNerve.edge p q hpq) ↔ p = q := by
  refine (exists_underlyingGroupoid_hom_app_eq_iff (orderNerve P) _).trans ⟨?_, ?_⟩
  · rintro ⟨v, hv⟩
    have h0 := congrArg (fun c : Fin 2 →o P => c 0) hv
    have h1 := congrArg (fun c : Fin 2 →o P => c 1) hv
    exact h0.symm.trans h1
  · rintro rfl
    refine ⟨orderNerve.vertex p, ?_⟩
    apply OrderHom.ext
    funext i
    fin_cases i <;> rfl

/-- In the partial order `0 < 1`, the arrow from `0` to `1` is not invertible and is discarded:
it is not an arrow of the underlying `∞`-groupoid. -/
theorem not_exists_underlyingGroupoid_hom_app_eq_edge_zero_one :
    ¬ ∃ v, ((underlyingGroupoid (ofSimplicial.obj (orderSpace (Fin 2)))).hom.app
        (op fun _ => ⦋1⦌)).app (op ⦋0⦌) v = orderNerve.edge 0 1 (by decide) := fun h =>
  absurd ((exists_underlyingGroupoid_hom_app_eq_edge_iff (0 : Fin 2) 1 (by decide)).1 h)
    (by decide)

/-- The category with two objects and exactly one arrow between any two of them is not
complete. Its arrow from one object to the other is invertible, but it is not an arrow of the
underlying `∞`-groupoid. -/
theorem isInvertible_and_not_exists_underlyingGroupoid_hom_app_eq_codiscrete_bool
    (f : Codiscrete.mk false ⟶ Codiscrete.mk true) :
    IsInvertible (nerve (Codiscrete Bool) ⋙ discrete) (ComposableArrows.mk₁ f) ∧
      ¬ ∃ v, ((underlyingGroupoid
          (ofSimplicial.obj (nerve (Codiscrete Bool) ⋙ discrete))).hom.app
            (op fun _ => ⦋1⦌)).app (op ⦋0⦌) v = ComposableArrows.mk₁ f := by
  refine ⟨(isInvertible_nerve_comp_discrete_iff _ f).2
    ⟨default, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, fun h => ?_⟩
  obtain ⟨v, hv⟩ := (exists_underlyingGroupoid_hom_app_eq_iff _ _).1 h
  obtain ⟨c, rfl⟩ := nerveEquiv.symm.surjective v
  rw [nerve.σ_zero_nerveEquiv_symm] at hv
  obtain ⟨h, -⟩ := exists_eq_eqToHom_of_mk₁_id_eq f hv
  exact Bool.false_ne_true (congrArg Codiscrete.as h)

/-! ### The inclusion is natural -/

/-- A map of n-uple simplicial spaces commutes with the inclusions of the underlying
`∞`-groupoids, through its component at the level `(0, …, 0)`. -/
theorem underlyingGroupoid_hom_naturality {X Y : NUpleSimplicialSpace.{u} n} (f : X ⟶ Y) :
    (underlyingGroupoid X).hom ≫ f =
      (Functor.const (Fin n → SimplexCategory)ᵒᵖ).map (f.app (op (zeroIndex n))) ≫
        (underlyingGroupoid Y).hom := by
  ext k : 2
  exact f.naturality (toZero k.unop).op

end HigherCat
