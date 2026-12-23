import Canon.AlgebraicGeometry.Prestack.Morphism
import Canon.AlgebraicGeometry.Prestack.Scheme.Sanity
import Mathlib.CategoryTheory.Limits.Yoneda
import Mathlib.CategoryTheory.Monoidal.Types.Basic

universe u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.ConnectiveCommAlgebraModel

variable {k : Type u} [Field k] (M : ConnectiveCommAlgebraModel k)

/-- Example: the truncations of `k` are test objects of `≤nPreStk^lft`.
Catalogue: rt-def-n-coconnective-prestacks-locally-finite-type. -/
theorem isFiniteTypeCoconnective_one (n : ℕ) :
    M.IsFiniteTypeCoconnective n ((M.τ n).obj M.one) :=
  M.isAlmostFiniteType_spec_one n

/-- Non-instance: an algebra whose `H⁰` is not of finite type is no test object of
`≤nPreStk^lft`.
Catalogue: rt-def-n-coconnective-prestacks-locally-finite-type. -/
theorem not_isFiniteTypeCoconnective {n : ℕ} {B : M.Coconn n}
    (hB : ¬ (M.H0.obj ((M.ι n).obj B)).hom.hom.FiniteType) : ¬ M.IsFiniteTypeCoconnective n B :=
  fun h => hB h.2.1

/-- Sanity (agreement): over the terminal prestack `Spec k`, relative stacks are stacks
(`L/Spec k = L`).
Catalogue: rt-not-fppf-sheafification-functors-l-l-y. -/
theorem isRelativeStackFor_iff (P : MorphismProperty M.AffineScheme) {Z : M.Alg ⥤ Type u}
    (f : Z ⟶ coyoneda.obj (M.spec M.one)) : M.IsRelativeStackFor P f ↔ M.IsStackFor P Z := by
  constructor
  · intro h S ι Si g hg
    rw [Presieve.isSheafFor_arrows_iff]
    intro z hz
    obtain ⟨t, ⟨-, ht⟩, hu⟩ :=
      h S ι Si g hg (M.isInitial_one.to _) z hz (fun _ => M.isInitial_one.hom_ext _ _)
    exact ⟨t, ht, fun t' ht' => hu t' ⟨M.isInitial_one.hom_ext _ _, ht'⟩⟩
  · intro h S ι Si g hg y z hz _
    obtain ⟨t, ht, hu⟩ := (Presieve.isSheafFor_arrows_iff _ _).1 (h S ι Si g hg) z hz
    exact ⟨t, ⟨M.isInitial_one.hom_ext _ _, ht⟩, fun t' ht' => hu t' ht'.2⟩

/-- `𝟙 Y` is a relative stack for every `Y` (the terminal object of
`PreStk/Y` is an fppf sheaf there, `L/Y(Y) = Y`).
Catalogue: rt-not-fppf-sheafification-functors-l-l-y. -/
theorem isRelativeStackFor_id (P : MorphismProperty M.AffineScheme) (Y : M.Alg ⥤ Type u) :
    M.IsRelativeStackFor P (𝟙 Y) := by
  intro S ι Si g hg y z hz hzy
  exact ⟨y, ⟨rfl, fun i => (hzy i).symm⟩, fun t ht => ht.1⟩

end AlgebraicGeometry.ConnectiveCommAlgebraModel

namespace CategoryTheory.MonoidalCategory.MonoidalLeftAction

open scoped MonoidalLeftAction

/-- Sanity: for `Type u` acting on itself, `α → β` is the inner Hom `Hom(α, β)`
(currying `Hom(X × α, β) ≃ Hom(X, α → β)`).
Catalogue: rt-def-inner-hom-object-tensor-hom-comparison-map. -/
theorem nonempty_innerHom_types (α β : Type u) :
    Nonempty (InnerHom (C := Type u) α β (α → β)) :=
  ⟨{ homEquiv := fun {X} =>
      { toFun := fun f => TypeCat.ofHom fun p : X × α => f p.1 p.2
        invFun := fun g => TypeCat.ofHom fun y a => (show (X ⊗ α : Type u) ⟶ β from g) (y, a)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
     homEquiv_comp := fun _ _ => rfl }⟩

/-- The currying inner Hom `α → β` in `Type u`. -/
def typeInnerHom (α β : Type u) : InnerHom (C := Type u) α β (α → β) where
  homEquiv {X} :=
    { toFun := fun f => TypeCat.ofHom fun p : X × α => f p.1 p.2
      invFun := fun g => TypeCat.ofHom fun y a => (show (X ⊗ α : Type u) ⟶ β from g) (y, a)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  homEquiv_comp := fun _ _ => rfl

/-- Sanity: in `Type u` the comparison `F × (α → β) → (α → F × β)` is
`(x, φ) ↦ (a ↦ (x, φ a))`.
Catalogue: rt-def-inner-hom-object-tensor-hom-comparison-map. -/
theorem comparison_types (F α β : Type u) (x : F) (φ : α → β) :
    InnerHom.comparison F (typeInnerHom α β) (typeInnerHom α (F ⊙ₗ β)) ((x, φ) : F × (α → β)) =
      fun a => ((x, φ a) : F × β) :=
  rfl

end CategoryTheory.MonoidalCategory.MonoidalLeftAction
