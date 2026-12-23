/-
The functions on a group, as a Hopf monad of sets and relations with a candidate R-matrix.
-/
import Canon.Lemmas.CategoryTheory.HopfMonadModels.RelationalMonoid
import Mathlib.Algebra.Group.Basic

/-!
# The functions on a group, in sets and relations

For a group `G` the set `G`, with the diagonal for multiplication and the pairs with product `m`
for the parts of `m`, gives a monad on sets and relations whose two fusion maps are bijections.
The family that exchanges two points and gives each all elements of `G` satisfies every equation
of an R-matrix except, when `G` is not commutative, the one for the comultiplication.

Used by the tests of `Canon.CategoryTheory.Monad.HopfMonad` and by their counter-proofs, so
nothing here imports that module.
-/

namespace CategoryTheory.Monad.HopfMonadSanity

open MonoidalCategory RelObj

namespace RelMonoid

/-- The functions on a group `G`, in sets and relations: each element is its only product with
itself, every element is a unit, the parts of `m` are the pairs with product `m` and only `1` is
counted. -/
abbrev groupDual (G : Type) [Group G] : RelMonoid where
  carrier := G
  one _ := True
  mul a b c := a = b ∧ c = a
  copy m a b := a * b = m
  count m := m = 1
  mul_assoc := fun a b c d => by grind
  one_mul := fun a b => by grind
  mul_one := fun a b => by grind
  copy_assoc := fun m a b c =>
    ⟨fun ⟨e, h, h'⟩ => ⟨b * c, by rw [← h, ← h', _root_.mul_assoc], rfl⟩,
      fun ⟨e, h, h'⟩ => ⟨a * b, by rw [← h, ← h', _root_.mul_assoc], rfl⟩⟩
  count_copy := fun m a => by simp [eq_comm]
  copy_count := fun m a => by simp [eq_comm]

variable (G : Type) [Group G]

open Functor.OplaxMonoidal (δ)

/-- Its comultiplication followed by a product on the right is invertible. -/
theorem groupDual_isIso_split_join (X Y : RelObj) :
    IsIso (δ (groupDual G).monad.toFunctor X ((groupDual G).monad.obj Y) ≫
      (groupDual G).monad.obj X ◁ (groupDual G).monad.μ.app Y) := by
  let e : G × X.carrier × G × Y.carrier ≃ (G × X.carrier) × G × Y.carrier :=
    { toFun := fun p => ((p.1 * p.2.2.1⁻¹, p.2.1), p.2.2)
      invFun := fun p => (p.1.1 * p.2.1, p.1.2, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have h : δ (groupDual G).monad.toFunctor X ((groupDual G).monad.obj Y) ≫
      (groupDual G).monad.obj X ◁ (groupDual G).monad.μ.app Y =
        (graphIso (X := (groupDual G).monad.obj (X ⊗ (groupDual G).monad.obj Y))
          (Y := (groupDual G).monad.obj X ⊗ (groupDual G).monad.obj Y) e).hom := by
    refine hom_ext fun ⟨m, x, n, y⟩ ⟨⟨a, x'⟩, b, y'⟩ => ⟨?_, ?_⟩
    · rintro ⟨⟨⟨c, x''⟩, d, n', y''⟩, ⟨h, hx, hn⟩, hc, ⟨hd, hb⟩, hy⟩
      cases hc; cases hn; cases hy; dsimp only at hx hd hb; subst hx hd hb
      change ((m * b⁻¹, x), b, y) = ((a, x), b, y)
      have h' : a * b = m := h
      rw [← h', mul_inv_cancel_right]
    · intro h
      have h' : ((m * n⁻¹, x), n, y) = ((a, x'), b, y') := h
      simp only [Prod.mk.injEq] at h'
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h'
      exact ⟨((m * n⁻¹, x), n, n, y), ⟨inv_mul_cancel_right m n, rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, rfl⟩
  rw [h]
  infer_instance

/-- Its comultiplication followed by a product on the left is invertible. -/
theorem groupDual_isIso_join_split (X Y : RelObj) :
    IsIso (δ (groupDual G).monad.toFunctor ((groupDual G).monad.obj X) Y ≫
      (groupDual G).monad.μ.app X ▷ (groupDual G).monad.obj Y) := by
  let e : G × (G × X.carrier) × Y.carrier ≃ (G × X.carrier) × G × Y.carrier :=
    { toFun := fun p => (p.2.1, p.2.1.1⁻¹ * p.1, p.2.2)
      invFun := fun p => (p.1.1 * p.2.1, p.1, p.2.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have h : δ (groupDual G).monad.toFunctor ((groupDual G).monad.obj X) Y ≫
      (groupDual G).monad.μ.app X ▷ (groupDual G).monad.obj Y =
        (graphIso (X := (groupDual G).monad.obj ((groupDual G).monad.obj X ⊗ Y))
          (Y := (groupDual G).monad.obj X ⊗ (groupDual G).monad.obj Y) e).hom := by
    refine hom_ext fun ⟨m, ⟨n, x⟩, y⟩ ⟨⟨a, x'⟩, b, y'⟩ => ⟨?_, ?_⟩
    · rintro ⟨⟨⟨c, n', x''⟩, d, y''⟩, ⟨h, hn, hy⟩, ⟨⟨hc, ha⟩, hx⟩, hb⟩
      cases hn; cases hb; cases hx; dsimp only at hy hc ha; subst hy hc ha
      change ((a, x), a⁻¹ * m, y) = ((a, x), b, y)
      have h' : a * b = m := h
      rw [← h', inv_mul_cancel_left]
    · intro h
      have h' : ((n, x), n⁻¹ * m, y) = ((a, x'), b, y') := h
      simp only [Prod.mk.injEq] at h'
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h'
      exact ⟨((n, n, x), n⁻¹ * m, y), ⟨mul_inv_cancel_left n m, rfl, rfl⟩, ⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
  rw [h]
  infer_instance

/-- The family that exchanges two points and gives each all elements of the group. -/
def swapUnits (X Y : RelObj) :
    X ⊗ Y ⟶ (groupDual G).monad.obj Y ⊗ (groupDual G).monad.obj X :=
  ⟨fun p q => p.1 = q.2.2 ∧ p.2 = q.1.2⟩

/-- The family is natural. -/
theorem swapUnits_natural {X X' Y Y' : RelObj} (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g) ≫ swapUnits G X' Y' =
      swapUnits G X Y ≫ ((groupDual G).monad.map g ⊗ₘ (groupDual G).monad.map f) :=
  hom_ext fun ⟨x, y⟩ ⟨⟨a, y'⟩, b, x'⟩ =>
    ⟨fun ⟨⟨x₁, y₁⟩, ⟨hf, hg⟩, e₁, e₂⟩ => by
        cases e₁; cases e₂
        exact ⟨((a, y), b, x), ⟨rfl, rfl⟩, ⟨rfl, hg⟩, rfl, hf⟩,
      fun ⟨⟨⟨a₁, y₁⟩, b₁, x₁⟩, ⟨e₁, e₂⟩, ⟨_, hg⟩, _, hf⟩ => by
        cases e₁; cases e₂
        exact ⟨(x', y'), ⟨hf, hg⟩, rfl, rfl⟩⟩

/-- The family satisfies the compatibility with the comultiplication exactly when the group is
commutative. -/
theorem swapUnits_comm_δ_iff :
    (∀ X Y : RelObj, (groupDual G).monad.map (swapUnits G X Y) ≫
        δ (groupDual G).monad.toFunctor ((groupDual G).monad.obj Y) ((groupDual G).monad.obj X) ≫
          ((groupDual G).monad.μ.app Y ⊗ₘ (groupDual G).monad.μ.app X) =
      δ (groupDual G).monad.toFunctor X Y ≫
        swapUnits G ((groupDual G).monad.obj X) ((groupDual G).monad.obj Y) ≫
          ((groupDual G).monad.μ.app Y ⊗ₘ (groupDual G).monad.μ.app X)) ↔
      ∀ a b : G, a * b = b * a := by
  constructor
  · intro h a b
    have h₀ := congrArg (fun r => r.rel
      ((a * b, PUnit.unit, PUnit.unit) : G × PUnit × PUnit)
      (((a, PUnit.unit), b, PUnit.unit) : (G × PUnit) × G × PUnit)) (h (𝟙_ RelObj) (𝟙_ RelObj))
    have h₁ := h₀.mp ⟨(a * b, (a, PUnit.unit), b, PUnit.unit), ⟨rfl, rfl, rfl⟩,
      ((a, a, PUnit.unit), b, b, PUnit.unit), ⟨rfl, rfl, rfl⟩, ⟨⟨rfl, rfl⟩, rfl⟩, ⟨rfl, rfl⟩, rfl⟩
    obtain ⟨⟨⟨c, u⟩, d, v⟩, ⟨hcd, -, -⟩, ⟨⟨p, d', v'⟩, q, c', u'⟩, ⟨e₁, e₂⟩,
      ⟨⟨hp, hp'⟩, -⟩, ⟨hq, hq'⟩, -⟩ := h₁
    cases e₁; cases e₂; dsimp only at hp hp' hq hq'; subst hp hp' hq hq'
    exact (hcd : b * a = a * b).symm
  · intro hc X Y
    refine hom_ext fun ⟨m, x, y⟩ ⟨⟨a, y'⟩, b, x'⟩ => ⟨?_, ?_⟩
    · rintro ⟨⟨m', ⟨p, y₁⟩, q, x₁⟩, ⟨hm, hx, hy⟩, ⟨⟨c, p', y₂⟩, d, q', x₂⟩, ⟨hcd, e₁, e₂⟩,
        ⟨⟨hc', ha⟩, hy'⟩, ⟨hd', hb⟩, hx'⟩
      cases hm; cases hx; cases hy; cases e₁; cases e₂; cases hy'; cases hx'
      dsimp only at hc' ha hd' hb; subst hc' ha hd' hb
      exact ⟨((b, x), a, y), ⟨(hc b a).trans hcd, rfl, rfl⟩, ((a, a, y), b, b, x), ⟨rfl, rfl⟩,
        ⟨⟨rfl, rfl⟩, rfl⟩, ⟨rfl, rfl⟩, rfl⟩
    · rintro ⟨⟨⟨c, x₁⟩, d, y₁⟩, ⟨hcd, hx, hy⟩, ⟨⟨p, d', y₂⟩, q, c', x₂⟩, ⟨e₁, e₂⟩,
        ⟨⟨hp, ha⟩, hy'⟩, ⟨hq, hb⟩, hx'⟩
      cases hx; cases hy; cases e₁; cases e₂; cases hy'; cases hx'
      dsimp only at hp ha hq hb; subst hp ha hq hb
      exact ⟨(m, (a, y), b, x), ⟨rfl, rfl, rfl⟩, ((a, a, y), b, b, x),
        ⟨(hc a b).trans hcd, rfl, rfl⟩, ⟨⟨rfl, rfl⟩, rfl⟩, ⟨rfl, rfl⟩, rfl⟩

/-- The value of the family at a tensor product in the first argument. -/
theorem swapUnits_tensor_left (X Y Z : RelObj) :
    swapUnits G (X ⊗ Y) Z ≫
        (groupDual G).monad.obj Z ◁ δ (groupDual G).monad.toFunctor X Y =
      (α_ X Y Z).hom ≫ X ◁ swapUnits G Y Z ≫
        (α_ X ((groupDual G).monad.obj Z) ((groupDual G).monad.obj Y)).inv ≫
          swapUnits G X ((groupDual G).monad.obj Z) ▷ (groupDual G).monad.obj Y ≫
            ((groupDual G).monad.μ.app Z ▷ (groupDual G).monad.obj X) ▷
                (groupDual G).monad.obj Y ≫
              (α_ ((groupDual G).monad.obj Z) ((groupDual G).monad.obj X)
                ((groupDual G).monad.obj Y)).hom := by
  refine hom_ext fun ⟨⟨x, y⟩, z⟩ ⟨⟨a, z'⟩, ⟨b, x'⟩, c, y'⟩ => ?_
  simp only [comp_rel, associator_hom_rel, associator_inv_rel, whiskerLeft_rel, whiskerRight_rel]
  constructor
  · rintro ⟨⟨p, w, x₁, y₁⟩, ⟨hxy, hz⟩, hp, hbc, hx', hy'⟩
    cases hxy; cases hp; cases hx'; cases hy'; cases hz
    exact ⟨(x, y, z), ⟨rfl, rfl, rfl⟩, (x, (a, z), c, y), ⟨rfl, rfl, rfl⟩,
      ((x, a, z), c, y), ⟨rfl, rfl, rfl⟩, (((a, a, z), b, x), c, y), ⟨⟨rfl, rfl⟩, rfl⟩,
      (((a, z), b, x), c, y), ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl, rfl, rfl⟩
  · rintro ⟨⟨x₁, y₁, z₁⟩, ⟨e₁, e₂, e₃⟩, ⟨x₂, ⟨a₂, z₂⟩, c₂, y₂⟩, ⟨e₄, e₅, e₆⟩,
      ⟨⟨x₃, a₃, z₃⟩, c₃, y₃⟩, ⟨e₇, e₈, e₉⟩, ⟨⟨⟨a₄, a₄', z₄⟩, b₄, x₄⟩, c₄, y₄⟩,
      ⟨⟨e₁₀, e₁₁⟩, e₁₂⟩, ⟨⟨⟨a₅, z₅⟩, b₅, x₅⟩, c₅, y₅⟩, ⟨⟨⟨⟨_, e₁₄⟩, e₁₅⟩, e₁₆⟩, e₁₇⟩, e₁₈,
      e₁₉, e₂₀⟩
    cases e₁; cases e₂; cases e₃; cases e₄; cases e₅; cases e₆; cases e₇; cases e₈; cases e₉
    cases e₁₀; cases e₁₁; cases e₁₂; cases e₁₅; cases e₁₆; cases e₁₇; cases e₁₈; cases e₁₉
    cases e₂₀
    exact ⟨((a, z'), b * c, x', y'), ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

/-- The value of the family at a tensor product in the second argument. -/
theorem swapUnits_tensor_right (X Y Z : RelObj) :
    swapUnits G X (Y ⊗ Z) ≫
        δ (groupDual G).monad.toFunctor Y Z ▷ (groupDual G).monad.obj X =
      (α_ X Y Z).inv ≫ swapUnits G X Y ▷ Z ≫
        (α_ ((groupDual G).monad.obj Y) ((groupDual G).monad.obj X) Z).hom ≫
          (groupDual G).monad.obj Y ◁ swapUnits G ((groupDual G).monad.obj X) Z ≫
            (groupDual G).monad.obj Y ◁ (groupDual G).monad.obj Z ◁
                (groupDual G).monad.μ.app X ≫
              (α_ ((groupDual G).monad.obj Y) ((groupDual G).monad.obj Z)
                ((groupDual G).monad.obj X)).inv := by
  refine hom_ext fun ⟨x, y, z⟩ ⟨⟨⟨a, y'⟩, b, z'⟩, c, x'⟩ => ?_
  simp only [comp_rel, associator_hom_rel, associator_inv_rel, whiskerLeft_rel, whiskerRight_rel]
  constructor
  · rintro ⟨⟨⟨p, y₁, z₁⟩, w⟩, ⟨hx, hyz⟩, ⟨hab, hy', hz'⟩, hw⟩
    cases hyz; cases hw; cases hy'; cases hz'; cases hx
    exact ⟨((x, y), z), ⟨rfl, rfl, rfl⟩, (((a, y), c, x), z), ⟨⟨rfl, rfl⟩, rfl⟩,
      ((a, y), (c, x), z), ⟨rfl, rfl, rfl⟩, ((a, y), (b, z), c, c, x), ⟨rfl, rfl, rfl⟩,
      ((a, y), (b, z), c, x), ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl⟩, rfl, rfl, rfl⟩
  · rintro ⟨⟨⟨x₁, y₁⟩, z₁⟩, ⟨e₁, e₂, e₃⟩, ⟨⟨⟨a₂, y₂⟩, c₂, x₂⟩, z₂⟩, ⟨⟨e₄, e₅⟩, e₆⟩,
      ⟨⟨a₃, y₃⟩, ⟨c₃, x₃⟩, z₃⟩, ⟨e₇, e₈, e₉⟩, ⟨⟨a₄, y₄⟩, ⟨b₄, z₄⟩, c₄, c₄', x₄⟩,
      ⟨e₁₀, e₁₁, e₁₂⟩, ⟨⟨a₅, y₅⟩, ⟨b₅, z₅⟩, c₅, x₅⟩, ⟨e₁₃, e₁₄, ⟨_, _⟩, e₁₇⟩, e₁₈, e₁₉, e₂₀⟩
    cases e₁; cases e₂; cases e₃; cases e₄; cases e₅; cases e₆; cases e₇; cases e₈; cases e₉
    cases e₁₀; cases e₁₁; cases e₁₂; cases e₁₃; cases e₁₄; cases e₁₇; cases e₁₈; cases e₁₉
    cases e₂₀
    exact ⟨((a * b, y', z'), c, x'), ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl⟩

/-- The value of the family at the unit in the first argument. -/
theorem swapUnits_unit_left (X : RelObj) :
    swapUnits G (𝟙_ RelObj) X ≫ (groupDual G).monad.obj X ◁
        Functor.OplaxMonoidal.η (groupDual G).monad.toFunctor ≫
          (ρ_ ((groupDual G).monad.obj X)).hom =
      (λ_ X).hom ≫ (groupDual G).monad.η.app X :=
  hom_ext fun ⟨⟨⟩, x⟩ ⟨a, x'⟩ =>
    ⟨fun ⟨⟨⟨a₁, x₁⟩, b, ⟨⟩⟩, ⟨_, e₁⟩, ⟨⟨a₂, x₂⟩, ⟨⟩⟩, ⟨e₂, _⟩, e₃⟩ => by
        cases e₁; cases e₂; cases e₃
        exact ⟨x, rfl, trivial, rfl⟩,
      fun ⟨x₁, e₁, _, e₂⟩ => by
        cases e₁; cases e₂
        exact ⟨((a, x), 1, PUnit.unit), ⟨rfl, rfl⟩, ((a, x), PUnit.unit), ⟨rfl, rfl⟩, rfl⟩⟩

/-- The value of the family at the unit in the second argument. -/
theorem swapUnits_unit_right (X : RelObj) :
    swapUnits G X (𝟙_ RelObj) ≫ Functor.OplaxMonoidal.η (groupDual G).monad.toFunctor ▷
        (groupDual G).monad.obj X ≫ (λ_ ((groupDual G).monad.obj X)).hom =
      (ρ_ X).hom ≫ (groupDual G).monad.η.app X :=
  hom_ext fun ⟨x, ⟨⟩⟩ ⟨a, x'⟩ =>
    ⟨fun ⟨⟨⟨b, ⟨⟩⟩, a₁, x₁⟩, ⟨e₁, _⟩, ⟨⟨⟩, a₂, x₂⟩, ⟨_, e₂⟩, e₃⟩ => by
        cases e₁; cases e₂; cases e₃
        exact ⟨x, rfl, trivial, rfl⟩,
      fun ⟨x₁, e₁, _, e₂⟩ => by
        cases e₁; cases e₂
        exact ⟨((1, PUnit.unit), a, x), ⟨rfl, rfl⟩, (PUnit.unit, a, x), ⟨rfl, rfl⟩, rfl⟩⟩

variable (G : Type) [CommGroup G]

/-- Inversion of a commutative group, as a map of the monad of its functions. -/
def groupDualInv : (groupDual G).monad ⟶ (groupDual G).monad where
  app X := ⟨fun p q => p.1⁻¹ = q.1 ∧ p.2 = q.2⟩
  naturality X Y f := hom_ext fun ⟨a, x⟩ ⟨b, y⟩ =>
    ⟨fun ⟨⟨c, z⟩, ⟨e, hf⟩, h, e'⟩ => by cases e; cases e'; exact ⟨(b, x), ⟨h, rfl⟩, rfl, hf⟩,
      fun ⟨⟨c, z⟩, ⟨h, e⟩, e', hf⟩ => by cases e; cases e'; exact ⟨(a, y), ⟨rfl, hf⟩, h, rfl⟩⟩
  app_η X := hom_ext fun x ⟨b, y⟩ =>
    ⟨fun ⟨⟨a, z⟩, ⟨_, e⟩, _, e'⟩ => ⟨trivial, e.trans e'⟩,
      fun ⟨_, e⟩ => ⟨(b⁻¹, x), ⟨trivial, rfl⟩, inv_inv b, e⟩⟩
  app_μ X := hom_ext fun ⟨a, c, x⟩ ⟨b, y⟩ =>
    ⟨fun ⟨⟨e, z⟩, ⟨⟨h₁, h₂⟩, h₃⟩, h₄, h₅⟩ => by
        cases h₁; cases h₂; cases h₃; cases h₄; cases h₅
        exact ⟨(a⁻¹, a⁻¹, x), ⟨(a, a⁻¹, x), ⟨rfl, rfl, rfl⟩, rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩,
      fun ⟨⟨p, q, z⟩, ⟨⟨p', q', z'⟩, ⟨e₁, e₂, e₃⟩, e₄, e₅⟩, ⟨e₆, e₇⟩, e₈⟩ => by
        have e₁ : a = p' := e₁
        have e₂ : c⁻¹ = q' := e₂
        have e₃ : x = z' := e₃
        have e₄ : p'⁻¹ = p := e₄
        have e₅ : (q', z') = (q, z) := e₅
        have e₆ : p = q := e₆
        have e₇ : b = p := e₇
        have e₈ : z = y := e₈
        simp only [Prod.mk.injEq] at e₅
        obtain ⟨rfl, rfl⟩ := e₅
        subst e₁ e₂ e₃ e₄ e₇ e₈
        exact ⟨(a, x), ⟨⟨inv_injective e₆, rfl⟩, rfl⟩, rfl, rfl⟩⟩

/-- Inversion preserves the comultiplication. -/
theorem groupDualInv_δ (X Y : RelObj) :
    (groupDualInv G).app (X ⊗ Y) ≫ δ (groupDual G).monad.toFunctor X Y =
      δ (groupDual G).monad.toFunctor X Y ≫
        ((groupDualInv G).app X ⊗ₘ (groupDualInv G).app Y) :=
  hom_ext fun ⟨m, x, y⟩ ⟨⟨a, x'⟩, b, y'⟩ =>
    ⟨fun ⟨⟨n, z⟩, ⟨h, e⟩, hab, hx, hy⟩ => by
        cases e; cases hx; cases hy
        have hab : a * b = n := hab
        have h : m⁻¹ = n := h
        refine ⟨((a⁻¹, x), b⁻¹, y), ⟨?_, rfl, rfl⟩, ⟨inv_inv a, rfl⟩, inv_inv b, rfl⟩
        change a⁻¹ * b⁻¹ = m
        rw [← mul_inv, hab, ← h, inv_inv],
      fun ⟨⟨⟨c, x₁⟩, d, y₁⟩, ⟨hcd, hx, hy⟩, ⟨hc, e₁⟩, hd, e₂⟩ => by
        cases hx; cases hy; cases e₁; cases e₂
        have hcd : c * d = m := hcd
        have hc : c⁻¹ = a := hc
        have hd : d⁻¹ = b := hd
        refine ⟨(m⁻¹, x, y), ⟨rfl, rfl⟩, ?_, rfl, rfl⟩
        change a * b = m⁻¹
        rw [← hc, ← hd, ← mul_inv, hcd]⟩

/-- Inversion preserves the counit. -/
theorem groupDualInv_counit :
    (groupDualInv G).app (𝟙_ RelObj) ≫ Functor.OplaxMonoidal.η (groupDual G).monad.toFunctor =
      Functor.OplaxMonoidal.η (groupDual G).monad.toFunctor :=
  hom_ext fun ⟨m, u⟩ _ =>
    ⟨fun ⟨⟨n, _⟩, ⟨h, _⟩, hn⟩ => inv_eq_one.1 (Eq.trans h hn),
      fun h => ⟨(m⁻¹, u), ⟨rfl, rfl⟩, inv_eq_one.2 h⟩⟩

/-- Inversion preserves the exchange with all units. -/
theorem groupDualInv_swapUnits (X Y : RelObj) :
    swapUnits G X Y ≫ ((groupDualInv G).app Y ⊗ₘ (groupDualInv G).app X) = swapUnits G X Y :=
  hom_ext fun ⟨x, y⟩ ⟨⟨a, y'⟩, b, x'⟩ =>
    ⟨fun ⟨⟨⟨c, y₁⟩, d, x₁⟩, ⟨e₁, e₂⟩, ⟨_, e₃⟩, _, e₄⟩ => ⟨e₁.trans e₄, e₂.trans e₃⟩,
      fun ⟨e₁, e₂⟩ => ⟨((a⁻¹, y'), b⁻¹, x'), ⟨e₁, e₂⟩, ⟨inv_inv a, rfl⟩, inv_inv b, rfl⟩⟩

end RelMonoid

end CategoryTheory.Monad.HopfMonadSanity
