import Canon.Lemmas.Algebra.IdempotentCorner
import Canon.Lemmas.Bimod.Corner
import Canon.Lemmas.Bimod.Free
import Canon.Lemmas.Bimod.Regular
import Canon.Lemmas.Bimod.RegularModule
import Canon.Lemmas.Bimod.Trivial
import Canon.Lemmas.Bimod.UnitEnd

/-!
# Idempotent elements of a separable algebra

Let `A` be a separable algebra of a monoidal category in which every morphism is von Neumann
regular (for instance a semisimple category).

* `TensorCat.exists_central_full`: for every element `e : 𝟙 ⟶ A` there is a central element
  `c = ∑ x ⊗ y` of `A ⊗ A` with `∑ e x e y = e` (the image under a bimodule map of a regular
  inverse of `a ⊗ a' ↦ a e a'`).
* `TensorCat.exists_primitive_idempotent`: over an algebraically closed field, with
  finite-dimensional spaces of morphisms, below every non-zero idempotent of the form `p · 1`
  for an idempotent endomorphism `p` of the unit object there is a non-zero idempotent
  element `e` with `e A e` reduced to the scalar multiples of `e`.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : Mon C)

/-- The element `c = γ 1` of `A ⊗ A` given by a morphism `γ : A ⟶ A ⊗ (𝟙 ⊗ A)` that commutes
with the left and right multiplications is central, and `∑ e x e y = e` for an element `e`
with `m (γ e) = e`, where `m : a ⊗ a' ↦ a e a'`. -/
private theorem exists_central_full_of_hom (e : 𝟙_ C ⟶ A.X) (γ : A.X ⟶ A.X ⊗ (𝟙_ C ⊗ A.X))
    (hL : μ[A.X] ≫ γ = A.X ◁ γ ≫ (α_ A.X A.X (𝟙_ C ⊗ A.X)).inv ≫ μ[A.X] ▷ (𝟙_ C ⊗ A.X))
    (hR : μ[A.X] ≫ γ = γ ▷ A.X ≫ (α_ A.X (𝟙_ C ⊗ A.X) A.X).hom ≫
      A.X ◁ ((α_ (𝟙_ C) A.X A.X).hom ≫ 𝟙_ C ◁ μ[A.X]))
    (h1 : e ≫ γ ≫ A.X ◁ (e ▷ A.X ≫ μ[A.X]) ≫ μ[A.X] = e) :
    ∃ c : 𝟙_ C ⟶ A.X ⊗ A.X,
      (λ_ A.X).inv ≫ c ▷ A.X ≫ (α_ A.X A.X A.X).hom ≫ A.X ◁ μ[A.X] =
        (ρ_ A.X).inv ≫ A.X ◁ c ≫ (α_ A.X A.X A.X).inv ≫ μ[A.X] ▷ A.X ∧
      c ≫ (mulLeftElt A e ≫ mulRightElt A e) ▷ A.X ≫ μ[A.X] = e := by
  -- `γ` is right multiplication and left multiplication of `γ 1`
  have hr : γ = (λ_ A.X).inv ≫ (η[A.X] ≫ γ) ▷ A.X ≫ (α_ A.X (𝟙_ C ⊗ A.X) A.X).hom ≫
      A.X ◁ ((α_ (𝟙_ C) A.X A.X).hom ≫ 𝟙_ C ◁ μ[A.X]) := by
    rw [comp_whiskerRight, Category.assoc, ← hR, MonObj.one_mul_assoc, Iso.inv_hom_id_assoc]
  have hl : γ = (ρ_ A.X).inv ≫ A.X ◁ (η[A.X] ≫ γ) ≫ (α_ A.X A.X (𝟙_ C ⊗ A.X)).inv ≫
      μ[A.X] ▷ (𝟙_ C ⊗ A.X) := by
    rw [whiskerLeft_comp, Category.assoc, ← hL, MonObj.mul_one_assoc, Iso.inv_hom_id_assoc]
  refine ⟨η[A.X] ≫ γ ≫ A.X ◁ (λ_ A.X).hom, ?_, ?_⟩
  · -- both sides are `γ` followed by the identification `A ⊗ (𝟙 ⊗ A) ≅ A ⊗ A`
    trans γ ≫ A.X ◁ (λ_ A.X).hom
    · conv_rhs => rw [hr]
      simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
      rw [← whiskerLeft_comp A.X (𝟙_ C ◁ μ[A.X]), leftUnitor_naturality]
      monoidal
    · conv_lhs => rw [hl]
      simp only [whiskerLeft_comp, Category.assoc]
      rw [← whisker_exchange, associator_inv_naturality_right_assoc]
  · -- `γ e = e · γ 1`
    have h3 : e ≫ γ = (η[A.X] ≫ γ) ≫ mulLeftElt A e ▷ (𝟙_ C ⊗ A.X) := by
      conv_lhs => rw [hl]
      unfold mulLeftElt
      rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, ← unitors_inv_equal,
        ← leftUnitor_inv_naturality_assoc]
      monoidal
    have h4 : (λ_ A.X).hom ≫ mulLeftElt A e = e ▷ A.X ≫ μ[A.X] := by
      unfold mulLeftElt
      rw [Iso.hom_inv_id_assoc]
    calc (η[A.X] ≫ γ ≫ A.X ◁ (λ_ A.X).hom) ≫ (mulLeftElt A e ≫ mulRightElt A e) ▷ A.X ≫ μ[A.X]
        = η[A.X] ≫ γ ≫ A.X ◁ (λ_ A.X).hom ≫ mulLeftElt A e ▷ A.X ≫
            mulRightElt A e ▷ A.X ≫ μ[A.X] := by
          simp only [comp_whiskerRight, Category.assoc]
      _ = η[A.X] ≫ γ ≫ A.X ◁ (λ_ A.X).hom ≫ mulLeftElt A e ▷ A.X ≫
            A.X ◁ mulLeftElt A e ≫ μ[A.X] := by
          rw [mulRightElt_whiskerRight_mul]
      _ = η[A.X] ≫ γ ≫ mulLeftElt A e ▷ (𝟙_ C ⊗ A.X) ≫ A.X ◁ (e ▷ A.X ≫ μ[A.X]) ≫ μ[A.X] := by
          rw [← h4, whiskerLeft_comp, Category.assoc, whisker_exchange_assoc]
      _ = e := by rw [← reassoc_of% h3, h1]

/-- For an element `e` of a separable algebra `A` of a category in which every
morphism is von Neumann regular, there is a central element `c = ∑ x ⊗ y` of `A ⊗ A` with
`∑ e x e y = e`: take a morphism of bimodules `g` with `m g m = m` for the morphism of
bimodules `m : a ⊗ a' ↦ a e a'` from the free bimodule on the unit object to `A`
(`Bimod.exists_comp_comp_eq`, `Bimod.freeLift`), and `c = g 1`. -/
theorem exists_central_full (hA : IsSeparableAlgebra A.X)
    (hreg : ∀ {X Y : C} (f : X ⟶ Y), ∃ g : Y ⟶ X, f ≫ g ≫ f = f) (e : 𝟙_ C ⟶ A.X) :
    ∃ c : 𝟙_ C ⟶ A.X ⊗ A.X,
      (λ_ A.X).inv ≫ c ▷ A.X ≫ (α_ A.X A.X A.X).hom ≫ A.X ◁ μ[A.X] =
        (ρ_ A.X).inv ≫ A.X ◁ c ≫ (α_ A.X A.X A.X).inv ≫ μ[A.X] ▷ A.X ∧
      c ≫ (mulLeftElt A e ≫ mulRightElt A e) ▷ A.X ≫ μ[A.X] = e := by
  obtain ⟨g, hg⟩ := Bimod.exists_comp_comp_eq hA hA hreg
    (_root_.Bimod.freeLift (M := _root_.Bimod.regular A) e)
  refine exists_central_full_of_hom A e g.hom g.left_act_hom g.right_act_hom ?_
  -- `e = m (g e)` since `m (g (m 1)) = m 1` and `m 1 = e`
  have h5 : _root_.Bimod.freeUnit A A (𝟙_ C) ≫
      (_root_.Bimod.freeLift (M := _root_.Bimod.regular A) e).hom = e :=
    _root_.Bimod.freeUnit_freeLift_hom _
  have h2 := congrArg (fun f => _root_.Bimod.freeUnit A A (𝟙_ C) ≫ f.hom) hg
  simp only [_root_.Bimod.comp_hom'] at h2
  rw [← Category.assoc, h5] at h2
  exact h2

section PrimitiveIdempotent

attribute [local instance] Bimod.homZero Bimod.homAdd Bimod.homNeg Bimod.homSub Bimod.homNSMul
  Bimod.homZSMul Bimod.bimodAddCommGroup Bimod.bimodPreadditive Bimod.homSMul Bimod.bimodLinear

/-- An endomorphism of `A` that commutes with the right action is left multiplication by the
image of the unit. -/
private theorem eq_mulLeftElt_of_mul_comp (g : A.X ⟶ A.X) (hg : μ[A.X] ≫ g = g ▷ A.X ≫ μ[A.X]) :
    g = mulLeftElt A (η[A.X] ≫ g) := by
  unfold mulLeftElt
  rw [comp_whiskerRight, Category.assoc, ← hg, MonObj.one_mul_assoc, Iso.inv_hom_id_assoc]

/-- The action `x ↦ p x` of an endomorphism `p` of the unit object on an object. -/
private def unitAct (p : 𝟙_ C ⟶ 𝟙_ C) (X : C) : X ⟶ X := (λ_ X).inv ≫ p ▷ X ≫ (λ_ X).hom

/-- The action of an endomorphism of the unit object is natural. -/
private theorem unitAct_naturality (p : 𝟙_ C ⟶ 𝟙_ C) {X Y : C} (g : X ⟶ Y) :
    g ≫ unitAct p Y = unitAct p X ≫ g := by
  unfold unitAct
  rw [leftUnitor_inv_naturality_assoc, ← Category.assoc (𝟙_ C ◁ g), whisker_exchange,
    Category.assoc, leftUnitor_naturality, Category.assoc, Category.assoc]

/-- The action of an endomorphism of the unit object on a tensor product is its action on the
first factor. -/
private theorem unitAct_whiskerRight (p : 𝟙_ C ⟶ 𝟙_ C) (X Y : C) :
    unitAct p X ▷ Y = unitAct p (X ⊗ Y) := by
  unfold unitAct
  monoidal

/-- The action of an endomorphism `p` of the unit object on an element `x` is `p ≫ x`. -/
private theorem comp_unitAct (p : 𝟙_ C ⟶ 𝟙_ C) {X : C} (x : 𝟙_ C ⟶ X) :
    x ≫ unitAct p X = p ≫ x := by
  rw [unitAct_naturality]
  unfold unitAct
  rw [unitors_inv_equal, unitors_equal, rightUnitor_naturality, Iso.inv_hom_id_assoc]

/-- The action of a composite of endomorphisms of the unit object is the composite of their
actions. -/
private theorem unitAct_comp (p q : 𝟙_ C ⟶ 𝟙_ C) (X : C) :
    unitAct p X ≫ unitAct q X = unitAct (p ≫ q) X := by
  unfold unitAct
  simp

/-- Let `A` be a separable algebra of a `k`-linear monoidal category with
finite-dimensional spaces of morphisms in which every morphism is von Neumann regular, `k`
algebraically closed, and `p` an idempotent endomorphism of the unit object with `p ≫ η ≠ 0`.
There is a non-zero idempotent element `e` of `A` with `p ≫ e = e` such that every `e x e` is a
scalar multiple of `e`: apply `exists_idempotent_corner_eq_smul` to the algebra of
endomorphisms of `A` as a right module over itself (`Bimod (Mon.trivial C) A`), which is
finite-dimensional and von Neumann regular (`Bimod.exists_comp_comp_eq`), and to its
idempotent `x ↦ p x`. -/
theorem exists_primitive_idempotent (k : Type w) [Field k] [IsAlgClosed k] [Preadditive C]
    [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
    (hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y)) (hA : IsSeparableAlgebra A.X)
    (hreg : ∀ {X Y : C} (f : X ⟶ Y), ∃ g : Y ⟶ X, f ≫ g ≫ f = f)
    (p : 𝟙_ C ⟶ 𝟙_ C) (hp : p ≫ p = p) (hpη : p ≫ η[A.X] ≠ 0) :
    ∃ e : 𝟙_ C ⟶ A.X, (λ_ (𝟙_ C)).inv ≫ (e ⊗ₘ e) ≫ μ[A.X] = e ∧ e ≠ 0 ∧ p ≫ e = e ∧
      ∀ x : 𝟙_ C ⟶ A.X, ∃ t : k, x ≫ mulLeftElt A e ≫ mulRightElt A e = t • e := by
  let Y : Bimod (Mon.trivial C) A := Bimod.rightRegular A
  have : Module.Finite k (Y.X ⟶ Y.X) := hfin _ _
  have : Module.Finite k (End Y) := Bimod.finite_hom k Y Y
  -- left multiplication by an element, as an endomorphism of the right module `A`
  let L : (𝟙_ C ⟶ A.X) → End Y := fun x =>
    { hom := mulLeftElt A x
      left_act_hom := by
        change (λ_ A.X).hom ≫ mulLeftElt A x = 𝟙_ C ◁ mulLeftElt A x ≫ (λ_ A.X).hom
        rw [leftUnitor_naturality]
      right_act_hom := (mulLeftElt_whiskerRight_mul A x).symm }
  -- the action of `p`, as an endomorphism of the right module `A`
  let u : End Y :=
    { hom := unitAct p A.X
      left_act_hom := by
        change (λ_ A.X).hom ≫ unitAct p A.X = 𝟙_ C ◁ unitAct p A.X ≫ (λ_ A.X).hom
        rw [leftUnitor_naturality]
      right_act_hom := by
        change μ[A.X] ≫ unitAct p A.X = unitAct p A.X ▷ A.X ≫ μ[A.X]
        rw [unitAct_naturality, unitAct_whiskerRight] }
  have hu : u * u = u := Bimod.hom_ext _ _ (by
    change unitAct p A.X ≫ unitAct p A.X = unitAct p A.X
    rw [unitAct_comp, hp])
  have hηu : η[A.X] ≫ unitAct p A.X = p ≫ η[A.X] := comp_unitAct p η[A.X]
  have hu0 : u ≠ 0 := by
    intro h0
    apply hpη
    have h1 : unitAct p A.X = 0 := congrArg Bimod.Hom.hom h0
    rw [← hηu, h1, comp_zero]
  have hregS : ∀ x : End Y, ∃ y : End Y, x * y * x = x := by
    intro x
    obtain ⟨g, hg⟩ := Bimod.exists_comp_comp_eq isSeparableAlgebra_trivial hA hreg x
    exact ⟨g, hg⟩
  obtain ⟨f, hff, hf0, -, hfu, hcorner⟩ :=
    exists_idempotent_corner_eq_smul k (End Y) hregS u hu hu0
  -- the underlying morphism of `f`, and what is known about it
  obtain ⟨g, hgact, hgg, hg0, hug, hcor⟩ : ∃ g : A.X ⟶ A.X,
      μ[A.X] ≫ g = g ▷ A.X ≫ μ[A.X] ∧ g ≫ g = g ∧ g ≠ 0 ∧ unitAct p A.X ≫ g = g ∧
        ∀ x : 𝟙_ C ⟶ A.X, ∃ t : k, g ≫ mulLeftElt A x ≫ g = t • g :=
    ⟨f.hom, f.right_act_hom, congrArg Bimod.Hom.hom hff, fun h => hf0 (Bimod.hom_ext _ _ h),
      congrArg Bimod.Hom.hom hfu, fun x => by
        obtain ⟨t, ht⟩ := hcorner (L x)
        exact ⟨t, congrArg Bimod.Hom.hom ht⟩⟩
  have hgL : g = mulLeftElt A (η[A.X] ≫ g) := eq_mulLeftElt_of_mul_comp A g hgact
  refine ⟨η[A.X] ≫ g, ?_, ?_, ?_, ?_⟩
  · rw [← comp_mulLeftElt, ← hgL, Category.assoc, hgg]
  · intro h0
    apply hg0
    rw [hgL, h0]
    unfold mulLeftElt
    rw [MonoidalPreadditive.zero_whiskerRight, zero_comp, comp_zero]
  · rw [← Category.assoc, ← hηu, Category.assoc, hug]
  · intro x
    obtain ⟨t, ht⟩ := hcor x
    refine ⟨t, ?_⟩
    calc x ≫ mulLeftElt A (η[A.X] ≫ g) ≫ mulRightElt A (η[A.X] ≫ g)
        = x ≫ mulRightElt A (η[A.X] ≫ g) ≫ mulLeftElt A (η[A.X] ≫ g) := by
          rw [← mulLeftElt_comp_mulRightElt]
      _ = (η[A.X] ≫ g) ≫ mulLeftElt A x ≫ mulLeftElt A (η[A.X] ≫ g) := by
          rw [← Category.assoc, comp_mulRightElt, ← comp_mulLeftElt, Category.assoc]
      _ = η[A.X] ≫ g ≫ mulLeftElt A x ≫ g := by rw [← hgL, Category.assoc]
      _ = t • (η[A.X] ≫ g) := by rw [ht, Linear.comp_smul]

end PrimitiveIdempotent

end TensorCat
