import Canon.AlgebraicTopology.TQFT.FiniteGauge.LevelLineBundle

open CategoryTheory Groupoid
open scoped TensorProduct

noncomputable section

namespace LevelLineBundleSanity

/-- `x ↦ x/2 mod 1`. -/
def toC2 : ℤ →+ AddCircle (1 : ℝ) :=
  AddMonoidHom.mk' (fun x => (((x : ℝ) / 2 : ℝ) : AddCircle (1 : ℝ))) fun x y => by
    rw [← AddCircle.coe_add]; congr 1; push_cast; ring

/-- `x ↦ x/3 mod 1`. -/
def toC3 : ℤ →+ AddCircle (1 : ℝ) :=
  AddMonoidHom.mk' (fun x => (((x : ℝ) / 3 : ℝ) : AddCircle (1 : ℝ))) fun x y => by
    rw [← AddCircle.coe_add]; congr 1; push_cast; ring

theorem toC2_eq_zero {x : ℤ} (h : 2 ∣ x) : toC2 x = 0 := by
  obtain ⟨m, rfl⟩ := h
  show ((((2 * m : ℤ) : ℝ) / 2 : ℝ) : AddCircle (1 : ℝ)) = 0
  rw [AddCircle.coe_eq_zero_iff]
  exact ⟨m, by rw [zsmul_eq_mul, mul_one]; push_cast; ring⟩

theorem toC3_eq_zero {x : ℤ} (h : 3 ∣ x) : toC3 x = 0 := by
  obtain ⟨m, rfl⟩ := h
  show ((((3 * m : ℤ) : ℝ) / 3 : ℝ) : AddCircle (1 : ℝ)) = 0
  rw [AddCircle.coe_eq_zero_iff]
  exact ⟨m, by rw [zsmul_eq_mul, mul_one]; push_cast; ring⟩

/-- `2 ω(a, b, c) = abc ∈ ℤ` on the representatives `0, 1` of `ℤ/2`. -/
def cochain2 (a b c : ZMod 2) : ℤ := a.val * b.val * c.val

theorem cochain2_cocycle : ∀ p q r s : ZMod 2, 2 ∣ cochain2 q r s - cochain2 (p + q) r s +
    cochain2 p (q + r) s - cochain2 p q (r + s) + cochain2 p q r := by decide

theorem cochain2_zero_left : ∀ b c : ZMod 2, cochain2 0 b c = 0 := by decide

theorem cochain2_zero_mid : ∀ a c : ZMod 2, cochain2 a 0 c = 0 := by decide

theorem cochain2_zero_right : ∀ a b : ZMod 2, cochain2 a b 0 = 0 := by decide

/-- The carry `⌊(b + c)/3⌋ ∈ {0, 1}` of the representatives `0, 1, 2` of `ℤ/3`. -/
def carry3 (b c : ZMod 3) : ℤ := if 3 ≤ b.val + c.val then 1 else 0

/-- `3 ω(a, b, c) = a ⌊(b + c)/3⌋ ∈ ℤ`. -/
def cochain3 (a b c : ZMod 3) : ℤ := a.val * carry3 b c

theorem cochain3_cocycle : ∀ p q r s : ZMod 3, 3 ∣ cochain3 q r s - cochain3 (p + q) r s +
    cochain3 p (q + r) s - cochain3 p q (r + s) + cochain3 p q r := by decide

theorem cochain3_zero_left : ∀ b c : ZMod 3, cochain3 0 b c = 0 := by decide

theorem cochain3_zero_mid : ∀ a c : ZMod 3, cochain3 a 0 c = 0 := by decide

theorem cochain3_zero_right : ∀ a b : ZMod 3, cochain3 a b 0 = 0 := by decide

/-- The semion level `ω(a, b, c) = abc/2 mod 1` on `ℤ/2` (the generator of `H³(ℤ/2; ℝ/ℤ)`). -/
def semionLevel : ChernSimons.Level (Multiplicative (ZMod 2)) where
  ω p q r := toC2 (cochain2 p.toAdd q.toAdd r.toAdd)
  cocycle p q r s := by
    have h := toC2_eq_zero (cochain2_cocycle p.toAdd q.toAdd r.toAdd s.toAdd)
    rw [map_add, map_sub, map_add, map_sub] at h
    simpa only [toAdd_mul] using h
  one_left q r := by rw [toAdd_one, cochain2_zero_left, map_zero]
  one_mid p r := by rw [toAdd_one, cochain2_zero_mid, map_zero]
  one_right p q := by rw [toAdd_one, cochain2_zero_right, map_zero]

/-- The generator `ω(a, b, c) = a ⌊(b + c)/3⌋/3 mod 1` of `H³(ℤ/3; ℝ/ℤ)`. -/
def level3 : ChernSimons.Level (Multiplicative (ZMod 3)) where
  ω p q r := toC3 (cochain3 p.toAdd q.toAdd r.toAdd)
  cocycle p q r s := by
    have h := toC3_eq_zero (cochain3_cocycle p.toAdd q.toAdd r.toAdd s.toAdd)
    rw [map_add, map_sub, map_add, map_sub] at h
    simpa only [toAdd_mul] using h
  one_left q r := by rw [toAdd_one, cochain3_zero_left, map_zero]
  one_mid p r := by rw [toAdd_one, cochain3_zero_mid, map_zero]
  one_right p q := by rw [toAdd_one, cochain3_zero_right, map_zero]

/-- The zero level on a group. -/
def zeroLevel (Γ : Type) [Group Γ] : ChernSimons.Level Γ where
  ω _ _ _ := 0
  cocycle _ _ _ _ := by simp only [sub_self, add_zero]
  one_left _ _ := rfl
  one_mid _ _ := rfl
  one_right _ _ := rfl

/-- The generator of `ℤ/2`, written multiplicatively. -/
def g2 : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1

/-- The generator of `ℤ/3`, written multiplicatively. -/
def g3 : Multiplicative (ZMod 3) := Multiplicative.ofAdd 1

/-- The object `x` of `ConjGroupoid A`. -/
def pt {A : Type} [Group A] (x : A) : ConjGroupoid A := ⟨(), x⟩

/-- The morphism `⟨x, a⟩ : x ⟶ axa⁻¹ = x` of `ConjGroupoid A`, `A` commutative. -/
def loop {A : Type} [CommGroup A] (x a : A) : pt x ⟶ pt x :=
  ⟨ConjAct.toConjAct a, show ConjAct.toConjAct a • x = x by
    rw [ConjAct.toConjAct_smul, mul_comm a x, mul_inv_cancel_right]⟩

/-- The holonomy pairs `⟨x, g⟩` parametrize the morphisms of `ConjGroupoid Γ`. -/
def conjGroupoidHomEquiv (Γ : Type) [Group Γ] : (Σ X Y : ConjGroupoid Γ, X ⟶ Y) ≃ Γ × Γ where
  toFun f := (f.1.2, ConjAct.ofConjAct f.2.2.1)
  invFun p := ⟨⟨(), p.1⟩, ⟨(), ConjAct.toConjAct p.2 • p.1⟩, ⟨ConjAct.toConjAct p.2, rfl⟩⟩
  left_inv := by
    rintro ⟨⟨⟨⟩, x⟩, ⟨⟨⟩, y⟩, ⟨g, hg⟩⟩
    change ConjAct Γ at g
    change @HSMul.hSMul (ConjAct Γ) Γ Γ _ g x = y at hg
    subst hg
    rfl
  right_inv _ := rfl

theorem semion_omega : semionLevel.ω g2 g2 g2 = toC2 1 := congrArg toC2 (by decide)

theorem semion_transgression : semionLevel.transgression g2 g2 g2 = -toC2 1 := by
  have e₁ : g2 * g2 * g2⁻¹ = g2 := mul_inv_cancel_right g2 g2
  have e₂ : g2 * g2 * g2 * (g2 * g2)⁻¹ = g2 := mul_inv_eq_of_eq_mul (mul_assoc g2 g2 g2)
  rw [ChernSimons.Level.transgression, e₁, e₂, semion_omega, sub_self, zero_sub]

theorem toCircle_neg_half : ((AddCircle.toCircle (-toC2 1) : Circle) : ℂ) = -1 := by
  change ((AddCircle.toCircle (-(((((1 : ℤ) : ℝ) / 2 : ℝ)) : AddCircle (1 : ℝ))) : Circle) : ℂ) =
    -1
  rw [← AddCircle.coe_neg, AddCircle.toCircle_apply_mk, Circle.coe_exp,
    show (2 * Real.pi / 1 * -(((1 : ℤ) : ℝ) / 2) : ℝ) = -Real.pi by push_cast; ring,
    Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

theorem level3_omega : level3.ω g3 (g3 * g3) g3 = toC3 1 := congrArg toC3 (by decide)

theorem level3_transgression :
    level3.transgression g3 g3 (g3 * g3) = ((-1 / 3 : ℝ) : AddCircle (1 : ℝ)) := by
  have e₁ : g3 * g3 * g3 * (g3 * g3)⁻¹ = g3 := by
    rw [mul_comm (g3 * g3) g3, mul_inv_cancel_right]
  have e₂ : g3 * (g3 * g3) * g3 * (g3 * (g3 * g3))⁻¹ = g3 := by
    rw [mul_comm (g3 * (g3 * g3)) g3, mul_inv_cancel_right]
  rw [ChernSimons.Level.transgression, e₁, e₂, sub_self, zero_sub, level3_omega]
  change -(((((1 : ℤ) : ℝ) / 3 : ℝ)) : AddCircle (1 : ℝ)) = _
  rw [← AddCircle.coe_neg]
  congr 1
  push_cast
  ring

/-- The product of `A*` on two dual basis vectors: `(φ δ_f)(ψ δ_g) = (φ ⊗ ψ) ∘ (L_f ⊗ L_g ≅
L_{f ≫ g})⁻¹` placed at `f ≫ g`, for any multiplicative line bundle `K`. -/
theorem dualMul_single {N : Type} [Groupoid.{0} N] [Fintype N] [DecidableEq N]
    [∀ X Y : N, Fintype (X ⟶ Y)] [∀ X Y : N, DecidableEq (X ⟶ Y)]
    (K : Groupoid.MultiplicativeLineBundle.{0, 0, 0} N) {X Y Z : N} (f : X ⟶ Y) (g : Y ⟶ Z)
    (φ : Module.Dual ℂ (K.line f)) (ψ : Module.Dual ℂ (K.line g)) :
    K.dualMul (Pi.single ⟨X, Y, f⟩ φ) (Pi.single ⟨Y, Z, g⟩ ψ) =
      Pi.single (⟨X, Z, f ≫ g⟩ : Σ X Y : N, X ⟶ Y)
        ((TensorProduct.lid ℂ ℂ).toLinearMap ∘ₗ TensorProduct.map φ ψ ∘ₗ
          (K.mul rfl).symm.toLinearMap) := by
  rw [MultiplicativeLineBundle.dualMul, LinearMap.sum_apply, LinearMap.sum_apply,
    Finset.sum_eq_single ⟨X, Y, Z, (f, g)⟩]
  · simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.proj_apply,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.single_apply, Pi.single_eq_same]
    exact congrArg (Pi.single _) (LinearMap.ext fun _ => rfl)
  · rintro ⟨X', Y', Z', f', g'⟩ _ hp
    by_cases h1 : (⟨X', Y', f'⟩ : Σ X Y : N, X ⟶ Y) = ⟨X, Y, f⟩
    · by_cases h2 : (⟨Y', Z', g'⟩ : Σ X Y : N, X ⟶ Y) = ⟨Y, Z, g⟩
      · exfalso
        apply hp
        cases h1
        cases h2
        rfl
      · simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.proj_apply,
          Pi.single_eq_of_ne h2, map_zero]
    · simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.proj_apply,
        Pi.single_eq_of_ne h1, map_zero, LinearMap.zero_apply]
  · intro h
    exact absurd (Finset.mem_univ _) h

open DijkgraafWitten

/-- Characterisation (the formula of the gluing): for a cocycle `ω` the isometry
`L⟨x, g₁⟩ ⊗ L⟨g₁xg₁⁻¹, g₂⟩ → L⟨x, g₂g₁⟩` of `DijkgraafWitten.circleLineBundle` is
`a ⊗ b ↦ e^{2πiτ}·a·b` with
`τ = ω(g₂, g₁xg₁⁻¹, g₁) - ω(g₂g₁x(g₂g₁)⁻¹, g₂, g₁) - ω(g₂, g₁, x)`. -/
theorem circleLineBundle_mul_apply {Γ : Type} [Group Γ] (ω : Γ → Γ → Γ → AddCircle (1 : ℝ))
    (hω : ∀ p q r s, ω q r s - ω (p * q) r s + ω p (q * r) s - ω p q (r * s) + ω p q r = 0)
    {x y z : ConjGroupoid Γ} (f : x ⟶ y) (g : y ⟶ z) (a b : ℂ) :
    @id ℂ ((circleLineBundle ω hω).mul (rfl : f ≫ g = f ≫ g) (a ⊗ₜ b)) =
      ((AddCircle.toCircle
        (ω (ConjAct.ofConjAct g.val)
            (ConjAct.ofConjAct f.val * x.back * (ConjAct.ofConjAct f.val)⁻¹)
            (ConjAct.ofConjAct f.val) -
          ω (ConjAct.ofConjAct g.val * ConjAct.ofConjAct f.val * x.back *
              (ConjAct.ofConjAct g.val * ConjAct.ofConjAct f.val)⁻¹)
            (ConjAct.ofConjAct g.val) (ConjAct.ofConjAct f.val) -
          ω (ConjAct.ofConjAct g.val) (ConjAct.ofConjAct f.val) x.back) : Circle) : ℂ) *
        (a * b) :=
  rfl

/-- Link (the bundle of a level): `ℓ.loopLineBundle` is `DijkgraafWitten.circleLineBundle` of
the cocycle of the level. -/
theorem level_loopLineBundle {Γ : Type} [Group Γ] (ℓ : ChernSimons.Level Γ) :
    ℓ.loopLineBundle = circleLineBundle ℓ.ω ℓ.cocycle :=
  rfl

/-- Link (the transgression of a level): for the cocycle of a level the isometry
`L⟨x,g₁⟩ ⊗ L⟨g₁xg₁⁻¹,g₂⟩ → L⟨x,g₂g₁⟩` is `a ⊗ b ↦ e^{2πiτ}·a·b` with
`τ = ℓ.transgression x g₂ g₁`, the later morphism in the middle slot.
Catalogue: qt-con-circle-line-bundle-of-a-finite-gauge-level. -/
theorem circleLineBundle_mul_tmul {Γ : Type} [Group Γ] (ℓ : ChernSimons.Level Γ)
    {x y z : ConjGroupoid Γ} (f : x ⟶ y) (g : y ⟶ z) (a b : ℂ) :
    @id ℂ ((circleLineBundle ℓ.ω ℓ.cocycle).mul (rfl : f ≫ g = f ≫ g) (a ⊗ₜ b)) =
      ((AddCircle.toCircle (ℓ.transgression x.back (ConjAct.ofConjAct g.val)
        (ConjAct.ofConjAct f.val)) : Circle) : ℂ) * (a * b) :=
  rfl

/-- Link (the line bundle `ℓ.conjugationLine` over the conjugation groupoid): the gluing phase of
the circle line bundle of the cocycle of a level at `⟨x, g₁⟩`, `⟨g₁xg₁⁻¹, g₂⟩` is the value
`b_x(g₂, g₁)` of the coordinate cocycle of `ℓ.conjugationLine`. -/
theorem circleLineBundle_mul_eq_conjugationLine {Γ : Type} [Group Γ] (ℓ : ChernSimons.Level Γ)
    {x y z : ConjGroupoid Γ} (f : x ⟶ y) (g : y ⟶ z) (a b : ℂ) :
    @id ℂ ((circleLineBundle ℓ.ω ℓ.cocycle).mul (rfl : f ≫ g = f ≫ g) (a ⊗ₜ b)) =
      (ℓ.conjugationLine.b x.back g.val f.val : ℂ) * (a * b) :=
  rfl

/-- Value (FQ (3.12)): the unit vector of the line `L⟨x, e⟩` is the vector that the gluing
`L⟨x, e⟩ ⊗ L⟨x, e⟩ → L⟨x, e⟩` fixes, for every cocycle. -/
theorem circleLineBundle_mul_unit {Γ : Type} [Group Γ] (ω : Γ → Γ → Γ → AddCircle (1 : ℝ))
    (hω : ∀ p q r s, ω q r s - ω (p * q) r s + ω p (q * r) s - ω p q (r * s) + ω p q r = 0)
    (x : ConjGroupoid Γ) :
    (circleLineBundle ω hω).mul (Category.id_comp (𝟙 x))
        ((circleLineBundle ω hω).unit x ⊗ₜ (circleLineBundle ω hω).unit x) =
      (circleLineBundle ω hω).unit x :=
  (circleLineBundle ω hω).mul_unit_left (𝟙 x) _

/-- Value (the unit vectors of a normalised cocycle): when `ω` vanishes as soon as its middle
argument is `1`, the unit vector of every line `L⟨x, e⟩` is `1`. -/
theorem circleLineBundle_unit {Γ : Type} [Group Γ] (ω : Γ → Γ → Γ → AddCircle (1 : ℝ))
    (hω : ∀ p q r s, ω q r s - ω (p * q) r s + ω p (q * r) s - ω p q (r * s) + ω p q r = 0)
    (hω₁ : ∀ p r, ω p 1 r = 0) (x : ConjGroupoid Γ) :
    @id ℂ ((circleLineBundle ω hω).unit x) = 1 := by
  have h1 : ∀ q r, ω 1 q r = 0 := fun q r => by
    have h := hω 1 1 q r
    rwa [one_mul, one_mul, sub_self, zero_add, hω₁, hω₁, sub_zero, add_zero] at h
  change ((AddCircle.toCircle (-(ω 1 (1 * x.back * 1⁻¹) 1 - ω (1 * 1 * x.back * (1 * 1)⁻¹) 1 1 -
    ω 1 1 x.back)) : Circle) : ℂ) = 1
  rw [h1, hω₁, hω₁, sub_self, sub_self, neg_zero, AddCircle.toCircle_zero, Circle.coe_one]

/-- `2 ω(a, b, c) = [b + c = 0] - [b = 0] ∈ ℤ`: twice the coboundary of the cochain
`(a, b) ↦ [b = 0]/2` on `ℤ/2`, which is not `0` at `(0, 0, 1)`. -/
def bdry2 (_ b c : ZMod 2) : ℤ := (if b + c = 0 then 1 else 0) - if b = 0 then 1 else 0

theorem bdry2_cocycle : ∀ p q r s : ZMod 2, 2 ∣ bdry2 q r s - bdry2 (p + q) r s +
    bdry2 p (q + r) s - bdry2 p q (r + s) + bdry2 p q r := by decide

/-- Value (the unit vectors of a cocycle which is not normalised): for the coboundary
`ω(a, b, c) = ([b + c = 0] - [b = 0])/2` on `ℤ/2`, whose value at `(0, 0, 1)` is `1/2`, the unit
vector of the line `L⟨g, e⟩` is `-1`, the vector that the gluing `a ⊗ b ↦ -ab` there fixes. -/
theorem circleLineBundle_unit_coboundary :
    @id ℂ ((circleLineBundle (Γ := Multiplicative (ZMod 2))
      (fun p q r => toC2 (bdry2 p.toAdd q.toAdd r.toAdd)) (fun p q r s => by
        have h := toC2_eq_zero (bdry2_cocycle p.toAdd q.toAdd r.toAdd s.toAdd)
        rw [map_add, map_sub, map_add, map_sub] at h
        simpa only [toAdd_mul] using h)).unit (pt g2)) = -1 := by
  change ((AddCircle.toCircle (-(toC2 (bdry2 (1 : Multiplicative (ZMod 2)).toAdd
      (1 * g2 * 1⁻¹ : Multiplicative (ZMod 2)).toAdd (1 : Multiplicative (ZMod 2)).toAdd) -
    toC2 (bdry2 (1 * 1 * g2 * (1 * 1)⁻¹ : Multiplicative (ZMod 2)).toAdd
      (1 : Multiplicative (ZMod 2)).toAdd (1 : Multiplicative (ZMod 2)).toAdd) -
    toC2 (bdry2 (1 : Multiplicative (ZMod 2)).toAdd (1 : Multiplicative (ZMod 2)).toAdd
      g2.toAdd))) : Circle) : ℂ) = -1
  have e₁ : bdry2 (1 : Multiplicative (ZMod 2)).toAdd
      (1 * g2 * 1⁻¹ : Multiplicative (ZMod 2)).toAdd (1 : Multiplicative (ZMod 2)).toAdd = 0 := by
    decide
  have e₂ : bdry2 (1 * 1 * g2 * (1 * 1)⁻¹ : Multiplicative (ZMod 2)).toAdd
      (1 : Multiplicative (ZMod 2)).toAdd (1 : Multiplicative (ZMod 2)).toAdd = 0 := by
    decide
  have e₃ : bdry2 (1 : Multiplicative (ZMod 2)).toAdd (1 : Multiplicative (ZMod 2)).toAdd
      g2.toAdd = -1 := by
    decide
  rw [e₁, e₂, e₃, map_zero, sub_zero, zero_sub, map_neg, neg_neg]
  exact toCircle_neg_half

/-- The phase `e^{2πi(β(g, x) - β(gxg⁻¹, g))}` of a function `β` of two group elements at the
holonomy pair `⟨x, g⟩`, a morphism `x ⟶ gxg⁻¹` of `ConjGroupoid Γ`. -/
def cochainPhase {Γ : Type} [Group Γ] (β : Γ → Γ → AddCircle (1 : ℝ)) {x y : ConjGroupoid Γ}
    (f : x ⟶ y) : ℂ :=
  ((AddCircle.toCircle (β (ConjAct.ofConjAct f.val) x.back - β y.back (ConjAct.ofConjAct f.val)) :
    Circle) : ℂ)

/-- The prism value of `ω + δβ` is the prism value of `ω` plus the coboundary, on the
conjugation groupoid, of `⟨x, g⟩ ↦ β(gxg⁻¹, g) - β(g, x)`. -/
theorem loopTransgression_add_coboundary {Γ : Type} [Group Γ]
    (ω : Γ → Γ → Γ → AddCircle (1 : ℝ)) (β : Γ → Γ → AddCircle (1 : ℝ)) (x g₂ g₁ : Γ) :
    loopTransgression (fun p q r => ω p q r + (β q r - β (p * q) r + β p (q * r) - β p q))
        x g₂ g₁ =
      loopTransgression ω x g₂ g₁ + ((β (g₁ * x * g₁⁻¹) g₁ - β g₁ x) +
        (β (g₂ * g₁ * x * (g₂ * g₁)⁻¹) g₂ - β g₂ (g₁ * x * g₁⁻¹)) -
        (β (g₂ * g₁ * x * (g₂ * g₁)⁻¹) (g₂ * g₁) - β (g₂ * g₁) x)) := by
  simp only [loopTransgression, mul_assoc, mul_inv_rev, inv_mul_cancel, mul_one]
  abel

/-- Characterisation (the representative of the class and the trivialisations are harmless):
when the cocycle `ω` is changed by the coboundary of a function `β` of two group elements, the
bundle changes by an isomorphism.  Rescaling the line of each holonomy pair `⟨x, g⟩` by the
phase `e^{2πi(β(g, x) - β(gxg⁻¹, g))}`, an isometry, carries the gluing of `ω` to the gluing of
`ω + δβ`. -/
theorem circleLineBundle_mul_of_cohomologous {Γ : Type} [Group Γ]
    (ω ω' : Γ → Γ → Γ → AddCircle (1 : ℝ))
    (hω : ∀ p q r s, ω q r s - ω (p * q) r s + ω p (q * r) s - ω p q (r * s) + ω p q r = 0)
    (hω' : ∀ p q r s, ω' q r s - ω' (p * q) r s + ω' p (q * r) s - ω' p q (r * s) + ω' p q r = 0)
    (β : Γ → Γ → AddCircle (1 : ℝ))
    (h : ∀ p q r, ω' p q r = ω p q r + (β q r - β (p * q) r + β p (q * r) - β p q))
    {x y z : ConjGroupoid Γ} (f : x ⟶ y) (g : y ⟶ z) (a b : ℂ) :
    @id ℂ ((circleLineBundle ω' hω').mul (rfl : f ≫ g = f ≫ g)
        ((cochainPhase β f * a) ⊗ₜ (cochainPhase β g * b))) =
      cochainPhase β (f ≫ g) *
        @id ℂ ((circleLineBundle ω hω).mul (rfl : f ≫ g = f ≫ g) (a ⊗ₜ b)) := by
  obtain rfl : ω' = fun p q r => ω p q r + (β q r - β (p * q) r + β p (q * r) - β p q) :=
    funext fun p => funext fun q => funext fun r => h p q r
  have hy : y.back = ConjAct.ofConjAct f.val * x.back * (ConjAct.ofConjAct f.val)⁻¹ :=
    (show (show ConjAct Γ from f.val) • x.back = y.back from f.2).symm.trans
      (ConjAct.smul_def _ _)
  have hz : z.back = ConjAct.ofConjAct g.val * y.back * (ConjAct.ofConjAct g.val)⁻¹ :=
    (show (show ConjAct Γ from g.val) • y.back = z.back from g.2).symm.trans
      (ConjAct.smul_def _ _)
  have key : loopTransgression
        (fun p q r => ω p q r + (β q r - β (p * q) r + β p (q * r) - β p q)) x.back
        (ConjAct.ofConjAct g.val) (ConjAct.ofConjAct f.val) +
      (β (ConjAct.ofConjAct f.val) x.back - β y.back (ConjAct.ofConjAct f.val)) +
      (β (ConjAct.ofConjAct g.val) y.back - β z.back (ConjAct.ofConjAct g.val)) =
      (β (ConjAct.ofConjAct g.val * ConjAct.ofConjAct f.val) x.back -
        β z.back (ConjAct.ofConjAct g.val * ConjAct.ofConjAct f.val)) +
      loopTransgression ω x.back (ConjAct.ofConjAct g.val) (ConjAct.ofConjAct f.val) := by
    rw [loopTransgression_add_coboundary, hz, hy]
    simp only [mul_assoc, mul_inv_rev]
    abel
  have key' := congrArg (fun t => ((AddCircle.toCircle t : Circle) : ℂ)) key
  simp only [AddCircle.toCircle_add, Circle.coe_mul] at key'
  change ((AddCircle.toCircle (loopTransgression
      (fun p q r => ω p q r + (β q r - β (p * q) r + β p (q * r) - β p q)) x.back
      (ConjAct.ofConjAct g.val) (ConjAct.ofConjAct f.val)) : Circle) : ℂ) *
      ((((AddCircle.toCircle (β (ConjAct.ofConjAct f.val) x.back -
        β y.back (ConjAct.ofConjAct f.val)) : Circle) : ℂ) * a) *
      (((AddCircle.toCircle (β (ConjAct.ofConjAct g.val) y.back -
        β z.back (ConjAct.ofConjAct g.val)) : Circle) : ℂ) * b)) =
    ((AddCircle.toCircle (β (ConjAct.ofConjAct g.val * ConjAct.ofConjAct f.val) x.back -
        β z.back (ConjAct.ofConjAct g.val * ConjAct.ofConjAct f.val)) : Circle) : ℂ) *
      (((AddCircle.toCircle (loopTransgression ω x.back (ConjAct.ofConjAct g.val)
        (ConjAct.ofConjAct f.val)) : Circle) : ℂ) * (a * b))
  linear_combination (a * b) * key'

/-- Characterisation (the unit vectors follow): under the same rescaling the unit vector of
the line over `⟨x, e⟩` for `ω` goes to the unit vector for `ω + δβ`. -/
theorem circleLineBundle_unit_of_cohomologous {Γ : Type} [Group Γ]
    (ω ω' : Γ → Γ → Γ → AddCircle (1 : ℝ))
    (hω : ∀ p q r s, ω q r s - ω (p * q) r s + ω p (q * r) s - ω p q (r * s) + ω p q r = 0)
    (hω' : ∀ p q r s, ω' q r s - ω' (p * q) r s + ω' p (q * r) s - ω' p q (r * s) + ω' p q r = 0)
    (β : Γ → Γ → AddCircle (1 : ℝ))
    (h : ∀ p q r, ω' p q r = ω p q r + (β q r - β (p * q) r + β p (q * r) - β p q))
    (x : ConjGroupoid Γ) :
    @id ℂ ((circleLineBundle ω' hω').unit x) =
      cochainPhase β (𝟙 x) * @id ℂ ((circleLineBundle ω hω).unit x) := by
  obtain rfl : ω' = fun p q r => ω p q r + (β q r - β (p * q) r + β p (q * r) - β p q) :=
    funext fun p => funext fun q => funext fun r => h p q r
  have key : -loopTransgression
        (fun p q r => ω p q r + (β q r - β (p * q) r + β p (q * r) - β p q)) x.back 1 1 =
      (β 1 x.back - β x.back 1) + -loopTransgression ω x.back 1 1 := by
    rw [loopTransgression_add_coboundary]
    simp only [one_mul, mul_one, inv_one]
    abel
  have key' := congrArg (fun t => ((AddCircle.toCircle t : Circle) : ℂ)) key
  simp only [AddCircle.toCircle_add, Circle.coe_mul] at key'
  exact key'

/-- Test (the double semion sign): for `ω(a, b, c) = abc/2` on `ℤ/2`, at the object `g` and
the morphism `g` twice, `mul (a ⊗ b) = -ab` in `L⟨g,1⟩` (the transgression at `g, g, g` is
`-1/2`). The trivial bundle gives `+ab`.
Catalogue: qt-con-circle-line-bundle-of-a-finite-gauge-level. -/
theorem circleLineBundle_semion (a b : ℂ) :
    @id ℂ ((circleLineBundle semionLevel.ω semionLevel.cocycle).mul
      (rfl : loop g2 g2 ≫ loop g2 g2 = _) (a ⊗ₜ b)) = -(a * b) := by
  rw [circleLineBundle_mul_tmul]
  change ((AddCircle.toCircle (semionLevel.transgression g2 g2 g2) : Circle) : ℂ) * (a * b) = _
  rw [semion_transgression, toCircle_neg_half, neg_one_mul]

/-- Degenerate (the zero cocycle): for `ω = 0` the gluing is `a ⊗ b ↦ ab`, the gluing
`TensorProduct.lid` of the trivial line bundle, on every group.
Catalogue: qt-con-circle-line-bundle-of-a-finite-gauge-level. -/
theorem circleLineBundle_zeroLevel {Γ : Type} [Group Γ] {x y z : ConjGroupoid Γ} (f : x ⟶ y)
    (g : y ⟶ z) (a b : ℂ) :
    @id ℂ ((circleLineBundle (zeroLevel Γ).ω (zeroLevel Γ).cocycle).mul
      (rfl : f ≫ g = f ≫ g) (a ⊗ₜ b)) = TensorProduct.lid ℂ ℂ (a ⊗ₜ b) := by
  rw [circleLineBundle_mul_tmul, TensorProduct.lid_tmul, smul_eq_mul]
  simp only [ChernSimons.Level.transgression, zeroLevel, sub_self, AddCircle.toCircle_zero,
    Circle.coe_one, one_mul]

/-- `2 ω(a, b, c) = a₁b₂c₃ ∈ ℤ` on the representatives `0, 1` of the coordinates of
`(ℤ/2)³`. -/
def typeThreeCochain (a b c : ZMod 2 × ZMod 2 × ZMod 2) : ℤ := a.1.val * b.2.1.val * c.2.2.val

theorem typeThreeCochain_cocycle (p q r s : ZMod 2 × ZMod 2 × ZMod 2) :
    2 ∣ typeThreeCochain q r s - typeThreeCochain (p + q) r s + typeThreeCochain p (q + r) s -
      typeThreeCochain p q (r + s) + typeThreeCochain p q r := by
  have key : ∀ p1 q1 q2 r2 r3 s3 : ZMod 2, (2 : ℤ) ∣ q1.val * r2.val * s3.val -
      (p1 + q1).val * r2.val * s3.val + p1.val * (q2 + r2).val * s3.val -
      p1.val * q2.val * (r3 + s3).val + p1.val * q2.val * r3.val := by decide
  exact key p.1 q.1 q.2.1 r.2.1 r.2.2 s.2.2

/-- The cocycle `ω(a, b, c) = a₁b₂c₃/2 mod 1` on `(ℤ/2)³`, of type III. -/
def typeThreeCocycle (p q r : Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)) : AddCircle (1 : ℝ) :=
  toC2 (typeThreeCochain p.toAdd q.toAdd r.toAdd)

theorem typeThreeCocycle_cocycle (p q r s : Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)) :
    typeThreeCocycle q r s - typeThreeCocycle (p * q) r s + typeThreeCocycle p (q * r) s -
      typeThreeCocycle p q (r * s) + typeThreeCocycle p q r = 0 := by
  have h := toC2_eq_zero (typeThreeCochain_cocycle p.toAdd q.toAdd r.toAdd s.toAdd)
  rw [map_add, map_sub, map_add, map_sub] at h
  simpa only [typeThreeCocycle, toAdd_mul] using h

/-- The first generator of `(ℤ/2)³`, written multiplicatively. -/
def gen1 : Multiplicative (ZMod 2 × ZMod 2 × ZMod 2) := Multiplicative.ofAdd (1, 0, 0)

/-- The second generator of `(ℤ/2)³`, written multiplicatively. -/
def gen2 : Multiplicative (ZMod 2 × ZMod 2 × ZMod 2) := Multiplicative.ofAdd (0, 1, 0)

/-- The third generator of `(ℤ/2)³`, written multiplicatively. -/
def gen3 : Multiplicative (ZMod 2 × ZMod 2 × ZMod 2) := Multiplicative.ofAdd (0, 0, 1)

theorem typeThreeCocycle_transgression_one_two :
    loopTransgression typeThreeCocycle gen3 gen2 gen1 = 0 := by
  have h1 : typeThreeCochain gen2.toAdd (gen1 * gen3 * gen1⁻¹).toAdd gen1.toAdd = 0 := by decide
  have h2 : typeThreeCochain (gen2 * gen1 * gen3 * (gen2 * gen1)⁻¹).toAdd gen2.toAdd
      gen1.toAdd = 0 := by decide
  have h3 : typeThreeCochain gen2.toAdd gen1.toAdd gen3.toAdd = 0 := by decide
  change toC2 (typeThreeCochain gen2.toAdd (gen1 * gen3 * gen1⁻¹).toAdd gen1.toAdd) -
    toC2 (typeThreeCochain (gen2 * gen1 * gen3 * (gen2 * gen1)⁻¹).toAdd gen2.toAdd gen1.toAdd) -
    toC2 (typeThreeCochain gen2.toAdd gen1.toAdd gen3.toAdd) = 0
  rw [h1, h2, h3, map_zero, sub_zero, sub_zero]

theorem typeThreeCocycle_transgression_two_one :
    loopTransgression typeThreeCocycle gen3 gen1 gen2 = -toC2 1 := by
  have h1 : typeThreeCochain gen1.toAdd (gen2 * gen3 * gen2⁻¹).toAdd gen2.toAdd = 0 := by decide
  have h2 : typeThreeCochain (gen1 * gen2 * gen3 * (gen1 * gen2)⁻¹).toAdd gen1.toAdd
      gen2.toAdd = 0 := by decide
  have h3 : typeThreeCochain gen1.toAdd gen2.toAdd gen3.toAdd = 1 := by decide
  change toC2 (typeThreeCochain gen1.toAdd (gen2 * gen3 * gen2⁻¹).toAdd gen2.toAdd) -
    toC2 (typeThreeCochain (gen1 * gen2 * gen3 * (gen1 * gen2)⁻¹).toAdd gen1.toAdd gen2.toAdd) -
    toC2 (typeThreeCochain gen1.toAdd gen2.toAdd gen3.toAdd) = -toC2 1
  rw [h1, h2, h3, map_zero, sub_zero, zero_sub]

/-- The composite of the loops `⟨x, g₁⟩` and `⟨x, g₂⟩` of a commutative group is the loop
`⟨x, g₁g₂⟩`, in both orders. -/
theorem loop_comp_loop {A : Type} [CommGroup A] (x g₁ g₂ : A) :
    loop x g₁ ≫ loop x g₂ = loop x (g₁ * g₂) :=
  Subtype.ext (show (g₂ * g₁ : A) = g₁ * g₂ from mul_comm g₂ g₁)

/-- The gluing of `f` and `g` into the line of any morphism `k = f ≫ g`, in
coordinates. -/
theorem circleLineBundle_mul_of_eq {Γ : Type} [Group Γ] (ω : Γ → Γ → Γ → AddCircle (1 : ℝ))
    (hω : ∀ p q r s, ω q r s - ω (p * q) r s + ω p (q * r) s - ω p q (r * s) + ω p q r = 0)
    {x y z : ConjGroupoid Γ} (f : x ⟶ y) (g : y ⟶ z) (k : x ⟶ z) (h : f ≫ g = k) (a b : ℂ) :
    @id ℂ ((circleLineBundle ω hω).mul h (a ⊗ₜ b)) =
      ((AddCircle.toCircle (loopTransgression ω x.back (ConjAct.ofConjAct g.val)
        (ConjAct.ofConjAct f.val)) : Circle) : ℂ) * (a * b) := by
  subst h
  rfl

/-- Test (a gluing that depends on the order): for `ω(a, b, c) = a₁b₂c₃/2` on `(ℤ/2)³`, over
the loop `x = e₃` the classes `⟨x, e₁⟩` and `⟨x, e₂⟩` glue in both orders into the line of
`⟨x, e₁e₂⟩`; in the order `e₁`, `e₂` the gluing is `a ⊗ b ↦ ab`, in the order `e₂`, `e₁` it is
`a ⊗ b ↦ -ab`. -/
theorem circleLineBundle_typeThree
    (h₁₂ : loop gen3 gen1 ≫ loop gen3 gen2 = loop gen3 (gen1 * gen2))
    (h₂₁ : loop gen3 gen2 ≫ loop gen3 gen1 = loop gen3 (gen1 * gen2)) (a b : ℂ) :
    @id ℂ ((circleLineBundle typeThreeCocycle typeThreeCocycle_cocycle).mul h₁₂ (a ⊗ₜ b)) =
        a * b ∧
      @id ℂ ((circleLineBundle typeThreeCocycle typeThreeCocycle_cocycle).mul h₂₁ (a ⊗ₜ b)) =
        -(a * b) := by
  constructor
  · rw [circleLineBundle_mul_of_eq]
    change ((AddCircle.toCircle (loopTransgression typeThreeCocycle gen3 gen2 gen1) : Circle) :
      ℂ) * (a * b) = _
    rw [typeThreeCocycle_transgression_one_two, AddCircle.toCircle_zero, Circle.coe_one, one_mul]
  · rw [circleLineBundle_mul_of_eq]
    change ((AddCircle.toCircle (loopTransgression typeThreeCocycle gen3 gen1 gen2) : Circle) :
      ℂ) * (a * b) = _
    rw [typeThreeCocycle_transgression_two_one, toCircle_neg_half, neg_one_mul]

/-- Characterisation (an invariant of the class of the cocycle): on a commutative group the
classes `⟨x, g₁⟩` and `⟨x, g₂⟩` glue in both orders into the line of `⟨x, g₁g₂⟩`, and the
quotient of the two gluings is the same for `ω` and for `ω + δβ`: no rescaling of the lines
changes it. -/
theorem circleLineBundle_mul_comm_of_cohomologous {Γ : Type} [CommGroup Γ]
    (ω ω' : Γ → Γ → Γ → AddCircle (1 : ℝ))
    (hω : ∀ p q r s, ω q r s - ω (p * q) r s + ω p (q * r) s - ω p q (r * s) + ω p q r = 0)
    (hω' : ∀ p q r s, ω' q r s - ω' (p * q) r s + ω' p (q * r) s - ω' p q (r * s) + ω' p q r = 0)
    (β : Γ → Γ → AddCircle (1 : ℝ))
    (h : ∀ p q r, ω' p q r = ω p q r + (β q r - β (p * q) r + β p (q * r) - β p q))
    (x g₁ g₂ : Γ) (h₁₂ : loop x g₁ ≫ loop x g₂ = loop x (g₁ * g₂))
    (h₂₁ : loop x g₂ ≫ loop x g₁ = loop x (g₁ * g₂)) :
    @id ℂ ((circleLineBundle ω' hω').mul h₁₂ ((1 : ℂ) ⊗ₜ (1 : ℂ))) *
        @id ℂ ((circleLineBundle ω hω).mul h₂₁ ((1 : ℂ) ⊗ₜ (1 : ℂ))) =
      @id ℂ ((circleLineBundle ω' hω').mul h₂₁ ((1 : ℂ) ⊗ₜ (1 : ℂ))) *
        @id ℂ ((circleLineBundle ω hω).mul h₁₂ ((1 : ℂ) ⊗ₜ (1 : ℂ))) := by
  obtain rfl : ω' = fun p q r => ω p q r + (β q r - β (p * q) r + β p (q * r) - β p q) :=
    funext fun p => funext fun q => funext fun r => h p q r
  have hc : ∀ g : Γ, g * x * g⁻¹ = x := fun g => by rw [mul_comm g x, mul_inv_cancel_right]
  have key : loopTransgression
        (fun p q r => ω p q r + (β q r - β (p * q) r + β p (q * r) - β p q)) x g₂ g₁ +
        loopTransgression ω x g₁ g₂ =
      loopTransgression
        (fun p q r => ω p q r + (β q r - β (p * q) r + β p (q * r) - β p q)) x g₁ g₂ +
        loopTransgression ω x g₂ g₁ := by
    rw [loopTransgression_add_coboundary, loopTransgression_add_coboundary]
    simp only [hc, mul_comm g₂ g₁]
    abel
  have key' := congrArg (fun t => ((AddCircle.toCircle t : Circle) : ℂ)) key
  simp only [AddCircle.toCircle_add, Circle.coe_mul] at key'
  rw [circleLineBundle_mul_of_eq, circleLineBundle_mul_of_eq, circleLineBundle_mul_of_eq,
    circleLineBundle_mul_of_eq]
  change ((AddCircle.toCircle (loopTransgression
        (fun p q r => ω p q r + (β q r - β (p * q) r + β p (q * r) - β p q)) x g₂ g₁) :
        Circle) : ℂ) * ((1 : ℂ) * 1) *
      (((AddCircle.toCircle (loopTransgression ω x g₁ g₂) : Circle) : ℂ) * ((1 : ℂ) * 1)) =
    ((AddCircle.toCircle (loopTransgression
        (fun p q r => ω p q r + (β q r - β (p * q) r + β p (q * r) - β p q)) x g₁ g₂) :
        Circle) : ℂ) * ((1 : ℂ) * 1) *
      (((AddCircle.toCircle (loopTransgression ω x g₂ g₁) : Circle) : ℂ) * ((1 : ℂ) * 1))
  linear_combination key'

/-- Non-example (a class that is not zero): the cocycle `a₁b₂c₃/2` on `(ℤ/2)³` is not a
coboundary.  For a coboundary the two orders of gluing agree, as they do for the zero
cocycle, and here they differ by a sign. -/
theorem typeThreeCocycle_ne_coboundary :
    ¬ ∃ β : Multiplicative (ZMod 2 × ZMod 2 × ZMod 2) →
        Multiplicative (ZMod 2 × ZMod 2 × ZMod 2) → AddCircle (1 : ℝ),
      ∀ p q r, typeThreeCocycle p q r = β q r - β (p * q) r + β p (q * r) - β p q := by
  rintro ⟨β, hβ⟩
  have h12 := loop_comp_loop gen3 gen1 gen2
  have h21 : loop gen3 gen2 ≫ loop gen3 gen1 = loop gen3 (gen1 * gen2) :=
    (loop_comp_loop gen3 gen2 gen1).trans (congrArg (loop gen3) (mul_comm gen2 gen1))
  have h := circleLineBundle_mul_comm_of_cohomologous (zeroLevel _).ω typeThreeCocycle
    (zeroLevel _).cocycle typeThreeCocycle_cocycle β
    (fun p q r => (hβ p q r).trans (zero_add _).symm) gen3 gen1 gen2 h12 h21
  have hA := circleLineBundle_typeThree h12 h21 1 1
  rw [hA.1, hA.2, circleLineBundle_mul_of_eq, circleLineBundle_mul_of_eq] at h
  simp only [loopTransgression, zeroLevel, sub_self, AddCircle.toCircle_zero, Circle.coe_one]
    at h
  norm_num at h

/-- Test (a phase which is not real): for the generator of `H³(ℤ/3; ℝ/ℤ)` the gluing of
`⟨g, g²⟩` followed by `⟨g, g⟩` is `a ⊗ b ↦ e^{-2πi/3} · a · b` (the transgression at
`g, g, g²` is `-1/3`), and not its conjugate `e^{2πi/3} · a · b`. -/
theorem circleLineBundle_level3 (a b : ℂ) :
    @id ℂ ((circleLineBundle level3.ω level3.cocycle).mul
      (rfl : loop g3 (g3 * g3) ≫ loop g3 g3 = _) (a ⊗ₜ b)) =
      ((AddCircle.toCircle ((-1 / 3 : ℝ) : AddCircle (1 : ℝ)) : Circle) : ℂ) * (a * b) := by
  rw [circleLineBundle_mul_tmul]
  change ((AddCircle.toCircle (level3.transgression g3 g3 (g3 * g3)) : Circle) : ℂ) * (a * b) = _
  rw [level3_transgression]

/-- Characterisation (a line for every holonomy pair): every line of the circle line bundle of
a cocycle has dimension one. -/
theorem finrank_line_circleLineBundle {Γ : Type} [Group Γ]
    (ω : Γ → Γ → Γ → AddCircle (1 : ℝ))
    (hω : ∀ p q r s, ω q r s - ω (p * q) r s + ω p (q * r) s - ω p q (r * s) + ω p q r = 0)
    {x y : ConjGroupoid Γ} (f : x ⟶ y) :
    Module.finrank ℂ ((circleLineBundle ω hω).line f) = 1 :=
  ((circleLineBundle ω hω).line f).finrank_eq_one

/-- Characterisation (the gluing maps are isometries): the vector glued from `a` and `b` has
norm `‖a‖ ‖b‖`, the factor `e^{2πiτ}` having modulus one. -/
theorem norm_circleLineBundle_mul {Γ : Type} [Group Γ] (ω : Γ → Γ → Γ → AddCircle (1 : ℝ))
    (hω : ∀ p q r s, ω q r s - ω (p * q) r s + ω p (q * r) s - ω p q (r * s) + ω p q r = 0)
    {x y z : ConjGroupoid Γ} (f : x ⟶ y) (g : y ⟶ z) (a b : ℂ) :
    ‖@id ℂ ((circleLineBundle ω hω).mul (rfl : f ≫ g = f ≫ g) (a ⊗ₜ b))‖ = ‖a‖ * ‖b‖ := by
  rw [circleLineBundle_mul_apply, norm_mul, Circle.norm_coe, one_mul, norm_mul]

/-- Non-example (the twist is seen): the gluing of the semion cocycle at `⟨g, g⟩`, `⟨g, g⟩` is
not the gluing of the zero cocycle, which is the one of the theory without twist. -/
theorem circleLineBundle_semion_ne_zeroLevel :
    @id ℂ ((circleLineBundle semionLevel.ω semionLevel.cocycle).mul
        (rfl : loop g2 g2 ≫ loop g2 g2 = _) ((1 : ℂ) ⊗ₜ (1 : ℂ))) ≠
      @id ℂ ((circleLineBundle (zeroLevel _).ω (zeroLevel _).cocycle).mul
        (rfl : loop g2 g2 ≫ loop g2 g2 = _) ((1 : ℂ) ⊗ₜ (1 : ℂ))) := by
  rw [circleLineBundle_semion, circleLineBundle_zeroLevel, TensorProduct.lid_tmul]
  norm_num

/-- The inverse gluing of the semion cocycle at `⟨g,g⟩, ⟨g,g⟩`: `v ↦ (-1) ⊗ v`. -/
theorem semion_mul_symm (v : ℂ) :
    ((circleLineBundle semionLevel.ω semionLevel.cocycle).mul
      (rfl : loop g2 g2 ≫ loop g2 g2 = _)).symm v = (-1 : ℂ) ⊗ₜ[ℂ] v := by
  refine (LinearEquiv.symm_apply_eq _).2 ?_
  change v = @id ℂ ((circleLineBundle semionLevel.ω semionLevel.cocycle).mul
    (rfl : loop g2 g2 ≫ loop g2 g2 = _) ((-1 : ℂ) ⊗ₜ[ℂ] v))
  rw [circleLineBundle_semion, neg_one_mul, neg_neg]

/-- Test (FQ (3.29) for the semion level): the coproduct of `A` is twisted,
`Δa(⟨g,g⟩, ⟨g,g⟩) = (-1) ⊗ a⟨g,1⟩`.
Catalogue: qt-con-circle-line-bundle-of-a-finite-gauge-level. -/
theorem loopLineBundle_comul_semion
    (a : semionLevel.loopLineBundle.Sections) :
    semionLevel.loopLineBundle.comul (loop g2 g2) (loop g2 g2) a =
      (-1 : ℂ) ⊗ₜ[ℂ] a ⟨_, _, loop g2 g2 ≫ loop g2 g2⟩ :=
  semion_mul_symm _

/-- Characterisation (FQ (3.27): one line per holonomy pair): `A` of the semion level has
dimension `|ℤ/2|² = 4`; sections over the objects would have dimension `2`.
Catalogue: qt-con-circle-line-bundle-of-a-finite-gauge-level. -/
theorem finrank_sections_loopLineBundle_semion :
    Module.finrank ℂ semionLevel.loopLineBundle.Sections = 4 := by
  let _ : Fintype (Σ X Y : ConjGroupoid (Multiplicative (ZMod 2)), X ⟶ Y) :=
    Fintype.ofEquiv _ (conjGroupoidHomEquiv _).symm
  change Module.finrank ℂ ((Σ X Y : ConjGroupoid (Multiplicative (ZMod 2)), X ⟶ Y) → ℂ) = 4
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_congr (conjGroupoidHomEquiv _),
    Fintype.card_prod, Fintype.card_multiplicative, ZMod.card]

/-- Test (FQ (4.1) for the semion level): the product of `A*` is twisted,
`δ*_⟨g,g⟩ δ*_⟨g,g⟩ = -δ*_⟨g,1⟩`.
Catalogue: qt-con-circle-line-bundle-of-a-finite-gauge-level. -/
theorem loopLineBundle_dualMul_semion :
    semionLevel.loopLineBundle.dualMul
      (Pi.single ⟨_, _, loop g2 g2⟩ (LinearMap.id : ℂ →ₗ[ℂ] ℂ) :
        semionLevel.loopLineBundle.DualSections)
      (Pi.single ⟨_, _, loop g2 g2⟩ (LinearMap.id : ℂ →ₗ[ℂ] ℂ))
      ⟨_, _, loop g2 g2 ≫ loop g2 g2⟩ (1 : ℂ) = -1 := by
  erw [dualMul_single, Pi.single_eq_same]
  change TensorProduct.lid ℂ ℂ (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
    (LinearMap.id : ℂ →ₗ[ℂ] ℂ) (((circleLineBundle semionLevel.ω semionLevel.cocycle).mul
      (rfl : loop g2 g2 ≫ loop g2 g2 = _)).symm (1 : ℂ))) = -1
  erw [semion_mul_symm]
  change TensorProduct.lid ℂ ℂ (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
    (LinearMap.id : ℂ →ₗ[ℂ] ℂ) ((-1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ))) = -1
  rw [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.id_apply, TensorProduct.lid_tmul,
    smul_eq_mul, mul_one]

/-- The inverse gluing of the `ℤ/3` cocycle at `⟨g,g²⟩, ⟨g,g⟩`: `v ↦ e^{2πi/3} ⊗ v`. -/
theorem level3_mul_symm (v : ℂ) :
    ((circleLineBundle level3.ω level3.cocycle).mul
      (rfl : loop g3 (g3 * g3) ≫ loop g3 g3 = _)).symm v =
      ((AddCircle.toCircle ((1 / 3 : ℝ) : AddCircle (1 : ℝ)) : Circle) : ℂ) ⊗ₜ[ℂ] v := by
  refine (LinearEquiv.symm_apply_eq _).2 ?_
  change v = @id ℂ ((circleLineBundle level3.ω level3.cocycle).mul
    (rfl : loop g3 (g3 * g3) ≫ loop g3 g3 = _)
    (((AddCircle.toCircle ((1 / 3 : ℝ) : AddCircle (1 : ℝ)) : Circle) : ℂ) ⊗ₜ[ℂ] v))
  rw [circleLineBundle_mul_tmul]
  change v = ((AddCircle.toCircle (level3.transgression g3 g3 (g3 * g3)) : Circle) : ℂ) *
    (((AddCircle.toCircle ((1 / 3 : ℝ) : AddCircle (1 : ℝ)) : Circle) : ℂ) * v)
  rw [level3_transgression, ← mul_assoc, ← Circle.coe_mul, ← AddCircle.toCircle_add,
    ← AddCircle.coe_add, show (-1 / 3 : ℝ) + 1 / 3 = 0 by norm_num, AddCircle.coe_zero,
    AddCircle.toCircle_zero, Circle.coe_one, one_mul]

/-- Test (FQ (4.1), a non-real multiplier): for the generator of `H³(ℤ/3; ℝ/ℤ)`,
`δ*_⟨g,g²⟩ δ*_⟨g,g⟩ = e^{2πi/3} δ*_⟨g,1⟩`, the inverse of the gluing factor `e^{-2πi/3}`.
Catalogue: qt-con-circle-line-bundle-of-a-finite-gauge-level. -/
theorem loopLineBundle_dualMul_zmod3 :
    level3.loopLineBundle.dualMul
      (Pi.single ⟨_, _, loop g3 (g3 * g3)⟩ (LinearMap.id : ℂ →ₗ[ℂ] ℂ) :
        level3.loopLineBundle.DualSections)
      (Pi.single ⟨_, _, loop g3 g3⟩ (LinearMap.id : ℂ →ₗ[ℂ] ℂ))
      ⟨_, _, loop g3 (g3 * g3) ≫ loop g3 g3⟩ (1 : ℂ) =
      ((AddCircle.toCircle ((1 / 3 : ℝ) : AddCircle (1 : ℝ)) : Circle) : ℂ) := by
  erw [dualMul_single, Pi.single_eq_same]
  change TensorProduct.lid ℂ ℂ (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
    (LinearMap.id : ℂ →ₗ[ℂ] ℂ) (((circleLineBundle level3.ω level3.cocycle).mul
      (rfl : loop g3 (g3 * g3) ≫ loop g3 g3 = _)).symm (1 : ℂ))) = _
  erw [level3_mul_symm]
  change TensorProduct.lid ℂ ℂ (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
    (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
    (((AddCircle.toCircle ((1 / 3 : ℝ) : AddCircle (1 : ℝ)) : Circle) : ℂ) ⊗ₜ[ℂ] (1 : ℂ))) = _
  rw [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.id_apply, TensorProduct.lid_tmul,
    smul_eq_mul, mul_one]

end LevelLineBundleSanity
