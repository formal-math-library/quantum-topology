import Canon.AlgebraicTopology.TQFT.FiniteGauge.Coalgebra
import Canon.AlgebraicTopology.TQFT.ChernSimons.Torus

open CategoryTheory
open scoped TensorProduct

universe u

noncomputable section

namespace DijkgraafWitten

variable {Γ : Type u} [Group Γ]

/-- The transgression of a function `ω` of three group elements, with values in `ℝ/ℤ`, to the
groupoid of `Γ` acting on itself by conjugation: for `g₁ : x ⟶ g₁ x g₁⁻¹` followed by `g₂`, the
alternating sum of `ω` over the three simplices of the prism between the two cylinders and the
glued one. -/
def loopTransgression (ω : Γ → Γ → Γ → AddCircle (1 : ℝ)) (x g₂ g₁ : Γ) : AddCircle (1 : ℝ) :=
  ω g₂ (g₁ * x * g₁⁻¹) g₁ - ω (g₂ * g₁ * x * (g₂ * g₁)⁻¹) g₂ g₁ - ω g₂ g₁ x

/-- The transgression of a cocycle is a cocycle of the conjugation groupoid: the two ways of
gluing three composable holonomy pairs `⟨x, a⟩`, `⟨a x a⁻¹, b⟩`, `⟨b a x (b a)⁻¹, c⟩` carry the
same total phase. -/
theorem loopTransgression_comp {ω : Γ → Γ → Γ → AddCircle (1 : ℝ)}
    (hω : ∀ p q r s, ω q r s - ω (p * q) r s + ω p (q * r) s - ω p q (r * s) + ω p q r = 0)
    (x a b c : Γ) :
    loopTransgression ω x c (b * a) + loopTransgression ω x b a =
      loopTransgression ω x (c * b) a + loopTransgression ω (a * x * a⁻¹) c b := by
  have h1 := hω (c * b * a * x * (c * b * a)⁻¹) c b a
  have h2 := hω c b a x
  have h3 := hω c (b * (a * x * a⁻¹) * b⁻¹) b a
  have h4 := hω c b (a * x * a⁻¹) a
  simp only [loopTransgression, mul_assoc, mul_inv_rev, inv_mul_cancel, mul_one]
    at h1 h2 h3 h4 ⊢
  linear_combination (norm := abel) h1 - h2 - h3 + h4

/-- Gluing with an identity class on the right: the phase of `⟨x, 1⟩` followed by `⟨x, g⟩` is
the phase of `⟨x, 1⟩` followed by itself. -/
theorem loopTransgression_one_right {ω : Γ → Γ → Γ → AddCircle (1 : ℝ)}
    (hω : ∀ p q r s, ω q r s - ω (p * q) r s + ω p (q * r) s - ω p q (r * s) + ω p q r = 0)
    (x g : Γ) : loopTransgression ω x g 1 = loopTransgression ω x 1 1 := by
  have h := loopTransgression_comp hω x 1 1 g
  rw [mul_one, mul_one, one_mul, inv_one, mul_one] at h
  exact (add_left_cancel h).symm

/-- Gluing with an identity class on the left: the phase of `⟨x, g⟩` followed by `⟨g x g⁻¹, 1⟩`
is the phase of `⟨g x g⁻¹, 1⟩` followed by itself. -/
theorem loopTransgression_one_left {ω : Γ → Γ → Γ → AddCircle (1 : ℝ)}
    (hω : ∀ p q r s, ω q r s - ω (p * q) r s + ω p (q * r) s - ω p q (r * s) + ω p q r = 0)
    (x g : Γ) : loopTransgression ω x 1 g = loopTransgression ω (g * x * g⁻¹) 1 1 := by
  have h := loopTransgression_comp hω x g 1 1
  rw [one_mul, one_mul] at h
  exact add_left_cancel h

/-- The circle line bundle `K` of the gauge theory of a group `Γ` with a cocycle, in
coordinates.  The cocycle is a function `ω` of three group elements with values in `ℝ/ℤ` which
satisfies the cocycle identity `hω`.  For every holonomy pair `⟨x, g⟩`, that is for every
morphism `g : x ⟶ g x g⁻¹` of `ConjGroupoid Γ`, the line `L⟨x, g⟩` is `ℂ`, and for every
composable pair the isometry `L⟨x, g₁⟩ ⊗ L⟨g₁ x g₁⁻¹, g₂⟩ → L⟨x, g₂ g₁⟩` is
`a ⊗ b ↦ exp (2πi τ) · a · b`, where `τ = loopTransgression ω x g₂ g₁` is the value of `ω` on
the prism between the two cylinders and the glued one.  The unit vector of the line over the
identity `⟨x, 1⟩` is the one that the gluing of `⟨x, 1⟩` with itself fixes,
`exp (-2πi τ)` with `τ = loopTransgression ω x 1 1`; it is `1` when `ω` vanishes as soon as one
of its arguments is `1`.

See more: freed-quinn-finite-gauge-group p.17
See more: freed-quinn-finite-gauge-group p.16
Convention: coordinates: α̂ is a group cocycle ω : Γ³ → ℝ/ℤ, every line is trivialised, so it is ℂ, and the gluing isometry of ⟨x, g₁⟩, ⟨g₁xg₁⁻¹, g₂⟩ is then the phase exp 2πi(ω(g₂, g₁xg₁⁻¹, g₁) − ω(g₂g₁x(g₂g₁)⁻¹, g₂, g₁) − ω(g₂, g₁, x)), the value of ω on the prism; Γ may be infinite.
See more: Freed–Quinn, Chern–Simons theory with finite gauge group, (3.11), p. 17.
Catalogue: qt-con-circle-line-bundle-of-a-finite-gauge-level. -/
def circleLineBundle (ω : Γ → Γ → Γ → AddCircle (1 : ℝ))
    (hω : ∀ p q r s, ω q r s - ω (p * q) r s + ω p (q * r) s - ω p q (r * s) + ω p q r = 0) :
    Groupoid.MultiplicativeLineBundle.{u, u, 0} (ConjGroupoid Γ) where
  line _ := ⟨ℂ, Module.finrank_self ℂ⟩
  mul {x _ _ f g _} _ :=
    (TensorProduct.lid ℂ ℂ).trans (LinearEquiv.smulOfUnit (Circle.toUnits (AddCircle.toCircle
      (loopTransgression ω x.back (ConjAct.ofConjAct g.val) (ConjAct.ofConjAct f.val)))))
  norm_mul {x _ _ f g _} _ a b := by
    change ‖((AddCircle.toCircle (loopTransgression ω x.back (ConjAct.ofConjAct g.val)
      (ConjAct.ofConjAct f.val)) : Circle) : ℂ) * (a * b)‖ = ‖a‖ * ‖b‖
    rw [norm_mul, norm_mul, Circle.norm_coe, one_mul]
  mul_assoc := by
    intro W₀ W₁ W₂ W₃ f g h fg gh fgh efg egh e₁ _ a b c
    subst efg egh e₁
    have hf : W₁.back = ConjAct.ofConjAct f.val * W₀.back * (ConjAct.ofConjAct f.val)⁻¹ :=
      (show (show ConjAct Γ from f.val) • W₀.back = W₁.back from f.2).symm.trans
        (ConjAct.smul_def _ _)
    have key := congrArg (fun t => ((AddCircle.toCircle t : Circle) : ℂ))
      (loopTransgression_comp hω W₀.back (ConjAct.ofConjAct f.val) (ConjAct.ofConjAct g.val)
        (ConjAct.ofConjAct h.val))
    simp only [AddCircle.toCircle_add, Circle.coe_mul] at key
    rw [← hf] at key
    change ((AddCircle.toCircle (loopTransgression ω W₀.back (ConjAct.ofConjAct h.val)
        (ConjAct.ofConjAct g.val * ConjAct.ofConjAct f.val)) : Circle) : ℂ) *
        (((AddCircle.toCircle (loopTransgression ω W₀.back (ConjAct.ofConjAct g.val)
          (ConjAct.ofConjAct f.val)) : Circle) : ℂ) * (a * b) * c) =
      ((AddCircle.toCircle (loopTransgression ω W₀.back
        (ConjAct.ofConjAct h.val * ConjAct.ofConjAct g.val) (ConjAct.ofConjAct f.val)) :
          Circle) : ℂ) *
        (a * (((AddCircle.toCircle (loopTransgression ω W₁.back (ConjAct.ofConjAct h.val)
          (ConjAct.ofConjAct g.val)) : Circle) : ℂ) * (b * c)))
    linear_combination (a * b * c) * key
  unit x := ((AddCircle.toCircle (-loopTransgression ω x.back 1 1) : Circle) : ℂ)
  mul_unit_left {x _} f a := by
    change ((AddCircle.toCircle (loopTransgression ω x.back (ConjAct.ofConjAct f.val) 1) :
      Circle) : ℂ) * (((AddCircle.toCircle (-loopTransgression ω x.back 1 1) : Circle) : ℂ) * a) =
        a
    rw [loopTransgression_one_right hω, ← mul_assoc, ← Circle.coe_mul, ← AddCircle.toCircle_add,
      add_neg_cancel, AddCircle.toCircle_zero, Circle.coe_one, one_mul]
  mul_unit_right {x y} f a := by
    have hf : y.back = ConjAct.ofConjAct f.val * x.back * (ConjAct.ofConjAct f.val)⁻¹ :=
      (show (show ConjAct Γ from f.val) • x.back = y.back from f.2).symm.trans
        (ConjAct.smul_def _ _)
    change ((AddCircle.toCircle (loopTransgression ω x.back 1 (ConjAct.ofConjAct f.val)) :
      Circle) : ℂ) * (a * ((AddCircle.toCircle (-loopTransgression ω y.back 1 1) : Circle) : ℂ)) =
        a
    rw [loopTransgression_one_left hω, ← hf, mul_left_comm, ← Circle.coe_mul,
      ← AddCircle.toCircle_add, add_neg_cancel, AddCircle.toCircle_zero, Circle.coe_one, mul_one]

end DijkgraafWitten

namespace ChernSimons.Level

variable {Γ : Type u} [Group Γ]

/-- The circle line bundle of a level `ℓ` on a group `Γ`: `DijkgraafWitten.circleLineBundle` of
its cocycle `ℓ.ω`. -/
def loopLineBundle (ℓ : Level Γ) :
    Groupoid.MultiplicativeLineBundle.{u, u, 0} (ConjGroupoid Γ) :=
  DijkgraafWitten.circleLineBundle ℓ.ω ℓ.cocycle

end ChernSimons.Level
