import Canon.AlgebraicTopology.TQFT.FiniteGauge.GroupoidLineBundle
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Action
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.Analysis.Complex.Circle

/-!
# The multiplicative line bundle of a circle-valued cocycle

Fixtures for the tests of multiplicative line bundles over a groupoid and of the central extension
of unit vectors: the bundle with every line `ℂ`, glued by the product of `ℂ` twisted by a
normalised circle-valued `2`-cocycle on the groupoid.  The constant cocycle gives the trivial
bundle; the bicharacter `(-1) ^ (g₁₂ g₂₁)` on `ℤ/2 × ℤ/2` gives the Pauli lines over the groupoid
of `ℤ/2 × ℤ/2` acting on itself by conjugation.
-/

open CategoryTheory TensorProduct

universe u₂ v₂

noncomputable section

namespace CategoryTheory.Groupoid.MultiplicativeLineBundle

/-- The complex numbers as a metrized line. -/
def complexLine : MetrizedLine.{0} := ⟨ℂ, Module.finrank_self ℂ⟩

/-- The product `ℂ ⊗ ℂ ≃ ℂ`, rescaled by a nonzero constant. -/
def scaledMul (c : ℂ) (hc : c ≠ 0) : (ℂ ⊗[ℂ] ℂ) ≃ₗ[ℂ] ℂ :=
  (TensorProduct.lid ℂ ℂ).trans (LinearEquiv.smulOfNeZero ℂ ℂ c hc)

/-- The map `scaledMul c hc` sends `a ⊗ b` to `c * (a * b)`. -/
theorem scaledMul_tmul (c : ℂ) (hc : c ≠ 0) (a b : ℂ) : scaledMul c hc (a ⊗ₜ b) = c * (a * b) :=
  rfl

/-- A normalised `2`-cocycle on a groupoid with values in the circle. -/
def CircleCocycle (N : Type u₂) [Groupoid.{v₂} N] :=
  {c : ∀ {X Y Z : N}, (X ⟶ Y) → (Y ⟶ Z) → Circle //
    (∀ {W X Y Z : N} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z),
      c f g * c (f ≫ g) h = c g h * c f (g ≫ h)) ∧
    (∀ {X Y : N} (f : X ⟶ Y), c (𝟙 X) f = 1) ∧ ∀ {X Y : N} (f : X ⟶ Y), c f (𝟙 Y) = 1}

variable {N : Type u₂} [Groupoid.{v₂} N]

/-- The multiplicative line bundle of a normalised circle-valued `2`-cocycle `c` on a groupoid:
every line is `ℂ`, the gluing `L_f ⊗ L_g → L_{f ≫ g}` is `a ⊗ b ↦ c(f, g) a b`, the unit is `1`. -/
def ofCocycle (c : CircleCocycle N) : MultiplicativeLineBundle.{u₂, v₂, 0} N where
  line _ := complexLine
  mul {_ _ _ f g _} _ := scaledMul (c.1 f g) (Circle.coe_ne_zero _)
  norm_mul {_ _ _ f g _} _ a b := by
    change ‖(c.1 f g : ℂ) * (@id ℂ a * @id ℂ b)‖ = ‖@id ℂ a‖ * ‖@id ℂ b‖
    rw [_root_.norm_mul, Circle.norm_coe, one_mul, _root_.norm_mul]
  mul_assoc {_ _ _ _ f g h _ _ _} efg egh _ _ a b d := by
    subst efg egh
    change (c.1 (f ≫ g) h : ℂ) * ((c.1 f g : ℂ) * (@id ℂ a * @id ℂ b) * @id ℂ d) =
      (c.1 f (g ≫ h) : ℂ) * (@id ℂ a * ((c.1 g h : ℂ) * (@id ℂ b * @id ℂ d)))
    have key := congrArg (fun z : Circle => (z : ℂ)) (c.2.1 f g h)
    simp only [Circle.coe_mul] at key
    linear_combination (@id ℂ a * @id ℂ b * @id ℂ d) * key
  unit _ := (1 : ℂ)
  mul_unit_left f a := by
    change (c.1 (𝟙 _) f : ℂ) * (1 * @id ℂ a) = @id ℂ a
    rw [c.2.2.1, Circle.coe_one, one_mul, one_mul]
  mul_unit_right f a := by
    change (c.1 f (𝟙 _) : ℂ) * (@id ℂ a * 1) = @id ℂ a
    rw [c.2.2.2, Circle.coe_one, one_mul, mul_one]

/-- The trivial multiplicative line bundle: every line `ℂ`, glued by the product. -/
def trivial (N : Type u₂) [Groupoid.{v₂} N] : MultiplicativeLineBundle.{u₂, v₂, 0} N :=
  ofCocycle ⟨fun _ _ => 1, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- The sign `±1` as a point of the circle. -/
def signCircle : ℤˣ →* Circle where
  toFun u := if u = 1 then 1 else -1
  map_one' := if_pos rfl
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
      simp

/-- The map `signCircle` sends the sign `-1` to the point `-1` of the circle. -/
theorem signCircle_neg_one : signCircle (-1) = -1 :=
  show (if (-1 : ℤˣ) = 1 then (1 : Circle) else -1) = -1 from if_neg (by decide)

/-- The Pauli sign `(-1) ^ (g₁₂ g₂₁)` of two elements of `ℤ/2 × ℤ/2`. -/
def pauliSign (g₁ g₂ : Multiplicative (ZMod 2 × ZMod 2)) : ℤˣ :=
  if g₁.toAdd.2 = 1 ∧ g₂.toAdd.1 = 1 then -1 else 1

/-- The Pauli sign is multiplicative in its first argument. -/
theorem pauliSign_mul_left (f g h : Multiplicative (ZMod 2 × ZMod 2)) :
    pauliSign (f * g) h = pauliSign f h * pauliSign g h := by
  revert f g h
  decide

/-- The Pauli sign is multiplicative in its second argument. -/
theorem pauliSign_mul_right (f g h : Multiplicative (ZMod 2 × ZMod 2)) :
    pauliSign f (g * h) = pauliSign f g * pauliSign f h := by
  revert f g h
  decide

/-- The Pauli sign of the unit element and any element is `1`. -/
theorem pauliSign_one_left (f : Multiplicative (ZMod 2 × ZMod 2)) : pauliSign 1 f = 1 := by
  revert f
  decide

/-- The Pauli sign of any element and the unit element is `1`. -/
theorem pauliSign_one_right (f : Multiplicative (ZMod 2 × ZMod 2)) : pauliSign f 1 = 1 := by
  revert f
  decide

/-- The Pauli sign `c` in the circle is a 2-cocycle: `c(f, g) c(g f, h) = c(g, h) c(f, h g)`. -/
theorem signCircle_pauliSign_cocycle (f g h : Multiplicative (ZMod 2 × ZMod 2)) :
    signCircle (pauliSign f g) * signCircle (pauliSign (g * f) h) =
      signCircle (pauliSign g h) * signCircle (pauliSign f (h * g)) := by
  rw [pauliSign_mul_left, pauliSign_mul_right, map_mul, map_mul, mul_left_comm,
    mul_comm (signCircle (pauliSign f g))]

/-- The element `g` of the group which the morphism `⟨x, g⟩ : x ⟶ g x g⁻¹` of the groupoid of a
group acting on itself by conjugation is. -/
def arrow {Γ : Type} [Group Γ] {x y : ConjGroupoid Γ} (f : x ⟶ y) : Γ := ConjAct.ofConjAct f.val

/-- The group element of a composite `f ≫ g` of the conjugation groupoid is `arrow g * arrow f`. -/
theorem arrow_comp {Γ : Type} [Group Γ] {x y z : ConjGroupoid Γ} (f : x ⟶ y) (g : y ⟶ z) :
    arrow (f ≫ g) = arrow g * arrow f :=
  (congrArg ConjAct.ofConjAct (ActionCategory.comp_val f g)).trans (ConjAct.ofConjAct_mul _ _)

/-- The group element of an identity morphism of the conjugation groupoid is `1`. -/
theorem arrow_id {Γ : Type} [Group Γ] (x : ConjGroupoid Γ) : arrow (𝟙 x) = 1 :=
  (congrArg ConjAct.ofConjAct (ActionCategory.id_val x)).trans ConjAct.ofConjAct_one

/-- The Pauli cocycle on the groupoid of `ℤ/2 × ℤ/2` acting on itself by conjugation: the sign
`(-1) ^ (g₁₂ g₂₁)` at the morphisms `⟨x, g₁⟩` and `⟨g₁ x g₁⁻¹, g₂⟩`. -/
def pauliCocycle : CircleCocycle (ConjGroupoid (Multiplicative (ZMod 2 × ZMod 2))) :=
  ⟨fun f g => signCircle (pauliSign (arrow f) (arrow g)),
    fun f g h => by
      have key := signCircle_pauliSign_cocycle (arrow f) (arrow g) (arrow h)
      rw [← arrow_comp f g, ← arrow_comp g h] at key
      exact key,
    fun {X _} f => by
      have key := congrArg signCircle (pauliSign_one_left (arrow f))
      rw [← arrow_id X, map_one] at key
      exact key,
    fun {_ Y} f => by
      have key := congrArg signCircle (pauliSign_one_right (arrow f))
      rw [← arrow_id Y, map_one] at key
      exact key⟩

/-- The Pauli lines: over the groupoid of `ℤ/2 × ℤ/2` acting on itself by conjugation, whose
morphisms are the pairs `⟨x, g⟩ : x ⟶ g x g⁻¹`, every line is `ℂ` and the gluing of
`L⟨x, g₁⟩ ⊗ L⟨g₁ x g₁⁻¹, g₂⟩` is the product of `ℂ` times `(-1) ^ (g₁₂ g₂₁)`. -/
def pauli : MultiplicativeLineBundle.{0, 0, 0} (ConjGroupoid (Multiplicative (ZMod 2 × ZMod 2))) :=
  ofCocycle pauliCocycle

end CategoryTheory.Groupoid.MultiplicativeLineBundle
