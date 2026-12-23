import Canon.Lemmas.TemperleyLieb.Models
import Mathlib.Algebra.Module.Pi

/-!
# The Temperley–Lieb algebra on tensor powers of the natural module of quantum `sl₂`

Let `V` have the basis `v₀`, `v₁`. The cup is the vector `v₁ ⊗ v₀ - ζ v₀ ⊗ v₁` and the cap is the
form with values `1` at `v₀ ⊗ v₁`, `-ζ⁻¹` at `v₁ ⊗ v₀` and `0` at the two remaining basis vectors.
The loop value is `-ζ - ζ⁻¹`, and the cup after the cap on neighbouring factors gives an action of
the Temperley–Lieb algebra on `V^⊗n`.

A vector of `V^⊗n` is the function of its coordinates on the words `Fin n → Fin 2`, the word `s`
standing for the basis vector `v_{s 0} ⊗ ⋯ ⊗ v_{s (n-1)}`.

## Main definitions

* `Export.tlTensorAction`: the action.
-/

noncomputable section

namespace Export

variable {R : Type*} [CommRing R] (ζ : Rˣ) {n : ℕ}

/-- The word `s` with the letters at `a` and `b` replaced by `x` and `y`. -/
def setLetters (s : Fin n → Fin 2) (a b : Fin n) (x y : Fin 2) : Fin n → Fin 2 :=
  Function.update (Function.update s a x) b y

/-- The letter put at the first of two different positions. -/
theorem setLetters_left {a b : Fin n} (h : a ≠ b) (s : Fin n → Fin 2) (x y : Fin 2) :
    setLetters s a b x y a = x := by
  simp [setLetters, h]

/-- The letter put at the second position. -/
theorem setLetters_right (a b : Fin n) (s : Fin n → Fin 2) (x y : Fin 2) :
    setLetters s a b x y b = y := by
  simp [setLetters]

/-- The other positions keep their letters. -/
theorem setLetters_of_ne {a b c : Fin n} (ha : c ≠ a) (hb : c ≠ b) (s : Fin n → Fin 2)
    (x y : Fin 2) : setLetters s a b x y c = s c := by
  simp [setLetters, ha, hb]

/-- The coordinates of the cup `v₁ ⊗ v₀ - ζ v₀ ⊗ v₁`. -/
def cupWeight (x y : Fin 2) : R :=
  if x = 1 ∧ y = 0 then 1 else if x = 0 ∧ y = 1 then -(ζ : R) else 0

/-- The values of the cup at the four basis vectors. -/
theorem cupWeight_values : cupWeight ζ 0 0 = 0 ∧ cupWeight ζ 0 1 = -(ζ : R) ∧
    cupWeight ζ 1 0 = 1 ∧ cupWeight ζ 1 1 = 0 := by
  simp [cupWeight]

/-- The cup after the cap, on the factors at the positions `a` and `b`. -/
def cupCapOp (a b : Fin n) : Module.End R ((Fin n → Fin 2) → R) where
  toFun f s := cupWeight ζ (s a) (s b) *
    (f (setLetters s a b 0 1) - ((ζ⁻¹ : Rˣ) : R) * f (setLetters s a b 1 0))
  map_add' f g := by
    funext s
    simp only [Pi.add_apply]
    ring
  map_smul' r f := by
    funext s
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- The coordinates of the image of the cup after the cap. -/
theorem cupCapOp_apply (a b : Fin n) (f : (Fin n → Fin 2) → R) (s : Fin n → Fin 2) :
    cupCapOp ζ a b f s = cupWeight ζ (s a) (s b) *
      (f (setLetters s a b 0 1) - ((ζ⁻¹ : Rˣ) : R) * f (setLetters s a b 1 0)) :=
  rfl

/-- Replacing the same two letters twice keeps the later replacement. -/
theorem setLetters_setLetters (s : Fin n → Fin 2) (a b : Fin n) (x y x' y' : Fin 2) :
    setLetters (setLetters s a b x y) a b x' y' = setLetters s a b x' y' := by
  funext q
  simp only [setLetters, Function.update_apply]
  split_ifs <;> rfl

/-- The square of the operator is the loop value times it. -/
theorem cupCapOp_sq {a b : Fin n} (h : a ≠ b) :
    cupCapOp ζ a b * cupCapOp ζ a b = (-(ζ : R) - ((ζ⁻¹ : Rˣ) : R)) • cupCapOp ζ a b := by
  refine LinearMap.ext fun f => funext fun s => ?_
  simp only [Module.End.mul_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
    cupCapOp_apply, setLetters_left h, setLetters_right, setLetters_setLetters]
  obtain ⟨-, h₁, h₂, -⟩ := cupWeight_values ζ
  simp only [h₁, h₂]
  ring

/-- Operators on neighbouring pairs absorb each other, the right pair in the middle. -/
theorem cupCapOp_absorb {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    cupCapOp ζ a b * cupCapOp ζ b c * cupCapOp ζ a b = cupCapOp ζ a b := by
  refine LinearMap.ext fun f => funext fun s => ?_
  have e : ∀ x y z w u v, s c = v →
      setLetters (setLetters (setLetters s a b x y) b c z v) a b w u = setLetters s a b w u := by
    intro x y z w u v hv
    funext q
    simp only [setLetters, Function.update_apply]
    split_ifs <;> simp_all
  simp only [Module.End.mul_apply, cupCapOp_apply, setLetters_left hab, setLetters_right,
    setLetters_left hbc, setLetters_of_ne hab hac, setLetters_of_ne hac.symm hbc.symm]
  have hz : s c = 0 ∨ s c = 1 := by omega
  obtain ⟨h₀, h₁, h₂, h₃⟩ := cupWeight_values ζ
  rcases hz with hz | hz <;>
    simp only [hz, e _ _ _ _ _ _ hz, h₀, h₁, h₂, h₃, zero_mul, one_mul, mul_zero, zero_sub,
      sub_zero, neg_mul, mul_neg, neg_neg, ← mul_assoc, Units.inv_mul]

/-- Operators on neighbouring pairs absorb each other, the left pair in the middle. -/
theorem cupCapOp_absorb' {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    cupCapOp ζ b c * cupCapOp ζ a b * cupCapOp ζ b c = cupCapOp ζ b c := by
  refine LinearMap.ext fun f => funext fun s => ?_
  have e : ∀ x y z w u v, s a = v →
      setLetters (setLetters (setLetters s b c x y) a b v z) b c w u = setLetters s b c w u := by
    intro x y z w u v hv
    funext q
    simp only [setLetters, Function.update_apply]
    split_ifs <;> simp_all
  simp only [Module.End.mul_apply, cupCapOp_apply, setLetters_left hbc, setLetters_right,
    setLetters_of_ne hab hac, setLetters_of_ne hac.symm hbc.symm]
  have hz : s a = 0 ∨ s a = 1 := by omega
  obtain ⟨h₀, h₁, h₂, h₃⟩ := cupWeight_values ζ
  rcases hz with hz | hz <;>
    simp only [hz, e _ _ _ _ _ _ hz, h₀, h₁, h₂, h₃, zero_mul, one_mul, mul_zero, zero_sub,
      sub_zero, neg_mul, mul_neg, neg_neg, ← mul_assoc, Units.inv_mul]

/-- Operators on disjoint pairs commute. -/
theorem cupCapOp_comm {a b c d : Fin n} (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    cupCapOp ζ a b * cupCapOp ζ c d = cupCapOp ζ c d * cupCapOp ζ a b := by
  refine LinearMap.ext fun f => funext fun s => ?_
  have e : ∀ x y z w, setLetters (setLetters s c d z w) a b x y =
      setLetters (setLetters s a b x y) c d z w := by
    intro x y z w
    funext q
    simp only [setLetters, Function.update_apply]
    split_ifs <;> simp_all
  simp only [Module.End.mul_apply, cupCapOp_apply, setLetters_of_ne hac.symm hbc.symm,
    setLetters_of_ne had.symm hbd.symm, setLetters_of_ne hac had, setLetters_of_ne hbc hbd, e]
  ring

/-- The position of the left strand of the generator with index `i`. -/
def leftPos (i : Fin (n - 1)) : Fin n :=
  ⟨i, by omega⟩

/-- The position of the right strand of the generator with index `i`. -/
def rightPos (i : Fin (n - 1)) : Fin n :=
  ⟨i + 1, by omega⟩

/-- The standard representation of the Temperley–Lieb algebra `TL_n(-ζ - ζ⁻¹)` on the tensor
power `V^⊗n` of the natural two-dimensional module of quantum `sl₂` at the parameter `ζ`, in
coordinates on words in the basis `v₀`, `v₁`. The generator `e i` is the cup
`v₁ ⊗ v₀ - ζ v₀ ⊗ v₁` after the cap `v₀ ⊗ v₁ ↦ 1`, `v₁ ⊗ v₀ ↦ -ζ⁻¹`, on the factors `i`, `i + 1`,
and the identity on the others.

See more: standard textbooks
Convention: the cup spans the invariants for the coproduct `Δ E = E ⊗ K + 1 ⊗ E`, with the sign that makes the loop value `-(ζ + ζ⁻¹)`; the scalars are any commutative ring with a unit `ζ`. -/
def tlTensorAction (n : ℕ) :
    TemperleyLieb R (-(ζ : R) - ((ζ⁻¹ : Rˣ) : R)) n →ₐ[R] Module.End R ((Fin n → Fin 2) → R) :=
  TemperleyLieb.Model.lift _ n (fun i => cupCapOp ζ (leftPos i) (rightPos i))
    (fun i => cupCapOp_sq ζ (by simp [Fin.ext_iff, leftPos, rightPos]))
    (fun i j h => by
      show cupCapOp ζ (leftPos i) (rightPos i) * cupCapOp ζ (leftPos j) (rightPos j) *
        cupCapOp ζ (leftPos i) (rightPos i) = cupCapOp ζ (leftPos i) (rightPos i)
      rcases h with h | h
      · have e : leftPos j = rightPos i := Fin.ext h.symm
        rw [e]
        exact cupCapOp_absorb ζ (by simp [Fin.ext_iff, leftPos, rightPos])
          (by simp [Fin.ext_iff, leftPos, rightPos]; omega)
          (by simp [Fin.ext_iff, rightPos]; omega)
      · have e : leftPos i = rightPos j := Fin.ext h.symm
        rw [e]
        exact cupCapOp_absorb' ζ (by simp [Fin.ext_iff, leftPos, rightPos])
          (by simp [Fin.ext_iff, leftPos, rightPos]; omega)
          (by simp [Fin.ext_iff, rightPos]; omega))
    (fun i j h => cupCapOp_comm ζ (by simp [Fin.ext_iff, leftPos]; omega)
      (by simp [Fin.ext_iff, leftPos, rightPos]; omega)
      (by simp [Fin.ext_iff, leftPos, rightPos]; omega)
      (by simp [Fin.ext_iff, rightPos]; omega))

end Export

end
