import Canon.Lemmas.ComplementaryLemmas.EquivariantStems.Suspension

/-!
# Stable maps between representation spheres

The group of order two acts on the space of pairs of sequences of real numbers by changing the sign
of the second sequence. A stable map of degree `a + b σ` is a based map of the one-point
compactification of this space that acts on finitely many coordinates and moves all later
coordinates of the first sequence by `a` places and those of the second one by `b` places.
-/

open Topology OnePoint Set

namespace ComplementaryLemmas.EquivariantStems

open BasedMap

/-- Pairs of sequences of real numbers. The group of order two acts by the sign on the second
sequence. -/
abbrev Coordinates := (ℕ → ℝ) × (ℕ → ℝ)

/-- A sequence is its first entry together with the sequence of the others. -/
def cons : ℝ × (ℕ → ℝ) ≃ₜ (ℕ → ℝ) where
  toFun p n := n.casesOn p.1 p.2
  invFun x := (x 0, fun n => x (n + 1))
  left_inv _ := rfl
  right_inv x := funext fun n => by cases n <;> rfl
  continuous_toFun := continuous_pi fun n => by cases n <;> fun_prop
  continuous_invFun := by fun_prop

/-- Splitting off the first coordinate with trivial action. -/
def trivDir : ℝ × Coordinates ≃ₜ Coordinates where
  toFun p := (cons (p.1, p.2.1), p.2.2)
  invFun e := ((cons.symm e.1).1, (cons.symm e.1).2, e.2)
  left_inv _ := by simp
  right_inv _ := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Splitting off the first coordinate on which the group acts by the sign. -/
def signDir : ℝ × Coordinates ≃ₜ Coordinates where
  toFun p := (p.2.1, cons (p.1, p.2.2))
  invFun e := ((cons.symm e.2).1, e.1, (cons.symm e.2).2)
  left_inv _ := by simp
  right_inv _ := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

lemma splits : Splits trivDir signDir := fun _ _ _ => rfl

/-- The involution. -/
def flip : BasedMap Coordinates Coordinates := ofFun fun e => (e.1, -e.2)

/-- Suspension by the trivial representation. -/
def shiftTriv : Monoid.End (BasedMap Coordinates Coordinates) := shift trivDir

/-- Suspension by the sign representation. -/
def shiftSign : Monoid.End (BasedMap Coordinates Coordinates) := shift signDir

/-- The based map that acts after the first `p` coordinates with trivial action and the first `q`
coordinates with sign. -/
def tail (P : ℕ × ℕ) : Monoid.End (BasedMap Coordinates Coordinates) :=
  shiftTriv ^ P.1 * shiftSign ^ P.2

lemma commute_shift : Commute shiftTriv shiftSign :=
  MonoidHom.ext fun G => along_along splits 1 1 G

lemma tail_zero (G : BasedMap Coordinates Coordinates) : tail 0 G = G := by
  simp [tail]

lemma tail_add (P Q : ℕ × ℕ) (G : BasedMap Coordinates Coordinates) :
    tail (P + Q) G = tail P (tail Q G) := by
  change _ = (tail P * tail Q) G
  congr 1
  simp only [tail, Prod.fst_add, Prod.snd_add, pow_add]
  rw [mul_assoc, mul_assoc]
  congr 1
  rw [← mul_assoc, ← mul_assoc]
  congr 1
  exact commute_shift.pow_pow _ _

lemma tail_triv (G : BasedMap Coordinates Coordinates) : tail (1, 0) G = shiftTriv G := by
  simp [tail]

lemma tail_sign (G : BasedMap Coordinates Coordinates) : tail (0, 1) G = shiftSign G := by
  simp [tail]

/-- The map acts on the first `P` coordinates only: all later coordinates are passed on, after the
first `N` coordinates of the value. -/
def IsLevel (P N : ℕ × ℕ) (F : BasedMap Coordinates Coordinates) : Prop :=
  ∀ K, F * tail P K = tail N K * F

lemma IsLevel.add {P N : ℕ × ℕ} {F : BasedMap Coordinates Coordinates} (h : IsLevel P N F)
    (Q : ℕ × ℕ) : IsLevel (P + Q) (N + Q) F := fun K => by
  rw [tail_add, tail_add, h]

lemma IsLevel.mul {P N M : ℕ × ℕ} {F G : BasedMap Coordinates Coordinates} (hF : IsLevel N M F)
    (hG : IsLevel P N G) : IsLevel P M (F * G) := fun K => by
  rw [mul_assoc, hG, ← mul_assoc, hF, mul_assoc]

lemma isLevel_one (P : ℕ × ℕ) : IsLevel P P 1 := fun K => by rw [one_mul, mul_one]

lemma isLevel_zero (P N : ℕ × ℕ) : IsLevel P N 0 := fun K => by
  change (0 : BasedMap Coordinates Coordinates).comp _ = BasedMap.comp _ 0
  rw [zero_comp, comp_zero]

end ComplementaryLemmas.EquivariantStems
