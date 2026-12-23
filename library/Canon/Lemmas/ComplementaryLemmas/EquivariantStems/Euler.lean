import Canon.Lemmas.ComplementaryLemmas.EquivariantStems.FixedPoints
import Canon.Lemmas.ComplementaryLemmas.EquivariantStems.Restriction

/-!
# The Euler class of the sign representation

The inclusion of the points whose first coordinate with sign vanishes is an equivariant stable map
of degree `-σ`. It is the identity on geometric fixed points, and it is homotopic to the constant
map when the involution is forgotten.
-/

open Topology OnePoint Set

namespace ComplementaryLemmas.EquivariantStems

open BasedMap

variable {g : Bool} {d e f : ℤ × ℤ} {F G : BasedMap Coordinates Coordinates}

lemma isLevel_place (s : ℝ) : IsLevel 0 (0, 1) (place true s) := fun K => by
  rw [tail_zero, tail_sign]
  exact (shift_mul_place true s K).symm

/-- The inclusion of the points whose first coordinate with sign vanishes. -/
lemma isStable_euler : IsStableMap g (0, -1) (place true 0) where
  family := isFamily_const (continuous_extend_ofFun (g := fun e => (signDir.symm e).2)
    (f := fun e => signDir (0, e)) (by fun_prop) (by fun_prop) fun e => by simp)
  level := ⟨0, (0, 1), by simp, fun _ => isLevel_place 0⟩
  equivariant _ _ := by rw [flip_place_true, neg_zero]

lemma fixed_euler : fixed (place true 0) = 1 := BasedMap.ext fun ⟨x, y⟩ => by
  have h : place true 0 (x, 0) = ((x, 0) : Coordinates) :=
    congrArg OnePoint.some (Prod.ext rfl (funext fun n => by cases n <;> rfl))
  exact fixed_coe h

lemma first_mul_place {k : BasedMap ℝ ℝ} {s : ℝ} (b : Bool) (h : k s = ∞) :
    first (dir b) k * place b s = 0 := BasedMap.ext fun e => first_infty h e

/-- A path of based maps of the line from the identity to a map that takes `0` to `∞`. -/
noncomputable def pushHomotopy (t : unitInterval) : BasedMap ℝ ℝ :=
  ofInterval fun w => w + t * (1 - w ^ 2)

/-- Without the involution the Euler class is homotopic to the constant map. -/
lemma htp_euler : Htp false (0, -1) (place true 0) 0 := by
  have h : IsFamily pushHomotopy := isFamily_ofInterval (by fun_prop) fun t w hw => by
    rw [← sq_abs w, hw]; simp [hw]
  have h0 : pushHomotopy 0 = 1 := by
    simp only [pushHomotopy, Icc.coe_zero, zero_mul, add_zero]
    exact ofInterval_id
  have h1 : pushHomotopy 1 0 = ∞ := ofInterval_of_le (by simp [squash])
  have h2 : IsStable false 0 fun t => first signDir (pushHomotopy t) :=
    { family := h.first signDir
      level := ⟨(0, 1), (0, 1), ⟨rfl, rfl⟩, fun t K => by
        rw [tail_sign]
        exact first_comm_shift signDir K _⟩
      equivariant := fun h => by cases h }
  refine ⟨fun t => first signDir (pushHomotopy t) * place true 0, h2.mul (zero_add _)
    (isStable_euler.reparam (u := fun _ => ()) continuous_const), ?_, ?_⟩
  · change first signDir (pushHomotopy 0) * place true 0 = _
    rw [h0, map_one, one_mul]
  · exact first_mul_place true h1

end ComplementaryLemmas.EquivariantStems
