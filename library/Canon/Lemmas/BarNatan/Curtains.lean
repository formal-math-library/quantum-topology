/-
Curtains over the arcs are the cobordism made of disks.
-/
import Canon.Lemmas.BarNatan.CircleIdentities
import Canon.Lemmas.BarNatan.Degree

/-!
# The curtains between smoothings with the same arcs

## Main results

* `BarNatan.curtains_eq_disks`: between smoothings with the same arcs the curtains with disks
  on the circles are the cobordism made of disks.
-/

namespace BarNatan

/-- Between two smoothings with the same arcs every circle through boundary points is made of
the two copies of one arc, so the curtains with disks on the circles are the cobordism made of
disks. -/
theorem curtains_eq_disks {k : ℕ} (O O' : Smoothing k) (hp : O'.pair = O.pair) :
    Cobordism.curtains O O' hp = Cobordism.disks O O' := by
  have hsame : ∀ i j, O.SameCircle O' i j ↔ j = i ∨ j = O.pair i := fun i j => by
    rw [← O.sameCircle_self_iff i j]
    unfold Smoothing.SameCircle Smoothing.turn
    rw [hp]
  refine Cobordism.ext' (fun x y => ?_) (fun x => ?_) rfl
  · show Sum.map (fun i => min i (O.pair i)) id x = Sum.map (fun i => min i (O.pair i)) id y ↔
      O.circleLabel O' x = O.circleLabel O' y
    rcases x with i | l <;> rcases y with j | m <;>
      simp [Smoothing.circleLabel, O.circleStart_eq_iff, hsame, min_apply_eq_iff O.pair_pair]
  · rcases x with i | l <;> rfl

end BarNatan
