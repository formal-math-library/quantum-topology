import Canon.Braid.PureStabilization
import Mathlib.Algebra.Colimit.DirectLimit

/-!
# The stable pure braid group

For a number `m` of components, the stabilization maps include the pure braid groups on `m`,
`3m`, `5m`, … strands into one another, each map adding `2m` straight strands after the last
strand. The stable pure braid group `P_∞` is the union of these groups along the inclusions: an
element is a pure braid on `(2k + 1)m` strands for some `k`, and two pure braids are the same
element when they become equal after straight strands have been added to both.

## Main definitions

* `Braid.StablePureBraidGroup m`: the group `P_∞` for `m` components.
* `Braid.StablePureBraidGroup.of m k`: the map from the pure braid group on `(2k + 1)m` strands
  to `P_∞`.
-/

namespace Braid

namespace PureBraidGroup

/-- The iterated stabilization from `(2i + 1)m` strands to `(2j + 1)m` strands, for `i ≤ j`: the
composite of the stabilization maps `stabilization m i`, …, `stabilization m (j - 1)`. -/
def stabilizationLE (m : ℕ) {i j : ℕ} (h : i ≤ j) :
    ↥(PureBraidGroup ((2 * i + 1) * m)) →* ↥(PureBraidGroup ((2 * j + 1) * m)) :=
  Nat.leRec
    (motive := fun j _ =>
      ↥(PureBraidGroup ((2 * i + 1) * m)) →* ↥(PureBraidGroup ((2 * j + 1) * m)))
    (MonoidHom.id _) (fun k _ φ => (stabilization m k).comp φ) h

instance directedSystem_stabilizationLE (m : ℕ) :
    DirectedSystem (fun k : ℕ => ↥(PureBraidGroup ((2 * k + 1) * m)))
      (fun _ _ h => ⇑(stabilizationLE m h)) where
  map_self i x := by
    simp [stabilizationLE]
  map_map k j i hij hjk x := by
    induction k, hjk using Nat.le_induction with
    | base => simp [stabilizationLE]
    | succ n hn ih =>
      simp only [stabilizationLE] at ih ⊢
      rw [Nat.leRec_succ _ _ hn, Nat.leRec_succ _ _ (hij.trans hn)]
      simp only [MonoidHom.comp_apply]
      rw [ih]

end PureBraidGroup

noncomputable section

/-- The stable pure braid group `P_∞` for `m` components: the union of the pure braid groups
`P_m ⊆ P_{3m} ⊆ P_{5m} ⊆ ⋯`, each included in the next by the stabilization map, which adds `2m`
straight strands after the last strand. It is the direct limit of the groups `P_{(2k+1)m}` along
these inclusions: an element is given by a pure braid on `(2k + 1)m` strands for some `k`, and two
pure braids give the same element when they become equal after straight strands have been added
to both.

See more: cdm-vassiliev-book p.367
See more: cdm-vassiliev-book p.366
Convention: the union is formed as the direct limit over `k` of the groups of pure braids on `(2k + 1)m` strands; for `m = 0`, outside the source's range, the group is trivial. -/
def StablePureBraidGroup (m : ℕ) : Type :=
  DirectLimit (fun k : ℕ => ↥(PureBraidGroup ((2 * k + 1) * m)))
    (fun _ _ h => PureBraidGroup.stabilizationLE m h)
deriving Group

end

namespace StablePureBraidGroup

/-- The map from the pure braid group on `(2k + 1)m` strands to the union `P_∞`. -/
noncomputable def of (m k : ℕ) : ↥(PureBraidGroup ((2 * k + 1) * m)) →* StablePureBraidGroup m where
  toFun x := (⟦⟨k, x⟩⟧ : DirectLimit (fun k : ℕ => ↥(PureBraidGroup ((2 * k + 1) * m)))
    (fun _ _ h => PureBraidGroup.stabilizationLE m h))
  map_one' := (DirectLimit.one_def k).symm
  map_mul' x y :=
    (DirectLimit.mul_def (f := fun _ _ h => PureBraidGroup.stabilizationLE m h) k x y).symm

end StablePureBraidGroup

end Braid
