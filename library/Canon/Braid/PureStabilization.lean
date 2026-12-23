import Canon.Braid.PureForget

/-!
# The stabilization map for pure braid groups

The short-circuit closure turns a pure braid on `(2k + 1)m` strands into a string link with `m`
components. It does not change when `2m` straight strands are added after the last strand of the
braid, and this operation, the stabilization map, includes each of the groups `P_{(2k+1)m}` into
the next one, `P_{(2k+3)m}`.

## Main definitions

* `Braid.PureBraidGroup.stabilization m k`: the stabilization map from `P_{(2k+1)m}` to
  `P_{(2k+3)m}`.
-/

namespace Braid

namespace PureBraidGroup

/-- The stabilization map `ι_k` from the pure braid group on `(2k + 1)m` strands to the pure braid
group on `(2k + 3)m` strands: it adjoins `2m` straight strands, braided with nothing, after the
last strand of a pure braid. It is the composite of the `2m` inclusions `inclSucc N`, each of
which adds one straight strand after the last one, for the numbers of strands `N` with
`(2k + 1)m ≤ N < (2k + 3)m`.

See more: cdm-vassiliev-book p.366
See more: cdm-vassiliev-book p.367
See more: cdm-vassiliev-book p.366
Convention: strands are numbered from 0 along a line and the `2m` new strands are the last ones, those on the right in the source; its lattice of end points is thus numbered so that the points of the two new columns come after all the others, for instance column by column; for `m = 0`, outside the source's range, both groups are trivial. -/
def stabilization (m k : ℕ) :
    ↥(PureBraidGroup ((2 * k + 1) * m)) →* ↥(PureBraidGroup ((2 * k + 3) * m)) :=
  Nat.leRec (motive := fun N _ => ↥(PureBraidGroup ((2 * k + 1) * m)) →* ↥(PureBraidGroup N))
    (MonoidHom.id _) (fun N _ φ => (inclSucc N).comp φ)
    (Nat.mul_le_mul_right m (Nat.add_le_add_left (Nat.le_of_ble_eq_true rfl) (2 * k)))

end PureBraidGroup

end Braid
