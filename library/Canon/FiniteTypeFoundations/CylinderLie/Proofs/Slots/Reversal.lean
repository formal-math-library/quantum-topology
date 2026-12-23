/-
A surgery on a cobordism is undone by forward surgeries of the same degree.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.FillingStep
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.FillingUnique
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.GermUnique
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.LineFilling

/-!
# Undoing a surgery

The result of a surgery of degree `k` is a filling by an untwisted germ of a tangle which is
congruent to the straight one.  Forward surgeries of degree `k` lead from it to a filling by an
untwisted germ of the straight tangle, which is the cobordism started from.

## Main results

* `FiniteTypeFoundations.Slots.reflTransGen_surgeryStep_of_isYkSurgery`: a surgery is undone.
-/

open Set Topology
open Canon (SlabTangle)
open Canon.SlabTangle (straight)

noncomputable section

namespace FiniteTypeFoundations.Slots

variable {g f : ℕ}

/-- **A surgery is undone by forward surgeries** of the same degree. -/
theorem reflTransGen_surgeryStep_of_isYkSurgery {k : ℕ} (hk : 1 ≤ k) {M N : Cobordism g f} (hN : M.IsYkSurgery k N) :
    Relation.ReflTransGen (surgeryStep k) (Quot.mk _ N : CobordismClass g f) (Quot.mk _ M) := by
  obtain ⟨m, E, h, U, X, hE, hh, hu, hF, hX⟩ :=
    exists_filling_lineModel hk hN
  obtain ⟨h', U', N', hh', hu', hF', hs⟩ := exists_filling_of_congruent hk hX hh hu hF
  have hid : IsLineGerm (straight m 0) id U' :=
    .id_straight hh'.isOpen hh'.lines_subset hh'.isCompact_compl
  have huid : IsUntwisted m id U' :=
    .of_preserves Subset.rfl hh'.isOpen hh'.lines_subset hh'.isCompact_compl (.refl m id U')
  have hN' := hF'.of_isIsotopic hE (.refl _) (.refl _) hh' hu' hid huid
  rwa [hN'.mk_eq hE hid (isFilling_id hE hh'.lines_subset)] at hs

end FiniteTypeFoundations.Slots

end
