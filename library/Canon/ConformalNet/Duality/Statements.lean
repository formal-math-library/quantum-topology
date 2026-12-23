/-
Fully dualisable conformal nets are finite.
-/
import Canon.ConformalNet.Duality
import Canon.ConformalNet.MuIndex

/-!
# Fully dualisable conformal nets are finite
-/

noncomputable section

namespace ConformalNet

/-- A fully dualisable conformal net, not assumed finite, is a finite direct sum of irreducible
conformal nets of finite μ-index.

Catalogue: qt-thm-w-fully-dualizable-conformal-nets-are-finite-barte
First proved or stated (we believe): Bartels, Douglas, Henriques (2019), Conformal nets V: dualizability.
See more: bdh-conformal-nets-v p.36 -/
theorem Net.isFinite_of_isFullyDualizable (A : Net) (hA : A.IsConformal)
    (h : A.IsFullyDualizable) : A.IsFinite := sorry

end ConformalNet
