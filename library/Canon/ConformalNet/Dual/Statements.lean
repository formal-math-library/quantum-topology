/-
Finite conformal nets are fully dualisable.
-/
import Canon.ConformalNet.FullyDualizable

/-!
# Finite conformal nets are fully dualisable
-/

noncomputable section

namespace ConformalNet

/-- **Finite conformal nets are fully dualisable** (Bartels, Douglas and Henriques): a finite
conformal net, that is a finite direct sum of irreducible conformal nets of finite μ-index, is a
fully dualisable object of the symmetric monoidal 3-category of finite conformal nets, semisimple
defects, sectors and intertwiners. Moreover the dual is the opposite net: the evaluation and the
coevaluation between the two have adjoints on both sides, and so have all units and counits of these
adjunctions.

Catalogue: qt-thm-w-finite-index-conformal-nets-are-fully-dualizable
First proved or stated (we believe): Bartels, Douglas, Henriques (2019), Conformal nets V: dualizability.
See more: bdh-conformal-nets-v p.33 -/
theorem Net.isFullyDualizable_of_isFinite (A : Net) (hA : A.IsConformal) (h : A.IsFinite) :
    A.IsFullyDualizableObject ∧ A.IsFullyDualizable := sorry

end ConformalNet
