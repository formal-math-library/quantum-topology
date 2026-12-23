/-
The Tait colouring conjecture for webs with an embedded bridge.
-/
import Mathlib.LinearAlgebra.Dimension.Finite
import Canon.Lemmas.FurtherProofs.EmbeddedBridge.Data
import Canon.Lemmas.FurtherProofs.EmbeddedBridge.Sides

/-!
# The Tait colouring conjecture for webs with an embedded bridge

The conjecture says that for a planar web the dimension of `J♯` is the number of Tait colourings.
For a web with an embedded bridge, planar or not, both numbers are zero: the parity of the ends on
one side of the bridge excludes a colouring, and for data without a perturbation the complex has no
generator.  What is missing for the full statement of the conjecture for these webs is that the
homology does not depend on the data.

## Main results

* `FurtherProofs.EmbeddedBridge.exists_finrank_homology_eq_taitCount`: some data of a web with an
  embedded bridge have homology of dimension the number of Tait colourings.
* `FurtherProofs.EmbeddedBridge.finrank_homology_eq_taitCount_of_invariant`: so do all data, if
  all data of the web have isomorphic homology.
-/

open InstantonWeb

noncomputable section

namespace FurtherProofs.EmbeddedBridge

variable {K : Web} {e : K.Edge}

/-- **The colouring conjecture for webs with an embedded bridge.**  A web with an embedded bridge
has no Tait colouring, and it has data for its instanton homology with zero group. -/
theorem exists_finrank_homology_eq_taitCount (h : K.IsEmbeddedBridge e) :
    K.taitCount = 0 ∧ ∃ a : SharpData K, Module.Finite (ZMod 2) a.homology ∧
      Module.finrank (ZMod 2) a.homology = K.taitCount := by
  have h0 := taitCount_eq_zero_of_isEmbeddedBridge h
  obtain ⟨a, -, ha⟩ := exists_sharpData h
  exact ⟨h0, a, inferInstance, by rw [h0, Module.finrank_zero_of_subsingleton]⟩

/-- If any two data of a web with an embedded bridge have isomorphic homology, then the colouring
conjecture holds for the web as it is stated. -/
theorem finrank_homology_eq_taitCount_of_invariant (h : K.IsEmbeddedBridge e)
    (hinv : ∀ a b : SharpData K, Nonempty (a.homology ≃ₗ[ZMod 2] b.homology)) :
    Nonempty (SharpData K) ∧ ∀ a : SharpData K, Module.Finite (ZMod 2) a.homology ∧
      Module.finrank (ZMod 2) a.homology = K.taitCount := by
  obtain ⟨-, a, ha, ha'⟩ := exists_finrank_homology_eq_taitCount h
  refine ⟨⟨a⟩, fun b => ?_⟩
  obtain ⟨φ⟩ := hinv a b
  exact ⟨Module.Finite.equiv φ, φ.finrank_eq.symm.trans ha'⟩

end FurtherProofs.EmbeddedBridge

end
