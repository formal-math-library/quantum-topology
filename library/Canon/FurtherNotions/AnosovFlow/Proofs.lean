/-
Anosov representations of word-hyperbolic groups and singular value gaps: proof.
-/
import Canon.Lemmas.FurtherNotions.FlowSpace.Equivalence
import Canon.Lemmas.FurtherNotions.FlowSpace.Nonempty
import Canon.FurtherNotions.AnosovFlow.Statements

/-!
# Anosov representations and singular value gaps: proof

A word-hyperbolic group has a flow space, and over every flow space a homomorphism to `PGL_m(ℝ)` is
Anosov with respect to the Borel subgroup exactly when its singular value gaps grow at least
linearly in the word length.

## Main results

* `FurtherNotions.exists_flowSpace_and_isBorelAnosov_iff_proved`
-/

open FockGoncharov

namespace FurtherNotions

universe u v

/-- Anosov representations through singular value gaps.

Route: the source defines Anosov representations over the flow space of Gromov and Mineyev; the
equivalence with the gaps is a theorem of Kapovich, Leeb and Porti, of Guéritaud, Guichard, Kassel
and Wienhard, and of Bochi, Potrie and Sambarino.  `FlowSpace.nonempty` gives the flow space, with
the boundary as in `FlowSpace.IsTwinCompactification.exists_homeomorph`.  From the contraction to
the gaps: `FlowSpace.exists_ratio_le_of_flags` along the orbits, which by `FlowSpace.exists_orbits`
pass near every element of the group.  From the gaps to the contraction: the limit flags are
`FlowSpace.boundaryFlag`, and `FlowSpace.exists_contraction_pairLine` is the domination, with a
metric for it.  Departures: the flow space of `FlowSpace.IsWeights.exists_space` is built from sums
of weights near a line and not from a hyperbolic metric on the space; the flags are transverse
because they are the images and kernels of the dominated splitting, without the Morse lemma for
symmetric spaces. -/
theorem exists_flowSpace_and_isBorelAnosov_iff_proved {G : Type u} [Group G]
    (hG : Group.IsWordHyperbolic G) {S : Set G} (hS : S.Finite) (hgen : Subgroup.closure S = ⊤) :
    Nonempty (FlowSpace.{u, u} S) ∧ ∀ (Φ : FlowSpace.{u, v} S) (m : ℕ) (ρ : G →* RealPGL m),
      Φ.IsBorelAnosov ρ ↔ IsBorelAnosov S ρ :=
  ⟨FlowSpace.nonempty hG hS hgen, fun _ _ _ => FlowSpace.isBorelAnosov_iff hG hS hgen⟩

end FurtherNotions
