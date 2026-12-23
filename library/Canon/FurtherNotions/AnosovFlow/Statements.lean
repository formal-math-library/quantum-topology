/-
Anosov representations of word-hyperbolic groups and singular value gaps: statement.
-/
import Canon.GroupTheory.WordHyperbolic
import Canon.FurtherNotions.AnosovFlow.Representation

/-!
# Anosov representations and singular value gaps

Over the flow space of a word-hyperbolic group, the representations that are Anosov with respect to
the Borel subgroup are those whose singular value gaps grow at least linearly in the word length.
-/

open FockGoncharov

namespace FurtherNotions

universe u v

/-- **Anosov representations through singular value gaps.**  Let `G` be a word-hyperbolic group and
`S` a finite generating set.  Then `G` has a flow space, and over every flow space a homomorphism
`ρ : G → PGL_m(ℝ)` is Anosov with respect to the Borel subgroup, in the sense of Labourie, Guichard
and Wienhard, exactly when the logarithms of its singular value gaps grow at least linearly in the
word length.

Catalogue: qt-thm-w-std-bridge-1-27-is-borel-anosov -/
theorem exists_flowSpace_and_isBorelAnosov_iff {G : Type u} [Group G]
    (hG : Group.IsWordHyperbolic G) {S : Set G} (hS : S.Finite) (hgen : Subgroup.closure S = ⊤) :
    Nonempty (FlowSpace.{u, u} S) ∧ ∀ (Φ : FlowSpace.{u, v} S) (m : ℕ) (ρ : G →* RealPGL m),
      Φ.IsBorelAnosov ρ ↔ IsBorelAnosov S ρ :=
  sorry

end FurtherNotions
