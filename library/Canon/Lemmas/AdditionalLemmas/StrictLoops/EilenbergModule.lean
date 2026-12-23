import Canon.Lemmas.AdditionalLemmas.StrictLoops.EilenbergMacLane
import Canon.Lemmas.AdditionalLemmas.StrictLoops.IntegerModule

/-!
# Eilenberg–MacLane modules over the discrete ring of integers

## Main definitions

* `AdditionalLemmas.StrictLoops.eilenbergModule P B`: the Eilenberg–MacLane spectrum of an abelian group
  `B`, as a module over the discrete `E∞` ring space `ℤ`.

## Main results

* `AdditionalLemmas.StrictLoops.nonempty_pi_zero_eilenbergModule`,
  `AdditionalLemmas.StrictLoops.subsingleton_pi_eilenbergModule`: its homotopy groups.
-/

noncomputable section

open scoped Topology Topology.Homotopy

namespace AdditionalLemmas.StrictLoops

variable (P : Operad.EInfinityPair.{0}) (B : Type) [AddCommGroup B]

/-- The Eilenberg–MacLane spectrum of an abelian group, as a module over the discrete ring `ℤ`. -/
def eilenbergModule : (EInfinityRingSpace.ofCommRing P ℤ).RingSpaceHomotopyModule :=
  windModule (intValue P) (eilenbergSequence B)

/-- The group `π₀M` is `B`. -/
theorem nonempty_pi_zero_eilenbergModule :
    Nonempty ((eilenbergModule P B).homotopyGroup 0 ≃* Multiplicative B) := by
  obtain ⟨e⟩ := nonempty_pi_eilenbergSequence B 1
  exact ⟨(HomotopyGroup.loopsEquiv (w := (eilenbergSequence B).base 3) 2).trans e⟩

/-- The groups `πₖM` vanish for `k ≠ 0`. -/
theorem subsingleton_pi_eilenbergModule {k : ℤ} (hk : k ≠ 0) :
    Subsingleton ((eilenbergModule P B).homotopyGroup k) :=
  have := subsingleton_pi_eilenbergSequence B (n := (-k).toNat + 2 + 1) (k := k.toNat + 1 + 1)
    (by omega)
  (HomotopyGroup.loopsEquiv (w := (eilenbergSequence B).base ((-k).toNat + 2 + 1))
    (k.toNat + 1 + 1)).toEquiv.subsingleton

end AdditionalLemmas.StrictLoops
