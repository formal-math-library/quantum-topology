/-
Closures of braids are short-circuit closures.
-/
import Canon.Braid.Closure
import Canon.Braid.ShortCircuit
import Canon.Lemmas.Braid.ClosedBraid.WellDefined
import Canon.Lemmas.Braid.ShortCircuitClosure.ClosedBraid
import Canon.Lemmas.Braid.ShortCircuitClosure.LayeredContent
import Canon.Lemmas.Braid.ShortCircuitGamma
import Canon.Lemmas.Braid.ShortCircuitUnknot
import Canon.Lemmas.Braid.ShortCircuitWord

/-!
# Closures of braids are short-circuit closures

Let `q` be a pure braid on `k + 1` strands and let `c` be the braid of the cycle word on these
strands: the last strand passes behind all the others.  The closure of `q * c` is a knot.  This
file shows that it is the short-circuit closure of the double of `q`, the pure braid on
`2 * k + 1` strands whose even strands perform `q` behind the odd strands, which are straight.

## Main results

* `Braid.ShortCircuitClosure.isShortCircuitClosure_doubling`: the statement for `k ≥ 1`.
* `Braid.exists_cycle_hom_isShortCircuitClosure`: there are braids `c k` with one cycle and
  homomorphisms `ι k` of the pure braid groups such that every closure of `q * c k` is a
  short-circuit closure of `ι k q`.
-/

open scoped Manifold

open Set

namespace Braid

open IsShortCircuitClosure BoxFamily

/-- The planar serpentine on `2 * n + 1` strands is in short-circuit position for the empty
word. -/
theorem OddSerpentine.inPosition_planar {n : ℕ} (hn : 1 ≤ n) :
    InPosition ([] : List (Fin (2 * n + 1 - 1) × Bool)) (OddSerpentine.planar n hn) := by
  refine ⟨OddSerpentine.planar_carrier_inter_braidBox hn, ?_, ?_, ?_, ?_⟩
  · intro p hp _
    obtain ⟨i, t, rfl⟩ := Knot.Link.mem_carrier.1 hp
    exact OddSerpentine.planar_apply_one hn i t
  · intro j hj
    exact OddSerpentine.planar_arc_top hn hj
  · intro j hj
    exact OddSerpentine.planar_arc_bottom hn hj
  · exact OddSerpentine.planar_arc_back hn

/-- The knot made of one straight strand and of a planar arc is in short-circuit position for
the empty word on one strand. -/
theorem ShortCircuitWitness.inPosition_dKnot :
    InPosition ([] : List (Fin (2 * 0 + 1 - 1) × Bool)) ShortCircuitWitness.dKnot := by
  refine ⟨ShortCircuitWitness.dKnot_carrier_inter_braidBox, ?_, ?_, ?_, ?_⟩
  · intro p hp _
    obtain ⟨i, t, rfl⟩ := Knot.Link.mem_carrier.1 hp
    exact ShortCircuitWitness.dKnot_apply_one i t
  · intro j hj
    exact absurd hj (Nat.not_lt_zero j)
  · intro j hj
    exact absurd hj (Nat.not_lt_zero j)
  · have h := ShortCircuitWitness.dKnot_runs
    simpa [RunsOutside] using h

namespace ShortCircuitClosure

variable {k : ℕ}

/-- **The closure of a pure braid followed by the cycle braid is the short-circuit closure of
the double of the pure braid**, for `k ≥ 1`: if `q` is a pure braid on `k + 1` strands, every
closure of the product of `q` and the braid of the cycle word, whose last strand passes behind
all the others, is a short-circuit closure of the pure braid on `2 * k + 1` strands whose even
strands perform `q` behind the odd ones. -/
theorem isShortCircuitClosure_doubling (hk : 1 ≤ k) (q : ↥(PureBraidGroup (k + 1)))
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : IsClosure ((q : BraidGroup (k + 1)) *
      BraidGroup.mk (k + 1) (FreeGroup.mk (cycleWord false k))) K) :
    IsShortCircuitClosure (InfinitePureBraidGroup.of k (PureBraidGroup.doubling true k q)) K := by
  -- a word of the pure braid
  obtain ⟨g, hg⟩ := BraidGroup.mk_surjective (k + 1) (q : BraidGroup (k + 1))
  obtain ⟨v, rfl⟩ := Quot.exists_rep g
  have hqv : BraidGroup.mk (k + 1) (FreeGroup.mk v) = (q : BraidGroup (k + 1)) := hg
  have hvmem : BraidGroup.mk (k + 1) (FreeGroup.mk v) ∈ PureBraidGroup (k + 1) := by
    rw [hqv]
    exact q.2
  have hv : strandPerm v = 1 := strandPerm_eq_one hvmem
  -- the closed braid of the word of the product that starts in the slot `0`
  have hperm₀ : strandPerm (v ++ cycleWord false k) = strandPerm (cycleWord false k) := by
    rw [strandPerm_append, hv, mul_one]
  have hf : ∀ j : Fin (k + 1), ∃! c : Fin 1,
      (strandPerm (v ++ cycleWord false k)).SameCycle ((fun _ => 0 : Fin 1 → Fin (k + 1)) c) j :=
    fun j => ⟨0, by rw [hperm₀]; exact sameCycle_strandPerm_cycleWord false k 0 j,
      fun c _ => Subsingleton.elim c 0⟩
  have hL₀ := ClosedBraid.isClosedBraidFrom_closedBraid (v ++ cycleWord false k) _ hf
  obtain ⟨w, L', hw, hL', hiso'⟩ := hK
  have hmk : BraidGroup.mk (k + 1) (FreeGroup.mk w) =
      BraidGroup.mk (k + 1) (FreeGroup.mk (v ++ cycleWord false k)) := by
    rw [hw, ← FreeGroup.mul_mk, map_mul, hqv]
  have iso₀ : (ClosedBraid.closedBraid (v ++ cycleWord false k) _ hf).IsotopicB K :=
    (Knot.Link.equivalent_iff_isotopic.1
      (hL'.equivalent_of_mk_eq hmk ⟨_, hL₀⟩)).symm.trans hiso'
  -- the serpentine with the layered double of the word in the box
  obtain ⟨c, σ, α, β, hprof, hcont⟩ := exists_isBoxContent_layered v hv
  obtain ⟨L, iso₁, hL⟩ := exists_isotopicB_curve hk hcont hL₀
  -- the serpentine with the geometric braid of the doubled word in the box
  have hdw : strandPerm (doubleWord true v) = 1 := (strandPerm_doubleWord_eq_one_iff true v).2 hv
  have hperm : strandPerm (doubleWord true v) =
      strandPerm ([] : List (Fin (2 * k + 1 - 1) × Bool)) := by
    rw [hdw, strandPerm_nil]
  have hpl := OddSerpentine.inPosition_planar hk
  have hemb := isEmbCurve_wordCurve hpl.1 hperm
  have hKv : ∀ t, hemb.link 0 t = wordCurve (OddSerpentine.planar k hk)
      ([] : List (Fin (2 * k + 1 - 1) × Bool)) (doubleWord true v) t :=
    fun t => Vassiliev.IsEmbCurve.link_apply hemb 0 t
  have hpos : InPosition (doubleWord true v) hemb.link :=
    (hpl.of_wordCurve strandPerm_nil hdw hKv).1
  have iso₂ : hemb.link.IsotopicB L := isotopicB_layered hprof hpl.1 hperm hKv hL
  -- the element of `P_∞`
  have hmem : BraidGroup.mk (2 * k + 1) (FreeGroup.mk (doubleWord true v)) ∈
      PureBraidGroup (2 * k + 1) :=
    (BraidGroup.mk_doubleWord_mem_pureBraidGroup_iff true v).2 hvmem
  refine ⟨k, doubleWord true v, hmem, ?_, hemb.link, (iso₂.trans iso₁.symm).trans iso₀, hpos⟩
  congr 1
  apply Subtype.ext
  rw [PureBraidGroup.coe_doubling, ← hqv]
  exact BraidGroup.mk_doubleWord true v

end ShortCircuitClosure

/-- **Closures of braids are short-circuit closures.** There are braids `c k` on `k + 1` strands
whose permutation is one cycle, and homomorphisms `ι k` from the pure braids on `k + 1` strands
to those on `2 * k + 1` strands, such that every closure of `q * c k` is a short-circuit closure
of `ι k q`: `c k` is the braid of the cycle word, whose last strand passes behind all the others,
and `ι k` doubles a pure braid, which is then performed by the even strands behind the odd
ones. -/
theorem exists_cycle_hom_isShortCircuitClosure :
    ∃ (c : ∀ k : ℕ, BraidGroup (k + 1))
      (ι : ∀ k : ℕ, ↥(PureBraidGroup (k + 1)) →* ↥(PureBraidGroup (2 * k + 1))),
      (∀ (k : ℕ) (i j : Fin (k + 1)), (BraidGroup.toPerm (k + 1) (c k)).SameCycle i j) ∧
      ∀ (k : ℕ) (q : ↥(PureBraidGroup (k + 1)))
        (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1),
        IsClosure ((q : BraidGroup (k + 1)) * c k) K →
          IsShortCircuitClosure (InfinitePureBraidGroup.of k (ι k q)) K := by
  refine ⟨fun k => BraidGroup.mk (k + 1) (FreeGroup.mk (cycleWord false k)),
    fun k => PureBraidGroup.doubling true k,
    fun k i j => sameCycle_toPerm_mk_cycleWord false k i j, fun k q K hK => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · -- one strand: the closure is the unknot
    have hsub : Subsingleton (BraidGroup (0 + 1)) := BraidGroup.subsingleton_of_le_one le_rfl
    have hsub' : Subsingleton (BraidGroup (2 * 0 + 1)) := BraidGroup.subsingleton_of_le_one le_rfl
    have hK' : IsClosure (1 : BraidGroup 1) K := by
      have e : (q : BraidGroup (0 + 1)) *
          BraidGroup.mk (0 + 1) (FreeGroup.mk (cycleWord false 0)) = 1 := Subsingleton.elim _ _
      rw [e] at hK
      exact hK
    have iso : K.IsotopicB Knot.unknot :=
      Knot.Link.equivalent_iff_isotopic.1 (hK'.equivalent ClosedBraid.isClosure_one_unknot)
    have hmem : BraidGroup.mk (2 * 0 + 1)
        (FreeGroup.mk ([] : List (Fin (2 * 0 + 1 - 1) × Bool))) ∈ PureBraidGroup (2 * 0 + 1) := by
      rw [← FreeGroup.one_eq_mk, map_one]
      exact (PureBraidGroup (2 * 0 + 1)).one_mem
    refine ⟨0, [], hmem, ?_, ShortCircuitWitness.dKnot,
      ShortCircuitWitness.dKnot_isotopic_unknot.trans iso.symm,
      ShortCircuitWitness.inPosition_dKnot⟩
    congr 1
    exact Subtype.ext (Subsingleton.elim _ _)
  · exact ShortCircuitClosure.isShortCircuitClosure_doubling hk q hK

end Braid
