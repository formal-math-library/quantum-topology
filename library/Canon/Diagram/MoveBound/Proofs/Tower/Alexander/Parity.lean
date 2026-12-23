/-
The parts of the plane that an odd number of curves enclose.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Layering
import Canon.Lemmas.Jordan.CirclePartition

/-!
# Horizontal pieces

Off finitely many curves, being inside an odd number of them is locally constant.  Hence a
horizontal piece that lies in two disjoint closed sets splits as the curves do, and a curve with a
free inside can be taken away from a horizontal piece.  Curves from two families that agree outside
a convex window, one family avoiding the open window, are nested or apart.

## Main statements

* `LowDimensionalTopology.Tower.levelFill_inter_of_separated`: the splitting.
* `LowDimensionalTopology.Tower.laminar_of_window`: nested or apart.
* `LowDimensionalTopology.Tower.exists_free_inside`: a curve with a free inside.
* `LowDimensionalTopology.Tower.levelFill_erase`: taking away a free curve.
-/

open Set Jordan Filter Topology

namespace LowDimensionalTopology.Tower

variable {ι : Type*} {s t up down : Finset ι} {J : ι → Set ℂ} {C P : Set ℂ}

/-! ### Parity -/

theorem mem_oddInside {z : ℂ} [DecidablePred fun i => z ∈ inside (J i)] :
    z ∈ oddInside s J ↔ Odd (s.filter fun i => z ∈ inside (J i)).card := by
  unfold oddInside
  simp only [mem_ofPred_eq]
  convert Iff.rfl

/-- The parities of two disjoint families add up. -/
theorem oddInside_union [DecidableEq ι] (h : Disjoint s t) :
    oddInside (s ∪ t) J = symmDiff (oddInside s J) (oddInside t J) := by
  classical
  ext z
  rw [mem_symmDiff, mem_oddInside, mem_oddInside, mem_oddInside, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter h), Nat.odd_add,
    ← Nat.not_odd_iff_even]
  tauto

@[simp]
theorem oddInside_empty : oddInside (∅ : Finset ι) J = ∅ := by
  classical
  ext z
  simp [mem_oddInside]

@[simp]
theorem oddInside_singleton (i : ι) : oddInside {i} J = inside (J i) := by
  classical
  ext z
  by_cases h : z ∈ inside (J i) <;> simp [mem_oddInside, Finset.filter_singleton, h]

/-- Only bounded sets are enclosed. -/
theorem isBounded_oddInside (hJ : ∀ i ∈ s, IsCompact (J i)) :
    Bornology.IsBounded (oddInside s J) := by
  classical
  refine ((Bornology.isBounded_biUnion s.finite_toSet).2 fun i hi =>
    isBounded_inside (hJ i hi)).subset fun z hz => ?_
  obtain ⟨i, hi⟩ := Finset.card_pos.1 (mem_oddInside.1 hz).pos
  rw [Finset.mem_filter] at hi
  exact mem_biUnion (Finset.mem_coe.2 hi.1) hi.2

/-- Off the curves the parity is locally constant. -/
theorem eventually_mem_oddInside_iff (hJ : ∀ i ∈ s, IsClosed (J i)) {z : ℂ}
    (hz : ∀ i ∈ s, z ∉ J i) : ∀ᶠ w in 𝓝 z, (w ∈ oddInside s J ↔ z ∈ oddInside s J) := by
  classical
  have key : ∀ i ∈ s, ∀ᶠ w in 𝓝 z, (w ∈ inside (J i) ↔ z ∈ inside (J i)) := fun i hi => by
    rcases mem_inside_or_mem_outside (hz i hi) with h | h
    · filter_upwards [(isOpen_inside (hJ i hi)).mem_nhds h] with w hw
      exact iff_of_true hw h
    · filter_upwards [(isOpen_outside (hJ i hi)).mem_nhds h] with w hw
      exact iff_of_false (fun hw' => (disjoint_inside_outside (J i)).le_bot ⟨hw', hw⟩)
        (fun hz' => (disjoint_inside_outside (J i)).le_bot ⟨hz', h⟩)
  filter_upwards [s.eventually_all.2 key] with w hw
  rw [mem_oddInside, mem_oddInside, Finset.filter_congr hw]

/-- The parity of all the curves of a horizontal piece is locally constant off them. -/
theorem eventually_mem_symmDiff_iff (hJ : ∀ i, i ∈ up ∨ i ∈ down → IsClosed (J i)) {z : ℂ}
    (hz : ∀ i, i ∈ up ∨ i ∈ down → z ∉ J i) :
    ∀ᶠ w in 𝓝 z, (w ∈ symmDiff (oddInside up J) (oddInside down J) ↔
      z ∈ symmDiff (oddInside up J) (oddInside down J)) := by
  filter_upwards [eventually_mem_oddInside_iff (fun i hi => hJ i (.inl hi))
      (fun i hi => hz i (.inl hi)), eventually_mem_oddInside_iff (fun i hi => hJ i (.inr hi))
      (fun i hi => hz i (.inr hi))] with w h1 h2
  simp only [mem_symmDiff, h1, h2]

/-- The curves of a horizontal piece make a compact set. -/
theorem isCompact_fillCurves (hJ : ∀ i, i ∈ up ∨ i ∈ down → IsCompact (J i)) :
    IsCompact (⋃ i, ⋃ (_ : i ∈ up ∨ i ∈ down), J i) := by
  classical
  have h : (⋃ i, ⋃ (_ : i ∈ up ∨ i ∈ down), J i) = ⋃ i ∈ up ∪ down, J i := by simp
  exact h ▸ (up ∪ down).isCompact_biUnion fun i hi => hJ i (Finset.mem_union.1 hi)

/-- The parity set less the curves is open. -/
theorem isOpen_parity_diff (hJ : ∀ i, i ∈ up ∨ i ∈ down → IsCompact (J i)) :
    IsOpen (symmDiff (oddInside up J) (oddInside down J) \
      ⋃ i, ⋃ (_ : i ∈ up ∨ i ∈ down), J i) := by
  refine isOpen_iff_mem_nhds.2 fun z ⟨hzP, hzC⟩ => ?_
  filter_upwards [(isCompact_fillCurves hJ).isClosed.isOpen_compl.mem_nhds hzC,
    eventually_mem_symmDiff_iff (fun i hi => (hJ i hi).isClosed)
      (fun i hi h => hzC (mem_iUnion₂.2 ⟨i, hi, h⟩))] with w hwC hwP
  exact ⟨hwP.2 hzP, hwC⟩

/-! ### Horizontal pieces -/

theorem levelFill_comm : levelFill up down J = levelFill down up J := by
  simp only [levelFill, symmDiff_comm (oddInside up J), or_comm]

@[simp]
theorem levelFill_empty : levelFill (∅ : Finset ι) ∅ J = ∅ := by
  simp [levelFill]

/-- A single curve is filled by its cell. -/
theorem levelFill_singleton {i : ι} (hi : IsJordanCurve (J i)) :
    levelFill {i} ∅ J = cell (J i) := by
  have h : (⋃ j, ⋃ (_ : j ∈ ({i} : Finset ι) ∨ j ∈ (∅ : Finset ι)), J j) = J i := by simp
  rw [levelFill, h, oddInside_singleton, oddInside_empty, hi.cell_eq_closure,
    show symmDiff (inside (J i)) ∅ = inside (J i) from symmDiff_bot _,
    (disjoint_inside (J i)).sdiff_eq_left]

/-- Two relations, each locally constant off its own closed set, that agree off both sets and hold
off a bounded set, hold off their sets. -/
theorem forall_notMem_of_agree {C₁ C₂ B : Set ℂ} {r₁ r₂ : ℂ → Prop} (hC₁ : IsClosed C₁)
    (hC₂ : IsClosed C₂) (hd : Disjoint C₁ C₂)
    (h₁ : ∀ z ∉ C₁, ∀ᶠ w in 𝓝 z, (r₁ w ↔ r₁ z)) (h₂ : ∀ z ∉ C₂, ∀ᶠ w in 𝓝 z, (r₂ w ↔ r₂ z))
    (hagree : ∀ z, z ∉ C₁ → z ∉ C₂ → (r₁ z ↔ r₂ z)) (hB : Bornology.IsBounded B)
    (hout : ∀ z ∉ B, z ∉ C₁ ∧ r₁ z) : ∀ z ∉ C₁, r₁ z := by
  set G := {z | (z ∈ C₁ → r₂ z) ∧ (z ∉ C₁ → r₁ z)} with hGdef
  have hGloc : ∀ z, ∀ᶠ w in 𝓝 z, (w ∈ G ↔ z ∈ G) := fun z => by
    by_cases hz : z ∈ C₁
    · have hz₂ : z ∉ C₂ := fun h => hd.le_bot ⟨hz, h⟩
      filter_upwards [hC₂.isOpen_compl.mem_nhds hz₂, h₂ z hz₂] with w hw hw'
      by_cases h : w ∈ C₁
      · simp [hGdef, hz, h, hw']
      · simp [hGdef, hz, h, hagree w h hw, hw']
    · filter_upwards [hC₁.isOpen_compl.mem_nhds hz, h₁ z hz] with w hw hw'
      simp [hGdef, hz, show w ∉ C₁ from hw, hw']
  have hG : IsClopen G := by
    refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun z hz => ?_),
      isOpen_iff_mem_nhds.2 fun z hz => ?_⟩
    · filter_upwards [hGloc z] with w hw using fun h => hz (hw.1 h)
    · filter_upwards [hGloc z] with w hw using hw.2 hz
  obtain ⟨a, ha⟩ : Bᶜ.Nonempty := nonempty_compl.2 fun h =>
    NormedSpace.unbounded_univ ℝ ℂ (h ▸ hB)
  have hGu : G = univ := (isClopen_iff.1 hG).resolve_left
    (Nonempty.ne_empty ⟨a, fun h => ((hout a ha).1 h).elim, fun _ => (hout a ha).2⟩)
  exact fun z hz => (hGu ▸ mem_univ z : z ∈ G).2 hz

/-- A horizontal piece in two disjoint closed sets splits as its curves do. -/
theorem levelFill_inter_of_separated (hJ : ∀ i, i ∈ up ∨ i ∈ down → IsCompact (J i))
    {F₁ F₂ : Set ℂ} (hF₁ : IsClosed F₁) (hF₂ : IsClosed F₂) (hF : Disjoint F₁ F₂)
    (hfill : levelFill up down J ⊆ F₁ ∪ F₂) (p : ι → Prop) [DecidablePred p]
    (h₁ : ∀ i, i ∈ up ∨ i ∈ down → p i → J i ⊆ F₁)
    (h₂ : ∀ i, i ∈ up ∨ i ∈ down → ¬ p i → J i ⊆ F₂) :
    levelFill up down J ∩ F₁ = levelFill (up.filter p) (down.filter p) J := by
  classical
  set C := ⋃ i, ⋃ (_ : i ∈ up ∨ i ∈ down), J i with hCdef
  set P := symmDiff (oddInside up J) (oddInside down J) with hPdef
  set C₁ := ⋃ i, ⋃ (_ : i ∈ up.filter p ∨ i ∈ down.filter p), J i with hC₁def
  set C₂ := ⋃ i, ⋃ (_ : i ∈ up.filter (fun i => ¬ p i) ∨ i ∈ down.filter fun i => ¬ p i), J i
    with hC₂def
  set P₁ := symmDiff (oddInside (up.filter p) J) (oddInside (down.filter p) J) with hP₁def
  set P₂ := symmDiff (oddInside (up.filter fun i => ¬ p i) J)
    (oddInside (down.filter fun i => ¬ p i) J) with hP₂def
  set Q₁ := (P \ C) ∩ F₁ with hQ₁def
  set Q₂ := (P \ C) ∩ F₂ with hQ₂def
  have hm₁ : ∀ i, i ∈ up.filter p ∨ i ∈ down.filter p → (i ∈ up ∨ i ∈ down) ∧ p i := by
    intro i hi
    simp only [Finset.mem_filter] at hi
    tauto
  have hm₂ : ∀ i, i ∈ up.filter (fun i => ¬ p i) ∨ i ∈ down.filter (fun i => ¬ p i) →
      (i ∈ up ∨ i ∈ down) ∧ ¬ p i := by
    intro i hi
    simp only [Finset.mem_filter] at hi
    tauto
  have hC₁F : C₁ ⊆ F₁ := iUnion₂_subset fun i hi => h₁ i (hm₁ i hi).1 (hm₁ i hi).2
  have hC₂F : C₂ ⊆ F₂ := iUnion₂_subset fun i hi => h₂ i (hm₂ i hi).1 (hm₂ i hi).2
  have hCsub : ∀ z, z ∈ C ↔ z ∈ C₁ ∨ z ∈ C₂ := fun z => by
    simp only [hCdef, hC₁def, hC₂def, mem_iUnion, Finset.mem_filter]
    constructor
    · rintro ⟨i, hi, hz⟩
      by_cases hp : p i
      · exact .inl ⟨i, by tauto, hz⟩
      · exact .inr ⟨i, by tauto, hz⟩
    · rintro (⟨i, hi, hz⟩ | ⟨i, hi, hz⟩) <;> exact ⟨i, by tauto, hz⟩
  have hsplit : ∀ z, z ∈ P ↔ (z ∈ P₁ ↔ z ∉ P₂) := fun z => by
    have hu : oddInside up J = symmDiff (oddInside (up.filter p) J)
        (oddInside (up.filter fun i => ¬ p i) J) := by
      rw [← oddInside_union (Finset.disjoint_filter_filter_not up up p),
        Finset.filter_union_filter_not_eq]
    have hd : oddInside down J = symmDiff (oddInside (down.filter p) J)
        (oddInside (down.filter fun i => ¬ p i) J) := by
      rw [← oddInside_union (Finset.disjoint_filter_filter_not down down p),
        Finset.filter_union_filter_not_eq]
    simp only [hPdef, hP₁def, hP₂def, hu, hd, mem_symmDiff]
    tauto
  have hPclosure : P \ C ⊆ F₁ ∪ F₂ := subset_closure.trans hfill
  have hCcl : IsClosed C := (isCompact_fillCurves hJ).isClosed
  have hevP : ∀ z ∉ C, ∀ᶠ w in 𝓝 z, w ∉ C ∧ (w ∈ P ↔ z ∈ P) := fun z hz => by
    filter_upwards [hCcl.isOpen_compl.mem_nhds hz,
      eventually_mem_symmDiff_iff (fun i hi => (hJ i hi).isClosed)
        (fun i hi h => hz (mem_iUnion₂.2 ⟨i, hi, h⟩))] with w hw1 hw2
    exact ⟨hw1, hw2⟩
  -- on one side, the piece in that set and the parity of its curves differ by a locally
  -- constant amount
  have hlocal : ∀ (Q F F' C' C'' P' : Set ℂ), Q = (P \ C) ∩ F → IsClosed F → IsClosed F' →
      (∀ z, z ∈ P \ C → z ∈ F ∨ z ∈ F') → C'' ⊆ F' → Disjoint F F' →
      (∀ z, z ∈ C ↔ z ∈ C' ∨ z ∈ C'') →
      (∀ z ∉ C', ∀ᶠ w in 𝓝 z, (w ∈ P' ↔ z ∈ P')) →
      ∀ z ∉ C', ∀ᶠ w in 𝓝 z, ((w ∈ Q ↔ w ∈ P') ↔ (z ∈ Q ↔ z ∈ P')) := by
    intro Q F F' C' C'' P' hQ hFc hF'c hcov hC'' hFF hCeq hP' z hz
    suffices h : ∀ᶠ w in 𝓝 z, (w ∈ Q ↔ z ∈ Q) by
      filter_upwards [h, hP' z hz] with w hw1 hw2
      rw [hw1, hw2]
    by_cases hzF : z ∈ F
    · have hzF' : z ∉ F' := fun h => hFF.le_bot ⟨hzF, h⟩
      have hzC : z ∉ C := fun h => ((hCeq z).1 h).elim hz fun h' => hzF' (hC'' h')
      filter_upwards [hevP z hzC, hF'c.isOpen_compl.mem_nhds hzF'] with w ⟨hwC, hwP⟩ hwF'
      rw [hQ]
      refine ⟨fun h => ⟨⟨hwP.1 h.1.1, hzC⟩, hzF⟩, fun h => ?_⟩
      exact ⟨⟨hwP.2 h.1.1, hwC⟩, (hcov w ⟨hwP.2 h.1.1, hwC⟩).resolve_right hwF'⟩
    · filter_upwards [hFc.isOpen_compl.mem_nhds hzF] with w hw
      rw [hQ]
      exact iff_of_false (fun h => hw h.2) (fun h => hzF h.2)
  have hev₁ : ∀ z ∉ C₁, ∀ᶠ w in 𝓝 z, (w ∈ P₁ ↔ z ∈ P₁) := fun z hz =>
    eventually_mem_symmDiff_iff (fun i hi => (hJ i (hm₁ i hi).1).isClosed)
      (fun i hi h => hz (mem_iUnion₂.2 ⟨i, hi, h⟩))
  have hev₂ : ∀ z ∉ C₂, ∀ᶠ w in 𝓝 z, (w ∈ P₂ ↔ z ∈ P₂) := fun z hz =>
    eventually_mem_symmDiff_iff (fun i hi => (hJ i (hm₂ i hi).1).isClosed)
      (fun i hi h => hz (mem_iUnion₂.2 ⟨i, hi, h⟩))
  have hloc₁ := hlocal Q₁ F₁ F₂ C₁ C₂ P₁ rfl hF₁ hF₂ (fun z hz => hPclosure hz) hC₂F hF hCsub
    hev₁
  have hloc₂ := hlocal Q₂ F₂ F₁ C₂ C₁ P₂ rfl hF₂ hF₁ (fun z hz => (hPclosure hz).symm) hC₁F
    hF.symm (fun z => (hCsub z).trans or_comm) hev₂
  have hagree : ∀ z ∉ C, ((z ∈ Q₁ ↔ z ∈ P₁) ↔ (z ∈ Q₂ ↔ z ∈ P₂)) := fun z hz => by
    by_cases hP' : z ∈ P
    · have hs := (hsplit z).1 hP'
      rcases hPclosure ⟨hP', hz⟩ with h | h
      · have hq₁ : z ∈ Q₁ := ⟨⟨hP', hz⟩, h⟩
        have hq₂ : z ∉ Q₂ := fun h' => hF.le_bot ⟨h, h'.2⟩
        simp only [hq₁, hq₂, true_iff, false_iff]
        exact hs
      · have hq₁ : z ∉ Q₁ := fun h' => hF.le_bot ⟨h'.2, h⟩
        have hq₂ : z ∈ Q₂ := ⟨⟨hP', hz⟩, h⟩
        simp only [hq₁, hq₂, true_iff, false_iff]
        by_cases hp : z ∈ P₂ <;> simp [hp] at hs ⊢ <;> exact hs
    · have hq₁ : z ∉ Q₁ := fun h' => hP' h'.1.1
      have hq₂ : z ∉ Q₂ := fun h' => hP' h'.1.1
      have hs := mt (hsplit z).2 hP'
      simp only [hq₁, hq₂, false_iff]
      by_cases hp : z ∈ P₂ <;> simp [hp] at hs ⊢ <;> exact hs
  have hb : Bornology.IsBounded (P ∪ P₁ ∪ C) := by
    have hb' : ∀ u d : Finset ι, (∀ i, i ∈ u ∨ i ∈ d → IsCompact (J i)) →
        Bornology.IsBounded (symmDiff (oddInside u J) (oddInside d J)) := fun u d h =>
      (Bornology.IsBounded.union (isBounded_oddInside fun i hi => h i (.inl hi))
        (isBounded_oddInside fun i hi => h i (.inr hi))).subset symmDiff_le_sup
    exact ((hb' up down hJ).union (hb' _ _ fun i hi => hJ i (hm₁ i hi).1)).union
      (isCompact_fillCurves hJ).isBounded
  have hall : ∀ z ∉ C₁, (z ∈ Q₁ ↔ z ∈ P₁) :=
    forall_notMem_of_agree (r₁ := fun z => z ∈ Q₁ ↔ z ∈ P₁) (r₂ := fun z => z ∈ Q₂ ↔ z ∈ P₂)
      (isCompact_fillCurves fun i hi => hJ i (hm₁ i hi).1).isClosed
      (isCompact_fillCurves fun i hi => hJ i (hm₂ i hi).1).isClosed
      (hF.mono hC₁F hC₂F) hloc₁ hloc₂
      (fun z h₁ h₂ => hagree z fun h => ((hCsub z).1 h).elim h₁ h₂) hb
      fun z hz => ⟨fun h => hz (.inr ((hCsub z).2 (.inl h))),
        iff_of_false (fun h => hz (.inl (.inl h.1.1))) fun h => hz (.inl (.inr h))⟩
  have hQP : Q₁ = P₁ \ C₁ := by
    ext z
    refine ⟨fun h => ?_, fun h => (hall z h.2).2 h.1⟩
    have hzC : z ∉ C₁ := fun h' => h.1.2 ((hCsub z).2 (.inl h'))
    exact ⟨(hall z hzC).1 h, hzC⟩
  have hsum : P \ C = Q₁ ∪ Q₂ := by
    rw [hQ₁def, hQ₂def, ← inter_union_distrib_left, inter_eq_left.2 hPclosure]
  show closure (P \ C) ∩ F₁ = closure (P₁ \ C₁)
  rw [← hQP, hsum, closure_union]
  refine Subset.antisymm ?_ fun z hz => ⟨.inl hz, closure_minimal inter_subset_right hF₁ hz⟩
  rintro z ⟨hz | hz, hzF⟩
  · exact hz
  · exact (hF.le_bot ⟨hzF, closure_minimal inter_subset_right hF₂ hz⟩).elim

/-- A curve with an inside free of all the curves can be taken away: either its cell is in the
piece, or its inside is off the piece and the rest is filled by the piece with that cell. -/
theorem levelFill_erase [DecidableEq ι] (hJ : ∀ i, i ∈ up ∨ i ∈ down → IsCompact (J i)) {i₀ : ι}
    (hi₀ : i₀ ∈ up) (hJ₀ : IsJordanCurve (J i₀))
    (hfree : ∀ i, i ∈ up ∨ i ∈ down → Disjoint (inside (J i₀)) (J i)) :
    cell (J i₀) ⊆ levelFill up down J ∨
      Disjoint (inside (J i₀)) (levelFill up down J) ∧
        levelFill (up.erase i₀) down J = levelFill up down J ∪ cell (J i₀) := by
  set C := ⋃ i, ⋃ (_ : i ∈ up ∨ i ∈ down), J i with hCdef
  set P := symmDiff (oddInside up J) (oddInside down J) with hPdef
  have hev : ∀ z ∈ inside (J i₀), ∀ᶠ w in 𝓝 z, (w ∈ P ↔ z ∈ P) := fun z hz =>
    eventually_mem_symmDiff_iff (fun i hi => (hJ i hi).isClosed)
      (fun i hi h => (hfree i hi).le_bot ⟨hz, h⟩)
  have hinC : Disjoint (inside (J i₀)) C := by
    simp only [hCdef, disjoint_iUnion_right]
    exact hfree
  by_cases hmeet : ∃ z ∈ inside (J i₀), z ∈ P
  · refine .inl ?_
    have hsub : inside (J i₀) ⊆ P := by
      have hA : IsOpen (inside (J i₀) ∩ P) := isOpen_iff_mem_nhds.2 fun z hz => by
        filter_upwards [hJ₀.isOpen_inside.mem_nhds hz.1, hev z hz.1] with w h1 h2
        exact ⟨h1, h2.2 hz.2⟩
      have hB : IsOpen (inside (J i₀) \ P) := isOpen_iff_mem_nhds.2 fun z hz => by
        filter_upwards [hJ₀.isOpen_inside.mem_nhds hz.1, hev z hz.1] with w h1 h2
        exact ⟨h1, fun h => hz.2 (h2.1 h)⟩
      obtain ⟨z, hz⟩ := hmeet
      intro w hw
      by_contra hwP
      obtain ⟨x, -, hx1, hx2⟩ := hJ₀.isConnected_inside.isPreconnected _ _ hA hB
        (fun x hx => (em (x ∈ P)).imp (fun h => ⟨hx, h⟩) fun h => ⟨hx, h⟩)
        ⟨z, hz.1, hz⟩ ⟨w, hw, hw, hwP⟩
      exact hx2.2 hx1.2
    rw [hJ₀.cell_eq_closure]
    exact closure_mono (subset_sdiff.2 ⟨hsub, hinC⟩)
  · push Not at hmeet
    refine .inr ⟨(disjoint_left.2 fun z hz h => ?_), ?_⟩
    · obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 h _ hJ₀.isOpen_inside hz
      exact hmeet w hw1 hw2.1
    · set C' := ⋃ i, ⋃ (_ : i ∈ up.erase i₀ ∨ i ∈ down), J i with hC'def
      set P' := symmDiff (oddInside (up.erase i₀) J) (oddInside down J) with hP'def
      have hPP : ∀ z, z ∈ P' ↔ (z ∈ P ↔ z ∉ inside (J i₀)) := fun z => by
        have hu : oddInside up J = symmDiff (inside (J i₀)) (oddInside (up.erase i₀) J) := by
          rw [← oddInside_singleton (J := J) i₀,
            ← oddInside_union (Finset.disjoint_singleton_left.2 (Finset.notMem_erase i₀ up)),
            ← Finset.insert_eq, Finset.insert_erase hi₀]
        simp only [hPdef, hP'def, hu, mem_symmDiff]
        tauto
      have hCC : C = C' ∪ J i₀ := by
        ext z
        simp only [hCdef, hC'def, mem_union, mem_iUnion, Finset.mem_erase]
        constructor
        · rintro ⟨i, hi, hz⟩
          by_cases h : i = i₀
          · exact .inr (h ▸ hz)
          · exact .inl ⟨i, by tauto, hz⟩
        · rintro (⟨i, hi, hz⟩ | hz)
          · exact ⟨i, by tauto, hz⟩
          · exact ⟨i₀, .inl hi₀, hz⟩
      have hPC : P' \ C = P \ C ∪ inside (J i₀) := by
        ext z
        have h1 : z ∈ inside (J i₀) → z ∉ C := fun h h' => hinC.le_bot ⟨h, h'⟩
        have h2 := hmeet z
        by_cases hin : z ∈ inside (J i₀) <;> by_cases hP : z ∈ P <;>
          simp [hPP, hin, hP] <;> simp_all
      have hdense : closure (P' \ C') = closure (P' \ C) := by
        refine Subset.antisymm (closure_minimal (fun z hz => ?_) isClosed_closure)
          (closure_mono (sdiff_subset_sdiff_right (hCC ▸ subset_union_left)))
        refine mem_closure_iff.2 fun o ho hzo => ?_
        obtain ⟨w, ⟨hw, hwC⟩, hwJ⟩ : ((o ∩ (P' \ C')) \ J i₀).Nonempty := by
          by_contra hne
          rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hne
          have hopen : IsOpen (o ∩ (P' \ C')) := ho.inter (isOpen_parity_diff fun i hi =>
            hJ i (hi.imp_left Finset.mem_of_mem_erase))
          have hint : interior (J i₀) = ∅ := by
            rw [← hJ₀.frontier_inside]
            rw [← frontier_compl]
            exact interior_frontier hJ₀.isOpen_inside.isClosed_compl
          exact (hint ▸ interior_maximal hne hopen) ⟨hzo, hz⟩
        exact ⟨w, hw, hwC.1, hCC ▸ fun h => h.elim hwC.2 hwJ⟩
      show closure (P' \ C') = closure (P \ C) ∪ cell (J i₀)
      rw [hdense, hPC, closure_union, hJ₀.cell_eq_closure]

/-! ### Nested or apart -/

/-- A connected set off a curve is inside or outside; so a curve in the cell of another has its
inside there, and a curve off the inside of another is round it or apart. -/
theorem laminar_of_subset {J K : Set ℂ} (hJ : IsJordanCurve J) (hK : IsJordanCurve K)
    (h : K ⊆ cell J ∨ Disjoint (inside J) K) :
    inside K ⊆ inside J ∨ inside J ⊆ inside K ∨ Disjoint (inside J) (inside K) := by
  rcases h with h | h
  · refine .inl ?_
    obtain ⟨R, hR⟩ := (hJ.isCompact.union hK.isCompact).isBounded.subset_closedBall (0 : ℂ)
    obtain ⟨a, ha⟩ := nonempty_compl_closedBall (0 : ℂ) R
    have hout : outside J ⊆ outside K := subset_outside_of_isPreconnected
      (isPreconnected_outside hJ.isCompact) ((disjoint_cell_outside J).mono_left h).symm
      (compl_closedBall_subset_outside (subset_union_left.trans hR) ha)
      (compl_closedBall_subset_outside (subset_union_right.trans hR) ha)
    rw [← hJ.interior_cell]
    refine interior_maximal (fun z hz => ?_) hK.isOpen_inside
    by_contra hzJ
    simp only [cell, mem_union, not_or] at hzJ
    exact (disjoint_inside_outside K).le_bot
      ⟨hz, hout ((mem_inside_or_mem_outside hzJ.2).resolve_left hzJ.1)⟩
  · rcases subset_inside_or_subset_outside hJ.isConnected_inside.isPreconnected h with h' | h'
    · exact .inr (.inl h')
    · exact .inr (.inr ((disjoint_inside_outside K).symm.mono_left h'))

/-- Disjoint curves are nested or apart. -/
theorem laminar_of_disjoint {J K : Set ℂ} (hJ : IsJordanCurve J) (hK : IsJordanCurve K)
    (hd : Disjoint K J) :
    inside K ⊆ inside J ∨ inside J ⊆ inside K ∨ Disjoint (inside J) (inside K) := by
  refine laminar_of_subset hJ hK ?_
  by_cases h : ∃ x ∈ K, x ∈ cell J
  · obtain ⟨x, hxK, hx⟩ := h
    exact .inl ((subset_cell K).trans
      ((hJ.cell_subset_inside_of_mem hK hd hxK hx).trans (inside_subset_cell J)))
  · push Not at h
    exact .inr (disjoint_left.2 fun x hx hxK => h x hxK (inside_subset_cell J hx))

/-- A curve that avoids the interior of a convex window is nested with or apart from a curve in
the union of the window, itself, and a closed set apart from it. -/
theorem laminar_of_window {J K W C : Set ℂ} (hJ : IsJordanCurve J) (hK : IsJordanCurve K)
    (hWc : Convex ℝ W) (hW : IsCompact W) (hWi : (interior W).Nonempty)
    (hJW : Disjoint J (interior W)) (hC : IsClosed C) (hCJ : Disjoint C J)
    (hsub : K ⊆ W ∪ J ∪ C) :
    inside K ⊆ inside J ∨ inside J ⊆ inside K ∨ Disjoint (inside J) (inside K) := by
  refine laminar_of_subset hJ hK ?_
  have hclos : closure (interior W) = W := by
    rw [hWc.closure_interior_eq_closure_of_nonempty_interior hWi, hW.isClosed.closure_eq]
  rcases subset_inside_or_subset_outside hWc.interior.isPreconnected hJW.symm with hin | hout
  · have hWcell : W ⊆ cell J := by
      rw [hJ.cell_eq_closure, ← hclos]
      exact closure_mono hin
    have hcov : K ⊆ cell J ∪ C \ inside J := fun z hz => by
      rcases hsub hz with (h | h) | h
      · exact .inl (hWcell h)
      · exact .inl (subset_cell J h)
      · exact (em (z ∈ inside J)).imp (inside_subset_cell J ·) fun h' => ⟨h, h'⟩
    have hd : K ∩ (cell J ∩ (C \ inside J)) = ∅ := eq_empty_iff_forall_notMem.2 fun z hz =>
      hz.2.1.elim hz.2.2.2 fun h => hCJ.le_bot ⟨hz.2.2.1, h⟩
    refine (isPreconnected_iff_subset_of_disjoint_closed.1 hK.isPreconnected (cell J)
      (C \ inside J) hJ.isCompact_cell.isClosed (hC.sdiff hJ.isOpen_inside) hcov hd).imp id
      fun h => disjoint_left.2 fun z hz hzK => (h hzK).2 hz
  · have hWout : W ⊆ (inside J)ᶜ := by
      rw [← hclos]
      exact closure_minimal (hout.trans fun z hz hz' =>
        (disjoint_inside_outside J).le_bot ⟨hz', hz⟩) hJ.isOpen_inside.isClosed_compl
    have hcov : K ⊆ (inside J)ᶜ ∪ C ∩ cell J := fun z hz => by
      rcases hsub hz with (h | h) | h
      · exact .inl (hWout h)
      · exact .inl fun h' => (disjoint_inside J).le_bot ⟨h', h⟩
      · exact (em (z ∈ inside J)).symm.imp id fun h' => ⟨h, inside_subset_cell J h'⟩
    have hd : K ∩ ((inside J)ᶜ ∩ (C ∩ cell J)) = ∅ := eq_empty_iff_forall_notMem.2 fun z hz =>
      hz.2.2.2.elim hz.2.1 fun h => hCJ.le_bot ⟨hz.2.2.1, h⟩
    refine (isPreconnected_iff_subset_of_disjoint_closed.1 hK.isPreconnected (inside J)ᶜ
      (C ∩ cell J) hJ.isOpen_inside.isClosed_compl (hC.inter hJ.isCompact_cell.isClosed) hcov
      hd).elim (fun h => .inr (disjoint_left.2 fun z hz hzK => h hzK hz))
      fun h => .inl (h.trans inter_subset_right)

/-- Among finitely many curves, pairwise nested or apart, one has an inside free of them all. -/
theorem exists_free_inside (hs : s.Nonempty) (hJ : ∀ i ∈ s, IsJordanCurve (J i))
    (hlam : ∀ i ∈ s, ∀ j ∈ s, inside (J j) ⊆ inside (J i) ∨ inside (J i) ⊆ inside (J j) ∨
      Disjoint (inside (J i)) (inside (J j))) :
    ∃ i ∈ s, ∀ j ∈ s, Disjoint (inside (J i)) (J j) := by
  obtain ⟨i, hi, hmin⟩ := s.finite_toSet.exists_minimalFor (fun i => inside (J i)) _ hs
  refine ⟨i, hi, fun j hj => ?_⟩
  rcases hlam i hi j hj with h | h | h
  · have heq : inside (J i) = inside (J j) := (hmin hj h).antisymm h
    rw [heq]
    exact disjoint_inside (J j)
  · exact (disjoint_inside (J j)).mono_left h
  · rw [← (hJ j hj).frontier_inside]
    exact (h.closure_right (hJ i hi).isOpen_inside).mono_right frontier_subset_closure

end LowDimensionalTopology.Tower
