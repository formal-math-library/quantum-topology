/-
The carried parallels run along the image polygons.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.ParallelEdges
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.PassageCells

/-!
# The runs along the image polygons

A parallel of a core under the map of the profiles runs along its image polygon in the cells.  Off
the moved bore it is the parallel itself, also near the two ends of a passage, and the velocity of
a turn there has a part along the passage since the breaks are strictly within the turns.  On a
passage its height over the sheet is affine in the time, so the times of change cut it into the
pieces of the polygon.

## Main result

* `FarFloer.HaydenSundberg.exists_imageRun`.
-/

open Set Filter Knot.PolygonChain
open scoped Topology InnerProductSpace

noncomputable section

namespace FarFloer.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

set_option maxRecDepth 100000 in
/-- A passage is neither the first edge nor the last, and its neighbours run along `y`. -/
theorem passage_neighbours : ∀ s i : Fin 2, ∀ h ∈ [(-1 : ℤ), 1], ∀ e ∈ movedPassages s i,
    0 < e ∧ e + 1 < (pairCorePolygons i).length ∧
      (edgeStart h i (e - 1)).1 = (edgeStart h i e).1 ∧
      (edgeStart h i (e - 1)).2.2 = (edgeStart h i e).2.2 ∧
      (edgeEnd h i (e + 1)).1 = (edgeEnd h i e).1 ∧
      (edgeEnd h i (e + 1)).2.2 = (edgeEnd h i e).2.2 := by
  decide +kernel

/-! ### The lists as blocks -/

/-- A block begins and ends at the ends of its edge. -/
theorem blockPoint_ends {s i : Fin 2} {h : ℤ} (hh : h ∈ [(-1 : ℤ), 1]) (k : ℕ) :
    blockPoint s h i k 0 = edgeStart h i k ∧
      blockPoint s h i k (pieceCount s i k) = edgeEnd h i k := by
  by_cases hk : k ∈ movedPassages s i
  · have hl := (block_lists s i h hh k hk).1
    have h0 := congrArg List.head? hl
    have h87 := congrArg List.getLast? hl
    rw [List.getLast?_concat] at h87
    rw [show pieceCount s i k = 87 by simp [pieceCount, hk]]
    simp [List.head?_range] at h0
    simp [List.getLast?_range] at h87
    exact ⟨h0.symm, h87.symm⟩
  · simp [blockPoint, pieceCount, hk]

section Blocks

variable {s i : Fin 2} {h : ℤ} (hh : h ∈ [(-1 : ℤ), 1]) {k a : ℕ}
  (hk : k < (pairCorePolygons i).length)

include hh hk

/-- The places of a block are places of the polygon. -/
theorem place_lt (ha : a < pieceCount s i k) :
    pieceStart (pieceCount s i) k + a < (imagePolygon s h i).length := by
  obtain ⟨e, -, eN, -⟩ := length_blocks s i h hh
  rw [e, eN]
  have := Finset.sum_range_succ (pieceCount s i) k
  have := Finset.sum_le_sum_of_subset (f := pieceCount s i)
    (Finset.range_subset_range.2 (show k + 1 ≤ (pairCorePolygons i).length from hk))
  simp only [pieceStart] at *
  omega

/-- The vertices of a block. -/
theorem cyclicPoint_block (ha : a < pieceCount s i k) (r : ℝ) :
    cyclicPoint r (imagePolygon s h i) (pieceStart (pieceCount s i) k + a : ℕ) =
      point r (blockPoint s h i k a) := by
  rw [cyclicPoint, ← Int.natCast_emod, Int.toNat_natCast, Nat.mod_eq_of_lt (place_lt hh hk ha),
    getD_imagePolygon hh (by rwa [(length_blocks s i h hh).2.2.1]) ha]

/-- Beyond its end come the places of the next block. -/
theorem cyclicPoint_next (b : ℕ) (r : ℝ) :
    cyclicPoint r (imagePolygon s h i) (pieceStart (pieceCount s i) k + pieceCount s i k + b : ℕ) =
      cyclicPoint r (imagePolygon s h i)
        (pieceStart (pieceCount s i) ((k + 1) % (pairCorePolygons i).length) + b : ℕ) := by
  rw [show pieceStart (pieceCount s i) k + pieceCount s i k =
    pieceStart (pieceCount s i) (k + 1) from (Finset.sum_range_succ _ _).symm]
  rcases Nat.lt_or_ge (k + 1) (pairCorePolygons i).length with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt]
  · obtain ⟨e, -, eN, -⟩ := length_blocks s i h hh
    rw [eN] at e
    rw [show k + 1 = (pairCorePolygons i).length by omega, Nat.mod_self]
    simp only [cyclicPoint, ← Int.natCast_emod, Int.toNat_natCast, e]
    simp [pieceStart, Nat.add_mod_left]

/-- The vertices of a block, with the one after it. -/
theorem cyclicPoint_block_le (ha : a ≤ pieceCount s i k) (r : ℝ) :
    cyclicPoint r (imagePolygon s h i) (pieceStart (pieceCount s i) k + a : ℕ) =
      point r (blockPoint s h i k a) := by
  rcases ha.lt_or_eq with ha | rfl
  · exact cyclicPoint_block hh hk ha r
  have h1 : ∀ e, 0 < pieceCount s i e := fun e => by
    unfold pieceCount
    split_ifs <;> norm_num
  rw [← Nat.add_zero (pieceStart (pieceCount s i) k + pieceCount s i k), cyclicPoint_next hh hk,
    cyclicPoint_block hh (Nat.mod_lt _ (length_pairCorePolygons_pos i)) (h1 _),
    (blockPoint_ends hh k).2, (blockPoint_ends hh _).1, edgeStart, edgeEnd,
    (length_blocks s i h hh).2.2.1]

/-- The cell of a place holds the cell of the block. -/
theorem subset_cyclicCell (ha : a < pieceCount s i k) :
    blockCell s h i k a ⊆
      cyclicCell (imageCells s h i) (pieceStart (pieceCount s i) k + a : ℕ) := by
  have hlt := place_lt hh hk ha
  rw [(length_blocks s i h hh).1, ← (length_blocks s i h hh).2.1] at hlt
  rw [cyclicCell, ← Int.natCast_emod, Int.toNat_natCast, Nat.mod_eq_of_lt hlt]
  exact subset_imageCells hh (by rwa [(length_blocks s i h hh).2.2.1]) ha

end Blocks

/-! ### A passage in time -/

/-- The height over the sheet on the edge `k`, as if it were straight throughout. -/
def edgeHeight (h : ℤ) (i : Fin 2) (k : ℕ) (t : ℝ) : ℝ :=
  ((edgeStart h i k).1 + (edgeTime i t - k) * ((edgeEnd h i k).1 - (edgeStart h i k).1 : ℤ)) /
      4000000000 -
    pairX ((edgeStart h i k).2.1 / 4000000000)

/-- The number of the time of change at the cut `a` of a passage. -/
def cutIndex (h : ℤ) (i : Fin 2) (k a : ℕ) : ℕ :=
  if (edgeStart h i k).1 ≤ (edgeEnd h i k).1 then a - 1 else 86 - a

/-- The time of the cut `a` of a passage: the height is then a time of change. -/
def cutTime (h : ℤ) (i : Fin 2) (k a : ℕ) : ℝ :=
  timeOfEdge i (k + (4000000000 * ((pieceTimes.getD (cutIndex h i k a) 0 : ℝ) / 3931200 +
      pairX ((edgeStart h i k).2.1 / 4000000000)) - (edgeStart h i k).1) /
    ((edgeEnd h i k).1 - (edgeStart h i k).1 : ℤ))

/-- The break points in the block of the edge `k`. -/
def blockTime (e : ℤ → ℝ) (s : Fin 2) (h : ℤ) (i : Fin 2) (k a : ℕ) : ℝ :=
  if a = 0 then e k else if pieceCount s i k ≤ a then e (k + 1) else cutTime h i k a

section Passage

variable {s i : Fin 2} {h : ℤ} (hh : h ∈ [(-1 : ℤ), 1]) {k : ℕ} (hk : k ∈ movedPassages s i)

include hh hk

/-- A passage is an edge. -/
theorem passage_lt : k < (pairCorePolygons i).length :=
  (passage_neighbours s i h hh k hk).2.1.le.trans_lt' (Nat.lt_succ_self k)

/-- The sign of a passage. -/
theorem passage_sign : ((edgeStart h i k).1 ≤ (edgeEnd h i k).1 ∧
      (0 : ℝ) < ((edgeEnd h i k).1 - (edgeStart h i k).1 : ℤ)) ∨
    (¬(edgeStart h i k).1 ≤ (edgeEnd h i k).1 ∧
      (((edgeEnd h i k).1 - (edgeStart h i k).1 : ℤ) : ℝ) < 0) := by
  have hne := (passage_facts s i h hh k hk).2.1
  rcases le_or_gt (edgeStart h i k).1 (edgeEnd h i k).1 with hle | hgt
  · exact Or.inl ⟨hle, by exact_mod_cast sub_pos.2 (lt_of_le_of_ne hle hne)⟩
  · exact Or.inr ⟨not_le.2 hgt, by exact_mod_cast sub_neg.2 hgt⟩

/-- **The cuts of a passage are between its turns**, and the height there is the time of change. -/
theorem edgeTime_cutTime (a : ℕ) (ha : 0 < a) (ha' : a < 87) :
    edgeTime i (cutTime h i k a) ∈ Ioo ((k : ℝ) + pairRounding) (k + 1 - pairRounding) ∧
      edgeHeight h i k (cutTime h i k a) =
        (pieceTimes.getD (cutIndex h i k a) 0 : ℝ) / 3931200 := by
  obtain ⟨-, -, hA1, -, hd, -, hlo, hhi, -, hlen, -⟩ := passage_facts s i h hh k hk
  set A := edgeStart h i k
  set B := edgeEnd h i k
  set T : ℝ := (pieceTimes.getD (cutIndex h i k a) 0 : ℝ) / 3931200 with hTdef
  have hT : |T| ≤ 1 := by
    have hidx : cutIndex h i k a < 86 := by unfold cutIndex; split_ifs <;> omega
    have hm : pieceTimes.getD (cutIndex h i k a) 0 ∈ pieceTimes := by
      rw [List.getD_eq_getElem _ _ (pieceTimes_facts.1 ▸ hidx)]
      exact List.getElem_mem _
    obtain ⟨h₁, h₂⟩ := pieceTimes_facts.2.2 _ hm
    have h₁ := (Int.cast_lt (R := ℝ)).2 h₁
    have h₂ := (Int.cast_lt (R := ℝ)).2 h₂
    push_cast at h₁ h₂
    rw [hTdef, abs_le, le_div_iff₀ (by norm_num), div_le_iff₀ (by norm_num)]
    exact ⟨by linarith, by linarith⟩
  have hX : |4000000000 * pairX ((A.2.1 : ℝ) / 4000000000) - sheetLevel s A.2.1| ≤ 2000002 := by
    have hd' : |20000 * (passageOffset s A).1| ≤ 8000000 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 20000)]
      linarith
    have := pairX_near_centre s hd' hd' (σ := 0) (left_mem_Icc.2 zero_le_one)
    rw [← hA1] at this
    simpa using this
  obtain ⟨X₁, X₂⟩ := abs_le.1 hX
  obtain ⟨T₁, T₂⟩ := abs_le.1 hT
  have hlo := (Int.cast_le (R := ℝ)).2 hlo
  have hhi := (Int.cast_le (R := ℝ)).2 hhi
  have hlen := (Int.cast_le (R := ℝ)).2 hlen
  simp only [fineUnit] at hlo hhi
  push_cast at hlo hhi hlen
  obtain ⟨L₁, L₂⟩ := abs_le.1 hlen
  have hr : pairRounding = 1/1000000000000 := rfl
  set x : ℝ := 4000000000 * (T + pairX ((A.2.1 : ℝ) / 4000000000)) with hxdef
  have hval : edgeTime i (cutTime h i k a) = k + (x - A.1) / (B.1 - A.1 : ℤ) := by
    rw [cutTime, edgeTime_timeOfEdge]
  refine ⟨?_, ?_⟩
  · rw [hval, mem_Ioo, hr]
    rcases passage_sign hh hk with ⟨hf, hd⟩ | ⟨hf, hd⟩
    · rw [if_pos hf] at hlo hhi
      push_cast at hd ⊢
      constructor
      · rw [add_lt_add_iff_left, lt_div_iff₀ hd]
        linarith
      · rw [← add_sub_assoc', add_lt_add_iff_left, div_lt_iff₀ hd]
        linarith
    · rw [if_neg hf] at hlo hhi
      push_cast at hd ⊢
      constructor
      · rw [add_lt_add_iff_left, lt_div_iff_of_neg hd]
        linarith
      · rw [← add_sub_assoc', add_lt_add_iff_left, div_lt_iff_of_neg hd]
        linarith
  · rw [edgeHeight, hval, add_sub_cancel_left, div_mul_cancel₀ _ (by
      rcases passage_sign hh hk with ⟨-, hd⟩ | ⟨-, hd⟩
      exacts [hd.ne', hd.ne]), hxdef]
    ring

/-- Between the turns the height goes with the time in the direction of the passage. -/
theorem edgeHeight_le_iff (t t' : ℝ) :
    ((edgeStart h i k).1 ≤ (edgeEnd h i k).1 →
        (edgeHeight h i k t ≤ edgeHeight h i k t' ↔ t ≤ t')) ∧
      (¬(edgeStart h i k).1 ≤ (edgeEnd h i k).1 →
        (edgeHeight h i k t ≤ edgeHeight h i k t' ↔ t' ≤ t)) := by
  simp only [edgeHeight, sub_le_sub_iff_right, div_le_div_iff_of_pos_right
    (show (0 : ℝ) < 4000000000 by norm_num), add_le_add_iff_left]
  rcases passage_sign hh hk with ⟨hf, hd⟩ | ⟨hf, hd⟩
  · exact ⟨fun _ => by rw [mul_le_mul_iff_left₀ hd, sub_le_sub_iff_right, edgeTime_le_iff],
      fun h => absurd hf h⟩
  · exact ⟨fun h => absurd h hf, fun _ => by
      rw [mul_le_mul_right_of_neg hd, sub_le_sub_iff_right, edgeTime_le_iff]⟩

variable {e : ℤ → ℝ} (hρ : ∀ z : ℤ, |edgeTime i (e z) - z| < pairRounding)

include hρ

/-- The break points of a passage increase, and the outer ones are in the turns. -/
theorem blockTime_facts :
    (∀ a < 87, blockTime e s h i k a < blockTime e s h i k (a + 1)) ∧
      (k : ℝ) - pairRounding < edgeTime i (blockTime e s h i k 0) ∧
      edgeTime i (blockTime e s h i k 87) < k + 1 + pairRounding ∧
      (∀ a, 0 < a → a < 87 → blockTime e s h i k a = cutTime h i k a) ∧
      ∀ a, 0 < a → a < 87 → edgeTime i (blockTime e s h i k a) ∈
        Ioo ((k : ℝ) + pairRounding) (k + 1 - pairRounding) := by
  have hm : pieceCount s i k = 87 := by simp [pieceCount, hk]
  have h0 : blockTime e s h i k 0 = e k := rfl
  have h87 : blockTime e s h i k 87 = e ((k : ℤ) + 1) := by simp [blockTime, hm]
  have hin : ∀ a, 0 < a → a < 87 → blockTime e s h i k a = cutTime h i k a := fun a ha ha' => by
    simp [blockTime, hm, ha.ne', not_le.2 ha']
  have e0 := abs_lt.1 (hρ k)
  have e1 := abs_lt.1 (hρ ((k : ℤ) + 1))
  push_cast at e0 e1
  refine ⟨fun a ha => ?_, by rw [h0]; linarith [e0.1], by rw [h87]; linarith [e1.2], hin,
    fun a ha ha' => hin a ha ha' ▸ (edgeTime_cutTime hh hk a ha ha').1⟩
  rcases (show a = 0 ∨ a = 86 ∨ 0 < a ∧ a < 86 by omega) with rfl | rfl | ⟨h₀, h₁⟩
  · rw [h0, Nat.zero_add, hin _ one_pos (by norm_num), ← edgeTime_lt_iff (i := i)]
    linarith [(edgeTime_cutTime hh hk 1 one_pos (by norm_num)).1.1, e0.2]
  · rw [h87, hin _ (by norm_num) (by norm_num), ← edgeTime_lt_iff (i := i)]
    linarith [(edgeTime_cutTime hh hk 86 (by norm_num) (by norm_num)).1.2, e1.1]
  rw [hin _ h₀ ha, hin _ (by omega) (by omega)]
  obtain ⟨hmono, hT⟩ : (∀ j : Fin 85, pieceTimes.getD j 0 < pieceTimes.getD (j + 1) 0) ∧ True :=
    ⟨pieceTimes_facts.2.1, trivial⟩
  have key : ∀ j, j < 85 → (pieceTimes.getD j 0 : ℝ) / 3931200 <
      (pieceTimes.getD (j + 1) 0 : ℝ) / 3931200 := fun j hj => by
    gcongr
    exact hmono ⟨j, hj⟩
  rw [← not_le]
  have ha₀ := (edgeTime_cutTime hh hk a h₀ ha).2
  have ha₁ := (edgeTime_cutTime hh hk (a + 1) (by omega) (by omega)).2
  rcases passage_sign hh hk with ⟨hf, -⟩ | ⟨hf, -⟩
  · rw [← (edgeHeight_le_iff hh hk _ _).1 hf, ha₀, ha₁, not_le]
    simp only [cutIndex, if_pos hf]
    have := key (a - 1) (by omega)
    rwa [show a - 1 + 1 = a + 1 - 1 by omega] at this
  · rw [← (edgeHeight_le_iff hh hk _ _).2 hf, ha₀, ha₁, not_le]
    simp only [cutIndex, if_neg hf]
    have := key (86 - (a + 1)) (by omega)
    rwa [show 86 - (a + 1) + 1 = 86 - a by omega] at this

omit hρ in
/-- The line of a passage. -/
theorem coreParallel_passage {t : ℝ}
    (ht : edgeTime i t ∈ Icc ((k : ℝ) + pairRounding) (k + 1 - pairRounding)) :
    coreParallel h i t 0 = ((edgeStart h i k).1 +
        (edgeTime i t - k) * ((edgeEnd h i k).1 - (edgeStart h i k).1 : ℤ)) / 4000000000 ∧
      coreParallel h i t 1 = (edgeStart h i k).2.1 / 4000000000 ∧
      coreParallel h i t 2 = (edgeStart h i k).2.2 / 4000000000 := by
  have hyz := (passage_facts s i h hh k hk).1
  rw [coreParallel_eq_line (passage_lt hh hk) ht]
  refine ⟨?_, ?_, ?_⟩ <;> simp [point, ← hyz] <;> ring

omit hρ in
/-- **Between the turns of a passage** the carried parallel is the curve of the profiles at the
height, and its velocity is that of the curve times the rate of the height. -/
theorem profilePlace_coreParallel_passage {t : ℝ}
    (ht : edgeTime i t ∈ Ioo ((k : ℝ) + pairRounding) (k + 1 - pairRounding)) :
    let δ := coarseOffset (passageOffset s (edgeStart h i k))
    let c := (pairCorePolygons i).length / (2 * Real.pi) *
      (((edgeEnd h i k).1 - (edgeStart h i k).1 : ℤ) / (4000000000 : ℝ))
    profilePlace s (coreParallel h i t) = profileCurve s δ (edgeHeight h i k t) ∧
      deriv (fun t => profilePlace s (coreParallel h i t)) t =
        c • deriv (profileCurve s δ) (edgeHeight h i k t) ∧
      deriv (coreParallel h i) t = c • !₂[(1 : ℝ), 0, 0] := by
  obtain ⟨-, -, hA1, hA2, hd1, hd2, -⟩ := passage_facts s i h hh k hk
  intro δ c
  have hc : (movingCentre s : ℝ) = (fineCentre s : ℤ) / 4000000000 := by
    fin_cases s <;> norm_num [movingCentre, fineCentre]
  have hev : ∀ᶠ x in 𝓝 t, edgeTime i x ∈ Ioo ((k : ℝ) + pairRounding) (k + 1 - pairRounding) :=
    ((continuous_id.mul_const _).div_const _).continuousAt.eventually_mem (isOpen_Ioo.mem_nhds ht)
  have heq : ∀ x, edgeTime i x ∈ Ioo ((k : ℝ) + pairRounding) (k + 1 - pairRounding) →
      profilePlace s (coreParallel h i x) = profileCurve s δ (edgeHeight h i k x) := fun x hx => by
    obtain ⟨p₀, p₁, p₂⟩ := coreParallel_passage hh hk (Ioo_subset_Icc_self hx)
    have hd1' := (Int.cast_le (R := ℝ)).2 hd1
    have hd2' := (Int.cast_le (R := ℝ)).2 hd2
    push_cast at hd1' hd2'
    rw [profilePlace_passage (by
      rw [p₁, hc, hA1, abs_le]
      push_cast
      constructor <;> linarith [abs_le.1 hd1']) (by
      rw [p₂, hA2, abs_le]
      push_cast
      constructor <;> linarith [abs_le.1 hd2']), p₀, p₁, p₂, edgeHeight]
    congr 1
    apply Complex.ext <;> simp [δ, coarseOffset, hc, hA1, hA2] <;> ring
  have hτ : HasDerivAt (edgeTime i) ((pairCorePolygons i).length / (2 * Real.pi)) t :=
    (((hasDerivAt_id t).mul_const _).div_const _).congr_deriv (by rw [one_mul])
  have hu : HasDerivAt (edgeHeight h i k) c t := by
    refine (((((hτ.sub_const (k : ℝ)).mul_const _).const_add _).div_const _).sub_const _
      ).congr_deriv ?_
    ring
  have hΦ : DifferentiableAt ℝ (profileCurve s δ) (edgeHeight h i k t) := by
    have hp : ContDiff ℝ 1 (profilePlane s δ) := by
      refine ((contDiff_knotRun (v := pathStop s)).of_le (by simp)).add ?_
      have hr : ContDiff ℝ 1 profileScale := contDiff_knotRun.of_le (by simp)
      have hf : ContDiff ℝ 1 profileFrame := contDiff_knotRun.of_le (by simp)
      exact ((hr.smul hf.fst).const_smul δ.re).add ((hr.smul hf.snd).const_smul δ.im)
    exact (((contDiff_sheetCoord_symm pairSheet_isGood.contDiff_X).of_le (by simp)).comp
      (contDiff_id.prodMk hp)).differentiable one_ne_zero _
  refine ⟨heq t ht, ?_, ?_⟩
  · rw [EventuallyEq.deriv_eq (hev.mono heq)]
    exact (hΦ.hasDerivAt.scomp t hu).deriv
  · have hl : coreParallel h i =ᶠ[𝓝 t] fun x => point (1/4000000000) (edgeStart h i k) +
        (edgeTime i x - k) • (point (1/4000000000) (edgeEnd h i k) -
          point (1/4000000000) (edgeStart h i k)) :=
      hev.mono fun x hx => coreParallel_eq_line (passage_lt hh hk) (Ioo_subset_Icc_self hx)
    rw [hl.deriv_eq, (((hτ.sub_const (k : ℝ)).smul_const _).const_add _).deriv]
    ext j
    have hyz := (passage_facts s i h hh k hk).1
    fin_cases j <;> simp [c, point, ← hyz]
    left
    ring

omit hρ in
/-- **In the turns at the ends of a passage** nothing is moved, and the velocity has a positive
part along the passage. -/
theorem passage_ends {t : ℝ}
    (ht : edgeTime i t ∈ Ioc ((k : ℝ) - pairRounding) (k + pairRounding) ∨
      edgeTime i t ∈ Ico ((k : ℝ) + 1 - pairRounding) (k + 1 + pairRounding)) :
    (fun x => profilePlace s (coreParallel h i x)) =ᶠ[𝓝 t] coreParallel h i ∧
      ∀ w : E3, w 1 = 0 → 0 < ((edgeEnd h i k).1 - (edgeStart h i k).1 : ℤ) * w 0 →
        0 < ⟪deriv (coreParallel h i) t, w⟫_ℝ := by
  obtain ⟨hk0, hk1, ex₀, ez₀, ex₁, ez₁⟩ := passage_neighbours s i h hh k hk
  obtain ⟨-, -, eN, hmv⟩ := length_blocks s i h hh
  obtain ⟨-, hmv₀, hmv₁⟩ := hmv k hk
  rw [eN] at hmv₀ hmv₁
  rw [show k + (pairCorePolygons i).length - 1 = k - 1 + (pairCorePolygons i).length by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmv₀
  rw [Nat.mod_eq_of_lt hk1] at hmv₁
  have hkN := passage_lt hh hk
  have hyz := (passage_facts s i h hh k hk).1
  obtain ⟨hr₀, hr₁⟩ := pairRounding_mem
  have hend : edgeEnd h i (k - 1) = edgeStart h i k := by
    rw [edgeEnd, eN, show k - 1 + 1 = k by omega, Nat.mod_eq_of_lt hkN, edgeStart]
  have hstart : edgeStart h i (k + 1) = edgeEnd h i k := by
    rw [edgeEnd, eN, Nat.mod_eq_of_lt hk1, edgeStart]
  have hv := coreVertex_edge (h := h) hkN
  have hevt : ∀ {v : ℕ} (hv : v < (pairCorePolygons i).length) (hnm : v ∉ movedPassages s i)
      {q : E3}, q ∈ segment ℝ (point (1/4000000000) (edgeStart h i v))
        (point (1/4000000000) (edgeEnd h i v)) → ‖coreParallel h i t - q‖ ≤ 1/10000000 →
      (fun x => profilePlace s (coreParallel h i x)) =ᶠ[𝓝 t] coreParallel h i :=
    fun hv hnm q hq hp => (contDiff_coreParallel h i).continuous.continuousAt.eventually
      (profilePlace_eventuallyEq_of_not_moved hh hv hnm hq hp)
  have hsh : ∀ x, -pairRounding < x → 0 < turnShare pairRounding x := fun x hx =>
    Real.smoothTransition.pos_of_pos (div_pos (by linarith) (by linarith))
  have hpair : ∀ (P Q : Point) (w : E3), w 1 = 0 → P.2.2 = Q.2.2 →
      ⟪point (1/4000000000) Q - point (1/4000000000) P, w⟫_ℝ =
        1/4000000000 * ((Q.1 - P.1 : ℤ) * w 0) := fun P Q w hw hz => by
    simp [point, PiLp.inner_apply, Fin.sum_univ_three, hw, hz]
    ring
  have hNpos : (0 : ℝ) < (pairCorePolygons i).length / (2 * Real.pi) :=
    div_pos (Nat.cast_pos.2 (length_pairCorePolygons_pos i)) Real.two_pi_pos
  rcases ht with ht | ht
  · have habs : |edgeTime i t - (k : ℤ)| ≤ pairRounding := by
      push_cast
      exact abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ⟨hevt (by omega) hmv₀ (hend ▸ right_mem_segment ℝ _ _)
      (hv.1 ▸ norm_coreParallel_sub_vertex_le h i k habs), fun w hw hpos => ?_⟩
    rw [deriv_coreParallel, (hasDerivAt_pairCore i t).deriv, ← edgeTime,
      (hasDerivAt_cornerRun pairRounding_mem.1 hr₁ (k := (k : ℤ))
        (habs.trans_lt (by linarith))).deriv, coreVertex_sub (h := h) hkN,
      show coreVertex i (k : ℤ) - coreVertex i ((k : ℤ) - 1) =
        point (1/4000000000) (edgeEnd h i (k - 1)) - point (1/4000000000) (edgeStart h i (k - 1)) by
        rw [← coreVertex_sub (h := h) (show k - 1 < _ by omega)]
        congr 2 <;> omega]
    rw [real_inner_smul_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      hpair _ _ w hw (congrArg Prod.snd hyz), hpair _ _ w hw (by rw [hend, ez₀]), hend, ex₀,
      sub_self, Int.cast_zero, zero_mul, mul_zero, mul_zero, add_zero]
    exact mul_pos hNpos (mul_pos (hsh _ (by push_cast; linarith [ht.1]))
      (mul_pos (by norm_num) hpos))
  · have habs : |edgeTime i t - ((k : ℤ) + 1 : ℤ)| ≤ pairRounding := by
      push_cast
      exact abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ⟨hevt hk1 hmv₁ (hstart ▸ left_mem_segment ℝ _ _)
      (hv.2 ▸ norm_coreParallel_sub_vertex_le h i ((k : ℤ) + 1) habs), fun w hw hpos => ?_⟩
    rw [deriv_coreParallel, (hasDerivAt_pairCore i t).deriv, ← edgeTime,
      (hasDerivAt_cornerRun pairRounding_mem.1 hr₁ (k := (k : ℤ) + 1)
        (habs.trans_lt (by linarith))).deriv,
      show coreVertex i ((k : ℤ) + 1 + 1) - coreVertex i ((k : ℤ) + 1) =
        point (1/4000000000) (edgeEnd h i (k + 1)) - point (1/4000000000) (edgeStart h i (k + 1)) by
        rw [← coreVertex_sub (h := h) hk1]
        push_cast
        rfl,
      add_sub_cancel_right, coreVertex_sub (h := h) hkN]
    rw [real_inner_smul_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      hpair _ _ w hw (by rw [hstart, ez₁]), hpair _ _ w hw (congrArg Prod.snd hyz), hstart, ex₁,
      sub_self, Int.cast_zero, zero_mul, mul_zero, mul_zero, zero_add]
    exact mul_pos hNpos (mul_pos (hsh _ (by push_cast; linarith [ht.2]))
      (mul_pos (by norm_num) hpos))

/-- **An interval of a passage** is in a turn at an end, if it is an outer one, or between the
turns with the height in the interval between two times of change. -/
theorem passage_cases {a : ℕ} (ha : a < 87) {t : ℝ}
    (ht : t ∈ Icc (blockTime e s h i k a) (blockTime e s h i k (a + 1))) :
    (a = 0 ∧ edgeTime i t ∈ Ioc ((k : ℝ) - pairRounding) (k + pairRounding)) ∨
      (a = 86 ∧ edgeTime i t ∈ Ico ((k : ℝ) + 1 - pairRounding) (k + 1 + pairRounding)) ∨
      (edgeTime i t ∈ Ioo ((k : ℝ) + pairRounding) (k + 1 - pairRounding) ∧
        InPiece (risingPlace (edgeStart h i k) (edgeEnd h i k) a) (edgeHeight h i k t)) := by
  obtain ⟨-, hfirst, hlast, hcut, hinner⟩ := blockTime_facts hh hk hρ
  have t₀ := edgeTime_le_iff (i := i).2 ht.1
  have t₁ := edgeTime_le_iff (i := i).2 ht.2
  have hr := pairRounding_mem
  rcases le_or_gt (edgeTime i t) ((k : ℝ) + pairRounding) with hle | hgt
  · obtain rfl : a = 0 := by
      by_contra h0
      linarith [(hinner a (Nat.pos_of_ne_zero h0) ha).1]
    exact Or.inl ⟨rfl, by linarith, hle⟩
  rcases le_or_gt ((k : ℝ) + 1 - pairRounding) (edgeTime i t) with hge | hlt
  · obtain rfl : a = 86 := by
      by_contra h0
      linarith [(hinner (a + 1) (Nat.succ_pos a) (by omega)).2]
    exact Or.inr (Or.inl ⟨rfl, hge, t₁.trans_lt hlast⟩)
  refine Or.inr (Or.inr ⟨⟨hgt, hlt⟩, ?_⟩)
  have lower : ∀ b, 0 < b → b < 87 → blockTime e s h i k b = cutTime h i k b ∧
      edgeHeight h i k (cutTime h i k b) =
        (pieceTimes.getD (cutIndex h i k b) 0 : ℝ) / 3931200 := fun b hb hb' =>
    ⟨hcut b hb hb', (edgeTime_cutTime hh hk b hb hb').2⟩
  rcases passage_sign hh hk with ⟨hf, -⟩ | ⟨hf, -⟩
  · simp only [risingPlace, if_pos hf]
    refine ⟨fun h0 => ?_, fun h1 => ?_⟩
    · obtain ⟨e₀, e₁⟩ := lower a h0 ha
      rw [cutIndex, if_pos hf] at e₁
      rw [← e₁, (edgeHeight_le_iff hh hk _ _).1 hf, ← e₀]
      exact ht.1
    · obtain ⟨e₀, e₁⟩ := lower (a + 1) (Nat.succ_pos a) (by omega)
      rw [cutIndex, if_pos hf, Nat.add_sub_cancel] at e₁
      rw [← e₁, (edgeHeight_le_iff hh hk _ _).1 hf, ← e₀]
      exact ht.2
  · simp only [risingPlace, if_neg hf]
    refine ⟨fun h0 => ?_, fun h1 => ?_⟩
    · obtain ⟨e₀, e₁⟩ := lower (a + 1) (Nat.succ_pos a) (by omega)
      rw [cutIndex, if_neg hf, show 86 - (a + 1) = 86 - a - 1 by omega] at e₁
      rw [← e₁, (edgeHeight_le_iff hh hk _ _).2 hf, ← e₀]
      exact ht.2
    · obtain ⟨e₀, e₁⟩ := lower a (by omega) ha
      rw [cutIndex, if_neg hf] at e₁
      rw [← e₁, (edgeHeight_le_iff hh hk _ _).2 hf, ← e₀]
      exact ht.1

/-- **The carried parallel is in the cells of a passage.** -/
theorem profilePlace_mem_blockCell_passage {a : ℕ} (ha : a < 87) {t : ℝ}
    (ht : t ∈ Icc (blockTime e s h i k a) (blockTime e s h i k (a + 1))) :
    profilePlace s (coreParallel h i t) ∈ cellSet (1/4000000000) (blockCell s h i k a) := by
  simp only [blockCell, if_pos hk]
  set A := edgeStart h i k
  set B := edgeEnd h i k
  have hv := coreVertex_edge (h := h) (passage_lt hh hk)
  have hr := pairRounding_mem
  have near : ∀ (R : Point) (j : ℕ), padCorners 20000 R ⊆ risingCell s A B j →
      (fun x => profilePlace s (coreParallel h i x)) =ᶠ[𝓝 t] coreParallel h i →
      ‖coreParallel h i t - point (1/4000000000) R‖ ≤ 1/10000000 →
      profilePlace s (coreParallel h i t) ∈ cellSet (1/4000000000) (risingCell s A B j) :=
    fun R j hsub hev hn => by
    rw [hev.eq_of_nhds]
    refine cellSet_mono _ hsub (mem_cellSet_padCorners (by norm_num) fun m => ?_)
    have := (PiLp.norm_apply_le (coreParallel h i t - point (1/4000000000) R) m).trans hn
    rw [PiLp.sub_apply, Real.norm_eq_abs] at this
    exact this.trans (by norm_num)
  rcases passage_cases hh hk hρ ha ht with ⟨rfl, hz⟩ | ⟨rfl, hz⟩ | ⟨hz, hu⟩
  · refine near A _ ?_ (passage_ends hh hk (Or.inl hz)).1
      (hv.1 ▸ norm_coreParallel_sub_vertex_le h i k (by
        push_cast; exact abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩))
    unfold risingPlace risingCell
    split_ifs <;> simp_all
  · refine near B _ ?_ (passage_ends hh hk (Or.inr hz)).1
      (hv.2 ▸ norm_coreParallel_sub_vertex_le h i ((k : ℤ) + 1) (by
        push_cast; exact abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩))
    unfold risingPlace risingCell
    split_ifs <;> simp_all
  obtain ⟨heq, -⟩ := profilePlace_coreParallel_passage hh hk hz
  obtain ⟨p₀, -⟩ := coreParallel_passage hh hk (Ioo_subset_Icc_self hz)
  obtain ⟨hyz, -, hA1, hA2, -, -, -, -, -, -, -, h0, h86, -⟩ := passage_facts s i h hh k hk
  set j := risingPlace A B a with hjdef
  have hj : j < 87 := by rw [hjdef, risingPlace]; split_ifs <;> omega
  rw [heq]
  -- over the ends of a passage the curve is on its line
  have hline : j = 0 ∨ j = 86 → profileCurve s (coarseOffset (passageOffset s A))
      (edgeHeight h i k t) 0 = coreParallel h i t 0 := fun hend => by
    obtain ⟨σ, -, a', -, hp, -⟩ := exists_profilePlane_piece hh hk hj hu
    have hPQ : ((risingVertices s A B).getD (j + 1) (0, 0, 0)).2 =
        ((risingVertices s A B).getD j (0, 0, 0)).2 := by
      rcases hend with e | e <;> rw [e]
      exacts [sub_eq_zero.1 h0, sub_eq_zero.1 h86]
    have hP : ((risingVertices s A B).getD j (0, 0, 0)).2 = A.2 := by
      rcases hend with e | e
      · rw [e]
        simp only [risingVertices, List.cons_append, List.getD_cons_zero]
        split_ifs
        exacts [rfl, hyz.symm]
      · rw [← hPQ, e]
        simp only [risingVertices, List.cons_append, List.getD_cons_succ]
        rw [List.getD_append_right _ _ _ _ (by simp [(knot_facts s A B).1])]
        simp [(knot_facts s A B).1]
        split_ifs
        exacts [hyz.symm, rfl]
    rw [hPQ, sub_self, smul_zero, add_zero, hP] at hp
    rw [(profileCurve_apply _ _ _).1, hp, p₀, edgeHeight]
    simp [finePlane, A]
  have hfrac : edgeTime i t - k ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith [hz.1, hr.1], by linarith [hz.2, hr.1]⟩
  refine profileCurve_mem_risingCell hh hk hj hu (fun h0' => ?_) (fun h86' => ?_)
  · rw [hline (Or.inl h0'), p₀]
    rcases passage_sign hh hk with ⟨hf, hd⟩ | ⟨hf, hd⟩
    · rw [if_pos hf]
      push_cast at hd ⊢
      nlinarith [hfrac.1, hfrac.2]
    · rw [if_neg hf]
      push_cast at hd ⊢
      nlinarith [hfrac.1, hfrac.2]
  · rw [hline (Or.inr h86'), p₀]
    rcases passage_sign hh hk with ⟨hf, hd⟩ | ⟨hf, hd⟩
    · rw [if_pos hf]
      push_cast at hd ⊢
      nlinarith [hfrac.1, hfrac.2]
    · rw [if_neg hf]
      push_cast at hd ⊢
      nlinarith [hfrac.1, hfrac.2]

/-- **One direction for two intervals in a row inside a passage.** -/
theorem exists_passage_run_direction {a : ℕ} (ha : a + 1 < 87) :
    ∃ w : E3, (∀ b ∈ [a, a + 1], 0 < ⟪point (1/4000000000) (blockPoint s h i k (b + 1)) -
        point (1/4000000000) (blockPoint s h i k b), w⟫_ℝ) ∧
      ∀ t ∈ Icc (blockTime e s h i k a) (blockTime e s h i k (a + 2)),
        0 < ⟪deriv (fun x => profilePlace s (coreParallel h i x)) t, w⟫_ℝ := by
  set A := edgeStart h i k
  set B := edgeEnd h i k
  set σ : ℝ := if A.1 ≤ B.1 then 1 else -1 with hσdef
  set j := if A.1 ≤ B.1 then a else 85 - a with hjdef
  have hj : j < 86 := by rw [hjdef]; split_ifs <;> omega
  obtain ⟨W, hW0, hWy, hWe, hWd⟩ := exists_passage_direction hh hk hj
  have hplace : ∀ b ∈ [a, a + 1], risingPlace A B b ∈ [j, j + 1] := fun b hb => by
    rcases List.mem_pair.1 hb with rfl | rfl <;>
      simp only [risingPlace, hjdef, List.mem_pair] <;> split_ifs <;> omega
  have hσd : 0 < σ * ((B.1 - A.1 : ℤ) : ℝ) := by
    rcases passage_sign hh hk with ⟨hf, hd⟩ | ⟨hf, hd⟩
    · rw [hσdef, if_pos hf, one_mul]
      exact hd
    · rw [hσdef, if_neg hf]
      linarith
  refine ⟨σ • W, fun b hb => ?_, fun t ht => ?_⟩
  · have hb87 : b < 87 := by rcases List.mem_pair.1 hb with rfl | rfl <;> omega
    have hpos := hWe _ (hplace b hb)
    rw [real_inner_smul_right]
    simp only [blockPoint, if_pos hk, hσdef, risingPlace] at hpos ⊢
    split_ifs at hpos ⊢ with hf
    · linarith
    · rw [show 87 - b = 86 - b + 1 by omega, show 87 - (b + 1) = 86 - b by omega,
        ← neg_sub, inner_neg_left]
      linarith
  obtain ⟨b, hb, hbt⟩ : ∃ b ∈ [a, a + 1],
      t ∈ Icc (blockTime e s h i k b) (blockTime e s h i k (b + 1)) := by
    rcases le_or_gt t (blockTime e s h i k (a + 1)) with hle | hgt
    · exact ⟨a, by simp, ht.1, hle⟩
    · exact ⟨a + 1, by simp, hgt.le, ht.2⟩
  have hb87 : b < 87 := by rcases List.mem_pair.1 hb with rfl | rfl <;> omega
  have ends : ((b = 0 ∧ a = 0) ∨ (b = 86 ∧ a = 85)) → (edgeTime i t ∈
        Ioc ((k : ℝ) - pairRounding) (k + pairRounding) ∨
      edgeTime i t ∈ Ico ((k : ℝ) + 1 - pairRounding) (k + 1 + pairRounding)) →
      0 < ⟪deriv (fun x => profilePlace s (coreParallel h i x)) t, σ • W⟫_ℝ := fun hend hz => by
    obtain ⟨hev, hv⟩ := passage_ends hh hk hz
    have hjend : j = 0 ∨ j = 85 := by rw [hjdef]; split_ifs <;> omega
    rw [hev.deriv_eq]
    refine hv _ (by simp [hWy hjend]) ?_
    simpa [hW0, mul_comm] using hσd
  rcases passage_cases hh hk hρ hb87 hbt with ⟨rfl, hz⟩ | ⟨rfl, hz⟩ | ⟨hz, hu⟩
  · exact ends (Or.inl ⟨rfl, by rcases List.mem_pair.1 hb with h | h <;> omega⟩) (Or.inl hz)
  · exact ends (Or.inr ⟨rfl, by rcases List.mem_pair.1 hb with h | h <;> omega⟩) (Or.inr hz)
  rw [(profilePlace_coreParallel_passage hh hk hz).2.1, real_inner_smul_left,
    real_inner_smul_right, ← mul_assoc]
  refine mul_pos ?_ (hWd _ (hplace b hb) _ hu)
  rw [mul_assoc]
  refine mul_pos (div_pos (Nat.cast_pos.2 (length_pairCorePolygons_pos i)) Real.two_pi_pos) ?_
  rw [mul_comm, ← mul_div_assoc]
  exact div_pos hσd (by norm_num)

/-- **On the outer intervals of a passage** the carried parallel moves as the parallel. -/
theorem deriv_profilePlace_outer {a : ℕ} (ha : a = 0 ∨ a = 86) {t : ℝ}
    (ht : t ∈ Icc (blockTime e s h i k a) (blockTime e s h i k (a + 1))) :
    deriv (fun x => profilePlace s (coreParallel h i x)) t = deriv (coreParallel h i) t := by
  rcases passage_cases hh hk hρ (by omega) ht with ⟨-, hz⟩ | ⟨-, hz⟩ | ⟨hz, hu⟩
  · exact (passage_ends hh hk (Or.inl hz)).1.deriv_eq
  · exact (passage_ends hh hk (Or.inr hz)).1.deriv_eq
  obtain ⟨-, h₁, h₂⟩ := profilePlace_coreParallel_passage hh hk hz
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, e0, e86, -⟩ := passage_facts s i h hh k hk
  set j := risingPlace (edgeStart h i k) (edgeEnd h i k) a with hjdef
  have hj : j = 0 ∨ j = 86 := by rw [hjdef, risingPlace]; split_ifs <;> omega
  obtain ⟨σ, -, a', -, -, hd⟩ := exists_profilePlane_piece hh hk (by omega) hu
  have hD : ((risingVertices s (edgeStart h i k) (edgeEnd h i k)).getD (j + 1) (0, 0, 0)).2 -
      ((risingVertices s (edgeStart h i k) (edgeEnd h i k)).getD j (0, 0, 0)).2 = (0, 0) := by
    rcases hj with e | e <;> rw [e]
    exacts [e0, e86]
  rw [hD] at hd
  rw [h₁, h₂, (hasDerivAt_profileCurve hd).deriv]
  simp

end Passage

/-! ### The joins -/

/-- The outer edges of a block go along the edge of the parallel. -/
theorem inner_outer_edge_pos {s i : Fin 2} {h : ℤ} (hh : h ∈ [(-1 : ℤ), 1]) {k a : ℕ}
    (ha : a = 0 ∨ a + 1 = pieceCount s i k) {w : E3}
    (hw : 0 < ⟪point (1/4000000000) (edgeEnd h i k) - point (1/4000000000) (edgeStart h i k),
      w⟫_ℝ) :
    0 < ⟪point (1/4000000000) (blockPoint s h i k (a + 1)) -
      point (1/4000000000) (blockPoint s h i k a), w⟫_ℝ := by
  by_cases hk : k ∈ movedPassages s i
  swap
  · obtain rfl : a = 0 := by simp [pieceCount, hk] at ha; omega
    simpa [blockPoint, hk] using hw
  obtain ⟨hyz, -, -, -, -, -, -, -, -, -, hup, h0, h86, -⟩ := passage_facts s i h hh k hk
  set A := edgeStart h i k
  set B := edgeEnd h i k
  set V := risingVertices s A B
  have ha : a = 0 ∨ a = 86 := by simpa [pieceCount, hk] using ha
  have edge : ∀ P Q : Point, P.2 = Q.2 →
      ⟪point (1/4000000000) Q - point (1/4000000000) P, w⟫_ℝ =
        1/4000000000 * (w 0 * ((Q.1 : ℝ) - P.1)) := fun P Q h => by
    simp [point, PiLp.inner_apply, Fin.sum_univ_three, h]
    ring
  rw [edge A B hyz] at hw
  have step : ∀ j : Fin 87, risingStep V j = (0, 0) →
      ((V.getD j (0, 0, 0)).1 : ℝ) < (V.getD (j + 1) (0, 0, 0)).1 ∧
        (V.getD j (0, 0, 0)).2 = (V.getD (j + 1) (0, 0, 0)).2 := fun j hj =>
    ⟨by exact_mod_cast hup j hj, (sub_eq_zero.1 hj).symm⟩
  have hw' : 0 < w 0 * ((B.1 : ℝ) - A.1) := by linarith
  simp only [blockPoint, if_pos hk]
  rcases passage_sign hh hk with ⟨hf, hd⟩ | ⟨hf, hd⟩
  · rw [if_pos hf, if_pos hf]
    push_cast at hd
    obtain ⟨hlt, he⟩ : ((V.getD a (0, 0, 0)).1 : ℝ) < (V.getD (a + 1) (0, 0, 0)).1 ∧
        (V.getD a (0, 0, 0)).2 = (V.getD (a + 1) (0, 0, 0)).2 := by
      rcases ha with rfl | rfl
      exacts [step 0 h0, step 86 h86]
    rw [edge _ _ he]
    have hw0 := pos_of_mul_pos_left hw' hd.le
    exact mul_pos (by norm_num) (mul_pos hw0 (sub_pos.2 hlt))
  · rw [if_neg hf, if_neg hf, show 87 - a = 86 - a + 1 by omega,
      show 87 - (a + 1) = 86 - a by omega]
    push_cast at hd
    obtain ⟨hlt, he⟩ : ((V.getD (86 - a) (0, 0, 0)).1 : ℝ) < (V.getD (86 - a + 1) (0, 0, 0)).1 ∧
        (V.getD (86 - a) (0, 0, 0)).2 = (V.getD (86 - a + 1) (0, 0, 0)).2 := by
      rcases ha with rfl | rfl
      exacts [step 86 h86, step 0 h0]
    rw [edge _ _ he.symm]
    have hw0 : w 0 < 0 := by nlinarith
    exact mul_pos (by norm_num) (mul_pos_of_neg_of_neg hw0 (sub_neg.2 hlt))

/-- **The carried parallels run along the image polygons in their cells.** -/
theorem exists_imageRun (s i : Fin 2) (h : ℤ) (hh : h ∈ [(-1 : ℤ), 1]) :
    ∃ e : ℤ → ℝ, RunsAlong (imagePolygon s h i).length
      (cyclicPoint (1/4000000000) (imagePolygon s h i))
      (fun k => cellSet (1/4000000000) (cyclicCell (imageCells s h i) k)) e
      (fun t => profilePlace s (coreParallel h i t)) := by
  obtain ⟨e, hlt, hper, hρ, hnear, hturn⟩ := exists_parallel_breaks
  replace hlt := hlt i
  replace hper := hper i
  replace hρ := hρ i
  set e := e i
  set N := (pairCorePolygons i).length with hN
  have hN0 : 0 < N := length_pairCorePolygons_pos i
  obtain ⟨hlen, hlenC, hlenP, -⟩ := length_blocks s i h hh
  rw [hlenP, ← hN] at hlen hlenC
  have hm : ∀ k < N, 0 < pieceCount s i k := fun k _ => by
    unfold pieceCount
    split_ifs <;> norm_num
  set γ := coreParallel h i
  set Γ := fun t => profilePlace s (γ t)
  have hγ : Function.Periodic Γ (2 * Real.pi) := fun t =>
    congrArg (profilePlace s) (periodic_coreParallel h i t)
  set g := blockTime e s h i
  have hg0 : ∀ k, g k 0 = e k := fun k => rfl
  have hgm : ∀ k, g k (pieceCount s i k) = e ((k : ℤ) + 1) := fun k => by
    have : pieceCount s i k ≠ 0 := by unfold pieceCount; split_ifs <;> norm_num
    simp [g, blockTime, this]
  have hglt : ∀ k < N, ∀ a < pieceCount s i k, g k a < g k (a + 1) := fun k hk a ha => by
    by_cases hmk : k ∈ movedPassages s i
    · exact (blockTime_facts hh hmk hρ).1 a (by simpa [pieceCount, hmk] using ha)
    · obtain rfl : a = 0 := by simp [pieceCount, hmk] at ha; omega
      rw [hg0, show 0 + 1 = pieceCount s i k by simp [pieceCount, hmk], hgm]
      exact hlt k
  have hgmono : ∀ k < N, ∀ a b, a ≤ b → b ≤ pieceCount s i k → g k a ≤ g k b :=
    fun k hk a b hab => by
    induction b, hab using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ b _ ih => exact fun hb => (ih (by omega)).trans (hglt k hk b (by omega)).le
  -- off the moved bore the map moves nothing
  have hoff : ∀ k < N, k ∉ movedPassages s i → ∀ t ∈ Icc (e k) (e ((k : ℤ) + 1)),
      Γ =ᶠ[𝓝 t] γ ∧ γ t ∈ cellSet (1/4000000000) (blockCell s h i k 0) := by
    intro k hk hmk t ht
    obtain ⟨x, hx, hd⟩ := hnear h i k hk t ht
    refine ⟨(contDiff_coreParallel h i).continuous.continuousAt.eventually
      (profilePlace_eventuallyEq_of_not_moved hh hk hmk hx hd), ?_⟩
    rw [blockCell, if_neg hmk, edgeCell]
    refine cellSet_mono _ (fun _ hR => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hR)) ?_
    obtain ⟨p, q, hp, hq, hpq, rfl⟩ := hx
    refine mem_cellSet_padded (by norm_num) (τ := q) ⟨hq, by linarith⟩ fun m => ?_
    have := (PiLp.norm_apply_le _ m).trans hd
    rw [PiLp.sub_apply, Real.norm_eq_abs] at this
    rw [show 1 - q = p by linarith]
    exact this.trans (by norm_num)
  -- on the outer intervals the carried parallel moves as the parallel
  have houter : ∀ k < N, ∀ a, a < pieceCount s i k → (a = 0 ∨ a + 1 = pieceCount s i k) →
      ∀ t ∈ Icc (g k a) (g k (a + 1)), t ∈ Icc (e k) (e ((k : ℤ) + 1)) ∧
        deriv Γ t = deriv γ t := by
    intro k hk a ha hend t ht
    have htk : t ∈ Icc (e k) (e ((k : ℤ) + 1)) := by
      rw [← hg0, ← hgm]
      exact ⟨(hgmono k hk 0 a (Nat.zero_le a) ha.le).trans ht.1,
        ht.2.trans (hgmono k hk _ _ ha le_rfl)⟩
    refine ⟨htk, ?_⟩
    by_cases hmk : k ∈ movedPassages s i
    · exact deriv_profilePlace_outer hh hmk hρ (by simpa [pieceCount, hmk] using hend) ht
    · exact (hoff k hk hmk t htk).1.deriv_eq
  rw [hlen]
  refine Exists.imp (fun _ h => h.1) (exists_runsAlong_of_pieces hN0 hm (g := g) hglt
    (v := cyclicPoint (1/4000000000) (imagePolygon s h i))
    (C := fun k => cellSet (1/4000000000) (cyclicCell (imageCells s h i) k)) (γ := Γ)
    (fun k hk => by rw [hgm, hg0]; push_cast; rfl)
    (by
      rw [hgm, hg0, ← hper ((0 : ℕ) : ℤ)]
      congr 1
      omega)
    (fun z => by simp only [cyclicPoint, hlen, Int.add_emod_right])
    (fun z => by simp only [cyclicCell, hlenC, Int.add_emod_right]) hγ ?_ ?_ ?_)
  · intro k hk a ha t ht
    refine cellSet_mono _ (subset_cyclicCell hh hk ha) ?_
    by_cases hmk : k ∈ movedPassages s i
    · exact profilePlace_mem_blockCell_passage hh hmk hρ (by simpa [pieceCount, hmk] using ha) ht
    · obtain rfl : a = 0 := by simp [pieceCount, hmk] at ha; omega
      rw [hg0, show 0 + 1 = pieceCount s i k by simp [pieceCount, hmk], hgm] at ht
      obtain ⟨hev, hmem⟩ := hoff k hk hmk t ht
      rwa [hev.eq_of_nhds]
  · intro k hk a ha z hz
    have hmk : k ∈ movedPassages s i := by
      by_contra hmk
      simp [pieceCount, hmk] at ha
    have ha87 : a + 1 < 87 := by simpa [pieceCount, hmk] using ha
    obtain ⟨w, hwe, hwd⟩ := exists_passage_run_direction hh hmk hρ ha87
    have hv : ∀ b ≤ a + 2, cyclicPoint (1/4000000000) (imagePolygon s h i)
        ((pieceStart (pieceCount s i) k + b : ℕ) : ℤ) =
          point (1/4000000000) (blockPoint s h i k b) :=
      fun b hb => cyclicPoint_block_le hh hk (hb.trans ha) _
    subst hz
    refine ⟨w, ?_, ?_, hwd⟩
    · have := hwe a (by simp)
      rw [← hv a (by omega), ← hv (a + 1) (by omega)] at this
      push_cast at this ⊢
      rwa [← add_assoc] at this
    · have := hwe (a + 1) (by simp)
      rw [← hv (a + 1) (by omega), ← hv (a + 1 + 1) (by omega)] at this
      push_cast at this ⊢
      rw [show ((pieceStart (pieceCount s i) k : ℤ) + ((a : ℤ) + 1 + 1)) =
        (pieceStart (pieceCount s i) k : ℤ) + a + 2 by ring, ← add_assoc] at this
      exact this
  · intro k hk z hz
    set k' := (k + 1) % N with hk'def
    have hk' : k' < N := Nat.mod_lt _ hN0
    obtain ⟨w, hw₁, hw₂, hwd⟩ := hturn h i k
    have hc : coreVertex i ((k : ℤ) + 2) - coreVertex i ((k : ℤ) + 1) =
        coreVertex i ((k' : ℤ) + 1) - coreVertex i k' := by
      rcases Nat.lt_or_ge (k + 1) N with hlt' | hge
      · rw [hk'def, Nat.mod_eq_of_lt hlt']
        push_cast
        ring_nf
      · rw [hk'def, show k + 1 = N by omega, Nat.mod_self,
          show (k : ℤ) + 2 = ((0 : ℕ) : ℤ) + 1 + N by omega,
          show (k : ℤ) + 1 = ((0 : ℕ) : ℤ) + N by omega, coreVertex_add_length,
          coreVertex_add_length]
    rw [coreVertex_sub (h := h) hk] at hw₁
    rw [hc, coreVertex_sub (h := h) hk'] at hw₂
    refine ⟨w, ?_, ?_, ?_⟩
    · have := inner_outer_edge_pos hh (a := pieceCount s i k - 1)
        (Or.inr (Nat.sub_add_cancel (hm k hk))) hw₁
      rw [← cyclicPoint_block_le hh hk (Nat.sub_le _ _),
        Nat.sub_add_cancel (hm k hk), ← cyclicPoint_block_le hh hk le_rfl] at this
      rw [hz]
      convert this using 4
      have := hm k hk
      push_cast [Nat.sub_add_cancel]
      omega
    · have := inner_outer_edge_pos (s := s) hh (k := k') (a := 0) (Or.inl rfl) hw₂
      rw [zero_add, ← cyclicPoint_block hh hk' (hm k' hk'),
        ← cyclicPoint_block_le hh hk' (show 1 ≤ pieceCount s i k' from hm k' hk')] at this
      have h1 : cyclicPoint (1/4000000000) (imagePolygon s h i) (z + 1) =
          cyclicPoint (1/4000000000) (imagePolygon s h i)
            (pieceStart (pieceCount s i) k' + 0 : ℕ) := by
        rw [hk'def, ← cyclicPoint_next hh hk]
        congr 1
        have := hm k hk
        omega
      have h2 : cyclicPoint (1/4000000000) (imagePolygon s h i) (z + 2) =
          cyclicPoint (1/4000000000) (imagePolygon s h i)
            (pieceStart (pieceCount s i) k' + 1 : ℕ) := by
        rw [hk'def, ← cyclicPoint_next hh hk]
        congr 1
        have := hm k hk
        omega
      rwa [← h1, ← h2] at this
    · rintro t (ht | ht)
      · obtain ⟨htk, hd⟩ := houter k hk (pieceCount s i k - 1) (by have := hm k hk; omega)
          (Or.inr (Nat.sub_add_cancel (hm k hk))) t (by rwa [Nat.sub_add_cancel (hm k hk)])
        rw [hd]
        exact hwd t ⟨htk.1, htk.2.trans (by
          rw [show (k : ℤ) + 2 = (k : ℤ) + 1 + 1 by ring]
          exact (hlt _).le)⟩
      · obtain ⟨htk, hd⟩ := houter k' hk' 0 (hm k' hk') (Or.inl rfl) t ht
        rw [hd]
        rcases Nat.lt_or_ge (k + 1) N with hlt' | hge
        · rw [hk'def, Nat.mod_eq_of_lt hlt'] at htk
          push_cast at htk
          exact hwd t ⟨(hlt k).le.trans htk.1, by
            rw [show (k : ℤ) + 2 = (k : ℤ) + 1 + 1 by ring]; exact htk.2⟩
        · rw [hk'def, show k + 1 = N by omega, Nat.mod_self] at htk
          have hp : deriv γ (t + 2 * Real.pi) = deriv γ t := by
            rw [← deriv_comp_add_const, show (fun x => γ (x + 2 * Real.pi)) = γ from
              funext (periodic_coreParallel h i)]
          rw [← hp]
          refine hwd _ ⟨?_, ?_⟩
          · have := hper ((0 : ℕ) : ℤ)
            rw [show ((0 : ℕ) : ℤ) + N = (k : ℤ) + 1 by omega] at this
            linarith [hlt (k : ℤ), htk.1]
          · have := hper (((0 : ℕ) : ℤ) + 1)
            rw [show ((0 : ℕ) : ℤ) + 1 + N = (k : ℤ) + 2 by omega] at this
            linarith [htk.2]

end FarFloer.HaydenSundberg

end
