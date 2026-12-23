/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.CellHomeomorph
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.CellTime
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Lens
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Layering.FibreHomeomorph
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Layering.WithHeights

/-!
# The tetrahedra of a layering with straightened pieces

Heights with cores around the straightened pieces and a height along the fibres give a
homeomorphism of the open book, fixing the boundaries of the tetrahedra, after which the middle of
every piece is over its fibre in the window of its flip and the ray at a face is over the triangle
of the face, at a time that is smooth, monotone and linear at the face.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.offEdges`: a neighbourhood of all pieces off the edges.
* `DefectTQFT.SurgeryHQFT.OpenBook.Layering.IsTimed`: the clauses of the homeomorphism.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Layering.exists_isTimed`: the homeomorphism.
* `DefectTQFT.SurgeryHQFT.OpenBook.Layering.exists_withHeights_isTimed`: with suitable heights.
-/

open Set Filter RibbonGraphB
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook

open DualModel (bary vertex)
open TetraSystem (inward faceWeights)
open MoveBall (solid lowerDepth upperDepth along rate cuff rise IsPiecePoint)

namespace Cell

/-- The points of the model that are not near two faces at once. -/
def offEdges : Set (ℝ × ℝ × ℝ) :=
  {w | w ∈ solid ∧ ∀ i j, i ≠ j → 1 / 12 ≤ bary w i + bary w j}

theorem isCompact_offEdges : IsCompact offEdges := by
  have hc : ∀ i, Continuous fun w : ℝ × ℝ × ℝ => bary w i := fun i =>
    (DualModel.contDiff_bary_apply i).continuous
  refine IsCompact.of_isClosed_subset (isCompact_range (f := fun y : stdSimplex ℝ (Fin 4) =>
    ∑ i, y i • vertex i) (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).smul continuous_const)) ?_
    fun w hw => ⟨⟨bary w, hw.1, DualModel.sum_bary w⟩, DualModel.sum_bary_smul_vertex w⟩
  simp only [offEdges, ofPred_and, ofPred_forall]
  exact MoveBall.isClosed_solid.inter (isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_iInter fun _ => isClosed_le continuous_const ((hc i).add (hc j)))

theorem mem_offEdges {p : ℝ × ℝ × ℝ} (hp : IsPiecePoint p) : p ∈ offEdges := by
  have h₀ : ∀ i, 0 ≤ bary p i := fun i => (hp.mem_openTetrahedron i).le
  refine ⟨h₀, fun i k hik => ?_⟩
  rcases hp with ⟨-, h⟩ | ⟨j, -, hj, h⟩
  · linarith [h i k hik]
  · rcases eq_or_ne i j with rfl | hi
    · linarith [h k hik.symm, h₀ i]
    · linarith [h i hi, h₀ k]

theorem inward_mem_solid (j : Fin 4) {u v s : ℝ} (h : |u| + |v| ≤ 1 / 6) (h₀ : 0 ≤ s)
    (h₁ : s ≤ 1) : inward j u v s ∈ solid := fun i => by
  have := le_abs_self u
  have := neg_abs_le u
  have := le_abs_self v
  have := neg_abs_le v
  rw [TetraSystem.bary_inward j (u, v, s)]
  rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨m, rfl⟩
  · rw [Fin.insertNth_apply_same]
    linarith
  · rw [Fin.insertNth_apply_succAbove]
    fin_cases m <;> simp [faceWeights] <;> linarith [abs_nonneg u, abs_nonneg v]

theorem inward_centre_mem_offEdges (j : Fin 4) : inward j 0 0 0 ∈ offEdges := by
  have h₀ := inward_mem_solid j (u := 0) (v := 0) (by norm_num) le_rfl zero_le_one
  have h : ∀ i ≠ j, bary (inward j 0 0 0) i = 1 / 3 := fun i hi => by
    obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hi
    rw [TetraSystem.bary_inward j (0, 0, 0), Fin.insertNth_apply_succAbove]
    fin_cases m <;> simp [faceWeights]
  refine ⟨h₀, fun i k hik => ?_⟩
  rcases eq_or_ne i j with rfl | hi
  · linarith [h k hik.symm, h₀ i]
  · linarith [h i hi, h₀ k]

variable {ρ : Equiv.Perm (Fin 4)} {r : Ratios} {δ : ℝ} {S : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- A point without two zero coordinates keeps this through a straightening. -/
theorem IsStraightening.depth_pos (hS : IsStraightening (slope r) δ S) {w : ℝ × ℝ × ℝ}
    (hw : w ∈ offEdges) : 0 < lowerDepth (S (slot ρ w)) ∨ 0 < upperDepth (S (slot ρ w)) := by
  have hs := slot_mem_solid ρ hw.1
  have hu := hS.bijOn.mapsTo hs
  obtain ⟨hA, hB⟩ := MoveBall.mem_solid_iff.1 hu
  by_contra hn
  simp only [not_or, not_lt] at hn
  have hA0 : lowerDepth (S (slot ρ w)) = 0 := le_antisymm hn.1 hA
  have hB0 : upperDepth (S (slot ρ w)) = 0 := le_antisymm hn.2 hB
  rw [MoveBall.lowerDepth_eq] at hA0
  rw [MoveBall.upperDepth_eq] at hB0
  obtain ⟨a, ha, ha'⟩ : ∃ a : Fin 4, (a = 0 ∨ a = 2) ∧ bary (S (slot ρ w)) a = 0 := by
    rcases min_choice (bary (S (slot ρ w)) 0) (bary (S (slot ρ w)) 2) with e | e <;>
      rw [e] at hA0
    exacts [⟨0, Or.inl rfl, by linarith⟩, ⟨2, Or.inr rfl, by linarith⟩]
  obtain ⟨b, hb, hb'⟩ : ∃ b : Fin 4, (b = 1 ∨ b = 3) ∧ bary (S (slot ρ w)) b = 0 := by
    rcases min_choice (bary (S (slot ρ w)) 1) (bary (S (slot ρ w)) 3) with e | e <;>
      rw [e] at hB0
    exacts [⟨1, Or.inl rfl, by linarith⟩, ⟨3, Or.inr rfl, by linarith⟩]
  have hfix := hS.bijOn.injOn hu hs (hS.boundary _ hu a ha')
  rw [hfix, bary_slot] at ha' hb'
  have := hw.2 (ρ a) (ρ b) (ρ.injective.ne (by rcases ha with rfl | rfl <;>
    rcases hb with rfl | rfl <;> decide))
  simp only at ha' hb'
  linarith

/-- Off the short rays the straightened pieces have a least depth. -/
theorem IsStraightening.exists_depth_le (hS : IsStraightening (slope r) δ S) {d : ℝ}
    (hd : 0 < d) : ∃ m > 0, ∀ p, IsPiecePoint p →
      (∀ j, ∀ s ∈ Ioc 0 d, p ≠ inward j 0 0 s) →
        m ≤ lowerDepth (S (slot ρ p)) ∧ m ≤ upperDepth (S (slot ρ p)) := by
  set c := min (d / 4) (1 / 400)
  set K : Set (ℝ × ℝ × ℝ) := offEdges ∩ {w | ∀ i, c ≤ bary w i}
  have hK : IsCompact K := by
    refine isCompact_offEdges.inter_right ?_
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const
      (DualModel.contDiff_bary_apply i).continuous
  set g := fun w => min (lowerDepth (S (slot ρ w))) (upperDepth (S (slot ρ w)))
  have hgc : Continuous g :=
    (MoveBall.continuous_lowerDepth.comp (hS.contDiff.continuous.comp
      (contDiff_slot ρ).continuous)).min (MoveBall.continuous_upperDepth.comp
        (hS.contDiff.continuous.comp (contDiff_slot ρ).continuous))
  have hpos : ∀ w ∈ K, 0 < g w := fun w hw => by
    have h := hS.mem_openTetrahedron (w := slot ρ w) fun i => by
      rw [bary_slot]
      exact (lt_min (by linarith) (by norm_num)).trans_le (hw.2 _)
    simp only [g, MoveBall.lowerDepth_eq, MoveBall.upperDepth_eq]
    exact lt_min (mul_pos four_pos (lt_min (h 0) (h 2))) (mul_pos four_pos (lt_min (h 1) (h 3)))
  obtain ⟨m, hm, hle⟩ := hK.exists_forall_le' hgc.continuousOn hpos
  refine ⟨min m δ, lt_min hm hS.pos, fun p hp hne => ?_⟩
  rcases hS.piece _ (isPiecePoint_slot ρ hp) with ⟨h₁, h₂⟩ | ⟨j, s, hs₀, -, he⟩
  · exact ⟨(min_le_right _ _).trans h₁, (min_le_right _ _).trans h₂⟩
  obtain ⟨u', v', hu', hv', h⟩ := exists_slot_inward ρ (ρ j) 0 0
  simp only [abs_zero, add_zero, abs_nonpos_iff] at hu' hv'
  subst hu' hv'
  obtain rfl : p = inward (ρ j) 0 0 s := slot_injective ρ (by rw [he, h, ρ.symm_apply_apply])
  have hsd : d < s := not_le.1 fun h' => hne (ρ j) s ⟨hs₀, h'⟩ rfl
  suffices h : inward (ρ j) 0 0 s ∈ K from
    ⟨(min_le_left _ _).trans ((hle _ h).trans (min_le_left _ _)),
      (min_le_left _ _).trans ((hle _ h).trans (min_le_right _ _))⟩
  refine ⟨mem_offEdges hp, fun i => ?_⟩
  have hc₁ : c ≤ d / 4 := min_le_left _ _
  have hc₂ : c ≤ 1 / 400 := min_le_right _ _
  rcases hp with ⟨h₁, -⟩ | ⟨j', h₀, hj', h'⟩
  · linarith [h₁ i]
  · rcases eq_or_ne i j' with rfl | hi
    · have e : i = ρ j := by
        by_contra hne'
        obtain ⟨m₀, hm₀⟩ := Fin.exists_succAbove_eq hne'
        obtain ⟨m₁, hm₁⟩ : ∃ m₁ : Fin 3, m₁ ≠ m₀ := exists_ne m₀
        have e₁ := h' ((ρ j).succAbove m₁) fun e =>
          hm₁ (Fin.succAbove_right_injective (e.trans hm₀.symm))
        rw [TetraSystem.bary_inward (ρ j) (0, 0, s), ← hm₀, Fin.insertNth_apply_succAbove,
          Fin.insertNth_apply_succAbove] at e₁
        rw [TetraSystem.bary_inward (ρ j) (0, 0, s), ← hm₀, Fin.insertNth_apply_succAbove] at hj'
        fin_cases m₀ <;> fin_cases m₁ <;> simp [faceWeights] at e₁ hj' <;> linarith
      rw [e, TetraSystem.bary_inward (ρ j) (0, 0, s), Fin.insertNth_apply_same]
      linarith
    · rw [h' i hi]
      linarith

/-- Short straightened rays keep away from the other faces. -/
theorem exists_reach (hδ : 0 < δ) : ∃ d, 0 < d ∧ d ≤ 17 / 200 ∧ d < δ ∧
    ∀ j, ∀ s ∈ Icc 0 d, ∀ i ≠ ρ.symm j, 1 / 5 < bary (rayPoint ρ r j (0, 0, s)) i := by
  have h : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ j, ∀ i ≠ ρ.symm j,
      1 / 5 < bary (rayPoint ρ r j (0, 0, s)) i := by
    refine eventually_all.2 fun j => eventually_all.2 fun i => ?_
    rcases eq_or_ne i (ρ.symm j) with rfl | hi
    · exact Eventually.of_forall fun _ h => absurd rfl h
    · refine ((((DualModel.contDiff_bary_apply i).comp (contDiff_rayPoint ρ r j)).continuous.comp
        (show Continuous fun s : ℝ => ((0 : ℝ), (0 : ℝ), s) by fun_prop)).continuousAt.eventually
          (lt_mem_nhds ?_)).mono fun _ h _ => h
      show 1 / 5 < bary (rayPoint ρ r j (0, 0, 0)) i
      rw [rayPoint, zero_mul, MoveBall.along_zero, bary_slot]
      obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq (show ρ i ≠ j from fun e => hi (by simp [← e]))
      simp only [← hm, TetraSystem.bary_inward j (0, 0, 0), Fin.insertNth_apply_succAbove]
      fin_cases m <;> simp [faceWeights] <;> norm_num
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨min (η / 2) (min (17 / 200) (δ / 2)), lt_min (half_pos hη)
    (lt_min (by norm_num) (half_pos hδ)), (min_le_right _ _).trans (min_le_left _ _),
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδ), fun j s hs i hi => ?_⟩
  refine hball ?_ j i hi
  rw [Real.dist_0_eq_abs, abs_of_nonneg hs.1]
  exact (hs.2.trans (min_le_left _ _)).trans_lt (half_lt_self hη)

/-- The depths at a point of a short straightened ray. -/
theorem depth_rayPoint (j : Fin 4) {z : ℝ × ℝ × ℝ} (hz : |z.2.2| < 1 / 2)
    (h : ∀ i ≠ ρ.symm j, 1 / 5 < bary (rayPoint ρ r j z) i) :
    let up := DualModel.isUpper (ρ.symm j)
    let u := rayPoint ρ r j z
    (bif up then upperDepth u else lowerDepth u) = z.2.2 ∧
      4 / 5 ≤ (bif up then lowerDepth u else upperDepth u) ∧
      (bif up then u.1 else u.2.1) ≠ 0 := by
  intro up u
  have hs := bary_rayPoint_self ρ r j z
  obtain ⟨z₀, z₁⟩ := abs_lt.1 hz
  simp only [up, u]
  generalize rayPoint ρ r j z = u at h hs
  have ex : u.1 = bary u 1 - bary u 3 := by simp [bary]
  have ey : u.2.1 = bary u 2 - bary u 0 := by simp [bary]
  generalize ρ.symm j = a at h hs
  obtain rfl | rfl | rfl | rfl := (by decide : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) a <;>
    simp only [DualModel.isUpper, Matrix.cons_val, cond_false, cond_true, MoveBall.lowerDepth_eq,
      MoveBall.upperDepth_eq, ex, ey]
  · have := h 1 (by decide); have := h 2 (by decide); have := h 3 (by decide)
    exact ⟨by rw [min_eq_left (by linarith)]; linarith,
      by linarith [lt_min ‹1 / 5 < bary u 1› ‹1 / 5 < bary u 3›], fun e => by linarith⟩
  · have := h 0 (by decide); have := h 2 (by decide); have := h 3 (by decide)
    exact ⟨by rw [min_eq_left (by linarith)]; linarith,
      by linarith [lt_min ‹1 / 5 < bary u 0› ‹1 / 5 < bary u 2›], fun e => by linarith⟩
  · have := h 0 (by decide); have := h 1 (by decide); have := h 3 (by decide)
    exact ⟨by rw [min_eq_right (by linarith)]; linarith,
      by linarith [lt_min ‹1 / 5 < bary u 1› ‹1 / 5 < bary u 3›], fun e => by linarith⟩
  · have := h 0 (by decide); have := h 1 (by decide); have := h 2 (by decide)
    exact ⟨by rw [min_eq_right (by linarith)]; linarith,
      by linarith [lt_min ‹1 / 5 < bary u 0› ‹1 / 5 < bary u 2›], fun e => by linarith⟩

theorem windowTime_mem {F k : ℕ} (hk : k < F) {u : ℝ × ℝ × ℝ} (hu : u ∈ solid) :
    windowTime F k u ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨z₀, z₁⟩ := abs_le.1 (MoveBall.abs_vertical_le hu)
  have : (k : ℝ) + 1 ≤ F := by exact_mod_cast hk
  have : (0 : ℝ) < F := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  simp only [windowTime, rate]
  exact ⟨div_nonneg (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) (by linarith),
    (div_le_one this).2 (by linarith)⟩

end Cell

open Cell (fibrePoint simplexPoint slope slot rayPoint offEdges windowTime faceTime
  IsStraightening IsLens)

namespace Layering

variable {Y M : Type} [TopologicalSpace Y] [TopologicalSpace M] {U : Set Y} {μ : Y → Y}
  (L : Layering Y U μ) {f : C(Y × Icc (0 : ℝ) 1, M)} (hf : IsBookMap U μ f)

/-- Whether a face of a flip is an upper one. -/
def isUpperFace (a : Fin L.flips × Fin 4) : Bool :=
  DualModel.isUpper ((L.order a.1).symm a.2)

theorem stageOf_fst (a : Fin L.flips × Fin 4) :
    (L.stageOf a).1 = bif L.isUpperFace a then (a.1 : ℕ) + 1 else a.1 := by
  obtain ⟨k, j⟩ := a
  rcases eq_lowerFace_or_eq_upperFace (L.order k) j with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · rw [stageOf_lowerFace]
    cases b <;> simp [isUpperFace, lowerFace, DualModel.isUpper]
  · rw [stageOf_upperFace]
    cases b <;> simp [isUpperFace, upperFace, DualModel.isUpper]

/-- **The clauses of the homeomorphism `e`** with the straightenings `S`: off the short rays a
piece is over its fibre at the time of the window, and a ray is over the triangle of its face at
the time `τ`, linear from the height at the face, up to the depth `d`. -/
structure IsTimed [T2Space M] (S : Fin L.flips → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (e : M ≃ₜ M)
    (τ : Fin L.flips × Fin 4 → ℝ × ℝ × ℝ → ℝ) (d : Fin L.flips × Fin 4 → ℝ) : Prop where
  /-- The rays are short. -/
  reach : ∀ a, d a ∈ Ioc (0 : ℝ) (17 / 200)
  /-- The boundaries of the tetrahedra are fixed. -/
  fixed : ∀ k y, (∃ j, (y : stdSimplex ℝ (Fin 4)) j = 0) →
    e (L.cellMap hf k y) = L.cellMap hf k y
  /-- Off the rays a piece is over its fibre in the window. -/
  middle : ∀ k : Fin L.flips, ∀ p ∈ DualModel.square '' unitSquare ∪
      ⋃ j, DualModel.leg j '' Ico (0 : ℝ) 1,
    (∀ j, ∀ s ∈ Ioc 0 (d (k, j)), p ≠ inward j 0 0 s) →
      ∀ᶠ x in 𝓝 p,
        proj (L.order k) (L.ratios k) (fibrePoint (L.order k) (S k (slot (L.order k) x))) ∈
            innerSquare ∧
          e ((L.system hf).chart k x) = f (L.cellPoint k (S k (slot (L.order k) x)),
            projIcc 0 1 zero_le_one (windowTime L.flips k (S k (slot (L.order k) x))))
  /-- A ray is over the triangle of its face. -/
  face : ∀ a : Fin L.flips × Fin 4, ∀ s ∈ Icc 0 (d a),
    ∀ᶠ z in 𝓝[{z | 0 ≤ z.2.2}] ((0 : ℝ), (0 : ℝ), s), ∀ q : stdSimplex ℝ (Fin 3),
      (q : Fin 3 → ℝ) = faceWeights z.1 z.2.1 →
        e ((L.system hf).chart a.1 (inward a.2 z.1 z.2.1 z.2.2)) =
          f (L.tri (L.stageOf a).1 (L.stageOf a).2 q, projIcc 0 1 zero_le_one (τ a z))
  /-- The time is between the height at the face and the window. -/
  time_mem : ∀ a : Fin L.flips × Fin 4, ∀ s ∈ Icc 0 (d a),
    ∀ᶠ z in 𝓝[{z | 0 ≤ z.2.2}] ((0 : ℝ), (0 : ℝ), s), τ a z ∈
      bif L.isUpperFace a then Icc (((a.1 : ℕ) + 1 / 2 - rate) / L.flips) (L.faceLevel a)
      else Icc (L.faceLevel a) (((a.1 : ℕ) + 1 / 2 + rate) / L.flips)
  /-- The time is smooth near the ray. -/
  contDiffAt_time : ∀ a, ∀ s ∈ Icc 0 (d a),
    ∀ᶠ z in 𝓝 ((0 : ℝ), (0 : ℝ), s), ContDiffAt ℝ ∞ (τ a) z
  /-- The time runs forwards from a lower face and backwards from an upper one. -/
  deriv_time : ∀ a, ∀ s ∈ Icc 0 (d a),
    0 < outward (!L.isUpperFace a) * fderiv ℝ (τ a) ((0 : ℝ), (0 : ℝ), s) (0, 0, 1)
  /-- At the face the time is linear. -/
  time_near : ∀ a, ∀ᶠ z in 𝓝 (0 : ℝ × ℝ × ℝ),
    τ a z = L.faceLevel a + outward (!L.isUpperFace a) * (rate / L.flips) * z.2.2
  /-- At the end of a ray the time is that of the window. -/
  time_reach : ∀ a, τ a (0, 0, d a) = windowTime L.flips a.1
    (S a.1 (slot (L.order a.1) (inward a.2 0 0 (d a))))
  /-- A lower face is before its flip and an upper one after it. -/
  level_mem : ∀ a, L.faceLevel a ∈
    bif L.isUpperFace a then Icc ((((a.1 : ℕ) : ℝ) + 1) / L.flips) 1
    else Icc (0 : ℝ) ((a.1 : ℕ) / L.flips)

variable {δ : Fin L.flips → ℝ} {S : Fin L.flips → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  (hS : ∀ k, IsStraightening (slope (L.ratios k)) (δ k) (S k))
  {H : Fin L.flips → ℝ × ℝ × ℝ → ℝ} {ε : Fin L.flips → ℝ}
  (hH : ∀ k, IsLens (slope (L.ratios k)) (ε k) (H k))

include hH in
theorem continuousOn_cellTime (k : Fin L.flips) :
    ContinuousOn (L.cellTime (H k) k)
      {u | u ∈ solid ∧ (0 < lowerDepth u ∨ 0 < upperDepth u)} := by
  set D := {u | u ∈ solid ∧ (0 < lowerDepth u ∨ 0 < upperDepth u)}
  have hP : ContinuousOn (L.cellPoint k) D := (L.continuousOn_cellPoint k).mono fun _ h => h.1
  have hm : MapsTo (L.cellPoint k) D U := fun u hu =>
    L.quad_mem k _ ((Cell.proj_fibrePoint_mem_iff _ _ hu.1).2 hu.2)
  have h₀ := ((L.height_continuousOn k k.isLt.le).comp hP hm).const_smul (L.flips : ℝ)
  have h₁ := ((L.height_continuousOn (k + 1) k.isLt).comp hP hm).const_smul (L.flips : ℝ)
  have hh : ContinuousOn (H k) D := fun u hu =>
    ((hH k).continuousAt u hu.1 hu.2).continuousWithinAt
  exact (MoveBall.continuous_layerHeight.comp_continuousOn (h₀.prodMk (h₁.prodMk
    ((continuousOn_const (c := (k : ℝ) + 1 / 2)).prodMk (hh.prodMk
      (MoveBall.continuous_lowerDepth.continuousOn.prodMk
        MoveBall.continuous_upperDepth.continuousOn)))))).div_const _

include hS hH in
/-- **The homeomorphism** that puts a straightened point at the time of its cell. -/
theorem exists_homeomorph_cellTime [T2Space M] [CompactSpace M] : ∃ e : M ≃ₜ M,
    (∀ k y, (∃ j, (y : stdSimplex ℝ (Fin 4)) j = 0) → e (L.cellMap hf k y) = L.cellMap hf k y) ∧
    ∀ k, ∀ w ∈ solid,
      (0 < lowerDepth (S k (slot (L.order k) w)) ∨ 0 < upperDepth (S k (slot (L.order k) w))) →
        e ((L.system hf).chart k w) = f (L.cellPoint k (S k (slot (L.order k) w)),
          projIcc 0 1 zero_le_one (L.cellTime (H k) k (S k (slot (L.order k) w)))) := by
  have hex : ∀ k : Fin L.flips, ∃ η : C(stdSimplex ℝ (Fin 4), stdSimplex ℝ (Fin 4)),
      Function.Bijective η ∧ (∀ y, (∃ j, y j = 0) → η y = y) ∧ ∀ w ∈ solid,
        (0 < lowerDepth (S k (slot (L.order k) w)) ∨ 0 < upperDepth (S k (slot (L.order k) w))) →
          L.cellMap hf k (η (simplexPoint w)) = f (L.cellPoint k (S k (slot (L.order k) w)),
            projIcc 0 1 zero_le_one (L.cellTime (H k) k (S k (slot (L.order k) w)))) := by
    intro k
    set ρ := L.order k
    set r := L.ratios k
    set model : stdSimplex ℝ (Fin 4) → ℝ × ℝ × ℝ := fun y => slot ρ (∑ i, y i • vertex i)
    have hmodel : Continuous model := (Cell.contDiff_slot ρ).continuous.comp
      (continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).comp continuous_subtype_val).smul continuous_const)
    have hms : ∀ y, model y ∈ solid := fun y => Cell.slot_mem_solid ρ fun i => by
      rw [DualModel.bary_combination _ (stdSimplex.sum_eq_one y)]
      exact stdSimplex.zero_le y i
    have hfib : ∀ y, fibrePoint ρ (model y) = y := fun y => by
      rw [Cell.fibrePoint_slot, Cell.simplexPoint_sum]
    have hback : ∀ u ∈ solid, model (fibrePoint ρ u) = u := fun u hu => by
      refine DualModel.bary_injective (funext fun a => ?_)
      rw [Cell.bary_slot, DualModel.bary_combination _ (stdSimplex.sum_eq_one _)]
      exact Cell.fibrePoint_apply ρ hu a
    have hdep : ∀ y, proj ρ r y ∈ innerSquare →
        0 < lowerDepth (model y) ∨ 0 < upperDepth (model y) := fun y hy =>
      (Cell.proj_fibrePoint_mem_iff ρ r (hms y)).1 ((hfib y).symm ▸ hy)
    set P := fun y => L.quad k (proj ρ r y)
    have hP : ∀ y, L.cellPoint k (model y) = P y := fun y => by
      show L.quad k (proj ρ r (fibrePoint ρ (model y))) = _
      rw [hfib]
    have hgap : ∀ y, proj ρ r y ∈ innerSquare →
        L.height k (P y) < L.height (k + 1) (P y) := fun y hy =>
      (L.height_lt_succ_iff k _ (L.quad_mem k _ hy)).2 ⟨_, hy, rfl⟩
    set g := fun y => (L.cellTime (H k) k (model y) - L.height k (P y)) /
      (L.height (k + 1) (P y) - L.height k (P y))
    have hg : ContinuousOn g {y | proj ρ r y ∈ innerSquare} := by
      have hPc : ContinuousOn P {y | proj ρ r y ∈ innerSquare} :=
        ((L.quad k).continuous.comp (continuous_proj _ _)).continuousOn
      have hm : MapsTo P {y | proj ρ r y ∈ innerSquare} U := fun y hy => L.quad_mem k _ hy
      exact (((L.continuousOn_cellTime hH k).comp hmodel.continuousOn
        fun y hy => ⟨hms y, hdep y hy⟩).sub ((L.height_continuousOn k k.isLt.le).comp hPc hm)).div
          (((L.height_continuousOn (k + 1) k.isLt).comp hPc hm).sub
            ((L.height_continuousOn k k.isLt.le).comp hPc hm))
          fun y hy => (sub_pos.2 (hgap y hy)).ne'
    obtain ⟨h₀, h₁, hlt⟩ : (∀ y, proj ρ r y ∈ innerSquare → lowWeight ρ r y = 0 → g y = 0) ∧
        (∀ y, proj ρ r y ∈ innerSquare → highWeight ρ r y = 0 → g y = 1) ∧
        ∀ y y', proj ρ r y ∈ innerSquare → proj ρ r y' = proj ρ r y →
          level ρ y < level ρ y' → g y < g y' := by
      refine ⟨fun y hy hl => ?_, fun y hy hu => ?_, fun y y' hy hy' hl => ?_⟩
      · simp only [g]
        rw [show L.cellTime (H k) k (model y) = L.height k (P y) by
          rw [← hP, L.cellTime_lower (hH k) (hms y)
            ((Cell.lowWeight_fibrePoint_eq_zero_iff ρ r (hms y)).1 ((hfib y).symm ▸ hl))]]
        simp
      · have hB : upperDepth (model y) = 0 :=
          (Cell.highWeight_fibrePoint_eq_zero_iff ρ r (hms y)).1 ((hfib y).symm ▸ hu)
        have hA : 0 < lowerDepth (model y) := (hdep y hy).resolve_right hB.le.not_gt
        simp only [g]
        rw [show L.cellTime (H k) k (model y) = L.height (k + 1) (P y) by
          rw [← hP, L.cellTime_upper (hH k) (hms y) hA hB], div_self (sub_pos.2 (hgap y hy)).ne']
      · obtain ⟨t, ht, e⟩ := Cell.exists_along_of_level_lt ρ r hy hy' hl
        have eP : P y' = P y := congrArg (L.quad k) hy'
        simp only [g, eP]
        refine div_lt_div_of_pos_right (sub_lt_sub_right ?_ _) (sub_pos.2 (hgap y hy))
        show L.cellTime (H k) k (model y) < L.cellTime (H k) k (model y')
        simp only [model] at e ⊢
        rw [← e]
        exact L.cellTime_lt (hH k) (hms y) ht (by rw [e]; exact hms y')
          (by rw [hP]; exact hgap y hy)
    obtain ⟨φ, hφ, hfix, hproj, hlev⟩ := exists_fibre_homeomorph ρ r hg h₀ h₁ hlt
    set σ : C(stdSimplex ℝ (Fin 4), stdSimplex ℝ (Fin 4)) :=
      ⟨fun y => fibrePoint ρ (S k (model y)),
        (Cell.continuousOn_fibrePoint ρ).comp_continuous ((hS k).contDiff.continuous.comp hmodel)
          fun y => (hS k).bijOn.mapsTo (hms y)⟩
    have hσ : Function.Bijective σ := by
      refine ⟨fun y y' h => ?_, fun y => ?_⟩
      · have h' : model (fibrePoint ρ (S k (model y))) = model (fibrePoint ρ (S k (model y'))) :=
          congrArg model h
        rw [hback _ ((hS k).bijOn.mapsTo (hms y)), hback _ ((hS k).bijOn.mapsTo (hms y'))] at h'
        rw [← hfib y, ← hfib y', (hS k).bijOn.injOn (hms y) (hms y') h']
      · obtain ⟨u, hu, e⟩ := (hS k).bijOn.surjOn (hms y)
        refine ⟨fibrePoint ρ u, ?_⟩
        show fibrePoint ρ (S k (model (fibrePoint ρ u))) = y
        rw [hback u hu, e, hfib]
    have hσfix : ∀ y, (∃ j, y j = 0) → σ y = y := fun y ⟨j, hj⟩ => by
      show fibrePoint ρ (S k (model y)) = y
      rw [(hS k).boundary _ (hms y) (ρ.symm j) ?_, hfib]
      rw [Cell.bary_slot, DualModel.bary_combination _ (stdSimplex.sum_eq_one y)]
      simpa using hj
    refine ⟨φ.comp σ, hφ.comp hσ, fun y hy => ?_, fun w hw hd => ?_⟩
    · show φ (σ y) = y
      rw [hσfix y hy, hfix y hy]
    set u := S k (slot ρ w)
    have hu : u ∈ solid := (hS k).bijOn.mapsTo (Cell.slot_mem_solid ρ hw)
    have hin : proj ρ r (fibrePoint ρ u) ∈ innerSquare :=
      (Cell.proj_fibrePoint_mem_iff ρ r hu).2 hd
    have hσw : σ (simplexPoint w) = fibrePoint ρ u := by
      show fibrePoint ρ (S k (model (simplexPoint w))) = _
      rw [show model (simplexPoint w) = slot ρ w by
        rw [← Cell.fibrePoint_slot ρ w, hback _ (Cell.slot_mem_solid ρ hw)]]
    show f (L.quad k (proj ρ r (φ (σ (simplexPoint w)))),
      L.cellHeight k (φ (σ (simplexPoint w)))) = _
    rw [hσw]
    refine congrArg f (Prod.ext (congrArg (L.quad k) (hproj _)) (Subtype.ext ?_))
    rw [projIcc_of_mem _ (L.cellTime_mem_unit (hH k) hu)]
    show L.height k (L.quad k (proj ρ r (φ (fibrePoint ρ u)))) + level ρ (φ (fibrePoint ρ u)) *
      (L.height (k + 1) (L.quad k (proj ρ r (φ (fibrePoint ρ u)))) -
        L.height k (L.quad k (proj ρ r (φ (fibrePoint ρ u))))) = L.cellTime (H k) k u
    rw [hproj, hlev _ hin]
    simp only [g, P, hback u hu]
    rw [div_mul_cancel₀ _ (sub_pos.2 (hgap _ hin)).ne', add_sub_cancel]
  choose η hη hfix hval using hex
  obtain ⟨e, he, -⟩ := (L.system hf).exists_homeomorph_of_cells η hη hfix
  refine ⟨e, fun k y hy => ?_, fun k w hw hd => ?_⟩
  · exact (he k y).trans (congrArg (L.cellMap hf k) (hfix k y hy))
  · exact ((congrArg e (Cell.chart_eq_cell (L.system hf) k w)).trans (he k _)).trans
      (hval k w hw hd)

/-- The time next to a face along its straightened ray. -/
def rayTime (H : Fin L.flips → ℝ × ℝ × ℝ → ℝ) (a : Fin L.flips × Fin 4) (z : ℝ × ℝ × ℝ) : ℝ :=
  faceTime L.flips a.1 (L.isUpperFace a) (L.faceLevel a)
    (H a.1 (rayPoint (L.order a.1) (L.ratios a.1) a.2 z)) z.2.2

omit [TopologicalSpace M] in
/-- The height at a face is next to the window of its flip. -/
theorem faceLevel_mem_window {C : Fin L.flips → Set Y}
    (hh : IsHeights (fun k => L.quad k '' innerSquare) C L.height)
    (hcore : ∀ a : Fin L.flips × Fin 4,
      L.tri (L.stageOf a).1 (L.stageOf a).2 stdSimplex.barycenter ∈ interior (C a.1))
    (a : Fin L.flips × Fin 4) :
    L.faceLevel a ∈ bif L.isUpperFace a then Icc ((((a.1 : ℕ) : ℝ) + 1) / L.flips) 1
      else Icc (0 : ℝ) ((a.1 : ℕ) / L.flips) := by
  obtain ⟨k, j⟩ := a
  have hc := interior_subset (hcore (k, j))
  obtain ⟨h₀, h₁⟩ := L.faceLevel_mem (k, j)
  rcases eq_lowerFace_or_eq_upperFace (L.order k) j with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · rw [show L.isUpperFace (k, lowerFace (L.order k) b) = false by
      cases b <;> simp [isUpperFace, lowerFace, DualModel.isUpper]]
    rw [stageOf_lowerFace] at hc
    exact ⟨h₀, L.faceLevel_le hh k b hc⟩
  · rw [show L.isUpperFace (k, upperFace (L.order k) b) = true by
      cases b <;> simp [isUpperFace, upperFace, DualModel.isUpper]]
    rw [stageOf_upperFace] at hc
    exact ⟨L.le_faceLevel hh k b hc, h₁⟩

variable [T2Space M] [CompactSpace M] [T2Space Y] {C : Fin L.flips → Set Y}
  (hh : IsHeights (fun k => L.quad k '' innerSquare) C L.height)

include hS hh in
/-- **The homeomorphism of the timed cells.** -/
theorem exists_isTimed
    (hcore : ∀ k, ∀ w ∈ offEdges, L.cellPoint k (S k (slot (L.order k) w)) ∈ interior (C k)) :
    ∃ e τ d, L.IsTimed hf S e τ d ∧ ∀ a : Fin L.flips × Fin 4, d a < δ a.1 := by
  -- the reach of the rays, the least depth beyond them and a lens within it
  choose d hd₀ hd₁ hd₂ hd₃ using fun k => Cell.exists_reach (ρ := L.order k) (r := L.ratios k)
    (hS k).pos
  choose m hm₀ hm₁ using fun k => (hS k).exists_depth_le (ρ := L.order k) (hd₀ k)
  set ε : Fin L.flips → ℝ := fun k => min (min (m k) (d k)) (1 / 2) / 2
  have hε₀ : ∀ k, 0 < ε k := fun k => half_pos (lt_min (lt_min (hm₀ k) (hd₀ k)) one_half_pos)
  have hεm : ∀ k, ε k < m k ∧ ε k < d k ∧ ε k < 1 / 2 := fun k => by
    have h := half_lt_self (lt_min (lt_min (hm₀ k) (hd₀ k)) (one_half_pos (α := ℝ)))
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := And.imp_left lt_min_iff.1 (lt_min_iff.1 h)
    exact ⟨h₁, h₂, h₃⟩
  choose H hH using fun k => Cell.exists_isLens (Cell.abs_slope_lt (L.ratios k)) (hε₀ k)
  obtain ⟨e, hfix, he⟩ := L.exists_homeomorph_cellTime hf hS hH
  have hcentre : ∀ a : Fin L.flips × Fin 4,
      L.tri (L.stageOf a).1 (L.stageOf a).2 stdSimplex.barycenter ∈ interior (C a.1) := fun a => by
    have hq : ((stdSimplex.barycenter : stdSimplex ℝ (Fin 3)) : Fin 3 → ℝ) = faceWeights 0 0 := by
      funext i
      show (Fintype.card (Fin 3) : ℝ)⁻¹ = _
      fin_cases i <;> simp [faceWeights]
    have h := hcore a.1 _ (Cell.inward_centre_mem_offEdges a.2)
    rw [(hS a.1).boundary _
      (Cell.slot_mem_solid _ (Cell.inward_centre_mem_offEdges a.2).1) ((L.order a.1).symm a.2)
      (by simp [Cell.bary_slot, TetraSystem.bary_inward_face]), L.cellPoint_inward a hq] at h
    exact h
  -- the facts at a point near a ray
  set Good : Fin L.flips × Fin 4 → Set (ℝ × ℝ × ℝ) := fun a =>
    {z | |z.2.2| < 1 / 2 ∧ (∀ i ≠ (L.order a.1).symm a.2,
      1 / 5 < bary (rayPoint (L.order a.1) (L.ratios a.1) a.2 z) i) ∧
      |z.1| + |z.2.1| < min (δ a.1) (1 / 6) ∧ z.2.2 < δ a.1}
  have hmemGood : ∀ a, ∀ s ∈ Icc 0 (d a.1), Good a ∈ 𝓝 ((0 : ℝ), (0 : ℝ), s) := fun a s hs => by
    have h₁ : ∀ᶠ z in 𝓝 ((0 : ℝ), (0 : ℝ), s), |z.2.2| < 1 / 2 :=
      (continuous_abs.comp continuous_snd.snd).continuousAt.eventually (gt_mem_nhds (by
        simp only [Function.comp_apply, abs_of_nonneg hs.1]
        linarith [hs.2, hd₁ a.1]))
    have h₂ : ∀ᶠ z in 𝓝 ((0 : ℝ), (0 : ℝ), s), ∀ i ≠ (L.order a.1).symm a.2,
        1 / 5 < bary (rayPoint (L.order a.1) (L.ratios a.1) a.2 z) i := eventually_all.2 fun i => by
      by_cases hi : i = (L.order a.1).symm a.2
      · exact Eventually.of_forall fun _ h => absurd hi h
      · exact ((((DualModel.contDiff_bary_apply i).comp
          (Cell.contDiff_rayPoint _ _ _)).continuous).continuousAt.eventually
            (lt_mem_nhds (hd₃ a.1 a.2 s hs i hi))).mono fun _ h _ => h
    have h₃ : ∀ᶠ z in 𝓝 ((0 : ℝ), (0 : ℝ), s), |z.1| + |z.2.1| < min (δ a.1) (1 / 6) :=
      ((continuous_abs.comp continuous_fst).add
        (continuous_abs.comp continuous_snd.fst)).continuousAt.eventually (gt_mem_nhds (by
          simpa using lt_min (hS a.1).pos (by norm_num : (0 : ℝ) < 1 / 6)))
    have h₄ : ∀ᶠ z in 𝓝 ((0 : ℝ), (0 : ℝ), s), z.2.2 < δ a.1 :=
      (continuous_snd.snd).continuousAt.eventually (gt_mem_nhds (hs.2.trans_lt (hd₂ a.1)))
    filter_upwards [h₁, h₂, h₃, h₄] with z a b c d using ⟨a, b, c, d⟩
  have hray : ∀ a, ∀ z ∈ Good a, 0 ≤ z.2.2 →
      let u := rayPoint (L.order a.1) (L.ratios a.1) a.2 z
      inward a.2 z.1 z.2.1 z.2.2 ∈ solid ∧
        S a.1 (slot (L.order a.1) (inward a.2 z.1 z.2.1 z.2.2)) = u ∧ u ∈ solid ∧
          L.cellPoint a.1 u = L.cellPoint a.1 (slot (L.order a.1) (inward a.2 z.1 z.2.1 0)) := by
    rintro a z ⟨hz, -, huv, hsδ⟩ h₀
    obtain ⟨-, hz₁⟩ := abs_lt.1 hz
    have huv' : |z.1| + |z.2.1| ≤ 1 / 6 := (huv.trans_le (min_le_right _ _)).le
    have hin := Cell.inward_mem_solid a.2 huv' h₀ (by linarith)
    have e := (hS a.1).slot_inward (L.order a.1) (L.ratios a.1) a.2
      (huv.trans_le (min_le_left _ _)).le h₀ hsδ.le
    have hu := (hS a.1).bijOn.mapsTo (Cell.slot_mem_solid (L.order a.1) hin)
    rw [e] at hu
    exact ⟨hin, e, hu, L.cellPoint_along a.1
      (Cell.slot_mem_solid _ (Cell.inward_mem_solid a.2 huv' le_rfl zero_le_one)) hu⟩
  -- the time of the cell on a ray
  have htime : ∀ a, ∀ s ∈ Icc 0 (d a.1),
      ∀ᶠ z in 𝓝[{z | 0 ≤ z.2.2}] ((0 : ℝ), (0 : ℝ), s),
        let u := rayPoint (L.order a.1) (L.ratios a.1) a.2 z
        (z ∈ Good a ∧ 0 ≤ z.2.2) ∧ L.cellPoint a.1 u ∈ interior (C a.1) ∧
          L.height (L.stageOf a).1 (L.cellPoint a.1 u) = L.faceLevel a ∧
          L.cellTime (H a.1) a.1 u = L.rayTime H a z := by
    intro a s hs
    have hq : ((stdSimplex.barycenter : stdSimplex ℝ (Fin 3)) : Fin 3 → ℝ) = faceWeights 0 0 := by
      funext i
      show (Fintype.card (Fin 3) : ℝ)⁻¹ = _
      fin_cases i <;> simp [faceWeights]
    set P := fun z : ℝ × ℝ × ℝ => L.cellPoint a.1 (slot (L.order a.1) (inward a.2 z.1 z.2.1 0))
    have hc : Continuous fun z : ℝ × ℝ × ℝ =>
        slot (L.order a.1) (inward a.2 z.1 z.2.1 0) :=
      (Cell.contDiff_slot _).continuous.comp (by unfold TetraSystem.inward; fun_prop)
    have hmaps : MapsTo (fun z : ℝ × ℝ × ℝ => slot (L.order a.1) (inward a.2 z.1 z.2.1 0))
        (Good a) solid := by
      rintro z ⟨-, -, huv, -⟩
      exact Cell.slot_mem_solid _
        (Cell.inward_mem_solid a.2 (huv.trans_le (min_le_right _ _)).le le_rfl zero_le_one)
    have hP : ContinuousOn P (Good a) :=
      ContinuousOn.comp (g := L.cellPoint a.1) (L.continuousOn_cellPoint a.1) hc.continuousOn hmaps
    have hP₀ : P ((0 : ℝ), (0 : ℝ), s) =
        L.tri (L.stageOf a).1 (L.stageOf a).2 stdSimplex.barycenter :=
      L.cellPoint_inward a hq
    have hP' : Tendsto P (𝓝 ((0 : ℝ), (0 : ℝ), s))
        (𝓝 (L.tri (L.stageOf a).1 (L.stageOf a).2 stdSimplex.barycenter)) := by
      rw [← hP₀]
      exact hP.continuousAt (hmemGood a s hs)
    have hlev := hP'.eventually (L.eventually_height_stageOf hh barycenter_pos hcentre a)
    have hint := hP'.eventually (isOpen_interior.mem_nhds (hcentre a))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hmemGood a s hs),
      mem_nhdsWithin_of_mem_nhds hlev, mem_nhdsWithin_of_mem_nhds hint]
      with z (h₀ : 0 ≤ z.2.2) hz hl hi
    obtain ⟨-, -, hu, hcp⟩ := hray a z hz h₀
    obtain ⟨hA, hB, -⟩ := Cell.depth_rayPoint a.2 hz.1 hz.2.1
    refine ⟨⟨hz, h₀⟩, hcp ▸ hi, hcp ▸ hl, ?_⟩
    refine L.cellTime_eq_faceTime (hH a.1) hh (interior_subset (hcp ▸ hi)) hu hA
      (show ε a.1 ≤ _ from le_trans (by linarith [(hεm a.1).2.2]) hB) ?_
    rw [← L.stageOf_fst]
    exact hcp ▸ hl
  have hsmooth : ∀ a, ∀ z ∈ Good a, 0 ≤ z.2.2 → ContDiffAt ℝ ∞ (L.rayTime H a) z :=
      fun a z hg h₀ => by
    obtain ⟨-, -, hu, -⟩ := hray a _ hg h₀
    obtain ⟨hA, hB, hne⟩ := Cell.depth_rayPoint a.2 hg.1 hg.2.1
    have he := (hεm a.1).2.2
    have hh' : ContDiffAt ℝ ∞ (H a.1) (rayPoint (L.order a.1) (L.ratios a.1) a.2 z) := by
      cases hup : DualModel.isUpper ((L.order a.1).symm a.2) <;>
        simp only [hup, cond_false, cond_true] at hA hB hne
      · exact (hH a.1).contDiffAt _ hu (Or.inr (by linarith)) (Or.inl hne) (Or.inr (by linarith))
      · exact (hH a.1).contDiffAt _ hu (Or.inl (by linarith)) (Or.inr (by linarith)) (Or.inl hne)
    exact (Cell.contDiff_faceTime _ _ _ _).contDiffAt.comp _
      ((hh'.comp _ (Cell.contDiff_rayPoint _ _ _).contDiffAt).prodMk
        (contDiff_snd.snd).contDiffAt)
  have hnear : ∀ a, ∀ᶠ z in 𝓝 (0 : ℝ × ℝ × ℝ), L.rayTime H a z =
      L.faceLevel a + outward (!L.isUpperFace a) * (rate / L.flips) * z.2.2 := fun a => by
    have h0 : ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ × ℝ) := rfl
    have hg := mem_of_mem_nhds (hmemGood a 0 ⟨le_rfl, (hd₀ a.1).le⟩)
    obtain ⟨-, -, hu, -⟩ := hray a _ hg le_rfl
    obtain ⟨hA, hB, -⟩ := Cell.depth_rayPoint a.2 hg.1 hg.2.1
    have hval : (bif L.isUpperFace a then
        1 - H a.1 (rayPoint (L.order a.1) (L.ratios a.1) a.2 ((0 : ℝ), (0 : ℝ), (0 : ℝ)))
        else H a.1 (rayPoint (L.order a.1) (L.ratios a.1) a.2 ((0 : ℝ), (0 : ℝ), (0 : ℝ)))) <
        cuff := by
      unfold isUpperFace
      cases hup : DualModel.isUpper ((L.order a.1).symm a.2) <;>
        simp only [hup, cond_false, cond_true] at hA hB ⊢
      · rw [(hH a.1).lower _ hu hA]
        norm_num [cuff]
      · rw [(hH a.1).upper _ hu (by linarith) hA]
        norm_num [cuff]
    have hc : ContinuousAt (fun z => H a.1 (rayPoint (L.order a.1) (L.ratios a.1) a.2 z))
        ((0 : ℝ), (0 : ℝ), (0 : ℝ)) := by
      refine ((hH a.1).continuousAt _ hu ?_).comp
        (Cell.contDiff_rayPoint _ _ _).continuous.continuousAt
      cases hup : DualModel.isUpper ((L.order a.1).symm a.2) <;>
        simp only [hup, cond_false, cond_true] at hA hB
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    have hc' : ContinuousAt (fun z => bif L.isUpperFace a then
        1 - H a.1 (rayPoint (L.order a.1) (L.ratios a.1) a.2 z)
        else H a.1 (rayPoint (L.order a.1) (L.ratios a.1) a.2 z))
        ((0 : ℝ), (0 : ℝ), (0 : ℝ)) := by
      cases L.isUpperFace a
      exacts [hc, continuousAt_const.sub hc]
    rw [← h0]
    filter_upwards [hc'.eventually (gt_mem_nhds hval)] with z hz
    exact Cell.faceTime_collar (Fin.pos a.1) hz.le
  refine ⟨e, L.rayTime H, fun a => d a.1, ⟨fun a => ⟨hd₀ a.1, hd₁ a.1⟩, hfix,
    fun k p hp hne => ?_, fun a s hs => ?_, fun a s hs => ?_, fun a s hs => ?_, fun a s hs => ?_,
    hnear, fun a => ?_, L.faceLevel_mem_window hh hcentre⟩, fun a => hd₂ a.1⟩
  · -- the middle
    have hpp := MoveBall.isPiecePoint_of_mem hp
    obtain ⟨hA, hB⟩ := hm₁ k p hpp fun j s hs => hne j s hs
    have hc : Continuous fun x => S k (slot (L.order k) x) :=
      (hS k).contDiff.continuous.comp (Cell.contDiff_slot _).continuous
    have ho : S k (slot (L.order k) p) ∈ DualModel.openTetrahedron :=
      (hS k).mem_openTetrahedron fun i => by
        rw [Cell.bary_slot]
        exact hpp.mem_openTetrahedron _
    have hsolid : solid ∈ 𝓝 (S k (slot (L.order k) p)) :=
      Filter.mem_of_superset (DualModel.isOpen_openTetrahedron.mem_nhds ho) fun v hv i => (hv i).le
    have hint := ((L.continuousOn_cellPoint k).continuousAt hsolid).comp
      (f := fun x => S k (slot (L.order k) x)) hc.continuousAt
    filter_upwards [DualModel.isOpen_openTetrahedron.mem_nhds hpp.mem_openTetrahedron,
      hint.eventually (isOpen_interior.mem_nhds (hcore k p (Cell.mem_offEdges hpp))),
      (MoveBall.continuous_lowerDepth.comp hc).continuousAt.eventually
        (lt_mem_nhds ((hεm k).1.trans_le hA)),
      (MoveBall.continuous_upperDepth.comp hc).continuousAt.eventually
        (lt_mem_nhds ((hεm k).1.trans_le hB))] with x hx hi hxA hxB
    have hxs : x ∈ solid := fun i => (hx i).le
    have hu := (hS k).bijOn.mapsTo (Cell.slot_mem_solid (L.order k) hxs)
    have hd : 0 < lowerDepth (S k (slot (L.order k) x)) ∨
        0 < upperDepth (S k (slot (L.order k) x)) := Or.inl ((hε₀ k).trans hxA)
    refine ⟨(Cell.proj_fibrePoint_mem_iff _ _ hu).2 hd, ?_⟩
    rw [he k x hxs hd,
      L.cellTime_eq_windowTime (hH k) hh (interior_subset hi) hu hxA.le hxB.le]
  · -- the rays
    filter_upwards [htime a s hs] with z hzt
    intro q hq
    obtain ⟨⟨hz, h₀⟩, -, -, ht⟩ := hzt
    obtain ⟨hin, hSu, hu, hcp⟩ := hray a z hz h₀
    obtain ⟨hA, hB, -⟩ := Cell.depth_rayPoint a.2 hz.1 hz.2.1
    have hd : 0 < lowerDepth (rayPoint (L.order a.1) (L.ratios a.1) a.2 z) ∨
        0 < upperDepth (rayPoint (L.order a.1) (L.ratios a.1) a.2 z) := by
      cases hup : DualModel.isUpper ((L.order a.1).symm a.2) <;>
        simp only [hup, cond_false, cond_true] at hA hB
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    rw [he a.1 _ hin (hSu.symm ▸ hd), hSu, ht, hcp, L.cellPoint_inward a hq]
  · -- the bounds of the time
    filter_upwards [htime a s hs] with z hzt
    obtain ⟨⟨hz, h₀⟩, hi, hl, ht⟩ := hzt
    obtain ⟨-, -, hu, -⟩ := hray a z hz h₀
    obtain ⟨hA, hB, -⟩ := Cell.depth_rayPoint a.2 hz.1 hz.2.1
    obtain ⟨m₀, m₁⟩ := L.cellTime_mem (hH a.1) hu
    obtain ⟨g₀, g₁⟩ := (hH a.1).mem _ hu
    have hz₁ := (abs_lt.1 hz.1).2
    have hlm := L.faceLevel_mem_window hh hcentre a
    have hF := L.flips_pos a.1
    rw [L.stageOf_fst] at hl
    unfold rayTime at ht ⊢
    generalize H a.1 (rayPoint (L.order a.1) (L.ratios a.1) a.2 z) = g at g₀ g₁ ht
    cases hup : L.isUpperFace a <;> simp only [hup, cond_false, cond_true] at hl hlm ht ⊢
    · rw [ht, hl] at m₀
      refine ⟨m₀, ?_⟩
      obtain ⟨w₀, w₁⟩ := MoveBall.cuffWeight_mem g
      have hc : (L.flips : ℝ) * L.faceLevel a ≤ (a.1 : ℕ) := by
        have := hlm.2
        rwa [le_div_iff₀ hF, mul_comm] at this
      refine div_le_div_of_nonneg_right ?_ hF.le
      simp only [Cell.sideWeight, cond_false, Cell.midTime, Bool.not_false, outward, if_true,
        rate] at hc ⊢
      nlinarith
    · rw [ht, hl] at m₁
      refine ⟨?_, m₁⟩
      obtain ⟨w₀, w₁⟩ := MoveBall.cuffWeight_mem (1 - g)
      have hc : ((a.1 : ℕ) : ℝ) + 1 ≤ L.flips * L.faceLevel a := by
        have := hlm.1
        rwa [div_le_iff₀ hF, mul_comm] at this
      refine div_le_div_of_nonneg_right ?_ hF.le
      simp only [Cell.sideWeight, cond_true, Cell.midTime, Bool.not_true, outward,
        Bool.false_eq_true, if_false, rate] at hc ⊢
      nlinarith
  · -- smoothness near the ray
    rcases hs.1.eq_or_lt' with rfl | hspos
    · refine (hnear a).eventually_nhds.mono fun z hz => ?_
      exact (contDiffAt_const.add
        (contDiffAt_const.mul (contDiff_snd.snd).contDiffAt)).congr_of_eventuallyEq hz
    · filter_upwards [hmemGood a s hs, continuous_snd.snd.continuousAt.eventually
        (lt_mem_nhds (show 0 < ((0 : ℝ), (0 : ℝ), s).2.2 from hspos))] with z hz hz'
      exact hsmooth a z hz (le_of_lt hz')
  · -- the sense of the time
    set k := a.1
    set ρ := L.order k
    set r := L.ratios k
    have hout : outward (!L.isUpperFace a) * outward (!L.isUpperFace a) = 1 := by
      cases L.isUpperFace a <;> simp [outward]
    rcases hs.1.eq_or_lt' with rfl | hspos
    · have hd' : HasFDerivAt (L.rayTime H a) ((outward (!L.isUpperFace a) * (rate / L.flips)) •
          (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
          ((0 : ℝ), (0 : ℝ), (0 : ℝ)) := by
        refine HasFDerivAt.congr_of_eventuallyEq ?_ (hnear a)
        exact (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.const_mul _).const_add _
      rw [hd'.fderiv]
      simp only [smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one]
      rw [← mul_assoc, hout, one_mul]
      exact div_pos (by norm_num [rate]) (L.flips_pos k)
    set z₀ : ℝ × ℝ × ℝ := (0, 0, s)
    set u := rayPoint ρ r a.2 z₀
    set ρj := ρ.symm a.2
    set R := rise (slope r) ρj with hR
    have hRne : R ≠ 0 := by
      rw [hR, rise, one_div]
      exact inv_ne_zero (mul_ne_zero four_ne_zero (Cell.baryRate_slope_ne_zero r ρj))
    have hRsign : 0 < outward (!L.isUpperFace a) * R := by
      have := r.pos ρj
      rw [hR, Cell.rise_slope]
      show 0 < outward (!DualModel.isUpper ρj) * _
      cases DualModel.isUpper ρj <;> simp [outward] <;> positivity
    have hline : ∀ t : ℝ, rayPoint ρ r a.2 (z₀ + t • ((0 : ℝ), (0 : ℝ), R⁻¹)) =
        along (slope r) u t := fun t => by
      simp only [u, rayPoint, z₀, MoveBall.along_along]
      simp [add_mul, R, ρj]
      rw [mul_assoc, inv_mul_cancel₀ hRne, mul_one]
    obtain ⟨-, -, hu, -⟩ := hray a z₀ (mem_of_mem_nhds (hmemGood a s hs)) hs.1
    have hdep : 0 < lowerDepth u ∧ 0 < upperDepth u := by
      obtain ⟨hA, hB, -⟩ := Cell.depth_rayPoint a.2 (mem_of_mem_nhds (hmemGood a s hs)).1
        (mem_of_mem_nhds (hmemGood a s hs)).2.1
      change (bif DualModel.isUpper ρj then upperDepth u else lowerDepth u) = s at hA
      change 4 / 5 ≤ (bif DualModel.isUpper ρj then lowerDepth u else upperDepth u) at hB
      cases hup : DualModel.isUpper ρj <;> simp only [hup, cond_false, cond_true] at hA hB <;>
        constructor <;> linarith
    have hgap : (L.flips : ℝ) * L.height k (L.cellPoint k u) <
        L.flips * L.height (k + 1) (L.cellPoint k u) :=
      mul_lt_mul_of_pos_left ((L.height_lt_succ_iff k _ (L.quad_mem k _
        ((Cell.proj_fibrePoint_mem_iff ρ r hu).2 (Or.inl hdep.1)))).2
          ⟨_, (Cell.proj_fibrePoint_mem_iff ρ r hu).2 (Or.inl hdep.1), rfl⟩) (L.flips_pos k)
    obtain ⟨c, hc, hinc⟩ := (hH k).add_le u hu hdep.1 hdep.2
    obtain ⟨ha, hb⟩ := Cell.abs_slope_lt r
    set rl := min (2 * c) (min (1 - 2 * |(slope r).2|) (1 - 2 * |(slope r).1|))
    have hrl : 0 < rl := lt_min (by linarith) (lt_min (by linarith) (by linarith))
    set G := MoveBall.gapRate ((L.flips : ℝ) * L.height k (L.cellPoint k u))
      (L.flips * L.height (k + 1) (L.cellPoint k u))
    have hG : 0 < G := MoveBall.gapRate_pos hgap
    set γ := fun t : ℝ => L.rayTime H a (z₀ + t • ((0 : ℝ), (0 : ℝ), R⁻¹))
    have hγ : HasDerivAt γ (fderiv ℝ (L.rayTime H a) z₀ ((0 : ℝ), (0 : ℝ), R⁻¹)) 0 :=
      ((hsmooth a z₀ (mem_of_mem_nhds (hmemGood a s hs)) hs.1).differentiableAt
          (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0
        (show HasDerivAt (fun t : ℝ => z₀ + t • ((0 : ℝ), (0 : ℝ), R⁻¹)) _ 0 by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0 : ℝ), (0 : ℝ), R⁻¹)).const_add z₀)
        (by simp [z₀])
    have hlineC : Tendsto (fun t : ℝ => z₀ + t • ((0 : ℝ), (0 : ℝ), R⁻¹)) (𝓝 0) (𝓝 z₀) := by
      have : Continuous fun t : ℝ => z₀ + t • ((0 : ℝ), (0 : ℝ), R⁻¹) := by fun_prop
      simpa using this.tendsto 0
    have hpos : ∀ᶠ z in 𝓝 z₀, 0 < z.2.2 := continuous_snd.snd.continuousAt.eventually
      (lt_mem_nhds (show 0 < z₀.2.2 from hspos))
    have hexact : ∀ᶠ t in 𝓝 (0 : ℝ), γ t = L.cellTime (H k) k (along (slope r) u t) ∧
        along (slope r) u t ∈ solid := by
      have h := (eventually_nhdsWithin_iff.1 (htime a s hs)).and hpos
      filter_upwards [hlineC.eventually h] with t ⟨ht, htp⟩
      obtain ⟨⟨hz, h₀⟩, -, -, htt⟩ := ht htp.le
      obtain ⟨-, -, hus, -⟩ := hray a _ hz h₀
      rw [hline] at hus htt
      exact ⟨htt.symm, hus⟩
    have hγ₀ := hexact.self_of_nhds.1
    rw [MoveBall.along_zero] at hγ₀
    have hslope : ∀ᶠ t in 𝓝[>] (0 : ℝ), G * rl / L.flips ≤ t⁻¹ • (γ (0 + t) - γ 0) := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hexact, hinc]
        with t (ht : 0 < t) ⟨hγt, hus⟩ hct
      have hle := L.cellTime_add_le (hH k) hu ht.le hus (by nlinarith)
      have hmin : t * rl ≤ min (2 * (H k (along (slope r) u t) - H k u))
          (min ((1 - 2 * |(slope r).2|) * t) ((1 - 2 * |(slope r).1|) * t)) :=
        le_min ((mul_le_mul_of_nonneg_left (min_le_left _ _) ht.le).trans (by linarith))
          (le_min ((mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _))
              ht.le).trans_eq (mul_comm _ _))
            ((mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _))
              ht.le).trans_eq (mul_comm _ _)))
      have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmin hG.le)
        (L.flips_pos k).le
      rw [zero_add, hγt, hγ₀, smul_eq_mul, ← div_eq_inv_mul, le_div_iff₀ ht]
      have e : G * rl / L.flips * t = G * (t * rl) / L.flips := by ring
      rw [e]
      exact le_sub_iff_add_le'.2 ((add_le_add_right hdiv _).trans hle)
    have hder : 0 < fderiv ℝ (L.rayTime H a) z₀ ((0 : ℝ), (0 : ℝ), R⁻¹) :=
      (div_pos (mul_pos hG hrl) (L.flips_pos k)).trans_le
        (ge_of_tendsto hγ.tendsto_slope_zero_right hslope)
    have e : ((0 : ℝ), (0 : ℝ), R⁻¹) = R⁻¹ • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by simp
    rw [e, map_smul, smul_eq_mul] at hder
    have := mul_pos hRsign hder
    rwa [mul_assoc, mul_inv_cancel_left₀ hRne] at this
  · -- the end of a ray
    set s := d a.1
    have hs : s ∈ Icc 0 (d a.1) := ⟨(hd₀ a.1).le, le_rfl⟩
    have hg := mem_of_mem_nhds (hmemGood a s hs)
    obtain ⟨-, hSu, hu, -⟩ := hray a _ hg hs.1
    obtain ⟨⟨-, hi, -, ht⟩⟩ : Nonempty _ := ⟨((htime a s hs).self_of_nhdsWithin hs.1)⟩
    obtain ⟨hA, hB, -⟩ := Cell.depth_rayPoint a.2 hg.1 hg.2.1
    have h₁ := (hεm a.1).2.1
    have h₂ := (hεm a.1).2.2
    rw [hSu, ← ht]
    cases hup : DualModel.isUpper ((L.order a.1).symm a.2) <;>
      simp only [hup, cond_false, cond_true] at hA hB
    · exact L.cellTime_eq_windowTime (hH a.1) hh (interior_subset hi) hu (by linarith) (by linarith)
    · exact L.cellTime_eq_windowTime (hH a.1) hh (interior_subset hi) hu (by linarith) (by linarith)

omit hh in
include hS in
/-- **Heights with cores around the straightened pieces, and the timed homeomorphism.** -/
theorem exists_withHeights_isTimed [LocallyCompactSpace Y] [PerfectlyNormalSpace Y] :
    ∃ (C : Fin L.flips → Set Y) (h : ℕ → Y → ℝ)
      (hh : IsHeights (fun k => L.quad k '' innerSquare) C h) (e : M ≃ₜ M)
      (τ : Fin L.flips × Fin 4 → ℝ × ℝ × ℝ → ℝ) (d : Fin L.flips × Fin 4 → ℝ),
      (L.withHeights hh).IsTimed hf S e τ d ∧ ∀ a : Fin L.flips × Fin 4, d a < δ a.1 := by
  set K := fun k => L.cellPoint k '' ((fun w => S k (slot (L.order k) w)) '' offEdges)
  have hK : ∀ k, IsCompact (K k) ∧ K k ⊆ L.quad k '' innerSquare := fun k => by
    refine ⟨((Cell.isCompact_offEdges.image ((hS k).contDiff.continuous.comp
      (Cell.contDiff_slot _).continuous)).image_of_continuousOn
        ((L.continuousOn_cellPoint k).mono ?_)), ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact (hS k).bijOn.mapsTo (Cell.slot_mem_solid _ hw.1)
    · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨_, (Cell.proj_fibrePoint_mem_iff _ _
        ((hS k).bijOn.mapsTo (Cell.slot_mem_solid _ hw.1))).2 ((hS k).depth_pos hw), rfl⟩
  choose C hC hKC hCO using fun k =>
    exists_compact_between (hK k).1 (L.isOpen_quad_inner hf.isOpen k) (hK k).2
  obtain ⟨h, hh⟩ := exists_isHeights (fun k => L.isOpen_quad_inner hf.isOpen k)
    (fun k => (hC k).isClosed) hCO
  exact ⟨C, h, hh, (L.withHeights hh).exists_isTimed hf hS hh
    fun k w hw => hKC k ⟨_, ⟨w, hw, rfl⟩, rfl⟩⟩

end Layering

end DefectTQFT.SurgeryHQFT.OpenBook

end
