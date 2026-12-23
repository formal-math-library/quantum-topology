/-
The line from a coupon to a face, once differentiable.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DualGraph.Coupon
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DualGraph.CurveBlend
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DualGraph.Germ

/-!
# The rough line from a coupon to a face

The straight stretch off a coupon and a germ at a face are joined in the coordinates of the
tetrahedron to a once differentiable curve along which the opposite coordinate falls and which,
beyond the coupon, stays in the region of the line.

## Main definitions

* `FieldTheoryResults.Orbifold.Dual.legJets`: the jets allowed beyond the coupon.

## Main results

* `FieldTheoryResults.Orbifold.Dual.hasDerivAt_glue`: gluing two curves.
* `FieldTheoryResults.Orbifold.Dual.exists_roughLeg`: the rough line.
-/

open Set Filter Function RibbonGraphB
open scoped Manifold ContDiff Topology

noncomputable section

namespace FieldTheoryResults.Orbifold.Dual

section Glue

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Gluing curves.** Two continuously differentiable curves on either side of a time at which
they and their derivatives agree make one. -/
theorem hasDerivAt_glue {f f' g g' : ℝ → X} {a p b : ℝ} (hap : a < p) (hpb : p < b)
    (hf : ∀ u ∈ Ioc a p, HasDerivWithinAt f (f' u) (Ioc a p) u)
    (hg : ∀ u ∈ Ico p b, HasDerivWithinAt g (g' u) (Ico p b) u)
    (hf' : ContinuousOn f' (Ioc a p)) (hg' : ContinuousOn g' (Ico p b))
    (hval : f p = g p) (hder : f' p = g' p) :
    (∀ u ∈ Ioo a b, HasDerivAt (fun w => if w ≤ p then f w else g w)
        (if u ≤ p then f' u else g' u) u) ∧
      ContinuousOn (fun w => if w ≤ p then f' w else g' w) (Ioo a b) := by
  have hU : Ioo a b = Ioc a p ∪ Ico p b := by
    ext u
    simp only [mem_Ioo, mem_union, mem_Ioc, mem_Ico]
    constructor
    · intro h
      rcases le_or_gt u p with h' | h'
      · exact Or.inl ⟨h.1, h'⟩
      · exact Or.inr ⟨h'.le, h.2⟩
    · rintro (h | h) <;> constructor <;> linarith [h.1, h.2]
  have hF : EqOn (fun w => if w ≤ p then f w else g w) f (Ioc a p) := fun w hw => if_pos hw.2
  have hG : EqOn (fun w => if w ≤ p then f w else g w) g (Ico p b) := fun w hw => by
    rcases hw.1.eq_or_lt with rfl | h
    · simp [hval]
    · exact if_neg (not_le.2 h)
  have hF' : EqOn (fun w => if w ≤ p then f' w else g' w) f' (Ioc a p) := fun w hw => if_pos hw.2
  have hG' : EqOn (fun w => if w ≤ p then f' w else g' w) g' (Ico p b) := fun w hw => by
    rcases hw.1.eq_or_lt with rfl | h
    · simp [hder]
    · exact if_neg (not_le.2 h)
  refine ⟨fun u hu => ?_, fun u hu => ?_⟩
  · have hn : Ioc a p ∪ Ico p b ∈ 𝓝 u := hU ▸ Ioo_mem_nhds hu.1 hu.2
    refine (HasDerivWithinAt.union ?_ ?_).hasDerivAt hn
    · rcases le_or_gt u p with h | h
      · rw [if_pos h]
        exact (hf u ⟨hu.1, h⟩).congr hF (hF ⟨hu.1, h⟩)
      · exact HasFDerivWithinAt.of_notMem_closure fun hc =>
          absurd (closure_minimal Ioc_subset_Icc_self isClosed_Icc hc).2 (not_le.2 h)
    · rcases le_or_gt p u with h | h
      · rw [show (if u ≤ p then f' u else g' u) = g' u from hG' ⟨h, hu.2⟩]
        exact (hg u ⟨h, hu.2⟩).congr hG (hG ⟨h, hu.2⟩)
      · exact HasFDerivWithinAt.of_notMem_closure fun hc =>
          absurd (closure_minimal Ico_subset_Icc_self isClosed_Icc hc).1 (not_le.2 h)
  · have hn : Ioc a p ∪ Ico p b ∈ 𝓝 u := hU ▸ Ioo_mem_nhds hu.1 hu.2
    refine (ContinuousWithinAt.continuousAt (ContinuousWithinAt.union ?_ ?_) hn).continuousWithinAt
    · by_cases h : u ≤ p
      · exact (hf' u ⟨hu.1, h⟩).congr hF' (hF' ⟨hu.1, h⟩)
      · exact continuousWithinAt_of_notMem_closure fun hc =>
          h (closure_minimal Ioc_subset_Icc_self isClosed_Icc hc).2
    · by_cases h : p ≤ u
      · exact (hg' u ⟨h, hu.2⟩).congr hG' (hG' ⟨h, hu.2⟩)
      · exact continuousWithinAt_of_notMem_closure fun hc =>
          h (closure_minimal Ico_subset_Icc_self isClosed_Icc hc).1

end Glue

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (2 + 1)) M]
  [IsManifold (𝓡∂ (2 + 1)) ∞ M] [T2Space M] [CompactSpace M] {T : TriangulationB M}
  {s : T.Simplex 3} {e : ℝ} {i : Fin 4}

variable (T) in
/-- The jets allowed beyond the coupon on the line to the face without the vertex `i`. -/
def legJets (s : T.Simplex 3) (i : Fin 4) (θ : ℝ) :
    Set (ℝ × TangentBundle (𝓡∂ (2 + 1)) M) :=
  {z | z.2.1 ∈ cellInterior s ∧ cellCoord T s z.2.1 ∈ legRegion i θ ∧
    rate (cellVelocity T s z.2) i < 0}

/-- These jets form an open set. -/
theorem isOpen_legJets (hT : T.IsOfClass (𝓡∂ (2 + 1)) 1) (s : T.Simplex 3) (i : Fin 4) (θ : ℝ) :
    IsOpen (legJets T s i θ) := by
  have hp : Continuous fun z : ℝ × TangentBundle (𝓡∂ (2 + 1)) M => z.2.1 :=
    (FiberBundle.continuous_proj _ _).comp continuous_snd
  have hV : ContinuousOn (fun z : ℝ × TangentBundle (𝓡∂ (2 + 1)) M =>
      (cellCoord T s z.2.1, rate (cellVelocity T s z.2) i))
      ((fun z => z.2.1) ⁻¹' cellInterior s) := by
    refine ((continuous_cellCoord s).comp hp).continuousOn.prodMk ?_
    exact ((continuous_apply i).comp rate.continuous).comp_continuousOn
      ((continuousOn_cellVelocity hT s).comp continuous_snd.continuousOn
        fun z hz => cellInterior_subset s hz)
  exact hV.isOpen_inter_preimage ((isOpen_cellInterior s).preimage hp)
    ((isOpen_legRegion i θ).prod isOpen_Iio)

/-- The straight stretch in coordinates has a continuous derivative, along which the opposite
coordinate falls. -/
theorem exists_stretch (hT : T.IsOfClass (𝓡∂ (2 + 1)) 1) (Q : CouponSquare s e)
    (he : e = 1 ∨ e = -1) (i : Fin 4) :
    ∃ A' : ℝ → ℝ × ℝ × ℝ, (∀ u ∈ Ioc (-1 / 4 : ℝ) (3 / 8),
        HasDerivAt (fun u => cellCoord T s (Q.square (legStart e i u))) (A' u) u ∧
        legStart e i u ∈ wideSquare) ∧
      ContinuousOn A' (Ioc (-1 / 4) (3 / 8)) ∧
      ∀ u ∈ Icc (0 : ℝ) (3 / 8), rate (A' u) i < 0 := by
  obtain ⟨O, hO, hwO, hsm⟩ := Q.smooth
  have hwide : ∀ u ∈ Ioc (-1 / 4 : ℝ) (3 / 8), legStart e i u ∈ wideSquare := fun u hu => by
    refine ⟨?_, ?_⟩
    · fin_cases i <;> norm_num [legStart, legPlace]
    · show 1 / 2 + legSide e i * (1 / 2 + u) ∈ Icc (-1 : ℝ) 2
      rcases legSide_eq he i with h | h <;> rw [h] <;> constructor <;> linarith [hu.1, hu.2]
  have hl : ∀ u, HasDerivAt (legStart e i) ((0 : ℝ), legSide e i) u := fun u => by
    have h := (hasDerivAt_const u (legPlace i)).prodMk
      ((((hasDerivAt_id u).const_add (1 / 2 : ℝ)).const_mul (legSide e i)).const_add (1 / 2 : ℝ))
    exact h.congr_deriv (by simp)
  refine ⟨fun u => fderiv ℝ (cellCoord T s ∘ Q.square) (legStart e i u) (0, legSide e i),
    fun u hu => ⟨(Q.differentiableAt _ (hwide u hu)).hasFDerivAt.comp_hasDerivAt u (hl u),
      hwide u hu⟩, fun u hu => ?_, fun u hu => Q.falls i u ⟨hu.1, by linarith [hu.2]⟩⟩
  have hc : ContDiffAt ℝ 1 (cellCoord T s ∘ Q.square) (legStart e i u) := by
    refine contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_cellCoord hT
      (Q.mem_cellInterior _ (hwide u hu))).comp (legStart e i u) ?_)
    exact (hsm.contMDiffAt (hO.mem_nhds (hwO (hwide u hu)))).of_le (by simp)
  exact (((hc.continuousAt_fderiv one_ne_zero).comp (hl u).continuousAt).clm_apply
    continuousAt_const).continuousWithinAt

omit [T2Space M] [CompactSpace M] in
/-- The end piece: a short part of a germ near the face, read backwards, lies in the region of the
line and below a given positive bound of the opposite coordinate. -/
theorem exists_endPiece
    {P : ℝ → TangentBundle (𝓡∂ (2 + 1)) M} {δ θ β : ℝ} (hg : IsGerm T s i P δ) (hθ : θ < 1 / 6)
    (hβ : 0 < β) :
    ∃ d, 0 < d ∧ d ≤ 1 / 4 ∧ d ≤ δ ∧ ∀ τ ∈ Icc 0 d,
      InQuarter i (bary (cellCoord T s (P τ).1)) ∧ θ < height i (cellCoord T s (P τ).1) ∧
        bary (cellCoord T s (P τ).1) i < β := by
  have hc : ContinuousWithinAt (fun τ => cellCoord T s (P τ).1) (Icc 0 δ) 0 :=
    (continuous_cellCoord s).continuousAt.comp_continuousWithinAt
      ((contMDiffOn_proj hg.smooth).continuousOn 0 (left_mem_Icc.2 hg.pos.le))
  have hb : ∀ j, Continuous fun z : ℝ × ℝ × ℝ => bary z j := fun j =>
    (continuous_apply j).comp continuous_bary
  have hh : Continuous (height i) :=
    continuous_const.mul (((hb 0).add (hb 2)).sub continuous_const)
  have hO : IsOpen {z : ℝ × ℝ × ℝ | InQuarter i (bary z) ∧ θ < height i z ∧ bary z i < β} := by
    simp only [InQuarter, ofPred_and]
    exact ((isOpen_lt ((hb i).add (hb _)) continuous_const).inter
      (isOpen_lt ((hb i).add (hb _)) continuous_const)).inter
      ((isOpen_lt continuous_const hh).inter (isOpen_lt (hb i) continuous_const))
  have h0 : cellCoord T s (P 0).1 = faceCentre i := by rw [hg.base, cellCoord_facePoint]
  have hev := hc.tendsto.eventually (hO.mem_nhds (show cellCoord T s (P 0).1 ∈ _ by
    rw [h0]
    exact ⟨inQuarter_faceCentre i, by rw [height_faceCentre]; exact hθ,
      by rw [bary_faceCentre, Fin.insertNth_apply_same]; exact hβ⟩))
  rw [nhdsWithin_Icc_eq_nhdsGE hg.pos] at hev
  obtain ⟨c, hc0, hcs⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 hev
  exact ⟨min (min c (1 / 4)) δ, lt_min (lt_min hc0 (by norm_num)) hg.pos,
    (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _,
    fun τ hτ => hcs ⟨hτ.1, hτ.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩⟩

omit [T2Space M] [CompactSpace M] in
/-- A curve given by coordinates in the open tetrahedron, with its velocity. -/
theorem jet_cellPoint_comp (hT : T.IsOfClass (𝓡∂ (2 + 1)) 1) {C : ℝ → ℝ × ℝ × ℝ}
    {a : ℝ × ℝ × ℝ} {u : ℝ} (hd : HasDerivAt C a u) (hC : C u ∈ openCell) :
    jet (𝓡∂ (2 + 1)) (cellPoint T s ∘ C) u = (u, ⟨cellPoint T s (C u), cellFrame T s (C u) a⟩) := by
  have hP := (hasMFDerivWithinAt_cellPoint hT s (openCell_subset hC)).hasMFDerivAt
    (mem_of_superset (isOpen_openCell.mem_nhds hC) openCell_subset)
  refine Prod.ext rfl (Bundle.TotalSpace.ext rfl (heq_of_eq ?_))
  have hm := (hP.comp u hd.hasFDerivAt.hasMFDerivAt).mfderiv
  show mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (cellPoint T s ∘ C) u (1 : ℝ) = cellFrame T s (C u) a
  rw [hm]
  show cellFrame T s (C u) ((1 : ℝ) • a) = cellFrame T s (C u) a
  rw [one_smul]

/-- **The rough line.** A curve, continuously differentiable up to the face, that is the straight
stretch off the coupon at first and the germ at the end, is smooth there and has allowed jets
beyond the coupon. -/
theorem exists_roughLeg (hT : T.IsOfClass (𝓡∂ (2 + 1)) 1) (Q : CouponSquare s e)
    (he : e = 1 ∨ e = -1) {P : ℝ → TangentBundle (𝓡∂ (2 + 1)) M} {δ : ℝ} (hg : IsGerm T s i P δ) :
    ∃ (γ : ℝ → M) (d : ℝ), 0 < d ∧ d ≤ 1 / 4 ∧ d ≤ δ ∧
      (∀ τ ∈ Icc 0 d, InQuarter i (bary (cellCoord T s (P τ).1)) ∧
        Q.threshold < height i (cellCoord T s (P τ).1)) ∧
      ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) 1 γ (Ioo (-1 / 4) 1) ∧
      (∀ u, u ∈ Ioc (-1 / 4 : ℝ) (3 / 8) → γ u = Q.square (legStart e i u)) ∧
      (∀ u, u ∈ Ico (1 - d) 1 → γ u = (P (1 - u)).1) ∧
      ∀ u ∈ Icc (5 / 16 : ℝ) (1 - d / 2), jet (𝓡∂ (2 + 1)) γ u ∈ legJets T s i Q.threshold := by
  classical
  obtain ⟨A', hA, hA'c, hA'f⟩ := exists_stretch hT Q he i
  set A : ℝ → ℝ × ℝ × ℝ := fun u => cellCoord T s (Q.square (legStart e i u))
  have hAo : ∀ u ∈ Ioc (-1 / 4 : ℝ) (3 / 8), A u ∈ openCell := fun u hu =>
    cellCoord_mem_openCell (Q.mem_cellInterior _ (hA u hu).2)
  have hp : A (3 / 8) ∈ legRegion i Q.threshold :=
    ⟨hAo _ ⟨by norm_num, le_rfl⟩, Q.inQuarter i _ ⟨by norm_num, by norm_num⟩,
      Q.lt_height i _ ⟨by norm_num, by norm_num⟩⟩
  obtain ⟨d, hd0, hd4, hdδ, hd⟩ := exists_endPiece hg Q.threshold_lt (hp.1 i)
  set B : ℝ → ℝ × ℝ × ℝ := fun u => cellCoord T s (P (1 - u)).1
  set V : ℝ → ℝ × ℝ × ℝ := fun τ => cellVelocity T s (germVelocity P δ τ)
  set B' : ℝ → ℝ × ℝ × ℝ := fun u => -V (1 - u)
  have hin : ∀ τ ∈ Icc 0 δ, (P τ).1 ∈ T.simplex s.1 := fun τ hτ => by
    rcases hτ.1.eq_or_lt with rfl | h
    · exact hg.base ▸ cellPoint_mem s _
    · exact cellInterior_subset s (hg.mem τ ⟨h, hτ.2⟩)
  have hsub : MapsTo (fun u : ℝ => 1 - u) (Ico (1 - d) 1) (Icc 0 δ) := fun u hu =>
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hB : ∀ u ∈ Ico (1 - d) 1, HasDerivWithinAt B (B' u) (Ico (1 - d) 1) u := fun u hu => by
    have h1 := hasDerivWithinAt_germ hT hg.smooth (hsub hu) hin
    have h2 : HasDerivWithinAt (fun w : ℝ => 1 - w) (-1) (Ico (1 - d) 1) u :=
      ((hasDerivAt_id' u).const_sub 1).hasDerivWithinAt
    exact (h1.scomp u h2 hsub).congr_deriv (by simp [B', V])
  have hB'c : ContinuousOn B' (Ico (1 - d) 1) :=
    ((continuousOn_germVelocity hT (contMDiffOn_proj hg.smooth) hg.pos hin).comp
      (continuous_const.sub continuous_id).continuousOn hsub).neg
  have hBo : ∀ u ∈ Ico (1 - d) 1, B u ∈ openCell := fun u hu =>
    cellCoord_mem_openCell (hg.mem _ ⟨by linarith [hu.2], (hsub hu).2⟩)
  have hq : B (1 - d) ∈ legRegion i Q.threshold := by
    refine ⟨hBo _ ⟨le_rfl, by linarith⟩, ?_, ?_⟩ <;> simp only [B, sub_sub_cancel]
    · exact (hd d ⟨hd0.le, le_rfl⟩).1
    · exact (hd d ⟨hd0.le, le_rfl⟩).2.1
  -- connect
  set l : ℝ × ℝ × ℝ →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).comp rate
  have hlt : l (B (1 - d)) < l (A (3 / 8)) := by
    have h1 := (hd d ⟨hd0.le, le_rfl⟩).2.2
    simp only [bary, Pi.add_apply, add_lt_add_iff_left] at h1
    show rate (cellCoord T s (P (1 - (1 - d))).1) i < rate (A (3 / 8)) i
    rwa [sub_sub_cancel]
  set L : ℝ := 1 - d - 3 / 8
  have hL : 0 < L := by simp only [L]; linarith
  have ha : l (L • A' (3 / 8)) < 0 := by
    rw [map_smul, smul_eq_mul]
    exact mul_neg_of_pos_of_neg hL (hA'f _ ⟨by norm_num, le_rfl⟩)
  have hb : l (L • B' (1 - d)) < 0 := by
    rw [map_smul, smul_eq_mul]
    refine mul_neg_of_pos_of_neg hL ?_
    show rate (-V (1 - (1 - d))) i < 0
    rw [map_neg, Pi.neg_apply, neg_lt_zero]
    exact hg.rises _ (hsub ⟨le_rfl, by linarith⟩)
  obtain ⟨c, c', hc0, hc'0, hc1, hc'1, hc'c, hc⟩ := exists_connecting_curve
    (isOpen_legRegion i Q.threshold) (convex_legRegion i Q.threshold) l hp hq ha hb hlt
  set m : ℝ → ℝ × ℝ × ℝ := fun u => c ((u - 3 / 8) / L)
  set m' : ℝ → ℝ × ℝ × ℝ := fun u => L⁻¹ • c' ((u - 3 / 8) / L)
  have hmap : MapsTo (fun u => (u - 3 / 8) / L) (Icc (3 / 8) (1 - d)) (Icc 0 1) := fun u hu =>
    ⟨div_nonneg (by linarith [hu.1]) hL.le, (div_le_one hL).2 (by simp only [L]; linarith [hu.2])⟩
  have hm : ∀ u ∈ Icc (3 / 8 : ℝ) (1 - d), HasDerivAt m (m' u) u := fun u hu => by
    have h2 : HasDerivAt (fun w : ℝ => (w - 3 / 8) / L) L⁻¹ u := by
      simpa using ((hasDerivAt_id' u).sub_const (3 / 8 : ℝ)).div_const L
    exact ((hc _ (hmap hu)).1).scomp u h2
  have hm'c : ContinuousOn m' (Icc (3 / 8) (1 - d)) :=
    (hc'c.comp ((continuous_id.sub continuous_const).div_const L).continuousOn hmap).const_smul L⁻¹
  have hme : ∀ {u}, u = 1 - d → (u - 3 / 8) / L = 1 := fun {u} hu => by
    rw [hu]; exact div_self hL.ne'
  -- glue twice
  have hpd : (3 / 8 : ℝ) < 1 - d := by linarith
  obtain ⟨h1, h1c⟩ := hasDerivAt_glue (f := m) (f' := m') (g := B) (g' := B') hpd
    (show 1 - d < 1 by linarith) (fun u hu => (hm u ⟨hu.1.le, hu.2⟩).hasDerivWithinAt) hB
    (hm'c.mono Ioc_subset_Icc_self) hB'c
    (show c _ = B (1 - d) by rw [hme rfl, hc1]) (show L⁻¹ • c' _ = B' (1 - d) by
      rw [hme rfl, hc'1, smul_smul, inv_mul_cancel₀ hL.ne', one_smul])
  set N : ℝ → ℝ × ℝ × ℝ := fun u => if u ≤ 1 - d then m u else B u
  set N' : ℝ → ℝ × ℝ × ℝ := fun u => if u ≤ 1 - d then m' u else B' u
  have hN : ∀ u ∈ Ico (3 / 8 : ℝ) 1, HasDerivWithinAt N (N' u) (Ico (3 / 8) 1) u ∧
      ContinuousWithinAt N' (Ico (3 / 8) 1) u := fun u hu => by
    rcases hu.1.eq_or_lt with rfl | h
    · have hev : ∀ᶠ w in 𝓝[Ico (3 / 8 : ℝ) 1] (3 / 8), w ≤ 1 - d :=
        nhdsWithin_le_nhds (Iic_mem_nhds hpd)
      have hsub' : Icc (3 / 8) (1 - d) ∈ 𝓝[Ico (3 / 8 : ℝ) 1] (3 / 8) :=
        (hev.and self_mem_nhdsWithin).mono fun w hw => ⟨hw.2.1, hw.1⟩
      refine ⟨?_, ?_⟩
      · rw [show N' (3 / 8) = m' (3 / 8) from if_pos hpd.le]
        exact (hm _ ⟨le_rfl, hpd.le⟩).hasDerivWithinAt.congr_of_eventuallyEq
          (hev.mono fun w hw => if_pos hw) (if_pos hpd.le)
      · exact ((hm'c _ ⟨le_rfl, hpd.le⟩).mono_of_mem_nhdsWithin hsub').congr_of_eventuallyEq
          (hev.mono fun w hw => if_pos hw) (if_pos hpd.le)
    · exact ⟨(h1 u ⟨h, hu.2⟩).hasDerivWithinAt,
        (h1c.continuousAt (Ioo_mem_nhds h hu.2)).continuousWithinAt⟩
  obtain ⟨h2, h2c⟩ := hasDerivAt_glue (f := A) (f' := A') (g := N) (g' := N')
    (show (-1 / 4 : ℝ) < 3 / 8 by norm_num) (show (3 / 8 : ℝ) < 1 by norm_num)
    (fun u hu => (hA u hu).1.hasDerivWithinAt) (fun u hu => (hN u hu).1) hA'c
    (fun u hu => (hN u hu).2)
    (show A (3 / 8) = N (3 / 8) by simp [N, hpd.le, m, hc0])
    (show A' (3 / 8) = N' (3 / 8) by
      simp only [N', if_pos hpd.le, m', sub_self, zero_div, hc'0, smul_smul,
        inv_mul_cancel₀ hL.ne', one_smul])
  set C : ℝ → ℝ × ℝ × ℝ := fun u => if u ≤ 3 / 8 then A u else N u with hC
  have hNB : ∀ u ∈ Ico (1 - d) 1, N u = B u := fun u hu => by
    rcases hu.1.eq_or_lt with e' | h
    · subst e'
      show (if _ then _ else _) = _
      rw [if_pos le_rfl]
      show c _ = _
      rw [hme rfl, hc1]
    · exact if_neg (not_le.2 h)
  have hCo : ∀ u ∈ Ioo (-1 / 4 : ℝ) 1, C u ∈ openCell := fun u hu => by
    simp only [hC]
    split_ifs with h
    · exact hAo u ⟨hu.1, h⟩
    · show (if _ then _ else _) ∈ openCell
      split_ifs with h'
      · exact (hc _ (hmap ⟨(not_le.1 h).le, h'⟩)).2.1.1
      · exact hBo u ⟨(not_le.1 h').le, hu.2⟩
  have hCd : ContDiffOn ℝ 1 C (Ioo (-1 / 4) 1) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen (n := 0) isOpen_Ioo]
    refine ⟨fun u hu => (h2 u hu).differentiableAt.differentiableWithinAt, by simp,
      contDiffOn_zero.2 (h2c.congr fun u hu => (h2 u hu).deriv)⟩
  refine ⟨cellPoint T s ∘ C, d, hd0, hd4, hdδ, fun τ hτ => ⟨(hd τ hτ).1, (hd τ hτ).2.1⟩,
    ((contMDiffOn_cellPoint hT s).1.mono openCell_subset).comp hCd.contMDiffOn hCo,
    fun u hu => ?_, fun u hu => ?_, fun u hu => ?_⟩
  · show cellPoint T s (if u ≤ 3 / 8 then A u else N u) = _
    rw [if_pos hu.2]
    exact cellPoint_cellCoord (cellInterior_subset s (Q.mem_cellInterior _ (hA u hu).2))
  · show cellPoint T s (if u ≤ 3 / 8 then A u else N u) = _
    rw [if_neg (not_le.2 (hpd.trans_le hu.1)), hNB u hu]
    exact cellPoint_cellCoord (hin _ (hsub hu))
  · have huU : u ∈ Ioo (-1 / 4 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rw [jet_cellPoint_comp hT (h2 u huU) (hCo u huU)]
    refine ⟨cellPoint_mem_cellInterior s (hCo u huU), ?_, ?_⟩
    · show cellCoord T s (cellPoint T s (C u)) ∈ _
      rw [cellCoord_cellPoint s (openCell_subset (hCo u huU))]
      simp only [hC]
      split_ifs with h
      · exact ⟨hAo u ⟨by linarith [hu.1], h⟩, Q.inQuarter i u ⟨by linarith [hu.1], by linarith⟩,
          Q.lt_height i u ⟨by linarith [hu.1], by linarith⟩⟩
      · show (if _ then _ else _) ∈ _
        split_ifs with h'
        · exact (hc _ (hmap ⟨(not_le.1 h).le, h'⟩)).2.1
        · have hτ : (1 - u) ∈ Icc 0 d := ⟨by linarith [hu.2], by linarith [not_le.1 h']⟩
          exact ⟨hBo u ⟨(not_le.1 h').le, huU.2⟩, (hd _ hτ).1, (hd _ hτ).2.1⟩
    · show rate (cellVelocity T s ⟨cellPoint T s (C u), cellFrame T s (C u)
        (if u ≤ 3 / 8 then A' u else N' u)⟩) i < 0
      rw [cellVelocity_cellFrame hT s (openCell_subset (hCo u huU))]
      split_ifs with h
      · exact hA'f u ⟨by linarith [hu.1], h⟩
      · show rate (if _ then _ else _) i < 0
        split_ifs with h'
        · show rate (L⁻¹ • c' _) i < 0
          rw [map_smul, Pi.smul_apply, smul_eq_mul]
          exact mul_neg_of_pos_of_neg (inv_pos.2 hL) (hc _ (hmap ⟨(not_le.1 h).le, h'⟩)).2.2
        · show rate (-V (1 - u)) i < 0
          rw [map_neg, Pi.neg_apply, neg_lt_zero]
          exact hg.rises _ (hsub ⟨(not_le.1 h').le, huU.2⟩)

end FieldTheoryResults.Orbifold.Dual

end
