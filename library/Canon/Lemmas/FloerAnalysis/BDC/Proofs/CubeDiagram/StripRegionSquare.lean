/-
The square at a crossing is a disc.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.StripRegionSheets

/-!
# The square at a crossing

The square is a region of the surface over the equator off the circles: connected, open, and
closed off the circles.  It is the inside of a closed disc, on which the points over a straight
segment from a point of the under strand below the crossing to the end of the gap form a diameter
between the two points over that point.

## Main results

* `FloerAnalysis.BDC.StripLayout.squareSet_subset_off`,
  `FloerAnalysis.BDC.StripLayout.exists_isOpen_squareSet`,
  `FloerAnalysis.BDC.StripLayout.closure_squareSet_inter_subset`: the region.
* `FloerAnalysis.BDC.StripLayout.exists_squareDisc`: the disc and its diameters.
-/

open Set Metric Topology Bornology Manifold BranchedCover BranchedCover.BridgeModel Manifold3

noncomputable section

namespace FloerAnalysis.BDC

namespace StripModel

theorem gauge_eq_of_forall {S : Set ℂ} {z : ℂ} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ r : ℝ, 0 < r → (r⁻¹ • z ∈ S ↔ a < r)) : gauge S z = a := by
  rw [gauge_def']
  have : {r ∈ Ioi (0 : ℝ) | r⁻¹ • z ∈ S} = Ioi a := by
    ext r
    exact ⟨fun hr => (h r hr.1).1 hr.2, fun hr => ⟨ha.trans_lt hr, (h r (ha.trans_lt hr)).2 hr⟩⟩
  rw [this, csInf_Ioi]

/-- The two pieces of the square, seen from the end of the gap, have one gauge on the rays to the
under strand below the crossing and to the crossing. -/
theorem gauge_shift_eq_one {S : Set ℂ} (h1 : westInner ⊆ S) (h2 : S ⊆ squareQuad) {y : ℝ}
    (hy : y ∈ Ioc (-(2 / 5)) 0) : gauge ((endPoint + ·) ⁻¹' S) ⟨1 / 2, y⟩ = 1 := by
  refine gauge_eq_of_forall zero_le_one fun r hr => ⟨fun h => ?_, fun h => h1 ?_⟩
  · by_contra hle
    have hi : 1 ≤ r⁻¹ := one_le_inv_iff₀.2 ⟨hr, not_lt.1 hle⟩
    have := (h2 h).2.1
    simp only [endPoint, Complex.add_re, Complex.smul_re, smul_eq_mul] at this
    linarith
  · have hi : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ h
    have hi0 : 0 < r⁻¹ := inv_pos.2 hr
    rw [mem_westInner]
    simp only [endPoint, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
      smul_eq_mul, mem_Ioo]
    refine ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩ <;> nlinarith [hy.1, hy.2]

theorem closure_shift_squareQuad_subset :
    closure ((endPoint + ·) ⁻¹' squareQuad) ⊆ (endPoint + ·) ⁻¹' endBox := by
  refine subset_trans (closure_minimal (t := (endPoint + ·) ⁻¹'
    (Icc (-(3 / 4)) 0 ×ℂ Icc (-(9 / 20) : ℝ) (21 / 50))) (fun u hu => ?_)
    ((isClosed_Icc.reProdIm isClosed_Icc).preimage (continuous_const.add continuous_id))) ?_
  · obtain ⟨h1, h2, h3, h4⟩ := hu
    exact ⟨⟨h1.le, h2.le⟩, h3.le, by linarith⟩
  · rintro u ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem isBounded_shift_squareQuad : IsBounded ((endPoint + ·) ⁻¹' squareQuad) := by
  refine (((Metric.isBounded_Icc (-1 : ℝ) 1).reProdIm (Metric.isBounded_Icc (-1 : ℝ) 1))).subset
    fun u hu => ?_
  obtain ⟨h1, h2, h3, h4⟩ := hu
  simp only [endPoint, Complex.add_re, Complex.add_im, zero_add] at h1 h2 h3 h4
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem endPoint_mem_westInner : endPoint ∈ westInner :=
  mem_westInner.2 ⟨⟨by norm_num [endPoint], by norm_num [endPoint]⟩,
    ⟨by norm_num [endPoint], by norm_num [endPoint]⟩⟩

end StripModel

namespace StripLayout

open StripModel

variable {g : ℕ} {X : Type} (L : StripLayout g X) {Y : Type*} [TopologicalSpace Y]
  {π : Y → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {s : Fin 2 → C(L.data.upperOff, Y)}
  (hs : ∀ i x, π (s i x) = (x : sphere _ _)) (hne : ∀ x, s 0 x ≠ s 1 x)
  (hall : ∀ y, ∀ hy : π y ∈ L.data.upperOff, ∃ i, s i ⟨π y, hy⟩ = y) {x : X}

theorem liftSet_westOuter (i : Fin 2) :
    L.liftSet s i x (westOuter (L.turn x) (L.num x)) = L.liftSet s i x squareQuad := by
  rw [westOuter_eq, liftSet, liftSet, sdiff_sdiff, union_self]

theorem squareSet_eq : L.squareSet π s x = π ⁻¹' (L.stripPoint x '' westInner) ∪
    L.liftSet s (parity (L.num x + 1)) x squareQuad := by
  rw [squareSet, liftSet_westOuter]

include hs in
theorem exists_mem_of_mem_squareSet {y : Y} (hy : y ∈ L.squareSet π s x) :
    ∃ z ∈ squareQuad, π y = L.stripPoint x z ∧
      (z ∈ westInner ∨ y = L.onSheet s (parity (L.num x + 1)) x z) := by
  rw [squareSet_eq] at hy
  rcases hy with ⟨z, hz, e⟩ | hy
  · exact ⟨z, westInner_subset_squareQuad hz, e.symm, Or.inl hz⟩
  · obtain ⟨z, hz, -, e, e'⟩ := L.exists_mem_of_mem_liftSet hs squareQuad_subset_coreBox hy
    exact ⟨z, hz, e, Or.inr e'⟩

include hs in
theorem pole_notMem_squareSet : s 0 ⟨pole, L.pole_mem_upperOff⟩ ∉ L.squareSet π s x := fun h => by
  obtain ⟨z, -, e, -⟩ := L.exists_mem_of_mem_squareSet hs h
  rw [hs] at e
  exact equatorPoint_ne_pole _ e.symm

variable {root : X} {α β : Fin g → Circle → Y} (hc : L.IsStripCircles π root s α β)

include hs hne hc in
/-- **The square misses the circles.** -/
theorem squareSet_subset_off : L.squareSet π s x ⊆
    π ⁻¹' equator \ ((⋃ a, range (α a)) ∪ ⋃ a, range (β a)) := fun y hy => by
  obtain ⟨z, hz, hπz, hsheet⟩ := L.exists_mem_of_mem_squareSet hs hy
  refine ⟨show π y ∈ equator from hπz ▸ L.stripPoint_mem_equator x z,
    L.notMem_circles hc (squareQuad_subset_coreBox hz) hπz hz.2.1.ne
      (fun _ => by linarith [hz.2.1]) (fun hr he => ?_)
      fun hr => absurd (squareQuad_subset_inside hz) hr.2⟩
  rcases hsheet with h | h
  · exact hr.2 (westInner_subset_inside h)
  · exact L.onSheet_ne hne (L.mem_offSet_of_upperRim hr) (L.num x) (he.symm.trans h)

include hs hne hall in
/-- **The square is open in the surface over the equator.** -/
theorem exists_isOpen_squareSet [T2Space Y] (hcont : Continuous π) :
    ∃ V, IsOpen V ∧ L.squareSet π s x = V ∩ π ⁻¹' equator := by
  obtain ⟨V, hV, hVe⟩ := L.exists_preimage_stripPoint isOpen_westInner x
  obtain ⟨V', hV', hV'e⟩ := L.isOpen_liftSet hs hne hall hcont (x := x) squareQuad_subset_coreBox
    isOpen_squareQuad (L.num x + 1)
  refine ⟨π ⁻¹' V ∪ V', (hV.preimage hcont).union hV', ?_⟩
  rw [squareSet_eq, hV'e, hVe, preimage_inter, union_inter_distrib_right]

include hs hne hall hc in
/-- **The square is closed off the circles.** -/
theorem closure_squareSet_inter_subset [T2Space Y] (hcont : Continuous π) :
    closure (L.squareSet π s x) ∩ (π ⁻¹' equator \ ((⋃ a, range (α a)) ∪ ⋃ a, range (β a))) ⊆
      L.squareSet π s x := by
  rintro y ⟨hy, -, hoff⟩
  rw [squareSet_eq] at hy ⊢
  have hlift : ∀ z ∈ squareQuad, z ∈ L.offSet x → y = L.onSheet s (parity (L.num x + 1)) x z →
      y ∈ L.liftSet s (parity (L.num x + 1)) x squareQuad := fun z hz hzo h =>
    ⟨z, ⟨hz, L.notMem_upperSet_of_offSet (squareQuad_subset_coreBox hz) hzo⟩, h.symm⟩
  have hcross : ∀ z, π y = L.stripPoint x z →
      z ∈ lowerArc (L.turn x) (.cross : LowerRole (L.num x)) → False := fun z e hz =>
    hoff (L.mem_circles_of_lowerArc hc (Or.inl rfl) e hz)
  rw [closure_union] at hy
  rcases hy with hy | hy
  · obtain ⟨z, hz, hπz⟩ := L.exists_mem_closure_of_mem_closure hcont
      (isBounded_coreBox.subset (westInner_subset_squareQuad.trans squareQuad_subset_coreBox))
      (P := π ⁻¹' (L.stripPoint x '' westInner)) (fun p ⟨a, ha, e⟩ => ⟨a, ha, e.symm⟩) hy
    rcases closure_westInner_cases (e := L.turn x) (n := L.num x) hz with h | h | h
    · exact Or.inl ⟨z, h, hπz.symm⟩
    · exact absurd h (hcross z hπz)
    have hzo := L.mem_offSet_of_upperRim h
    rcases L.eq_onSheet_or hall hπz hzo (L.num x) with h' | h'
    · exact absurd (L.mem_circles_of_upperRim hc (by simp) hπz h h') hoff
    rcases closure_squareQuad_cases (e := L.turn x) (n := L.num x)
      (closure_mono westInner_subset_squareQuad hz) with h'' | h'' | h''
    · exact Or.inr (hlift z h'' hzo h')
    · exact absurd h'' (hcross z hπz)
    · exact absurd (L.mem_circles_of_upperRim hc (by simp) hπz h'' h') hoff
  · obtain ⟨z, hz, hπz⟩ := L.exists_mem_closure_of_mem_closure hcont
      (isBounded_coreBox.subset squareQuad_subset_coreBox)
      (P := L.liftSet s (parity (L.num x + 1)) x squareQuad) (fun p hp => by
        obtain ⟨a, ha, -, e, -⟩ := L.exists_mem_of_mem_liftSet hs squareQuad_subset_coreBox hp
        exact ⟨a, ha, e⟩) hy
    have hsheet := fun hzo => L.eq_onSheet_of_mem_closure hs hne hall hcont
      squareQuad_subset_coreBox hy hπz hzo
    rcases closure_squareQuad_cases (e := L.turn x) (n := L.num x) hz with h | h | h
    · by_cases hzo : z ∈ L.offSet x
      · exact Or.inr (hlift z h hzo (hsheet hzo))
      · refine Or.inl ⟨z, ?_, hπz.symm⟩
        have hb := squareQuad_subset_coreBox h
        obtain ⟨h0, h1, -⟩ := (mem_upperSet_iff_of_coreBox hb).1 (not_not.1 fun hu =>
          hzo ((L.stripPoint_mem_upperOff_iff (coreBox_subset_strip hb)).2 hu))
        exact mem_westInner.2 ⟨⟨by linarith, h.2.1⟩, by rw [h0]; norm_num, by rw [h0]; norm_num⟩
    · exact absurd h (hcross z hπz)
    · exact absurd (L.mem_circles_of_upperRim hc (by simp) hπz h
        (hsheet (L.mem_offSet_of_upperRim h))) hoff

variable [T2Space Y] (hπ : IsDoubleBranchedCover π L.data.carrier)

include hs hne hall hπ in
/-- **The square is the inside of a disc.**  For a point of the under strand below the crossing
the points over the segment from it to the end of the gap form an arc in the disc between the two
points over it, inside the square but for its ends. -/
theorem exists_squareDisc (x : X) : ∃ F : closedBall (0 : ℂ) 1 → Y, IsEmbedding F ∧
    F '' {v | ‖(v : ℂ)‖ < 1} = L.squareSet π s x ∧ range F = closure (L.squareSet π s x) ∧
    ∀ y ∈ Ioo (-(2 / 5) : ℝ) 0, ∃ γ : ℝ → Y, ContinuousOn γ (Icc 0 1) ∧ InjOn γ (Icc 0 1) ∧
      π ⁻¹' (L.stripPoint x '' segment ℝ ⟨0, y⟩ endPoint) = γ '' Icc 0 1 ∧
      γ '' Icc 0 1 ⊆ range F ∧ (∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ L.squareSet π s x) ∧
      γ 0 = L.onSheet s (parity (L.num x)) x ⟨0, y⟩ ∧
      γ 1 = L.onSheet s (parity (L.num x + 1)) x ⟨0, y⟩ := by
  classical
  obtain ⟨G, k, hG, hk, hkr, hray, hGp, hGr, hoff, hsheet⟩ := L.exists_endChart hs hne hall hπ x
  set n := L.num x
  let A : Set ℂ := (endPoint + ·) ⁻¹' westInner
  let B : Set ℂ := (endPoint + ·) ⁻¹' squareQuad
  have hA : Convex ℝ A := convex_westInner.translate_preimage_right endPoint
  have hB : Convex ℝ B := convex_squareQuad.translate_preimage_right endPoint
  have hAo : IsOpen A := isOpen_westInner.preimage (continuous_const.add continuous_id)
  have hBo : IsOpen B := isOpen_squareQuad.preimage (continuous_const.add continuous_id)
  have hA0 : (0 : ℂ) ∈ A := by simpa [A] using endPoint_mem_westInner
  have hAB : A ⊆ B := preimage_mono westInner_subset_squareQuad
  have hB0 : (0 : ℂ) ∈ B := hAB hA0
  have hBb : IsBounded B := isBounded_shift_squareQuad
  have hAb : IsBounded A := hBb.subset hAB
  have hBK := closure_shift_squareQuad_subset
  have hg : ∀ y ∈ Ioc (-(2 / 5) : ℝ) 0, gauge A ⟨1 / 2, y⟩ = 1 ∧ gauge B ⟨1 / 2, y⟩ = 1 :=
    fun y hy => ⟨gauge_shift_eq_one Subset.rfl westInner_subset_squareQuad hy,
      gauge_shift_eq_one westInner_subset_squareQuad Subset.rfl hy⟩
  have hab : gauge A 1 = gauge B 1 := by
    have h := hg 0 ⟨by norm_num, le_rfl⟩
    rw [show (⟨1 / 2, 0⟩ : ℂ) = (1 / 2 : ℝ) • (1 : ℂ) from
      Complex.ext (by simp) (by simp)] at h
    rw [gauge_smul_of_nonneg (by norm_num), gauge_smul_of_nonneg (by norm_num), smul_eq_mul,
      smul_eq_mul] at h
    linarith [h.1, h.2]
  obtain ⟨W, hWc, hWi, hW, hWsurj⟩ := exists_doubledDisc hA hAo hA0 hAb hB hBo hB0 hBb
    ((closure_mono hAB).trans hBK) hBK hab hk hkr hray
  let pos : ℂ → ℂ := fun w => endPoint + k (w ^ 2)
  let F : closedBall (0 : ℂ) 1 → Y := fun v => G (W v)
  have hFc : Continuous F := hG.continuous.comp (continuousOn_iff_continuous_domRestrict.1 hWc)
  have hFe : IsEmbedding F := (hFc.isClosedEmbedding fun u v h =>
    Subtype.ext (hWi u.2 v.2 (hG.injective h))).isEmbedding
  have hWd : ∀ v : closedBall (0 : ℂ) 1, pos (W v) = endPoint + doubledGauge A B v := fun v => by
    show endPoint + k _ = _
    rw [(hW v v.2).1]
  have hreal : ∀ w : ℂ, w.im = 0 → (pos w).im = 0 ∧ -(1 / 2) ≤ (pos w).re := fun w hw => by
    obtain ⟨a, ha, e⟩ := hray (w ^ 2)
    simp only [pos, e]
    simp only [endPoint, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
      smul_eq_mul, pow_two, Complex.mul_re, Complex.mul_im, hw]
    exact ⟨by ring, by nlinarith [mul_nonneg ha.le (mul_self_nonneg w.re)]⟩
  have himage : F '' {v | ‖(v : ℂ)‖ < 1} = L.squareSet π s x := by
    rw [squareSet_eq]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨v, hv, rfl⟩
      have hmem := doubledGauge_mem hA hAo hA0 hAb hB hBo hB0 hBb (v := (v : ℂ)) hv
      split_ifs at hmem with hi
      · exact Or.inl ⟨_, hmem, (congrArg (L.stripPoint x) (hWd v)).symm.trans (hGp _).symm⟩
      · have hi' : (W v).im < 0 := not_le.1 fun h => hi ((hW v v.2).2.1 h)
        refine Or.inr ⟨pos (W v), ⟨?_, L.notMem_upperSet_of_offSet ?_ (hoff _ hi'.ne)⟩,
          ((hsheet _).2 hi').symm⟩
        · rw [hWd]; exact hmem
        · rw [hWd]; exact squareQuad_subset_coreBox hmem
    · have hsub : squareQuad ⊆ endBox := fun z hz => by
        have := hBK (subset_closure (show z - endPoint ∈ B by simpa [B] using hz))
        simpa using this
      have hsurj : ∀ w, pos w ∈ westInner ∨ w.im < 0 ∧ pos w ∈ squareQuad →
          G w ∈ F '' {v | ‖(v : ℂ)‖ < 1} := fun w hw => by
        obtain ⟨v, hv, e⟩ := hWsurj w (by
          split_ifs with hi
          · exact hw.resolve_right fun h => absurd hi (not_le.2 h.1)
          · exact hw.elim (fun h => hAB h) And.right)
        exact ⟨⟨v, ball_subset_closedBall hv⟩, mem_ball_zero_iff.1 hv, by simp only [F, e]⟩
      rintro y (⟨z, hz, e⟩ | hy)
      · obtain ⟨w, rfl⟩ : y ∈ range G :=
          hGr.ge ⟨z, hsub (westInner_subset_squareQuad hz), e⟩
        have hzw : z = pos w := (L.isEmbedding_stripPoint x).injective (e.trans (hGp w))
        exact hsurj w (Or.inl (hzw ▸ hz))
      · obtain ⟨z, hz, hzo, e, e'⟩ := L.exists_mem_of_mem_liftSet hs squareQuad_subset_coreBox hy
        obtain ⟨w, rfl⟩ : y ∈ range G := hGr.ge ⟨z, hsub hz, e.symm⟩
        have hzw : pos w = z := (L.isEmbedding_stripPoint x).injective ((hGp w).symm.trans e)
        refine hsurj w (Or.inr ⟨not_le.1 fun hi => ?_, hzw ▸ hz⟩)
        rcases hi.eq_or_lt with h | h
        · obtain ⟨h0, h1⟩ := hreal w h.symm
          rw [hzw] at h0 h1
          exact L.notMem_upperSet_of_offSet (squareQuad_subset_coreBox hz) hzo
            ((mem_upperSet_iff_of_coreBox (squareQuad_subset_coreBox hz)).2
              ⟨h0, h1, by linarith [hz.2.1]⟩)
        · refine L.onSheet_ne hne hzo n ?_
          have h' := (hsheet w).1 h
          rw [show endPoint + k (w ^ 2) = z from hzw] at h'
          exact h'.symm.trans e'
  refine ⟨F, hFe, himage, Subset.antisymm ?_ ?_, fun y hy => ?_⟩
  · have hdense : closure {v : closedBall (0 : ℂ) 1 | ‖(v : ℂ)‖ < 1} = univ := by
      refine eq_univ_of_forall fun v => ?_
      rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image]
      have : Subtype.val '' {v : closedBall (0 : ℂ) 1 | ‖(v : ℂ)‖ < 1} = ball (0 : ℂ) 1 := by
        ext u
        exact ⟨fun ⟨v, hv, e⟩ => e ▸ mem_ball_zero_iff.2 hv,
          fun hu => ⟨⟨u, ball_subset_closedBall hu⟩, mem_ball_zero_iff.1 hu, rfl⟩⟩
      rw [this, closure_ball _ one_ne_zero]
      exact v.2
    rw [← himage, ← image_univ, ← hdense]
    exact image_closure_subset_closure_image hFc
  · rw [← himage]
    exact closure_minimal (image_subset_range _ _) (isCompact_range hFc).isClosed
  -- the diameter
  set p : ℂ := ⟨1 / 2, y⟩
  obtain ⟨hgA, hgB⟩ := hg y ⟨hy.1, hy.2.le⟩
  have hp0 : p ≠ 0 := fun h => hy.2.ne (by simpa [p] using congrArg Complex.im h)
  have hpn : 0 < ‖p‖ := norm_pos_iff.2 hp0
  obtain ⟨v₀, hv₀, hv₀i⟩ : ∃ v₀ : ℂ, v₀ ^ 2 = ‖p‖⁻¹ • p ∧ 0 < v₀.im := by
    obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (‖p‖⁻¹ • p) two_pos
    rcases lt_trichotomy v.im 0 with h | h | h
    · exact ⟨-v, by rw [neg_sq, hv], by simpa using h⟩
    · have hi := congrArg Complex.im hv
      rw [pow_two, Complex.mul_im, h, mul_zero, zero_mul, add_zero, Complex.smul_im,
        smul_eq_mul] at hi
      have hpy : p.im = y := rfl
      have := mul_neg_of_pos_of_neg (inv_pos.2 hpn) hy.2
      rw [hpy] at hi
      linarith
    · exact ⟨v, hv, h⟩
  have hv₀n : ‖v₀‖ = 1 := by
    have h := congrArg norm hv₀
    rw [norm_pow, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpn.ne'] at h
    nlinarith [norm_nonneg v₀]
  have hend : endPoint + p = ⟨0, y⟩ :=
    Complex.ext (by norm_num [p, endPoint]) (by simp [p, endPoint])
  have hmem : ∀ r : ℝ, |r| ≤ 1 → r • v₀ ∈ closedBall (0 : ℂ) 1 := fun r hr => by
    rw [mem_closedBall_zero_iff, norm_smul, hv₀n, mul_one]
    exact hr
  have hD : ∀ r : ℝ, doubledGauge A B (r • v₀) = r ^ 2 • p := fun r => by
    have hsq : (r • v₀) ^ 2 = (r ^ 2 * ‖p‖⁻¹) • p := by rw [smul_pow, hv₀, smul_smul]
    have key : ∀ S : Set ℂ, gauge S p = 1 →
        gaugeRescale (ball 0 1) S ((r • v₀) ^ 2) = r ^ 2 • p := fun S hS => by
      rw [hsq, gaugeRescale_smul _ _ (by positivity), gaugeRescale_def, gauge_ball_one, hS,
        div_one, smul_smul, mul_assoc, inv_mul_cancel₀ hpn.ne', mul_one]
    rw [doubledGauge]
    split_ifs
    exacts [key A hgA, key B hgB]
  have hfib : ∀ r : ℝ, ∀ hr : |r| ≤ 1, pos (W (r • v₀)) = endPoint + r ^ 2 • p := fun r hr => by
    rw [hWd ⟨_, hmem r hr⟩, hD]
  have hsign : ∀ r : ℝ, ∀ hr : |r| ≤ 1,
      (0 < r → F ⟨_, hmem r hr⟩ = L.onSheet s (parity n) x (endPoint + r ^ 2 • p)) ∧
      (r < 0 → F ⟨_, hmem r hr⟩ = L.onSheet s (parity (n + 1)) x (endPoint + r ^ 2 • p)) := by
    intro r hr
    have hiff := (hW (r • v₀) (hmem r hr)).2
    simp only [Complex.smul_im, smul_eq_mul] at hiff
    have hne0 : r ≠ 0 → (W (r • v₀)).im ≠ 0 := fun hr0 h => by
      have h0 := (hreal _ h).1
      rw [hfib r hr] at h0
      simp only [Complex.add_im, Complex.smul_im, smul_eq_mul, endPoint, p, zero_add] at h0
      exact mul_ne_zero (pow_ne_zero 2 hr0) hy.2.ne h0
    constructor <;> intro hr0
    · rw [← hfib r hr]
      exact (hsheet _).1 (lt_of_le_of_ne (hiff.2 (mul_pos hr0 hv₀i).le) (hne0 hr0.ne').symm)
    · rw [← hfib r hr]
      exact (hsheet _).2 (not_le.1 fun h => absurd (hiff.1 h)
        (not_le.2 (mul_neg_of_neg_of_pos hr0 hv₀i)))
  have habs : ∀ t ∈ Icc (0 : ℝ) 1, |1 - 2 * t| ≤ 1 := fun t ht =>
    abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
  let γ : ℝ → Y := fun t => G (W ((1 - 2 * t) • v₀))
  have hγ : ∀ t, ∀ ht : t ∈ Icc (0 : ℝ) 1, γ t = F ⟨_, hmem _ (habs t ht)⟩ := fun _ _ => rfl
  have hseg : segment ℝ (⟨0, y⟩ : ℂ) endPoint = (fun θ : ℝ => endPoint + θ • p) '' Icc 0 1 := by
    rw [segment_symm, segment_eq_image', ← hend, add_sub_cancel_left]
  have hrange : γ '' Icc 0 1 ⊆ range F := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨_, (hγ t ht).symm⟩
  refine ⟨γ, hG.continuous.comp_continuousOn (hWc.comp (Continuous.continuousOn (by fun_prop))
    fun t ht => hmem _ (habs t ht)), fun t ht t' ht' h => ?_, Subset.antisymm ?_ ?_, hrange,
    fun t ht => ?_, ?_, ?_⟩
  · have := hWi (hmem _ (habs t ht)) (hmem _ (habs t' ht')) (hG.injective h)
    have := smul_left_injective ℝ (fun h0 => by simp [h0] at hv₀i : v₀ ≠ 0) this
    linarith
  · rintro w ⟨z, hz, e⟩
    rw [hseg] at hz
    obtain ⟨θ, hθ, rfl⟩ := hz
    have hr : |√θ| ≤ 1 := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_one.2 hθ.2
    have ht : ∀ u : ℝ, |u| ≤ 1 → (1 - u) / 2 ∈ Icc (0 : ℝ) 1 := fun u hu =>
      ⟨by linarith [(abs_le.1 hu).2], by linarith [(abs_le.1 hu).1]⟩
    have hγ' : ∀ u : ℝ, ∀ hu : |u| ≤ 1, γ ((1 - u) / 2) = F ⟨_, hmem u hu⟩ := fun u hu => by
      show G (W _) = G (W _)
      rw [show 1 - 2 * ((1 - u) / 2) = u by ring]
    rcases hθ.1.eq_or_lt with h | h
    · refine ⟨(1 - 0) / 2, ht 0 (by simp), ?_⟩
      rw [hγ' 0 (by simp)]
      obtain ⟨y', -, huniq⟩ := existsUnique_of_mem hπ
        (show L.stripPoint x (endPoint + (0 : ℝ) • p) ∈ L.data.carrier by
          rw [zero_smul, add_zero]
          exact (L.data.equatorPoint_mem_carrier_iff g.succ_pos _).2
            (L.dir_place_lowerEnd_mem_points x .gap true))
      refine (huniq _ ?_).trans (huniq _ ?_).symm
      · show π (G (W _)) = _
        rw [hGp]
        exact congrArg _ ((hfib 0 (by simp)).trans (by norm_num))
      · rw [h]
        exact e.symm
    · have hz : endPoint + θ • p ∈ L.offSet x := by
        have := hfib (√θ) hr
        rw [Real.sq_sqrt hθ.1] at this
        rw [← this]
        refine hoff _ fun h0 => ?_
        have h0' := (hreal _ h0).1
        rw [this] at h0'
        simp [endPoint, p, h.ne', hy.2.ne] at h0'
      rcases L.eq_onSheet_or hall e.symm hz n with h' | h'
      · refine ⟨_, ht _ hr, (hγ' _ hr).trans ?_⟩
        rw [(hsign _ hr).1 (Real.sqrt_pos.2 h), Real.sq_sqrt hθ.1, h']
      · refine ⟨_, ht (-√θ) (by rwa [abs_neg]), (hγ' _ (by rwa [abs_neg])).trans ?_⟩
        rw [(hsign _ (by rwa [abs_neg])).2 (neg_neg_of_pos (Real.sqrt_pos.2 h)), neg_sq,
          Real.sq_sqrt hθ.1, h']
  · rintro _ ⟨t, ht, rfl⟩
    have h1 : (1 - 2 * t) ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    refine ⟨endPoint + (1 - 2 * t) ^ 2 • p, hseg ▸ ⟨_, ⟨sq_nonneg _, h1⟩, rfl⟩, ?_⟩
    show _ = π (G _)
    rw [hGp]
    exact congrArg _ (hfib _ (habs t ht)).symm
  · rw [← himage]
    refine ⟨_, ?_, (hγ t ⟨ht.1.le, ht.2.le⟩).symm⟩
    show ‖(1 - 2 * t) • v₀‖ < 1
    rw [norm_smul, hv₀n, mul_one]
    exact abs_lt.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · rw [hγ 0 ⟨le_rfl, zero_le_one⟩, (hsign _ (habs 0 ⟨le_rfl, zero_le_one⟩)).1 (by norm_num)]
    norm_num [hend]
  · rw [hγ 1 ⟨zero_le_one, le_rfl⟩, (hsign _ (habs 1 ⟨zero_le_one, le_rfl⟩)).2 (by norm_num)]
    norm_num [hend]

include hs hne hall hπ in
theorem isPreconnected_squareSet (x : X) : IsPreconnected (L.squareSet π s x) := by
  obtain ⟨F, hF, himage, -⟩ := L.exists_squareDisc hs hne hall hπ x
  rw [← himage]
  refine IsPreconnected.image ?_ _ hF.continuous.continuousOn
  refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
  have : Subtype.val '' {v : closedBall (0 : ℂ) 1 | ‖(v : ℂ)‖ < 1} = ball (0 : ℂ) 1 := by
    ext u
    exact ⟨fun ⟨v, hv, e⟩ => e ▸ mem_ball_zero_iff.2 hv,
      fun hu => ⟨⟨u, ball_subset_closedBall hu⟩, mem_ball_zero_iff.1 hu, rfl⟩⟩
  rw [this]
  exact (convex_ball _ _).isPreconnected

end StripLayout

end FloerAnalysis.BDC

end
