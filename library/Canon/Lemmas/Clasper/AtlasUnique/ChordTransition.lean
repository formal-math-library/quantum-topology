/-
The transition between two atlases around the middle of a chord and along a band.
-/
import Canon.Lemmas.Clasper.AtlasUnique.DiscTransition

/-!
# Transitions across chords and along bands

Two atlases are aligned at a constituent when their transition on its piece fixes all corners
with positive Jacobian.  Then around the inner part of each of its chords the transition, read in
the coordinates of the band, is a map of the plane which keeps the two sides of the chord.

## Main definitions and results

* `Clasper.Aligned`: aligned atlases.
* `Clasper.IsAtlas.exists_chordTransition`, `Clasper.IsAtlas.exists_bandTransition`.
-/

open Set Function Filter Metric Manifold
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace Clasper

variable {nl nd nn : ℕ} {M : Type*}

/-- The atlases `χ`, `χ'` are aligned at the constituent `c`: on its piece their transition has
positive Jacobian, keeps the rim and fixes the six corners; near the piece it is the only
transition. -/
def Aligned (χ χ' : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M) (c : Fin nl ⊕ Fin nd ⊕ Fin nn) :
    Prop :=
  ∃ (U : Set ℂ) (φ : ℂ → ℂ), IsOpen U ∧ piecePlane c ⊆ U ∧ ContDiffOn ℝ ∞ φ U ∧ InjOn φ U ∧
    (∀ z ∈ U, 0 < (fderiv ℝ φ z).det) ∧ φ '' piecePlane c = piecePlane c ∧
    φ '' (interior discPlane \ holePlane c) = interior discPlane \ holePlane c ∧
    MapsTo φ (frontier discPlane) (frontier discPlane) ∧
    (∀ z ∈ piecePlane c, χ c (0, φ z) = χ' c (0, z)) ∧
    (∀ z ∈ U, ∀ p ∈ coreDomain c, χ c p = χ' c (0, z) → φ z = p.2) ∧
    ∀ i, φ (discShape.pt i (discShape.lo i)) = discShape.pt i (discShape.lo i) ∧
      φ (discShape.pt i (discShape.hi i)) = discShape.pt i (discShape.hi i)

/-- Band coordinates at height `0`, in the plane of the chart at slot `k`. -/
def bandLine (k : Fin 3) (z : ℂ) : ℂ := slotDir k * (z + 13 / 5)

/-- A point of the plane of a band, read in the plane of the constituent at the band. -/
theorem slotRot_bandShift_zero (k : Fin 3) (z : ℂ) :
    slotRot k (bandShift (0, z)) = (0, bandLine k z) := rfl

/-- The coordinate towards a slot of a point given in the coordinates of the band there. -/
theorem slotCoord_bandLine (k : Fin 3) (z : ℂ) : slotCoord k (bandLine k z) = z.re + 13 / 5 := by
  simp [bandLine, slotCoord_mul_self]

/-- Band coordinates determine the point of the plane. -/
theorem bandLine_injective (k : Fin 3) : Injective (bandLine k) := fun _ _ h =>
  add_right_cancel (mul_left_cancel₀ (Complex.exp_ne_zero _) h)

/-- A point short of a chord, near its inner part, lies on the piece. -/
theorem bandLine_mem_piecePlane {c : Fin nl ⊕ Fin nd ⊕ Fin nn} {k : Fin 3} {z : ℂ}
    (h0 : ‖bandLine k z‖ < 29 / 10) (h1 : 1 / 2 < ‖bandLine k z‖)
    (h2 : ∀ j, j ≠ k → slotCoord j (bandLine k z) < 2) (h : z.re ≤ -(3 / 5)) :
    bandLine k z ∈ piecePlane c := by
  have hd : bandLine k z ∈ discPlane := ⟨h0.le, fun j => by
    rcases eq_or_ne j k with rfl | hj
    · rw [slotCoord_bandLine]; linarith
    · exact (h2 j hj).le⟩
  rcases c with l | d | v
  · exact ⟨hd, fun hb => (mem_ball_zero_iff.1 hb).not_gt h1⟩
  all_goals exact hd

/-- The inner points of a chord. -/
theorem bandLine_chord (k : Fin 3) {t : ℝ} (ht : |t| < 21 / 10) :
    ‖bandLine k ⟨-(3 / 5), t⟩‖ < 29 / 10 ∧ 1 / 2 < ‖bandLine k ⟨-(3 / 5), t⟩‖ ∧
      ∀ j, j ≠ k → slotCoord j (bandLine k ⟨-(3 / 5), t⟩) < 2 := by
  have e : bandLine k ⟨-(3 / 5), t⟩ = slotDir k * ((2 : ℂ) + t * Complex.I) := by
    unfold bandLine
    congr 1
    apply Complex.ext <;> simp
    norm_num
  rw [e]
  obtain ⟨-, h1, h2, h3⟩ := chordPoint_coords (k := k) ht.le
  have h4 := abs_slotCoord_le k (slotDir k * ((2 : ℂ) + t * Complex.I))
  rw [h2, abs_two] at h4
  exact ⟨h1 ht, by linarith, fun j hj => (h3 j hj).2⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M} {γ γ' : Set M}
  {ne : ℕ} {leaf : Fin nl → Set M}
  {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M} {edge : Fin ne → Set M}
  {ends ends' : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist twist' : Fin ne → Bool}
  {χ χ' : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

omit [FiniteDimensional ℝ E] in
/-- The chart of a band is smooth on the box around the band. -/
theorem IsAtlas.contMDiffOn_bandChart (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℂ) I ∞ (bandChart χ x) bandBox :=
  (h.1 _).comp ((contDiff_slotRot _).comp contDiff_bandShift).contMDiff.contMDiffOn
    fun _ hb => slotRot_bandShift_mem_chartDomain x hb

omit [FiniteDimensional ℝ E] in
/-- The chart of a band preserves orientation on the box around the band. -/
theorem IsAtlas.preservesAt_bandChart (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) {b : ℝ × ℂ} (hb : b ∈ bandBox) :
    Manifold.Orientation.PreservesAt
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
            Manifold3.stdOrientationRealComplex) o (bandChart χ x) b := by
  have hq := slotRot_bandShift_mem_chartDomain x hb
  have h1 : Manifold.Orientation.PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      (slotRot (endSlot x) ∘ bandShift) b := by
    refine (preservesAt_slotRot _ _).comp ?_
      ((contDiff_slotRot _).contMDiff.mdifferentiableAt (by simp))
      (contDiff_bandShift.contMDiff.mdifferentiableAt (by simp))
    refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
    have hd : HasFDerivAt bandShift (ContinuousLinearMap.id ℝ (ℝ × ℂ)) b :=
      (hasFDerivAt_id b).add_const ((0 : ℝ), (13 / 5 : ℂ)) |>.congr_of_eventuallyEq
        (Eventually.of_forall fun y => Prod.ext (by simp [bandShift]) (by simp [bandShift]))
    rw [hd.fderiv]
    simp [ContinuousLinearMap.det]
  exact Manifold.Orientation.PreservesAt.comp (f := slotRot (endSlot x) ∘ bandShift)
    (g := χ (endConstituent x)) (h.2.1 _ _ hq).2 h1
    (((h.1 _).contMDiffAt ((isOpen_chartDomain _).mem_nhds hq)).mdifferentiableAt (by simp))
    (((contDiff_slotRot _).comp contDiff_bandShift).contMDiff.mdifferentiableAt (by simp))

/-- **The transition around the inner part of a chord.** -/
theorem IsAtlas.exists_chordTransition (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (h' : IsAtlas o γ' leaf diskLeaf node edge ends' twist' χ')
    (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) (he : (ends' x).1 = (ends x).1)
    (hal : Aligned χ χ' (endConstituent x)) :
    ∃ (V : Set ℂ) (ψ : ℂ → ℂ), IsOpen V ∧ (∀ t : ℝ, |t| < 21 / 10 → (⟨-(3 / 5), t⟩ : ℂ) ∈ V) ∧
      ContDiffOn ℝ ∞ ψ V ∧
      (∀ z ∈ V, ((0 : ℝ), z) ∈ bandBox ∧ z.re < 0 ∧ |z.im| < 21 / 10 ∧ ((0 : ℝ), ψ z) ∈ bandBox ∧
        (ψ z).re < 0 ∧ bandChart χ x (0, ψ z) = bandChart χ' x (0, z) ∧
        0 < (fderiv ℝ ψ z).det ∧ ((ψ z).re = -(3 / 5) ↔ z.re = -(3 / 5))) ∧
      ∃ u u' : ℝ → ℝ, StrictMonoOn u (Ioo (-(21 / 10)) (21 / 10)) ∧
        ∀ t : ℝ, |t| < 21 / 10 → |u t| < 21 / 10 ∧ ψ ⟨-(3 / 5), t⟩ = ⟨-(3 / 5), u t⟩ ∧ 0 < u' t ∧
          fderiv ℝ ψ ⟨-(3 / 5), t⟩ Complex.I = u' t • Complex.I := by
  obtain ⟨U, φ, hU, hAU, hφ, hinj, hdet, hA, -, hfr, heq, -, hfix⟩ := hal
  obtain ⟨c, hc⟩ : ∃ c, endConstituent x = c := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, endSlot x = k := ⟨_, rfl⟩
  have hchart : ∀ (χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M) z,
      bandChart χ x (0, z) = χ c (0, bandLine k z) := fun χ z => by
    rw [← hc, ← hk]; rfl
  rw [hc] at hAU hA heq
  -- the transition in band coordinates
  let W : Set (ℝ × ℂ) := bandBox ∩ {b | b.2.re < 0}
  have hW : IsOpen W := isOpen_bandBox.inter
    (isOpen_lt (Complex.continuous_re.comp continuous_snd) continuous_const)
  obtain ⟨F, hD, hF, hFp, hFu⟩ := exists_spaceTransition (q := bandChart χ x)
    (q' := bandChart χ' x) hW ((h.contMDiffOn_bandChart x).mono inter_subset_left)
    (fun b hb => h.preservesAt_bandChart x hb.1) ((h.injOn_bandChart x).mono inter_subset_left)
    hW ((h'.contMDiffOn_bandChart x).mono inter_subset_left)
    (fun b hb => h'.preservesAt_bandChart x hb.1)
  -- where the map of the plane is considered
  let V₀ : Set ℂ := (fun z : ℂ => ((0 : ℝ), z)) ⁻¹'
      (W ∩ bandChart χ' x ⁻¹' (bandChart χ x '' W)) ∩
    ({z | |z.im| < 21 / 10} ∩ ({z | ‖bandLine k z‖ < 29 / 10} ∩ ({z | 1 / 2 < ‖bandLine k z‖} ∩
      ⋂ j : Fin 3, {z | j ≠ k → slotCoord j (bandLine k z) < 2})))
  have hLc : Continuous (bandLine k) := continuous_const.mul (continuous_id.add continuous_const)
  have hV₀ : IsOpen V₀ := by
    refine (hD.preimage (by fun_prop)).inter ((isOpen_lt Complex.continuous_im.abs
      continuous_const).inter ((isOpen_lt hLc.norm continuous_const).inter
      ((isOpen_lt continuous_const hLc.norm).inter (isOpen_iInter_of_finite fun j => ?_))))
    rcases eq_or_ne j k with rfl | hj
    · simp
    · simpa [hj] using isOpen_lt ((slotCoord j).continuous.comp hLc) continuous_const
  let ψ : ℂ → ℂ := fun z => (F (0, z)).2
  have hψ : ContDiffOn ℝ ∞ ψ V₀ := contDiff_snd.comp_contDiffOn
    (hF.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun z hz => hz.1)
  -- on the side of the piece
  have hbox : ∀ z : ℂ, z.re ≤ -(3 / 5) → bandLine k z ∈ piecePlane c →
      |z.im| < 11 / 5 → -(9 / 10) < z.re → ((0 : ℝ), z) ∈ W := fun z h1 _ h3 h4 =>
    ⟨⟨by simp, abs_lt.2 ⟨h4, by linarith⟩, h3⟩, by show z.re < 0; linarith⟩
  have hside : ∀ z ∈ V₀, z.re ≤ -(3 / 5) → bandLine k z ∈ piecePlane c ∧
      F (0, z) = (0, ψ z) ∧ bandLine k (ψ z) = φ (bandLine k z) := by
    rintro z ⟨hz, him, h0, h1, h2⟩ hre
    have hzp : bandLine k z ∈ piecePlane c :=
      bandLine_mem_piecePlane h0 h1 (fun j hj => mem_iInter.1 h2 j hj) hre
    refine ⟨hzp, ?_⟩
    obtain ⟨hFW, hFq, -⟩ := hFp _ hz
    have hmem := (slotRot_bandShift_mem_coreDomain_iff x hFW.1).2 hFW.2
    rw [hc, hk] at hmem
    have hw : φ (bandLine k z) ∈ piecePlane c := hA.le (mem_image_of_mem φ hzp)
    have e : χ c (slotRot k (bandShift (F (0, z)))) = χ c (0, φ (bandLine k z)) := by
      rw [heq _ hzp, ← hchart χ' z, ← hFq, bandChart, hc, hk]
    have e' := h.injOn_coreDomain c hmem (mk_zero_mem_coreDomain hw) e
    have e1 : (F (0, z)).1 = 0 := congrArg Prod.fst e'
    exact ⟨Prod.ext e1 rfl, congrArg Prod.snd e'⟩
  -- on the side of the band
  have hband : ∀ z ∈ V₀, -(3 / 5) ≤ z.re →
      F (0, z) = (0, ψ z) ∧ ψ z ∈ bandPlane ∧ ((ψ z).re = -(3 / 5) → z.re = -(3 / 5)) := by
    rintro z ⟨hz, him, -⟩ hre
    obtain ⟨hFW, hFq, -⟩ := hFp _ hz
    have hzb : z ∈ bandPlane :=
      ⟨abs_le.2 ⟨hre, by linarith [show z.re < 0 from hz.1.2]⟩, (le_of_lt him)⟩
    have hedge : bandChart χ x (F (0, z)) ∈ edge (ends x).1 := by
      rw [hFq, ← he, h'.edge_eq x]
      exact ⟨(0, z), ⟨rfl, hzb⟩, rfl⟩
    obtain ⟨y, hy, -, w, hw, hp⟩ :=
      (h.chart_mem_edge_iff (slotRot_bandShift_mem_chartDomain x hFW.1) _).1 hedge
    have hks := slot_eq_of_slotRot_eq ((bandShift_mem_stdOverlap_iff _).2 hFW.1)
      ((bandShift_mem_stdOverlap_iff _).2 (mem_bandBox_of_mem_bandPlane hw)) hp
    rw [← hks] at hp
    have hF0 : F (0, z) = (0, w) := bandShift_injective (slotRot_injective _ hp)
    have hψw : ψ z = w := by simp [ψ, hF0]
    refine ⟨by rw [hF0, hψw], hψw.symm ▸ hw, fun h35 => ?_⟩
    rw [hψw] at h35
    have hcore := (slotRot_bandShift_mem_coreDomain_iff x (mem_bandBox_of_mem_bandPlane hw)).2
      (by show w.re < 0; linarith)
    rw [hc, hk, slotRot_bandShift_zero] at hcore
    have hwp : bandLine k w ∈ piecePlane c := by
      refine frontier_discPlane_subset_piecePlane c ?_
      obtain ⟨i, hik, hi⟩ := exists_discCap k false
      rw [frontier_discPlane]
      refine mem_iUnion.2 ⟨i, w.im, ⟨?_, ?_⟩, ?_⟩
      · simpa [discEnd, hi] using (abs_le.1 hw.2).1
      · simpa [discEnd, hi] using (abs_le.1 hw.2).2
      · rw [discPoint_chord hi, hik, bandLine]
        congr 1
        apply Complex.ext <;> simp [h35]
        norm_num
    have hpc : bandChart χ' x (0, z) ∈ atlasPiece leaf diskLeaf node c := by
      rw [← hFq, hF0, hchart, h.chart_mem_piece_iff hcore]
      exact ⟨rfl, rfl, hwp⟩
    have hzcore := (slotRot_bandShift_mem_coreDomain_iff x hz.1.1).2 hz.1.2
    rw [hc, hk, slotRot_bandShift_zero] at hzcore
    rw [hchart, h'.chart_mem_piece_iff hzcore] at hpc
    have := (piecePlane_subset c hpc.2.2).2 k
    rw [slotCoord_bandLine] at this
    linarith
  -- positive Jacobian short of the chord
  have hLd : ∀ z, HasFDerivAt (bandLine k)
      (slotDir k • ContinuousLinearMap.id ℝ ℂ) z := fun z =>
    ((hasFDerivAt_id z).add_const (13 / 5 : ℂ)).const_mul (slotDir k)
  have hV₀d : ∀ z ∈ V₀, z.re ≤ -(3 / 5) → 0 < (fderiv ℝ ψ z).det := by
    have hlt : ∀ z ∈ V₀, z.re < -(3 / 5) →
        (fderiv ℝ ψ z).det = (fderiv ℝ φ (bandLine k z)).det := by
      intro z hz hre
      obtain ⟨hzp, -⟩ := hside z hz hre.le
      have hev : ψ =ᶠ[𝓝 z] fun w => conj (slotDir k) * φ (bandLine k w) - 13 / 5 := by
        filter_upwards [hV₀.mem_nhds hz,
          (isOpen_lt Complex.continuous_re continuous_const).mem_nhds hre] with w hw hwre
        rw [← (hside w hw (le_of_lt hwre)).2.2, bandLine, ← mul_assoc, Complex.conj_mul',
          norm_slotDir]
        simp
      have hφd : HasFDerivAt φ (fderiv ℝ φ (bandLine k z)) (bandLine k z) :=
        ((hφ.differentiableOn (by simp)).differentiableAt (hU.mem_nhds (hAU hzp))).hasFDerivAt
      have h3 := ((hφd.comp z (hLd z)).const_mul (conj (slotDir k))).sub_const (13 / 5 : ℂ)
      rw [hev.fderiv_eq, (show HasFDerivAt (fun w => conj (slotDir k) * φ (bandLine k w) - 13 / 5)
        _ z from h3).fderiv, Manifold.det_eq_complexCross]
      simp only [smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul]
      rw [complexCross_unit_mul (by simp [norm_slotDir]), complexCross_map,
        complexCross_unit_mul (norm_slotDir k)]
      simp [complexCross]
    intro z hz hre
    rcases lt_or_eq_of_le hre with h35 | h35
    · rw [hlt z hz h35]
      exact hdet _ (hAU (hside z hz h35.le).1)
    · let S : Set ℂ := V₀ ∩ {w | w.re < -(3 / 5)}
      have hzS : z ∈ closure S := by
        refine hV₀.inter_closure ⟨hz, ?_⟩
        rw [Complex.closure_setOfPred_re_lt]
        exact h35.le
      have hd1 : ContinuousWithinAt (fun w => (fderiv ℝ ψ w).det) S z :=
        ((ContinuousLinearMap.continuous_det.comp_continuousOn
          (hψ.continuousOn_fderiv_of_isOpen hV₀ (by simp))).continuousAt
            (hV₀.mem_nhds hz)).continuousWithinAt
      have hd2 : ContinuousWithinAt (fun w => (fderiv ℝ φ (bandLine k w)).det) S z :=
        (((ContinuousLinearMap.continuous_det.comp_continuousOn
          (hφ.continuousOn_fderiv_of_isOpen hU (by simp))).continuousAt
            (hU.mem_nhds (hAU (hside z hz hre).1))).comp hLc.continuousAt).continuousWithinAt
      have : NeBot (𝓝[S] z) := mem_closure_iff_nhdsWithin_neBot.1 hzS
      have e := tendsto_nhds_unique hd1 (hd2.congr' (eventually_mem_nhdsWithin.mono
        fun w hw => (hlt w hw.1 hw.2).symm))
      have e' : (fderiv ℝ ψ z).det = (fderiv ℝ φ (bandLine k z)).det := e
      exact e' ▸ hdet _ (hAU (hside z hz hre).1)
  let V : Set ℂ := V₀ ∩ (fun z => (fderiv ℝ ψ z).det) ⁻¹' Ioi 0
  have hV : IsOpen V := (ContinuousLinearMap.continuous_det.comp_continuousOn
    (hψ.continuousOn_fderiv_of_isOpen hV₀ (by simp))).isOpen_inter_preimage hV₀ isOpen_Ioi
  -- the chord
  obtain ⟨i, hik, hi⟩ := exists_discCap k false
  obtain ⟨u, u', humono, hulo, huhi, hu⟩ := discShape.exists_param hU
    ((frontier_discPlane_subset_piecePlane c).trans hAU) hφ hinj hdet hfr (i₀ := i)
    (hfix i).1 (hfix i).2 i
  have hIcc : ∀ t : ℝ, |t| ≤ 21 / 10 → t ∈ Icc (discShape.lo i) (discShape.hi i) := fun t ht => by
    simpa [discShape, discEnd, hi] using abs_le.1 ht
  have hpt : ∀ t : ℝ, discShape.pt i t = bandLine k ⟨-(3 / 5), t⟩ := fun t => by
    change discPoint i t = _
    rw [discPoint_chord hi, hik, bandLine]
    congr 1
    apply Complex.ext <;> simp
    norm_num
  have hul : ∀ t : ℝ, |t| < 21 / 10 → |u t| < 21 / 10 := fun t ht => by
    obtain ⟨h1, h2⟩ := abs_lt.1 ht
    have hlo : discShape.lo i = -(21 / 10) := by simp [discShape, discEnd, hi]
    have hhi : discShape.hi i = 21 / 10 := by simp [discShape, discEnd, hi]
    have hmem := hIcc t ht.le
    have e1 := humono (left_mem_Icc.2 (discShape.lo_lt_hi i).le) hmem (by rw [hlo]; exact h1)
    have e2 := humono hmem (right_mem_Icc.2 (discShape.lo_lt_hi i).le) (by rw [hhi]; exact h2)
    rw [hulo, hlo] at e1
    rw [huhi, hhi] at e2
    exact abs_lt.2 ⟨e1, e2⟩
  have hmemV₀ : ∀ t : ℝ, |t| < 21 / 10 → (⟨-(3 / 5), t⟩ : ℂ) ∈ V₀ := fun t ht => by
    obtain ⟨l0, l1, l2⟩ := bandLine_chord k ht
    have hmW : ∀ s : ℝ, |s| < 21 / 10 → ((0 : ℝ), (⟨-(3 / 5), s⟩ : ℂ)) ∈ W := fun s hs =>
      ⟨⟨by simp, by norm_num, hs.trans (by norm_num)⟩, by norm_num⟩
    refine ⟨⟨hmW t ht, (0, ⟨-(3 / 5), u t⟩), hmW _ (hul t ht), ?_⟩, ht, l0, l1,
      mem_iInter.2 l2⟩
    rw [hchart, hchart, ← hpt, ← hpt, ← (hu t (hIcc t ht.le)).2.1, heq]
    rw [hpt]
    exact bandLine_mem_piecePlane l0 l1 l2 (le_refl _)
  refine ⟨V, ψ, hV, fun t ht => ⟨hmemV₀ t ht, hV₀d _ (hmemV₀ t ht) (le_refl _)⟩,
    hψ.mono inter_subset_left, fun z hz => ?_, u, u',
    humono.mono fun t ht => hIcc t (abs_le.2 ⟨ht.1.le, ht.2.le⟩), fun t ht => ?_⟩
  · obtain ⟨⟨hz0, him, hrest⟩, hzd⟩ := hz
    have hz' : z ∈ V₀ := ⟨hz0, him, hrest⟩
    obtain ⟨hFW, hFq, -⟩ := hFp _ hz0
    have hF0 : F (0, z) = (0, ψ z) := by
      rcases le_total z.re (-(3 / 5)) with hre | hre
      exacts [(hside z hz' hre).2.1, (hband z hz' hre).1]
    rw [hF0] at hFW hFq
    refine ⟨hz0.1.1, hz0.1.2, him, hFW.1, hFW.2, hFq, hzd, fun h35 => ?_, fun h35 => ?_⟩
    · rcases le_total z.re (-(3 / 5)) with hre | hre
      · by_contra hne
        have hlt : z.re < -(3 / 5) := lt_of_le_of_ne hre hne
        obtain ⟨hzp, -, e⟩ := hside z hz' hre
        have hfr' : φ (bandLine k z) ∈ discShape.cap i := by
          rw [← e, discShape_mem_cap_iff hi, hik, slotCoord_bandLine, h35]
          refine ⟨?_, by norm_num⟩
          rw [e]
          exact piecePlane_subset c (hA.le (mem_image_of_mem φ hzp))
        obtain ⟨s, hs, hse⟩ := hfr'
        obtain ⟨r, hr, hre'⟩ : s ∈ u '' Icc (discShape.lo i) (discShape.hi i) := by
          have hcont : ContinuousOn u (Icc (discShape.lo i) (discShape.hi i)) :=
            ContinuousOn.congr ((discShape.along i).continuous.comp_continuousOn fun r hr =>
              (discShape.hasDerivWithinAt_comp_pt hU
                ((frontier_discPlane_subset_piecePlane c).trans hAU) hφ i hr).continuousWithinAt)
              fun r hr => by simp [(hu r hr).2.1]
          have := intermediate_value_Icc (discShape.lo_lt_hi i).le hcont
          rw [hulo, huhi] at this
          exact this hs
        have e2 : φ (bandLine k z) = φ (discShape.pt i r) := by
          rw [(hu r hr).2.1, hre', hse]
        have e3 := hinj (hAU hzp) (hAU (frontier_discPlane_subset_piecePlane c
          (discShape.pt_mem_frontier i hr))) e2
        rw [hpt] at e3
        exact hlt.ne (congrArg Complex.re (bandLine_injective k e3))
      · exact (hband z hz' hre).2.2 h35
    · have him : |z.im| < 21 / 10 := him
      have hz35 : z = ⟨-(3 / 5), z.im⟩ := Complex.ext h35 rfl
      have e := (hside z hz' h35.le).2.2
      rw [hz35, ← hpt, (hu _ (hIcc _ him.le)).2.1, hpt] at e
      rw [hz35, bandLine_injective k e]
  · have hz := hmemV₀ t ht
    obtain ⟨-, hφt, hpos, hd⟩ := hu t (hIcc t ht.le)
    have hψt : ψ ⟨-(3 / 5), t⟩ = ⟨-(3 / 5), u t⟩ := by
      have e := (hside _ hz le_rfl).2.2
      rw [← hpt, hφt, hpt] at e
      exact bandLine_injective k e
    refine ⟨hul t ht, hψt, hpos, ?_⟩
    have hcurve : HasDerivAt (fun s : ℝ => (⟨-(3 / 5), s⟩ : ℂ)) Complex.I t := by
      have h2 : HasDerivAt (fun s : ℝ => ((-(3 / 5) : ℝ) : ℂ) + (s : ℂ) * Complex.I) Complex.I
          t := by
        simpa using (((hasDerivAt_id t).ofReal_comp).mul_const Complex.I).const_add
          ((-(3 / 5) : ℝ) : ℂ)
      refine h2.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      apply Complex.ext <;> simp
    have h1 := ((hψ.differentiableOn (by simp)).differentiableAt
      (hV₀.mem_nhds hz)).hasFDerivAt.comp_hasDerivAt t hcurve
    have hnhds : Icc (discShape.lo i) (discShape.hi i) ∈ 𝓝 t := by
      simp only [discShape, discEnd, hi, Bool.false_eq_true, if_false]
      exact Icc_mem_nhds (abs_lt.1 ht).1 (abs_lt.1 ht).2
    -- the same curve through the map of the piece
    have h3 : HasDerivAt (fun s : ℝ => bandLine k (ψ ⟨-(3 / 5), s⟩))
        (slotDir k * fderiv ℝ ψ ⟨-(3 / 5), t⟩ Complex.I) t := by
      simpa [bandLine] using (h1.add_const (13 / 5 : ℂ)).const_mul (slotDir k)
    have h4 := (discShape.hasDerivWithinAt_comp_pt hU
      ((frontier_discPlane_subset_piecePlane c).trans hAU) hφ i (hIcc t ht.le)).hasDerivAt hnhds
    have hev : (fun s => φ (discShape.pt i s)) =ᶠ[𝓝 t]
        fun s : ℝ => bandLine k (ψ ⟨-(3 / 5), s⟩) := by
      filter_upwards [Ioo_mem_nhds (abs_lt.1 ht).1 (abs_lt.1 ht).2] with s hs
      have := (hside _ (hmemV₀ s (abs_lt.2 ⟨hs.1, hs.2⟩)) le_rfl).2.2
      rw [this, hpt]
    have e := (h3.congr_of_eventuallyEq hev).unique h4
    rw [hd] at e
    have htan : discShape.tan i (u t) = slotDir k * Complex.I := by
      simp [CapDomain.tan, discShape, discDir, hi, hik]
    rw [htan] at e
    simp only [slotDir] at e ⊢
    refine mul_left_cancel₀ (Complex.exp_ne_zero _ : slotDir k ≠ 0) (e.trans ?_)
    rw [mul_smul_comm]

/-- **The transition on a band.** -/
theorem IsAtlas.exists_bandTransition (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (h' : IsAtlas o γ' leaf diskLeaf node edge ends' twist' χ')
    (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) (he : (ends' x).1 = (ends x).1) :
    ∃ (U : Set ℂ) (φ : ℂ → ℂ), IsOpen U ∧ bandPlane ⊆ U ∧ ContDiffOn ℝ ∞ φ U ∧ InjOn φ U ∧
      (∀ z ∈ U, (fderiv ℝ φ z).det ≠ 0) ∧ φ '' bandPlane = bandPlane ∧
      φ '' interior bandPlane = interior bandPlane ∧
      φ '' frontier bandPlane = frontier bandPlane ∧
      (∀ z ∈ bandPlane, bandChart χ x (0, φ z) = bandChart χ' x (0, z)) ∧
      ∀ z ∈ U, ∀ r ∈ bandBox, bandChart χ x r = bandChart χ' x (0, z) → φ z = r.2 := by
  refine exists_planeTransition isOpen_bandBox (h.contMDiffOn_bandChart x)
    (fun b hb => h.preservesAt_bandChart x hb) (h.injOn_bandChart x) isOpen_bandBox
    (h'.contMDiffOn_bandChart x) (fun b hb => h'.preservesAt_bandChart x hb)
    (h'.injOn_bandChart x) isCompact_bandPlane ?_
    (fun z hz => ⟨mem_bandBox_of_mem_bandPlane hz, mem_bandBox_of_mem_bandPlane hz⟩)
    (by rw [← h.edge_eq x, ← h'.edge_eq x, he])
  have hconv : Convex ℝ bandPlane := bandShape.convex
  rw [hconv.closure_interior_eq_closure_of_nonempty_interior ⟨0, bandShape.zero_mem⟩]
  exact subset_closure

end Clasper
