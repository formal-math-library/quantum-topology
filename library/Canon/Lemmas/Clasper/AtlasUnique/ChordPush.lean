/-
Making two aligned atlases agree around the middles of all chords.
-/
import Canon.Lemmas.Clasper.AtlasUnique.Normalise
import Canon.Lemmas.Clasper.SurgeryStage
import Canon.Lemmas.Manifold.Push
import Canon.Lemmas.Manifold.SupportedFamilyLift
import Canon.Lemmas.Manifold.CapStraighten

/-!
# Straightening around the chords

An atlas aligned to a second one is pushed, inside the set which it covers and without moving the
pieces of the surface, to an atlas which is still aligned to the second one and agrees with it in
the plane of the surface near the middle part of every chord.

## Main results

* `Clasper.IsAtlas.exists_push_chords`.
-/

open Set Function Filter Metric Manifold
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace Clasper

/-- The middle part of the near side of a band. -/
def chordSegment : Set ℂ := {z | z.re = -(3 / 5) ∧ |z.im| ≤ 19 / 10}

/-- A box around the inner part of the near side of a band. -/
def chordBox : Set ℂ := {z | -(4 / 5) < z.re ∧ z.re < -(2 / 5) ∧ |z.im| < 21 / 10}

/-- The segment is compact. -/
theorem isCompact_chordSegment : IsCompact chordSegment := by
  refine (isCompact_closedBall (0 : ℂ) 3).of_isClosed_subset
    ((isClosed_eq Complex.continuous_re continuous_const).inter
      (isClosed_le Complex.continuous_im.abs continuous_const)) fun z hz => ?_
  rw [mem_closedBall_zero_iff]
  have := Complex.norm_le_abs_re_add_abs_im z
  rw [hz.1] at this
  norm_num at this
  linarith [hz.2]

/-- The box is open. -/
theorem isOpen_chordBox : IsOpen chordBox :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt Complex.continuous_re continuous_const).inter
      (isOpen_lt Complex.continuous_im.abs continuous_const))

/-- The box lies in the coordinate box around the band. -/
theorem mk_mem_bandBox_of_mem_chordBox {a : ℝ} (ha : a ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) {z : ℂ}
    (hz : z ∈ chordBox) : ((a, z) : ℝ × ℂ) ∈ bandBox :=
  ⟨abs_lt.2 ⟨by linarith [ha.1], by linarith [ha.2]⟩,
    abs_lt.2 ⟨by linarith [hz.1], by linarith [hz.2.1]⟩, hz.2.2.trans (by norm_num)⟩

variable {nl nd nn : ℕ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M} {γ γ' : Set M}
  {ne : ℕ} {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M}
  {edge : Fin ne → Set M}
  {ends ends' : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist twist' : Fin ne → Bool}
  {χ χ' : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

/-- The transition near the middle part of a chord is the end of a family supported in a box
around the chord which keeps the two sides of it. -/
theorem IsAtlas.exists_chordFamily (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (h' : IsAtlas o γ' leaf diskLeaf node edge ends' twist' χ')
    (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) (hal : Aligned χ χ' (endConstituent x)) :
    ∃ Θ : ℝ → ℂ → ℂ, IsSupportedFamily chordBox Θ ∧
      KeepsSides Complex.reCLM (-(3 / 5)) Θ ∧
      ∀ᶠ z in 𝓝ˢ chordSegment, bandChart χ x (0, Θ 1 z) = bandChart χ' x (0, z) := by
  obtain ⟨V, ψ, hV, hVc, hψs, hψ, u, u', humono, hu⟩ :=
    h.exists_chordTransition h' x (h.edge_eq_of_aligned h' x hal) hal
  let a : ℝ := -(3 / 5)
  have hK : ∀ z ∈ chordSegment, z = (⟨a, z.im⟩ : ℂ) ∧ |z.im| < 21 / 10 := fun z hz =>
    ⟨Complex.ext hz.1 rfl, hz.2.trans_lt (by norm_num)⟩
  have hD : ∀ z ∈ chordSegment, z ∈ V ∧ |u z.im| < 21 / 10 ∧ ψ z = ⟨a, u z.im⟩ ∧ 0 < u' z.im ∧
      fderiv ℝ ψ z Complex.I = u' z.im • Complex.I ∧ 0 < (fderiv ℝ ψ z 1).re := fun z hz => by
    obtain ⟨e, ht⟩ := hK z hz
    obtain ⟨h1, h2, h3, h4⟩ := hu _ ht
    have hzV : z ∈ V := e ▸ hVc _ ht
    rw [← e] at h2 h4
    refine ⟨hzV, h1, h2, h3, h4, ?_⟩
    have hdet := (hψ z hzV).2.2.2.2.2.2.1
    rw [det_eq_complexCross, h4] at hdet
    simp [complexCross] at hdet
    exact (mul_pos_iff_of_pos_right h3).1 hdet
  let V₁ : Set ℂ := V ∩ (fun z => (fderiv ℝ ψ z 1).re) ⁻¹' Ioi 0
  have hV₁ : IsOpen V₁ := (Complex.continuous_re.comp_continuousOn
    ((hψs.continuousOn_fderiv_of_isOpen hV (by simp)).clm_apply
      continuousOn_const)).isOpen_inter_preimage hV isOpen_Ioi
  obtain ⟨δ, hδ, hδV⟩ := isCompact_chordSegment.exists_thickening_subset_open hV₁
    fun z hz => ⟨(hD z hz).1, (hD z hz).2.2.2.2.2⟩
  let W : Set ℂ := {z | |z.re - a| < δ / 2 ∧ |z.im| < 19 / 10 + δ / 2}
  have hW : IsOpen W :=
    (isOpen_lt (Complex.continuous_re.sub continuous_const).abs continuous_const).inter
      (isOpen_lt Complex.continuous_im.abs continuous_const)
  have hWV : W ⊆ V₁ := by
    intro z hz
    refine hδV (mem_thickening_iff.2 ⟨⟨a, max (-(19 / 10)) (min z.im (19 / 10))⟩, ⟨rfl, ?_⟩, ?_⟩)
    · exact abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
    rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    obtain ⟨i1, i2⟩ := abs_lt.1 hz.2
    have him : |z.im - max (-(19 / 10)) (min z.im (19 / 10))| < δ / 2 := by
      rcases le_total z.im (19 / 10) with h1 | h1
      · rw [min_eq_left h1]
        rcases le_total (-(19 / 10)) z.im with h2 | h2
        · rw [max_eq_right h2, sub_self, abs_zero]; linarith
        · rw [max_eq_left h2, abs_lt]; constructor <;> linarith
      · rw [min_eq_right h1, max_eq_right (by norm_num), abs_lt]; constructor <;> linarith
    simp only [Complex.sub_re, Complex.sub_im]
    linarith [hz.1]
  have hKW : chordSegment ⊆ W := fun z hz =>
    ⟨by rw [hz.1, sub_self, abs_zero]; linarith, by linarith [hz.2]⟩
  -- the map keeps the two sides of the chord
  have hsign : ∀ z ∈ W, (z.re < a → (ψ z).re < a) ∧ (a < z.re → a < (ψ z).re) := by
    intro z hz
    have hmem : ∀ r ∈ Ioo (a - δ / 2) (a + δ / 2), (⟨r, z.im⟩ : ℂ) ∈ W := fun r hr =>
      ⟨abs_lt.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩, hz.2⟩
    have hd : ∀ r ∈ Ioo (a - δ / 2) (a + δ / 2), HasDerivAt (fun s => (ψ ⟨s, z.im⟩).re)
        (fderiv ℝ ψ ⟨r, z.im⟩ 1).re r := fun r hr => by
      have h1 : HasDerivAt (fun s : ℝ => (⟨s, z.im⟩ : ℂ)) 1 r := by
        have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) + (z.im : ℂ) * Complex.I) 1 r := by
          simpa using ((hasDerivAt_id r).ofReal_comp).add_const ((z.im : ℂ) * Complex.I)
        exact h2.congr_of_eventuallyEq (Eventually.of_forall fun s => by
          apply Complex.ext <;> simp)
      have h2 := ((hψs.differentiableOn (by simp)).differentiableAt
        (hV.mem_nhds (hWV (hmem r hr)).1)).hasFDerivAt.comp_hasDerivAt r h1
      exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt r h2
    have hmono : StrictMonoOn (fun s => (ψ ⟨s, z.im⟩).re) (Ioo (a - δ / 2) (a + δ / 2)) :=
      strictMonoOn_of_deriv_pos (convex_Ioo _ _)
        (fun r hr => (hd r hr).continuousAt.continuousWithinAt) fun r hr => by
          rw [interior_Ioo] at hr
          rw [(hd r hr).deriv]
          exact (hWV (hmem r hr)).2
    have ha : a ∈ Ioo (a - δ / 2) (a + δ / 2) := ⟨by linarith, by linarith⟩
    have hga : (ψ ⟨a, z.im⟩).re = a :=
      (hψ _ (hWV (hmem a ha)).1).2.2.2.2.2.2.2.2 rfl
    obtain ⟨r1, r2⟩ := abs_lt.1 hz.1
    have hzr : z.re ∈ Ioo (a - δ / 2) (a + δ / 2) := ⟨by linarith, by linarith⟩
    refine ⟨fun hlt => ?_, fun hlt => ?_⟩
    · have := hmono hzr ha hlt
      simpa [hga] using this
    · have := hmono ha hzr hlt
      simpa [hga] using this
  let f : ℝ → ℂ → ℂ := fun s z => (1 - s) • z + s • ψ z
  have hWV' : W ⊆ V := fun z hz => (hWV hz).1
  have hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ W) :=
    ((contDiff_const.sub contDiff_fst).smul contDiff_snd).contDiffOn.add
      (contDiff_fst.contDiffOn.smul (hψs.comp contDiff_snd.contDiffOn fun p hp => hWV' hp.2))
  have hline : ∀ r ∈ Icc (0 : ℝ) 1, ∀ y ∈ W, Complex.reCLM (f r y) = a ↔ Complex.reCLM y = a := by
    intro r hr y hy
    simp only [f, Complex.reCLM_apply, Complex.add_re, Complex.smul_re, smul_eq_mul]
    refine ⟨fun e => ?_, fun e => ?_⟩
    · rcases lt_trichotomy y.re a with h1 | h1 | h1
      · have h2 := (hsign y hy).1 h1
        rcases eq_or_lt_of_le hr.2 with rfl | h3
        · linarith
        · nlinarith [mul_lt_mul_of_pos_left h1 (sub_pos.2 h3),
            mul_le_mul_of_nonneg_left h2.le hr.1]
      · exact h1
      · have h2 := (hsign y hy).2 h1
        rcases eq_or_lt_of_le hr.2 with rfl | h3
        · linarith
        · nlinarith [mul_lt_mul_of_pos_left h1 (sub_pos.2 h3),
            mul_le_mul_of_nonneg_left h2.le hr.1]
    · rw [(hψ y (hWV' hy)).2.2.2.2.2.2.2.2 e, e]
      ring
  have hfK : ∀ s, ∀ z ∈ chordSegment, f s z = ⟨a, (1 - s) * z.im + s * u z.im⟩ := fun s z hz => by
    obtain ⟨-, -, e, -⟩ := hD z hz
    simp only [f, e]
    apply Complex.ext <;> simp [hz.1]
    ring
  have hinjK : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (f s) chordSegment := by
    intro s hs z hz z' hz' e
    rw [hfK s z hz, hfK s z' hz'] at e
    have him : (1 - s) * z.im + s * u z.im = (1 - s) * z'.im + s * u z'.im :=
      congrArg Complex.im e
    obtain ⟨ez, ht⟩ := hK z hz
    obtain ⟨ez', ht'⟩ := hK z' hz'
    have h1 : z.im = z'.im := by
      rcases lt_trichotomy z.im z'.im with hlt | heq | hlt
      · have hu' := humono (abs_lt.1 ht) (abs_lt.1 ht') hlt
        rcases eq_or_lt_of_le hs.1 with rfl | h3
        · linarith
        · nlinarith [mul_lt_mul_of_pos_left hu' h3,
            mul_le_mul_of_nonneg_left hlt.le (sub_nonneg.2 hs.2)]
      · exact heq
      · have hu' := humono (abs_lt.1 ht') (abs_lt.1 ht) hlt
        rcases eq_or_lt_of_le hs.1 with rfl | h3
        · linarith
        · nlinarith [mul_lt_mul_of_pos_left hu' h3,
            mul_le_mul_of_nonneg_left hlt.le (sub_nonneg.2 hs.2)]
    rw [ez, ez', h1]
  have hderK : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ chordSegment, Bijective (fderiv ℝ (f s) z) := by
    intro s hs z hz
    refine bijective_of_det_ne_zero_complex (ne_of_gt ?_)
    obtain ⟨hzV, -, -, hu0, hI, hre⟩ := hD z hz
    have hd : HasFDerivAt (f s)
        ((1 - s) • ContinuousLinearMap.id ℝ ℂ + s • fderiv ℝ ψ z) z :=
      ((hasFDerivAt_id z).const_smul (1 - s)).add
        (((hψs.differentiableOn (by simp)).differentiableAt
          (hV.mem_nhds hzV)).hasFDerivAt.const_smul s)
    rw [hd.fderiv, det_eq_complexCross]
    simp [complexCross, hI]
    rcases eq_or_lt_of_le hs.1 with rfl | h3
    · norm_num
    · have h4 : 0 ≤ 1 - s := sub_nonneg.2 hs.2
      nlinarith [mul_pos h3 hre, mul_pos h3 hu0, mul_nonneg h4 h4]
  have hmapsK : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ chordSegment, f s z ∈ chordBox ∨ z ∈ (∅ : Set ℂ) := by
    intro s hs z hz
    left
    rw [hfK s z hz]
    obtain ⟨-, ht⟩ := hK z hz
    obtain ⟨-, hut, -⟩ := hD z hz
    refine ⟨by norm_num [a], by norm_num [a], abs_lt.2 ⟨?_, ?_⟩⟩ <;>
      obtain ⟨a1, a2⟩ := abs_lt.1 ht <;> obtain ⟨b1, b2⟩ := abs_lt.1 hut <;>
      rcases eq_or_lt_of_le hs.1 with rfl | h3
    · simpa using a1
    · nlinarith [mul_lt_mul_of_pos_left b1 h3, mul_le_mul_of_nonneg_left a1.le (sub_nonneg.2 hs.2)]
    · simpa using a2
    · nlinarith [mul_lt_mul_of_pos_left b2 h3, mul_le_mul_of_nonneg_left a2.le (sub_nonneg.2 hs.2)]
  obtain ⟨Θ, τ, hΘ, hside, -, -, hτ1, -, hev⟩ := exists_supportedFamily_extending (V := ∅)
    isCompact_chordSegment hW hKW hf (fun y _ => by simp [f]) isOpen_chordBox isOpen_empty
    (fun s y hy => hy.1.elim) hinjK hderK hmapsK
  refine ⟨Θ, hΘ, hside Complex.reCLM a 1 (by simp) (by simp) hline, ?_⟩
  filter_upwards [hev, hW.mem_nhdsSet.2 hKW] with z hz hzW
  rw [hz 1, hτ1]
  simpa [f] using (hψ z (hWV' hzW)).2.2.2.2.2.1

omit [FiniteDimensional ℝ E] in
/-- The image of an atlas under a push inside the set which it covers is an atlas of the images
of the pieces, covering the same set. -/
theorem IsAtlas.map_push (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    {Ψ : M ≃ₘ⟮I, I⟯ M} (hΨ : Manifold.IsPush o (⋃ c, χ c '' chartDomain c) Ψ) :
    IsAtlas o (Ψ '' γ) (fun l => Ψ '' leaf l) (fun d => Ψ '' diskLeaf d) (fun v => Ψ '' node v)
        (fun e => Ψ '' edge e) ends twist (fun c => Ψ ∘ χ c) ∧
      (⋃ c, (Ψ ∘ χ c) '' chartDomain c) = ⋃ c, χ c '' chartDomain c := by
  refine ⟨h.mapOn (o' := o) (γ' := Ψ '' γ) (j := Ψ) (V := ⋃ c, χ c '' chartDomain c)
    (fun c p hp => mem_iUnion.2 ⟨c, mem_image_of_mem _ hp⟩)
    (fun y _ => Ψ.contMDiff.contMDiffAt) Ψ.injective.injOn (fun y _ => hΨ.preserves y)
    (fun y hy => by
      obtain ⟨c, p, hp, e⟩ := mem_iUnion.1 ((hΨ.mem_iff y).2 hy)
      exact e ▸ (h.2.1 c p hp).1)
    (fun y _ => Ψ.injective.mem_set_image), ?_⟩
  simp only [image_comp, ← image_iUnion]
  exact Subset.antisymm (image_subset_iff.2 fun y hy => (hΨ.mem_iff y).2 hy) fun y hy =>
    ⟨Ψ.symm y, (hΨ.mem_iff _).1 (by rwa [Ψ.apply_symm_apply]), Ψ.apply_symm_apply y⟩

variable [T2Space M]

/-- **Straightening around the chords.** -/
theorem IsAtlas.exists_push_chords (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (h' : IsAtlas o γ' leaf diskLeaf node edge ends twist χ') (hal : ∀ c, Aligned χ χ' c) :
    ∃ Ψ : M ≃ₘ⟮I, I⟯ M, Manifold.IsPush o (⋃ c, χ c '' chartDomain c) Ψ ∧
      IsAtlas o (Ψ '' γ) leaf diskLeaf node edge ends twist (fun c => Ψ ∘ χ c) ∧
      (∀ c, Aligned (fun c => Ψ ∘ χ c) χ' c) ∧
      ∀ x, ∀ᶠ z in 𝓝ˢ chordSegment,
        Ψ (bandChart χ x (0, z)) = bandChart χ' x (0, z) := by
  choose Θ hΘ hside hev using fun x => h.exists_chordFamily h' x (hal _)
  let J : Set ℝ := Ioo (-(1 / 2)) (1 / 2)
  have hJ0 : (0 : ℝ) ∈ J := ⟨by norm_num, by norm_num⟩
  choose Ξ hΞ hΞ1 hΞ0 hΞr using fun x => (hΘ x).exists_lift (isOpen_Ioo : IsOpen J) hJ0
  have hW : IsOpen (J ×ˢ chordBox) := isOpen_Ioo.prod isOpen_chordBox
  have hWb : J ×ˢ chordBox ⊆ bandBox := fun b hb => mk_mem_bandBox_of_mem_chordBox hb.1 hb.2
  choose Φ hΦ hΦq using fun x => (hΞ x).exists_isPush Manifold3.stdOrientationRealComplex hW
    ((h.contMDiffOn_bandChart x).mono hWb) (fun b hb => h.preservesAt_bandChart x (hWb hb))
    ((h.injOn_bandChart x).mono hWb)
  have hdisj : Pairwise fun x x' => Disjoint (bandChart χ x '' (J ×ˢ chordBox))
      (bandChart χ x' '' (J ×ˢ chordBox)) := by
    intro x x' hne
    refine disjoint_left.2 ?_
    rintro _ ⟨b, hb, rfl⟩ ⟨b', hb', he⟩
    rcases h.bandChart_eq_bandChart (hWb hb) (hWb hb') he with ⟨rfl, -⟩ | ⟨-, -, e⟩
    · exact hne rfl
    · have h1 := hb'.2.2.1
      rw [e, bandSwap_re] at h1
      linarith [hb.2.2.1]
  obtain ⟨Ψ, hΨ, hΨS, hΨid⟩ := Manifold.exists_isPush_pieces hΦ hdisj
  have hsub : (⋃ x, bandChart χ x '' (J ×ˢ chordBox)) ⊆ ⋃ c, χ c '' chartDomain c := by
    refine iUnion_subset fun x => ?_
    rintro _ ⟨b, hb, rfl⟩
    exact mem_iUnion.2
      ⟨_, mem_image_of_mem _ (slotRot_bandShift_mem_chartDomain x (hWb hb))⟩
  have hΨN := hΨ.mono hsub
  have hq : ∀ x, ∀ b ∈ J ×ˢ chordBox, Ψ (bandChart χ x b) = bandChart χ x (Ξ x 1 b) :=
    fun x b hb => by rw [hΨS x _ (mem_image_of_mem _ hb), hΦq x b hb]
  -- the pieces are not moved
  have hpc : ∀ x, ∀ b ∈ J ×ˢ chordBox, ∀ c,
      bandChart χ x b ∈ atlasPiece leaf diskLeaf node c ↔
        c = endConstituent x ∧ b.1 = 0 ∧ b.2.re ≤ -(3 / 5) := by
    intro x b hb c
    have hcore := (slotRot_bandShift_mem_coreDomain_iff x (hWb hb)).2 (by linarith [hb.2.2.1])
    rw [bandChart, h.chart_mem_piece_iff hcore]
    refine and_congr_right fun hc => and_congr_right fun _ => ?_
    show bandLine (endSlot x) b.2 ∈ piecePlane (endConstituent x) ↔ _
    refine ⟨fun hz => ?_, fun hz => ?_⟩
    · have := (piecePlane_subset _ hz).2 (endSlot x)
      rw [slotCoord_bandLine] at this
      linarith
    · obtain ⟨h1, -, h3⟩ := hb.2
      have hn : ‖bandLine (endSlot x) b.2‖ ^ 2 = (b.2.re + 13 / 5) ^ 2 + b.2.im ^ 2 := by
        rw [bandLine, norm_mul, norm_slotDir, one_mul, Complex.sq_norm, Complex.normSq_apply]
        simp
        ring
      refine bandLine_mem_piecePlane ?_ ?_ (fun j hj => ?_) hz
      · refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
        rw [hn]
        nlinarith [sq_abs b.2.im, pow_lt_pow_left₀ h3 (abs_nonneg _) two_ne_zero]
      · refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
        rw [hn]
        nlinarith [sq_nonneg b.2.im]
      · exact (slotCoord_other_bandShift hj (hWb hb)).trans (by norm_num)
  have hed : ∀ x, ∀ b ∈ J ×ˢ chordBox, ∀ e,
      bandChart χ x b ∈ edge e ↔ (ends x).1 = e ∧ b.1 = 0 ∧ -(3 / 5) ≤ b.2.re := by
    intro x b hb e
    rw [bandChart, h.chart_mem_edge_iff (slotRot_bandShift_mem_chartDomain x (hWb hb))]
    constructor
    · rintro ⟨y, hy, rfl, z, hz, hp⟩
      have hks := slot_eq_of_slotRot_eq ((bandShift_mem_stdOverlap_iff _).2 (hWb hb))
        ((bandShift_mem_stdOverlap_iff _).2 (mem_bandBox_of_mem_bandPlane hz)) hp
      obtain rfl := eq_of_endConstituent_eq_of_endSlot_eq hy hks.symm
      obtain rfl : b = (0, z) := bandShift_injective (slotRot_injective _ hp)
      exact ⟨rfl, rfl, (abs_le.1 hz.1).1⟩
    · rintro ⟨rfl, h1, h2⟩
      exact ⟨x, rfl, rfl, b.2, ⟨abs_le.2 ⟨h2, by linarith [hb.2.2.1]⟩, hb.2.2.2.le⟩,
        by rw [show ((0 : ℝ), b.2) = b from Prod.ext h1.symm rfl]⟩
  have hkeep : ∀ y, (∀ c, Ψ y ∈ atlasPiece leaf diskLeaf node c ↔ y ∈ atlasPiece leaf diskLeaf
      node c) ∧
      ∀ e, Ψ y ∈ edge e ↔ y ∈ edge e := by
    intro y
    by_cases hy : ∀ x, y ∉ bandChart χ x '' (J ×ˢ chordBox)
    · rw [hΨid y hy]
      exact ⟨fun c => Iff.rfl, fun e => Iff.rfl⟩
    push Not at hy
    obtain ⟨x, b, hb, rfl⟩ := hy
    have hb' := (hΞ x).mapsTo 1 hb
    obtain ⟨r, hr⟩ := hΞr x 1 b
    have hs := hside x r b.2
    simp only [Complex.reCLM_apply] at hs
    have h1 : (Ξ x 1 b).2.re ≤ -(3 / 5) ↔ b.2.re ≤ -(3 / 5) := by
      rw [hr]
      constructor <;> intro hle <;> by_contra hlt <;>
        rw [not_le, ← sub_pos, ← sign_eq_one_iff] at hlt
      · rw [← hs] at hlt; rw [sign_eq_one_iff, sub_pos] at hlt; linarith
      · rw [hs] at hlt; rw [sign_eq_one_iff, sub_pos] at hlt; linarith
    have h2 : -(3 / 5) ≤ (Ξ x 1 b).2.re ↔ -(3 / 5) ≤ b.2.re := by
      rw [hr]
      constructor <;> intro hle <;> by_contra hlt <;>
        rw [not_le, ← sub_neg, ← sign_eq_neg_one_iff] at hlt
      · rw [← hs] at hlt; rw [sign_eq_neg_one_iff, sub_neg] at hlt; linarith
      · rw [hs] at hlt; rw [sign_eq_neg_one_iff, sub_neg] at hlt; linarith
    refine ⟨fun c => ?_, fun e => ?_⟩
    · rw [hq x b hb, hpc x _ hb' c, hpc x b hb c, hΞ1, h1]
    · rw [hq x b hb, hed x _ hb' e, hed x b hb e, hΞ1, h2]
  have himg : ∀ A : Set M, (∀ y, Ψ y ∈ A ↔ y ∈ A) → Ψ '' A = A := fun A hA =>
    Subset.antisymm (image_subset_iff.2 fun y hy => (hA y).2 hy) fun y hy =>
      ⟨Ψ.symm y, (hA _).1 (by rwa [Ψ.apply_symm_apply]), Ψ.apply_symm_apply y⟩
  have h₁ : IsAtlas o (Ψ '' γ) leaf diskLeaf node edge ends twist (fun c => Ψ ∘ χ c) := by
    have hm := (h.map_push hΨN).1
    have e1 : (fun l => Ψ '' leaf l) = leaf :=
      funext fun l => himg _ fun y => (hkeep y).1 (Sum.inl l)
    have e2 : (fun d => Ψ '' diskLeaf d) = diskLeaf :=
      funext fun d => himg _ fun y => (hkeep y).1 (Sum.inr (Sum.inl d))
    have e3 : (fun v => Ψ '' node v) = node :=
      funext fun v => himg _ fun y => (hkeep y).1 (Sum.inr (Sum.inr v))
    have e4 : (fun e => Ψ '' edge e) = edge := funext fun e => himg _ fun y => (hkeep y).2 e
    rwa [e1, e2, e3, e4] at hm
  have hmid : ∀ x, ∀ᶠ z in 𝓝ˢ chordSegment,
      Ψ (bandChart χ x (0, z)) = bandChart χ' x (0, z) := by
    intro x
    filter_upwards [hev x, isOpen_chordBox.mem_nhdsSet.2 fun z hz =>
      (⟨by rw [hz.1]; norm_num, by rw [hz.1]; norm_num, hz.2.trans_lt (by norm_num)⟩ :
        z ∈ chordBox)] with z hz hzb
    rw [hq x (0, z) ⟨hJ0, hzb⟩, hΞ0, hz]
  refine ⟨Ψ, hΨN, h₁, fun c => ?_, hmid⟩
  -- the new atlas is still aligned
  obtain ⟨U, φ, hU, hAU, hφ, hinj, hdet, hA, hint, hfr, heq, huniq, hchord⟩ :=
    h₁.exists_discTransition h' c
  obtain ⟨x, hxc, -⟩ : ∃ x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3,
      endConstituent x = c ∧ endSlot x = 0 := by
    rcases c with l | d | v
    exacts [⟨Sum.inl l, rfl, rfl⟩, ⟨Sum.inr (Sum.inl d), rfl, rfl⟩,
      ⟨Sum.inr (Sum.inr (v, 0)), rfl, rfl⟩]
  obtain ⟨k, hk⟩ : ∃ k, endSlot x = k := ⟨_, rfl⟩
  have hp0 : (⟨-(3 / 5), 0⟩ : ℂ) ∈ chordSegment := ⟨rfl, by norm_num⟩
  obtain ⟨l0, l1, l2⟩ := bandLine_chord k (t := 0) (by norm_num)
  have hLc : Continuous (bandLine k) := continuous_const.mul (continuous_id.add continuous_const)
  have hnear : ∀ᶠ w in 𝓝 (⟨-(3 / 5), 0⟩ : ℂ), w.re ≤ -(3 / 5) →
      bandLine k w ∈ piecePlane c ∧ φ (bandLine k w) = bandLine k w := by
    filter_upwards [nhds_le_nhdsSet hp0 (hmid x),
      ((hLc.norm).tendsto _).eventually (eventually_lt_nhds l0),
      ((hLc.norm).tendsto _).eventually (eventually_gt_nhds l1),
      eventually_all.2 fun j : Fin 3 => show ∀ᶠ w in 𝓝 (⟨-(3 / 5), 0⟩ : ℂ),
          j ≠ k → slotCoord j (bandLine k w) < 2 from
        if hj : j = k then Eventually.of_forall fun _ hne => absurd hj hne
        else (((slotCoord j).continuous.comp hLc).tendsto _).eventually
          (eventually_lt_nhds (l2 j hj)) |>.mono fun w hw _ => hw] with w hw h0 h1 h2 hre
    have hp : bandLine k w ∈ piecePlane c := bandLine_mem_piecePlane h0 h1 h2 hre
    refine ⟨hp, huniq _ (hAU hp) (0, bandLine k w) (mk_zero_mem_coreDomain hp) ?_⟩
    rw [← hxc, ← hk]
    exact hw
  obtain ⟨O, hO, hOo, hpO⟩ := _root_.eventually_nhds_iff.1 hnear
  obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 hOo _ hpO
  -- a point short of the chord near which the transition is the identity
  let w₁ : ℂ := ⟨-(3 / 5) - ε / 2, 0⟩
  have hw₁ : w₁ ∈ O ∩ {w | w.re < -(3 / 5)} := by
    refine ⟨hεO ?_, show w₁.re < _ by simp [w₁]; linarith⟩
    rw [mem_ball, dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    rw [show (w₁ - ⟨-(3 / 5), 0⟩).re = -(ε / 2) by simp [w₁]; ring,
      abs_neg, abs_of_pos (half_pos hε)]
    simp [w₁]
    linarith
  have hz₁ := (hO w₁ hw₁.1 (le_of_lt hw₁.2)).1
  have hpos : 0 < (fderiv ℝ φ (bandLine k w₁)).det := by
    let inv : ℂ → ℂ := fun z => conj (slotDir k) * z - 13 / 5
    have hinv : ∀ z, bandLine k (inv z) = z := fun z => by
      simp [bandLine, inv, ← mul_assoc, Complex.mul_conj', norm_slotDir]
    have hinv' : inv (bandLine k w₁) = w₁ := bandLine_injective k (hinv _)
    have hG : IsOpen (inv ⁻¹' (O ∩ {w | w.re < -(3 / 5)})) :=
      (hOo.inter (isOpen_lt Complex.continuous_re continuous_const)).preimage (by fun_prop)
    have hid : φ =ᶠ[𝓝 (bandLine k w₁)] id := by
      filter_upwards [hG.mem_nhds (show inv (bandLine k w₁) ∈ _ by rw [hinv']; exact hw₁)] with z hz
      have := (hO _ hz.1 (le_of_lt hz.2)).2
      rwa [hinv] at this
    rw [hid.fderiv_eq, fderiv_id]
    simp [ContinuousLinearMap.det]
  obtain ⟨y, hy, hy2⟩ := exists_slot_map_chord hAU hφ hA hchord x hxc
  have hm := (hO _ hpO le_rfl)
  have hd0 := piecePlane_subset c hm.1
  have hyk : endSlot y = k := by
    have h2 := (hy2 _ hd0 (by rw [hk, slotCoord_bandLine]; norm_num)).2
    rw [hm.2] at h2
    exact eq_of_slotCoord_eq_two hd0 h2 (by rw [slotCoord_bandLine]; norm_num)
  obtain ⟨U', hU'U, hU'o, hAU', hdet', hfix⟩ := exists_fixed_caps hU hAU hφ hinj hdet hA hfr hz₁
    hpos (k := k) fun z hz hz2 => hyk ▸ hy2 z hz (hk.symm ▸ hz2)
  exact ⟨U', φ, hU'o, hAU', hφ.mono hU'U, hinj.mono hU'U, hdet', hA, hint, hfr, heq,
    fun z hz => huniq z (hU'U hz), hfix⟩

end Clasper
