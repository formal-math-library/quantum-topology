/-
The plane charts of a graph clasper.
-/
import Canon.Lemmas.Checks.Clasper.FlatCharts.Germ
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds

/-!
# The plane charts of a graph clasper

The star charts of a graph clasper, restricted to the plane of height zero, are plane charts of the
decomposed surface.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

variable {nl nd nn ne : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M} {γ : Set M}
  {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M}
  {edge : Fin ne → Set M} {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
  {twist : Fin ne → Bool} {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

/-- **Star charts restrict to plane charts.** -/
theorem IsAtlas.isPlaneAtlas (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) :
    IsPlaneAtlas I γ leaf diskLeaf node edge ends twist fun c ζ => χ c (0, ζ) := by
  have hsm : ∀ c, ∀ p ∈ chartDomain c, ContMDiffAt 𝓘(ℝ, ℝ × ℂ) I ∞ (χ c) p := fun c p hp =>
    (h.1 c).contMDiffAt ((isOpen_chartDomain c).mem_nhds hp)
  have h0 : ∀ c : Fin nl ⊕ Fin nd ⊕ Fin nn, ∀ p ∈ stdStar c, ((0 : ℝ), p.2) = p := fun c p hp =>
    Prod.ext (fst_eq_zero_of_mem_stdStar hp).symm rfl
  have hD : ∀ c : Fin nl ⊕ Fin nd ⊕ Fin nn, ∀ p ∈ stdStar c, ((0 : ℝ), p.2) ∈ chartDomain c :=
    fun c p hp => (h0 c p hp).symm ▸ stdStar_subset_chartDomain c hp
  have hj : ∀ ζ : ℂ, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ (fun ζ : ℂ => ((0 : ℝ), ζ)) ζ := fun ζ =>
    (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffAt
  have hflip0 : ∀ (b : Bool) (ζ : ℂ), (stdFlip b (0, ζ)).1 = 0 := fun b ζ => by
    cases b <;> simp [stdFlip]
  have hder : ∀ (c : Fin nl ⊕ Fin nd ⊕ Fin nn) (ζ : ℂ), ((0 : ℝ), ζ) ∈ chartDomain c → ∀ v : ℂ,
      mfderiv 𝓘(ℝ, ℂ) I (fun ζ => χ c (0, ζ)) ζ v =
        mfderiv 𝓘(ℝ, ℝ × ℂ) I (χ c) (0, ζ) ((0 : ℝ), v) := fun c ζ hζ v => by
    have h1 := mfderiv_comp ζ ((hsm c _ hζ).mdifferentiableAt (by simp))
      ((hj ζ).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv, (hasFDerivAt_prodMk_right (0 : ℝ) ζ).fderiv] at h1
    exact congrArg (fun L : ℂ →L[ℝ] E => L v) h1
  refine ⟨fun c p hp => ?_, fun c p hp => ?_, fun c p hp => (h.2.1 c _ (hD c p hp)).1, fun l => ?_,
    fun d => ?_, fun v => ?_, fun x => ?_, fun x y hxy he q hq => ?_, fun c c' p hp p' hp' e => ?_,
    fun l => ?_, fun v => ?_, fun e => ?_, fun d ζ hζ hγ => ?_⟩
  · have hc : ContinuousAt (fun ζ : ℂ => ((0 : ℝ), ζ)) p.2 := (hj p.2).continuousAt
    filter_upwards [hc.eventually ((isOpen_chartDomain c).mem_nhds (hD c p hp))] with ζ hζ
    exact (hsm c _ hζ).comp ζ (hj ζ)
  · rintro v w hvw
    obtain ⟨A, hA, -⟩ := (h.2.1 c _ (hD c p hp)).2
    have h1 := hder c p.2 (hD c p hp)
    exact congrArg Prod.snd (A.injective
      ((hA _).trans ((((h1 v).symm.trans hvw).trans (h1 w)).trans (hA _).symm)))
  · rw [h.2.2.1 l]
    exact image_congr fun p hp => congrArg _ (h0 (Sum.inl l) p (Or.inl hp)).symm
  · rw [h.2.2.2.1 d]
    exact image_congr fun p hp => congrArg _ (h0 (Sum.inr (Sum.inl d)) p (Or.inl hp)).symm
  · rw [h.2.2.2.2.1 v]
    exact image_congr fun p hp => congrArg _ (h0 (Sum.inr (Sum.inr v)) p (Or.inl hp)).symm
  · rw [h.2.2.2.2.2.1 x, image_image]
    exact image_congr fun p hp => congrArg _ (Prod.ext hp.1 rfl)
  · have hx : slotRot (endSlot x) q ∈ chartDomain (endConstituent x) :=
      slotRot_image_stdBand_subset_chartDomain x (mem_image_of_mem _ hq)
    have hy : slotRot (endSlot y) (stdFlip (twist (ends x).1) q) ∈ chartDomain (endConstituent y) :=
      slotRot_image_stdBand_subset_chartDomain y
        (mem_image_of_mem _ (stdFlip_mem_stdBand _ hq))
    have hq0 : ((0 : ℝ), q.2) = q := Prod.ext hq.1.symm rfl
    have hov : ((0 : ℝ), q.2) ∈ stdOverlap := ⟨by simp, lt_of_lt_of_le (by norm_num) hq.2.1,
      lt_of_le_of_lt hq.2.2.1 (by norm_num), lt_of_le_of_lt hq.2.2.2 (by norm_num)⟩
    have c0 : ContinuousAt (fun ζ : ℂ => ((0 : ℝ), ζ)) q.2 := (hj q.2).continuousAt
    have c1 : ContinuousAt (fun ζ : ℂ => slotRot (endSlot x) ((0 : ℝ), ζ)) q.2 :=
      (smoothPosAt_slotRot (endSlot x) _).continuousAt.comp c0
    have c2 : ContinuousAt
        (fun ζ : ℂ => slotRot (endSlot y) (stdFlip (twist (ends x).1) ((0 : ℝ), ζ))) q.2 :=
      (smoothPosAt_slotRot (endSlot y) _).continuousAt.comp
        ((smoothPosAt_flip _ _).continuousAt.comp c0)
    filter_upwards [c0.eventually (isOpen_stdOverlap.mem_nhds hov),
      c1.eventually ((isOpen_chartDomain (endConstituent x)).mem_nhds (by simpa only [hq0])),
      c2.eventually ((isOpen_chartDomain (endConstituent y)).mem_nhds (by simpa only [hq0]))]
      with ζ a0 a1 a2
    have e2 : ((0 : ℝ), (slotRot (endSlot y) (stdFlip (twist (ends x).1) (0, ζ))).2) =
        slotRot (endSlot y) (stdFlip (twist (ends x).1) (0, ζ)) :=
      Prod.ext (hflip0 _ ζ).symm rfl
    show χ _ (slotRot _ (0, ζ)) = χ _ _
    rw [e2]
    exact (h.2.2.2.2.2.2.1 _ _ _ _ a1 a2).2 (Or.inr ⟨x, y, hxy, he, rfl, rfl, _, a0, rfl, rfl⟩)
  · have h1 := (h.2.2.2.2.2.2.1 c c' _ _ (hD c p hp) (hD c' p' hp')).1 e
    rw [h0 c p hp, h0 c' p' hp'] at h1
    refine h1.imp id ?_
    rintro ⟨x, y, hxy, he, rfl, rfl, q, hq, rfl, rfl⟩
    refine ⟨x, y, hxy, he, rfl, rfl, q, ?_, rfl, rfl⟩
    rcases lt_or_ge 2 q.2.re with h2 | h2
    · obtain ⟨-, -, -, hb⟩ := mem_stdBand_of_mem_stdStar hp (k := endSlot x)
        (by rwa [slotRotInv_slotRot])
      rwa [slotRotInv_slotRot] at hb
    · have hr : (stdFlip (twist (ends x).1) q).2.re = 26 / 5 - q.2.re := by
        cases twist (ends x).1 <;> simp [stdFlip]
      obtain ⟨-, -, -, hb⟩ := mem_stdBand_of_mem_stdStar hp' (k := endSlot y)
        (by rw [slotRotInv_slotRot, hr]; linarith)
      rw [slotRotInv_slotRot] at hb
      rw [← stdFlip_stdFlip (twist (ends x).1) q]
      exact stdFlip_mem_stdBand _ hb
  · rw [h.2.2.1 l, disjoint_left]
    rintro _ ⟨p, hp, rfl⟩
    exact h.2.2.2.2.2.2.2.1 l p (stdPiece_subset_chartDomain (nd := nd) (nn := nn) (Sum.inl l) hp)
  · rw [h.2.2.2.2.1 v, disjoint_left]
    rintro _ ⟨p, hp, rfl⟩
    exact h.2.2.2.2.2.2.2.2.1 v p
      (stdPiece_subset_chartDomain (nl := nl) (nd := nd) (Sum.inr (Sum.inr v)) hp)
  · obtain ⟨x, rfl⟩ : ∃ x, (ends x).1 = e := ⟨ends.symm (e, false), by rw [ends.apply_symm_apply]⟩
    rw [h.2.2.2.2.2.1 x, disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ hγ
    have hpD := slotRot_image_stdBand_subset_chartDomain x hp
    have hn : 1 / 2 < ‖p.2‖ := by
      obtain ⟨q, hq, rfl⟩ := hp
      rw [← norm_slotRotInv_snd (endSlot x), slotRotInv_slotRot]
      linarith [hq.2.1, Complex.re_le_norm q.2]
    generalize endConstituent x = c at hpD hγ
    rcases c with l | d | v
    · exact h.2.2.2.2.2.2.2.1 l p hpD hγ
    · obtain ⟨F, hF, hFγ⟩ := h.2.2.2.2.2.2.2.2.2 d
      exact lt_asymm hn (hF _ ((hFγ p hpD).1 hγ))
    · exact h.2.2.2.2.2.2.2.2.1 v p hpD hγ
  · obtain ⟨F, hF, hFγ⟩ := h.2.2.2.2.2.2.2.2.2 d
    set c : Fin nl ⊕ Fin nd ⊕ Fin nn := Sum.inr (Sum.inl d) with hc
    have hζD : ((0 : ℝ), ζ) ∈ chartDomain c := stdPiece_subset_chartDomain c hζ
    have hζF : ζ ∈ F := (hFγ _ hζD).1 hγ
    refine ⟨mem_interior_iff_mem_nhds.2 ?_, fun t => χ c (t, ζ), ?_, rfl, ?_, ?_⟩
    · have hb : Metric.ball (0 : ℂ) (1 / 2) ∈ 𝓝 ζ :=
        Metric.isOpen_ball.mem_nhds (by simpa using hF ζ hζF)
      filter_upwards [hb] with z hz
      have hz : ‖z‖ < 1 / 2 := by simpa using hz
      exact ⟨rfl, hz.le.trans (by norm_num), fun k => (Complex.re_le_norm _).trans
        ((norm_slotRotInv_snd k ((0 : ℝ), z)).le.trans (hz.le.trans (by norm_num)))⟩
    · have hi : ContinuousAt (fun t : ℝ => (t, ζ)) 0 := by fun_prop
      filter_upwards [hi.eventually ((isOpen_chartDomain c).mem_nhds hζD)] with t ht
      exact (hsm c _ ht).comp t (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffAt
    · -- near the crossing the set is the vertical segment
      have hl := ((h.2.1 c _ hζD).2.isLocalDiffeomorphAt (BoundarylessManifold.isInteriorPoint' _)
        (((isOpen_chartDomain c).eventually_mem hζD).mono fun p hp => hsm c p hp)).map_nhds_eq'
      have h1 : χ c ⁻¹' γ =ᶠ[𝓝 ((0 : ℝ), ζ)] univ ×ˢ {ζ} := by
        have h2 : ∀ᶠ p : ℝ × ℂ in 𝓝 ((0 : ℝ), ζ), p.2 ∉ F.erase ζ :=
          continuousAt_snd.eventually ((F.erase ζ).finite_toSet.isClosed.isOpen_compl.mem_nhds
            (by simp))
        filter_upwards [(isOpen_chartDomain c).eventually_mem hζD, h2] with p hp hpF
        refine propext ((hFγ p hp).trans ⟨fun hpF' => ⟨mem_univ _, ?_⟩, fun hp' => ?_⟩)
        · by_contra hne
          exact hpF (Finset.mem_erase.2 ⟨hne, hpF'⟩)
        · rwa [show p.2 = ζ from hp'.2]
      have h3 : 𝓝[χ c ⁻¹' γ] ((0 : ℝ), ζ) = map (fun t : ℝ => (t, ζ)) (𝓝 0) := by
        rw [nhdsWithin_eq_iff_eventuallyEq.2 h1, nhdsWithin_prod_eq, nhdsWithin_univ,
          nhdsWithin_singleton, prod_pure]
      calc map (fun t => χ c (t, ζ)) (𝓝 0) = map (χ c) (𝓝[χ c ⁻¹' γ] ((0 : ℝ), ζ)) := by
            rw [h3, map_map]
            rfl
        _ = map (χ c) (𝓝 ((0 : ℝ), ζ)) ⊓ 𝓟 γ := by
            rw [nhdsWithin, map_inf_principal_preimage]
        _ = 𝓝[γ] (χ c (0, ζ)) := by rw [hl, nhdsWithin]
    · rintro ⟨w, hw⟩
      obtain ⟨A, hA, -⟩ := (h.2.1 c _ hζD).2
      have hi : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℂ) (fun t : ℝ => (t, ζ)) 0 :=
        (hasFDerivAt_prodMk_left (0 : ℝ) ζ).differentiableAt.mdifferentiableAt
      have h1 := mfderiv_comp (0 : ℝ) ((hsm c _ hζD).mdifferentiableAt (by simp)) hi
      rw [mfderiv_eq_fderiv, (hasFDerivAt_prodMk_left (0 : ℝ) ζ).fderiv] at h1
      have h2 : mfderiv 𝓘(ℝ, ℝ) I (fun t => χ c (t, ζ)) 0 (1 : ℝ) =
          mfderiv 𝓘(ℝ, ℝ × ℂ) I (χ c) (0, ζ) ((1 : ℝ), (0 : ℂ)) :=
        congrArg (fun L : ℝ →L[ℝ] E => L 1) h1
      have h3 := A.injective ((hA _).trans
        (((hder c ζ hζD w).symm.trans (hw.trans h2)).trans (hA _).symm))
      exact zero_ne_one (congrArg Prod.fst h3)

end Clasper
