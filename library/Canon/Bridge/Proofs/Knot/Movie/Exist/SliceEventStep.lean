import Canon.Bridge.Proofs.Knot.Movie.Exist.MorseStep
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.ImageFamily
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.SubFamily

/-!
# Events of moving slices

Near a time about which the surface is a moving link, in general position at the other times,
isotopies of windows make it still on both sides of the time, and between them it is still a
moving link. So the time has an event step for every closed property, and so has every singular
time of a fine surface.

## Main results

* `Canon.LinkCobordism.hasEventStep_of_isSliceFamily`,
  `Canon.LinkCobordism.IsFine.hasEventStep`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter

namespace Canon.LinkCobordism

open _root_.Knot (IsMovieClosed)

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁}
  {P : ∀ {X Y : Σ P : Diagram.PD, P.Orientation} (F : Knot.Frame X) (G : Knot.Frame Y),
    Knot.LinkCobordism F.link G.link → Prop} {deaths : Prop}

/-- An event of a moving link has an event step for every closed property. -/
theorem hasEventStep_of_isSliceFamily (hP : IsMovieClosed P deaths) {a b t : ℝ} {F : CurveFamily}
    (hF : T.IsSliceFamily a b F) (hat : a < t) (htb : t < b) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hgen : ∀ᶠ τ in 𝓝 t, τ ≠ t → T.IsGenericOver τ univ) : T.HasEventStep P t := by
  intro ε hε
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.1
    (hgen.and ((show ∀ᶠ τ in 𝓝 t, τ ∈ Ioo (max a 0) (min b 1) from isOpen_Ioo.mem_nhds
      ⟨max_lt hat ht.1, lt_min htb ht.2⟩).and
        (show ∀ᶠ τ in 𝓝 t, τ ∈ Metric.ball t ε from Metric.ball_mem_nhds t hε)))
  obtain ⟨d, hd, hdδ⟩ : ∃ d, 0 < d ∧ 3 * d < δ := ⟨δ / 4, by linarith, by linarith⟩
  have hin : ∀ τ ∈ Icc (t - 2 * d) (t + 2 * d), (τ ≠ t → T.IsGenericOver τ univ) ∧
      τ ∈ Ioo (max a 0) (min b 1) ∧ τ ∈ Metric.ball t ε := fun τ hτ => hnear (by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
  have hlo := hin (t - 2 * d) ⟨le_rfl, by linarith⟩
  have hhi := hin (t + 2 * d) ⟨by linarith, le_rfl⟩
  obtain ⟨hlo0, hlo1⟩ := hlo.2.1
  obtain ⟨hhi0, hhi1⟩ := hhi.2.1
  have hIcc : ∀ τ ∈ Icc (t - 2 * d) (t + 2 * d), τ ∈ Icc (0 : ℝ) 1 := fun τ hτ =>
    ⟨(le_max_right a 0).trans (hlo0.le.trans hτ.1), hτ.2.trans (hhi1.le.trans (min_le_right b 1))⟩
  -- stills on both sides
  obtain ⟨η₁, H₁, A, hη₁, hη₁d, hsub₁, hH₁', hstill₁⟩ := T.exists_stillWindow (t := t - d)
    ⟨by linarith [le_max_right a 0], by linarith [min_le_right b 1]⟩
    ((hin _ ⟨by linarith, by linarith⟩).1 (by linarith)) (half_pos hd)
  have hH₁ : IsWindowIsotopy (t - 2 * d) (t + 2 * d) H₁ := hH₁'.mono (by linarith) (by linarith)
  obtain ⟨Φ₁, hΦ₁⟩ := hH₁'.exists_map (L₀ := L₀) (L₁ := L₁)
    (hsub₁ (left_mem_Icc.2 (by linarith))).1 (hsub₁ (right_mem_Icc.2 (by linarith))).2
  obtain ⟨hT₁, hfr₁, -, hout₁, -⟩ := hΦ₁ T
  obtain ⟨hA, hgA, -⟩ := hstill₁ _ hT₁ hfr₁
  have hgen₁ : ∀ τ ∈ Icc (t - 2 * d) (t + 2 * d), τ ≠ t → (Φ₁ T).IsGenericOver τ univ :=
    fun τ hτ hne => by
      by_cases hm : τ ∈ Icc (t - d - 2 * η₁) (t - d + 2 * η₁)
      · exact hgA τ hm
      · exact ((hin τ hτ).1 hne).congr_time (hIcc τ hτ) fun q u v hq =>
          (hout₁ q u v fun h => hm (hq ▸ Ioo_subset_Icc_self h)).symm
  obtain ⟨η₂, H₂, B, hη₂, hη₂d, hsub₂, hH₂', hstill₂⟩ := (Φ₁ T).exists_stillWindow (t := t + d)
    ⟨by linarith [le_max_right a 0], by linarith [min_le_right b 1]⟩
    (hgen₁ _ ⟨by linarith, by linarith⟩ (by linarith)) (half_pos hd)
  have hH₂ : IsWindowIsotopy (t - 2 * d) (t + 2 * d) H₂ := hH₂'.mono (by linarith) (by linarith)
  obtain ⟨Φ₂, hΦ₂⟩ := hH₂'.exists_map (L₀ := L₀) (L₁ := L₁)
    (hsub₂ (left_mem_Icc.2 (by linarith))).1 (hsub₂ (right_mem_Icc.2 (by linarith))).2
  obtain ⟨hT₂, hfr₂, -, hout₂, -⟩ := hΦ₂ (Φ₁ T)
  obtain ⟨hB, hgB, -⟩ := hstill₂ _ hT₂ hfr₂
  have hH := hH₁.trans hH₂
  have hd' : ∀ {G : ℝ → SpaceTime ≃ SpaceTime} {u v : ℝ}, IsWindowIsotopy u v G →
      Differentiable ℝ (G 1) ∧ Differentiable ℝ (G 1).symm := fun hG =>
    ⟨(contDiff_apply_one hG.contDiff).differentiable (by simp),
      (contDiff_symm_apply_one hG.contDiff_symm).differentiable (by simp)⟩
  have hεlo := hlo.2.2
  have hεhi := hhi.2.2
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hεlo hεhi
  refine ⟨t - 2 * d, t - d, t + d, t + 2 * d, _, by linarith [hεlo.1], by linarith, by linarith,
    by linarith, by linarith, by linarith [hεhi.2], hH, fun T' hT' hfr' => ?_⟩
  have hcar : (Φ₂ (Φ₁ T)).carrier = (H₁ 1).trans (H₂ 1) '' T.carrier := by
    rw [hT₂, hT₁, image_image]
    rfl
  rw [eq_of_image_eq (hd' hH).1 (hd' hH).2 hT' hcar hfr'
    (isPositiveFrame_trans (hd' hH₁).1 (hd' hH₂).1 hfr₁ hfr₂)]
  have hgen₂ : ∀ τ ∈ Icc (t - 2 * d) (t + 2 * d), τ ≠ t →
      (Φ₂ (Φ₁ T)).IsGenericOver τ univ := fun τ hτ hne => by
    by_cases hm : τ ∈ Icc (t + d - 2 * η₂) (t + d + 2 * η₂)
    · exact hgB τ hm
    · exact (hgen₁ τ hτ hne).congr_time (hIcc τ hτ) fun q u v hq =>
        (hout₂ q u v fun h => hm (hq ▸ Ioo_subset_Icc_self h)).symm
  refine ⟨fun τ hτ hne => hgen₂ τ hτ fun e => hne ⟨by linarith, by linarith⟩,
    ⟨A, hA.congr (c := t - d - d / 2) (d := t - d + d / 2) ⟨by linarith, by linarith⟩
      fun q u v hq => (hout₂ q u v fun h => ?_).symm⟩, ⟨B, hB⟩, ?_⟩
  · linarith [h.1, hq.2]
  -- one moving link between them
  have himage : ∀ {S S' : LinkCobordism L₀ L₁} {H : ℝ → SpaceTime ≃ SpaceTime} {u v : ℝ}
      {G : CurveFamily}, IsWindowIsotopy u v H → S'.carrier = H 1 '' S.carrier →
      (∀ p w z, S.IsPositiveFrame p w z →
        S'.IsPositiveFrame (H 1 p) (fderiv ℝ (H 1) p w) (fderiv ℝ (H 1) p z)) →
      S.IsSliceFamily a b G → ∃ G', S'.IsSliceFamily a b G' := fun hH hcar hfr hG =>
    ⟨_, hG.image (contDiff_apply_one hH.contDiff) (hd' hH).2 (hH.snd_eq 1) hcar hfr⟩
  obtain ⟨F₁, hF₁⟩ := himage hH₁' hT₁ hfr₁ hF
  obtain ⟨F₂, hF₂⟩ := himage hH₂' hT₂ hfr₂ hF₁
  have hba : 0 < b - a := sub_pos.2 hF.1
  have hmem : ∀ τ ∈ Icc (t - 2 * d) (t + 2 * d), (τ - a) / (b - a) ∈ Icc (0 : ℝ) 1 := fun τ hτ =>
    ⟨div_nonneg (by linarith [le_max_left a 0, hτ.1]) hba.le,
      (div_le_one hba).2 (by linarith [min_le_left b 1, hτ.2])⟩
  have hsub := hF₂.subFamily (hmem (t - d) ⟨by linarith, by linarith⟩)
    (hmem (t + d) ⟨by linarith, by linarith⟩)
    ((div_lt_div_iff_of_pos_right hba).2 (by linarith))
  simp only [div_mul_cancel₀ _ hba.ne', add_sub_cancel] at hsub
  exact .of_isSliceFamily hP hsub (hgen₂ _ ⟨by linarith, by linarith⟩ (by linarith))
    (hgen₂ _ ⟨by linarith, by linarith⟩ (by linarith))

/-- Every singular time of a fine surface has an event step for every closed property; for one
that is not asked of deaths, if no point at that time is a local maximum of the time. -/
theorem IsFine.hasEventStep (hT : T.IsFine) (hP : IsMovieClosed P deaths) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hsing : ¬ T.IsGenericOver t univ)
    (hmax : ∀ q ∈ T.carrier, q.2 = t →
      IsLocalMaxOn (fun z : SpaceTime => z.2) T.carrier q → deaths) : T.HasEventStep P t := by
  have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne ht.1 fun e => hsing (e ▸ hT.generic_zero),
    lt_of_le_of_ne ht.2 fun e => hsing (e ▸ hT.generic_one)⟩
  rcases hT.event t ht hsing with ⟨p, rfl, hcrit, hvert, halone, hgen⟩ | ⟨a, b, F, s, hF, hs, e, -⟩
  · exact hasEventStep_of_isNondegenerateCriticalPoint hP hcrit hvert halone hgen hmax
  · have hba : 0 < b - a := sub_pos.2 hF.1
    refine hasEventStep_of_isSliceFamily hP hF ?_ ?_ ht'
      ((hT.eventually_isGenericOver ht').mono fun _ h => h.2)
    · linarith [mul_pos hs.1 hba]
    · linarith [mul_lt_of_lt_one_left hba hs.2]

end Canon.LinkCobordism

end
