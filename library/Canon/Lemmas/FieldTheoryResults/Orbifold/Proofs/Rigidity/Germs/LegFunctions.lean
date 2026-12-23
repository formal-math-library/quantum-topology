/-
A leg read in coordinates around the square, as functions of its distance from the base.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.Germs.Squeeze
import Canon.Lemmas.RibbonGraph.DiagramMap
import Canon.Lemmas.RibbonGraph.Pushdown.LegCoordinates
import Canon.Lemmas.RibbonGraph.Witness

/-!
# A leg next to its port in the prism

A map `T` of space reads a neighbourhood of a port `(a, level top, 0)`.  A framed curve that
leaves the port into the outside is there, as a function of the distance `s` from the base, a
graph `(Y s, fromEnd top s, X s)`, and its framing is a positive multiple of the differential of
`T` at `(ρ s, 0, 1)` up to multiples of the velocity.

## Main definitions

* `FieldTheoryResults.Orbifold.Germs.IsLegData`: the functions of a leg.

## Main results

* `FieldTheoryResults.Orbifold.Germs.exists_legData`: every leg has them.
-/

open RibbonGraphB Set Filter
open scoped ContDiff Topology

noncomputable section

namespace FieldTheoryResults.Orbifold.Germs

/-- The distance `σ` along a leg from its base and the leg as a graph over this distance, up to
the parameter `η₀`. -/
structure IsLegData (T : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (γ ν : ℝ → ℝ × ℝ × ℝ) (top : Bool) (a m η₀ : ℝ)
    (σ Y X ρ : ℝ → ℝ) : Prop where
  pos : 0 < η₀
  contDiff_dist : ContDiff ℝ ∞ σ
  contDiff_ordinate : ContDiff ℝ ∞ Y
  contDiff_height : ContDiff ℝ ∞ X
  contDiff_slope : ContDiff ℝ ∞ ρ
  dist_zero : σ 0 = 0
  deriv_dist_pos : ∀ u ∈ Icc 0 η₀, 0 < deriv σ u
  ordinate_zero : Y 0 = a ∧ deriv Y 0 = m
  height_zero : X 0 = 0 ∧ deriv X 0 = 0
  curve_eq : ∀ u ∈ Icc 0 η₀, γ u = T (Y (σ u), fromEnd top (σ u), X (σ u))
  framing_eq : ∀ u ∈ Icc 0 η₀, ∃ β > (0 : ℝ), ∃ κ : ℝ,
    ν u = β • fderiv ℝ T (Y (σ u), fromEnd top (σ u), X (σ u)) (ρ (σ u), 0, 1) + κ • deriv γ u

/-- A vector in a frame, by determinants. -/
theorem det3_smul_eq (a b c f : ℝ × ℝ × ℝ) :
    det3 a b c • f = det3 f b c • a + det3 a f c • b + det3 a b f • c := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [det3] <;> ring

/-- The derivative of the signed distance along a vertical coordinate. -/
theorem hasDerivAt_fromEnd (top : Bool) (s : ℝ) :
    HasDerivAt (fromEnd top) (outward top) s := by
  unfold fromEnd
  simpa using ((hasDerivAt_id s).const_mul (outward top)).const_add (level top)

/-- **The functions of a leg**: a curve leaving the port outwards with the slope `m`, framed by
the front. -/
theorem exists_legData {T : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {γ ν : ℝ → ℝ × ℝ × ℝ} {top : Bool}
    {a m b : ℝ} (hT : ContDiff ℝ ∞ T) (hγ : ContDiff ℝ ∞ γ) (hν : ContDiff ℝ ∞ ν)
    (hdet : 0 < det3 (fderiv ℝ T (a, level top, 0) (1, 0, 0))
      (fderiv ℝ T (a, level top, 0) (0, 1, 0)) (fderiv ℝ T (a, level top, 0) (0, 0, 1)))
    (h0 : γ 0 = T (a, level top, 0)) (hb : 0 < b)
    (hd : deriv γ 0 = b • fderiv ℝ T (a, level top, 0) (m, outward top, 0))
    (hf : 0 < det3 (fderiv ℝ T (a, level top, 0) (1, 0, 0))
      (fderiv ℝ T (a, level top, 0) (0, 1, 0)) (ν 0)) :
    ∃ (η₀ : ℝ) (σ Y X ρ : ℝ → ℝ), IsLegData T γ ν top a m η₀ σ Y X ρ := by
  set p₀ : ℝ × ℝ × ℝ := (a, level top, 0)
  obtain ⟨O, inv, hO, hpO, hinv, hinv0, hTinv⟩ :=
    RibbonGraphB.Pushdown.exists_smooth_inverse hT hdet
  have hpre : IsOpen (γ ⁻¹' O) := hO.preimage hγ.continuous
  obtain ⟨G, hG, hGev⟩ := exists_extension (f := inv ∘ γ) hpre
    (hinv.comp hγ.contDiffOn fun u hu => hu) isCompact_singleton
    (singleton_subset_iff.2 (show γ 0 ∈ O from h0 ▸ hpO))
  rw [nhdsSet_singleton] at hGev
  have hGT : ∀ᶠ u in 𝓝 0, T (G u) = γ u := by
    filter_upwards [hGev, hpre.mem_nhds (show γ 0 ∈ O from h0 ▸ hpO)] with u hu hu'
    rw [hu]
    exact hTinv _ hu'
  have hG0 : G 0 = p₀ := by
    rw [hGev.self_of_nhds, Function.comp_apply, h0, hinv0]
  have hinj := injective_of_det3_pos _ hdet
  have hG' : deriv G 0 = b • (m, outward top, 0) := by
    refine hinj ?_
    have h1 := ((hT.differentiable (by simp) (G 0)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hG.differentiable (by simp) 0).hasDerivAt).congr_of_eventuallyEq
        (hGT.mono fun u hu => hu.symm)
    rw [hG0] at h1
    rw [map_smul, ← hd, h1.deriv]
  set σ : ℝ → ℝ := fun u => toEnd top (G u).2.1
  have hσs : ContDiff ℝ ∞ σ := (contDiff_toEnd top).comp hG.snd.fst
  have hσ0 : σ 0 = 0 := by simp [σ, hG0, p₀, toEnd]
  have hσ' : deriv σ 0 = b := by
    have h1 : HasDerivAt (fun u => (G u).2.1) (b * outward top) 0 := by
      have := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          (hG.differentiable (by simp) 0).hasDerivAt
      simpa [hG', Function.comp_def] using this
    have h2 : HasDerivAt σ (outward top * (b * outward top)) 0 :=
      (h1.sub_const _).const_mul _
    rw [h2.deriv, ← mul_assoc, mul_comm (outward top) b, mul_assoc, outward_mul_self, mul_one]
  obtain ⟨η₁, hη₁, hpos⟩ : ∃ η₁ > 0, ∀ u ∈ Icc (-η₁) η₁, 0 < deriv σ u := by
    have h : ∀ᶠ u in 𝓝 0, 0 < deriv σ u :=
      (hσs.continuous_deriv (by simp)).continuousAt.eventually_const_lt (hσ' ▸ hb)
    obtain ⟨l, u, hlu, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 h
    refine ⟨min (-l) u / 2, by linarith [lt_min (neg_pos.2 hlu.1) hlu.2], fun x hx => hsub ⟨?_, ?_⟩⟩
    · linarith [hx.1, min_le_left (-l) u, lt_min (neg_pos.2 hlu.1) hlu.2]
    · linarith [hx.2, min_le_right (-l) u, lt_min (neg_pos.2 hlu.1) hlu.2]
  obtain ⟨φ, hφ, -, hφσ⟩ := exists_inverse_on hσs (by linarith : -η₁ ≤ η₁) hpos
  have hφ0 : φ 0 = 0 := by simpa [hσ0] using hφσ 0 ⟨by linarith, hη₁.le⟩
  have hφ' : deriv φ 0 = b⁻¹ := by
    have h1 : HasDerivAt (fun u => φ (σ u)) (deriv φ 0 * b) 0 := by
      have := ((hφ.differentiable (by simp) (σ 0)).hasDerivAt).comp (0 : ℝ)
        (hσs.differentiable (by simp) 0).hasDerivAt
      rw [hσ', hσ0] at this
      exact this
    have h2 : HasDerivAt (fun u => φ (σ u)) 1 0 := (hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq
      (Filter.mem_of_superset (Ioo_mem_nhds (by linarith : -η₁ < 0) hη₁)
        fun u hu => hφσ u (Ioo_subset_Icc_self hu))
    exact eq_inv_of_mul_eq_one_left (h1.unique h2)
  set Y : ℝ → ℝ := fun s => (G (φ s)).1
  set X : ℝ → ℝ := fun s => (G (φ s)).2.2
  have hYs : ContDiff ℝ ∞ Y := hG.fst.comp hφ
  have hXs : ContDiff ℝ ∞ X := hG.snd.snd.comp hφ
  have hGφ : HasDerivAt (fun s => G (φ s)) (b⁻¹ • deriv G 0) 0 := by
    have := (hG.differentiable (by simp) (φ 0)).hasDerivAt.scomp (0 : ℝ)
      (hφ.differentiable (by simp) 0).hasDerivAt
    rwa [hφ', hφ0] at this
  rw [hG', smul_smul, inv_mul_cancel₀ hb.ne', one_smul] at hGφ
  -- the leg as a graph
  set Pt : ℝ → ℝ × ℝ × ℝ := fun s => (Y s, fromEnd top s, X s)
  have hPts : ContDiff ℝ ∞ Pt := hYs.prodMk ((contDiff_fromEnd top).prodMk hXs)
  have hPt : ∀ u ∈ Icc (-η₁) η₁, Pt (σ u) = G u := fun u hu => by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [Pt, Y, hφσ u hu]
    · simp [Pt, σ, fromEnd_toEnd]
    · simp [Pt, X, hφσ u hu]
  -- the framing
  set V : ℝ → ℝ × ℝ × ℝ := fun s => fderiv ℝ T (Pt s) (deriv Pt s)
  set E₁ : ℝ → ℝ × ℝ × ℝ := fun s => fderiv ℝ T (Pt s) (1, 0, 0)
  set E₃ : ℝ → ℝ × ℝ × ℝ := fun s => fderiv ℝ T (Pt s) (0, 0, 1)
  set q : ℝ → ℝ := fun s => outward top * det3 (E₁ s) (V s) (ν (φ s))
  set J : ℝ → ℝ := fun s => det3 (E₁ s) (fderiv ℝ T (Pt s) (0, 1, 0)) (E₃ s)
  have hDT : ∀ v : ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ v →
      ContDiff ℝ ∞ fun s => fderiv ℝ T (Pt s) (v s) := fun v hv =>
    ((hT.fderiv_right (m := ∞) le_rfl).comp hPts).clm_apply hv
  have hE₁ : ContDiff ℝ ∞ E₁ := hDT _ contDiff_const
  have hE₃ : ContDiff ℝ ∞ E₃ := hDT _ contDiff_const
  have hV : ContDiff ℝ ∞ V := hDT _ (contDiff_infty_iff_deriv.1 hPts).2
  have hnu : ContDiff ℝ ∞ fun s => ν (φ s) := hν.comp hφ
  have hdet3 : ∀ {f g k : ℝ → ℝ × ℝ × ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → ContDiff ℝ ∞ k →
      ContDiff ℝ ∞ fun s => det3 (f s) (g s) (k s) := fun hf hg hk => by
    have := hf.fst; have := hf.snd.fst; have := hf.snd.snd
    have := hg.fst; have := hg.snd.fst; have := hg.snd.snd
    have := hk.fst; have := hk.snd.fst; have := hk.snd.snd
    simp only [det3]
    fun_prop
  have hq : ContDiff ℝ ∞ q := contDiff_const.mul (hdet3 hE₁ hV hnu)
  have hJ : ContDiff ℝ ∞ J := hdet3 hE₁ (hDT _ contDiff_const) hE₃
  have hPt0 : Pt 0 = p₀ := by
    have := hPt 0 ⟨by linarith, hη₁.le⟩
    rwa [hσ0, hG0] at this
  have hY' : HasDerivAt Y m 0 :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hGφ
  have hX' : HasDerivAt X 0 0 :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hGφ
  have hY0 : Y 0 = a ∧ deriv Y 0 = m := ⟨congrArg Prod.fst hPt0, hY'.deriv⟩
  have hX0 : X 0 = 0 ∧ deriv X 0 = 0 :=
    ⟨congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) hPt0, hX'.deriv⟩
  have hPt' : deriv Pt 0 = (m, outward top, 0) :=
    (hY'.prodMk ((hasDerivAt_fromEnd top 0).prodMk hX')).deriv
  have hq0 : 0 < q 0 := by
    have e : (m, outward top, (0 : ℝ)) = m • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) +
        outward top • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) := by simp
    simp only [q, E₁, V, hPt', hPt0, hφ0]
    rw [e, map_add, map_smul, map_smul]
    have hlin : ∀ v w f : ℝ × ℝ × ℝ,
        det3 v (m • v + outward top • w) f = outward top * det3 v w f := fun v w f => by
      simp [det3]
      ring
    rw [hlin, ← mul_assoc, outward_mul_self, one_mul]
    exact hf
  have hJ0 : 0 < J 0 := by simpa [J, E₁, E₃, hPt0] using hdet
  obtain ⟨ρ, hρ, hρev⟩ := exists_extension
    (f := fun s => outward top * det3 (ν (φ s)) (V s) (E₃ s) / q s)
    (isOpen_lt (continuous_const (y := (0 : ℝ))) hq.continuous)
    ((contDiff_const.mul (hdet3 hnu hV hE₃)).contDiffOn.div hq.contDiffOn fun s hs => ne_of_gt hs)
    isCompact_singleton (singleton_subset_iff.2 hq0)
  rw [nhdsSet_singleton] at hρev
  have hall : ∀ᶠ u in 𝓝 0, (0 < q (σ u) ∧ 0 < J (σ u) ∧
      ρ (σ u) = outward top * det3 (ν (φ (σ u))) (V (σ u)) (E₃ (σ u)) / q (σ u)) ∧
      T (G u) = γ u := by
    have hσc : Tendsto σ (𝓝 0) (𝓝 0) := by simpa [hσ0] using hσs.continuous.tendsto 0
    exact (hσc.eventually ((hq.continuous.continuousAt.eventually_const_lt hq0).and
      ((hJ.continuous.continuousAt.eventually_const_lt hJ0).and hρev))).and hGT
  obtain ⟨η₂, hη₂, hball⟩ := Metric.eventually_nhds_iff.1 hall
  refine ⟨min η₁ η₂ / 2, σ, Y, X, ρ, half_pos (lt_min hη₁ hη₂), hσs, hYs, hXs, hρ, hσ0,
    fun u hu => hpos u ⟨by linarith [hu.1],
      by linarith [hu.2, min_le_left η₁ η₂, lt_min hη₁ hη₂]⟩, hY0, hX0, fun u hu => ?_,
    fun u hu => ?_⟩
  all_goals
    have hu1 : u ∈ Ioo (-η₁) η₁ := ⟨by linarith [hu.1],
      by linarith [hu.2, min_le_left η₁ η₂, lt_min hη₁ hη₂]⟩
    obtain ⟨⟨hqu, hJu, hρu⟩, hTu⟩ := hball (y := u) (by
      rw [Real.dist_eq, sub_zero, abs_lt]
      constructor <;> linarith [hu.1, hu.2, min_le_right η₁ η₂, lt_min hη₁ hη₂])
    have hP : Pt (σ u) = G u := hPt u (Ioo_subset_Icc_self hu1)
  · show γ u = T (Pt (σ u))
    rw [hP, hTu]
  · set s := σ u with hs
    have hv : deriv γ u = deriv σ u • V s := by
      have h1 : γ =ᶠ[𝓝 u] fun x => T (Pt (σ x)) := by
        have hI : ∀ᶠ x in 𝓝 u, x ∈ Ioo (-η₁) η₁ := Ioo_mem_nhds hu1.1 hu1.2
        have hB : ∀ᶠ x in 𝓝 u, dist x 0 < η₂ := by
          refine (isOpen_lt (continuous_id.dist continuous_const) continuous_const).mem_nhds ?_
          show dist u 0 < η₂
          rw [Real.dist_eq, sub_zero, abs_lt]
          constructor <;> linarith [hu.1, hu.2, min_le_right η₁ η₂, lt_min hη₁ hη₂]
        filter_upwards [hI, hB] with x hx hx'
        rw [hPt x (Ioo_subset_Icc_self hx), (hball hx').2]
      rw [h1.deriv_eq]
      exact (((hT.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u
        ((hPts.differentiable (by simp) _).hasDerivAt.scomp u
          (hσs.differentiable (by simp) u).hasDerivAt)).deriv).trans (by rw [map_smul]; rfl)
    have hφs : φ s = u := hφσ u (Ioo_subset_Icc_self hu1)
    have hd0 : det3 (E₁ s) (V s) (E₃ s) = outward top * J s := by
      have hy' : HasDerivAt (fun x => (Pt x).2.1) (deriv Pt s).2.1 s :=
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt s
            (hPts.differentiable (by simp) s).hasDerivAt
      have hy : (deriv Pt s).2.1 = outward top := hy'.unique (hasDerivAt_fromEnd top s)
      simp only [E₁, V, E₃, J]
      rw [det3_map]
      simp [det3, hy, mul_comm]
    have ho := outward_mul_self top
    have hσu : 0 < deriv σ u := hpos u (Ioo_subset_Icc_self hu1)
    refine ⟨q s / J s, div_pos hqu hJu,
      outward top * det3 (E₁ s) (ν (φ s)) (E₃ s) / (J s * deriv σ u), ?_⟩
    have key := det3_smul_eq (E₁ s) (V s) (E₃ s) (ν (φ s))
    rw [hd0, hφs] at key
    have hsplit : fderiv ℝ T (Pt s) (ρ s, 0, 1) = ρ s • E₁ s + E₃ s := by
      rw [show ((ρ s, 0, 1) : ℝ × ℝ × ℝ) = ρ s • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) +
        ((0 : ℝ), (0 : ℝ), (1 : ℝ)) by simp, map_add, map_smul]
    show ν u = _ • fderiv ℝ T (Pt s) (ρ s, 0, 1) + _
    rw [hsplit, hv, hρu, hφs, smul_smul, smul_add, smul_smul]
    have hne : outward top * J s ≠ 0 :=
      mul_ne_zero (by cases top <;> simp [outward]) hJu.ne'
    refine smul_right_injective _ hne ?_
    show (outward top * J s) • ν u = (outward top * J s) • _
    rw [key, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
    have hqd : q s = outward top * det3 (E₁ s) (V s) (ν u) := by simp [q, hφs]
    match_scalars <;> field_simp
    · linear_combination (-det3 (ν u) (V s) (E₃ s)) * ho
    · linear_combination (-det3 (E₁ s) (ν u) (E₃ s)) * ho
    · rw [hqd]
      linear_combination (-det3 (E₁ s) (V s) (ν u)) * ho

end FieldTheoryResults.Orbifold.Germs

end
