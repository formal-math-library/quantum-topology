/-
Vertical ribbons begun anew.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.ColumnGraph
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.ColumnRead
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Prepared
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Rewind
import Canon.DefectTQFT.Proofs.FRS.NormalForm.LegLaws
import Canon.Lemmas.Analysis.EndInverse
import Canon.Lemmas.Analysis.IncreasingExtend
import Canon.Lemmas.Analysis.SmoothReparam
import Canon.Lemmas.Clasper.ArcReparam
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.FrameChart
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.FrameGerm

/-!
# Standard beginnings

A vertical ribbon which near the double stands over its insertion, framed over the direction of
the mark, is parametrised anew and its framing turned within its class, so that it begins as the
standard one.

## Main results

* `DefectTQFT.FRS.IsPlainColumn.exists_restart`: one ribbon.
* `DefectTQFT.FRS.Network.IsPrepared.exists_restarted`: all of them, with the same vectors.
-/

open CategoryTheory Set Filter
open Real (smoothTransition)
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

section

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) ∞ X]

omit [IsManifold (𝓡∂ 2) ∞ X] in
/-- The velocity of a curve over one point. -/
theorem curveVelocity_vertical {f : ℝ → X × ℝ} {φ : ℝ → ℝ} {p : X} {s d : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hφ : HasDerivAt φ d s)
    (he : f =ᶠ[𝓝[Icc 0 1] s] fun t => (p, φ t)) : curveVelocity f s = (0, d) := by
  have h1 := ((hasMFDerivWithinAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓡∂ 2) p (Icc (0 : ℝ) 1) s).prodMk
    hφ.hasFDerivAt.hasFDerivWithinAt.hasMFDerivWithinAt).congr_of_eventuallyEq he
      (he.self_of_nhdsWithin hs)
  refine (congrArg (fun L => L (1 : ℝ)) (h1.mfderivWithin
    ((uniqueDiffOn_Icc zero_lt_one s hs).uniqueMDiffWithinAt))).trans ?_
  exact Prod.ext rfl (one_smul ℝ d)

/-- A field along a curve over one point is continuous when its height and its components are. -/
theorem continuousOn_vertical_iff {γ : ℝ → ℝ} {v : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ} {p : X}
    {S : Set ℝ} :
    ContinuousOn (fun s => (⟨(p, γ s), v s⟩ :
      TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (X × ℝ))) S ↔
      ContinuousOn γ S ∧ ContinuousOn v S := by
  have e : ∀ s s₀, (trivializationAt (EuclideanSpace ℝ (Fin 2) × ℝ)
      (TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))) (p, γ s₀)
      (⟨(p, γ s), v s⟩ : TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (X × ℝ))).2 = v s := fun s s₀ =>
    (tangentBundleCore ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (X × ℝ)).coordChange_self
      (achart (ModelProd (EuclideanHalfSpace 2) ℝ) (p, γ s)) _
      (mem_chart_source (ModelProd (EuclideanHalfSpace 2) ℝ) (p, γ s)) (v s)
  simp only [ContinuousOn, FiberBundle.continuousWithinAt_totalSpace
    (EuclideanSpace ℝ (Fin 2) × ℝ), e]
  refine ⟨fun h => ⟨fun s hs => (h s hs).1.snd, fun s hs => (h s hs).2⟩,
    fun h s hs => ⟨continuousWithinAt_const.prodMk (h.1 s hs), h.2 s hs⟩⟩

end

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {b : X.Bulk} {F : BulkFrame X b} {above : Bool} {f : ℝ → X.carrier × ℝ}
  {ν : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ} {m a δ : ℝ}

omit [RightRigidCategory C] in
/-- Up to the quarter of its parameters a standard ribbon stands over its insertion, framed over
one direction. -/
theorem BulkFrame.column_of_le (F : BulkFrame X b) (R m a : ℝ) (above : Bool) {s : ℝ}
    (hs : s ≤ 1 / 4) :
    F.columnStrand R m above s = (X.bulkPt b, columnSide above * columnHeight R m s) ∧
      F.columnFraming a above s =
        ((columnSide above * (1 - s)) • F.diff (0, 0) (1, a), s) := by
  have hp : columnProfile s = 0 := by
    rw [columnProfile, expNegInvGlue.zero_of_nonpos (by linarith), zero_div]
  refine ⟨?_, ?_⟩
  · simp only [columnStrand, hp, mul_zero, F.map_zero]
  · simp only [columnFraming, hp, mul_zero, smoothTransition.zero_of_nonpos
      (show 4 * s - 2 ≤ 0 by linarith), smoothTransition.zero_of_nonpos
      (show 4 * s - 1 ≤ 0 by linarith), sub_zero, mul_one]
    refine Prod.ext ?_ rfl
    show F.diff (0, 0) _ = _
    rw [← map_smul]
    exact congrArg _ (Prod.ext (by simp) (by simp; ring))

omit [RightRigidCategory C] in
/-- **A straight beginning becomes standard** after a change of parameter and a turn of the
framing. -/
theorem IsPlainColumn.exists_restart (h : IsPlainColumn D.height F above f ν)
    (hf : ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ f (Icc 0 1))
    (hνc : ContinuousOn (fun s => (⟨f s, ν s⟩ :
      TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (X.carrier × ℝ))) (Icc 0 1))
    (hind : ∀ s ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![curveVelocity f s, ν s])
    (hm : 0 < m) (hmR : m ≤ Real.sqrt (D.height (X.bulkPt b))) (hδ : δ ∈ Ioo (0 : ℝ) 1)
    (hvert : ∀ s ∈ Icc 0 δ, (f s).1 = X.bulkPt b ∧ ∃ c : ℝ, 0 < columnSide above * c ∧
      (ν s).1 = c • F.diff (0, 0) (1, a)) :
    ∃ (ρ : ℝ → ℝ) (ν' : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ), ContDiff ℝ ∞ ρ ∧
      (∀ t, 0 < deriv ρ t) ∧ ρ 0 = 0 ∧ ρ 1 = 1 ∧
      ContinuousOn (fun s => (⟨f (ρ s), ν' s⟩ :
        TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (X.carrier × ℝ))) (Icc 0 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∃ c > (0 : ℝ), ∃ γ : ℝ,
        ν' s = c • ν (ρ s) + γ • curveVelocity f (ρ s)) ∧
      ν' 1 = ν 1 ∧ IsPlainColumn D.height F above (fun s => f (ρ s)) ν' ∧
      ∃ s₁ ∈ Ioo (0 : ℝ) (1 / 2), ∀ s ∈ Icc 0 s₁,
        f (ρ s) = F.columnStrand (Real.sqrt (D.height (X.bulkPt b))) m above s ∧
          ν' s = F.columnFraming a above s := by
  set p := X.bulkPt b
  set σ := columnSide above
  set R := Real.sqrt (D.height p)
  set e := F.diff (0, 0) (1, a)
  have hσ : σ * σ = 1 := columnSide_mul_self above
  have hR : R ^ 2 = D.height p := Real.sq_sqrt (D.isBoundaryDefining.nonneg p)
  have hsub : Icc (0 : ℝ) δ ⊆ Icc 0 1 := Icc_subset_Icc le_rfl hδ.2.le
  -- the height along the old beginning
  obtain ⟨uu, hu, huf⟩ := Clasper.exists_contDiff_eqOn_Icc (f := fun s => (f s).2) hδ.1
    (contMDiffOn_iff_contDiffOn.1 (contMDiff_snd.comp_contMDiffOn (hf.mono hsub)))
  have hfu : ∀ s ∈ Icc 0 δ, f s = (p, uu s) := fun s hs => Prod.ext (hvert s hs).1 (huf hs).symm
  have hu0 : uu 0 = σ * R :=
    congrArg Prod.snd ((hfu 0 (left_mem_Icc.2 hδ.1.le)).symm.trans h.start)
  have hvel : ∀ s ∈ Ico 0 δ, curveVelocity f s = (0, deriv uu s) ∧ deriv uu s ≠ 0 := fun s hs => by
    have hsI := hsub (Ico_subset_Icc_self hs)
    have e1 := curveVelocity_vertical hsI (hu.differentiable (by simp) s).hasDerivAt
      (eventually_of_mem (inter_mem_nhdsWithin _ (Iio_mem_nhds hs.2)) fun t ht =>
        hfu t ⟨ht.1.1, ht.2.le⟩)
    refine ⟨e1, fun h0 => (hind s hsI).ne_zero (0 : Fin 2) ?_⟩
    show curveVelocity f s = 0
    rw [e1, h0]
    rfl
  -- its inverse
  set ρin : ℝ → ℝ := fun x => R - σ * uu x with hρin
  obtain ⟨lam, ε, hε, hlam, hlam0, hlam', hinv⟩ :=
    MonotoneInterpolation.exists_contDiff_rightInverse_of_nonneg hδ.1
      (contDiff_const.sub (contDiff_const.mul hu) : ContDiff ℝ ∞ ρin)
      (show R - σ * uu 0 = 0 by rw [hu0, ← mul_assoc, hσ, one_mul, sub_self])
      (fun x hx => by
        rcases eq_or_lt_of_le hx.1 with rfl | h0
        · show 0 ≤ R - σ * uu 0
          rw [hu0, ← mul_assoc, hσ, one_mul, sub_self]
        obtain ⟨h1, h2⟩ := h.side x ⟨h0, hx.2.trans_lt hδ.2⟩
        rw [hfu x hx] at h1 h2
        simp only [← hR] at h1 h2
        have h3 : (σ * uu x) ^ 2 < R ^ 2 := by rw [mul_pow, sq σ, hσ, one_mul]; exact h2
        exact sub_nonneg.2 (pow_lt_pow_iff_left₀ h1.le (Real.sqrt_nonneg _) two_ne_zero |>.1 h3).le)
      (by
        rw [show deriv ρin 0 = -(σ * deriv uu 0) from
          (((hu.differentiable (by simp) 0).hasDerivAt.const_mul σ).const_sub R).deriv]
        exact neg_ne_zero.2 (mul_ne_zero (left_ne_zero_of_mul_eq_one hσ)
          (hvel 0 ⟨le_rfl, hδ.1⟩).2))
  -- the new parameter near the double
  have hHs : ContDiff ℝ ∞ (columnHeight R m) :=
    (contDiff_const.mul (contDiff_const.sub (smoothTransition.contDiff.comp
      (contDiff_const.mul contDiff_id)))).add (contDiff_const.mul
        ((expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)).div_const _))
  have hρ₀0 : lam (R - columnHeight R m 0) = 0 := by rw [columnHeight_zero, sub_self, hlam0]
  set ρ₀ : ℝ → ℝ := fun s => lam (R - columnHeight R m s) with hρ₀
  have hρ₀s : ContDiff ℝ ∞ ρ₀ := hlam.comp (contDiff_const.sub hHs)
  have hρ₀d : 0 < deriv ρ₀ 0 := by
    obtain ⟨d, hd, hH⟩ := exists_hasDerivAt_columnHeight hm hmR zero_lt_one
    have h2 := (show HasDerivAt lam (deriv lam 0) (R - columnHeight R m 0) by
      rw [columnHeight_zero, sub_self]
      exact (hlam.differentiable (by simp) 0).hasDerivAt).comp 0 (hH.const_sub R)
    rw [show deriv ρ₀ 0 = _ from h2.deriv]
    exact mul_pos hlam' (neg_pos.2 hd)
  obtain ⟨η, hη, hsmall⟩ : ∃ η > 0, ∀ s : ℝ, |s| < η → 0 < deriv ρ₀ s ∧
      R - columnHeight R m s < ε ∧ ρ₀ s < δ ∧ ρ₀ s < 1 / 2 ∧ s < 1 / 4 := by
    obtain ⟨η, hη, h⟩ := Metric.eventually_nhds_iff.1
      ((((hρ₀s.continuous_deriv (by simp)).tendsto 0).eventually (lt_mem_nhds hρ₀d)).and
      ((((continuous_const (y := R)).sub hHs.continuous).tendsto 0).eventually
        (gt_mem_nhds (show R - columnHeight R m 0 < ε by rw [columnHeight_zero]; simpa)) |>.and
      (((hρ₀s.continuous.tendsto 0).eventually
        (gt_mem_nhds (show ρ₀ 0 < δ from hρ₀0.trans_lt hδ.1))).and
      (((hρ₀s.continuous.tendsto 0).eventually
        (gt_mem_nhds (show ρ₀ 0 < 1 / 2 from hρ₀0.trans_lt (by norm_num)))).and
        (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))))))
    exact ⟨η, hη, fun s hs => h (by rwa [Real.dist_eq, sub_zero])⟩
  set s₁ := η / 2 with hs₁def
  have hs₁ : 0 < s₁ := half_pos hη
  have habs : ∀ s ∈ Icc 0 s₁, |s| < η := fun s hs => by
    rw [abs_of_nonneg hs.1]; linarith [hs.2]
  have hlt4 : s₁ < 1 / 4 := (hsmall s₁ (habs s₁ ⟨hs₁.le, le_rfl⟩)).2.2.2.2
  obtain ⟨ρ, hρ, hρ', hρl, hρr⟩ := Real.exists_increasing_join (f := ρ₀) (g := id) (p := -η)
    (q := η) (p' := 0) (q' := 2) (a₀ := 0) (a := s₁) (b := 1 / 2) (b₀ := 1) hρ₀s.contDiffOn
    (fun t ht => (hsmall t (abs_lt.2 ht)).1) contDiff_id.contDiffOn
    (fun t _ => by rw [deriv_id]; exact one_pos) (by linarith) hs₁.le (by linarith)
    (by linarith) (by norm_num) (by norm_num) (by norm_num)
    (hsmall s₁ (habs s₁ ⟨hs₁.le, le_rfl⟩)).2.2.2.1
  have hρ0 : ρ 0 = 0 := (hρl 0 ⟨le_rfl, hs₁.le⟩).trans hρ₀0
  have hρ1 : ρ 1 = 1 := hρr 1 ⟨by norm_num, le_rfl⟩
  have hmono : StrictMono ρ := strictMono_of_deriv_pos hρ'
  have hmaps : MapsTo ρ (Icc 0 1) (Icc 0 1) := fun s hs =>
    ⟨hρ0.ge.trans (hmono.monotone hs.1), (hmono.monotone hs.2).trans hρ1.le⟩
  -- on the new beginning
  have hnew : ∀ s ∈ Icc 0 s₁, ρ s ∈ Ico 0 δ ∧
      f (ρ s) = (p, σ * columnHeight R m s) := fun s hs => by
    obtain ⟨-, hlow, hlt, -, hq⟩ := hsmall s (habs s hs)
    have hs0 : 0 ≤ ρ s := hρ0.ge.trans (hmono.monotone hs.1)
    have e1 : ρ s = lam (R - columnHeight R m s) := hρl s hs
    have hdef : ρ s < δ := e1.trans_lt hlt
    have hH : 0 ≤ R - columnHeight R m s := by
      rcases eq_or_lt_of_le hs.1 with rfl | h0
      · rw [columnHeight_zero, sub_self]
      · exact sub_nonneg.2 ((columnHeight_lt hm hmR h0 (by linarith)).le.trans_eq
          (columnHeight_zero R m))
    obtain ⟨-, hu'⟩ := hinv _ ⟨hH, hlow.le⟩
    rw [← e1] at hu'
    refine ⟨⟨hs0, hdef⟩, (hfu _ ⟨hs0, hdef.le⟩).trans (Prod.ext rfl ?_)⟩
    show uu (ρ s) = σ * columnHeight R m s
    linear_combination (-σ) * hu' - uu (ρ s) * hσ
  -- the turned framing
  set wt : ℝ → ℝ := fun s => 1 - SmoothReparam.step (s₁ / 2) s₁ s
  have hwt0 : ∀ s, s₁ ≤ s → wt s = 0 := fun s hs => by
    simp [wt, SmoothReparam.step_of_ge (half_lt_self hs₁) hs]
  have hwt1 : ∀ s, s ≤ s₁ / 2 → wt s = 1 := fun s hs => by
    simp [wt, SmoothReparam.step_of_le (half_lt_self hs₁) hs]
  have hwtI : ∀ s, 0 ≤ wt s ∧ wt s ≤ 1 := fun s =>
    ⟨sub_nonneg.2 (SmoothReparam.step_le_one _ _ _),
      sub_le_self _ (SmoothReparam.step_nonneg _ _ _)⟩
  set T : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ := fun s => ((σ * (1 - s)) • e, s) with hT
  set ν' : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ := fun s => wt s • T s + (1 - wt s) • ν (ρ s) with hν'
  have hold : ∀ s, s₁ ≤ s → ν' s = ν (ρ s) := fun s hs => by simp [hν', hwt0 s hs]
  have hcomb : ∀ s ∈ Icc 0 s₁, ∃ c > (0 : ℝ), ∃ γ : ℝ,
      ν' s = c • ν (ρ s) + γ • curveVelocity f (ρ s) ∧ (curveVelocity f (ρ s)).1 = 0 := by
    intro s hs
    obtain ⟨hI, -⟩ := hnew s hs
    obtain ⟨e1, hw⟩ := hvel _ hI
    obtain ⟨-, c, hc, hν1⟩ := hvert _ (Ico_subset_Icc_self hI)
    have hc0 : c ≠ 0 := right_ne_zero_of_mul hc.ne'
    obtain ⟨hwt, hwle⟩ := hwtI s
    have hc' : 0 < σ * (1 - s) / c := by
      rw [show σ * (1 - s) / c = σ * c * (1 - s) / c ^ 2 by field_simp]
      exact div_pos (mul_pos hc (by linarith [hs.2])) (by positivity)
    set κ := wt s * (σ * (1 - s) / c) + (1 - wt s) with hκ
    have hκpos : 0 < κ := by
      rcases eq_or_lt_of_le hwt with h0 | h0
      · rw [hκ, ← h0]; norm_num
      · exact add_pos_of_pos_of_nonneg (mul_pos h0 hc') (sub_nonneg.2 hwle)
    refine ⟨κ, hκpos, (wt s * s + (1 - wt s - κ) * (ν (ρ s)).2) / deriv uu (ρ s), ?_, by rw [e1]⟩
    rw [e1]
    refine Prod.ext ?_ ?_
    · simp only [hν', hT, Prod.fst_add, Prod.smul_fst, smul_zero, add_zero, hν1, smul_smul,
        ← add_smul]
      refine congrArg (· • e) ?_
      rw [hκ]
      field_simp
    · simp only [hν', hT, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      field_simp
      ring
  refine ⟨ρ, ν', hρ, hρ', hρ0, hρ1, ?_, fun s hs => ?_,
    by rw [hold 1 (by linarith), hρ1], ?_, s₁ / 2, ⟨half_pos hs₁, by linarith⟩, fun s hs => ?_⟩
  · have hnew' : ContinuousOn (fun s => (⟨f (ρ s), ν (ρ s)⟩ :
        TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (X.carrier × ℝ))) (Icc 0 1) :=
      hνc.comp hρ.continuous.continuousOn hmaps
    rw [show Icc (0 : ℝ) 1 = Icc 0 s₁ ∪ Icc s₁ 1 from
      (Icc_union_Icc_eq_Icc hs₁.le (by linarith)).symm]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · have hmk : ∀ (w : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ), ∀ s ∈ Icc 0 s₁,
          (⟨f (ρ s), w s⟩ : TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (X.carrier × ℝ)) =
            ⟨(p, σ * columnHeight R m s), w s⟩ := fun w s hs =>
        Bundle.TotalSpace.ext (hnew s hs).2 HEq.rfl
      obtain ⟨hc1, hc2⟩ := continuousOn_vertical_iff.1
        ((hnew'.mono (Icc_subset_Icc le_rfl (by linarith))).congr fun s hs =>
          (hmk (fun s => ν (ρ s)) s hs).symm)
      refine (continuousOn_vertical_iff.2 ⟨hc1, ?_⟩).congr (hmk ν')
      have hwtc : Continuous wt := continuous_const.sub (SmoothReparam.contDiff_step _ _).continuous
      exact (hwtc.smul (((continuous_const.mul (continuous_const.sub continuous_id)).smul
        continuous_const).prodMk continuous_id)).continuousOn.add
        ((continuous_const.sub hwtc).continuousOn.smul hc2)
    · exact (hnew'.mono (Icc_subset_Icc hs₁.le le_rfl)).congr fun s hs =>
        Bundle.TotalSpace.ext rfl (heq_of_eq (hold s hs.1))
  · rcases le_or_gt s s₁ with hle | hgt
    · obtain ⟨c, hc, γ, e1, -⟩ := hcomb s ⟨hs.1, hle⟩
      exact ⟨c, hc, γ, e1⟩
    · exact ⟨1, one_pos, 0, by rw [hold s hgt.le, one_smul, zero_smul, add_zero]⟩
  · have hIoo : ∀ s ∈ Ioo (0 : ℝ) 1, ρ s ∈ Ioo (0 : ℝ) 1 := fun s hs =>
      ⟨hρ0.ge.trans_lt (hmono hs.1), (hmono hs.2).trans_le hρ1.le⟩
    obtain ⟨g, hg, hg0, hg1, hgp, hgf⟩ := h.profile
    refine ⟨(congrArg f hρ0).trans h.start, fun s hs => h.side _ (hIoo s hs), fun s => g (ρ s),
      fun s hs t ht hst => hg (hmaps hs) (hmaps ht) (hmono.monotone hst),
        (congrArg g hρ0).trans hg0,
      (congrArg g hρ1).trans hg1, fun s hs => hgp _ (hmaps hs), fun s hs => ?_⟩
    have hsI := Ioo_subset_Icc_self hs
    obtain ⟨α, β, γ₀, hν1, hv1, hz, hn⟩ := hgf _ (hIoo s hs)
    have hv : curveVelocity (fun t => f (ρ t)) s = deriv ρ s • curveVelocity f (ρ s) :=
      curveVelocity_comp_time hf hρ hmaps hsI
    rcases le_or_gt s s₁ with hle | hgt
    · obtain ⟨c, hc, γ, e1, e2⟩ := hcomb s ⟨hs.1.le, hle⟩
      obtain ⟨hI, hpos⟩ := hnew s ⟨hs.1.le, hle⟩
      have hgs : g (ρ s) = 0 := by
        have h1 := (hgp _ (hmaps hsI)).symm.trans (congrArg Prod.fst hpos)
        rw [show p = F (0, 0) from F.map_zero.symm] at h1
        have hmem : g (ρ s) ∈ Icc (0 : ℝ) 1 :=
          ⟨hg0 ▸ hg (left_mem_Icc.2 zero_le_one) (hmaps hsI) (hmaps hsI).1,
            hg1 ▸ hg (hmaps hsI) (right_mem_Icc.2 zero_le_one) (hmaps hsI).2⟩
        exact congrArg Prod.snd (F.injOn (F.rect_subset (columnPoint_mem above hmem))
          F.zero_mem_dom h1)
      refine ⟨c * α, c * β, deriv ρ s * γ₀, ?_, ?_, fun _ => ?_, fun hne => absurd hgs hne⟩
      · rw [e1, Prod.fst_add, Prod.smul_fst, Prod.smul_fst, e2, smul_zero, add_zero, hν1,
          ← map_smul, Prod.smul_mk, smul_eq_mul, smul_eq_mul]
      · rw [hv, Prod.smul_fst, hv1, smul_smul]
      · rw [← mul_assoc, mul_comm σ c, mul_assoc]
        exact mul_pos hc (hz hgs)
    · refine ⟨α, β, deriv ρ s * γ₀, by rw [hold s hgt.le]; exact hν1,
        by rw [hv, Prod.smul_fst, hv1, smul_smul], hz, fun hne => ⟨(hn hne).1, fun hαβ => ?_⟩⟩
      rw [hold s hgt.le, hv, Prod.smul_snd, smul_eq_mul]
      refine (mul_pos (hρ' s) ((hn hne).2 hαβ)).trans_eq ?_
      ring
  · have hs' : s ∈ Icc 0 s₁ := ⟨hs.1, hs.2.trans (half_le_self hs₁.le)⟩
    obtain ⟨hcs, hcf⟩ := F.column_of_le R m a above (s := s) (by linarith [hs'.2])
    refine ⟨(hnew s hs').2.trans hcs.symm, ?_⟩
    rw [hcf]
    simp [hν', hT, hwt1 s hs.2, e, σ]

namespace Network

variable {N : Network X} {depth : X.carrier → ℝ} {proj : X.carrier → X.carrier}
  {F₀ : ∀ b, BulkFrame X b}

/-- **Rewound ribbons keep a network prepared**, if the vertical ones still do not wind and the
others are left alone. -/
theorem Rewind.isPrepared (R : N.Rewind) (hN : N.IsPrepared D depth proj F₀)
    (hplanar : ∀ r, N.IsPlanar r → R.time r = id ∧ R.turned r = N.framing r)
    (hcol : ∀ b above r, N.IsVertical b above r →
      IsPlainColumn D.height (F₀ b) above (R.net.strand r) (R.turned r)) :
    R.net.IsPrepared D depth proj F₀ := by
  have hsame : ∀ r, N.IsPlanar r → R.net.strand r = N.strand r ∧
      R.net.framing r = N.framing r := fun r hr =>
    ⟨funext fun s => congrArg (N.strand r) (congrFun (hplanar r hr).1 s), (hplanar r hr).2⟩
  have hline : ∀ x, R.net.IsOnBoundaryLine x ↔ N.IsOnBoundaryLine x := fun x =>
    or_congr (exists_congr fun r => and_congr Iff.rfl (by rw [R.image_strand r])) Iff.rfl
  exact
  { assembled := hN.assembled
    isCollar := hN.isCollar
    shifted := by
      obtain ⟨h1, h2, h3, h4, h5⟩ := hN.shifted
      refine ⟨fun x hx => (hline x).2 (h1 x hx),
        fun r hr s hs => h2 r hr _ (R.mapsTo r hs), h3, fun b x hx => ?_, fun x hx => ?_⟩
      · rcases h4 b x hx with ⟨r, hr, hmem⟩ | hc
        · exact Or.inl ⟨r, hr, (R.image_strand r).symm ▸ hmem⟩
        · exact Or.inr hc
      · rw [R.shadow_net] at hx
        rcases h5 x hx with hl | ⟨b, r, hr, hmem⟩
        · exact Or.inl ((hline x).2 hl)
        · exact Or.inr ⟨b, r, hr, (R.image_strand r).symm ▸ hmem⟩
    faces := by rw [R.shadow_net]; exact hN.faces
    slice := fun r hr s hs => by rw [(hsame r hr).1]; exact hN.slice r hr s hs
    inside := fun r hr s hs => by rw [(hsame r hr).1]; exact hN.inside r hr s hs
    framing := fun r hr hpos s hs => by rw [(hsame r hr).2]; exact hN.framing r hr hpos s hs
    leg := fun b r hr => by
      obtain ⟨e1, e2⟩ := hsame r (IsBoundaryLeg.isPlanar (N := N) hr)
      rw [e1, e2]
      exact hN.leg b r hr
    deep := hN.deep
    disjoint := hN.disjoint
    region := R.isInRegion hN.region
    clear := fun b =>
    { field := (hN.clear b).field
      coupon := (hN.clear b).coupon
      shadow := fun q hq => by rw [R.shadow_net]; exact (hN.clear b).shadow q hq
      vertical := fun b' above r hr s hs h =>
        (hN.clear b).vertical b' above r hr _ (R.mapsTo r hs) h
      column := fun above r hr => hcol b above r hr } }

end Network

section

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} (Z : RTTheory k θ d)
  {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}

/-- **Straight beginnings become standard** with the same vectors. -/
theorem Network.IsPrepared.exists_restarted {N : Network X} {depth : X.carrier → ℝ}
    {proj : X.carrier → X.carrier} {F₀ : ∀ b, BulkFrame X b} {m a : X.Bulk → ℝ}
    (hN : N.IsPrepared D depth proj F₀) (h₀ : IsColumnData D F₀ m a)
    (hstart : ∀ b above r, N.IsVertical b above r → ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Icc 0 δ,
      (N.strand r s).1 = X.bulkPt b ∧ ∃ c : ℝ, 0 < columnSide above * c ∧
        (N.framing r s).1 = c • (F₀ b).diff (0, 0) (1, a b)) :
    ∃ N' : Network X, N'.IsPrepared D depth proj F₀ ∧ N'.HasStandardStarts D F₀ m a ∧
      HaveEqualVectors Z.map Z.unit D N N' := by
  classical
  have hmR : ∀ b, m b ≤ Real.sqrt (D.height (X.bulkPt b)) := fun b => by
    refine Real.le_sqrt_of_sq_le ?_
    have h := h₀.below b (0, 0) (mem_prod.2 ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩)
    rw [(F₀ b).map_zero] at h
    exact h.le
  have hex : ∀ r : Fin N.graph.ribbons, ∃ (ρ : ℝ → ℝ)
      (ν' : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ), ContDiff ℝ ∞ ρ ∧ (∀ t, 0 < deriv ρ t) ∧
      ρ 0 = 0 ∧ ρ 1 = 1 ∧
      ContinuousOn (fun s => (⟨N.strand r (ρ s), ν' s⟩ :
        TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (X.carrier × ℝ))) (Icc 0 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∃ c > (0 : ℝ), ∃ γ : ℝ,
        ν' s = c • N.framing r (ρ s) + γ • curveVelocity (N.strand r) (ρ s)) ∧
      (∀ e, ¬ N.graph.IsFree (r, e) →
        ν' (RibbonGraphB.level e) = N.framing r (RibbonGraphB.level e)) ∧
      (N.IsPlanar r → ρ = id ∧ ν' = N.framing r) ∧
      ∀ b above, N.IsVertical b above r →
        IsPlainColumn D.height (F₀ b) above (fun s => N.strand r (ρ s)) ν' ∧
        ∃ s₁ ∈ Ioo (0 : ℝ) (1 / 2), ∀ s ∈ Icc 0 s₁,
          N.strand r (ρ s) =
              (F₀ b).columnStrand (Real.sqrt (D.height (X.bulkPt b))) (m b) above s ∧
            ν' s = (F₀ b).columnFraming (a b) above s := by
    intro r
    by_cases hv : ∃ b above, N.IsVertical b above r
    swap
    · exact ⟨id, N.framing r, contDiff_id, fun t => by rw [deriv_id]; exact one_pos, rfl, rfl,
        N.framing_continuousOn r, fun s _ => ⟨1, one_pos, 0, by simp⟩, fun _ _ => rfl,
        fun _ => ⟨rfl, rfl⟩, fun b above h => absurd ⟨b, above, h⟩ hv⟩
    obtain ⟨b, above, hr⟩ := hv
    obtain ⟨δ, hδ, hvert⟩ := hstart b above r hr
    obtain ⟨ρ, ν', hρ, hρ', hρ0, hρ1, hc, ht, he, hcol, hstd⟩ :=
      ((hN.clear b).column above r hr).exists_restart (N.strand_contMDiffOn r)
        (N.framing_continuousOn r) (N.framing_independent r) (h₀.pos b) (hmR b) hδ hvert
    refine ⟨ρ, ν', hρ, hρ', hρ0, hρ1, hc, ht, ?_, fun hp => absurd hr (hp b above),
      fun b' above' hr' => ?_⟩
    · rintro (- | -) hfree
      · exact absurd (hN.assembled.isFree_vertical hr) hfree
      · exact he
    · obtain ⟨rfl, rfl⟩ := Network.IsVertical.unique hr hr'
      exact ⟨hcol, hstd⟩
  choose ρ ν' hρ hρ' hρ0 hρ1 hc ht he hid hcolumn using hex
  set R : N.Rewind := ⟨ρ, ν', hρ, hρ', hρ0, hρ1, hc, ht, he⟩
  exact ⟨R.net, R.isPrepared hN hid fun b above r hr => (hcolumn r b above hr).1,
    fun b above r hr => (hcolumn r b above hr).2, R.haveEqualVectors Z⟩

end

end DefectTQFT.FRS

end
