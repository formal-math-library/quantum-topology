/-
The closed manifold that fills a manifold along a smooth parametrisation of its boundary torus.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Minimal.Exterior
import Canon.Lemmas.Manifold.EuclideanModel
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Manifold.HalfSpaceBoundaryCollar
import Canon.Lemmas.Manifold.OpenGluing
import Canon.Manifold.ModelChangeEuclidean

/-!
# The smooth filling along a parametrised boundary torus

The inside of a compact manifold with boundary is glued to an open tube along the collar, the
level `t` of the collar onto the radius `exp t`: the manifold becomes the outside of the open unit
tube of a closed manifold.

## Main result

* `Manifold3.CyclicSurgery.exists_tubeExterior`
-/

noncomputable section

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

namespace Manifold3.CyclicSurgery

/-- The direction of a complex number, one at zero. -/
private def unitDir (w : ℂ) : Circle := Circle.exp w.arg

private theorem norm_mul_unitDir (w : ℂ) : (‖w‖ : ℂ) * (unitDir w : ℂ) = w := by
  rw [unitDir, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]

private theorem contMDiffAt_unitDir {w : ℂ} (hw : w ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 1) ∞ unitDir w := by
  let U : TopologicalSpace.Opens ℂ := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := Complex.finrank_real_complex_fact
  have hne : ∀ v : U, (v : ℂ) ≠ 0 := fun v => v.2
  have hv : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun v : U => (‖(v : ℂ)‖⁻¹ : ℝ) • (v : ℂ) := by
    intro v
    refine (contMDiffAt_subtype_iff (f := fun x : ℂ => (‖x‖⁻¹ : ℝ) • x) (x := v)).2 ?_
    exact (((contDiffAt_norm ℝ (hne v)).inv (norm_ne_zero_iff.2 (hne v))).smul
      contDiffAt_id).contMDiffAt
  have hs : ∀ v : U, (‖(v : ℂ)‖⁻¹ : ℝ) • (v : ℂ) ∈ sphere (0 : ℂ) 1 := fun v =>
    mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (hne v))
  have h := hv.codRestrict_sphere (n := 1) hs (⟨w, hw⟩ : U)
  refine (contMDiffAt_subtype_iff (f := unitDir) (x := (⟨w, hw⟩ : U))).1
    (h.congr_of_eventuallyEq (.of_forall fun v => Subtype.ext ?_))
  show (unitDir v : ℂ) = (‖(v : ℂ)‖⁻¹ : ℝ) • (v : ℂ)
  rw [Complex.real_smul]
  nth_rw 3 [← norm_mul_unitDir (v : ℂ)]
  rw [← mul_assoc, Complex.ofReal_inv, inv_mul_cancel₀ (mod_cast norm_ne_zero_iff.2 (hne v)),
    one_mul]

private theorem unitDir_ofReal_mul {r : ℝ} (hr : 0 < r) (u : Circle) :
    unitDir ((r : ℂ) * u) = u := by
  refine Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') ?_)
  have h : ‖(r : ℂ) * u‖ = r := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  conv_rhs => rw [← norm_mul_unitDir ((r : ℂ) * u), h]

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

open Manifold in
/-- **The smooth filling.** A manifold whose boundary is parametrised by the torus, by a
diffeomorphism `e`, is the outside of the open tube `ν` of a closed manifold, with `e` going to
the unit torus of the tube. -/
theorem exists_tubeExterior
    (e : letI := BoundaryChart.boundaryChartedSpace 3 M
      (Circle × Circle) ≃ₘ^∞⟮(𝓡 1).prod (𝓡 1), 𝓡 2⟯ (𝓡∂ 3).boundary M) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) W)
      (_ : IsManifold (𝓡 3) ∞ W) (_ : T2Space W) (_ : CompactSpace W)
      (j : C(M, W)) (ν : Circle × ℂ → W), IsTubeExterior j ν ∧
      ∀ z u : Circle, j (e (z, u)) = ν (z, (u : ℂ)) := by
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ((𝓡∂ 3).boundary M) :=
    BoundaryChart.boundaryChartedSpace 3 M
  classical
  obtain ⟨c, hc, hco, hc0, hcpos⟩ := exists_collar_boundary_halfSpace (m := 2) (M := M)
  -- the outward map of the collar and its inverse
  let out : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → Circle × ℂ := fun q =>
    ((e.symm q.2).1, (Real.exp (halfLineCoord q.1) : ℂ) * (e.symm q.2).2)
  let back : Circle × ℂ → EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M := fun p =>
    (halfLineMk (Real.log ‖p.2‖), e (p.1, unitDir p.2))
  have hout_norm : ∀ q, ‖(out q).2‖ = Real.exp (halfLineCoord q.1) := fun q => by
    show ‖(Real.exp (halfLineCoord q.1) : ℂ) * (e.symm q.2).2‖ = _
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
  have back_out : ∀ q, back (out q) = q := fun q => by
    refine Prod.ext ?_ ?_
    · show halfLineMk (Real.log ‖(out q).2‖) = q.1
      rw [hout_norm, Real.log_exp, halfLineMk_coord]
    · show e ((out q).1, unitDir (out q).2) = q.2
      rw [show unitDir (out q).2 = (e.symm q.2).2 from unitDir_ofReal_mul (Real.exp_pos _) _]
      exact e.apply_symm_apply q.2
  have out_back : ∀ p : Circle × ℂ, 1 ≤ ‖p.2‖ → out (back p) = p := fun p hp => by
    simp only [out, back, e.symm_apply_apply, halfLineCoord_mk_of_nonneg (Real.log_nonneg hp),
      Real.exp_log (zero_lt_one.trans_le hp), norm_mul_unitDir]
  have hout : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ out := by
    have h := e.symm.contMDiff.comp (contMDiff_snd (I := 𝓡∂ 1) (J := 𝓡 2)
      (M := EuclideanHalfSpace 1) (N := (𝓡∂ 3).boundary M))
    refine (contMDiff_fst.comp h).prodMk ?_
    have hr : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞
        fun q : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M =>
          (Real.exp (halfLineCoord q.1) : ℂ) :=
      (Complex.ofRealCLM.contDiff.comp Real.contDiff_exp).contMDiff.comp
        (contMDiff_halfLineCoord.comp contMDiff_fst)
    exact contDiff_mul.contMDiff.comp
      (hr.prodMk_space (contMDiff_circle_coe.comp (contMDiff_snd.comp h)))
  have hback : ∀ p : Circle × ℂ, 1 ≤ ‖p.2‖ → ContMDiffWithinAt ((𝓡 1).prod 𝓘(ℝ, ℂ))
      ((𝓡∂ 1).prod (𝓡 2)) ∞ back {q | 1 ≤ ‖q.2‖} p := fun p hp => by
    have hne : p.2 ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans_le hp)
    refine (contMDiffWithinAt_iff_halfLineCoord_comp.2 ?_).prodMk ?_
    · refine ContMDiffWithinAt.congr ?_
        (fun q hq => halfLineCoord_mk_of_nonneg (Real.log_nonneg hq))
        (halfLineCoord_mk_of_nonneg (Real.log_nonneg hp))
      exact (((contDiffAt_norm ℝ hne).log (norm_ne_zero_iff.2 hne)).contMDiffAt.comp p
        contMDiffAt_snd).contMDiffWithinAt
    · exact (e.contMDiff.contMDiffAt.comp p (contMDiffAt_fst.prodMk
        ((contMDiffAt_unitDir hne).comp p contMDiffAt_snd))).contMDiffWithinAt
  -- the inverse of the collar
  let cinv : M → EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M :=
    fun x => if hx : x ∈ range c then hx.choose else back (1, 1)
  have cinv_c : ∀ q, cinv (c q) = q := fun q => by
    simp only [cinv, dif_pos (mem_range_self q)]
    exact hco.injective (mem_range_self q : c q ∈ range c).choose_spec
  have hcinv : ∀ q, ContMDiffAt (𝓡∂ 3) ((𝓡∂ 1).prod (𝓡 2)) ∞ cinv (c q) := fun q => by
    refine (hc q).localInverse_contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(hc q).localInverse.open_source.mem_nhds (hc q).localInverse_mem_source]
      with y hy
    conv_lhs => rw [← (hc q).localInverse_right_inv hy]
    exact cinv_c _
  have hint : ∀ q, c q ∈ (𝓡∂ 3).interior M ↔ 0 < halfLineCoord q.1 := fun q => by
    refine ⟨fun h => (halfLineCoord_nonneg q.1).lt_of_ne fun h0 => ?_, fun h => hcpos q.1 q.2 h⟩
    have hb : c q ∈ (𝓡∂ 3).boundary M := by
      have hq : q = (halfLineMk 0, q.2) :=
        Prod.ext (by rw [h0, halfLineMk_coord]) rfl
      rw [hq, hc0]
      exact q.2.2
    exact disjoint_left.1 (𝓡∂ 3).disjoint_interior_boundary h hb
  -- the inside in euclidean charts
  let A₀ : TopologicalSpace.Opens M :=
    ⟨(𝓡∂ 3).interior M, ModelWithCorners.isOpen_interior (n := ∞) (by simp)⟩
  have : BoundarylessManifold (𝓡∂ 3) A₀ := ⟨fun x =>
    ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2 x.2⟩
  let A := OverEuclidean 3 A₀
  let dA : A₀ ≃ₘ^∞⟮𝓡∂ 3, 𝓡 3⟯ A := OverEuclidean.diffeomorph 3 A₀ ∞
  obtain ⟨B, tB, cB, mB, ⟨dB⟩⟩ := exists_diffeomorph_euclideanSpace
    ((𝓡 1).prod 𝓘(ℝ, ℂ)) (n := 3) (by simp [Complex.finrank_real_complex]) ∞ (Circle × ℂ)
  have : T2Space B := dB.toHomeomorph.t2Space
  let pA : A → M := fun a => (dA.symm a).1
  have hpA : ContMDiff (𝓡 3) (𝓡∂ 3) ∞ pA := contMDiff_subtype_val.comp dA.symm.contMDiff
  have pA_dA : ∀ x, pA (dA x) = x.1 := fun x => congrArg Subtype.val (dA.symm_apply_apply x)
  have pA_mem : ∀ a, pA a ∈ (𝓡∂ 3).interior M := fun a => (dA.symm a).2
  -- the gluing of the inside and the tube
  let U : TopologicalSpace.Opens A :=
    ⟨pA ⁻¹' range c, hco.isOpen_range.preimage hpA.continuous⟩
  let σ : A → B := fun a => dB (out (cinv (pA a)))
  let toM : B → M := fun b => c (back (dB.symm b))
  have htoM : ∀ b, 1 < ‖(dB.symm b).2‖ → toM b ∈ (𝓡∂ 3).interior M := fun b hb => by
    refine (hint _).2 ?_
    rw [show halfLineCoord (back (dB.symm b)).1 = _ from
      halfLineCoord_mk_of_nonneg (Real.log_nonneg hb.le)]
    exact Real.log_pos hb
  have hσnorm : ∀ q, 0 < halfLineCoord q.1 → 1 < ‖(out q).2‖ := fun q hq => by
    rw [hout_norm]
    exact Real.one_lt_exp_iff.2 hq
  let τ : B → A := fun b =>
    if hb : 1 < ‖(dB.symm b).2‖ then dA ⟨toM b, htoM b hb⟩
    else dA ⟨c (halfLineMk 1, e (1, 1)), (hint _).2 (by simp)⟩
  have hpτ : ∀ b, 1 < ‖(dB.symm b).2‖ → pA (τ b) = toM b := fun b hb => by
    simp only [τ, dif_pos hb, pA_dA]
  have hU : ∀ a ∈ U, ∃ q, c q = pA a ∧ 0 < halfLineCoord q.1 := fun a ha => by
    obtain ⟨q, hq⟩ := ha
    exact ⟨q, hq, (hint q).1 (hq ▸ pA_mem a)⟩
  let V : TopologicalSpace.Opens B := ⟨{b | 1 < ‖(dB.symm b).2‖},
    isOpen_lt continuous_const (continuous_norm.comp (continuous_snd.comp dB.symm.continuous))⟩
  have hσsm : ∀ a ∈ U, ContMDiffAt (𝓡 3) (𝓡 3) ∞ σ a := fun a ha => by
    obtain ⟨q, hq, -⟩ := hU a ha
    exact dB.contMDiff.contMDiffAt.comp a
      (hout.contMDiffAt.comp a ((hq ▸ hcinv q).comp a hpA.contMDiffAt))
  have hτsm : ∀ b ∈ V, ContMDiffAt (𝓡 3) (𝓡 3) ∞ τ b := fun b hb => by
    have hval : ContMDiffAt (𝓡 3) (𝓡∂ 3) ∞ toM b :=
      hc.contMDiff.contMDiffAt.comp b (((hback _ (le_of_lt hb)).contMDiffAt (Filter.mem_of_superset
        ((isOpen_lt continuous_const (continuous_norm.comp continuous_snd)).mem_nhds hb)
          fun p (hp : 1 < ‖p.2‖) => hp.le)).comp b dB.symm.contMDiff.contMDiffAt)
    have hval' : ContMDiffAt (𝓡 3) (𝓡∂ 3) ∞ (fun b' => ((dA.symm (τ b') : A₀) : M)) b := by
      refine hval.congr_of_eventuallyEq ?_
      filter_upwards [V.isOpen.mem_nhds hb] with b' hb' using hpτ b' hb'
    have h := dA.contMDiff.contMDiffAt.comp b
      ((ContMDiffAt.subtypeVal_comp_iff A₀ (fun b' => dA.symm (τ b')) b).1 hval')
    simpa [Function.comp_def] using h
  let D : OpenGluing A B :=
    { U := U, V := V, σ := σ, τ := τ
      σ_mem := fun a ha => by
        obtain ⟨q, hq, hpos⟩ := hU a ha
        show 1 < ‖(dB.symm (σ a)).2‖
        simp only [σ, dB.symm_apply_apply, ← hq, cinv_c]
        exact hσnorm q hpos
      τ_mem := fun b hb => by
        show pA (τ b) ∈ range c
        rw [hpτ b hb]
        exact mem_range_self _
      τ_σ := fun a ha => by
        obtain ⟨q, hq, hpos⟩ := hU a ha
        have hn : 1 < ‖(dB.symm (σ a)).2‖ := by
          simp only [σ, dB.symm_apply_apply, ← hq, cinv_c]
          exact hσnorm q hpos
        refine dA.symm.injective (Subtype.ext ?_)
        show pA (τ (σ a)) = pA a
        rw [hpτ _ hn]
        simp only [toM, σ, dB.symm_apply_apply, ← hq, cinv_c, back_out]
      σ_τ := fun b hb => by
        simp only [σ, hpτ b hb, toM, cinv_c, out_back _ (le_of_lt hb), dB.apply_symm_apply]
      continuousOn_σ := fun a ha => (hσsm a ha).continuousAt.continuousWithinAt
      continuousOn_τ := fun b hb => (hτsm b hb).continuousAt.continuousWithinAt }
  have hD : D.IsSmooth (𝓡 3) ∞ := ⟨hσsm, hτsm⟩
  have hDσ : ∀ q, (h : 0 < halfLineCoord q.1) →
      D.inl (dA ⟨c q, (hint q).2 h⟩) = D.inr (dB (out q)) := fun q h =>
    D.inl_eq_inr_iff.2 ⟨show pA _ ∈ range c by rw [pA_dA]; exact mem_range_self q, by
      show dB (out (cinv (pA _))) = _
      rw [pA_dA, cinv_c]⟩
  have hball : ∀ r : ℝ, IsCompact (c '' ({t | halfLineCoord t ≤ r} ×ˢ univ)) := fun r => by
    refine IsCompact.image (IsCompact.prod ?_ ?_) hco.continuous
    · refine IsCompact.of_isClosed_subset (isCompact_Icc.image continuous_halfLineMk)
        (isClosed_le continuous_halfLineCoord continuous_const)
        (fun t ht => ⟨halfLineCoord t, ⟨halfLineCoord_nonneg t, ht⟩, halfLineMk_coord t⟩)
    · have : CompactSpace ((𝓡∂ 3).boundary M) := isCompact_iff_compactSpace.1
        (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 3) (M := M) (n := ∞) (by simp)).isCompact
      exact isCompact_univ
  have : T2Space D.Space := D.t2Space fun a b ha hb => by
    refine ⟨pA ⁻¹' (c '' ({t | halfLineCoord t ≤ 1} ×ˢ univ))ᶜ,
      {b | ‖(dB.symm b).2‖ < 2}, (hball 1).isClosed.isOpen_compl.preimage hpA.continuous,
      isOpen_lt (continuous_norm.comp (continuous_snd.comp dB.symm.continuous)) continuous_const,
      fun h => ha (image_subset_range _ _ h), ?_, fun a' ha' haU => ?_⟩
    · have h : ¬ 1 < ‖(dB.symm b).2‖ := hb
      exact (not_lt.1 h).trans_lt one_lt_two
    · obtain ⟨q, hq, -⟩ := hU a' haU
      show ¬ ‖(dB.symm (σ a')).2‖ < 2
      simp only [σ, dB.symm_apply_apply, ← hq, cinv_c, hout_norm, not_lt]
      have hq1 : 1 < halfLineCoord q.1 := not_le.1 fun h => ha' ⟨q, ⟨h, trivial⟩, hq⟩
      linarith [Real.add_one_le_exp (halfLineCoord q.1)]
  have : CompactSpace D.Space := by
    let K : Set M := (c '' ({t | halfLineCoord t < 1} ×ˢ univ))ᶜ
    have hK : IsCompact K := (hco.isOpenMap _ ((isOpen_lt continuous_halfLineCoord
      continuous_const).prod isOpen_univ)).isClosed_compl.isCompact
    have hKi : K ⊆ range pA := fun x hx => by
      refine ⟨dA ⟨x, ?_⟩, pA_dA _⟩
      show x ∈ (𝓡∂ 3).interior M
      rw [← ModelWithCorners.compl_boundary]
      exact fun hb => hx ⟨(halfLineMk 0, ⟨x, hb⟩), ⟨by simp, trivial⟩, hc0 _⟩
    have hpAe : IsEmbedding pA :=
      IsEmbedding.subtypeVal.comp dA.symm.toHomeomorph.isEmbedding
    refine D.compactSpace (K₁ := pA ⁻¹' K) (K₂ := dB '' (univ ×ˢ closedBall 0 (Real.exp 1)))
      (hpAe.isInducing.isCompact_preimage' hK hKi)
      ((isCompact_univ.prod (isCompact_closedBall _ _)).image dB.continuous)
      (fun a => ?_) fun b => ?_
    · refine or_iff_not_imp_left.2 fun ha => ?_
      obtain ⟨q, ⟨hq1, -⟩, hq⟩ := not_not.1 ha
      refine ⟨⟨q, hq⟩, out q, ⟨trivial, mem_closedBall_zero_iff.2 ?_⟩, ?_⟩
      · rw [hout_norm]
        exact Real.exp_le_exp.2 hq1.le
      · show dB (out q) = σ a
        simp only [σ, ← hq, cinv_c]
    · rcases le_or_gt ‖(dB.symm b).2‖ (Real.exp 1) with hb | hb
      · exact Or.inl ⟨dB.symm b, ⟨trivial, mem_closedBall_zero_iff.2 hb⟩, dB.apply_symm_apply b⟩
      · have hb1 : 1 < ‖(dB.symm b).2‖ := (Real.one_lt_exp_iff.2 one_pos).trans hb
        refine Or.inr ⟨hb1, fun h => ?_⟩
        change pA (τ b) ∈ c '' ({t | halfLineCoord t < 1} ×ˢ univ) at h
        rw [hpτ b hb1] at h
        obtain ⟨q, ⟨hq1, -⟩, hq⟩ := h
        have hq' := hco.injective hq
        rw [hq'] at hq1
        change halfLineCoord (halfLineMk (Real.log _)) < 1 at hq1
        rw [halfLineCoord_mk_of_nonneg (Real.log_nonneg hb1.le)] at hq1
        linarith [(Real.lt_log_iff_exp_lt (zero_lt_one.trans hb1)).2 hb]
  have : IsManifold (𝓡 3) ∞ D.Space := OpenGluing.isManifold hD
  -- the tube and the inclusion of the manifold
  let ν : Circle × ℂ → D.Space := fun p => D.inr (dB p)
  let jf : M → D.Space := fun x =>
    if hx : x ∈ (𝓡∂ 3).interior M then D.inl (dA ⟨x, hx⟩) else ν (out (cinv x))
  have jf_collar : ∀ q, jf (c q) = ν (out q) := fun q => by
    by_cases hq : c q ∈ (𝓡∂ 3).interior M
    · simp only [jf, dif_pos hq]
      exact hDσ q ((hint q).1 hq)
    · simp only [jf, dif_neg hq, cinv_c]
  have jf_int : ∀ a : A, jf (pA a) = D.inl a := fun a => by
    simp only [jf, dif_pos (pA_mem a)]
    exact congrArg D.inl (dA.apply_symm_apply a)
  have hjsm : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ jf := fun x => by
    by_cases hx : x ∈ (𝓡∂ 3).interior M
    · refine (contMDiffAt_subtype_iff (f := jf) (x := (⟨x, hx⟩ : A₀))).1 ?_
      exact ((OpenGluing.contMDiff_inl hD).comp dA.contMDiff).contMDiffAt.congr_of_eventuallyEq
        (.of_forall fun y => by
          show jf y = D.inl (dA y)
          rw [← jf_int, pA_dA])
    · have hb : x ∈ (𝓡∂ 3).boundary M := by rwa [← ModelWithCorners.compl_interior]
      obtain ⟨q, hq⟩ : x ∈ range c := ⟨_, hc0 ⟨x, hb⟩⟩
      subst hq
      refine ((((OpenGluing.contMDiff_inr hD).comp dB.contMDiff).comp hout).contMDiffAt.comp (c q)
        (hcinv q)).congr_of_eventuallyEq ?_
      filter_upwards [hco.isOpen_range.mem_nhds (mem_range_self q)]
      rintro _ ⟨p, rfl⟩
      rw [jf_collar]
      simp only [Function.comp_apply, cinv_c, ν]
  have hbd : ∀ x (hx : x ∈ (𝓡∂ 3).boundary M),
      jf x = ν ((e.symm ⟨x, hx⟩).1, ((e.symm ⟨x, hx⟩).2 : ℂ)) := fun x hx => by
    refine (congrArg jf (hc0 ⟨x, hx⟩).symm).trans ((jf_collar _).trans ?_)
    simp [out]
  let j : C(M, D.Space) := ⟨jf, hjsm.continuous⟩
  have hνo : IsOpenEmbedding ν := D.isOpenEmbedding_inr.comp dB.toHomeomorph.isOpenEmbedding
  have hbd' : ∀ x ∈ (𝓡∂ 3).boundary M, j x ∈ ν '' (univ ×ˢ sphere 0 1) := fun x hx => by
    refine ⟨_, ⟨trivial, mem_sphere_zero_iff_norm.2 ?_⟩, (hbd x hx).symm⟩
    exact Circle.norm_coe _
  have hintν : ∀ x (hx : x ∈ (𝓡∂ 3).interior M) p, j x = ν p → 1 < ‖p.2‖ := fun x hx p h => by
    have h' : D.inl (dA ⟨x, hx⟩) = D.inr (dB p) := by
      rw [← jf_int, pA_dA]
      exact h
    obtain ⟨hxU, hσ⟩ := D.inl_eq_inr_iff.1 h'
    have := D.σ_mem _ hxU
    rw [hσ] at this
    change 1 < ‖(dB.symm (dB p)).2‖ at this
    rwa [dB.symm_apply_apply] at this
  have hinj : Injective j := fun x y hxy => by
    have hcases : ∀ x : M, x ∈ (𝓡∂ 3).interior M ∨ x ∈ (𝓡∂ 3).boundary M := fun x =>
      (em _).imp id fun h => by rwa [← ModelWithCorners.compl_interior]
    rcases hcases x with hx | hx <;> rcases hcases y with hy | hy
    · obtain ⟨a, rfl⟩ : x ∈ range pA := ⟨dA ⟨x, hx⟩, pA_dA _⟩
      obtain ⟨a', rfl⟩ : y ∈ range pA := ⟨dA ⟨y, hy⟩, pA_dA _⟩
      rw [D.inl_injective ((jf_int a).symm.trans (hxy.trans (jf_int a')))]
    · obtain ⟨p, ⟨-, hp⟩, hpy⟩ := hbd' y hy
      exact absurd (mem_sphere_zero_iff_norm.1 hp) (hintν x hx p (hxy.trans hpy.symm)).ne'
    · obtain ⟨p, ⟨-, hp⟩, hpx⟩ := hbd' x hx
      exact absurd (mem_sphere_zero_iff_norm.1 hp) (hintν y hy p (hxy.symm.trans hpx.symm)).ne'
    · have h := hνo.injective ((hbd x hx).symm.trans (hxy.trans (hbd y hy)))
      rw [Prod.mk.injEq] at h
      exact congrArg Subtype.val (e.symm.injective (Prod.ext h.1 (Subtype.ext h.2)))
  have hrange : range j = (ν '' (univ ×ˢ ball 0 1))ᶜ := by
    refine Subset.antisymm ?_ fun w hw => ?_
    · rintro _ ⟨x, rfl⟩ ⟨p, ⟨-, hp⟩, hpx⟩
      rw [mem_ball_zero_iff] at hp
      by_cases hx : x ∈ (𝓡∂ 3).interior M
      · exact hp.not_gt (hintν x hx p hpx.symm)
      · rw [← mem_compl_iff, ModelWithCorners.compl_interior] at hx
        obtain ⟨p', ⟨-, hp'⟩, hpx'⟩ := hbd' x hx
        rw [hνo.injective (hpx.trans hpx'.symm), mem_sphere_zero_iff_norm.1 hp'] at hp
        exact lt_irrefl _ hp
    · obtain ⟨a | b, rfl⟩ := D.surjective_proj w
      · exact ⟨pA a, jf_int a⟩
      · have hn : 1 ≤ ‖(dB.symm b).2‖ := not_lt.1 fun h => hw
          ⟨dB.symm b, ⟨trivial, mem_ball_zero_iff.2 h⟩, congrArg D.inr (dB.apply_symm_apply b)⟩
        refine ⟨toM b, ?_⟩
        show jf (c (back (dB.symm b))) = D.inr b
        rw [jf_collar, out_back _ hn]
        exact congrArg D.inr (dB.apply_symm_apply b)
  refine ⟨D.Space, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    j, ν, ⟨(j.continuous.isClosedEmbedding hinj).isEmbedding, hνo, fun p => ?_, hrange, hjsm,
      fun r hr w hw => ?_, ?_⟩, fun z u => ?_⟩
  · exact (dB.isLocalDiffeomorph p).comp (K := 𝓡 3) (P := D.Space)
      (OpenGluing.isLocalDiffeomorphAt_inr hD (dB p))
  · obtain ⟨x, rfl⟩ := hw
    by_cases hx : x ∈ (𝓡∂ 3).interior M
    · obtain ⟨a, rfl⟩ : x ∈ range pA := ⟨dA ⟨x, hx⟩, pA_dA _⟩
      rw [show j (pA a) = D.inl a from jf_int a]
      have hl := OpenGluing.isLocalDiffeomorphAt_inl hD a
      refine ((hpA.contMDiffAt.comp _ hl.localInverse_contMDiffAt).congr_of_eventuallyEq
        ?_).contMDiffWithinAt
      filter_upwards [hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source] with y hy
      conv_lhs => rw [← hl.localInverse_right_inv hy, ← jf_int]
      exact hr _
    · rw [← mem_compl_iff, ModelWithCorners.compl_interior] at hx
      obtain ⟨p, ⟨-, hp⟩, hpx⟩ := hbd' x hx
      rw [← hpx]
      have hl := (dB.isLocalDiffeomorph p).comp (K := 𝓡 3) (P := D.Space)
        (OpenGluing.isLocalDiffeomorphAt_inr hD (dB p))
      change IsLocalDiffeomorphAt _ _ ∞ ν p at hl
      have hp1 : 1 ≤ ‖p.2‖ := (mem_sphere_zero_iff_norm.1 hp).ge
      have hopen := hl.localInverse.open_source
      have hmem : hl.localInverse (ν p) = p := hl.localInverse_left_inv hl.localInverse_mem_target
      have hback' := hc.contMDiff.contMDiffAt.comp_contMDiffWithinAt _
        ((hback p hp1).comp_of_eq (hl.localInverse_contMDiffAt.contMDiffWithinAt
          (s := range j ∩ hl.localInverse.source)) (fun y hy => ?_) hmem)
      · refine (contMDiffWithinAt_inter (hopen.mem_nhds hl.localInverse_mem_source)).1
          (hback'.congr (fun y hy => ?_) ?_)
        · obtain ⟨⟨x', rfl⟩, hy⟩ := hy
          have h1 := hl.localInverse_right_inv hy
          have hn : 1 ≤ ‖(hl.localInverse (j x')).2‖ := not_lt.1 fun h =>
            (hrange ▸ mem_range_self x' : j x' ∈ (ν '' (univ ×ˢ ball 0 1))ᶜ)
              ⟨_, ⟨trivial, mem_ball_zero_iff.2 h⟩, h1⟩
          have h2 : j (c (back (hl.localInverse (j x')))) = j x' := by
            show jf _ = _
            rw [jf_collar, out_back _ hn]
            exact h1
          exact (hr x').trans (hinj h2).symm
        · show r (ν p) = c (back (hl.localInverse (ν p)))
          rw [hmem, ← out_back p hp1, ← jf_collar]
          exact (hr _).trans (by rw [back_out])
      · obtain ⟨hy1, hy2⟩ := hy
        exact not_lt.1 fun h => (hrange ▸ hy1 : y ∈ (ν '' (univ ×ˢ ball 0 1))ᶜ)
          ⟨_, ⟨trivial, mem_ball_zero_iff.2 h⟩, hl.localInverse_right_inv hy2⟩
  · ext x
    refine ⟨fun hx => hbd' x hx, fun hx => ?_⟩
    rw [← ModelWithCorners.compl_interior]
    obtain ⟨p, ⟨-, hp⟩, hpx⟩ := hx
    exact fun hi => (hintν x hi p hpx.symm).ne' (mem_sphere_zero_iff_norm.1 hp)
  · show jf (e (z, u)) = _
    rw [hbd _ (e (z, u)).2]
    simp

end Manifold3.CyclicSurgery

end
