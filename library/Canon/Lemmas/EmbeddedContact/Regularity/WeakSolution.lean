/-
Continuous weak solutions of elliptic systems in the plane are smooth.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.WeakDiffeo
import Canon.Lemmas.EmbeddedContact.Regularity.HigherIntegrability
import Canon.Lemmas.FloerAnalysis.GLUA.InteriorSmooth

/-!
# Weak solutions

A continuous map of an open part of the plane with square integrable weak derivatives solves
`∂_s u + A(z, u) ∂_t u = B(z, u)`. The coefficients are smooth, and `A` has one pair of
characteristic values, which is not real. Then `u` is smooth.

## Main definitions

* `EmbeddedContact.IsWeakSolution`: these solutions.

## Main results

* `EmbeddedContact.IsWeakSolution.contDiffOn`: interior smoothness.
-/

open Complex MeasureTheory Metric Set Filter Topology
open FloerAnalysis FloerAnalysis.GLUA BorderedFloer.Strips
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace EmbeddedContact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The continuous map `u` has the square integrable weak derivatives `gs` and `gt` and solves
`∂_s u + A(z, u) ∂_t u = B(z, u)` almost everywhere. The system is elliptic. -/
structure IsWeakSolution (U : Set (ℝ × ℝ)) (O : Set ((ℝ × ℝ) × E)) (A : (ℝ × ℝ) × E → E →L[ℝ] E)
    (B : (ℝ × ℝ) × E → E) (u gs gt : ℝ × ℝ → E) : Prop where
  isOpen_source : IsOpen U
  isOpen : IsOpen O
  contDiffOn_left : ContDiffOn ℝ ∞ A O
  contDiffOn_right : ContDiffOn ℝ ∞ B O
  elliptic (x) (hx : x ∈ O) : ∃ a b : ℝ, 0 < b ∧
    ∀ v, A x (A x v) = (2 * a) • A x v - (a ^ 2 + b ^ 2) • v
  continuousOn : ContinuousOn u U
  mem (z) (hz : z ∈ U) : (z, u z) ∈ O
  memLp_left (K) (hK : K ⊆ U) (hc : IsCompact K) : MemLp gs 2 (volume.restrict K)
  memLp_right (K) (hK : K ⊆ U) (hc : IsCompact K) : MemLp gt 2 (volume.restrict K)
  weak_left : HasWeakPartial U (1, 0) u gs
  weak_right : HasWeakPartial U (0, 1) u gt
  ae_eq : ∀ᵐ z ∂volume.restrict U, gs z + A (z, u z) (gt z) = B (z, u z)

namespace IsWeakSolution

variable {U : Set (ℝ × ℝ)} {O : Set ((ℝ × ℝ) × E)} {A : (ℝ × ℝ) × E → E →L[ℝ] E}
  {B : (ℝ × ℝ) × E → E} {u gs gt : ℝ × ℝ → E}

/-- The linear change of the domain that sends the directions to `(1, a)` and `(0, b)`. -/
def shear (a b : ℝ) (hb : b ≠ 0) : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
  .equivOfInverse ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ))
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (b⁻¹ • (ContinuousLinearMap.snd ℝ ℝ ℝ - a • ContinuousLinearMap.fst ℝ ℝ ℝ)))
    (fun x => by ext <;> simp [hb]) fun x => by ext <;> simp [hb]

/-- A linear change of the domain and of the values makes the coefficient standard at a point. -/
theorem exists_normal (h : IsWeakSolution U O A B u gs gt) {z₀ : ℝ × ℝ} (hz : z₀ ∈ U) :
    ∃ (d : ℕ) (L : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ) (e : E ≃L[ℝ] (Fin d → ℂ))
      (O' : Set ((ℝ × ℝ) × (Fin d → ℂ)))
      (A' : (ℝ × ℝ) × (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
      (B' : (ℝ × ℝ) × (Fin d → ℂ) → Fin d → ℂ) (gs' gt' : ℝ × ℝ → Fin d → ℂ),
      IsWeakSolution (L ⁻¹' U) O' A' B' (fun z => e (u (L z))) gs' gt' ∧
        ∀ v, A' (L.symm z₀, e (u z₀)) v = I • v := by
  obtain ⟨a, b, hb, hA⟩ := h.elliptic _ (h.mem z₀ hz)
  obtain ⟨d, e, he⟩ := exists_complexFrame (b⁻¹ • (A (z₀, u z₀) - a • ContinuousLinearMap.id ℝ E))
    fun v => by
      simp only [smul_apply, sub_apply, ContinuousLinearMap.id_apply, map_smul, map_sub, hA]
      have : b ≠ 0 := hb.ne'
      match_scalars <;> field_simp <;> ring
  set L := shear a b hb.ne'
  have hL1 : L (1, 0) = (1, a) := by ext <;> simp [L, shear]
  have hL2 : L (0, 1) = (0, b) := by ext <;> simp [L, shear]
  set es : (Fin d → ℂ) →L[ℝ] E := (e.symm : (Fin d → ℂ) →L[ℝ] E)
  set ec : E →L[ℝ] (Fin d → ℂ) := (e : E →L[ℝ] (Fin d → ℂ))
  set c : (ℝ × ℝ) × (Fin d → ℂ) →L[ℝ] (ℝ × ℝ) × E := (L : ℝ × ℝ →L[ℝ] ℝ × ℝ).prodMap es
  set M : (E →L[ℝ] E) →L[ℝ] (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    (ContinuousLinearMap.compL ℝ (Fin d → ℂ) E (Fin d → ℂ) ec).comp
      ((ContinuousLinearMap.compL ℝ (Fin d → ℂ) E E).flip es)
  have hc : ∀ z y, c (z, e y) = (L z, y) := fun z y => by simp [c, es]
  set A' : (ℝ × ℝ) × (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun q =>
    M (b⁻¹ • (A (c q) - a • ContinuousLinearMap.id ℝ E))
  have hA' : ∀ q v, A' q v = e (b⁻¹ • (A (c q) (e.symm v) - a • e.symm v)) := fun q v => by
    simp [A', M, es, ec]
  have hU' : IsOpen (L ⁻¹' U) := h.isOpen_source.preimage L.continuous
  have hpos : ∀ q ∈ U, 0 < (fderiv ℝ L.symm q).det := fun q _ => by
    rw [L.symm.fderiv, det_plane]
    simpa [L, shear] using hb
  have hw := hasWeakPartial_comp_diffeo hU' h.isOpen_source L.contDiff.contDiffOn
    L.symm.contDiff.contDiffOn (fun z hz => hz) (fun z hz => by simpa using hz)
    (fun z _ => L.symm_apply_apply z) (fun z _ => L.apply_symm_apply z) hpos h.weak_left
    h.weak_right
  have hLp : ∀ {g : ℝ × ℝ → E}, (∀ K ⊆ U, IsCompact K → MemLp g 2 (volume.restrict K)) →
      ∀ K ⊆ L ⁻¹' U, IsCompact K → MemLp (fun z => g (L z)) 2 (volume.restrict K) :=
    fun hg K hK hKc => memLp_comp_diffeo hU' h.isOpen_source L.contDiff.contDiffOn
      L.symm.contDiff.contDiffOn (fun z hz => hz) (fun z _ => L.symm_apply_apply z) hg hK hKc
  refine ⟨d, L, e, c ⁻¹' O, A', fun q => e (B (c q)), fun z => e (gs (L z) + a • gt (L z)),
    fun z => e (b • gt (L z)), ⟨hU', h.isOpen.preimage c.continuous, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩, fun v => ?_⟩
  · exact M.contDiff.comp_contDiffOn (((h.contDiffOn_left.comp c.contDiff.contDiffOn
      (mapsTo_preimage _ _)).sub contDiffOn_const).const_smul _)
  · exact ec.contDiff.comp_contDiffOn (h.contDiffOn_right.comp c.contDiff.contDiffOn
      (mapsTo_preimage _ _))
  · intro q hq
    obtain ⟨a', b', hb', h1⟩ := h.elliptic (c q) hq
    refine ⟨(a' - a) / b, b' / b, by positivity, fun v => ?_⟩
    simp only [hA', e.symm_apply_apply, e.apply_symm_apply, map_smul, map_sub, h1]
    have : b ≠ 0 := hb.ne'
    match_scalars <;> field_simp <;> ring
  · exact ec.continuous.comp_continuousOn
      (h.continuousOn.comp L.continuous.continuousOn fun z hz => hz)
  · intro z hz
    simp only [mem_preimage, hc]
    exact h.mem _ hz
  · exact fun K hK hKc => ec.comp_memLp' ((hLp h.memLp_left K hK hKc).add
      ((hLp h.memLp_right K hK hKc).const_smul a))
  · exact fun K hK hKc => ec.comp_memLp' ((hLp h.memLp_right K hK hKc).const_smul b)
  · have h1 := (hw (1, 0)).clm_comp ec
    simp only [L.fderiv, ContinuousLinearEquiv.coe_coe, hL1, one_smul] at h1
    exact h1
  · have h1 := (hw (0, 1)).clm_comp ec
    simp only [L.fderiv, ContinuousLinearEquiv.coe_coe, hL2, zero_smul, zero_add] at h1
    exact h1
  · filter_upwards [ae_comp_diffeo hU' h.isOpen_source L.symm.contDiff.contDiffOn
      (fun z hz => hz) (fun z _ => L.symm_apply_apply z) h.ae_eq] with z hz
    simp only [hA', hc, e.symm_apply_apply, ← hz, map_smul, map_sub, map_add]
    have : b ≠ 0 := hb.ne'
    match_scalars <;> field_simp
    ring
  · rw [hA', hc, L.apply_symm_apply]
    simpa using he (e.symm v)

/-- At a point where the coefficient is standard the derivatives are in `L⁴`. -/
theorem exists_memLp_four {d : ℕ} {O : Set ((ℝ × ℝ) × (Fin d → ℂ))}
    {A : (ℝ × ℝ) × (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {B : (ℝ × ℝ) × (Fin d → ℂ) → Fin d → ℂ} {u gs gt : ℝ × ℝ → Fin d → ℂ}
    (h : IsWeakSolution U O A B u gs gt) {z₀ : ℝ × ℝ} (hz : z₀ ∈ U)
    (hA : ∀ v, A (z₀, u z₀) v = I • v) : ∃ r > 0, closedBall z₀ r ⊆ U ∧
      MemLp gs 4 (volume.restrict (closedBall z₀ r)) ∧
      MemLp gt 4 (volume.restrict (closedBall z₀ r)) := by
  obtain ⟨ε, hε, H⟩ := EmbeddedContact.exists_memLp_four d
  have hg : ContinuousAt (fun z => (z, u z)) z₀ :=
    continuousAt_id.prodMk (h.continuousOn.continuousAt (h.isOpen_source.mem_nhds hz))
  have hO := h.isOpen.mem_nhds (h.mem z₀ hz)
  have h1 : ContinuousAt (fun z => A (z, u z)) z₀ :=
    ContinuousAt.comp (f := fun z => (z, u z)) (h.contDiffOn_left.continuousOn.continuousAt hO) hg
  have h2 : ContinuousAt (fun z => B (z, u z)) z₀ :=
    ContinuousAt.comp (f := fun z => (z, u z)) (h.contDiffOn_right.continuousOn.continuousAt hO) hg
  obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.1 (((h.isOpen_source.eventually_mem hz).and
    ((h1.eventually (closedBall_mem_nhds _ hε)).and
      (h2.norm.eventually (gt_mem_nhds (lt_add_one _))))))
  have hU : closedBall z₀ r ⊆ U := fun z hz => (hrU hz).1
  have key := H hr (h.continuousOn.mono hU) (h.memLp_left _ hU (isCompact_closedBall _ _))
    (h.memLp_right _ hU (isCompact_closedBall _ _)) (h.weak_left.mono hU) (h.weak_right.mono hU)
    (M := ‖B (z₀, u z₀)‖ + 1) (by
      filter_upwards [ae_restrict_mem measurableSet_closedBall,
        ae_restrict_of_ae_restrict_of_subset hU h.ae_eq] with z hz he
      obtain ⟨-, h3, h4⟩ := hrU hz
      have h5 : gs z + I • gt z = B (z, u z) - (A (z, u z) - A (z₀, u z₀)) (gt z) := by
        rw [← he, sub_apply, hA]
        abel
      rw [h5]
      exact (norm_sub_le _ _).trans ((add_le_add h4.le (ContinuousLinearMap.le_of_opNorm_le _
        ((dist_eq_norm _ _).symm.trans_le h3) _)).trans_eq (add_comm _ _)))
  exact ⟨r / 2, by positivity, (closedBall_subset_closedBall (by linarith)).trans hU,
    (ContinuousLinearMap.fst ℝ (Fin d → ℂ) (Fin d → ℂ)).comp_memLp' key,
    (ContinuousLinearMap.snd ℝ (Fin d → ℂ) (Fin d → ℂ)).comp_memLp' key⟩

/-- Where the coefficient is standard at a point, the map is continuously differentiable, and with
its derivative in the second direction it solves a system of the same kind. -/
theorem exists_prolongation {d : ℕ} {O : Set ((ℝ × ℝ) × (Fin d → ℂ))}
    {A : (ℝ × ℝ) × (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {B : (ℝ × ℝ) × (Fin d → ℂ) → Fin d → ℂ} {u gs gt : ℝ × ℝ → Fin d → ℂ}
    (h : IsWeakSolution U O A B u gs gt) {z₀ : ℝ × ℝ} (hz : z₀ ∈ U)
    (hA : ∀ v, A (z₀, u z₀) v = I • v) : ∃ r > 0, ball z₀ r ⊆ U ∧ ∃ v : ℝ × ℝ → Fin d → ℂ,
      ContDiffOn ℝ 1 u (ball z₀ r) ∧
      (∀ z ∈ ball z₀ r, fderiv ℝ u z = planeMap (B (z, u z) - A (z, u z) (v z)) (v z)) ∧
      ∃ (O' : Set ((ℝ × ℝ) × (Fin d → ℂ) × (Fin d → ℂ)))
        (A' : (ℝ × ℝ) × (Fin d → ℂ) × (Fin d → ℂ) →
          (Fin d → ℂ) × (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) × (Fin d → ℂ))
        (B' : (ℝ × ℝ) × (Fin d → ℂ) × (Fin d → ℂ) → (Fin d → ℂ) × (Fin d → ℂ))
        (gs' gt' : ℝ × ℝ → (Fin d → ℂ) × (Fin d → ℂ)),
        IsWeakSolution (ball z₀ r) O' A' B' (fun z => (u z, v z)) gs' gt' := by
  obtain ⟨R, hR, hRU, h1, h2⟩ := h.exists_memLp_four hz hA
  have hbU : ball z₀ R ⊆ U := ball_subset_closedBall.trans hRU
  have hmono : ∀ {g : ℝ × ℝ → Fin d → ℂ}, MemLp g 4 (volume.restrict (closedBall z₀ R)) →
      ∀ K ⊆ ball z₀ R, IsCompact K → MemLp g 4 (volume.restrict K) := fun hg K hK _ =>
    hg.mono_measure (Measure.restrict_mono (hK.trans ball_subset_closedBall) le_rfl)
  obtain ⟨r, hr, hrR, v, a, b, hv, hgtv, ha, hb, hwa, hwb, heqv⟩ := localGain (p := 4)
    (by norm_num) (by simp) isOpen_ball h.isOpen (h.contDiffOn_left.of_le (by simp))
    (h.contDiffOn_right.of_le (by simp)) (h.continuousOn.mono hbU) (fun z hz => h.mem z (hbU hz))
    (hmono h1) (hmono h2) (h.weak_left.mono hbU) (h.weak_right.mono hbU)
    (ae_restrict_of_ae_restrict_of_subset hbU h.ae_eq) (mem_ball_self hR) hA
  set D := ball z₀ r
  have hDU : D ⊆ U := hrR.trans hbU
  have hfin : ∀ {g : ℝ × ℝ → Fin d → ℂ}, MemLp g 4 (volume.restrict D) → ∀ K ⊆ D, IsCompact K →
      MemLp g 2 (volume.restrict K) := fun hg K hK hKc => by
    have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hKc.measure_lt_top.ne
    exact (hg.mono_measure (Measure.restrict_mono hK le_rfl)).mono_exponent (by norm_num)
  have hu : ContinuousOn u D := h.continuousOn.mono hDU
  have hmaps : MapsTo (fun z => (z, u z)) D O := fun z hz => h.mem z (hDU hz)
  have hgr : ContinuousOn (fun z => (z, u z)) D := continuousOn_id.prodMk hu
  have heq := ae_restrict_of_ae_restrict_of_subset hDU h.ae_eq
  obtain ⟨hC1, hfd⟩ := contDiffOn_one_of_hasWeakPartial isOpen_ball hu
    ((h.contDiffOn_right.continuousOn.comp hgr hmaps).sub
      ((h.contDiffOn_left.continuousOn.comp hgr hmaps).clm_apply hv)) hv
    ((h.weak_left.mono hDU).congr .rfl (by
      filter_upwards [heq, hgtv] with z hz hz'
      simp only [Function.comp_apply, Pi.sub_apply, ← hz, ← hz', add_sub_cancel_right]))
    ((h.weak_right.mono hDU).congr .rfl hgtv)
  set P : (ℝ × ℝ) × (Fin d → ℂ) × (Fin d → ℂ) → (ℝ × ℝ) × (Fin d → ℂ) := fun q => (q.1, q.2.1)
  have hP : ContDiff ℝ ∞ P := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hdir : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × (Fin d → ℂ) × (Fin d → ℂ) =>
      ((((0 : ℝ), (1 : ℝ)), q.2.2) : (ℝ × ℝ) × (Fin d → ℂ)) :=
    contDiff_const.prodMk (contDiff_snd.comp contDiff_snd)
  have hl := h.contDiffOn_left.comp hP.contDiffOn (mapsTo_preimage P O)
  have hr' := h.contDiffOn_right.comp hP.contDiffOn (mapsTo_preimage P O)
  have hdl := (h.contDiffOn_left.fderiv_of_isOpen h.isOpen (m := ∞) (by simp)).comp hP.contDiffOn
    (mapsTo_preimage P O)
  have hdr := (h.contDiffOn_right.fderiv_of_isOpen h.isOpen (m := ∞) (by simp)).comp hP.contDiffOn
    (mapsTo_preimage P O)
  refine ⟨r, hr, hDU, v, hC1, fun z hz => hfd z hz, P ⁻¹' O,
    fun q => (A (P q)).prodMap (A (P q)), fun q => (B (P q), fderiv ℝ B (P q) ((0, 1), q.2.2) -
      fderiv ℝ A (P q) ((0, 1), q.2.2) q.2.2), fun z => (gs z, a z), fun z => (gt z, b z),
    isOpen_ball, h.isOpen.preimage hP.continuous, ?_, ?_, ?_, hu.prodMk hv, fun z hz => hmaps hz,
      ?_, ?_, HasWeakPartial.prodMk (h.weak_left.mono hDU) hwa,
      HasWeakPartial.prodMk (h.weak_right.mono hDU) hwb, ?_⟩
  · exact (ContinuousLinearMap.prodMapL ℝ (Fin d → ℂ) (Fin d → ℂ) (Fin d → ℂ)
      (Fin d → ℂ)).contDiff.comp_contDiffOn (hl.prodMk hl)
  · exact hr'.prodMk ((hdr.clm_apply hdir.contDiffOn).sub ((hdl.clm_apply hdir.contDiffOn).clm_apply
      (contDiff_snd.comp contDiff_snd).contDiffOn))
  · intro q hq
    obtain ⟨α, β, hβ, h3⟩ := h.elliptic (P q) hq
    refine ⟨α, β, hβ, fun w => ?_⟩
    ext <;> simp [h3]
  · exact fun K hK hKc => memLp_prodMk (h.memLp_left K (hK.trans hDU) hKc) (hfin ha K hK hKc)
  · exact fun K hK hKc => memLp_prodMk (h.memLp_right K (hK.trans hDU) hKc) (hfin hb K hK hKc)
  · filter_upwards [heq, heqv] with z hz hz'
    simp only [ContinuousLinearMap.coe_prodMap', Prod.map_apply, Prod.mk_add_mk, P]
    rw [hz, ← hz', add_sub_cancel_right]

/-- **Interior smoothness** of finite order. -/
theorem contDiffOn_nat (k : ℕ) : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {U : Set (ℝ × ℝ)} {O : Set ((ℝ × ℝ) × E)}
    {A : (ℝ × ℝ) × E → E →L[ℝ] E} {B : (ℝ × ℝ) × E → E} {u gs gt : ℝ × ℝ → E}
    (_ : IsWeakSolution U O A B u gs gt), ContDiffOn ℝ k u U := by
  induction k with
  | zero => exact fun h => contDiffOn_zero.2 h.continuousOn
  | succ k ih =>
    intro E _ _ _ U O A B u gs gt h z₀ hz
    refine ContDiffAt.contDiffWithinAt ?_
    obtain ⟨d, L, e, O', A', B', gs', gt', h', hI⟩ := h.exists_normal hz
    obtain ⟨r, hr, hrU, v, hC1, hfd, O₂, A₂, B₂, gs₂, gt₂, h₂⟩ :=
      h'.exists_prolongation (z₀ := L.symm z₀) (by simpa using hz) (by simpa using hI)
    have hw := ih h₂
    have hu : ContDiffOn ℝ k (fun z => e (u (L z))) (ball (L.symm z₀) r) :=
      contDiff_fst.comp_contDiffOn hw
    have hv : ContDiffOn ℝ k v (ball (L.symm z₀) r) := contDiff_snd.comp_contDiffOn hw
    have hgr : ContDiffOn ℝ k (fun z => (z, e (u (L z)))) (ball (L.symm z₀) r) :=
      contDiffOn_id.prodMk hu
    have hmaps : MapsTo (fun z => (z, e (u (L z)))) (ball (L.symm z₀) r) O' := fun z hz =>
      h'.mem z (hrU hz)
    have hus : ContDiffOn ℝ k (fun z => B' (z, e (u (L z))) - A' (z, e (u (L z))) (v z))
        (ball (L.symm z₀) r) :=
      ((h'.contDiffOn_right.of_le (by exact_mod_cast le_top)).comp hgr hmaps).sub
        (((h'.contDiffOn_left.of_le (by exact_mod_cast le_top)).comp hgr hmaps).clm_apply hv)
    have hsucc : ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞ω) (fun z => e (u (L z))) (ball (L.symm z₀) r) := by
      push_cast
      rw [contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
      refine ⟨hC1.differentiableOn one_ne_zero, by simp, ContDiffOn.congr ?_ hfd⟩
      exact (((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) (Fin d → ℂ))
        (ContinuousLinearMap.fst ℝ ℝ ℝ)).contDiff.comp_contDiffOn hus).add
          (((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) (Fin d → ℂ))
            (ContinuousLinearMap.snd ℝ ℝ ℝ)).contDiff.comp_contDiffOn hv)
    have h3 := e.symm.contDiff.contDiffAt.comp z₀ ((hsucc.contDiffAt (ball_mem_nhds _ hr)).comp z₀
      L.symm.contDiff.contDiffAt)
    simpa [Function.comp_def] using h3

/-- Where the map is continuously differentiable, its weak derivatives are its derivatives. -/
theorem ae_eq_fderiv (h : IsWeakSolution U O A B u gs gt) (hu : ContDiffOn ℝ 1 u U) :
    ∀ᵐ z ∂volume.restrict U, gs z = fderiv ℝ u z (1, 0) ∧ gt z = fderiv ℝ u z (0, 1) := by
  have key : ∀ {g : ℝ × ℝ → E} {v : ℝ × ℝ}, (∀ K ⊆ U, IsCompact K → MemLp g 2 (volume.restrict K)) →
      HasWeakPartial U v u g → ∀ᵐ z ∂volume.restrict U, g z = fderiv ℝ u z v := by
    intro g v hg hw
    have h1 : LocallyIntegrableOn (g - fun z => fderiv ℝ u z v) U := by
      refine LocallyIntegrableOn.sub ?_ (((hu.continuousOn_fderiv_of_isOpen h.isOpen_source
        le_rfl).clm_apply continuousOn_const).locallyIntegrableOn h.isOpen_source.measurableSet)
      refine (locallyIntegrableOn_iff h.isOpen_source.isLocallyClosed).2 fun K hK hKc => ?_
      have : IsFiniteMeasure (volume.restrict K) :=
        isFiniteMeasure_restrict.2 hKc.measure_lt_top.ne
      exact (hg K hK hKc).integrable one_le_two
    have h2 := h.isOpen_source.ae_eq_zero_of_integral_contDiff_smul_eq_zero h1 fun w hw' hc hs => by
      rw [← h.isOpen_source.interior_eq] at hs
      obtain ⟨i1, -, e1⟩ := hw w hw' hc hs
      obtain ⟨i2, -, e2⟩ := hasWeakPartial_fderiv (v := v)
        (hu.mono interior_subset) w hw' hc hs
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) fun x hx => by
        simp [image_eq_zero_of_notMem_tsupport fun hm => hx (interior_subset (hs hm))]]
      simp only [Pi.sub_apply, smul_sub]
      rw [integral_sub i1 i2, e1, e2, sub_self]
    rw [ae_restrict_iff' h.isOpen_source.measurableSet]
    filter_upwards [h2] with z hz hzU
    exact sub_eq_zero.1 (hz hzU)
  filter_upwards [key h.memLp_left h.weak_left, key h.memLp_right h.weak_right] with z h1 h2
  exact ⟨h1, h2⟩

/-- **Interior smoothness**: the map is smooth and solves the system at every point. -/
theorem contDiffOn {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {O : Set ((ℝ × ℝ) × E)} {A : (ℝ × ℝ) × E → E →L[ℝ] E} {B : (ℝ × ℝ) × E → E}
    {u gs gt : ℝ × ℝ → E} (h : IsWeakSolution U O A B u gs gt) : ContDiffOn ℝ ∞ u U ∧
      ∀ z ∈ U, fderiv ℝ u z (1, 0) + A (z, u z) (fderiv ℝ u z (0, 1)) = B (z, u z) := by
  have hu : ContDiffOn ℝ ∞ u U := contDiffOn_infty.2 fun k => contDiffOn_nat k h
  have hd := hu.continuousOn_fderiv_of_isOpen h.isOpen_source (by simp)
  have hgr : ContinuousOn (fun z => (z, u z)) U := continuousOn_id.prodMk h.continuousOn
  have hd' : ∀ v, ContinuousOn (fun z => fderiv ℝ u z v) U := fun v =>
    hd.clm_apply continuousOn_const
  refine ⟨hu, Measure.eqOn_open_of_ae_eq (μ := volume) ?_ h.isOpen_source
    ((hd' _).add ((h.contDiffOn_left.continuousOn.comp hgr h.mem).clm_apply (hd' _)))
    (h.contDiffOn_right.continuousOn.comp hgr h.mem)⟩
  filter_upwards [h.ae_eq, h.ae_eq_fderiv (hu.of_le (by simp))] with z h1 h2
  rw [← h1, h2.1, h2.2]

end IsWeakSolution

end EmbeddedContact
