import Canon.Lemmas.FloerAnalysis.GLUA.InteriorSmooth.Prolongation

/-!
# The interior bootstrap of quasilinear Cauchy-Riemann systems

Granted that a `W^{1,p}` solution of `u_s + A(z,u) u_t = B(z,u)` gains one weak derivative near a
point where `A = i`, it is smooth: the pair `(u, u_t)` solves a system of the same kind on the
doubled space, and induction on the order of differentiability applies to all systems at once.
-/

open MeasureTheory Set Metric Filter ContinuousLinearMap
open Complex (I)
open scoped Topology ENNReal NNReal ContDiff

noncomputable section

namespace FloerAnalysis.GLUA

/-- Near a point where `A = i`, a solution of class `W^{1,p}` has a continuous derivative in `t`
which is again of class `W^{1,p}` and solves the linearised system. -/
def LocalGain (p : ℝ≥0∞) : Prop :=
  ∀ {d : ℕ} {U : Set (ℝ × ℝ)}, IsOpen U → ∀ {O : Set ((ℝ × ℝ) × (Fin d → ℂ))}, IsOpen O →
    ∀ {A : (ℝ × ℝ) × (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
      {B : (ℝ × ℝ) × (Fin d → ℂ) → Fin d → ℂ}, ContDiffOn ℝ 1 A O → ContDiffOn ℝ 1 B O →
    ∀ {u gs gt : ℝ × ℝ → Fin d → ℂ}, ContinuousOn u U → (∀ z ∈ U, (z, u z) ∈ O) →
      (∀ K ⊆ U, IsCompact K → MemLp gs p (volume.restrict K)) →
      (∀ K ⊆ U, IsCompact K → MemLp gt p (volume.restrict K)) →
      HasWeakPartial U (1, 0) u gs → HasWeakPartial U (0, 1) u gt →
      (∀ᵐ z ∂volume.restrict U, gs z + A (z, u z) (gt z) = B (z, u z)) →
    ∀ {z₀ : ℝ × ℝ}, z₀ ∈ U → (∀ x, A (z₀, u z₀) x = I • x) →
      ∃ r > 0, ball z₀ r ⊆ U ∧ ∃ v a b : ℝ × ℝ → Fin d → ℂ, ContinuousOn v (ball z₀ r) ∧
        gt =ᵐ[volume.restrict (ball z₀ r)] v ∧ MemLp a p (volume.restrict (ball z₀ r)) ∧
        MemLp b p (volume.restrict (ball z₀ r)) ∧ HasWeakPartial (ball z₀ r) (1, 0) v a ∧
        HasWeakPartial (ball z₀ r) (0, 1) v b ∧
        ∀ᵐ z ∂volume.restrict (ball z₀ r), a z + A (z, u z) (b z) +
          fderiv ℝ A (z, u z) ((0, 1), v z) (v z) = fderiv ℝ B (z, u z) ((0, 1), v z)

/-- A pair of `L^p` maps is an `L^p` map. -/
theorem memLp_prodMk {α F G : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    [NormedAddCommGroup G] {μ : Measure α} {p : ℝ≥0∞} {f : α → F} {g : α → G} (hf : MemLp f p μ)
    (hg : MemLp g p μ) : MemLp (fun x => (f x, g x)) p μ := by
  refine (hf.norm.add hg.norm).of_le (hf.1.prodMk hg.1) (.of_forall fun x => ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs, Prod.norm_def]
  rw [abs_of_nonneg (by positivity)]
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

universe w

variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The gain of one derivative, in a frame in which the coefficient at the point is arbitrary. -/
theorem exists_gain_of_complexStructure {p : ℝ≥0∞} (hgain : LocalGain p) {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) {O : Set ((ℝ × ℝ) × E)} (hO : IsOpen O) {A : (ℝ × ℝ) × E → E →L[ℝ] E}
    {B : (ℝ × ℝ) × E → E} (hA : ContDiffOn ℝ 1 A O) (hB : ContDiffOn ℝ 1 B O)
    (hA2 : ∀ x ∈ O, ∀ v, A x (A x v) = -v) {u gs gt : ℝ × ℝ → E} (hu : ContinuousOn u U)
    (hmem : ∀ z ∈ U, (z, u z) ∈ O)
    (hgs : ∀ K ⊆ U, IsCompact K → MemLp gs p (volume.restrict K))
    (hgt : ∀ K ⊆ U, IsCompact K → MemLp gt p (volume.restrict K))
    (hws : HasWeakPartial U (1, 0) u gs) (hwt : HasWeakPartial U (0, 1) u gt)
    (heq : ∀ᵐ z ∂volume.restrict U, gs z + A (z, u z) (gt z) = B (z, u z))
    {z₀ : ℝ × ℝ} (hz₀ : z₀ ∈ U) :
    ∃ r > 0, closedBall z₀ r ⊆ U ∧ ∃ v a b : ℝ × ℝ → E, ContinuousOn v (ball z₀ r) ∧
      gt =ᵐ[volume.restrict (ball z₀ r)] v ∧ MemLp a p (volume.restrict (ball z₀ r)) ∧
      MemLp b p (volume.restrict (ball z₀ r)) ∧ HasWeakPartial (ball z₀ r) (1, 0) v a ∧
      HasWeakPartial (ball z₀ r) (0, 1) v b ∧
      ∀ᵐ z ∂volume.restrict (ball z₀ r), a z + A (z, u z) (b z) +
        fderiv ℝ A (z, u z) ((0, 1), v z) (v z) = fderiv ℝ B (z, u z) ((0, 1), v z) := by
  obtain ⟨d, e, he⟩ := exists_complexFrame (A (z₀, u z₀)) (hA2 _ (hmem z₀ hz₀))
  set es : (Fin d → ℂ) →L[ℝ] E := (e.symm : (Fin d → ℂ) →L[ℝ] E) with hes
  set ec : E →L[ℝ] (Fin d → ℂ) := (e : E →L[ℝ] (Fin d → ℂ)) with hec
  set c : (ℝ × ℝ) × (Fin d → ℂ) →L[ℝ] (ℝ × ℝ) × E :=
    (ContinuousLinearMap.id ℝ (ℝ × ℝ)).prodMap es with hc
  set M : (E →L[ℝ] E) →L[ℝ] (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    (ContinuousLinearMap.compL ℝ (Fin d → ℂ) E (Fin d → ℂ) ec).comp
      ((ContinuousLinearMap.compL ℝ (Fin d → ℂ) E E).flip es) with hM
  set O' : Set ((ℝ × ℝ) × (Fin d → ℂ)) := c ⁻¹' O with hO'def
  set A' : (ℝ × ℝ) × (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun q => M (A (c q)) with hA'
  set B' : (ℝ × ℝ) × (Fin d → ℂ) → Fin d → ℂ := fun q => ec (B (c q)) with hB'
  have hM' : ∀ L x, M L x = e (L (e.symm x)) := fun L x => by simp [hM, hes, hec]
  have hcz : ∀ z y, c (z, e y) = (z, y) := fun z y => by simp [hc, hes]
  have hO' : IsOpen O' := hO.preimage c.continuous
  have hA'c : ContDiffOn ℝ 1 A' O' :=
    M.contDiff.comp_contDiffOn (hA.comp c.contDiff.contDiffOn (mapsTo_preimage _ _))
  have hB'c : ContDiffOn ℝ 1 B' O' :=
    ec.contDiff.comp_contDiffOn (hB.comp c.contDiff.contDiffOn (mapsTo_preimage _ _))
  have hmem' : ∀ z ∈ U, (z, ec (u z)) ∈ O' := fun z hz => by
    show c (z, e (u z)) ∈ O
    rw [hcz]
    exact hmem z hz
  have heq' : ∀ᵐ z ∂volume.restrict U,
      ec (gs z) + A' (z, ec (u z)) (ec (gt z)) = B' (z, ec (u z)) := by
    filter_upwards [heq] with z hz
    simp only [hA', hB', hM', hec, ContinuousLinearEquiv.coe_coe, hcz,
      ContinuousLinearEquiv.symm_apply_apply]
    rw [← map_add, hz]
  obtain ⟨R, hR, hRU, v', a', b', hv', hgt', ha', hb', hwa, hwb, heq''⟩ :=
    hgain hU hO' hA'c hB'c (ec.continuous.comp_continuousOn hu) hmem'
      (fun K hK hKc => ec.comp_memLp' (hgs K hK hKc))
      (fun K hK hKc => ec.comp_memLp' (hgt K hK hKc))
      (hws.clm_comp ec) (hwt.clm_comp ec) heq' hz₀ (fun x => by
        simp only [hA', hM', hec, Function.comp_apply, ContinuousLinearEquiv.coe_coe, hcz]
        rw [he, e.apply_symm_apply])
  have hsub : ball z₀ (R / 2) ⊆ ball z₀ R := ball_subset_ball (by linarith)
  have hres : volume.restrict (ball z₀ (R / 2)) ≤ volume.restrict (ball z₀ R) :=
    Measure.restrict_mono hsub le_rfl
  refine ⟨R / 2, by positivity, (closedBall_subset_ball (by linarith)).trans hRU,
    fun z => es (v' z), fun z => es (a' z), fun z => es (b' z),
    es.continuous.comp_continuousOn (hv'.mono hsub), ?_, es.comp_memLp' (ha'.mono_measure hres),
    es.comp_memLp' (hb'.mono_measure hres), (hwa.mono hsub).clm_comp es,
    (hwb.mono hsub).clm_comp es, ?_⟩
  · filter_upwards [ae_mono hres hgt'] with z hz
    simp [hes, ← hz, hec]
  · filter_upwards [ae_mono hres heq'', self_mem_ae_restrict measurableSet_ball] with z hz hzb
    have hmemz : (z, u z) ∈ O := hmem z (hRU (hsub hzb))
    have hcu : c (z, ec (u z)) = (z, u z) := hcz z (u z)
    have dA : fderiv ℝ A' (z, ec (u z)) = M.comp ((fderiv ℝ A (z, u z)).comp c) := by
      refine HasFDerivAt.fderiv (M.hasFDerivAt.comp _ (HasFDerivAt.comp _ ?_ c.hasFDerivAt))
      rw [hcu]
      exact ((hA.contDiffAt (hO.mem_nhds hmemz)).differentiableAt one_ne_zero).hasFDerivAt
    have dB : fderiv ℝ B' (z, ec (u z)) = ec.comp ((fderiv ℝ B (z, u z)).comp c) := by
      refine HasFDerivAt.fderiv (ec.hasFDerivAt.comp _ (HasFDerivAt.comp _ ?_ c.hasFDerivAt))
      rw [hcu]
      exact ((hB.contDiffAt (hO.mem_nhds hmemz)).differentiableAt one_ne_zero).hasFDerivAt
    simp only [Function.comp_apply] at hz
    rw [dA, dB] at hz
    have hcv : c ((0, 1), v' z) = ((0, 1), es (v' z)) := by simp [hc]
    simp only [hA', coe_comp, Function.comp_apply, hM', hcu, hcv] at hz
    apply e.injective
    simp only [map_add, hes, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
      at hz ⊢
    exact hz

/-- **Interior smoothness** from the gain of one derivative, by induction on the order. -/
theorem contDiffOn_nat_of_gain {p : ℝ≥0∞} (hgain : LocalGain p) (k : ℕ) :
    ∀ {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {U : Set (ℝ × ℝ)} (_ : IsOpen U) {O : Set ((ℝ × ℝ) × E)} (_ : IsOpen O)
      {A : (ℝ × ℝ) × E → E →L[ℝ] E} {B : (ℝ × ℝ) × E → E}
      (_ : ContDiffOn ℝ ∞ A O) (_ : ContDiffOn ℝ ∞ B O)
      (_ : ∀ x ∈ O, ∀ v, A x (A x v) = -v) {u gs gt : ℝ × ℝ → E} (_ : ContinuousOn u U)
      (_ : ∀ z ∈ U, (z, u z) ∈ O) (_ : ∀ K ⊆ U, IsCompact K → MemLp gs p (volume.restrict K))
      (_ : ∀ K ⊆ U, IsCompact K → MemLp gt p (volume.restrict K))
      (_ : HasWeakPartial U (1, 0) u gs) (_ : HasWeakPartial U (0, 1) u gt)
      (_ : ∀ᵐ z ∂volume.restrict U, gs z + A (z, u z) (gt z) = B (z, u z)),
      ContDiffOn ℝ k u U ∧ (1 ≤ k → ∀ z ∈ U,
        fderiv ℝ u z (1, 0) + A (z, u z) (fderiv ℝ u z (0, 1)) = B (z, u z)) := by
  induction k with
  | zero =>
    intro E _ _ _ U _ O _ A B _ _ _ u gs gt hu _ _ _ _ _ _
    exact ⟨contDiffOn_zero.2 hu, fun h => absurd h (by omega)⟩
  | succ k ih =>
    intro E _ _ _ U hU O hO A B hA hB hA2 u gs gt hu hmem hgs hgt hws hwt heq
    suffices h : ∀ z₀ ∈ U, ∃ r > 0, ball z₀ r ⊆ U ∧ ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞ω) u (ball z₀ r) ∧
        ∀ z ∈ ball z₀ r, fderiv ℝ u z (1, 0) + A (z, u z) (fderiv ℝ u z (0, 1)) = B (z, u z) by
      refine ⟨contDiffOn_of_locally_contDiffOn fun z hz => ?_, fun _ z hz => ?_⟩
      · obtain ⟨r, hr, -, hcd, -⟩ := h z hz
        exact ⟨ball z r, isOpen_ball, mem_ball_self hr, hcd.mono inter_subset_right⟩
      · obtain ⟨r, hr, -, -, he⟩ := h z hz
        exact he z (mem_ball_self hr)
    intro z₀ hz₀
    obtain ⟨r, hr, hrU, v, a, b, hv, hgtv, ha, hb, hwa, hwb, heqv⟩ :=
      exists_gain_of_complexStructure hgain hU hO (hA.of_le (by simp)) (hB.of_le (by simp)) hA2 hu
        hmem hgs hgt hws hwt heq hz₀
    set D := ball z₀ r with hD
    have hDU : D ⊆ U := ball_subset_closedBall.trans hrU
    have hgraph : ∀ {F : Type w} [NormedAddCommGroup F] {g : (ℝ × ℝ) × E → F}, ContinuousOn g O →
        ContinuousOn (fun z => g (z, u z)) D := fun hg =>
      hg.comp (continuousOn_id.prodMk (hu.mono hDU)) fun z hz => hmem z (hDU hz)
    set us : ℝ × ℝ → E := fun z => B (z, u z) - A (z, u z) (v z) with hus
    have husc : ContinuousOn us D :=
      (hgraph hB.continuousOn).sub ((hgraph hA.continuousOn).clm_apply hv)
    have hgsus : gs =ᵐ[volume.restrict D] us := by
      filter_upwards [ae_mono (Measure.restrict_mono hDU le_rfl) heq, hgtv] with z hz hz'
      simp [hus, ← hz, ← hz']
    obtain ⟨hC1, hfd⟩ := contDiffOn_one_of_hasWeakPartial isOpen_ball (hu.mono hDU) husc hv
      ((hws.mono hDU).congr .rfl hgsus) ((hwt.mono hDU).congr .rfl hgtv)
    refine ⟨r, hr, hDU, ?_, fun z hz => ?_⟩
    swap
    · rw [hfd z hz]
      simp [planeMap, hus]
    set O₂ : Set ((ℝ × ℝ) × E × E) :=
      (fun q : (ℝ × ℝ) × E × E => (q.1, q.2.1)) ⁻¹' O with hO₂
    set A₂ : (ℝ × ℝ) × E × E → E × E →L[ℝ] E × E :=
      fun q => (A (q.1, q.2.1)).prodMap (A (q.1, q.2.1)) with hA₂def
    set B₂ : (ℝ × ℝ) × E × E → E × E := fun q => (B (q.1, q.2.1),
      fderiv ℝ B (q.1, q.2.1) ((0, 1), q.2.2) -
        fderiv ℝ A (q.1, q.2.1) ((0, 1), q.2.2) q.2.2) with hB₂def
    have hπ : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × E × E => (q.1, q.2.1) :=
      contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
    have hO₂o : IsOpen O₂ := hO.preimage hπ.continuous
    have hA₂ : ContDiffOn ℝ ∞ A₂ O₂ := by
      have h1 := hA.comp hπ.contDiffOn (mapsTo_preimage _ _)
      exact (ContinuousLinearMap.prodMapL ℝ E E E E).contDiff.comp_contDiffOn (h1.prodMk h1)
    have hB₂ : ContDiffOn ℝ ∞ B₂ O₂ := by
      have hdB :=
        (hB.fderiv_of_isOpen hO (m := ∞) (by simp)).comp hπ.contDiffOn (mapsTo_preimage _ _)
      have hdA :=
        (hA.fderiv_of_isOpen hO (m := ∞) (by simp)).comp hπ.contDiffOn (mapsTo_preimage _ _)
      have hdir : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × E × E => ((((0 : ℝ), (1 : ℝ)), q.2.2) :
          (ℝ × ℝ) × E)) O₂ :=
        (contDiff_const.prodMk (contDiff_snd.comp contDiff_snd)).contDiffOn
      exact (hB.comp hπ.contDiffOn (mapsTo_preimage _ _)).prodMk ((hdB.clm_apply hdir).sub
        ((hdA.clm_apply hdir).clm_apply (contDiff_snd.comp contDiff_snd).contDiffOn))
    have hA₂2 : ∀ q ∈ O₂, ∀ x, A₂ q (A₂ q x) = -x := fun q hq x => by
      ext <;> simp [hA₂def, hA2 _ hq]
    have hmemD : ∀ z ∈ D, (z, (u z, v z)) ∈ O₂ := fun z hz => hmem z (hDU hz)
    have heq₂ : ∀ᵐ z ∂volume.restrict D,
        (gs z, a z) + A₂ (z, u z, v z) (gt z, b z) = B₂ (z, u z, v z) := by
      filter_upwards [ae_mono (Measure.restrict_mono hDU le_rfl) heq, heqv] with z hz hz'
      simp only [hA₂def, hB₂def, ContinuousLinearMap.coe_prodMap', Prod.map_apply, Prod.mk_add_mk]
      rw [hz, ← hz', add_sub_cancel_right]
    have hrest : ∀ K ⊆ D, volume.restrict K ≤ volume.restrict D := fun K hK =>
      Measure.restrict_mono hK le_rfl
    obtain ⟨hw, -⟩ := ih (E := E × E) isOpen_ball hO₂o hA₂ hB₂ hA₂2
      ((hu.mono hDU).prodMk hv) hmemD
      (fun K hK hKc => memLp_prodMk (hgs K (hK.trans hDU) hKc) (ha.mono_measure (hrest K hK)))
      (fun K hK hKc => memLp_prodMk (hgt K (hK.trans hDU) hKc) (hb.mono_measure (hrest K hK)))
      (HasWeakPartial.prodMk (hws.mono hDU) hwa) (HasWeakPartial.prodMk (hwt.mono hDU) hwb) heq₂
    have hvk : ContDiffOn ℝ k v D := contDiff_snd.comp_contDiffOn hw
    have huk : ContDiffOn ℝ k u D := contDiff_fst.comp_contDiffOn hw
    have hgr : ContDiffOn ℝ k (fun z => (z, u z)) D := contDiffOn_id.prodMk huk
    have hmaps : MapsTo (fun z => (z, u z)) D O := fun z hz => hmem z (hDU hz)
    have husk : ContDiffOn ℝ k us D :=
      ((hB.of_le (by exact_mod_cast le_top)).comp hgr hmaps).sub
        (((hA.of_le (by exact_mod_cast le_top)).comp hgr hmaps).clm_apply hvk)
    push_cast
    rw [contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    refine ⟨hC1.differentiableOn one_ne_zero, by simp, ?_⟩
    refine ContDiffOn.congr ?_ hfd
    exact (((smulRightL ℝ (ℝ × ℝ) E) (fst ℝ ℝ ℝ)).contDiff.comp_contDiffOn husk).add
      (((smulRightL ℝ (ℝ × ℝ) E) (snd ℝ ℝ ℝ)).contDiff.comp_contDiffOn hvk)

/-- A solution of class `W^{1,p}` is smooth in the interior, given the gain of one derivative. -/
theorem contDiffOn_of_gain {p : ℝ≥0∞} (hgain : LocalGain p) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {O : Set ((ℝ × ℝ) × E)} (hO : IsOpen O) {A : (ℝ × ℝ) × E → E →L[ℝ] E}
    {B : (ℝ × ℝ) × E → E} (hA : ContDiffOn ℝ ∞ A O) (hB : ContDiffOn ℝ ∞ B O)
    (hA2 : ∀ x ∈ O, ∀ v, A x (A x v) = -v) {u gs gt : ℝ × ℝ → E} (hu : ContinuousOn u U)
    (hmem : ∀ z ∈ U, (z, u z) ∈ O)
    (hgs : ∀ K ⊆ U, IsCompact K → MemLp gs p (volume.restrict K))
    (hgt : ∀ K ⊆ U, IsCompact K → MemLp gt p (volume.restrict K))
    (hws : HasWeakPartial U (1, 0) u gs) (hwt : HasWeakPartial U (0, 1) u gt)
    (heq : ∀ᵐ z ∂volume.restrict U, gs z + A (z, u z) (gt z) = B (z, u z)) :
    ContDiffOn ℝ ∞ u U ∧ ∀ z ∈ U,
      fderiv ℝ u z (1, 0) + A (z, u z) (fderiv ℝ u z (0, 1)) = B (z, u z) :=
  ⟨contDiffOn_infty.2 fun k =>
      (contDiffOn_nat_of_gain hgain k hU hO hA hB hA2 hu hmem hgs hgt hws hwt heq).1,
    (contDiffOn_nat_of_gain hgain 1 hU hO hA hB hA2 hu hmem hgs hgt hws hwt heq).2 le_rfl⟩

end FloerAnalysis.GLUA
