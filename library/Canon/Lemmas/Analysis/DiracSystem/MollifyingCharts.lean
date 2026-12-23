/-
Weakly null limits are strong limits of smooth vectors, by mollifications in charts.
-/
import Canon.Lemmas.Analysis.DiracSystem.OperatorCommutator

/-!
# Mollifications in finitely many charts

An inner product space of smooth sections is read in finitely many charts, glued back by
cut-offs and carries first order operators with formal adjoints.  If a limit `h` of smooth
sections is orthogonal to the images of all the adjoints, then it is a limit of smooth sections
whose images under all the operators tend to zero: mollify in the charts, the commutators being
bounded by the lemma of Friedrichs and tending to zero on each fixed section.  Neither
completeness nor ellipticity is used.

## Main definitions

* `DiracSystem.MollifyingCharts`: the readings and the gluing.
* `DiracSystem.MollifyingCharts.IsOperator`: an operator between two such spaces of sections,
  read as a first order operator.
* `DiracSystem.MollifyingCharts.mollified`: the mollification of a section.

## Main results

* `DiracSystem.MollifyingCharts.exists_seq_tendsto`: weakly null limits are strong.
-/

open MeasureTheory Filter Metric
open scoped RealInnerProductSpace ContDiff Topology

noncomputable section

namespace DiracSystem

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {S : Type*} [AddCommGroup S] [Module ℝ S]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {S' : Type*} [AddCommGroup S'] [Module ℝ S']
  {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
  {κ : Type*} [Fintype κ] {ι : Type*} [Fintype ι]

variable (F κ) in
/-- Readings of the sections `S`, embedded in `H`, in finitely many charts equal to the whole
model space, with cut-offs by which the sections are glued back. -/
structure MollifyingCharts (μ : Measure V) (emb : S →ₗ[ℝ] H) where
  /-- The reading of a section in a chart. -/
  read : κ → S →ₗ[ℝ] (V → F)
  /-- The section given by a field with compact support in a chart. -/
  glue : κ → (V → F) → S
  /-- The cut-offs. -/
  cutoff : κ → V → ℝ
  /-- The cut-offs are smooth. -/
  contDiff_cutoff : ∀ c, ContDiff ℝ ∞ (cutoff c)
  /-- The cut-offs have compact support. -/
  hasCompactSupport_cutoff : ∀ c, HasCompactSupport (cutoff c)
  /-- Readings are smooth. -/
  contDiff_read : ∀ c p, ContDiff ℝ ∞ (read c p)
  /-- The norm controls the readings on compact sets. -/
  exists_read_le : ∀ c K, IsCompact K →
    ∃ C, ∀ p, ∫ x in K, ‖read c p x‖ ^ 2 ∂μ ≤ C * ‖emb p‖ ^ 2
  /-- The square mean controls the norm of the glued fields. -/
  exists_glue_le : ∀ c K, IsCompact K → ∃ C, ∀ w : V → F, ContDiff ℝ ∞ w → (∀ x ∉ K, w x = 0) →
    ‖emb (glue c w)‖ ^ 2 ≤ C * ∫ x, ‖w x‖ ^ 2 ∂μ
  /-- Gluing is additive. -/
  glue_sub : ∀ c, ∀ w w' : V → F, ContDiff ℝ ∞ w → HasCompactSupport w → ContDiff ℝ ∞ w' →
    HasCompactSupport w' → emb (glue c fun x => w x - w' x) = emb (glue c w) - emb (glue c w')
  /-- The cut off readings glue to the section. -/
  sum_glue : ∀ p, emb (∑ c, glue c fun x => cutoff c x • read c p x) = emb p
  /-- A test field in a chart represents a functional on the sections. -/
  exists_inner_eq : ∀ c (ψ : V → F), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    ∃ q, ∀ p, ⟪emb p, emb q⟫ = ∫ x, ⟪read c p x, ψ x⟫ ∂μ

namespace MollifyingCharts

variable {μ : Measure V} {emb : S →ₗ[ℝ] H} (X : MollifyingCharts F κ μ emb) {v : ι → V}
  {emb' : S' →ₗ[ℝ] H'} {Y : MollifyingCharts F κ μ emb'}

/-- The operator `D` between two spaces of sections with the same cut-offs has the formal adjoint
`T` and is read as a first order operator. -/
structure IsOperator (Y : MollifyingCharts F κ μ emb') (v : ι → V) (D : S →ₗ[ℝ] S')
    (T : S' →ₗ[ℝ] S) (a : κ → ι → V → F →L[ℝ] F) (b : κ → V → F →L[ℝ] F) : Prop where
  /-- The two spaces have the same cut-offs. -/
  cutoff_eq : Y.cutoff = X.cutoff
  /-- The coefficients of order one are smooth. -/
  contDiff_symbol : ∀ c i, ContDiff ℝ ∞ (a c i)
  /-- The coefficient of order zero is smooth. -/
  contDiff_zeroOrder : ∀ c, ContDiff ℝ ∞ (b c)
  /-- The operator in a reading. -/
  read_apply : ∀ c p x, Y.read c (D p) x = applyOperator v (a c) (b c) (X.read c p) x
  /-- The operator on a glued field. -/
  apply_glue : ∀ c (w : V → F), ContDiff ℝ ∞ w → HasCompactSupport w →
    emb' (D (X.glue c w)) = emb' (Y.glue c (applyOperator v (a c) (b c) w))
  /-- The formal adjoint. -/
  inner_apply : ∀ p q, ⟪emb' (D p), emb' q⟫ = ⟪emb p, emb (T q)⟫

/-- The reading of a section cut off in a chart. -/
def cutRead (c : κ) (p : S) (x : V) : F :=
  X.cutoff c x • X.read c p x

theorem contDiff_cutRead (c : κ) (p : S) : ContDiff ℝ ∞ (X.cutRead c p) :=
  (X.contDiff_cutoff c).smul (X.contDiff_read c p)

theorem cutRead_eq_zero (c : κ) (p : S) {x : V} (hx : x ∉ tsupport (X.cutoff c)) :
    X.cutRead c p x = 0 := by
  simp [cutRead, image_eq_zero_of_notMem_tsupport hx]

theorem hasCompactSupport_cutRead (c : κ) (p : S) : HasCompactSupport (X.cutRead c p) :=
  HasCompactSupport.intro (X.hasCompactSupport_cutoff c) fun _ hx => X.cutRead_eq_zero c p hx

/-- The norm of glued fields is bounded by their norms in square mean. -/
theorem exists_norm_sum_glue_le {K : κ → Set V} (hK : ∀ c, IsCompact (K c)) :
    ∃ C, 0 ≤ C ∧ ∀ u : κ → V → F, (∀ c, ContDiff ℝ ∞ (u c)) → (∀ c, ∀ x ∉ K c, u c x = 0) →
      ‖emb (∑ c, X.glue c (u c))‖ ≤ C * ∑ c, Real.sqrt (∫ x, ‖u c x‖ ^ 2 ∂μ) := by
  choose C hC using fun c => X.exists_glue_le c (K c) (hK c)
  refine ⟨∑ c, Real.sqrt |C c|, Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _,
    fun u hu h0 => ?_⟩
  rw [map_sum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  calc ‖emb (X.glue c (u c))‖ = Real.sqrt (‖emb (X.glue c (u c))‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (|C c| * ∫ x, ‖u c x‖ ^ 2 ∂μ) :=
        Real.sqrt_le_sqrt ((hC c _ (hu c) (h0 c)).trans
          (mul_le_mul_of_nonneg_right (le_abs_self _) (integral_nonneg fun _ => sq_nonneg _)))
    _ = Real.sqrt |C c| * Real.sqrt (∫ x, ‖u c x‖ ^ 2 ∂μ) := Real.sqrt_mul (abs_nonneg _) _
    _ ≤ _ := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun c => Real.sqrt |C c|) (fun _ _ => Real.sqrt_nonneg _)
          (Finset.mem_univ c)) (Real.sqrt_nonneg _)

/-- Fields that converge in square mean glue to sections that converge. -/
theorem tendsto_sum_glue {α : Type*} {l : Filter α} {K : κ → Set V} (hK : ∀ c, IsCompact (K c))
    {u : α → κ → V → F} {u₀ : κ → V → F}
    (hu : ∀ᶠ t in l, ∀ c, ContDiff ℝ ∞ (u t c) ∧ ∀ x ∉ K c, u t c x = 0)
    (hu₀ : ∀ c, ContDiff ℝ ∞ (u₀ c)) (h0 : ∀ c, ∀ x ∉ K c, u₀ c x = 0)
    (h : ∀ c, Tendsto (fun t => ∫ x, ‖u t c x - u₀ c x‖ ^ 2 ∂μ) l (𝓝 0)) :
    Tendsto (fun t => emb (∑ c, X.glue c (u t c))) l (𝓝 (emb (∑ c, X.glue c (u₀ c)))) := by
  obtain ⟨C, -, hle⟩ := X.exists_norm_sum_glue_le hK
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _)
    (g := fun t => C * ∑ c, Real.sqrt (∫ x, ‖u t c x - u₀ c x‖ ^ 2 ∂μ)) ?_ ?_
  · filter_upwards [hu] with t ht
    have he : emb (∑ c, X.glue c (u t c)) - emb (∑ c, X.glue c (u₀ c)) =
        emb (∑ c, X.glue c fun x => u t c x - u₀ c x) := by
      rw [map_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun c _ => (X.glue_sub c _ _ (ht c).1
        (HasCompactSupport.intro (hK c) (ht c).2) (hu₀ c)
        (HasCompactSupport.intro (hK c) (h0 c))).symm
    rw [he]
    exact hle _ (fun c => (ht c).1.sub (hu₀ c)) fun c x hx => by
      simp [(ht c).2 x hx, h0 c x hx]
  · simpa using (tendsto_finsetSum Finset.univ fun c _ => (h c).sqrt).const_mul C

variable [BorelSpace V] [FiniteDimensional ℝ V] [μ.IsAddHaarMeasure]

/-- The mollification of a section of radius `ε`. -/
def mollified (ε : ℝ) (p : S) : S :=
  ∑ c, X.glue c (mollify μ ε (X.cutRead c p))

theorem contDiff_mollify_cutRead {ε : ℝ} (hε : 0 < ε) (c : κ) (p : S) :
    ContDiff ℝ ∞ (mollify μ ε (X.cutRead c p)) :=
  contDiff_mollify hε (X.contDiff_cutRead c p).continuous.locallyIntegrable

theorem mollify_cutRead_eq_zero {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (c : κ) (p : S) {x : V}
    (hx : x ∉ cthickening 1 (tsupport (X.cutoff c))) : mollify μ ε (X.cutRead c p) x = 0 :=
  mollify_eq_zero_of_notMem hε hε1 (fun _ hy => X.cutRead_eq_zero c p hy) hx

/-- The mollification is additive. -/
theorem emb_mollified_sub {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (p q : S) :
    emb (X.mollified ε (p - q)) = emb (X.mollified ε p) - emb (X.mollified ε q) := by
  have hs : ∀ c r, HasCompactSupport (mollify μ ε (X.cutRead c r)) := fun c r =>
    HasCompactSupport.intro (X.hasCompactSupport_cutoff c).isCompact.cthickening fun _ hx =>
      X.mollify_cutRead_eq_zero hε hε1 c r hx
  have hi : ∀ c r (x : V), Integrable (fun t => mollifier μ ε t • X.cutRead c r (x - t)) μ :=
    fun c r x => (hasCompactSupport_mollifier hε).convolutionExists_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (contDiff_mollifier ε).continuous
      (X.contDiff_cutRead c r).continuous.locallyIntegrable x
  simp only [mollified, map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← X.glue_sub c _ _ (X.contDiff_mollify_cutRead hε c p) (hs c p)
    (X.contDiff_mollify_cutRead hε c q) (hs c q)]
  refine congrArg (fun w => emb (X.glue c w)) (funext fun x => ?_)
  rw [← mollify_sub_apply (hi c p x) (hi c q x)]
  exact congrArg (fun w => mollify μ ε w x) (funext fun y => by
    simp [cutRead, map_sub, smul_sub])

omit [FiniteDimensional ℝ V] in
/-- A family of operators with compact support applied to a reading is controlled by the norm. -/
theorem exists_clm_read_le (c : κ) {B : V → F →L[ℝ] F} {K : Set V} (hK : IsCompact K)
    (hB : Continuous B) (h0 : ∀ x ∉ K, B x = 0) :
    ∃ C, 0 ≤ C ∧ ∀ p, ∫ x, ‖B x (X.read c p x)‖ ^ 2 ∂μ ≤ C * ‖emb p‖ ^ 2 := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hB.continuousOn
  obtain ⟨C, hC⟩ := X.exists_read_le c K hK
  refine ⟨M ^ 2 * |C|, by positivity, fun p => ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) fun x hx => by simp [h0 x hx],
    mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((hC p).trans
    (mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg _))) (sq_nonneg M))
  rw [← integral_const_mul]
  have hr : Continuous (X.read c p) := (X.contDiff_read c p).continuous
  refine setIntegral_mono_on (((hB.clm_apply hr).norm.pow 2).continuousOn.integrableOn_compact hK)
    (((hr.norm.pow 2).continuousOn.integrableOn_compact hK).const_mul _) hK.measurableSet
    fun x hx => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (((B x).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hM x hx) (norm_nonneg _))) 2

omit [FiniteDimensional ℝ V] in
/-- A cut off reading is controlled by the norm. -/
theorem exists_cutRead_le (c : κ) :
    ∃ C, 0 ≤ C ∧ ∀ p, ∫ x, ‖X.cutRead c p x‖ ^ 2 ∂μ ≤ C * ‖emb p‖ ^ 2 := by
  obtain ⟨C, hC, hle⟩ := X.exists_clm_read_le c
    (B := fun x => X.cutoff c x • ContinuousLinearMap.id ℝ F) (X.hasCompactSupport_cutoff c)
    ((X.contDiff_cutoff c).continuous.smul continuous_const) fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport hx]
  exact ⟨C, hC, fun p => le_of_eq_of_le (by simp [cutRead]) (hle p)⟩

variable [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
/-- Mollifications of sections are uniformly bounded. -/
theorem exists_norm_mollified_le :
    ∃ C, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ p, ‖emb (X.mollified ε p)‖ ≤ C * ‖emb p‖ := by
  obtain ⟨C, hC, hle⟩ := X.exists_norm_sum_glue_le
    fun c => (X.hasCompactSupport_cutoff c).isCompact.cthickening (r := 1)
  choose A hA hAle using X.exists_cutRead_le
  refine ⟨C * ∑ c, Real.sqrt (A c), mul_nonneg hC (Finset.sum_nonneg fun _ _ =>
    Real.sqrt_nonneg _), fun ε hε hε1 p => (hle _ (fun c => X.contDiff_mollify_cutRead hε c p)
      fun c x hx => X.mollify_cutRead_eq_zero hε hε1 c p hx).trans ?_⟩
  rw [mul_assoc, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ?_) hC
  refine (Real.sqrt_le_sqrt (((memLp_mollify hε
    ((X.contDiff_cutRead c p).continuous.memLp_of_hasCompactSupport
      (X.hasCompactSupport_cutRead c p))).2).trans (hAle c p))).trans_eq ?_
  rw [Real.sqrt_mul (hA c), Real.sqrt_sq (norm_nonneg _)]

/-- Mollifications of a section tend to it. -/
theorem tendsto_mollified (p : S) :
    Tendsto (fun ε => emb (X.mollified ε p)) (𝓝[>] 0) (𝓝 (emb p)) := by
  conv => enter [3, 1]; rw [← X.sum_glue p]
  refine X.tendsto_sum_glue (u₀ := fun c => X.cutRead c p)
    (fun c => (X.hasCompactSupport_cutoff c).isCompact.cthickening (r := 1)) ?_
    (fun c => X.contDiff_cutRead c p) (fun c x hx => X.cutRead_eq_zero c p fun h =>
      hx (self_subset_cthickening _ h)) fun c => ?_
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε c
    exact ⟨X.contDiff_mollify_cutRead hε.1 c p,
      fun x hx => X.mollify_cutRead_eq_zero hε.1 hε.2 c p hx⟩
  · exact tendsto_integral_norm_sq_mollify_sub
      ((X.contDiff_cutRead c p).continuous.memLp_of_hasCompactSupport
        (X.hasCompactSupport_cutRead c p))

variable {D : S →ₗ[ℝ] S'} {T : S' →ₗ[ℝ] S} {a : κ → ι → V → F →L[ℝ] F} {b : κ → V → F →L[ℝ] F}

omit [BorelSpace V] [FiniteDimensional ℝ V] [μ.IsAddHaarMeasure] [FiniteDimensional ℝ F] in
/-- The reading of an image, cut off. -/
theorem cutRead_apply (h : X.IsOperator Y v D T a b) (c : κ) (p : S) (x : V) :
    Y.cutRead c (D p) x = applyOperator v (a c) (b c) (X.cutRead c p) x -
      cutoffTerm v (a c) (X.cutoff c) (X.read c p) x := by
  rw [eq_sub_iff_add_eq]
  rw [cutRead, h.read_apply, h.cutoff_eq]
  exact (applyOperator_smul ((X.contDiff_cutoff c).differentiable (by simp))
    ((X.contDiff_read c p).differentiable (by simp)) x).symm

/-- The field by which mollification fails to commute with an operator in a chart. -/
def commutatorField (ε : ℝ) (v : ι → V) (a : κ → ι → V → F →L[ℝ] F) (b : κ → V → F →L[ℝ] F)
    (p : S) (c : κ) (x : V) : F :=
  (applyOperator v (a c) (b c) (mollify μ ε (X.cutRead c p)) x -
      mollify μ ε (applyOperator v (a c) (b c) (X.cutRead c p)) x) +
    mollify μ ε (cutoffTerm v (a c) (X.cutoff c) (X.read c p)) x

omit [FiniteDimensional ℝ F] in
theorem commutatorField_props (h : X.IsOperator Y v D T a b) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (p : S) (c : κ) : ContDiff ℝ ∞ (X.commutatorField ε v a b p c) ∧
      ∀ x ∉ cthickening 1 (tsupport (X.cutoff c)), X.commutatorField ε v a b p c x = 0 := by
  have ha := h.contDiff_symbol c
  have hb := h.contDiff_zeroOrder c
  refine ⟨((contDiff_applyOperator ha hb (X.contDiff_mollify_cutRead hε c p)).sub
    (contDiff_mollify hε (contDiff_applyOperator ha hb
      (X.contDiff_cutRead c p)).continuous.locallyIntegrable)).add
    (contDiff_mollify hε (contDiff_cutoffTerm ha (X.contDiff_cutoff c)
      (X.contDiff_read c p)).continuous.locallyIntegrable), fun x hx => ?_⟩
  have hsub : tsupport (X.cutRead c p) ⊆ tsupport (X.cutoff c) :=
    closure_minimal (fun y hy => by_contra fun hn => hy (X.cutRead_eq_zero c p hn))
      (isClosed_tsupport _)
  have hm : tsupport (mollify μ ε (X.cutRead c p)) ⊆ cthickening 1 (tsupport (X.cutoff c)) :=
    closure_minimal (fun y hy => by_contra fun hn =>
      hy (X.mollify_cutRead_eq_zero hε hε1 c p hn)) isClosed_cthickening
  simp only [commutatorField]
  rw [applyOperator_eq_zero fun hh => hx (hm hh),
    mollify_eq_zero_of_notMem hε hε1 (fun y hy => applyOperator_eq_zero fun hh => hy (hsub hh)) hx,
    mollify_eq_zero_of_notMem hε hε1 (fun y hy => cutoffTerm_eq_zero hy) hx]
  simp

omit [FiniteDimensional ℝ F] in
/-- The commutator of mollification and an operator is glued from the fields above. -/
theorem emb_apply_mollified_sub (h : X.IsOperator Y v D T a b) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (p : S) : emb' (D (X.mollified ε p)) - emb' (Y.mollified ε (D p)) =
      emb' (∑ c, Y.glue c (X.commutatorField ε v a b p c)) := by
  simp only [mollified, map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  have ha := h.contDiff_symbol c
  have hb := h.contDiff_zeroOrder c
  have hK := (X.hasCompactSupport_cutoff c).isCompact.cthickening (r := 1)
  have hms : HasCompactSupport (mollify μ ε (X.cutRead c p)) :=
    HasCompactSupport.intro hK fun _ hx => X.mollify_cutRead_eq_zero hε hε1 c p hx
  have hA := contDiff_applyOperator (v := v) ha hb (X.contDiff_mollify_cutRead hε c p)
  have hAs : HasCompactSupport (applyOperator v (a c) (b c) (mollify μ ε (X.cutRead c p))) :=
    HasCompactSupport.intro hms fun _ hx => applyOperator_eq_zero hx
  rw [h.apply_glue c _ (X.contDiff_mollify_cutRead hε c p) hms,
    ← Y.glue_sub c _ _ hA hAs (Y.contDiff_mollify_cutRead hε c (D p))
      (HasCompactSupport.intro ((Y.hasCompactSupport_cutoff c).isCompact.cthickening (r := 1))
        fun _ hx => Y.mollify_cutRead_eq_zero hε hε1 c (D p) hx)]
  refine congrArg (fun w => emb' (Y.glue c w)) (funext fun x => ?_)
  have hi : ∀ {g : V → F}, Continuous g → Integrable (fun t => mollifier μ ε t • g (x - t)) μ :=
    fun hg => (hasCompactSupport_mollifier hε).convolutionExists_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (contDiff_mollifier ε).continuous hg.locallyIntegrable x
  rw [funext (X.cutRead_apply h c p),
    mollify_sub_apply (hi (contDiff_applyOperator ha hb (X.contDiff_cutRead c p)).continuous)
      (hi (contDiff_cutoffTerm ha (X.contDiff_cutoff c) (X.contDiff_read c p)).continuous),
    commutatorField]
  abel

/-- The commutator of mollification and an operator is uniformly bounded. -/
theorem exists_norm_commutator_le (h : X.IsOperator Y v D T a b) :
    ∃ C, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ p,
      ‖emb' (D (X.mollified ε p)) - emb' (Y.mollified ε (D p))‖ ≤ C * ‖emb p‖ := by
  obtain ⟨C, hC, hle⟩ := Y.exists_norm_sum_glue_le
    fun c => (X.hasCompactSupport_cutoff c).isCompact.cthickening (r := 1)
  choose A hA hAle using X.exists_cutRead_le
  choose G hG hGle using fun c => exists_operator_commutator_sq_le (μ := μ) (v := v)
    (X.hasCompactSupport_cutoff c).isCompact (h.contDiff_symbol c) (h.contDiff_zeroOrder c)
  choose B hB hBle using fun c => X.exists_clm_read_le c
    (B := fun x => ∑ i, fderiv ℝ (X.cutoff c) x (v i) • a c i x)
    (X.hasCompactSupport_cutoff c).isCompact
    (continuous_finsetSum _ fun i _ =>
      (contDiff_fderiv_apply (X.contDiff_cutoff c) (v i)).continuous.smul
        (h.contDiff_symbol c i).continuous)
    fun x hx => by simp [fderiv_of_notMem_tsupport ℝ hx]
  refine ⟨C * ∑ c, Real.sqrt (2 * (G c * A c) + 2 * B c), mul_nonneg hC
    (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _), fun ε hε hε1 p => ?_⟩
  rw [X.emb_apply_mollified_sub h hε hε1 p]
  refine (hle _ (fun c => (X.commutatorField_props h hε hε1 p c).1)
    fun c => (X.commutatorField_props h hε hε1 p c).2).trans ?_
  rw [mul_assoc, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ?_) hC
  refine (Real.sqrt_le_sqrt (y := (2 * (G c * A c) + 2 * B c) * ‖emb p‖ ^ 2) ?_).trans_eq
    (by rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)])
  have ha := h.contDiff_symbol c
  have hb := h.contDiff_zeroOrder c
  have hw := X.contDiff_cutRead c p
  have hAs : HasCompactSupport (applyOperator v (a c) (b c) (X.cutRead c p)) :=
    HasCompactSupport.intro (X.hasCompactSupport_cutRead c p) fun _ hx => applyOperator_eq_zero hx
  have hms : HasCompactSupport (mollify μ ε (X.cutRead c p)) :=
    HasCompactSupport.intro (X.hasCompactSupport_cutoff c).isCompact.cthickening
      fun _ hx => X.mollify_cutRead_eq_zero hε hε1 c p hx
  have h2a : MemLp (fun x => applyOperator v (a c) (b c) (mollify μ ε (X.cutRead c p)) x -
      mollify μ ε (applyOperator v (a c) (b c) (X.cutRead c p)) x) 2 μ :=
    ((contDiff_applyOperator ha hb
      (X.contDiff_mollify_cutRead hε c p)).continuous.memLp_of_hasCompactSupport
        (HasCompactSupport.intro hms fun _ hx => applyOperator_eq_zero hx)).sub
      (memLp_mollify hε ((contDiff_applyOperator ha hb hw).continuous.memLp_of_hasCompactSupport
        hAs)).1
  have hc2 : MemLp (cutoffTerm v (a c) (X.cutoff c) (X.read c p)) 2 μ :=
    (contDiff_cutoffTerm ha (X.contDiff_cutoff c)
      (X.contDiff_read c p)).continuous.memLp_of_hasCompactSupport
        (HasCompactSupport.intro (X.hasCompactSupport_cutoff c) fun _ hx => cutoffTerm_eq_zero hx)
  refine (integral_norm_sq_add_le h2a (memLp_mollify hε hc2).1).trans ?_
  have e1 := (hGle c _ hw (fun x hx => X.cutRead_eq_zero c p hx) ε hε hε1).trans
    (mul_le_mul_of_nonneg_left (hAle c p) (hG c))
  have e2 : ∫ x, ‖mollify μ ε (cutoffTerm v (a c) (X.cutoff c) (X.read c p)) x‖ ^ 2 ∂μ ≤
      B c * ‖emb p‖ ^ 2 :=
    (memLp_mollify hε hc2).2.trans (le_of_eq_of_le
      (by simp [cutoffTerm]) (hBle c p))
  linarith

/-- The commutator of mollification and an operator tends to zero on every section. -/
theorem tendsto_commutator (h : X.IsOperator Y v D T a b) (p : S) :
    Tendsto (fun ε => emb' (D (X.mollified ε p)) - emb' (Y.mollified ε (D p))) (𝓝[>] 0) (𝓝 0) := by
  have hz : emb' (∑ c, Y.glue c (cutoffTerm v (a c) (X.cutoff c) (X.read c p))) = 0 := by
    have e : ∀ c, emb' (Y.glue c (cutoffTerm v (a c) (X.cutoff c) (X.read c p))) =
        emb' (D (X.glue c (X.cutRead c p))) - emb' (Y.glue c (Y.cutRead c (D p))) := fun c => by
      rw [h.apply_glue c _ (X.contDiff_cutRead c p) (X.hasCompactSupport_cutRead c p),
        ← Y.glue_sub c _ _ (contDiff_applyOperator (h.contDiff_symbol c) (h.contDiff_zeroOrder c)
          (X.contDiff_cutRead c p))
          (HasCompactSupport.intro (X.hasCompactSupport_cutRead c p)
            fun _ hx => applyOperator_eq_zero hx)
          (Y.contDiff_cutRead c (D p)) (Y.hasCompactSupport_cutRead c (D p))]
      refine congrArg (fun w => emb' (Y.glue c w)) (funext fun x => ?_)
      rw [X.cutRead_apply h]
      abel
    have hDp : emb' (D (∑ c, X.glue c (X.cutRead c p))) = emb' (D p) := by
      set w := ∑ c, X.glue c (X.cutRead c p)
      have hw : emb (w - p) = 0 := by
        rw [map_sub, sub_eq_zero]
        exact X.sum_glue p
      have h1 := h.inner_apply (w - p) (D (w - p))
      rw [hw, inner_zero_left, inner_self_eq_zero, map_sub, map_sub, sub_eq_zero] at h1
      exact h1
    rw [map_sum, Finset.sum_congr rfl fun c _ => e c, Finset.sum_sub_distrib, ← map_sum,
      ← map_sum, ← map_sum, hDp, show emb' (∑ c, Y.glue c (Y.cutRead c (D p))) = emb' (D p) from
      Y.sum_glue (D p), sub_self]
  rw [← hz]
  refine (Y.tendsto_sum_glue (u := fun ε => X.commutatorField ε v a b p)
    (fun c => (X.hasCompactSupport_cutoff c).isCompact.cthickening (r := 1)) ?_
    (fun c => contDiff_cutoffTerm (h.contDiff_symbol c) (X.contDiff_cutoff c)
      (X.contDiff_read c p))
    (fun c x hx => cutoffTerm_eq_zero fun hh => hx (self_subset_cthickening _ hh))
    fun c => ?_).congr' ?_
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε c
    exact X.commutatorField_props h hε.1 hε.2 p c
  · have ha := h.contDiff_symbol c
    have hb := h.contDiff_zeroOrder c
    have hw := X.contDiff_cutRead c p
    have hct : ContDiff ℝ ∞ (cutoffTerm v (a c) (X.cutoff c) (X.read c p)) :=
      contDiff_cutoffTerm ha (X.contDiff_cutoff c) (X.contDiff_read c p)
    have hc2 : MemLp (cutoffTerm v (a c) (X.cutoff c) (X.read c p)) 2 μ :=
      hct.continuous.memLp_of_hasCompactSupport (HasCompactSupport.intro
        (X.hasCompactSupport_cutoff c) fun _ hx => cutoffTerm_eq_zero hx)
    have hlim := ((tendsto_operator_commutator (μ := μ) (v := v) ha hb hw
      (X.hasCompactSupport_cutRead c p)).const_mul 2).add
      ((tendsto_integral_norm_sq_mollify_sub hc2).const_mul 2)
    simp only [mul_zero, add_zero] at hlim
    refine squeeze_zero' (Eventually.of_forall fun ε => integral_nonneg fun _ => sq_nonneg _) ?_
      hlim
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε
    simp only [commutatorField, add_sub_assoc]
    have hms : HasCompactSupport (mollify μ ε (X.cutRead c p)) :=
      HasCompactSupport.intro (X.hasCompactSupport_cutoff c).isCompact.cthickening
        fun _ hx => X.mollify_cutRead_eq_zero hε.1 hε.2 c p hx
    exact integral_norm_sq_add_le
      (((contDiff_applyOperator ha hb
        (X.contDiff_mollify_cutRead hε.1 c p)).continuous.memLp_of_hasCompactSupport
          (HasCompactSupport.intro hms fun _ hx => applyOperator_eq_zero hx)).sub
        (memLp_mollify hε.1 ((contDiff_applyOperator ha hb
          hw).continuous.memLp_of_hasCompactSupport (HasCompactSupport.intro
            (X.hasCompactSupport_cutRead c p) fun _ hx => applyOperator_eq_zero hx))).1)
      ((memLp_mollify hε.1 hc2).1.sub hc2)
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε
    exact (X.emb_apply_mollified_sub h hε.1 hε.2 p).symm

/-- For a fixed radius the mollified images of sections tend to zero, if the sections converge
and their limit is orthogonal to the images of the adjoint. -/
theorem tendsto_mollified_apply (h : X.IsOperator Y v D T a b) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {y : ℕ → S} {g : H} (hy : Tendsto (fun k => emb (y k)) atTop (𝓝 g))
    (horth : ∀ q, ⟪g, emb (T q)⟫ = 0) :
    Tendsto (fun k => emb' (Y.mollified ε (D (y k)))) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := hy.norm.isBoundedUnder_le.bddAbove_range
  have hyb : ∀ k, ‖emb (y k)‖ ≤ N := fun k => hN ⟨k, rfl⟩
  obtain ⟨C, -, hle⟩ := Y.exists_norm_sum_glue_le
    fun c => (X.hasCompactSupport_cutoff c).isCompact.cthickening (r := 1)
  refine squeeze_zero_norm (fun k => hle _ (fun c => Y.contDiff_mollify_cutRead hε c (D (y k)))
    fun c x hx => Y.mollify_cutRead_eq_zero hε hε1 c (D (y k)) (by rwa [h.cutoff_eq])) ?_
  suffices key : ∀ c, Tendsto
      (fun k => ∫ x, ‖mollify μ ε (Y.cutRead c (D (y k))) x‖ ^ 2 ∂μ) atTop (𝓝 0) by
    simpa using (tendsto_finsetSum Finset.univ fun c _ => (key c).sqrt).const_mul C
  intro c
  have ha := h.contDiff_symbol c
  have hb := h.contDiff_zeroOrder c
  set K := tsupport (X.cutoff c)
  have hK : IsCompact K := X.hasCompactSupport_cutoff c
  obtain ⟨A, hA0, hA⟩ := X.exists_cutRead_le c
  obtain ⟨B, hB0, hB⟩ := X.exists_clm_read_le c
    (B := fun x => ∑ i, fderiv ℝ (X.cutoff c) x (v i) • a c i x) hK
    (continuous_finsetSum _ fun i _ =>
      (contDiff_fderiv_apply (X.contDiff_cutoff c) (v i)).continuous.smul (ha i).continuous)
    fun x hx => by simp [fderiv_of_notMem_tsupport ℝ hx]
  obtain ⟨P, hP⟩ := exists_norm_mollify_operator_le (μ := μ) (v := v) hK ha hb hε
  obtain ⟨R, hR⟩ := (exists_bound_mollify (μ := μ) (F := F) hK (B * N ^ 2) hε).1
  have hsplit : ∀ p x, mollify μ ε (Y.cutRead c (D p)) x =
      mollify μ ε (applyOperator v (a c) (b c) (X.cutRead c p)) x -
        mollify μ ε (cutoffTerm v (a c) (X.cutoff c) (X.read c p)) x := fun p x => by
    have hi : ∀ {g : V → F}, Continuous g → Integrable (fun t => mollifier μ ε t • g (x - t)) μ :=
      fun hg => (hasCompactSupport_mollifier hε).convolutionExists_left
        (ContinuousLinearMap.lsmul ℝ ℝ) (contDiff_mollifier ε).continuous hg.locallyIntegrable x
    rw [funext (X.cutRead_apply h c p),
      mollify_sub_apply (hi (contDiff_applyOperator ha hb (X.contDiff_cutRead c p)).continuous)
        (hi (contDiff_cutoffTerm ha (X.contDiff_cutoff c) (X.contDiff_read c p)).continuous)]
  set M := |P| * Real.sqrt (μ.real K * (A * N ^ 2)) + |R|
  have hbound : ∀ k x, ‖mollify μ ε (Y.cutRead c (D (y k))) x‖ ^ 2 ≤
      (cthickening 1 K).indicator (fun _ => M ^ 2) x := fun k x => by
    by_cases hx : x ∈ cthickening 1 K
    · rw [Set.indicator_of_mem hx, hsplit]
      refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) 2
      · refine (hP _ (X.contDiff_cutRead c _) (fun z hz => X.cutRead_eq_zero c _ hz) x).trans ?_
        refine mul_le_mul (le_abs_self P) ?_ (integral_nonneg fun _ => norm_nonneg _)
          (abs_nonneg P)
        refine (integral_norm_le_sqrt hK (X.contDiff_cutRead c _).continuous
          fun z hz => X.cutRead_eq_zero c _ hz).trans (Real.sqrt_le_sqrt ?_)
        exact mul_le_mul_of_nonneg_left ((hA _).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (hyb k) 2) hA0)) measureReal_nonneg
      · refine (hR _ (contDiff_cutoffTerm ha (X.contDiff_cutoff c)
          (X.contDiff_read c _)).continuous (fun z hz => cutoffTerm_eq_zero hz) ?_ x).trans
          (le_abs_self R)
        refine le_of_eq_of_le (by simp [cutoffTerm]) ((hB (y k)).trans ?_)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hyb k) 2) hB0
    · rw [Set.indicator_of_notMem hx, Y.mollify_cutRead_eq_zero hε hε1 c _ (by rwa [h.cutoff_eq])]
      simp
  have hpt : ∀ x e,
      Tendsto (fun k => ⟪e, mollify μ ε (Y.cutRead c (D (y k))) x⟫) atTop (𝓝 0) := by
    intro x e
    obtain ⟨q, hq⟩ := Y.exists_inner_eq c (fun z => (mollifier μ ε (x - z) * X.cutoff c z) • e)
      ((((contDiff_mollifier ε).comp (contDiff_const.sub contDiff_id)).mul
        (X.contDiff_cutoff c)).smul contDiff_const)
      (HasCompactSupport.intro hK fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz])
    have he : ∀ k, ⟪e, mollify μ ε (Y.cutRead c (D (y k))) x⟫ = ⟪emb (y k), emb (T q)⟫ := by
      intro k
      rw [← h.inner_apply, hq, mollify_apply, ← integral_inner
        (f := fun t => mollifier μ ε t • Y.cutRead c (D (y k)) (x - t))
        ((hasCompactSupport_mollifier hε).convolutionExists_left
          (ContinuousLinearMap.lsmul ℝ ℝ) (contDiff_mollifier ε).continuous
          (Y.contDiff_cutRead c _).continuous.locallyIntegrable x) e,
        ← integral_sub_left_eq_self _ μ x]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only [cutRead, h.cutoff_eq, sub_sub_cancel, inner_smul_right, real_inner_comm e]
      ring
    simpa only [he, horth q] using hy.inner (𝕜 := ℝ) (tendsto_const_nhds (x := emb (T q)))
  have hlim : ∀ x,
      Tendsto (fun k => ‖mollify μ ε (Y.cutRead c (D (y k))) x‖ ^ 2) atTop (𝓝 0) := by
    intro x
    have hu : Tendsto (fun k => ∑ i, ⟪stdOrthonormalBasis ℝ F i,
        mollify μ ε (Y.cutRead c (D (y k))) x⟫ ^ 2) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun i _ =>
        (hpt x (stdOrthonormalBasis ℝ F i)).pow 2
    exact hu.congr fun k => (stdOrthonormalBasis ℝ F).sum_sq_inner_right _
  have hint := tendsto_integral_of_dominated_convergence (μ := μ)
    ((cthickening 1 K).indicator fun _ => M ^ 2)
    (fun k =>
      ((Y.contDiff_mollify_cutRead hε c (D (y k))).continuous.norm.pow 2).aestronglyMeasurable)
    ((integrableOn_const (hs := hK.cthickening.measure_lt_top.ne)).integrable_indicator
      hK.cthickening.measurableSet)
    (fun k => ae_of_all _ fun x => by simpa using hbound k x) (ae_of_all _ hlim)
  simpa using hint

omit [FiniteDimensional ℝ F] in
/-- A mollified section has a small image if the section is close to one on which the commutator
is small and the mollification of its image is small. -/
theorem norm_apply_mollified_lt (h : X.IsOperator Y v D T a b) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {C : ℝ} (hC : ∀ p, ‖emb' (D (X.mollified ε p)) - emb' (Y.mollified ε (D p))‖ ≤ C * ‖emb p‖)
    {p q : S} {η : ℝ} (h1 : ‖emb' (D (X.mollified ε q)) - emb' (Y.mollified ε (D q))‖ < η)
    (h2 : ‖emb' (Y.mollified ε (D p))‖ < η) :
    ‖emb' (D (X.mollified ε p))‖ < C * ‖emb (p - q)‖ + 2 * η := by
  have e1 := X.emb_mollified_sub hε hε1 p q
  have e3 : emb' (D (X.mollified ε (p - q))) =
      emb' (D (X.mollified ε p)) - emb' (D (X.mollified ε q)) := by
    set w := X.mollified ε (p - q) - (X.mollified ε p - X.mollified ε q) with hw'
    have hw : emb w = 0 := by rw [hw', map_sub, map_sub, e1, sub_self]
    have h3 := h.inner_apply w (D w)
    rw [hw, inner_zero_left, inner_self_eq_zero, hw', map_sub, map_sub, map_sub, map_sub,
      sub_eq_zero] at h3
    exact h3
  have h3 := hC (p - q)
  rw [map_sub D p, Y.emb_mollified_sub hε hε1, e3] at h3
  rw [show emb' (D (X.mollified ε p)) =
    (emb' (D (X.mollified ε p)) - emb' (D (X.mollified ε q)) -
      (emb' (Y.mollified ε (D p)) - emb' (Y.mollified ε (D q)))) +
    (emb' (D (X.mollified ε q)) - emb' (Y.mollified ε (D q))) +
      emb' (Y.mollified ε (D p)) by abel]
  exact norm_add₃_le.trans_lt (by linarith)

variable {S'' : Type*} [AddCommGroup S''] [Module ℝ S''] {H'' : Type*} [NormedAddCommGroup H'']
  [InnerProductSpace ℝ H''] {emb'' : S'' →ₗ[ℝ] H''} {Z : MollifyingCharts F κ μ emb''}
  {D₂ : S →ₗ[ℝ] S''} {T₂ : S'' →ₗ[ℝ] S} {a₂ : κ → ι → V → F →L[ℝ] F} {b₂ : κ → V → F →L[ℝ] F}

/-- **Weakly null limits are strong**: if a limit `g` of sections is orthogonal to the images of
the adjoints of two operators, then it is a limit of sections whose images under both tend to
zero. -/
theorem exists_seq_tendsto (h : X.IsOperator Y v D T a b) (h₂ : X.IsOperator Z v D₂ T₂ a₂ b₂)
    {y : ℕ → S} {g : H} (hy : Tendsto (fun k => emb (y k)) atTop (𝓝 g))
    (horth : ∀ q, ⟪g, emb (T q)⟫ = 0) (horth₂ : ∀ q, ⟪g, emb (T₂ q)⟫ = 0) :
    ∃ x : ℕ → S, Tendsto (fun n => emb (x n)) atTop (𝓝 g) ∧
      Tendsto (fun n => emb' (D (x n))) atTop (𝓝 0) ∧
      Tendsto (fun n => emb'' (D₂ (x n))) atTop (𝓝 0) := by
  obtain ⟨C, hC, hMb⟩ := X.exists_norm_mollified_le
  obtain ⟨G, hG, hGb⟩ := X.exists_norm_commutator_le h
  obtain ⟨G₂, hG₂, hGb₂⟩ := X.exists_norm_commutator_le h₂
  suffices key : ∀ η : ℝ, 0 < η → ∃ x, ‖emb x - g‖ ≤ (2 * C + 2) * η ∧
      ‖emb' (D x)‖ ≤ (2 * G + 2) * η ∧ ‖emb'' (D₂ x)‖ ≤ (2 * G₂ + 2) * η by
    choose x hx using fun n : ℕ => key (1 / ((n : ℝ) + 1)) (by positivity)
    have hlim : ∀ r : ℝ, Tendsto (fun n : ℕ => r * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := fun r => by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul r
    exact ⟨x, tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun n => norm_nonneg _) (fun n => (hx n).1) (hlim _)),
      squeeze_zero_norm (fun n => (hx n).2.1) (hlim _),
      squeeze_zero_norm (fun n => (hx n).2.2) (hlim _)⟩
  intro η hη
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.1 hy η hη
  have hD := Metric.tendsto_nhds.1 (X.tendsto_commutator h (y m)) η hη
  have hD₂ := Metric.tendsto_nhds.1 (X.tendsto_commutator h₂ (y m)) η hη
  have hM := Metric.tendsto_nhds.1 (X.tendsto_mollified (y m)) η hη
  obtain ⟨ε, ⟨hεM, hεD, hεD₂⟩, hε⟩ :=
    ((hM.and (hD.and hD₂)).and (Ioc_mem_nhdsGT zero_lt_one)).exists
  rw [dist_eq_norm] at hεM hεD hεD₂
  rw [sub_zero] at hεD hεD₂
  have hk := Metric.tendsto_nhds.1 (X.tendsto_mollified_apply h hε.1 hε.2 hy horth) η hη
  have hk₂ := Metric.tendsto_nhds.1 (X.tendsto_mollified_apply h₂ hε.1 hε.2 hy horth₂) η hη
  obtain ⟨k, ⟨hkD, hkD₂⟩, hkm⟩ := ((hk.and hk₂).and (eventually_ge_atTop m)).exists
  rw [dist_eq_norm, sub_zero] at hkD hkD₂
  have hkη := hm k hkm
  have hmη := hm m le_rfl
  rw [dist_eq_norm] at hkη hmη
  have hd : ‖emb (y k - y m)‖ ≤ 2 * η := by
    rw [map_sub, show emb (y k) - emb (y m) = (emb (y k) - g) - (emb (y m) - g) by abel]
    exact (norm_sub_le _ _).trans (by linarith)
  refine ⟨X.mollified ε (y k), ?_, ?_, ?_⟩
  · have h1 := (hMb ε hε.1 hε.2 (y k - y m)).trans (mul_le_mul_of_nonneg_left hd hC)
    rw [X.emb_mollified_sub hε.1 hε.2] at h1
    rw [show emb (X.mollified ε (y k)) - g = (emb (X.mollified ε (y k)) -
      emb (X.mollified ε (y m))) + (emb (X.mollified ε (y m)) - emb (y m)) + (emb (y m) - g) by
      abel]
    exact norm_add₃_le.trans (by linarith)
  · have := X.norm_apply_mollified_lt h hε.1 hε.2 (hGb ε hε.1 hε.2) hεD hkD
    linarith [mul_le_mul_of_nonneg_left hd hG]
  · have := X.norm_apply_mollified_lt h₂ hε.1 hε.2 (hGb₂ ε hε.1 hε.2) hεD₂ hkD₂
    linarith [mul_le_mul_of_nonneg_left hd hG₂]

end MollifyingCharts

end DiracSystem
