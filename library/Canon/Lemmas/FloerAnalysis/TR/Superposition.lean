/-
Smooth superposition operators.
-/
import Canon.Lemmas.FloerAnalysis.TR.PathFamily
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Smooth superposition operators

A family `g : α → V → U` of maps of normed spaces that is smooth in the fibre variable, with
derivatives continuous in both variables and with only the values of a compact set of base
points, acts smoothly on bounded continuous maps, `ξ ↦ (x ↦ g x (ξ x))`, near zero.  Composed
with a map into `L^p` whose increments its derivative sees, it is smooth into `L^p` too.  So the
map `w ↦ ∂ₛw + a(·, w) ∂ₜw + b(·, w)` on a space of Sobolev class is smooth, also in finitely
many parameters of `a` and `b`.

## Main results

* `FloerAnalysis.contDiffOn_fibreMap`, `FloerAnalysis.contDiffOn_fibreLp`: smoothness of the
  superposition into bounded continuous maps and into `L^p`.
* `FloerAnalysis.contDiffOn_quasilinear`, `FloerAnalysis.coeFn_fderiv_quasilinear`: smoothness and
  derivative of a quasilinear map.
* `FloerAnalysis.isSmoothFibreFamily_of_contDiffOn`: families from jointly smooth functions.
-/

open Metric Set Filter MeasureTheory
open scoped BoundedContinuousFunction Topology ENNReal ContDiff

noncomputable section

namespace FloerAnalysis

universe u v

variable {α : Type v} [TopologicalSpace α]
  {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {U : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- A family of maps on the ball of radius `r`, smooth in the fibre with derivatives continuous
in both variables and bounded, uniformly in the base point, on smaller balls. -/
structure IsSmoothFibreFamily (g : α → V → U) (r : ℝ) : Prop where
  contDiffOn : ∀ x, ContDiffOn ℝ ∞ (g x) (ball 0 r)
  continuousOn : ∀ k : ℕ,
    ContinuousOn (fun z : α × V => iteratedFDeriv ℝ k (g z.1) z.2) (univ ×ˢ ball 0 r)
  bounded : ∀ k : ℕ, ∀ ρ < r,
    ∃ C, ∀ x, ∀ v ∈ closedBall (0 : V) ρ, ‖iteratedFDeriv ℝ k (g x) v‖ ≤ C

/-- The superposition `x ↦ g x (ξ x)`, set to zero where it is not bounded and continuous. -/
def fibreMap (g : α → V → U) (ξ : α →ᵇ V) : α →ᵇ U :=
  open Classical in
  if h : Continuous (fun x => g x (ξ x)) ∧ ∃ C, ∀ x, ‖g x (ξ x)‖ ≤ C then
    BoundedContinuousFunction.ofNormedAddCommGroup _ h.1 _ h.2.choose_spec
  else 0

/-- Pointwise application of bounded continuous families of linear maps. -/
def fibreApply : (α →ᵇ V →L[ℝ] U) →L[ℝ] (α →ᵇ V) →L[ℝ] α →ᵇ U :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ
      (fun (A : α →ᵇ V →L[ℝ] U) (h : α →ᵇ V) =>
        BoundedContinuousFunction.ofNormedAddCommGroup (fun x => A x (h x))
          (A.continuous.clm_apply h.continuous) (‖A‖ * ‖h‖) fun x =>
            ((A x).le_opNorm _).trans (mul_le_mul (A.norm_coe_le_norm x) (h.norm_coe_le_norm x)
              (norm_nonneg _) (norm_nonneg A)))
      (fun A A' h => by ext; simp)
      (fun c A h => by ext; simp)
      (fun A h h' => by ext; simp)
      (fun c A h => by ext; simp))
    1 fun A h => by
      refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun x => ?_
      simpa using ((A x).le_opNorm _).trans (mul_le_mul (A.norm_coe_le_norm x)
        (h.norm_coe_le_norm x) (norm_nonneg _) (norm_nonneg _))

/-- The value of a pointwise application. -/
@[simp]
theorem fibreApply_apply (A : α →ᵇ V →L[ℝ] U) (h : α →ᵇ V) (x : α) :
    fibreApply A h x = A x (h x) := rfl

/-- A family with only the maps of a compact set of base points is uniformly bounded with all its
derivatives. -/
theorem IsSmoothFibreFamily.of_static [FiniteDimensional ℝ V] {g : α → V → U} {r : ℝ}
    (h : ∀ x, ContDiffOn ℝ ∞ (g x) (ball 0 r))
    (hc : ∀ k : ℕ,
      ContinuousOn (fun z : α × V => iteratedFDeriv ℝ k (g z.1) z.2) (univ ×ˢ ball 0 r))
    (hstat : ∃ K : Set α, IsCompact K ∧ ∀ x, ∃ y ∈ K, g x = g y) :
    IsSmoothFibreFamily g r where
  contDiffOn := h
  continuousOn := hc
  bounded k ρ hρ := by
    have : ProperSpace V := FiniteDimensional.proper ℝ V
    obtain ⟨K, hK, hstat⟩ := hstat
    obtain ⟨C, hC⟩ := (hK.prod (isCompact_closedBall (0 : V) ρ)).exists_bound_of_continuousOn
      ((hc k).mono (prod_mono (subset_univ _) (closedBall_subset_ball hρ)))
    refine ⟨C, fun x v hv => ?_⟩
    obtain ⟨y, hy, hxy⟩ := hstat x
    rw [hxy]
    exact hC (y, v) ⟨hy, hv⟩

namespace IsSmoothFibreFamily

variable {g : α → V → U} {r : ℝ} (hg : IsSmoothFibreFamily g r)
include hg

/-- The values depend continuously on both variables. -/
theorem continuousOn_apply : ContinuousOn (fun z : α × V => g z.1 z.2) (univ ×ˢ ball 0 r) := by
  refine ((continuousMultilinearCurryFin0 ℝ V U).continuous.comp_continuousOn
    (hg.continuousOn 0)).congr fun z _ => ?_
  simp [continuousMultilinearCurryFin0_apply]

/-- The derivatives in the fibre form such a family again. -/
theorem fderiv : IsSmoothFibreFamily (fun x => _root_.fderiv ℝ (g x)) r where
  contDiffOn x := (hg.contDiffOn x).fderiv_of_isOpen isOpen_ball (by simp)
  continuousOn k := by
    refine ((continuousMultilinearCurryRightEquiv' ℝ k V U).continuous.comp_continuousOn
      (hg.continuousOn (k + 1))).congr fun z _ => ?_
    simp only [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
      LinearIsometryEquiv.apply_symm_apply]
  bounded k ρ hρ := by
    obtain ⟨C, hC⟩ := hg.bounded (k + 1) ρ hρ
    exact ⟨C, fun x v hv => norm_iteratedFDeriv_fderiv.le.trans (hC x v hv)⟩

/-- The maps are differentiable inside the ball. -/
theorem hasFDerivAt (x : α) {v : V} (hv : v ∈ ball (0 : V) r) :
    HasFDerivAt (g x) (_root_.fderiv ℝ (g x) v) v :=
  (((hg.contDiffOn x).contDiffAt (isOpen_ball.mem_nhds hv)).differentiableAt (by simp)).hasFDerivAt

/-- The family is bounded on smaller closed balls. -/
theorem exists_bound {ρ : ℝ} (hρ : ρ < r) :
    ∃ C, 0 ≤ C ∧ ∀ x, ∀ v ∈ closedBall (0 : V) ρ, ‖g x v‖ ≤ C := by
  obtain ⟨C, hC⟩ := hg.bounded 0 ρ hρ
  exact ⟨max C 0, le_max_right _ _, fun x v hv => le_trans
    ((norm_iteratedFDeriv_zero (f := g x)).ge.trans (hC x v hv)) (le_max_left _ _)⟩

/-- The family is uniformly continuous in the fibre on smaller closed balls, uniformly in the
base point. -/
theorem exists_modulus {ρ : ℝ} (hρ : ρ < r) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x, ∀ v ∈ closedBall (0 : V) ρ, ∀ w ∈ closedBall (0 : V) ρ, ‖w - v‖ < δ →
      ‖g x w - g x v‖ ≤ ε := by
  obtain ⟨C, hC0, hC⟩ := hg.fderiv.exists_bound hρ
  refine ⟨ε / (C + 1), div_pos hε (by linarith), fun x v hv w hw hvw => ?_⟩
  refine ((convex_closedBall (0 : V) ρ).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun z hz => (hg.hasFDerivAt x (closedBall_subset_ball hρ hz)).differentiableAt)
    (fun z hz => hC x z hz) hv hw).trans ?_
  calc C * ‖w - v‖ ≤ (C + 1) * (ε / (C + 1)) :=
        mul_le_mul (by linarith) hvw.le (norm_nonneg _) (by linarith)
    _ = ε := mul_div_cancel₀ _ (by linarith)

/-- The mean value inequality along an increment `h` that the derivative does not tell apart
from `h'`. -/
theorem norm_sub_le [FiniteDimensional ℝ V] {ρ : ℝ} (hρ : ρ < r) :
    ∃ C, 0 ≤ C ∧ ∀ x, ∀ v h h' : V, v ∈ closedBall 0 ρ → v + h ∈ closedBall 0 ρ →
      (∀ z ∈ ball (0 : V) r, _root_.fderiv ℝ (g x) z h = _root_.fderiv ℝ (g x) z h') →
        ‖g x (v + h) - g x v‖ ≤ C * ‖h'‖ := by
  obtain ⟨C, hC0, hC⟩ := hg.fderiv.exists_bound hρ
  refine ⟨C, hC0, fun x v h h' hv hvh heq => ?_⟩
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, v + t • h ∈ closedBall (0 : V) ρ := fun t ht => by
    refine convex_iff_add_mem.1 (convex_closedBall (0 : V) ρ) hv hvh (sub_nonneg.2 ht.2) ht.1
      (sub_add_cancel 1 t) |> fun hmem => ?_
    have e : (1 - t) • v + t • (v + h) = v + t • h := by module
    rwa [e] at hmem
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t : ℝ => g x (v + t • h))
      (_root_.fderiv ℝ (g x) (v + t • h) h) (Icc 0 1) t := fun t ht => by
    have := (hg.hasFDerivAt x (closedBall_subset_ball hρ (hseg t ht))).comp_hasDerivAt t
      (((hasDerivAt_id t).smul_const h).const_add v)
    simpa [Function.comp_def] using this.hasDerivWithinAt
  have hb := norm_image_sub_le_of_norm_deriv_le_segment_01' hd fun t ht => by
    rw [heq _ (closedBall_subset_ball hρ (hseg t (Ico_subset_Icc_self ht)))]
    exact ((_root_.fderiv ℝ (g x) _).le_opNorm h').trans (mul_le_mul_of_nonneg_right
      (hC x _ (hseg t (Ico_subset_Icc_self ht))) (norm_nonneg _))
  simpa using hb

/-- The first order Taylor remainder is uniformly small, along an increment that the derivative
does not tell apart from `h'`. -/
theorem norm_remainder_le [FiniteDimensional ℝ V] {ρ : ℝ} (hρ : ρ < r) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x, ∀ v h h' : V, v ∈ closedBall 0 ρ → v + h ∈ closedBall 0 ρ → ‖h‖ < δ →
      (∀ z ∈ ball (0 : V) r, _root_.fderiv ℝ (g x) z h = _root_.fderiv ℝ (g x) z h') →
        ‖g x (v + h) - g x v - _root_.fderiv ℝ (g x) v h'‖ ≤ ε * ‖h'‖ := by
  obtain ⟨δ, hδ, hmod⟩ := hg.fderiv.exists_modulus hρ hε
  refine ⟨δ, hδ, fun x v h h' hv hvh hh heq => ?_⟩
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, v + t • h ∈ closedBall (0 : V) ρ := fun t ht => by
    refine convex_iff_add_mem.1 (convex_closedBall (0 : V) ρ) hv hvh (sub_nonneg.2 ht.2) ht.1
      (sub_add_cancel 1 t) |> fun hmem => ?_
    have e : (1 - t) • v + t • (v + h) = v + t • h := by module
    rwa [e] at hmem
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt
      (fun t : ℝ => g x (v + t • h) - t • _root_.fderiv ℝ (g x) v h')
      (_root_.fderiv ℝ (g x) (v + t • h) h - _root_.fderiv ℝ (g x) v h') (Icc 0 1) t := by
    intro t ht
    have h1 := (hg.hasFDerivAt x (closedBall_subset_ball hρ (hseg t ht))).comp_hasDerivAt t
      (((hasDerivAt_id t).smul_const h).const_add v)
    have h2 := h1.sub ((hasDerivAt_id t).smul_const (_root_.fderiv ℝ (g x) v h'))
    simpa [Function.comp_def, Pi.sub_def] using h2.hasDerivWithinAt
  have hb := norm_image_sub_le_of_norm_deriv_le_segment_01' hd (C := ε * ‖h'‖) fun t ht => by
    have htm := hseg t (Ico_subset_Icc_self ht)
    rw [heq _ (closedBall_subset_ball hρ htm), ← sub_apply]
    refine (ContinuousLinearMap.le_opNorm _ h').trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    refine hmod x v hv _ htm ?_
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg h) ht.2.le).trans_lt hh
  simpa [sub_sub, add_comm] using hb

/-- Inside the ball the superposition is the pointwise composite. -/
theorem fibreMap_apply [FiniteDimensional ℝ V] {ξ : α →ᵇ V} (hξ : ‖ξ‖ < r) (x : α) :
    fibreMap g ξ x = g x (ξ x) := by
  obtain ⟨C, -, hC⟩ := hg.exists_bound hξ
  have hmem : ∀ x, ξ x ∈ closedBall (0 : V) ‖ξ‖ := fun x => by
    simpa using ξ.norm_coe_le_norm x
  have h : Continuous (fun x => g x (ξ x)) ∧ ∃ C, ∀ x, ‖g x (ξ x)‖ ≤ C :=
    ⟨hg.continuousOn_apply.comp_continuous (continuous_id.prodMk ξ.continuous)
      fun x => ⟨mem_univ _, closedBall_subset_ball hξ (hmem x)⟩, C, fun x => hC x _ (hmem x)⟩
  simp [fibreMap, dif_pos h]

/-- The superposition is continuous near zero. -/
theorem continuousOn_fibreMap [FiniteDimensional ℝ V] :
    ContinuousOn (fibreMap g) (ball (0 : α →ᵇ V) r) := by
  intro ξ hξ
  rw [mem_ball_zero_iff] at hξ
  refine (Metric.continuousAt_iff.2 fun ε hε => ?_).continuousWithinAt
  obtain ⟨δ, hδ, hmod⟩ := hg.exists_modulus (show (‖ξ‖ + r) / 2 < r by linarith) (half_pos hε)
  refine ⟨min δ ((r - ‖ξ‖) / 2), lt_min hδ (by linarith), fun {η} hη => ?_⟩
  rw [dist_eq_norm] at hη
  have h1 : ‖η‖ ≤ (‖ξ‖ + r) / 2 := by
    have := norm_le_norm_add_norm_sub' η ξ
    linarith [min_le_right δ ((r - ‖ξ‖) / 2)]
  refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (half_pos hε).le).2 fun x => ?_)
    (half_lt_self hε)
  rw [hg.fibreMap_apply (by linarith), hg.fibreMap_apply hξ, dist_eq_norm]
  refine hmod x _ ?_ _ ?_ ?_
  · simpa using (ξ.norm_coe_le_norm x).trans (by linarith)
  · simpa using (η.norm_coe_le_norm x).trans h1
  · exact ((η - ξ).norm_coe_le_norm x).trans_lt (hη.trans_le (min_le_left _ _))

/-- The derivative of the superposition is pointwise application of that of the family. -/
theorem hasFDerivAt_fibreMap [FiniteDimensional ℝ V] {ξ : α →ᵇ V} (hξ : ‖ξ‖ < r) :
    HasFDerivAt (fibreMap g) (fibreApply (fibreMap (fun x => _root_.fderiv ℝ (g x)) ξ)) ξ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hrem⟩ := hg.norm_remainder_le (show (‖ξ‖ + r) / 2 < r by linarith) hε
  filter_upwards [ball_mem_nhds (0 : α →ᵇ V) (lt_min hδ (show 0 < (r - ‖ξ‖) / 2 by linarith))]
    with h hh
  rw [mem_ball_zero_iff] at hh
  have hsum : ‖ξ + h‖ ≤ (‖ξ‖ + r) / 2 := (norm_add_le _ _).trans
    (by linarith [min_le_right δ ((r - ‖ξ‖) / 2)])
  refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun x => ?_
  simp only [BoundedContinuousFunction.sub_apply, fibreApply_apply]
  rw [hg.fibreMap_apply (by linarith), hg.fibreMap_apply hξ, hg.fderiv.fibreMap_apply hξ,
    BoundedContinuousFunction.add_apply]
  refine (hrem x _ _ _ ?_ ?_ ?_ fun z _ => rfl).trans
    (mul_le_mul_of_nonneg_left (h.norm_coe_le_norm x) hε.le)
  · simpa using (ξ.norm_coe_le_norm x).trans (by linarith)
  · simpa using ((ξ + h).norm_coe_le_norm x).trans hsum
  · exact (h.norm_coe_le_norm x).trans_lt (hh.trans_le (min_le_left _ _))

end IsSmoothFibreFamily

/-- The superposition of a family has every finite order of differentiability. -/
theorem contDiffOn_fibreMap_nat [FiniteDimensional ℝ V] {r : ℝ} (n : ℕ) :
    ∀ {U : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U] {g : α → V → U},
      IsSmoothFibreFamily g r → ContDiffOn ℝ n (fibreMap g) (ball (0 : α →ᵇ V) r) := by
  induction n with
  | zero =>
    intro U _ _ g hg
    exact contDiffOn_zero.2 hg.continuousOn_fibreMap
  | succ n ih =>
    intro U _ _ g hg
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by norm_cast,
      contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    have hd : ∀ ξ ∈ ball (0 : α →ᵇ V) r, HasFDerivAt (fibreMap g) _ ξ :=
      fun ξ hξ => hg.hasFDerivAt_fibreMap (mem_ball_zero_iff.1 hξ)
    refine ⟨fun ξ hξ => (hd ξ hξ).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact ((fibreApply (α := α) (V := V) (U := U)).contDiff.comp_contDiffOn (ih hg.fderiv)).congr
      fun ξ hξ => by rw [(hd ξ hξ).fderiv]; rfl

/-- The superposition of a family is smooth near zero. -/
theorem contDiffOn_fibreMap [FiniteDimensional ℝ V] {g : α → V → U} {r : ℝ}
    (hg : IsSmoothFibreFamily g r) : ContDiffOn ℝ ∞ (fibreMap g) (ball (0 : α →ᵇ V) r) :=
  contDiffOn_infty.2 fun n => contDiffOn_fibreMap_nat n hg

section Lp

variable [MeasurableSpace α] [OpensMeasurableSpace α] [SecondCountableTopology α]
  {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

omit [NormedSpace ℝ U] [Fact (1 ≤ p)] in
/-- A bounded continuous map is essentially bounded. -/
theorem memLp_top_of_boundedContinuous (f : α →ᵇ U) : MemLp f ∞ μ :=
  memLp_top_of_bound f.continuous.aestronglyMeasurable ‖f‖
    (Eventually.of_forall f.norm_coe_le_norm)

variable (μ) in
/-- Bounded continuous maps as essentially bounded ones. -/
def toLpTop : (α →ᵇ U) →L[ℝ] Lp U ∞ μ :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_top_of_boundedContinuous f).toLp _
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => by simp)
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => by simp) }
    1 fun f => by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, eLpNorm_exponent_top]
      exact ENNReal.toReal_le_of_le_ofReal (norm_nonneg f)
        (eLpNormEssSup_le_of_ae_bound (Eventually.of_forall f.norm_coe_le_norm))

variable (μ p) in
/-- Multiplication of `L^p` maps by bounded continuous families of linear maps. -/
def fibreMul : (α →ᵇ V →L[ℝ] U) →L[ℝ] Lp V p μ →L[ℝ] Lp U p μ :=
  ((ContinuousLinearMap.id ℝ (V →L[ℝ] U)).holderL μ ∞ p p).comp (toLpTop μ)

/-- Multiplication is pointwise application almost everywhere. -/
theorem coeFn_fibreMul (M : α →ᵇ V →L[ℝ] U) (f : Lp V p μ) :
    fibreMul μ p M f =ᵐ[μ] fun x => M x (f x) := by
  refine ((ContinuousLinearMap.id ℝ (V →L[ℝ] U)).coeFn_holder (r := p) (toLpTop μ M) f).trans ?_
  filter_upwards [show toLpTop μ M =ᵐ[μ] M from MemLp.coeFn_toLp (memLp_top_of_boundedContinuous M)]
    with x hx
  simp [hx]

variable (μ p) in
/-- The superposition composed with `j`, as an element of `L^p`, zero where it is none. -/
def fibreLp (g : α → V → U) (j : W →L[ℝ] α →ᵇ V) (ξ : W) : Lp U p μ :=
  open Classical in
  if h : MemLp (fun x => fibreMap g (j ξ) x) p μ then h.toLp _ else 0

variable [FiniteDimensional ℝ V] {g : α → V → U} {r : ℝ} {j : W →L[ℝ] α →ᵇ V}
  {ℓ : W →L[ℝ] Lp V p μ}

/-- One value in `L^p` puts all values near zero in `L^p`. -/
theorem IsSmoothFibreFamily.memLp_fibreMap (hg : IsSmoothFibreFamily g r)
    (hcompat : ∀ h : W, ∀ᵐ x ∂μ, ∀ v ∈ ball (0 : V) r,
      _root_.fderiv ℝ (g x) v (j h x) = _root_.fderiv ℝ (g x) v (ℓ h x))
    {ξ₀ : W} (hξ₀ : ‖j ξ₀‖ < r) (h₀ : MemLp (fun x => g x (j ξ₀ x)) p μ) {ξ : W}
    (hξ : ‖j ξ‖ < r) : MemLp (fun x => fibreMap g (j ξ) x) p μ := by
  obtain ⟨C, -, hC⟩ := hg.norm_sub_le (max_lt hξ₀ hξ)
  have hdiff : MemLp (fun x => fibreMap g (j ξ) x - g x (j ξ₀ x)) p μ := by
    refine (Lp.memLp (ℓ (ξ - ξ₀))).of_le_mul (c := C)
      ((fibreMap g (j ξ)).continuous.aestronglyMeasurable.sub h₀.1) ?_
    filter_upwards [hcompat (ξ - ξ₀)] with x hx
    have e : j ξ₀ x + j (ξ - ξ₀) x = j ξ x := by simp
    rw [hg.fibreMap_apply hξ, ← e]
    refine hC x _ _ _ ?_ ?_ hx
    · simpa using ((j ξ₀).norm_coe_le_norm x).trans (le_max_left _ _)
    · rw [e]
      simpa using ((j ξ).norm_coe_le_norm x).trans (le_max_right _ _)
  simpa using (h₀.add hdiff).ae_eq (Eventually.of_forall fun x => by simp)

/-- The derivative of the superposition into `L^p`. -/
theorem IsSmoothFibreFamily.hasFDerivAt_fibreLp (hg : IsSmoothFibreFamily g r)
    (hcompat : ∀ h : W, ∀ᵐ x ∂μ, ∀ v ∈ ball (0 : V) r,
      _root_.fderiv ℝ (g x) v (j h x) = _root_.fderiv ℝ (g x) v (ℓ h x))
    {ξ₀ : W} (hξ₀ : ‖j ξ₀‖ < r) (h₀ : MemLp (fun x => g x (j ξ₀ x)) p μ) {ξ : W}
    (hξ : ‖j ξ‖ < r) :
    HasFDerivAt (fibreLp μ p g j)
      ((fibreMul μ p (fibreMap (fun x => _root_.fderiv ℝ (g x)) (j ξ))).comp ℓ) ξ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hrem⟩ := hg.norm_remainder_le (show (‖j ξ‖ + r) / 2 < r by linarith)
    (div_pos hε (show (0 : ℝ) < ‖ℓ‖ + 1 by positivity))
  have ht : Tendsto (fun h : W => ‖j h‖) (𝓝 0) (𝓝 0) := by
    simpa using (j.continuous.norm.tendsto (0 : W))
  filter_upwards [ht.eventually (Iio_mem_nhds (lt_min hδ (show 0 < (r - ‖j ξ‖) / 2 by linarith)))]
    with h hh
  have hle := min_le_right δ ((r - ‖j ξ‖) / 2)
  have hsum : ‖j (ξ + h)‖ ≤ (‖j ξ‖ + r) / 2 := by
    rw [map_add]
    exact (norm_add_le _ _).trans (by linarith)
  have hm₁ := hg.memLp_fibreMap hcompat hξ₀ h₀ hξ
  have hm₂ := hg.memLp_fibreMap hcompat hξ₀ h₀ (show ‖j (ξ + h)‖ < r by linarith)
  set L := fibreMul μ p (fibreMap (fun x => _root_.fderiv ℝ (g x)) (j ξ)) (ℓ h) with hL
  have hbound : ‖fibreLp μ p g j (ξ + h) - fibreLp μ p g j ξ - L‖ ≤
      ε / (‖ℓ‖ + 1) * ‖ℓ h‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    rw [fibreLp, dif_pos hm₂, fibreLp, dif_pos hm₁]
    filter_upwards [Lp.coeFn_sub (hm₂.toLp _ - hm₁.toLp _) L, Lp.coeFn_sub (hm₂.toLp _)
      (hm₁.toLp _), hm₂.coeFn_toLp, hm₁.coeFn_toLp,
      (hL ▸ coeFn_fibreMul _ (ℓ h) : L =ᵐ[μ] _), hcompat h] with x e₁ e₂ e₃ e₄ e₅ hx
    rw [e₁, Pi.sub_apply, e₂, Pi.sub_apply, e₃, e₄, e₅, hg.fibreMap_apply (by linarith),
      hg.fibreMap_apply hξ, hg.fderiv.fibreMap_apply hξ, map_add,
      BoundedContinuousFunction.add_apply]
    refine hrem x _ _ _ ?_ ?_ ?_ hx
    · simpa using ((j ξ).norm_coe_le_norm x).trans (show ‖j ξ‖ ≤ (‖j ξ‖ + r) / 2 by linarith)
    · simpa using ((j (ξ + h)).norm_coe_le_norm x).trans hsum
    · exact ((j h).norm_coe_le_norm x).trans_lt (hh.trans_le (min_le_left _ _))
  refine hbound.trans ?_
  calc ε / (‖ℓ‖ + 1) * ‖ℓ h‖ ≤ ε / (‖ℓ‖ + 1) * ((‖ℓ‖ + 1) * ‖h‖) := by
        gcongr
        exact (ℓ.le_opNorm h).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg h))
    _ = ε * ‖h‖ := by field_simp

set_option maxSynthPendingDepth 3 in
/-- The superposition is smooth into `L^p`. -/
theorem contDiffOn_fibreLp (hg : IsSmoothFibreFamily g r)
    (hcompat : ∀ h : W, ∀ᵐ x ∂μ, ∀ v ∈ ball (0 : V) r,
      _root_.fderiv ℝ (g x) v (j h x) = _root_.fderiv ℝ (g x) v (ℓ h x))
    {ξ₀ : W} (hξ₀ : ‖j ξ₀‖ < r) (h₀ : MemLp (fun x => g x (j ξ₀ x)) p μ) :
    ContDiffOn ℝ ∞ (fibreLp μ p g j) (j ⁻¹' ball 0 r) := by
  have ho : IsOpen (j ⁻¹' ball (0 : α →ᵇ V) r) := isOpen_ball.preimage j.continuous
  have hd : ∀ ξ ∈ j ⁻¹' ball (0 : α →ᵇ V) r, HasFDerivAt (fibreLp μ p g j) _ ξ :=
    fun ξ hξ => hg.hasFDerivAt_fibreLp hcompat hξ₀ h₀ (mem_ball_zero_iff.1 hξ)
  rw [contDiffOn_infty_iff_fderiv_of_isOpen ho]
  refine ⟨fun ξ hξ => (hd ξ hξ).differentiableAt.differentiableWithinAt, ?_⟩
  have h₂ : ContDiffOn ℝ ∞ (fun ξ => fibreMul μ p (fibreMap (fun x => _root_.fderiv ℝ (g x)) (j ξ)))
      (j ⁻¹' ball (0 : α →ᵇ V) r) :=
    ((ContinuousLinearMap.contDiff (fibreMul (V := V) (U := U) μ p)).comp_contDiffOn
      ((contDiffOn_fibreMap hg.fderiv).comp j.contDiff.contDiffOn (mapsTo_preimage j (ball 0 r))))
  exact (h₂.clm_comp contDiffOn_const).congr fun ξ hξ => (hd ξ hξ).fderiv

end Lp

section Quasilinear

variable [MeasurableSpace α] [OpensMeasurableSpace α] [SecondCountableTopology α]
  {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)] [FiniteDimensional ℝ V]
  {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

variable (μ p) in
/-- The map `ξ ↦ dₛξ + a(·, j ξ) dₜξ + b(·, j ξ)` to `L^p`. -/
def quasilinear (a : α → V → E →L[ℝ] F) (b : α → V → F) (j : W →L[ℝ] α →ᵇ V)
    (ds : W →L[ℝ] Lp F p μ) (dt : W →L[ℝ] Lp E p μ) (ξ : W) : Lp F p μ :=
  ds ξ + fibreMul μ p (fibreMap a (j ξ)) (dt ξ) + fibreLp μ p b j ξ

variable {a : α → V → E →L[ℝ] F} {b : α → V → F} {r : ℝ} {j : W →L[ℝ] α →ᵇ V}
  {ℓ : W →L[ℝ] Lp V p μ} {ds : W →L[ℝ] Lp F p μ} {dt : W →L[ℝ] Lp E p μ}

set_option maxSynthPendingDepth 3 in
/-- A quasilinear map with smooth coefficient families is smooth. -/
theorem contDiffOn_quasilinear (ha : IsSmoothFibreFamily a r) (hb : IsSmoothFibreFamily b r)
    (hcompat : ∀ h : W, ∀ᵐ x ∂μ, ∀ v ∈ ball (0 : V) r,
      fderiv ℝ (b x) v (j h x) = fderiv ℝ (b x) v (ℓ h x))
    {ξ₀ : W} (hξ₀ : ‖j ξ₀‖ < r) (h₀ : MemLp (fun x => b x (j ξ₀ x)) p μ) :
    ContDiffOn ℝ ∞ (quasilinear μ p a b j ds dt) (j ⁻¹' ball 0 r) :=
  have hA : ContDiffOn ℝ ∞ (fun ξ => fibreMul μ p (fibreMap a (j ξ))) (j ⁻¹' ball 0 r) :=
    ((ContinuousLinearMap.contDiff (fibreMul (V := E) (U := F) μ p)).comp_contDiffOn
      ((contDiffOn_fibreMap ha).comp j.contDiff.contDiffOn (mapsTo_preimage j (ball 0 r))))
  (ds.contDiff.contDiffOn.add (hA.clm_apply dt.contDiff.contDiffOn)).add
    (contDiffOn_fibreLp hb hcompat hξ₀ h₀)

/-- The value of the quasilinear map, almost everywhere. -/
theorem coeFn_quasilinear (ha : IsSmoothFibreFamily a r) (hb : IsSmoothFibreFamily b r)
    (hcompat : ∀ h : W, ∀ᵐ x ∂μ, ∀ v ∈ ball (0 : V) r,
      fderiv ℝ (b x) v (j h x) = fderiv ℝ (b x) v (ℓ h x))
    {ξ₀ : W} (hξ₀ : ‖j ξ₀‖ < r) (h₀ : MemLp (fun x => b x (j ξ₀ x)) p μ) {ξ : W}
    (hξ : ‖j ξ‖ < r) :
    quasilinear μ p a b j ds dt ξ =ᵐ[μ]
      fun x => ds ξ x + a x (j ξ x) (dt ξ x) + b x (j ξ x) := by
  have hm := hb.memLp_fibreMap hcompat hξ₀ h₀ hξ
  rw [quasilinear, fibreLp, dif_pos hm]
  filter_upwards [Lp.coeFn_add (ds ξ + fibreMul μ p (fibreMap a (j ξ)) (dt ξ)) (hm.toLp _),
    Lp.coeFn_add (ds ξ) (fibreMul μ p (fibreMap a (j ξ)) (dt ξ)), hm.coeFn_toLp,
    coeFn_fibreMul (fibreMap a (j ξ)) (dt ξ)] with x e₁ e₂ e₃ e₄
  rw [e₁, Pi.add_apply, e₂, Pi.add_apply, e₃, e₄, ha.fibreMap_apply hξ, hb.fibreMap_apply hξ]

/-- The derivative of the quasilinear map, almost everywhere. -/
theorem coeFn_fderiv_quasilinear (ha : IsSmoothFibreFamily a r) (hb : IsSmoothFibreFamily b r)
    (hcompat : ∀ h : W, ∀ᵐ x ∂μ, ∀ v ∈ ball (0 : V) r,
      fderiv ℝ (b x) v (j h x) = fderiv ℝ (b x) v (ℓ h x))
    {ξ₀ : W} (hξ₀ : ‖j ξ₀‖ < r) (h₀ : MemLp (fun x => b x (j ξ₀ x)) p μ) {ξ : W}
    (hξ : ‖j ξ‖ < r) (h : W) :
    fderiv ℝ (quasilinear μ p a b j ds dt) ξ h =ᵐ[μ] fun x => ds h x + a x (j ξ x) (dt h x) +
      fderiv ℝ (a x) (j ξ x) (j h x) (dt ξ x) + fderiv ℝ (b x) (j ξ x) (ℓ h x) := by
  have h₁ := ((fibreMul μ p).hasFDerivAt.comp ξ ((ha.hasFDerivAt_fibreMap hξ).comp ξ
    j.hasFDerivAt)).clm_apply dt.hasFDerivAt
  have h₂ := (ds.hasFDerivAt.add h₁).add (hb.hasFDerivAt_fibreLp hcompat hξ₀ h₀ hξ)
  rw [(show HasFDerivAt (quasilinear μ p a b j ds dt) _ ξ from h₂).fderiv]
  simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.flip_apply]
  set A := fibreMul μ p (fibreMap a (j ξ)) (dt h)
  set B := fibreMul μ p (fibreApply (fibreMap (fun x => fderiv ℝ (a x)) (j ξ)) (j h)) (dt ξ)
  set C := fibreMul μ p (fibreMap (fun x => fderiv ℝ (b x)) (j ξ)) (ℓ h)
  filter_upwards [Lp.coeFn_add (ds h + (A + B)) C, Lp.coeFn_add (ds h) (A + B),
    Lp.coeFn_add A B,
    (coeFn_fibreMul (fibreMap a (j ξ)) (dt h) : A =ᵐ[μ] _),
    (coeFn_fibreMul (fibreApply (fibreMap (fun x => fderiv ℝ (a x)) (j ξ)) (j h)) (dt ξ) :
      B =ᵐ[μ] _),
    (coeFn_fibreMul (fibreMap (fun x => fderiv ℝ (b x)) (j ξ)) (ℓ h) : C =ᵐ[μ] _)]
    with x e₁ e₂ e₃ e₄ e₅ e₆
  rw [e₁, Pi.add_apply, e₂, Pi.add_apply, e₃, Pi.add_apply, e₄, e₅, e₆, ha.fibreMap_apply hξ,
    fibreApply_apply, ha.fderiv.fibreMap_apply hξ, hb.fderiv.fibreMap_apply hξ]
  abel

end Quasilinear

/-- A function of `(q, v)` that is smooth on `S` times a ball gives, pulled back by a map `κ`
into `S` with compactly many values, a family. -/
theorem isSmoothFibreFamily_of_contDiffOn [FiniteDimensional ℝ V] {Q : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {S : Set Q} (hS : UniqueDiffOn ℝ S) {f : Q → V → U} {r : ℝ}
    (hf : ContDiffOn ℝ ∞ (fun z : Q × V => f z.1 z.2) (S ×ˢ ball 0 r)) {κ : α → Q}
    (hκ : Continuous κ) (hκS : ∀ x, κ x ∈ S) {K : Set α} (hK : IsCompact K)
    (hstat : ∀ x, ∃ y ∈ K, κ x = κ y) :
    IsSmoothFibreFamily (fun x => f (κ x)) r := by
  refine .of_static (fun x => ?_) (fun k => ?_) ⟨K, hK, fun x => ?_⟩
  · exact hf.comp (contDiff_prodMk_right (κ x)).contDiffOn fun v hv => ⟨hκS x, hv⟩
  · have hball : UniqueDiffOn ℝ (ball (0 : V) r) := isOpen_ball.uniqueDiffOn
    have hc : ContinuousOn (fun z : α × V =>
        (iteratedFDerivWithin ℝ k (fun z : Q × V => f z.1 z.2) (S ×ˢ ball 0 r)
          (κ z.1, z.2)).compContinuousLinearMap fun _ => ContinuousLinearMap.inr ℝ Q V)
        (univ ×ˢ ball 0 r) :=
      (ContinuousMultilinearMap.compContinuousLinearMapL
        fun _ : Fin k => ContinuousLinearMap.inr ℝ Q V).continuous.comp_continuousOn
        ((hf.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) (hS.prod hball)).comp
          ((hκ.comp continuous_fst).prodMk continuous_snd).continuousOn
          fun z hz => ⟨hκS z.1, hz.2⟩)
    refine hc.congr fun z hz => ?_
    rw [← iteratedFDerivWithin_of_isOpen k isOpen_ball hz.2]
    exact iteratedFDerivWithin_section hS hball hf k (hκS z.1) hz.2
  · obtain ⟨y, hy, h⟩ := hstat x
    exact ⟨y, hy, by simp only [h]⟩

end FloerAnalysis
