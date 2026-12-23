import Canon.Bordism.Higher.Submanifold
import Canon.Lemmas.Bordism.Higher.MulAbsGraph
import Canon.Lemmas.Bordism.Higher.Parametrization
import Canon.Lemmas.Bordism.Higher.Tangent
import Canon.Lemmas.Checks.HigherBord.Submersion
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.FurtherNotions.SingularManifold.SubmanifoldCharts
import Mathlib.Analysis.Calculus.TangentCone.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Canon.Lemmas.Bordism.Higher.Calculus
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor

/-!
# Tests for submanifolds given by local equations

The unit circle is a submanifold of the plane of dimension one, a point has dimension zero and
the whole space has full dimension; the union of the two coordinate axes of the plane is not a
submanifold, a point is not a curve, and the graph of `x ↦ x ^ k |x|` with `k ≥ 1`, a curve that
is differentiable `k` times but not `k + 1` times, is not a smooth submanifold.  The dimension of a
non-empty submanifold is determined, and its tangent cone at each point is a linear subspace of
that dimension.

For submersions: the first coordinate is submersive on the unit circle onto the line at its top
point and not at its right-hand point, and in general exactly at the points where the tangent
line is not vertical; it is not submersive onto zero at the top, and no map is submersive at the
centre, which is off the circle; the condition does not depend on the local equation, as it can
be read off from the tangent cone, the target is determined, and it is local; on the whole space
the target is the range, on a level set of an onto linear map the image of the kernel, and on a
point it is zero.

The submanifolds are the images of the smooth embeddings of Mathlib, and on the image of an
embedding the submersions onto the whole target are those of Mathlib.
-/

namespace HigherBord

namespace SubmanifoldSanity

open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Submanifolds -/

/-- The equation of the unit circle is a local equation of the circle at each of its points. -/
theorem isLocalEquation_circle {x : Fin 2 → ℝ} (hx : x 0 ^ 2 + x 1 ^ 2 = 1) :
    IsLocalEquation {x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 = 1} x circleEquation := by
  refine ⟨contDiff_circleEquation, surjective_fderiv_circleEquation hx, Set.univ, isOpen_univ,
    trivial, ?_⟩
  ext y
  simp [circleEquation_eq_zero_iff]

/-- The unit circle is a submanifold of the plane of dimension one. -/
theorem isSubmanifold_circle : IsSubmanifold 1 {x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 = 1} :=
  fun _ hx => ⟨1, circleEquation, by simp, isLocalEquation_circle hx⟩

/-- The whole space is a submanifold of full dimension. -/
theorem isSubmanifold_univ : IsSubmanifold (Module.finrank ℝ E) (Set.univ : Set E) := by
  intro x _
  refine ⟨0, fun _ => 0, by simp, contDiff_const, fun y => ⟨0, Subsingleton.elim _ _⟩, Set.univ,
    isOpen_univ, trivial, ?_⟩
  ext y
  simp

/-- The empty set is a submanifold of every dimension. -/
theorem isSubmanifold_empty (d : ℕ) : IsSubmanifold d (∅ : Set E) :=
  fun _ hx => absurd hx (Set.notMem_empty _)

/-- A point of `ℝ^m` is a submanifold of dimension zero. -/
theorem isSubmanifold_singleton (m : ℕ) (a : Fin m → ℝ) : IsSubmanifold 0 {a} := by
  intro x _
  refine ⟨m, fun y => y - a, by simp, ?_⟩
  refine isLocalEquation_affine (ContinuousLinearMap.id ℝ (Fin m → ℝ)) a
    Function.surjective_id isOpen_univ trivial ?_
  ext y
  simp

/-- A level set of an onto linear map to `ℝ^c` is a submanifold of codimension `c`. -/
theorem isSubmanifold_level {c d : ℕ} (L : E →L[ℝ] (Fin c → ℝ)) (hL : Function.Surjective L)
    (b : Fin c → ℝ) (hc : c + d = Module.finrank ℝ E) : IsSubmanifold d {e | L e = b} :=
  fun _ _ => ⟨c, fun e => L e - b, hc, isLocalEquation_affine L b hL isOpen_univ trivial rfl⟩

/-- The graph of any smooth map from `ℝ^m` to `ℝ^c`, analytic or not, is a submanifold of
dimension `m`. -/
theorem isSubmanifold_graph {m c : ℕ} {f : (Fin m → ℝ) → Fin c → ℝ} (hf : ContDiff ℝ ∞ f) :
    IsSubmanifold m {p : (Fin m → ℝ) × (Fin c → ℝ) | p.2 = f p.1} := by
  intro x _
  refine ⟨c, fun p => p.2 - f p.1, by simp [add_comm],
    contDiff_snd.sub (hf.comp contDiff_fst), ?_, Set.univ, isOpen_univ, trivial, ?_⟩
  · have hd : HasFDerivAt (fun p : (Fin m → ℝ) × (Fin c → ℝ) => p.2 - f p.1)
        (ContinuousLinearMap.snd ℝ (Fin m → ℝ) (Fin c → ℝ) -
          (fderiv ℝ f x.1).comp (ContinuousLinearMap.fst ℝ (Fin m → ℝ) (Fin c → ℝ))) x :=
      hasFDerivAt_snd.sub
        ((hf.differentiable (by simp) x.1).hasFDerivAt.comp x hasFDerivAt_fst)
    rw [hd.fderiv]
    exact fun w => ⟨(0, w), by simp⟩
  · ext p
    simp [sub_eq_zero]

/-- The graph of `x ↦ exp (-1 / x)` for `x > 0`, continued by zero, a smooth curve with no
analytic equation at the origin, is a submanifold of dimension one. -/
theorem isSubmanifold_graph_expNegInvGlue :
    IsSubmanifold 1 {p : (Fin 1 → ℝ) × (Fin 1 → ℝ) | p.2 = fun _ => expNegInvGlue (p.1 0)} :=
  isSubmanifold_graph (contDiff_pi.2 fun _ => expNegInvGlue.contDiff.comp (contDiff_apply ℝ ℝ 0))

/-- An open part of a submanifold is a submanifold of the same dimension. -/
theorem isSubmanifold_inter_isOpen {d : ℕ} {M U : Set E} (h : IsSubmanifold d M)
    (hU : IsOpen U) : IsSubmanifold d (M ∩ U) := by
  intro x hx
  obtain ⟨c, F, hc, hF⟩ := h x hx.1
  exact ⟨c, F, hc, hF.inter_open hU hx.2⟩

/-- The dimension of a non-empty submanifold is determined. -/
theorem isSubmanifold_dim_unique [FiniteDimensional ℝ E] {d d' : ℕ} {M : Set E}
    (h : IsSubmanifold d M) (h' : IsSubmanifold d' M) (hM : M.Nonempty) : d = d' := by
  obtain ⟨x, hx⟩ := hM
  obtain ⟨c, F, hc, hF⟩ := h x hx
  obtain ⟨c', F', hc', hF'⟩ := h' x hx
  have := hF.card_eq hF' hx
  omega

/-- A point of the plane is not a submanifold of dimension one. -/
theorem not_isSubmanifold_one_singleton : ¬ IsSubmanifold 1 {(0 : Fin 2 → ℝ)} := fun h =>
  absurd (isSubmanifold_dim_unique h (isSubmanifold_singleton 2 0) (Set.singleton_nonempty _))
    one_ne_zero

/-- The union of the two coordinate axes of the plane is not a submanifold of dimension one:
at the origin it contains two independent lines. -/
theorem not_isSubmanifold_cross : ¬ IsSubmanifold 1 {x : Fin 2 → ℝ | x 0 * x 1 = 0} := by
  intro h
  obtain ⟨c, F, hc, hF⟩ := h 0 (by simp)
  have hkill : ∀ v : Fin 2 → ℝ, v 0 * v 1 = 0 → fderiv ℝ F 0 v = 0 := by
    intro v hv
    refine hF.fderiv_velocity_eq_zero (γ := fun s : ℝ => (0 : Fin 2 → ℝ) + s • v)
      (hasDerivAt_line 0 v) (by simp) (Filter.Eventually.of_forall fun s => ?_)
    simp only [Set.mem_ofPred_eq, zero_add, Pi.smul_apply, smul_eq_mul]
    linear_combination s ^ 2 * hv
  have hzero : ∀ v : Fin 2 → ℝ, fderiv ℝ F 0 v = 0 := by
    intro v
    have hv : v = ![v 0, 0] + ![0, v 1] := by
      ext i
      fin_cases i <;> simp
    rw [hv, map_add, hkill ![v 0, 0] (by simp), hkill ![0, v 1] (by simp), add_zero]
  have hc1 : 0 < c := by
    simp only [Module.finrank_fin_fun] at hc
    omega
  obtain ⟨v, hv⟩ := hF.2.1 fun _ => 1
  have := congrFun ((hzero v).symm.trans hv) ⟨0, hc1⟩
  simp at this

open Filter Asymptotics in
/-- A smooth function that vanishes on the right of `0` is smaller than every power at `0`. -/
private theorem isLittleO_pow_of_eq_zero {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (h : ∀ᶠ t in 𝓝[>] 0, f t = 0) (n : ℕ) : f =o[𝓝 0] fun t => t ^ n := by
  have h0 (m : ℕ) : iteratedDeriv m f 0 = 0 := by
    have hc : Continuous (iteratedDeriv m f) :=
      hf.continuous_iteratedDeriv m (by exact_mod_cast le_top)
    refine tendsto_nhds_unique (hc.continuousWithinAt (s := Set.Ioi 0)).tendsto
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_eventually_nhdsWithin.2 h, self_mem_nhdsWithin] with t ht ht0
    rw [nhdsWithin_eq_nhds.2 (Ioi_mem_nhds ht0)] at ht
    rw [EventuallyEq.iteratedDeriv_eq m (g := fun _ => 0) ht]
    simp
  have := taylor_isLittleO_univ (x₀ := 0) (n := n) (hf.of_le (by exact_mod_cast le_top))
  simpa [taylor_within_apply, iteratedDerivWithin_univ, h0] using this

open Filter Asymptotics in
/-- For `k ≥ 1` the graph of `x ↦ x ^ k |x|` is not a smooth submanifold of the plane, although it
is cut out by the `k` times continuously differentiable equation `y = x ^ k |x|`, whose derivative
is everywhere onto: a smooth function vanishing on the graph is smaller than every power of `t`
along both curves `t ↦ (t, ± t ^ (k + 1))`, so that its derivative at the origin is zero. -/
theorem not_isSubmanifold_graph_pow_mul_abs {k : ℕ} (hk : k ≠ 0) :
    ¬ IsSubmanifold 1 {p : ℝ × ℝ | p.2 = p.1 ^ k * |p.1|} := by
  intro h
  obtain ⟨c, F, hc, hF, hs, U, hU, h0, hMU⟩ := h (0 : ℝ × ℝ) (by simp)
  have hc1 : c = 1 := by
    have : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
    omega
  subst hc1
  let f (p : ℝ × ℝ) : ℝ := F p 0
  have hf : ContDiff ℝ ∞ f := contDiff_pi.1 hF 0
  have hD := hf.contDiffAt.hasStrictFDerivAt (x := 0) (by simp)
  have hzero (p : ℝ × ℝ) (hp : p.2 = p.1 ^ k * |p.1|) (hpU : p ∈ U) : f p = 0 :=
    congrFun ((Set.ext_iff.1 hMU p).1 ⟨hp, hpU⟩).1 0
  have harc (a : ℝ) {l : Filter ℝ} (hl : l ≤ 𝓝 0) :
      Tendsto (fun t : ℝ => (t, a * t ^ (k + 1))) l (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left hl
  have hpos (n : ℕ) : (fun t => f (t, 1 * t ^ (k + 1))) =o[𝓝 0] fun t => t ^ n := by
    refine isLittleO_pow_of_eq_zero (hf.comp (by fun_prop)) ?_ n
    filter_upwards [harc 1 nhdsWithin_le_nhds (hU.mem_nhds h0), self_mem_nhdsWithin] with t htU ht
    exact hzero _ (by simp [abs_of_pos (Set.mem_Ioi.1 ht), pow_succ]) htU
  have h1 : fderiv ℝ f 0 (1, 0) = 0 := by
    have hd : HasDerivAt (fun t : ℝ => (t, 1 * t ^ (k + 1))) ((1 : ℝ), (0 : ℝ)) 0 :=
      HasDerivAt.congr_deriv (HasDerivAt.prodMk (hasDerivAt_id 0)
        ((hasDerivAt_pow (k + 1) 0).const_mul 1)) (by simp [hk])
    have hd' : HasFDerivAt f (fderiv ℝ f 0) ((0 : ℝ), 1 * (0 : ℝ) ^ (k + 1)) := by
      rw [show ((0 : ℝ), 1 * (0 : ℝ) ^ (k + 1)) = 0 by simp [Prod.ext_iff]]
      exact hD.hasFDerivAt
    refine (hd'.comp_hasDerivAt 0 hd).unique ?_
    rw [hasDerivAt_iff_isLittleO]
    simpa [Function.comp_def, Prod.mk_zero_zero, hzero 0 (by simp) h0] using hpos 1
  have h2 : fderiv ℝ f 0 (0, 2) = 0 := by
    have h3 := hD.isLittleO.comp_tendsto
      ((harc 1 (nhdsWithin_le_nhds (s := Set.Iio 0))).prodMk_nhds (harc (-1) nhdsWithin_le_nhds))
    have h4 (t : ℝ) : ((t, 1 * t ^ (k + 1)) - (t, -1 * t ^ (k + 1)) : ℝ × ℝ) =
        t ^ (k + 1) • ((0 : ℝ), (2 : ℝ)) := by
      simp [Prod.ext_iff]
      ring
    simp only [Function.comp_def, h4, map_smul] at h3
    have h5 := ((hpos (k + 1)).mono nhdsWithin_le_nhds).sub (h3.trans_isBigO
      (.of_bound 2 (.of_forall fun t => by simp [Prod.norm_def, mul_comm])))
    by_contra h6
    refine isLittleO_irrefl (l := 𝓝[<] (0 : ℝ)) (f'' := fun t : ℝ => t ^ (k + 1)) ?_
      ((isLittleO_const_mul_left_iff h6).1 (h5.congr' ?_ .rfl))
    · exact Eventually.frequently (f := 𝓝[<] 0)
        (eventually_mem_nhdsWithin.mono fun t ht => pow_ne_zero _ (ne_of_lt ht))
    · filter_upwards [harc (-1) nhdsWithin_le_nhds (hU.mem_nhds h0), self_mem_nhdsWithin]
        with t htU ht
      rw [hzero _ (by simp [abs_of_neg (Set.mem_Iio.1 ht), pow_succ]) htU, smul_eq_mul]
      ring
  obtain ⟨v, hv⟩ := hs fun _ => 1
  have hv' : fderiv ℝ f 0 v = 1 := by
    rw [← congrFun hv 0, fderiv_apply (hF.differentiable (by simp) _)]
    rfl
  have : v = v.1 • ((1 : ℝ), (0 : ℝ)) + (v.2 / 2) • ((0 : ℝ), (2 : ℝ)) := by ext <;> simp
  rw [this, map_add, map_smul, map_smul, h1, h2] at hv'
  simp at hv'

/-- The graph of `x ↦ x |x|` is not a smooth submanifold of the plane, although it is cut out by
the once continuously differentiable equation `y = x |x|`, whose derivative is everywhere onto. -/
theorem not_isSubmanifold_graph_mul_abs :
    ¬ IsSubmanifold 1 {p : ℝ × ℝ | p.2 = p.1 * |p.1|} := by
  simpa using not_isSubmanifold_graph_pow_mul_abs one_ne_zero

/-- The tangent cone of a submanifold of dimension `d` at each of its points is a linear
subspace of dimension `d`. -/
theorem exists_tangentConeAt_eq [FiniteDimensional ℝ E] {d : ℕ} {M : Set E}
    (h : IsSubmanifold d M) {x : E} (hx : x ∈ M) :
    ∃ W : Submodule ℝ E, Module.finrank ℝ W = d ∧ tangentConeAt ℝ M x = W := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨c, F, hc, hF⟩ := h x hx
  refine ⟨_, ?_, hF.tangentConeAt_eq hx⟩
  have := hF.finrank_ker_add
  omega

/-! ### Submersions -/

/-- On the unit circle the first coordinate is submersive onto the line at the top point
`(0, 1)`. -/
theorem isSubmersiveOnAt_circle_top :
    IsSubmersiveOnAt 1 {x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 = 1}
      (LinearMap.proj 0 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) ⊤ ![0, 1] := by
  refine ⟨by simp, 1, circleEquation, by simp, isLocalEquation_circle (by simp),
    fun _ _ => trivial, fun w _ => ?_⟩
  refine ⟨![w, 0], ?_, by simp⟩
  rw [fderiv_circleEquation]
  funext i
  simp

/-- On the unit circle the first coordinate is not submersive at the right-hand point `(1, 0)`,
where the tangent line is vertical. -/
theorem not_isSubmersiveOnAt_circle_right :
    ¬ IsSubmersiveOnAt 1 {x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 = 1}
      (LinearMap.proj 0 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) ⊤ ![1, 0] := by
  rintro ⟨-, c, F, -, hF, -, hT⟩
  obtain ⟨e, he, hpe⟩ := hT 1 trivial
  have hx : (![1, 0] : Fin 2 → ℝ) 0 ^ 2 + (![1, 0] : Fin 2 → ℝ) 1 ^ 2 = 1 := by simp
  have hker := hF.ker_fderiv_eq (isLocalEquation_circle hx) hx
  have he' : fderiv ℝ circleEquation ![1, 0] e = 0 := by
    have : e ∈ LinearMap.ker (fderiv ℝ F ![1, 0] : (Fin 2 → ℝ) →ₗ[ℝ] Fin c → ℝ) := by
      simpa using he
    rw [hker] at this
    simpa using this
  rw [fderiv_circleEquation] at he'
  have h0 := congrFun he' 0
  have h1 : e 0 = 1 := hpe
  simp [h1] at h0

/-- A submersion onto a subspace takes no tangent vector out of it: at the top of the unit circle
the tangent vector `(1, 0)` has first coordinate one, so the first coordinate is not submersive
onto the zero subspace there. -/
theorem not_isSubmersiveOnAt_circle_top_bot :
    ¬ IsSubmersiveOnAt 1 {x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 = 1}
      (LinearMap.proj 0 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) ⊥ ![0, 1] := by
  rintro ⟨hx, c, F, -, hF, hmaps, -⟩
  have hker := hF.ker_fderiv_eq (isLocalEquation_circle hx) hx
  have he : fderiv ℝ F ![0, 1] ![1, 0] = 0 := by
    have : (![1, 0] : Fin 2 → ℝ) ∈ LinearMap.ker
        (fderiv ℝ circleEquation ![0, 1] : (Fin 2 → ℝ) →ₗ[ℝ] Fin 1 → ℝ) := by
      rw [LinearMap.mem_ker]
      change fderiv ℝ circleEquation ![0, 1] ![1, 0] = 0
      rw [fderiv_circleEquation]
      funext i
      simp
    rw [← hker] at this
    simpa using this
  simpa using hmaps _ he

/-- A point outside the set is no point at which a map restricted to the set is submersive: the
centre of the unit circle is none. -/
theorem not_isSubmersiveOnAt_circle_centre {d : ℕ} {G : Type*} [AddCommGroup G] [Module ℝ G]
    (p : (Fin 2 → ℝ) →ₗ[ℝ] G) (T : Submodule ℝ G) :
    ¬ IsSubmersiveOnAt d {x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 = 1} p T 0 := by
  rintro ⟨hx, -⟩
  simp at hx

/-- For the zero map onto the zero subspace the condition only says that there is a local
equation: a set is a submanifold exactly when the zero map is submersive on it at each point. -/
theorem isSubmanifold_iff_isSubmersiveOnAt_bot {d : ℕ} {M : Set E} {G : Type*} [AddCommGroup G]
    [Module ℝ G] :
    IsSubmanifold d M ↔ ∀ x ∈ M, IsSubmersiveOnAt d M (0 : E →ₗ[ℝ] G) ⊥ x := by
  constructor
  · intro h x hx
    obtain ⟨c, F, hc, hF⟩ := h x hx
    refine ⟨hx, c, F, hc, hF, fun _ _ => Submodule.zero_mem _, fun w hw => ⟨0, by simp, ?_⟩⟩
    rw [(Submodule.mem_bot ℝ).1 hw, map_zero]
  · intro h x hx
    obtain ⟨-, c, F, hc, hF, -⟩ := h x hx
    exact ⟨c, F, hc, hF⟩

/-- The condition does not depend on the local equation: at a point of a submanifold, a linear
map is submersive onto `T` exactly when the image of the tangent cone is `T`. -/
theorem isSubmersiveOnAt_iff_tangentConeAt [FiniteDimensional ℝ E] {d : ℕ} {M : Set E}
    (h : IsSubmanifold d M) {x : E} (hx : x ∈ M) {G : Type*} [AddCommGroup G] [Module ℝ G]
    (p : E →ₗ[ℝ] G) (T : Submodule ℝ G) :
    IsSubmersiveOnAt d M p T x ↔ p '' tangentConeAt ℝ M x = T := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  constructor
  · rintro ⟨-, c, F, -, hF, hmaps, hT⟩
    rw [hF.tangentConeAt_eq hx]
    ext w
    constructor
    · rintro ⟨e, he, rfl⟩
      exact hmaps e (by simpa using he)
    · intro hw
      obtain ⟨e, he, hpe⟩ := hT w hw
      exact ⟨e, by simpa using he, hpe⟩
  · intro hT
    obtain ⟨c, F, hc, hF⟩ := h x hx
    rw [hF.tangentConeAt_eq hx] at hT
    refine ⟨hx, c, F, hc, hF, fun e he => ?_, fun w hw => ?_⟩
    · rw [← SetLike.mem_coe, ← hT]
      exact ⟨e, by simpa using he, rfl⟩
    · rw [← SetLike.mem_coe, ← hT] at hw
      obtain ⟨e, he, hpe⟩ := hw
      exact ⟨e, by simpa using he, hpe⟩

/-- On the whole space a linear map is submersive onto `T` exactly when `T` is its range. -/
theorem isSubmersiveOnAt_univ_iff [FiniteDimensional ℝ E] {G : Type*} [AddCommGroup G]
    [Module ℝ G] (p : E →ₗ[ℝ] G) (T : Submodule ℝ G) (x : E) :
    IsSubmersiveOnAt (Module.finrank ℝ E) Set.univ p T x ↔ LinearMap.range p = T := by
  rw [isSubmersiveOnAt_iff_tangentConeAt isSubmanifold_univ (Set.mem_univ x)]
  simp only [tangentConeAt_univ, Set.image_univ]
  rw [← LinearMap.coe_range, SetLike.coe_set_eq]

/-- The dimension in the condition is the dimension of the set: two of them agree. -/
theorem isSubmersiveOnAt_dim_unique [FiniteDimensional ℝ E] {d d' : ℕ} {M : Set E} {x : E}
    {G : Type*} [AddCommGroup G] [Module ℝ G] {p : E →ₗ[ℝ] G}
    {T T' : Submodule ℝ G} (h : IsSubmersiveOnAt d M p T x)
    (h' : IsSubmersiveOnAt d' M p T' x) : d = d' := by
  obtain ⟨hx, c, F, hc, hF, -⟩ := h
  obtain ⟨-, c', F', hc', hF', -⟩ := h'
  have := hF.card_eq hF' hx
  omega

/-- The subspace onto which a linear map is submersive at a point is determined: the restriction
of the map to the set has one derivative. -/
theorem isSubmersiveOnAt_target_unique [FiniteDimensional ℝ E] {d : ℕ} {M : Set E} {x : E}
    (hM : IsSubmanifold d M) {G : Type*} [AddCommGroup G] [Module ℝ G] {p : E →ₗ[ℝ] G}
    {T T' : Submodule ℝ G} (h : IsSubmersiveOnAt d M p T x)
    (h' : IsSubmersiveOnAt d M p T' x) : T = T' :=
  SetLike.coe_injective (((isSubmersiveOnAt_iff_tangentConeAt hM h.1 p T).1 h).symm.trans
    ((isSubmersiveOnAt_iff_tangentConeAt hM h.1 p T').1 h'))

/-- At a point `x` of the unit circle the first coordinate is submersive exactly when the point
is not one of the two points `(±1, 0)` where the tangent line is vertical. -/
theorem isSubmersiveOnAt_circle_iff {x : Fin 2 → ℝ} (hx : x 0 ^ 2 + x 1 ^ 2 = 1) :
    IsSubmersiveOnAt 1 {x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 = 1}
      (LinearMap.proj 0 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) ⊤ x ↔ x 1 ≠ 0 := by
  constructor
  · rintro ⟨-, c, F, -, hF, -, hT⟩ h1
    obtain ⟨e, he, hpe⟩ := hT 1 trivial
    have hker := hF.ker_fderiv_eq (isLocalEquation_circle hx) hx
    have he' : fderiv ℝ circleEquation x e = 0 := by
      have : e ∈ LinearMap.ker (fderiv ℝ F x : (Fin 2 → ℝ) →ₗ[ℝ] Fin c → ℝ) := by
        simpa using he
      rw [hker] at this
      simpa using this
    rw [fderiv_circleEquation] at he'
    have h0 := congrFun he' 0
    have h2 : e 0 = 1 := hpe
    simp only [h1, h2, Pi.zero_apply] at h0
    rw [h1] at hx
    nlinarith
  · intro h1
    refine ⟨hx, 1, circleEquation, by simp, isLocalEquation_circle hx, fun _ _ => trivial,
      fun w _ => ?_⟩
    refine ⟨![w, -(x 0 * w / x 1)], ?_, by simp⟩
    rw [fderiv_circleEquation]
    funext i
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply]
    field_simp
    ring

/-- On a point every linear map is submersive onto the zero subspace and onto no other: a point
has no non-zero tangent vectors. -/
theorem isSubmersiveOnAt_singleton_iff (m : ℕ) (a : Fin m → ℝ) {G : Type*} [AddCommGroup G]
    [Module ℝ G] (p : (Fin m → ℝ) →ₗ[ℝ] G) (T : Submodule ℝ G) :
    IsSubmersiveOnAt 0 {a} p T a ↔ T = ⊥ := by
  rw [isSubmersiveOnAt_iff_tangentConeAt (isSubmanifold_singleton m a) (Set.mem_singleton a)]
  have hid : IsLocalEquation {a} a (fun y : Fin m → ℝ => y - a) := by
    refine isLocalEquation_affine (ContinuousLinearMap.id ℝ (Fin m → ℝ)) a
      Function.surjective_id isOpen_univ trivial ?_
    ext y
    simp
  have hcone : tangentConeAt ℝ ({a} : Set (Fin m → ℝ)) a = {0} := by
    rw [hid.tangentConeAt_eq (Set.mem_singleton a)]
    ext v
    have : fderiv ℝ (fun y : Fin m → ℝ => y - a) a = ContinuousLinearMap.id ℝ (Fin m → ℝ) :=
      fderiv_clm_sub_const (ContinuousLinearMap.id ℝ (Fin m → ℝ)) a a
    simp [this]
  rw [hcone, Set.image_singleton, map_zero]
  constructor
  · intro h
    exact (Submodule.eq_bot_iff T).2 fun w hw => h.symm.subset hw
  · rintro rfl
    simp

/-- The condition is local: it only depends on the part of the set in an open neighbourhood of
the point. -/
theorem isSubmersiveOnAt_inter_isOpen_iff {d : ℕ} {M U : Set E} (hU : IsOpen U) {x : E}
    (hx : x ∈ U) {G : Type*} [AddCommGroup G] [Module ℝ G] (p : E →ₗ[ℝ] G)
    (T : Submodule ℝ G) : IsSubmersiveOnAt d (M ∩ U) p T x ↔ IsSubmersiveOnAt d M p T x := by
  constructor
  · rintro ⟨⟨hxM, -⟩, c, F, hc, hF, hT⟩
    exact ⟨hxM, c, F, hc, (isLocalEquation_inter_iff hU hx F).1 hF, hT⟩
  · rintro ⟨hxM, c, F, hc, hF, hT⟩
    exact ⟨⟨hxM, hx⟩, c, F, hc, (isLocalEquation_inter_iff hU hx F).2 hF, hT⟩

/-- On a level set of an onto linear map `L` to `ℝ^c`, a linear map `p` is submersive onto `T`
exactly when `T` is the image under `p` of the kernel of `L`, the tangent space of the level
set. -/
theorem isSubmersiveOnAt_level_iff [FiniteDimensional ℝ E] {c d : ℕ} (L : E →L[ℝ] (Fin c → ℝ))
    (hL : Function.Surjective L) (b : Fin c → ℝ) (hc : c + d = Module.finrank ℝ E) {x : E}
    (hx : L x = b) {G : Type*} [AddCommGroup G] [Module ℝ G] (p : E →ₗ[ℝ] G)
    (T : Submodule ℝ G) :
    IsSubmersiveOnAt d {e | L e = b} p T x ↔
      (LinearMap.ker (L : E →ₗ[ℝ] Fin c → ℝ)).map p = T := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hid : IsLocalEquation {e | L e = b} x (fun e => L e - b) :=
    isLocalEquation_affine L b hL isOpen_univ trivial rfl
  rw [isSubmersiveOnAt_iff_tangentConeAt (isSubmanifold_level L hL b hc) (by exact hx),
    hid.tangentConeAt_eq (show x ∈ {e | L e = b} from hx), fderiv_clm_sub_const]
  exact ⟨fun h => SetLike.coe_injective h, fun h => h ▸ rfl⟩

/-- Onto the whole target the condition is the usual one: the differential of the restriction,
the linear map on the tangent cone, is onto. -/
theorem isSubmersiveOnAt_top_iff [FiniteDimensional ℝ E] {d : ℕ} {M : Set E}
    (h : IsSubmanifold d M) {x : E} (hx : x ∈ M) {G : Type*} [AddCommGroup G] [Module ℝ G]
    (p : E →ₗ[ℝ] G) :
    IsSubmersiveOnAt d M p ⊤ x ↔ Set.SurjOn p (tangentConeAt ℝ M x) Set.univ := by
  rw [isSubmersiveOnAt_iff_tangentConeAt h hx p ⊤, Submodule.top_coe]
  exact ⟨fun hT => hT.ge, fun hT => Set.eq_univ_of_univ_subset hT⟩

/-- If a linear map sends a submanifold into a translate of a subspace, it sends the tangent
vectors of the submanifold into the subspace. -/
theorem map_mem_of_mem_tangentConeAt [FiniteDimensional ℝ E] {d : ℕ} {M : Set E}
    (h : IsSubmanifold d M) {x : E} (hx : x ∈ M) {G : Type*} [AddCommGroup G] [Module ℝ G]
    (p : E →ₗ[ℝ] G) (T : Submodule ℝ G) (a : G) (hM : ∀ y ∈ M, p y - a ∈ T) {e : E}
    (he : e ∈ tangentConeAt ℝ M x) : p e ∈ T := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨c, F, -, hF⟩ := h x hx
  rw [hF.tangentConeAt_eq hx] at he
  rw [← Submodule.Quotient.mk_eq_zero (p := T)]
  refine (Module.forall_dual_apply_eq_zero_iff ℝ (Submodule.Quotient.mk (p := T) (p e))).1
    fun f => ?_
  refine hF.clm_apply_eq_zero_of_subset_level hx
    (f ∘ₗ T.mkQ ∘ₗ p).toContinuousLinearMap (f (T.mkQ a)) (fun y hy => ?_) (by simpa using he)
  have h0 : T.mkQ (p y) = T.mkQ a := (Submodule.Quotient.eq T).2 (hM y hy)
  simp [h0]

/-- When `p` maps the submanifold into a translate of `T`, the inclusion of the image of the
tangent vectors in `T` is automatic: submersive onto `T` then means that the differential of the
restriction, as a map to that translate, is onto. -/
theorem isSubmersiveOnAt_iff_surjOn [FiniteDimensional ℝ E] {d : ℕ} {M : Set E}
    (h : IsSubmanifold d M) {x : E} (hx : x ∈ M) {G : Type*} [AddCommGroup G] [Module ℝ G]
    (p : E →ₗ[ℝ] G) (T : Submodule ℝ G) (a : G) (hM : ∀ y ∈ M, p y - a ∈ T) :
    IsSubmersiveOnAt d M p T x ↔ Set.SurjOn p (tangentConeAt ℝ M x) T := by
  rw [isSubmersiveOnAt_iff_tangentConeAt h hx p T]
  refine ⟨fun hT => hT.ge, fun hT => Set.Subset.antisymm ?_ hT⟩
  rintro _ ⟨e, he, rfl⟩
  exact map_mem_of_mem_tangentConeAt h hx p T a hM he

/-- A linear map restricted to a set is submersive only at points of the set. -/
theorem not_isSubmersiveOnAt_of_notMem {d : ℕ} {M : Set E} {x : E} (hx : x ∉ M) {G : Type*}
    [AddCommGroup G] [Module ℝ G] (p : E →ₗ[ℝ] G) (T : Submodule ℝ G) :
    ¬ IsSubmersiveOnAt d M p T x :=
  fun h => hx h.1

/-- A submersion followed by a projection is a submersion: in particular a map that is submersive
onto some coordinates is submersive onto fewer of them. -/
theorem isSubmersiveOnAt_comp {d : ℕ} {M : Set E} {x : E} {G G' : Type*} [AddCommGroup G]
    [Module ℝ G] [AddCommGroup G'] [Module ℝ G'] {p : E →ₗ[ℝ] G} {T : Submodule ℝ G}
    (h : IsSubmersiveOnAt d M p T x) (q : G →ₗ[ℝ] G') :
    IsSubmersiveOnAt d M (q ∘ₗ p) (T.map q) x :=
  h.mono q (fun _ hw => Submodule.mem_map.1 hw) fun _ hw => Submodule.mem_map_of_mem hw

/-- The preimage of a regular value: where the restriction of `p` to `M` takes the value `a` and
is submersive onto `ℝ^m`, it cuts out a submanifold of dimension `d - m`. -/
theorem isSubmanifold_inter_preimage [FiniteDimensional ℝ E] {d m : ℕ} {M : Set E}
    (p : E →L[ℝ] (Fin m → ℝ)) (a : Fin m → ℝ)
    (h : ∀ x ∈ M, p x = a → IsSubmersiveOnAt d M (p : E →ₗ[ℝ] (Fin m → ℝ)) ⊤ x) :
    IsSubmanifold (d - m) (M ∩ p ⁻¹' {a}) := by
  rintro x ⟨hx, hpx⟩
  obtain ⟨-, c, F, hc, ⟨hF, hs, U, hU, hxU, hMU⟩, -, hT⟩ := h x hx hpx
  let e : ((Fin c → ℝ) × (Fin m → ℝ)) ≃L[ℝ] (Fin (c + m) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := (Fin c → ℝ) × (Fin m → ℝ))
      (F := Fin (c + m) → ℝ) (by simp)
  have hd : HasFDerivAt (fun z => e (F z, p z - a))
      (e.toContinuousLinearMap.comp ((fderiv ℝ F x).prod p)) x :=
    e.toContinuousLinearMap.hasFDerivAt.comp x
      ((hF.differentiable (by simp) x).hasFDerivAt.prodMk (p.hasFDerivAt.sub_const a))
  have hsurj : Function.Surjective (fderiv ℝ (fun z => e (F z, p z - a)) x) := by
    rw [hd.fderiv]
    intro y
    obtain ⟨u, hu⟩ := hs (e.symm y).1
    obtain ⟨v, hv, hpv⟩ := hT ((e.symm y).2 - p u) trivial
    have hpv' : p v = (e.symm y).2 - p u := hpv
    refine ⟨u + v, ?_⟩
    simp [hu, hv, hpv']
  have hm : c + m ≤ Module.finrank ℝ E := by
    have := LinearMap.finrank_le_finrank_of_surjective
      (f := (fderiv ℝ (fun z => e (F z, p z - a)) x : E →ₗ[ℝ] Fin (c + m) → ℝ)) hsurj
    simpa using this
  refine ⟨c + m, _, by omega, e.contDiff.comp (hF.prodMk (p.contDiff.sub contDiff_const)), hsurj,
    U, hU, hxU, ?_⟩
  ext z
  have := Set.ext_iff.mp hMU z
  have hz : e (F z, p z - a) = 0 ↔ F z = 0 ∧ p z = a := by simp [Prod.ext_iff, sub_eq_zero]
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff] at this ⊢
  tauto

/-! ### The embeddings and the submersions of Mathlib -/

universe u

open scoped Manifold

/-- The submanifolds of dimension `d` of a finite-dimensional space are the images of the smooth
embeddings, in the sense of Mathlib, of the smooth manifolds modelled on `ℝ^d`. -/
theorem isSubmanifold_iff_exists_isSmoothEmbedding {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {d : ℕ} {M : Set E} :
    IsSubmanifold d M ↔ ∃ (N : Type u) (_ : TopologicalSpace N)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin d)) N) (_ : IsManifold (𝓡 d) ∞ N) (e : N → E),
      Manifold.IsSmoothEmbedding (𝓡 d) 𝓘(ℝ, E) ∞ e ∧ Set.range e = M := by
  constructor
  · intro h
    obtain ⟨cs, hm, hs, hd, -⟩ := exists_chartedSpace_of_isSubmanifold (X := M)
      Topology.IsEmbedding.subtypeVal (by rwa [Subtype.range_coe])
    exact ⟨M, inferInstance, cs, hm, Subtype.val,
      ⟨Manifold.isImmersion_of_injective_mfderiv (by simp) hs hd,
        Topology.IsEmbedding.subtypeVal⟩, Subtype.range_coe⟩
  · rintro ⟨N, _, _, _, e, he, rfl⟩ _ ⟨y, rfl⟩
    have : Nonempty N := ⟨y⟩
    let φ := chartAt (EuclideanSpace ℝ (Fin d)) y
    let L : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d) := (EuclideanSpace.equiv (Fin d) ℝ).symm
    obtain ⟨W, hW, hWe⟩ := he.isEmbedding.isOpen_iff.1 φ.open_source
    have hinv : ∀ z, Function.invFun e (e z) = z :=
      Function.leftInverse_invFun he.isEmbedding.injective
    have hs : ContMDiffOn 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) ∞ (fun u => e (φ.symm (L u))) (L ⁻¹' φ.target) :=
      he.contMDiff.comp_contMDiffOn
        ((contMDiffOn_chart_symm (I := 𝓡 d)).comp L.contDiff.contMDiff.contMDiffOn fun u hu => hu)
    have hd : Function.Injective (fderiv ℝ (fun u => e (φ.symm (L u))) (L.symm (φ y))) := by
      have h1 := he.isImmersion.injective_mfderiv (by simp) y
      rw [Manifold.mfderiv_eq_fderiv_chart (he.contMDiff.mdifferentiable (by simp) y)] at h1
      have h2 := L.comp_right_fderiv (f := e ∘ φ.symm) (x := L.symm (φ y))
      rw [L.apply_symm_apply] at h2
      exact h2 ▸ h1.comp L.injective
    have himage : (fun u => e (φ.symm (L u))) '' (L ⁻¹' φ.target) = Set.range e ∩ W := by
      ext v
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨⟨_, rfl⟩, (Set.ext_iff.1 hWe _).2 (φ.map_target hu)⟩
      · rintro ⟨⟨z, rfl⟩, hz⟩
        have hz' : z ∈ φ.source := (Set.ext_iff.1 hWe _).1 hz
        exact ⟨L.symm (φ z), by simpa using φ.map_source hz', by simp [φ.left_inv hz']⟩
    have hi : ContinuousOn (Function.invFun e) (Set.range e) :=
      he.isEmbedding.isInducing.continuousOn_iff.2
        (continuousOn_id.congr fun _ hv => Function.invFun_eq hv)
    have hg : ContinuousOn (fun v => L.symm (φ (Function.invFun e v)))
        ((fun u => e (φ.symm (L u))) '' (L ⁻¹' φ.target)) := by
      refine L.symm.continuous.comp_continuousOn (φ.continuousOn.comp (hi.mono ?_) ?_)
      · exact himage ▸ Set.inter_subset_left
      · rintro _ ⟨u, hu, rfl⟩
        exact (hinv _).symm ▸ φ.map_target hu
    obtain ⟨c, F, hc, hF, -⟩ := exists_isLocalEquation_of_parametrization
      (φ.open_target.preimage L.continuous) (by simp [φ]) hs.contDiffOn hd hW himage hg
      fun u hu => by simp [hinv, φ.right_inv hu]
    exact ⟨c, F, hc, by simpa [φ] using hF⟩

/-- On the closed image of a smooth embedding `e` of a manifold, in the sense of Mathlib, a linear
map `p` is submersive onto the whole target at `e x` exactly when `p ∘ e` is a submersion at `x` in
the sense of Mathlib. -/
theorem isSubmersiveOnAt_range_iff_isSubmersionAt [FiniteDimensional ℝ E] {d : ℕ} {N : Type*}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
    {e : N → E}
    (he : Manifold.IsSmoothEmbedding (𝓡 d) 𝓘(ℝ, E) ∞ e) (hc : IsClosed (Set.range e))
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (p : E →L[ℝ] G) (x : N) :
    IsSubmersiveOnAt d (Set.range e) (p : E →ₗ[ℝ] G) ⊤ (e x) ↔
      Manifold.IsSubmersionAt (𝓡 d) 𝓘(ℝ, G) ∞ (p ∘ e) x := by
  rw [← Checks.isSubmersiveOnAt_range_iff_isSubmersionAt he.contMDiff ⟨he.isEmbedding, hc⟩
    (he.isImmersion.injective_mfderiv (by simp)) p x, finrank_euclideanSpace_fin]

end SubmanifoldSanity

end HigherBord
