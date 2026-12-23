/-
Examples and properties of Morse functions, pseudo-gradients and splittings.
-/
import Canon.Export.Manifold.PseudoGradient
import Canon.Lemmas.Export.Manifold.DiagonalQuadratic
import Canon.Lemmas.Manifold.ChartLinearChange
import Canon.Lemmas.Manifold.HandleOrderModels
import Canon.Lemmas.Manifold.MorseInvariance
import Canon.Lemmas.Manifold.MorseScalar
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Geometry.Manifold.IntegralCurve.Basic

/-!
# Morse functions, pseudo-gradients and splittings: examples

Diagonal quadratic functions with their gradients are examples of each notion; a degenerate
function, a reversed field and cuts crossed in the wrong direction or with a critical point of the
wrong index below fail them. An orbit crosses a splitting at most once.
-/

noncomputable section

namespace Export.Manifold

open Filter _root_.Manifold
open scoped Manifold ContDiff Topology

open DiagQuadratic

/-- Example: `∑ wᵢ xᵢ²` with non-zero weights is a Morse function. -/
theorem isMorseFunction_quad {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, w i ≠ 0) :
    IsMorseFunction n (quad w) := by
  refine ⟨contMDiff_quad w, fun p hp => ?_⟩
  obtain rfl := (isCriticalPoint_quad_iff w hw p).1 hp
  exact isNondegenerateCriticalPointB_quad w hw

/-- **Invariance.** A Morse function composed with a diffeomorphism is a Morse function: the notion
does not depend on the charts. -/
theorem IsMorseFunction.comp_diffeomorph {n : ℕ} {M N : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] {f : N → ℝ}
    (hf : IsMorseFunction n f) (φ : M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ N) : IsMorseFunction n (f ∘ φ) := by
  have : IsManifold (𝓡 n) 2 M := IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.2 le_top)
  have : IsManifold (𝓡 n) 2 N := IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.2 le_top)
  refine ⟨hf.contMDiff.comp φ.contMDiff, fun p hp => ?_⟩
  have hφ : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ φ p := φ.isLocalDiffeomorph p
  rw [_root_.Manifold.isCriticalPoint_comp_iff_of_isLocalDiffeomorphAt hφ
    (hf.contMDiff.mdifferentiable (by simp) _)] at hp
  exact (_root_.Manifold.isNondegenerateCriticalPoint_comp_iff_of_isLocalDiffeomorphAt hφ
    (.of_forall fun y => hf.contMDiff y) BoundarylessManifold.isInteriorPoint
    BoundarylessManifold.isInteriorPoint).2 (hf.nondegenerate _ hp)

/-- Example: with weights `±1` the gradient of `∑ wᵢ xᵢ²` is a pseudo-gradient. -/
theorem isPseudoGradient_quad {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, w i = 1 ∨ w i = -1) :
    IsPseudoGradient n (quad w) (fun x => grad w x) := by
  have hw' : ∀ i, w i ≠ 0 := fun i => by rcases hw i with h | h <;> simp [h]
  refine ⟨isMorseFunction_quad hw', contMDiff_grad w, fun x hx => ?_,
    fun p hp => exists_normalForm_quad w hw hp⟩
  exact (mfderiv_quad_apply w x (grad w x)).symm ▸
    fderiv_quad_grad_pos w hw' fun h => hx ((isCriticalPoint_quad_iff w hw' x).2 h)

/-- In a Morse chart of a pseudo-gradient the derivative of the function along the field is four
times the squared norm of the coordinates. -/
theorem IsPseudoGradient.exists_chart_mfderiv_apply {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] {f : M → ℝ}
    {X : ∀ x : M, TangentSpace (𝓡 n) x} (h : IsPseudoGradient n f X) {p : M}
    (hp : IsCriticalPoint (𝓡 n) f p) :
    ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), ∃ ε : Fin n → ℝ, p ∈ e.source ∧
      ∀ x ∈ e.source, f x = f p + ∑ i, ε i * e x i ^ 2 ∧ (∀ i, ε i ^ 2 = 1) ∧
        (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x (X x) : ℝ) = ∑ i, 4 * e x i ^ 2 := by
  obtain ⟨e, he, ε, hpe, -, hε, hform⟩ := h.normal_form p hp
  have hε2 : ∀ i, ε i ^ 2 = 1 := fun i => by rcases hε i with h | h <;> simp [h]
  refine ⟨e, ε, hpe, fun x hx => ⟨(hform x hx).1, hε2, ?_⟩⟩
  rw [mfderiv_apply_of_eq_quad ε he (fun y hy => (hform y hy).1) hx, (hform x hx).2]
  refine Finset.sum_congr rfl fun i _ => ?_
  show 2 * ε i * e x i * (2 * ε i * e x i) = 4 * e x i ^ 2
  linear_combination 4 * e x i ^ 2 * hε2 i

/-- Twice the gradient of `x²` is no pseudo-gradient, although the function increases along it
off the critical point and it vanishes there: it has no Morse chart as normal form. -/
theorem not_isPseudoGradient_double :
    ¬IsPseudoGradient 1 (quad fun _ : Fin 1 => (1 : ℝ))
      (fun x => (2 : ℝ) • grad (fun _ => 1) x) := by
  intro h
  have hc : IsCriticalPoint (𝓡 1) (quad fun _ : Fin 1 => (1 : ℝ)) 0 :=
    (isCriticalPoint_quad_iff _ (fun _ => one_ne_zero) 0).2 rfl
  obtain ⟨e, ε, h0, hform⟩ := h.exists_chart_mfderiv_apply hc
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 e.open_source 0 h0
  obtain ⟨hf, hε, hd⟩ := hform (EuclideanSpace.single 0 (r / 2)) (hball (by
    simp [abs_of_pos hr]; linarith))
  rw [(mfderiv_quad_apply _ _ ((2 : ℝ) • grad (fun _ => 1) _))] at hd
  simp [quad_apply] at hf hd
  have hy : e (EuclideanSpace.single 0 (r / 2)) 0 ^ 2 = 2 * (r / 2) ^ 2 := by
    have hd' : 2 * (r / 2) * (2 * (2 * (r / 2))) =
        4 * e (EuclideanSpace.single 0 (r / 2)) 0 ^ 2 := hd
    linarith
  rw [hy] at hf
  have hr2 : (r / 2) ^ 2 ≠ 0 := by positivity
  have h2 : ε 0 * 2 = 1 := mul_right_cancel₀ hr2 (by linear_combination -hf)
  nlinarith [hε 0]

/-- On the line the field `-1` is no pseudo-gradient of the coordinate, which has no critical
point: the function decreases along it. -/
theorem not_isPseudoGradient_coord_neg :
    ¬IsPseudoGradient 1 (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))
      (fun _ => -EuclideanSpace.single 0 1) := by
  intro h
  have hpos := h.pos 0 fun hc => by
    have := DFunLike.congr_fun ((_root_.Manifold.isCriticalPoint_iff_fderiv.1 hc).2)
      (EuclideanSpace.single 0 1)
    rw [ContinuousLinearMap.fderiv] at this
    simp [EuclideanSpace.proj] at this
  rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at hpos
  replace hpos : (0 : ℝ) < EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
    (-EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := hpos
  simp [EuclideanSpace.proj] at hpos
  linarith

/-- A constant function on the line is no Morse function. -/
theorem not_isMorseFunction_const :
    ¬IsMorseFunction 1 (fun _ : EuclideanSpace ℝ (Fin 1) => (0 : ℝ)) := by
  intro h
  obtain ⟨_, hnd⟩ := (_root_.Manifold.isNondegenerateCriticalPoint_iff_fderiv.1
    (h.nondegenerate 0 (_root_.Manifold.isCriticalPoint_iff_fderiv.2 ⟨by fun_prop, by simp⟩)))
  obtain ⟨v, hv⟩ := hnd (EuclideanSpace.single 0 1) (by simp)
  simp at hv

/-- On every manifold the cube of a smooth function with a zero is no Morse function: the zero is a
degenerate critical point, in whatever chart. -/
theorem not_isMorseFunction_cube {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M] [IsManifold (𝓡 (n + 1)) ∞ M] {g : M → ℝ}
    (hg : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ g) {x : M} (hx : g x = 0) :
    ¬IsMorseFunction (n + 1) fun y => g y ^ 3 := by
  have : IsManifold (𝓡 (n + 1)) 2 M := IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.2 le_top)
  have h1 : deriv (fun t : ℝ => t ^ 3) = fun t => 3 * t ^ 2 := funext fun t => by simp
  have h2 : deriv (deriv fun t : ℝ => t ^ 3) 0 = 0 := by simp [h1]
  intro h
  have hc : IsCriticalPoint (𝓡 (n + 1)) (fun y => g y ^ 3) x := by
    refine ⟨h.contMDiff.mdifferentiable (by simp) x, ?_⟩
    have h3 := (((hasDerivAt_pow 3 (g x)).hasFDerivAt.hasMFDerivAt).comp x
      (hg.mdifferentiable (by simp) x).hasMFDerivAt).mfderiv
    refine h3.trans ?_
    ext u
    simp only [hx]
    simp
    rfl
  exact _root_.Manifold.not_isNondegenerateCriticalPoint_comp
    ((hg x).of_le (by norm_cast)) (contDiff_fun_id.pow 3).contDiffAt (by rw [h1, hx]; simp)
    (by rw [hx]; exact h2) (h.nondegenerate x hc)

/-- A pseudo-gradient of a constant function vanishes: the constant field `1` is none. -/
theorem not_isPseudoGradient_const :
    ¬IsPseudoGradient 1 (fun _ : EuclideanSpace ℝ (Fin 1) => (0 : ℝ))
      (fun _ => EuclideanSpace.single 0 (1 : ℝ)) := by
  intro h
  have h0 : EuclideanSpace.single (0 : Fin 1) (1 : ℝ) = 0 :=
    h.eq_zero 0 (_root_.Manifold.isCriticalPoint_iff_fderiv.2 ⟨by fun_prop, by simp⟩)
  simp at h0

/-- The reversed gradient is not a pseudo-gradient: the function decreases along it. -/
theorem not_isPseudoGradient_neg :
    ¬IsPseudoGradient 3 (quad fun _ : Fin 3 => (1 : ℝ)) (fun x => -grad (fun _ => 1) x) := by
  intro h
  have hpos := h.pos (EuclideanSpace.single 0 1) (by
    rw [isCriticalPoint_quad_iff _ (fun _ => one_ne_zero)]; simp)
  rw [show (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (quad fun _ : Fin 3 => (1 : ℝ)) (EuclideanSpace.single 0 1)
    (-grad (fun _ => 1) (EuclideanSpace.single 0 1)) : ℝ) = _ from mfderiv_quad_apply _ _ _] at hpos
  norm_num [Fin.sum_univ_three] at hpos

/-- The field `1` is no pseudo-gradient of `t + t |t|`, although the function increases along it
and has no critical point: the function is not smooth. -/
theorem not_isPseudoGradient_rough :
    ¬IsPseudoGradient 1 rough (fun _ => EuclideanSpace.single 0 1) :=
  fun h => not_contDiff_rough h.isMorseFunction.contMDiff.contDiff

/-- A critical point of a pseudo-gradient's function is exactly a zero of the field. -/
theorem IsPseudoGradient.eq_zero_iff {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] {f : M → ℝ}
    {X : ∀ x : M, TangentSpace (𝓡 n) x} (h : IsPseudoGradient n f X) (x : M) :
    X x = 0 ↔ IsCriticalPoint (𝓡 n) f x := by
  refine ⟨fun hx => ?_, h.eq_zero x⟩
  by_contra hc
  have := h.pos x hc
  rw [hx, map_zero] at this
  exact lt_irrefl _ this

/-- Example without critical points, the interior of a product cobordism `ℝⁿ × I`: the projection to
the last coordinate with the constant field in its direction. -/
theorem isPseudoGradient_lastCoord (n : ℕ) :
    IsPseudoGradient (n + 1) (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n))
      (fun _ => EuclideanSpace.single (Fin.last n) (1 : ℝ)) := by
  have hd : ∀ x v : EuclideanSpace ℝ (Fin (n + 1)), (mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ)
      (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n)) x v : ℝ) = v (Fin.last n) := fun x v => by
    rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    rfl
  have hc : ∀ x, ¬IsCriticalPoint (𝓡 (n + 1)) (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n)) x :=
    fun x h => by
      have := (hd x (EuclideanSpace.single (Fin.last n) 1)).symm.trans (by rw [h.2])
      simp at this
      exact one_ne_zero (α := ℝ) this
  exact ⟨⟨(ContinuousLinearMap.contDiff _).contMDiff, fun p hp => absurd hp (hc p)⟩,
    contMDiff_vectorSpace_iff_contDiff.2 contDiff_const,
    fun x _ => (hd x _).symm ▸ by simp, fun p hp => absurd hp (hc p)⟩

/-- A closed manifold is a cobordism from the empty manifold to itself: the function of a
pseudo-gradient takes its values between two numbers that it does not take. -/
theorem IsPseudoGradient.exists_empty_levels {n : ℕ} {M : Type*} [TopologicalSpace M]
    [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] {f : M → ℝ}
    {X : ∀ x : M, TangentSpace (𝓡 n) x} (h : IsPseudoGradient n f X) :
    ∃ a b : ℝ, f ⁻¹' {a} = ∅ ∧ f ⁻¹' {b} = ∅ ∧ ∀ x, f x ∈ Set.Ioo a b := by
  obtain ⟨a, ha⟩ := (isCompact_range h.isMorseFunction.contMDiff.continuous).bddBelow
  obtain ⟨b, hb⟩ := (isCompact_range h.isMorseFunction.contMDiff.continuous).bddAbove
  have key : ∀ x, f x ∈ Set.Ioo (a - 1) (b + 1) := fun x =>
    ⟨by linarith [ha ⟨x, rfl⟩], by linarith [hb ⟨x, rfl⟩]⟩
  exact ⟨a - 1, b + 1, Set.eq_empty_of_forall_notMem fun x hx => (key x).1.ne' hx,
    Set.eq_empty_of_forall_notMem fun x hx => (key x).2.ne hx, key⟩

open _root_.Manifold.HandleModels in
/-- Example on the sphere, in stereographic charts: the four-sphere has a pseudo-gradient whose
function has two critical points, a maximum of index four and a minimum of index zero. -/
theorem exists_isPseudoGradient_sphere (v : S4) :
    ∃ (f : S4 → ℝ) (X : ∀ x : S4, TangentSpace (𝓡 4) x), IsPseudoGradient 4 f X ∧
      (∀ p, IsCriticalPoint (𝓡 4) f p ↔ p = v ∨ p = -v) ∧
        morseIndexB (𝓡 4) f v = 4 ∧ morseIndexB (𝓡 4) f (-v) = 0 := by
  obtain ⟨h, hz, hi⟩ := sphere_pseudoGradient v
  exact ⟨_, _, h, fun p => (h.eq_zero_iff p).symm.trans (Set.ext_iff.1 hz p), hi⟩

open _root_.Manifold.HandleModels in
/-- Example on `S¹ × S³`, the analogue of the torus: the sum of the heights of the factors has four
critical points, of the indices zero, one, three and four. -/
theorem exists_isPseudoGradient_circle_prod_sphere (v : Sn 1) (w : Sn 3) :
    ∃ (f : S1S3 → ℝ) (X : ∀ x : S1S3, TangentSpace (𝓡 4) x), IsPseudoGradient 4 f X ∧
      (∀ p, IsCriticalPoint (𝓡 4) f p ↔ (p.1 = v ∨ p.1 = -v) ∧ (p.2 = w ∨ p.2 = -w)) ∧
        morseIndexB (𝓡 4) f (-v, -w) = 0 ∧ morseIndexB (𝓡 4) f (v, -w) = 1 ∧
          morseIndexB (𝓡 4) f (-v, w) = 3 ∧ morseIndexB (𝓡 4) f (v, w) = 4 := by
  obtain ⟨h, hz, hi⟩ := prod_pseudoGradient v w
  exact ⟨_, _, h, fun p => (h.eq_zero_iff p).symm.trans (Set.ext_iff.1 hz p), hi⟩

/-- Signs that come in increasing order are `-1` below some `k` and `1` from `k` on. -/
theorem exists_forall_eq_ite {n : ℕ} {g : Fin n → ℝ} (hg : ∀ i, g i = 1 ∨ g i = -1)
    (hmono : Monotone g) : ∃ k : ℕ, ∀ i : Fin n, g i = if (i : ℕ) < k then -1 else 1 := by
  classical
  have hex : ∃ m : ℕ, ∀ i : Fin n, m ≤ i → g i = 1 := ⟨n, fun i hi => absurd i.isLt hi.not_gt⟩
  refine ⟨Nat.find hex, fun i => ?_⟩
  split_ifs with hi
  · refine (hg i).resolve_left fun h1 => ?_
    refine Nat.find_min hex hi fun j hj => (hg j).resolve_right fun hj1 => ?_
    have := hmono (show i ≤ j from hj)
    rw [h1, hj1] at this
    norm_num at this
  · exact Nat.find_spec hex i (not_lt.1 hi)

/-- The normal form of a gradient-like field with the coordinates in order: at a critical point,
in some chart, `f` is `f p` less the squares of the first `k` coordinates plus those of the
others, and the field is twice the coordinates with these signs. -/
theorem IsPseudoGradient.exists_ordered_normal_form {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] {f : M → ℝ}
    {X : ∀ x : M, TangentSpace (𝓡 n) x} (h : IsPseudoGradient n f X) {p : M}
    (hp : IsCriticalPoint (𝓡 n) f p) :
    ∃ e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M, ∃ k : ℕ, p ∈ e.source ∧ e p = 0 ∧
      ∀ x ∈ e.source,
        f x = f p + ∑ i : Fin n, (if (i : ℕ) < k then -1 else 1) * e x i ^ 2 ∧
          mfderiv (𝓡 n) (𝓡 n) e x (X x) =
            WithLp.toLp 2 fun i : Fin n => 2 * (if (i : ℕ) < k then -1 else 1) * e x i := by
  obtain ⟨e, he, ε, hpe, hep, hε, hform⟩ := h.normal_form p hp
  let σ := Tuple.sort ε
  obtain ⟨k, hk⟩ := exists_forall_eq_ite (fun i => hε (σ i)) (Tuple.monotone_sort ε)
  let R : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ.symm).toContinuousLinearEquiv
  have hR : ∀ (y : EuclideanSpace ℝ (Fin n)) (i : Fin n), R y i = y (σ i) := fun y i => by
    simp [R, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']
  have hd : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn (by simp)⟩
  refine ⟨_, _root_.Manifold.trans_continuousLinearEquiv_mem_maximalAtlas he R, k,
    by simpa using hpe, (congrArg R hep).trans (map_zero R), fun x hx => ?_⟩
  have hx' : x ∈ e.source := by simpa using hx
  refine ⟨(hform x hx').1.trans ?_, ?_⟩
  · refine congrArg (f p + ·) ((Equiv.sum_comp σ fun i => ε i * e x i ^ 2).symm.trans ?_)
    exact Finset.sum_congr rfl fun i _ => by rw [← hk i, ← hR]; rfl
  · refine (mfderiv_comp_apply x R.differentiableAt.mdifferentiableAt
      (hd.mdifferentiableAt hx') (X x)).trans ?_
    rw [mfderiv_eq_fderiv, R.fderiv, (hform x hx').2]
    refine PiLp.ext fun i => ?_
    change R (WithLp.toLp 2 fun i => 2 * ε i * e x i) i = 2 * _ * R (e x) i
    rw [hR, hR, ← hk i]

section Splitting

variable {w : Fin 3 → ℝ}

/-- The constant `-1` is a splitting of `∑ wᵢ xᵢ²` when at most one weight is negative: the
only critical point is then low, and the surface is empty. -/
theorem isSplitting_neg_one (hw : ∀ i, w i = 1 ∨ w i = -1) (hi : {i | w i < 0}.ncard ≤ 1) :
    IsSplitting (quad w) (fun x => grad w x) (fun _ => -1) :=
  ⟨isPseudoGradient_quad hw, contMDiff_const, fun x hx => by norm_num at hx,
    fun p _ _ => by norm_num, fun p hp h2 => by
      obtain rfl := (isCriticalPoint_quad_iff _
        (fun i => by rcases hw i with h | h <;> simp [h]) p).1 hp
      rw [morseIndexB_quad] at h2
      omega⟩

/-- The saddle of index one is low. -/
theorem isSplitting_saddle :
    IsSplitting (quad ![-1, 1, 1]) (fun x => grad ![-1, 1, 1] x) (fun _ => -1) := by
  refine isSplitting_neg_one (fun i => by fin_cases i <;> simp) ?_
  rw [Set.ncard_le_one]
  intro a ha b hb
  fin_cases a <;> fin_cases b <;> simp at ha hb ⊢ <;> norm_num at *

/-- The saddle of index two is high: `-1` is not a splitting of it. -/
theorem not_isSplitting_highSaddle :
    ¬IsSplitting (quad ![-1, -1, 1]) (fun x => grad ![-1, -1, 1] x) (fun _ => -1) := by
  intro h
  have hw : ∀ i, (![-1, -1, 1] : Fin 3 → ℝ) i ≠ 0 := fun i => by fin_cases i <;> simp
  have hpos := h.pos_of_two_le_index 0 ((isCriticalPoint_quad_iff _ hw 0).2 rfl) (by
    rw [morseIndexB_quad]
    exact (Set.one_lt_ncard (Set.toFinite _)).2 ⟨0, by norm_num, 1, by norm_num, by decide⟩)
  norm_num at hpos

/-- The saddle of index one lies on the negative side: `1` is not a splitting of it. -/
theorem not_isSplitting_saddle_above :
    ¬IsSplitting (quad ![-1, 1, 1]) (fun x => grad ![-1, 1, 1] x) (fun _ => 1) := by
  intro h
  have hw : ∀ i, (![-1, 1, 1] : Fin 3 → ℝ) i ≠ 0 := fun i => by fin_cases i <;> simp
  have hneg := h.neg_of_index_le_one 0 ((isCriticalPoint_quad_iff _ hw 0).2 rfl) (by
    rw [morseIndexB_quad, Set.ncard_le_one]
    intro a ha b hb
    fin_cases a <;> fin_cases b <;> simp at ha hb ⊢ <;> norm_num at *)
  norm_num at hneg

/-- Example with a non-empty surface: the unit sphere splits `∑ xᵢ²`. -/
theorem isSplitting_sphere :
    IsSplitting (quad fun _ : Fin 3 => (1 : ℝ)) (fun x => grad (fun _ => 1) x)
      (fun x => quad (fun _ => 1) x - 1) := by
  refine ⟨isPseudoGradient_quad fun _ => .inl rfl,
    ((contDiff_quad _).sub contDiff_const).contMDiff, fun x hx => ?_, fun p hp _ => ?_,
    fun p hp h2 => ?_⟩
  · rw [mfderiv_eq_fderiv, fderiv_sub_const]
    refine (fderiv_quad_apply _ x (grad (fun _ => 1) x)).symm ▸
      fderiv_quad_grad_pos _ (fun _ => one_ne_zero) fun h0 => ?_
    simp [h0, quad_apply] at hx
  · obtain rfl := (isCriticalPoint_quad_iff _ (fun _ => one_ne_zero) p).1 hp
    simp [quad_apply]
  · obtain rfl := (isCriticalPoint_quad_iff _ (fun _ => one_ne_zero) p).1 hp
    simp [morseIndexB_quad, not_lt.2 zero_le_one] at h2

/-- The zero field has no splitting, even for a function whose only critical point is a minimum:
a splitting is of a pseudo-gradient. -/
theorem not_isSplitting_zeroField :
    ¬IsSplitting (quad fun _ : Fin 3 => (1 : ℝ)) (fun _ => 0) (fun _ => -1) := by
  intro h
  have hpos := h.isPseudoGradient.pos (EuclideanSpace.single 0 1) (by
    rw [isCriticalPoint_quad_iff _ (fun _ => one_ne_zero)]; simp)
  rw [map_zero] at hpos
  exact lt_irrefl _ hpos

/-- Two concentric spheres do not split `∑ xᵢ²`: the outer one is crossed backwards. -/
theorem not_isSplitting_twoSpheres :
    ¬IsSplitting (quad fun _ : Fin 3 => (1 : ℝ)) (fun x => grad (fun _ => 1) x)
      (fun x => (quad (fun _ => 1) x - 1) * (4 - quad (fun _ => 1) x)) := by
  intro h
  have hq : quad (fun _ : Fin 3 => (1 : ℝ)) (EuclideanSpace.single 0 2) = 4 := by
    norm_num [quad_apply, Fin.sum_univ_three]
  have hpos := h.pos (EuclideanSpace.single 0 2) (by simp [hq])
  have hd := ((contDiff_quad (fun _ : Fin 3 => (1 : ℝ))).differentiable (by simp)
    (EuclideanSpace.single 0 2)).hasFDerivAt
  rw [mfderiv_eq_fderiv, ((hd.sub_const 1).fun_mul (hd.const_sub 4)).fderiv] at hpos
  replace hpos : (0 : ℝ) < _ := hpos
  have hv : fderiv ℝ (quad fun _ : Fin 3 => (1 : ℝ)) (EuclideanSpace.single 0 2)
      (grad (fun _ => 1) (EuclideanSpace.single 0 2)) = 16 := by
    rw [fderiv_quad_apply]; norm_num [Fin.sum_univ_three]
  replace hpos : (0 : ℝ) < ((_ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) + _) _ := hpos
  simp only [add_apply, smul_apply, neg_apply, smul_eq_mul, hq] at hpos
  erw [hv] at hpos
  norm_num at hpos

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {f h : M → ℝ} {X : ∀ x : M, TangentSpace (𝓡 3) x}

/-- The zero level of a splitting is a regular level. -/
theorem IsSplitting.mfderiv_ne_zero (hh : IsSplitting f X h) {x : M} (hx : h x = 0) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0 := fun h0 => by
  have := hh.pos x hx
  rw [h0] at this
  exact lt_irrefl _ this

/-- No critical point lies on a splitting. -/
theorem IsSplitting.ne_zero_of_isCriticalPoint (hh : IsSplitting f X h)
    {p : M} (hp : IsCriticalPoint (𝓡 3) f p) : h p ≠ 0 := fun h0 => by
  have := hh.pos p h0
  rw [hh.isPseudoGradient.eq_zero p hp, map_zero] at this
  exact lt_irrefl _ this

/-- The negative side contains exactly the critical points of index at most one. -/
theorem IsSplitting.neg_iff (hh : IsSplitting f X h) {p : M} (hp : IsCriticalPoint (𝓡 3) f p) :
    h p < 0 ↔ morseIndexB (𝓡 3) f p ≤ 1 :=
  ⟨fun h0 => not_lt.1 fun h2 => lt_asymm h0 (hh.pos_of_two_le_index p hp h2),
    hh.neg_of_index_le_one p hp⟩

/-- A level of `f` above the critical points of index at most one and below all others is a
splitting, as for a self-indexing function: the surface is then a regular level of `f`. -/
theorem IsPseudoGradient.isSplitting_sub_const (hX : IsPseudoGradient 3 f X) {c : ℝ}
    (hlow : ∀ p, IsCriticalPoint (𝓡 3) f p → morseIndexB (𝓡 3) f p ≤ 1 → f p < c)
    (hhigh : ∀ p, IsCriticalPoint (𝓡 3) f p → 2 ≤ morseIndexB (𝓡 3) f p → c < f p) :
    IsSplitting f X fun x => f x - c := by
  refine ⟨hX, (contDiff_id.sub contDiff_const).comp_contMDiff hX.isMorseFunction.contMDiff,
    fun x hx => ?_,
    fun p hp hi => sub_neg.2 (hlow p hp hi), fun p hp hi => sub_pos.2 (hhigh p hp hi)⟩
  have hnc : ¬IsCriticalPoint (𝓡 3) f x := fun hc => by
    rcases le_or_gt (morseIndexB (𝓡 3) f x) 1 with hi | hi
    · linarith [hlow x hc hi]
    · linarith [hhigh x hc hi]
  have hd := ((hX.isMorseFunction.contMDiff.mdifferentiable (by simp) x).hasMFDerivAt).sub
    (hasMFDerivAt_const c x)
  erw [hd.mfderiv, sub_zero]
  exact hX.pos x hnc

/-- An orbit crosses a splitting at most once, from the negative to the positive side. -/
theorem IsSplitting.sign_along_integralCurve (hh : IsSplitting f X h) {γ : ℝ → M}
    (hγ : IsMIntegralCurve γ X) {t₀ : ℝ} (h₀ : h (γ t₀) = 0) :
    (∀ t, t₀ < t → 0 < h (γ t)) ∧ ∀ t, t < t₀ → h (γ t) < 0 := by
  have hd : ∀ t, HasDerivAt (h ∘ γ) (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (γ t) (X (γ t)) : ℝ) t := fun t => by
    have hc := ((hh.contMDiff.mdifferentiable (by simp) (γ t)).hasMFDerivAt.comp t (hγ t))
    rw [hasMFDerivAt_iff_hasFDerivAt] at hc
    let L : ℝ →L[ℝ] ℝ := (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (γ t)).comp
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X (γ t)))
    have hL : HasFDerivAt (h ∘ γ) L t := hc
    have hder : HasDerivAt (h ∘ γ) (L 1) t := hL.hasDerivAt
    rwa [show L 1 = (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (γ t) (X (γ t)) : ℝ) from
      congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (γ t)) (one_smul ℝ (X (γ t)))] at hder
  exact sign_of_deriv_pos_at_zeros
    (continuous_iff_continuousAt.2 fun t => (hd t).continuousAt)
    (fun t ht => ⟨_, hh.pos (γ t) ht, hd t⟩) h₀

/-- An orbit from a critical point of index at most one to one of index at least two crosses a
splitting exactly once. -/
theorem IsSplitting.existsUnique_crossing (hh : IsSplitting f X h) {γ : ℝ → M}
    (hγ : IsMIntegralCurve γ X) {a b : M} (ha : IsCriticalPoint (𝓡 3) f a)
    (hai : morseIndexB (𝓡 3) f a ≤ 1) (hb : IsCriticalPoint (𝓡 3) f b)
    (hbi : 2 ≤ morseIndexB (𝓡 3) f b) (hbot : Tendsto γ atBot (𝓝 a))
    (htop : Tendsto γ atTop (𝓝 b)) : ∃! t, h (γ t) = 0 := by
  have hc : Continuous h := hh.contMDiff.continuous
  obtain ⟨s, hs⟩ := (((hc.tendsto a).comp hbot).eventually
    (gt_mem_nhds (hh.neg_of_index_le_one a ha hai))).exists
  obtain ⟨u, hu⟩ := (((hc.tendsto b).comp htop).eventually
    (lt_mem_nhds (hh.pos_of_two_le_index b hb hbi))).exists
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge (hc.comp hγ.continuous)
    ⟨s, le_of_lt hs⟩ ⟨u, le_of_lt hu⟩
  refine ⟨t, ht, fun t' ht' => ?_⟩
  have hsign := hh.sign_along_integralCurve hγ ht
  rcases lt_trichotomy t' t with hlt | heq | hgt
  · exact absurd ht' (hsign.2 t' hlt).ne
  · exact heq
  · exact absurd ht' (hsign.1 t' hgt).ne'

end Splitting

end Export.Manifold

end
