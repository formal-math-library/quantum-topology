/-
Kernel vectors near glued solutions concentrate on the velocity of the trajectory.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.HomotopyTerm
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedFieldsAfter
import Canon.InstantonFloer.Closed.Proofs.Gluing.IndexOnePiece
import Canon.InstantonFloer.Closed.Proofs.Gluing.RegularAdjoint
import Canon.InstantonFloer.Closed.Proofs.Gluing.SectionPoint
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.KernelProportional

/-!
# Kernel vectors near glued solutions

Along paths near long spliced ones the linearised equation in an order is bounded below by one
functional.  The velocity of the piece with a line of kernel, cut off slowly around its centre,
solves it approximately and a kernel vector exactly.  So on each window about the centre the
kernel vector is near a nonzero multiple of the velocity, in both slots.

* `FarTopology.InstantonClosed.isWeakPath_embed_movingField`: the equation in an order.
* `FarTopology.InstantonClosed.exists_norm_apply_le_embed_frameFields`: the supremum.
* `FarTopology.InstantonClosed.exists_kernel_fields`: the fields of kernel vectors.
* `FarTopology.InstantonClosed.eventually_kernel_near_velocity`: the concentration.
-/

open Set Filter Topology UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

/-- The linearised terms at two near points are near. -/
theorem norm_linearisedTerm_sub_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {φ : X → X}
    {Λ : X →L[ℝ] X →L[ℝ] X} {k r : ℝ}
    (h : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖fderiv ℝ φ x - fderiv ℝ φ y‖ ≤ k * ‖x - y‖ ∧ ‖Λ x - Λ y‖ ≤ k * ‖x - y‖)
    {p x : X} (hp : ‖p‖ ≤ r) (hpx : ‖p + x‖ ≤ r) :
    ‖-(fderiv ℝ φ (p + x) + Λ (p + x)) - -(fderiv ℝ φ p + Λ p)‖ ≤ 2 * k * ‖x‖ := by
  obtain ⟨h1, h2⟩ := h p (p + x) hp hpx
  rw [sub_add_cancel_left, norm_neg] at h1 h2
  rw [neg_sub_neg, add_sub_add_comm, mul_assoc, two_mul]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}

variable [CompactSpace M] [T2Space M]

/-- **The equation of a path of pairs in an order.** -/
theorem isWeakPath_embed_movingField (H : Homotopy P π P' π') {A : ℝ → Form M}
    (hA : ∀ t, IsConnection (A t)) {n : ℕ}
    {B₀ B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hB₀ : ∀ t (v : PairFields e), B₀ t (v : Completion (PairFields e)) =
      (homotopyTerm H t (hA t) v : Completion (PairFields e)))
    (hB : ∀ t (v : PairFields e), B t ((trivialScale e).embed n v) =
      (trivialScale e).embed n (homotopyTerm H t (hA t) v))
    {u w : smoothPaths M}
    (hw : ∀ t, H.linearizedOperator A (u : PairPath M) t = (w : PairPath M) t) :
    IsWeakPath toCompletion (movingOrderHessian e H.frame n) B
      (fun t => (trivialScale e).embed n (movingField H w t))
      fun t => (trivialScale e).embed n (movingField H u t) := by
  refine (isWeakPath_orderOperator_iff (trivialScale e)
    (inclusion_pow_apply_of_embed hB₀ hB)).2 ?_
  simp only [inclusion_pow_embed_self]
  rw [← movingHessian_eq_comp_neg]
  exact isWeakPath_movingField H hA hB₀ hw

variable [ConnectedSpace M]

/-- From the second order the norm of a field read in another frame bounds its values. -/
theorem exists_norm_apply_le_embed_frameFields {n : ℕ} (hn : 2 ≤ n) (f : OrientedFrame o) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : PairFields f) x,
      ‖q x‖ ≤ C * ‖(trivialScale e).embed n (frameFields e f q)‖ := by
  obtain ⟨Y, hY, hD⟩ := exists_extendedHessianEnd_eq_systemApply (e := e)
    (isConnection_trivial (M := M))
  obtain ⟨a, ha, hle⟩ := exists_jetNorm_le_norm_shiftEquiv_pow inner_imaginarySymbol
    imaginarySymbol_clifford hY hD (trivialScale e) n
  obtain ⟨Cs, hCs, hsup⟩ := exists_norm_foldr_le_jetNorm (V := imaginaryValues) e.isFrame
    finrank_euclideanSpace_fin
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn
    ((contMDiff_rootDensity e f).continuous.inv₀ fun x =>
      (rootDensity_pos e f x).ne').continuousOn
  refine ⟨|K| * (Cs * a), by positivity, fun q x => ?_⟩
  rw [show q x = (rootDensity e f x)⁻¹ • frameFields e f q x by
      rw [frameFields_apply, inv_smul_smul₀ (rootDensity_pos e f x).ne'],
    norm_smul, mul_assoc]
  refine mul_le_mul ((hK x (mem_univ x)).trans (le_abs_self K)) ?_ (norm_nonneg _) (abs_nonneg K)
  rw [SolvableOperator.norm_embed, mul_assoc]
  exact (hsup [] _ (frameFields e f q).contMDiff x).trans
    (mul_le_mul_of_nonneg_left ((jetNorm_mono (by simpa using hn) _).trans (hle _)) hCs)

/-- The fields of a decaying section are a bounded path in an order. -/
theorem exists_fieldPath (H : Homotopy P π P' π') (n : ℕ) {u : smoothPaths M}
    (hu : (u : PairPath M) ∈ sections e) :
    ∃ x : ℝ →ᵇ Completion (PairFields e),
      ∀ t, x t = (trivialScale e).embed n (movingField H u t) := by
  have h := (isBddPairPath_iff_pathPairFields (e := e) (F := H.frame) H.smooth_frame (a := 1)
    (fun t ht => by rw [H.frame_left t (by linarith), H.frame_left (-1) (by norm_num)])
    (fun t ht => by rw [H.frame_right t ht, H.frame_right 1 le_rfl]) (fun _ => (0 : ℝ)) u).1
      (by simpa using isBddPairPath_of_mem_sections hu) n 0
  obtain ⟨C, hC⟩ := h.exists_bound
  exact ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ h.continuous C hC, fun t => by
    simp [pathPairFields, movingField]⟩

/-- **The values at a time with a given frame** are bounded by the fields in an order. -/
theorem exists_norm_reading_le (H : Homotopy P π P' π') {n : ℕ} (hn : 2 ≤ n) (f : OrientedFrame o) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : Form M) (hV : IsConnection V),
      ∀ (w : smoothPaths M) (t l : ℝ), H.frame t = f → ∀ y,
        ‖((w : PairPath M) t).1 y‖ ≤ C * ‖(trivialScale e).embed n (movingField H w t) -
          l • (trivialScale e).embed n (frameFields e f (formField f V hV))‖ ∧
        ∀ i, ‖((w : PairPath M) t).2 i y - l • V i y‖ ≤
          C * ‖(trivialScale e).embed n (movingField H w t) -
            l • (trivialScale e).embed n (frameFields e f (formField f V hV))‖ := by
  obtain ⟨C, hC, hsup⟩ := exists_norm_apply_le_embed_frameFields (e := e) hn f
  refine ⟨C, hC, fun V hV w t l hf y => ?_⟩
  subst hf
  obtain ⟨h1, h2⟩ := norm_toPair_le
    (smoothField (H.frame t) w t - l • formField (H.frame t) V hV) y
  have hd := hsup (smoothField (H.frame t) w t - l • formField (H.frame t) V hV) y
  simp only [map_sub, map_smul] at hd h1 h2
  simp only [toPair_smoothField, toPair_formField, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
    Prod.smul_snd, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_zero, sub_zero] at h1 h2
  exact ⟨h1.trans hd, fun i => (h2 i).trans hd⟩

variable (H : Homotopy P π P' π') {n : ℕ}
  {Φ : ℝ → Completion (PairFields e) → Completion (PairFields e)}
  {Λ : ℝ → Completion (PairFields e) →L[ℝ]
    Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
  (hΦd : ∀ t, Differentiable ℝ (Φ t)) (hΦc : Continuous (Function.uncurry Φ))
  (hΦD : Continuous (Function.uncurry fun t => fderiv ℝ (Φ t))) (hΛc : Continuous Λ)
  (hΦb : ∀ r, ∃ k, 0 ≤ k ∧ ∀ t x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
    ‖Φ t x - Φ t y‖ ≤ k * ‖x - y‖ ∧ ‖fderiv ℝ (Φ t) x - fderiv ℝ (Φ t) y‖ ≤ k * ‖x - y‖ ∧
      ‖Λ t x - Λ t y‖ ≤ k * ‖x - y‖)
  (hΦ : ∀ t u, Φ t ((trivialScale e).embed n u) = (trivialScale e).embed n
    (movingTerm e H.frame H.smooth_frame (fun s _ hb => isConnection_baseGradient H s hb) t u))
  (hdΦ : ∀ t (b : Form M) (hb : IsConnection b) (v : PairFields e),
    fderiv ℝ (Φ t)
        ((trivialScale e).embed n (frameFields e (H.frame t) (formField (H.frame t) b hb)))
        ((trivialScale e).embed n v) +
      Λ t ((trivialScale e).embed n (frameFields e (H.frame t) (formField (H.frame t) b hb)))
        ((trivialScale e).embed n v) =
    -(trivialScale e).embed n (homotopyTerm H t hb v))

include hΦc hΦD hΛc hΦb hΦ hdΦ in
/-- **The fields of the kernel vectors along a path with ends** solve in an order the homogeneous
equation of the linearised field at the fields of the path. -/
theorem exists_kernel_fields {α γ : Form M} (hα : IsConnection α) (hγ : IsConnection γ)
    {S : ℝ → Form M} (hS : IsEndPath e α γ S) {P₀ : ℝ →ᵇ Completion (PairFields e)}
    (hP₀ : ∀ t h, P₀ t = (trivialScale e).embed n
      (frameFields e (H.frame t) (formField (H.frame t) (S t) h))) :
    ∃ B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      (∀ t, B t = -(fderiv ℝ (Φ t) (P₀ t) + Λ t (P₀ t))) ∧
      ∀ w ∈ sections e, w ≠ 0 → H.linearizedOperator S w = 0 →
        ∃ (wp : smoothPaths M) (vw : ℝ →ᵇ Completion (PairFields e)),
          (wp : PairPath M) = w ∧ vw ≠ 0 ∧
          (∀ t, vw t = (trivialScale e).embed n (movingField H wp t)) ∧
          IsWeakPath toCompletion (movingOrderHessian e H.frame n) B
            (0 : ℝ →ᵇ Completion (PairFields e)) vw := by
  obtain ⟨hr, hl⟩ := eq_of_movingTerm_values H hΦc hΦ
  obtain ⟨B, hB⟩ := exists_movingPieceTerm hΦD hΛc hΦb (a := 1) hr
    (fun t ht => (hl t (by linarith)).trans (hl (-1) (by norm_num)).symm) P₀
  obtain ⟨B₀, hB₀⟩ := exists_isZeroOrderPath_homotopyTerm H hS.1 hS.2.1 hS.2.2.1 hS.2.2.2 hα hγ
  refine ⟨B, hB, fun w hw hne hker => ?_⟩
  let wp : smoothPaths M := ⟨w, ⟨hw.1, hw.2.1⟩, hw.2.2.1⟩
  obtain ⟨vw, hvw⟩ := exists_fieldPath H n (u := wp) hw
  refine ⟨wp, vw, rfl, fun h0 => hne (funext fun t => ?_), hvw, ?_⟩
  · have hz : movingField H wp t = 0 := SolvableOperator.embed_injective _ n
      ((hvw t).symm.trans ((congrFun (congrArg DFunLike.coe h0) t).trans (map_zero _).symm))
    rw [show w t = (wp : PairPath M) t from rfl, ← toPair_smoothField (e := H.frame t) wp t,
      (frameFields e (H.frame t)).map_eq_zero_iff.1 hz, map_zero]
    rfl
  · rw [show ⇑vw = _ from funext hvw, show ⇑(0 : ℝ →ᵇ Completion (PairFields e)) =
      fun t => (trivialScale e).embed n (movingField H (0 : smoothPaths M) t) from
        funext fun t => by simp [movingField]]
    exact isWeakPath_embed_movingField H hS.1 hB₀.apply_coe (fun t z => by
      rw [hB, hP₀ t (hS.1 t), neg_apply, add_apply, hdΦ t _ (hS.1 t) z, neg_neg]) fun t => by
        rw [show H.linearizedOperator S (wp : PairPath M) = 0 from hker]; rfl

include hΦc hΦD hΛc hΦb hΦ hdΦ in
/-- **Kernel vectors concentrate on the velocity.**  Let the fields of the paths `S T` come near
those of the piece about the moving centre, let the linearised equation in an order along them be
bounded below by one functional, and let `k` be the fields of the forms `V` and solve the
linearised equation of the piece.  Then on each window about the centre the kernel vectors along
`S T` are near nonzero multiples of `V`, in both slots. -/
theorem eventually_kernel_near_velocity (hn : 2 ≤ n) {f : OrientedFrame o}
    {A₁ : PairFields e →ₗ[ℝ] Completion (PairFields e)}
    {B₁ : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    {k p₁ : ℝ →ᵇ Completion (PairFields e)} {V : ℝ → Form M} (hV : ∀ s, IsConnection (V s))
    (hk0 : k ≠ 0) (hk : IsWeakPath toCompletion (fun _ => A₁) B₁ 0 k)
    (hkV : ∀ s, k s = (trivialScale e).embed n (frameFields e f (formField f (V s) (hV s))))
    {r₀ : ℝ} (hB₁ : ∀ s, B₁ s = -(fderiv ℝ (Φ r₀) (p₁ s) + Λ r₀ (p₁ s))) {a : ℝ → ℝ}
    (hwin : ∀ L, ∀ᶠ T in atTop, ∀ s, |s - a T| ≤ L → H.frame s = f ∧
      movingOrderHessian e H.frame n s = A₁ ∧ Φ s = Φ r₀ ∧ Λ s = Λ r₀)
    {α : Form M} (hα : IsConnection α) {S : ℝ → ℝ → Form M}
    {P₀ : ℝ → ℝ →ᵇ Completion (PairFields e)}
    (hS : ∀ᶠ T in atTop, (∃ γ, IsConnection γ ∧ IsEndPath e α γ (S T)) ∧
      ∀ t h, P₀ T t = (trivialScale e).embed n
        (frameFields e (H.frame t) (formField (H.frame t) (S T t) h)))
    (hPp : ∀ L, ∀ η > 0, ∀ᶠ T in atTop, ∀ s, |s - a T| ≤ L → ‖P₀ T s - p₁ (s - a T)‖ ≤ η)
    {c : ℝ} {Q : ℝ → (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] ℝ}
    (hest : ∀ᶠ T in atTop,
      ∀ B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      (∀ s, B s = -(fderiv ℝ (Φ s) (P₀ T s) + Λ s (P₀ T s))) →
      ∀ g v : ℝ →ᵇ Completion (PairFields e),
        IsWeakPath toCompletion (movingOrderHessian e H.frame n) B g v →
        ‖v‖ ≤ c * (‖g‖ + ‖Q T v‖))
    (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∀ w ∈ sections e, w ≠ 0 → H.linearizedOperator (S T) w = 0 →
      ∃ l : ℝ, l ≠ 0 ∧ ∀ s ∈ Icc (-r) r, ∀ y, ‖(w (a T + s)).1 y‖ ≤ ε * |l| ∧
        ∀ i, ‖(w (a T + s)).2 i y - l • V s i y‖ ≤ ε * |l| := by
  obtain ⟨Cf, hCf, hread⟩ := exists_norm_reading_le H hn f
  obtain ⟨η, hη, L, hprop⟩ := exists_proportional_window (c := c) (r := r) hk0 hk
    (ε := ε / (Cf + 1)) (by positivity)
  obtain ⟨k₂, hk₂, hlip⟩ := hΦb (‖p₁‖ + 1)
  have hη₁ : 0 < min 1 (η / (2 * k₂ + 1)) := lt_min one_pos (by positivity)
  filter_upwards [hwin L, hwin |r|, hPp L _ hη₁, hS, hest] with T hwinT hwinR hPT ⟨⟨γ, hγ, hST⟩,
    hP₀⟩ hestT w hw hne hker
  obtain ⟨B, hB, hBk⟩ := exists_kernel_fields H hΦc hΦD hΛc hΦb hΦ hdΦ hα hγ hST hP₀
  obtain ⟨wp, vw, rfl, hvw0, hvw, hqw⟩ := hBk w hw hne hker
  have hnear : ∀ s, |s - a T| ≤ L →
      movingOrderHessian e H.frame n s = A₁ ∧ ‖B s - B₁ (s - a T)‖ ≤ η := fun s hs => by
    obtain ⟨-, hA, hΦs, hΛs⟩ := hwinT s hs
    refine ⟨hA, ?_⟩
    have key := norm_linearisedTerm_sub_le (fun y z hy hz => (hlip r₀ y z hy hz).2)
      (x := P₀ T s - p₁ (s - a T))
      ((p₁.norm_coe_le_norm (s - a T)).trans (le_add_of_nonneg_right zero_le_one))
      ((norm_add_le _ _).trans (add_le_add (p₁.norm_coe_le_norm _)
        ((hPT s hs).trans (min_le_left _ _))))
    rw [add_sub_cancel (p₁ (s - a T)) (P₀ T s), ← hB₁] at key
    rw [hB s, hΦs, hΛs]
    refine key.trans ?_
    refine (mul_le_mul_of_nonneg_left ((hPT s hs).trans (min_le_right _ _))
      (by positivity)).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨l, hl0, hwl⟩ := hprop (a T) _ B (Q T) 0 vw hnear (hestT B hB) hqw hvw0
    (by rw [norm_zero]; positivity)
  refine ⟨l, hl0, fun s hs y => ?_⟩
  have hfr : H.frame (a T + s) = f := (hwinR (a T + s) (by
    rw [add_sub_cancel_left]; exact (abs_le.2 ⟨hs.1, hs.2⟩).trans (le_abs_self r))).1
  obtain ⟨h1, h2⟩ := (hread (V s) (hV s)) wp (a T + s) l hfr y
  rw [← hvw, ← hkV] at h1 h2
  have hle : Cf * ‖vw (a T + s) - l • k s‖ ≤ ε * |l| := by
    refine (mul_le_mul (le_add_of_nonneg_right zero_le_one) (hwl s hs) (norm_nonneg _)
      (by positivity)).trans_eq ?_
    field_simp
  exact ⟨h1.trans hle, fun i => (h2 i).trans hle⟩

end FarTopology.InstantonClosed

end
