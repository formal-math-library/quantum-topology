import Canon.CobordismGeneral.FramedFunctions.Proofs.ConvexRidge
import Canon.CobordismGeneral.FramedFunctions.Proofs.Euclidean.FiniteOrder
import Canon.CobordismGeneral.FramedFunctions.Proofs.ImplicitGraph
import Canon.CobordismGeneral.FramedFunctions.Proofs.Lips.AxisMove
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The lips at one point of an axis

Near a point of an axis at which the third derivative along the first vector does not vanish and
the Hessian is positive on the vectors already treated, the fold equations `∂₁₁f = 0` and
`∂_w f = 0` of every nearby family have at most one solution over each value of the other
coordinates.  On this graph a small move `x₁ P(z)` makes `∂₁f` of finite order along `v` without
changing the fold equations, and a function of `z` convex along `v` on its zeros makes the points
of the axis good.

## Main results

* `CobordismGeneral.FramedFunctions.exists_lipsBox`: one box.
* `CobordismGeneral.FramedFunctions.exists_axisMove`: one axis.
-/

open Set Filter Metric Module Canon.Bordism
open CobordismLow.DimensionTwo (lieIter)
open scoped ContDiff Topology

noncomputable section

namespace CobordismGeneral.FramedFunctions

section Graph

variable {Y Z F : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {P : Type} [TopologicalSpace P]

/-- **The zeros in a strip.** If on a product of a convex open set and an open set the derivatives
along the first variable are near one invertible map, the zeros form a graph over an open set,
smooth along the fibres. -/
theorem exists_graph_of_near_equiv [CompleteSpace F] {G : (Y × Z) × P → F}
    {U : Set ((Y × Z) × P)} (hU : IsOpen U) (hG : IsSmoothAlongFibres G U) {B : Set Y}
    (hB : IsOpen B) (hBc : Convex ℝ B) {V : Set (Z × P)} (hV : IsOpen V)
    (hsub : ∀ y ∈ B, ∀ w ∈ V, ((y, w.1), w.2) ∈ U) (A : Y ≃L[ℝ] F) {κ : ℝ}
    (hκ : κ * ‖(A.symm : F →L[ℝ] Y)‖ < 1)
    (hnear : ∀ y ∈ B, ∀ w ∈ V, ‖firstDeriv G ((y, w.1), w.2) - A‖ ≤ κ) :
    ∃ (D : Set (Z × P)) (η : Z × P → Y), IsOpen D ∧ D ⊆ V ∧ IsSmoothAlongFibres η D ∧
      MapsTo η D B ∧ (∀ w ∈ D, G ((η w, w.1), w.2) = 0) ∧
      ∀ y ∈ B, ∀ w ∈ V, G ((y, w.1), w.2) = 0 → w ∈ D ∧ y = η w := by
  classical
  -- a map near the invertible one is bounded below
  have hlow : ∀ (L : Y →L[ℝ] F), ‖L - A‖ ≤ κ → ∀ x, L x = 0 → x = 0 := fun L hL x hx ↦ by
    by_contra hne
    have h₁ : ‖A x‖ ≤ κ * ‖x‖ := by
      simpa [hx] using (L - (A : Y →L[ℝ] F)).le_of_opNorm_le hL x
    have h₂ : ‖x‖ ≤ ‖(A.symm : F →L[ℝ] Y)‖ * ‖A x‖ := by
      simpa using (A.symm : F →L[ℝ] Y).le_opNorm (A x)
    nlinarith [norm_pos_iff.2 hne, mul_le_mul_of_nonneg_left h₁
      (norm_nonneg (A.symm : F →L[ℝ] Y))]
  have huniq : ∀ w ∈ V, ∀ y ∈ B, ∀ y' ∈ B, G ((y, w.1), w.2) = 0 → G ((y', w.1), w.2) = 0 →
      y' = y := by
    intro w hw y hy y' hy' h h'
    have hd : ∀ x ∈ B, HasFDerivWithinAt (fun x ↦ G ((x, w.1), w.2))
        (firstDeriv G ((x, w.1), w.2)) B x := fun x hx ↦
      (HasFDerivAt.comp (g := fun e ↦ G (e, w.2)) x
        (hG.hasFDerivAt (q := ((x, w.1), w.2)) (hsub x hx w hw))
        (hasFDerivAt_prodMk_left x w.1)).hasFDerivWithinAt
    have h₁ := hBc.norm_image_sub_le_of_norm_hasFDerivWithin_le' hd
      (fun x hx ↦ hnear x hx w hw) hy hy'
    rw [h, h', sub_zero, zero_sub, norm_neg] at h₁
    have h₂ : ‖y' - y‖ ≤ ‖(A.symm : F →L[ℝ] Y)‖ * ‖A (y' - y)‖ := by
      simpa using (A.symm : F →L[ℝ] Y).le_opNorm (A (y' - y))
    by_contra hne
    have h₃ : ‖A (y' - y)‖ ≤ κ * ‖y' - y‖ := h₁
    nlinarith [norm_pos_iff.2 (sub_ne_zero.2 hne), mul_le_mul_of_nonneg_left h₃
      (norm_nonneg (A.symm : F →L[ℝ] Y))]
  set D : Set (Z × P) := {w | w ∈ V ∧ ∃ y ∈ B, G ((y, w.1), w.2) = 0}
  set η : Z × P → Y := fun w ↦ if h : ∃ y ∈ B, G ((y, w.1), w.2) = 0 then h.choose else 0
  have hη : ∀ w ∈ D, η w ∈ B ∧ G ((η w, w.1), w.2) = 0 := fun w hw ↦ by
    simp only [η, dif_pos hw.2]
    exact hw.2.choose_spec
  have hloc : ∀ w ∈ D, ∃ N, IsOpen N ∧ w ∈ N ∧ N ⊆ D ∧ IsSmoothAlongFibres η N := by
    intro w hw
    obtain ⟨hyB, hy0⟩ := hη w hw
    set L := firstDeriv G ((η w, w.1), w.2)
    have hinj : Function.Injective L :=
      (injective_iff_map_eq_zero L).2 (hlow L (hnear _ hyB w hw.1))
    have := A.toLinearEquiv.finiteDimensional
    let A' : Y ≃L[ℝ] F := (LinearEquiv.ofBijective (L : Y →ₗ[ℝ] F) ⟨hinj,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        A.toLinearEquiv.finrank_eq).1 hinj⟩).toContinuousLinearEquiv
    obtain ⟨B', V', η', hB', hV', hyB', hwV', hη'w, hη's, -, -, hiff⟩ :=
      exists_implicitGraph hU hG (hsub _ hyB w hw.1) hy0 A' (by ext; rfl)
    set N := V ∩ (V' ∩ η' ⁻¹' (B ∩ B'))
    have hN : IsOpen N := hV.inter (hη's.continuousOn.isOpen_inter_preimage hV' (hB.inter hB'))
    have hzero : ∀ x ∈ N, G ((η' x, x.1), x.2) = 0 := fun x hx ↦
      (hiff _ hx.2.2.2 x hx.2.1).2 rfl
    have hND : N ⊆ D := fun x hx ↦ ⟨hx.1, η' x, hx.2.2.1, hzero x hx⟩
    refine ⟨N, hN, ⟨hw.1, hwV', ?_⟩, hND, (hη's.mono fun x hx ↦ hx.2.1).congr hN fun x hx ↦ ?_⟩
    · exact show η' w ∈ B ∩ B' by rw [hη'w]; exact ⟨hyB, hyB'⟩
    · exact huniq x hx.1 _ hx.2.2.1 _ (hη x (hND hx)).1 (hzero x hx) (hη x (hND hx)).2
  choose! N hN hwN hND hsm using hloc
  refine ⟨D, η, ?_, fun w hw ↦ hw.1, IsSmoothAlongFibres.of_local fun w hw ↦
      ⟨N w, hN w hw, hwN w hw, hsm w hw⟩, fun w hw ↦ (hη w hw).1, fun w hw ↦ (hη w hw).2,
    fun y hy w hw h ↦ ?_⟩
  · exact isOpen_iff_forall_mem_open.2 fun w hw ↦ ⟨N w, hND w hw, hN w hw, hwN w hw⟩
  · have hwD : w ∈ D := ⟨hw, y, hy, h⟩
    exact ⟨hwD, huniq w hw _ (hη w hwD).1 y hy (hη w hwD).2 h⟩

end Graph

variable {Y Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {P : Type} [TopologicalSpace P]

/-- The treated vectors without first coordinate. -/
abbrev treated : Y →L[ℝ] (ℝ × Y) × Z :=
  (ContinuousLinearMap.inl ℝ (ℝ × Y) Z).comp (ContinuousLinearMap.inr ℝ ℝ Y)

/-- The fold equations: the square of the first vector and the derivative on the treated
vectors without first coordinate. -/
def foldEquations (g : ((ℝ × Y) × Z) × P → ℝ) (q : ((ℝ × Y) × Z) × P) : ℝ × (Y →L[ℝ] ℝ) :=
  (fibreDeriv (fibreDeriv g) q first first, (fibreDeriv g q).comp treated)

variable {g h : ((ℝ × Y) × Z) × P → ℝ} {U : Set (((ℝ × Y) × Z) × P)}

/-- The fold equations are smooth along fibres. -/
theorem isSmoothAlongFibres_foldEquations (hU : IsOpen U) (hg : IsSmoothAlongFibres g U) :
    IsSmoothAlongFibres (foldEquations g) U :=
  ((CobordismLow.DimensionTwo.isSmoothAlongFibres_clm_apply
      (CobordismLow.DimensionTwo.isSmoothAlongFibres_clm_apply ((hg.fibreDeriv hU).fibreDeriv hU)
        (HigherBord.isSmoothAlongFibres_const first) hU)
      (HigherBord.isSmoothAlongFibres_const first) hU).prodMk
    (IsSmoothAlongFibres.comp_contDiff
      (g := ⇑((ContinuousLinearMap.compL ℝ Y ((ℝ × Y) × Z) ℝ).flip treated))
      (ContinuousLinearMap.contDiff (𝕜 := ℝ) _) (hg.fibreDeriv hU) hU))

/-- The derivative of the fold equations along a treated vector. -/
theorem firstDeriv_foldEquations (hU : IsOpen U) (hg : IsSmoothAlongFibres g U)
    {q : ((ℝ × Y) × Z) × P} (hq : q ∈ U) (a : ℝ × Y) :
    firstDeriv (foldEquations g) q a =
      (fibreDeriv (fibreDeriv (fibreDeriv g)) q (inner₁ a) first first,
        (fibreDeriv (fibreDeriv g) q (inner₁ a)).comp treated) := by
  have hd : HasFDerivAt (fun e ↦ foldEquations g (e, q.2)) _ q.1 :=
    (((((hg.fibreDeriv hU).fibreDeriv hU).hasFDerivAt hq).clm_apply
      (hasFDerivAt_const (first : (ℝ × Y) × Z) q.1)).clm_apply
        (hasFDerivAt_const (first : (ℝ × Y) × Z) q.1)).prodMk
      (((hg.fibreDeriv hU).hasFDerivAt hq).clm_comp
        (hasFDerivAt_const (treated : Y →L[ℝ] (ℝ × Y) × Z) q.1))
  change fibreDeriv (foldEquations g) q (inner₁ a) = _
  rw [show fibreDeriv (foldEquations g) q = _ from hd.fderiv]
  ext <;> simp

/-- A small change moves the derivatives of the fold equations little. -/
theorem norm_firstDeriv_foldEquations_sub_le (hU : IsOpen U) (hg : IsSmoothAlongFibres g U)
    {v : Z} {δ : ℝ} (hh : IsAxisSmall v δ h) {q : ((ℝ × Y) × Z) × P} (hq : q ∈ U) :
    ‖firstDeriv (foldEquations fun p ↦ g p + h p) q - firstDeriv (foldEquations g) q‖ ≤ δ := by
  have hhU := hh.smooth.mono (subset_univ U)
  refine ContinuousLinearMap.opNorm_le_bound _ (hh.nonneg q) fun a ↦ ?_
  rw [sub_apply, firstDeriv_foldEquations hU (g := fun p ↦ g p + h p) (hg.add hhU) hq,
    firstDeriv_foldEquations hU hg hq, fibreDeriv_three_add_eqOn hU hg hhU hq,
    fibreDeriv_two_add_eqOn hU hg hhU hq]
  simp only [add_apply, ContinuousLinearMap.add_comp, Prod.mk_sub_mk, add_sub_cancel_left,
    Prod.norm_mk, max_le_iff]
  refine ⟨?_, ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (hh.nonneg q) (norm_nonneg a)) fun w ↦ ?_⟩
  · simpa [Prod.norm_def] using hh.cubic_le q a ((1 : ℝ), (0 : Y)) ((1 : ℝ), (0 : Y))
  · refine (((fibreDeriv (fibreDeriv h) q (inner₁ a))).le_of_opNorm_le (hh.hessian_le q a) _).trans
      (le_of_eq ?_)
    simp [treated, Prod.norm_def]

/-- A sum of small changes. -/
theorem isAxisSmall_sum {v : Z} {ι : Type*} (t : Finset ι) {ε : ι → ℝ}
    {k : ι → ((ℝ × Y) × Z) × P → ℝ} (hk : ∀ i ∈ t, IsAxisSmall v (ε i) (k i)) :
    IsAxisSmall v (∑ i ∈ t, ε i) (fun q ↦ ∑ i ∈ t, k i q) := by
  classical
  induction t using Finset.induction with
  | empty => simpa using isAxisSmall_zero le_rfl
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hk i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hk j (Finset.mem_insert_of_mem hj))

/-- The second derivative along a vector is the Hessian on it. -/
theorem lieIter_two_eq {ψ : Z × P → ℝ} (hψ : IsSmoothAlongFibres ψ univ) (v : Z) (w : Z × P) :
    lieIter (fun _ ↦ v) ψ 2 w = fibreDeriv (fibreDeriv ψ) w v v := by
  change fderiv ℝ (fun z ↦ fibreDeriv ψ (z, w.2) v) w.1 v = _
  rw [(((hψ.fibreDeriv isOpen_univ).hasFDerivAt (q := w) trivial).clm_apply
    (hasFDerivAt_const v w.1)).fderiv]
  simp

/-- A function of `z` on an open set has there the Hessian of the function along `v`. -/
theorem hessian_of_eqOn_second {k : ((ℝ × Y) × Z) × P → ℝ} {ψ : Z × P → ℝ}
    (hψ : IsSmoothAlongFibres ψ univ) (hU : IsOpen U)
    (he : EqOn k (fun q ↦ ψ (q.1.2, q.2)) U) {q : ((ℝ × Y) × Z) × P} (hq : q ∈ U) (v : Z) :
    fibreDeriv (fibreDeriv k) q (0, v) (0, v) = fibreDeriv (fibreDeriv ψ) (q.1.2, q.2) v v := by
  rw [eqOn_fibreDeriv hU (eqOn_fibreDeriv hU he) hq]
  have h₁ : (fibreDeriv fun q : ((ℝ × Y) × Z) × P ↦ ψ (q.1.2, q.2)) =
      fun q ↦ (fibreDeriv ψ (q.1.2, q.2)).comp (ContinuousLinearMap.snd ℝ (ℝ × Y) Z) :=
    funext fun q ↦ (HasFDerivAt.comp (g := fun z ↦ ψ (z, q.2)) q.1
      (hψ.hasFDerivAt (q := (q.1.2, q.2)) trivial) hasFDerivAt_snd).fderiv
  have hd : HasFDerivAt (fun e : (ℝ × Y) × Z ↦
      (fibreDeriv ψ (e.2, q.2)).comp (ContinuousLinearMap.snd ℝ (ℝ × Y) Z)) _ q.1 :=
    (HasFDerivAt.comp (g := fun z ↦ fibreDeriv ψ (z, q.2)) q.1
      ((hψ.fibreDeriv isOpen_univ).hasFDerivAt (q := (q.1.2, q.2)) trivial)
      hasFDerivAt_snd).clm_comp (hasFDerivAt_const _ q.1)
  rw [h₁]
  have := DFunLike.congr_fun (DFunLike.congr_fun hd.fderiv (0, v)) (0, v)
  simpa [Canon.Bordism.fibreDeriv] using this

/-- A move `x₁ P(z) + ψ(z)` does not change the fold equations or the Hessian on treated vectors
and adds `P` to the derivative along the first vector. -/
theorem plateau_move {k : ((ℝ × Y) × Z) × P → ℝ} (hk : IsSmoothAlongFibres k univ)
    {Q ψ : Z × P → ℝ} (hQ : IsSmoothAlongFibres Q univ) (hψ : IsSmoothAlongFibres ψ univ)
    (hU : IsOpen U)
    (he : EqOn k (fun q ↦ q.1.1.1 * Q (q.1.2, q.2) + ψ (q.1.2, q.2)) U)
    {q : ((ℝ × Y) × Z) × P} (hq : q ∈ U) :
    fibreDeriv k q first = Q (q.1.2, q.2) ∧ (fibreDeriv k q).comp treated = 0 ∧
      ∀ a b : ℝ × Y, fibreDeriv (fibreDeriv k) q (inner₁ a) (inner₁ b) = 0 := by
  have hd : ∀ x ∈ U, ∀ b : ℝ × Y, fibreDeriv k x (inner₁ b) = b.1 * Q (x.1.2, x.2) := by
    intro x hx b
    rw [eqOn_fibreDeriv hU he hx]
    let π₂ := ContinuousLinearMap.snd ℝ (ℝ × Y) Z
    have h₁ : HasFDerivAt (fun e : (ℝ × Y) × Z ↦ e.1.1 * Q (e.2, x.2) + ψ (e.2, x.2)) _ x.1 :=
      ((hasFDerivAt_fst.fst).mul (HasFDerivAt.comp (g := fun z ↦ Q (z, x.2)) x.1
          (hQ.hasFDerivAt (q := (x.1.2, x.2)) trivial) hasFDerivAt_snd)).add
        (HasFDerivAt.comp (g := fun z ↦ ψ (z, x.2)) x.1
          (hψ.hasFDerivAt (q := (x.1.2, x.2)) trivial) hasFDerivAt_snd)
    change fderiv ℝ (fun e : (ℝ × Y) × Z ↦ e.1.1 * Q (e.2, x.2) + ψ (e.2, x.2)) x.1 _ = _
    rw [h₁.fderiv]
    simp [mul_comm]
  refine ⟨by simpa using hd q hq (1, 0), ContinuousLinearMap.ext fun w ↦ ?_, fun a b ↦ ?_⟩
  · simpa [treated] using hd q hq (0, w)
  have hev : (fun y : ℝ × Y ↦ fibreDeriv k ((y, q.1.2), q.2) (inner₁ b)) =ᶠ[𝓝 q.1.1]
      fun _ ↦ b.1 * Q (q.1.2, q.2) :=
    ((hU.preimage (by fun_prop : Continuous fun y : ℝ × Y ↦ ((y, q.1.2), q.2))).eventually_mem
      hq).mono fun y hy ↦ hd _ hy b
  have h₂ : HasFDerivAt (fun y : ℝ × Y ↦ fibreDeriv k ((y, q.1.2), q.2) (inner₁ b)) _ q.1.1 :=
    (HasFDerivAt.comp (g := fun e ↦ fibreDeriv k (e, q.2)) q.1.1
      ((hk.fibreDeriv isOpen_univ).hasFDerivAt (q := q) trivial)
      (hasFDerivAt_prodMk_left q.1.1 q.1.2)).clm_apply (hasFDerivAt_const (inner₁ b) q.1.1)
  have := DFunLike.congr_fun (h₂.unique ((hasFDerivAt_const _ q.1.1).congr_of_eventuallyEq hev)) a
  simpa using this

omit [TopologicalSpace P] in
/-- Positive squares on the treated vectors, bounded mixed terms and a large square of `v` make
the form positive on the vectors `w + s v`. -/
theorem pos_on_nextVec (H : ((ℝ × Y) × Z) →L[ℝ] ((ℝ × Y) × Z) →L[ℝ] ℝ) (v : Z) {m M A : ℝ}
    (hm : 0 < m) (hA : M + 1 + 2 * M ^ 2 / m ≤ A)
    (h₁ : ∀ w : Y, m * ‖w‖ ^ 2 ≤ H (inner₁ (0, w)) (inner₁ (0, w)))
    (h₂ : ∀ w : Y, |H (inner₁ (0, w)) (0, v)| ≤ M * ‖w‖)
    (h₃ : A - M ≤ H (0, v) (0, v))
    (hsymm : ∀ a b, H a b = H b a) {u : Y × ℝ} (hu : u ≠ 0) :
    0 < H (nextVec v u) (nextVec v u) := by
  have hdec : nextVec v u = inner₁ ((0 : ℝ), u.1) + u.2 • ((0, v) : (ℝ × Y) × Z) := by
    simp [nextVec, inner₁]
  simp only [hdec, map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
    hsymm (0, v) (inner₁ ((0 : ℝ), u.1))]
  have hc : |u.2 * H (inner₁ (0, u.1)) (0, v)| ≤ |u.2| * (M * ‖u.1‖) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h₂ _) (abs_nonneg _)
  have hvv : u.2 * u.2 * (1 + 2 * M ^ 2 / m) ≤ u.2 * u.2 * H (0, v) (0, v) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_self_nonneg _)
  have hsq : 0 ≤ (m * ‖u.1‖ - 2 * (M * |u.2|)) ^ 2 / (2 * m) := by positivity
  have hid : (m * ‖u.1‖ - 2 * (M * |u.2|)) ^ 2 / (2 * m) =
      m / 2 * ‖u.1‖ ^ 2 - 2 * (|u.2| * (M * ‖u.1‖)) + u.2 * u.2 * (2 * M ^ 2 / m) := by
    rw [← abs_mul_abs_self u.2]
    field_simp
    ring
  have hpos : 0 < m / 2 * ‖u.1‖ ^ 2 + u.2 * u.2 := by
    rcases eq_or_ne u.2 0 with hs | hs
    · have : u.1 ≠ 0 := fun h ↦ hu (Prod.ext h hs)
      have : 0 < ‖u.1‖ := norm_pos_iff.2 this
      positivity
    · exact add_pos_of_nonneg_of_pos (by positivity) (mul_self_pos.2 hs)
  nlinarith [h₁ u.1, abs_le.1 hc]

variable [FiniteDimensional ℝ Y] [FiniteDimensional ℝ Z] {l : ℕ}

omit [FiniteDimensional ℝ Y] [FiniteDimensional ℝ Z] in
/-- At a point of the axis with nonzero cubic term and positive treated block the derivative of
the fold equations is injective. -/
theorem injective_firstDeriv_foldEquations {U : Set (((ℝ × Y) × Z) × stdSimplex ℝ (Fin (l + 1)))}
    (hU : IsOpen U) {f : ((ℝ × Y) × Z) × stdSimplex ℝ (Fin (l + 1)) → ℝ}
    (hf : IsSmoothAlongFibres f U) (v : Z) {q : ((ℝ × Y) × Z) × stdSimplex ℝ (Fin (l + 1))}
    (hq : q ∈ U) (hp : IsAxisPoint f v q)
    (h3 : fibreDeriv (fibreDeriv (fibreDeriv f)) q first first first ≠ 0)
    (hY : ∀ w : Y, w ≠ 0 → 0 < fibreDeriv (fibreDeriv f) q (inner₁ (0, w)) (inner₁ (0, w))) :
    Function.Injective (firstDeriv (foldEquations f) q) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha ↦ ?_
  rw [firstDeriv_foldEquations hU hf hq, Prod.mk_eq_zero] at ha
  obtain ⟨ha₁, ha₂⟩ := ha
  have hdec : (inner₁ a : (ℝ × Y) × Z) = a.1 • first + inner₁ (0, a.2) := by
    simp [inner₁]
  have hw : a.2 = 0 := by
    by_contra hne
    have := DFunLike.congr_fun ha₂ a.2
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply, zero_apply] at this
    rw [hdec, map_add, map_smul, add_apply, smul_apply,
      show fibreDeriv (fibreDeriv f) q first (inner₁ (0, a.2)) = 0 from
      hp.2.2.1 a.2, smul_zero, zero_add] at this
    exact (hY a.2 hne).ne' this
  rw [hdec, hw, show (inner₁ ((0 : ℝ), (0 : Y)) : (ℝ × Y) × Z) = 0 by simp [inner₁], add_zero,
    map_smul, smul_apply, smul_apply, smul_eq_mul, mul_eq_zero] at ha₁
  exact Prod.ext (ha₁.resolve_right h3) hw

omit [FiniteDimensional ℝ Z] in
/-- A bilinear form positive on the treated block is bounded below there by a multiple of the
square of the norm. -/
theorem exists_pos_mul_norm_sq_le {H : ((ℝ × Y) × Z) →L[ℝ] ((ℝ × Y) × Z) →L[ℝ] ℝ}
    (hY : ∀ w : Y, w ≠ 0 → 0 < H (inner₁ (0, w)) (inner₁ (0, w))) :
    ∃ m > 0, ∀ w : Y, m * ‖w‖ ^ 2 ≤ H (inner₁ (0, w)) (inner₁ (0, w)) := by
  obtain ⟨m, hm, hmY⟩ := (isCompact_sphere (0 : Y) 1).exists_forall_le'
    (f := fun w ↦ H (inner₁ (0, w)) (inner₁ (0, w)))
    ((H.continuous.comp (by fun_prop)).clm_apply (by fun_prop)).continuousOn (a := (0 : ℝ))
    fun w hw ↦ hY w (Metric.ne_of_mem_sphere hw one_ne_zero)
  refine ⟨m, hm, fun w ↦ ?_⟩
  rcases eq_or_ne w 0 with rfl | hw
  · rw [show (inner₁ ((0 : ℝ), (0 : Y)) : (ℝ × Y) × Z) = 0 from rfl]
    simp
  have := hmY (‖w‖⁻¹ • w) (by simp [norm_smul, norm_ne_zero_iff.2 hw])
  rw [show (inner₁ ((0 : ℝ), ‖w‖⁻¹ • w) : (ℝ × Y) × Z) = ‖w‖⁻¹ • inner₁ (0, w) by
    simp [inner₁], map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc] at this
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  field_simp at this
  linarith

set_option maxSynthPendingDepth 3 in
/-- A box around a point of the axis on which the derivative of the fold equations stays near
one invertible map and the Hessian near that at the point. -/
theorem exists_strip {U : Set (((ℝ × Y) × Z) × stdSimplex ℝ (Fin (l + 1)))} (hU : IsOpen U)
    {f : ((ℝ × Y) × Z) × stdSimplex ℝ (Fin (l + 1)) → ℝ} (hf : IsSmoothAlongFibres f U) (v : Z)
    {y₀ : ℝ × Y} {z₀ : Z} {p₀ : stdSimplex ℝ (Fin (l + 1))} (hq₀ : ((y₀, z₀), p₀) ∈ U)
    (hp : IsAxisPoint f v ((y₀, z₀), p₀))
    (h3 : fibreDeriv (fibreDeriv (fibreDeriv f)) ((y₀, z₀), p₀) first first first ≠ 0)
    (hY : ∀ w : Y, w ≠ 0 →
      0 < fibreDeriv (fibreDeriv f) ((y₀, z₀), p₀) (inner₁ (0, w)) (inner₁ (0, w))) :
    ∃ (A₀ : (ℝ × Y) ≃L[ℝ] ℝ × (Y →L[ℝ] ℝ)) (κ₀ m r : ℝ)
      (V₃ : Set (Z × stdSimplex ℝ (Fin (l + 1)))),
      0 < κ₀ ∧ 2 * κ₀ * ‖(A₀.symm : ℝ × (Y →L[ℝ] ℝ) →L[ℝ] ℝ × Y)‖ < 1 ∧ 0 < m ∧
      (∀ w : Y, m * ‖w‖ ^ 2 ≤
        fibreDeriv (fibreDeriv f) ((y₀, z₀), p₀) (inner₁ (0, w)) (inner₁ (0, w))) ∧
      0 < r ∧ IsCompact V₃ ∧ V₃ ∈ 𝓝 (z₀, p₀) ∧
      ∀ y ∈ closedBall y₀ r, ∀ w ∈ V₃, ((y, w.1), w.2) ∈ U ∧
        ‖fibreDeriv (fibreDeriv f) ((y, w.1), w.2) - fibreDeriv (fibreDeriv f) ((y₀, z₀), p₀)‖
          ≤ m / 4 ∧
        ‖firstDeriv (foldEquations f) ((y, w.1), w.2) - A₀‖ ≤ κ₀ := by
  set H₀ := fibreDeriv (fibreDeriv f) ((y₀, z₀), p₀) with hH₀
  -- the derivative of the fold equations at the point is invertible
  set L₀ := firstDeriv (foldEquations f) ((y₀, z₀), p₀)
  have hinj : Function.Injective L₀ := injective_firstDeriv_foldEquations hU hf v hq₀ hp h3 hY
  have hrank : finrank ℝ (ℝ × Y) = finrank ℝ (ℝ × (Y →L[ℝ] ℝ)) := by
    rw [Module.finrank_prod, Module.finrank_prod,
      ← LinearMap.toContinuousLinearMap.finrank_eq (R := ℝ) (M := Y →ₗ[ℝ] ℝ),
      Module.finrank_linearMap, Module.finrank_self, mul_one]
  let A₀ : (ℝ × Y) ≃L[ℝ] ℝ × (Y →L[ℝ] ℝ) := (LinearEquiv.ofBijective (L₀ : ℝ × Y →ₗ[ℝ] _)
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).1
      hinj⟩).toContinuousLinearEquiv
  set N₀ := ‖(A₀.symm : ℝ × (Y →L[ℝ] ℝ) →L[ℝ] ℝ × Y)‖
  set κ₀ := 1 / (4 * (N₀ + 1))
  have hκ₀ : 0 < κ₀ := by positivity
  -- the treated block at the point
  obtain ⟨m, hm, hmY'⟩ := exists_pos_mul_norm_sq_le (H := H₀) hY
  -- a neighbourhood with uniform bounds
  have h₂c := ((hf.fibreDeriv hU).fibreDeriv hU).continuousOn.continuousAt (hU.mem_nhds hq₀)
  have hLc : ContinuousAt (firstDeriv (foldEquations f)) ((y₀, z₀), p₀) :=
    (ContinuousLinearMap.precomp (ℝ × (Y →L[ℝ] ℝ))
      (ContinuousLinearMap.inl ℝ (ℝ × Y) Z)).continuous.continuousAt.comp
      (((isSmoothAlongFibres_foldEquations hU hf).fibreDeriv hU).continuousOn.continuousAt
        (hU.mem_nhds hq₀))
  have hN : ∀ᶠ q in 𝓝 ((y₀, z₀), p₀), q ∈ U ∧ ‖fibreDeriv (fibreDeriv f) q - H₀‖ ≤ m / 4 ∧
      ‖firstDeriv (foldEquations f) q - A₀‖ ≤ κ₀ :=
    (hU.eventually_mem hq₀).and (((h₂c.tendsto.sub_const H₀).norm.eventually
      (Iic_mem_nhds (by simpa [hH₀] using show (0 : ℝ) < m / 4 by positivity))).and
      ((hLc.tendsto.sub_const (A₀ : (ℝ × Y) →L[ℝ] ℝ × (Y →L[ℝ] ℝ))).norm.eventually
        (Iic_mem_nhds (by
          have : L₀ = (A₀ : (ℝ × Y) →L[ℝ] ℝ × (Y →L[ℝ] ℝ)) := by ext <;> rfl
          simpa [L₀, ← this] using hκ₀))))
  let e : (ℝ × Y) × (Z × stdSimplex ℝ (Fin (l + 1))) →
      ((ℝ × Y) × Z) × stdSimplex ℝ (Fin (l + 1)) := fun w ↦ ((w.1, w.2.1), w.2.2)
  have he : Continuous e := by fun_prop
  have hN' : ∀ᶠ w in 𝓝 y₀ ×ˢ 𝓝 (z₀, p₀), e w ∈ U ∧
      ‖fibreDeriv (fibreDeriv f) (e w) - H₀‖ ≤ m / 4 ∧
      ‖firstDeriv (foldEquations f) (e w) - A₀‖ ≤ κ₀ := by
    rw [← nhds_prod_eq]
    exact (he.tendsto (y₀, (z₀, p₀))).eventually hN
  obtain ⟨pB, hpB, pV, hpV, hbox⟩ := eventually_prod_iff.1 hN'
  obtain ⟨r, hr, hrB⟩ := (nhds_basis_closedBall.eventually_iff).1 hpB
  have := FiniteDimensional.proper ℝ Z
  obtain ⟨V₃, hV₃n, hV₃p, hV₃c⟩ := local_compact_nhds hpV
  refine ⟨A₀, κ₀, m, r, V₃, hκ₀, ?_, hm, hmY', hr, hV₃c, hV₃n,
    fun y hy w hw ↦ hbox (hrB hy) (hV₃p hw)⟩
  rw [show 2 * κ₀ = 1 / (2 * (N₀ + 1)) by simp only [κ₀]; field_simp; ring,
    div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
  linarith [show (0 : ℝ) ≤ N₀ from norm_nonneg _]

/-- The bound for the mixed terms near a point with Hessian `H`. -/
abbrev mixedBound (H : ((ℝ × Y) × Z) →L[ℝ] ((ℝ × Y) × Z) →L[ℝ] ℝ) (v : Z) (m : ℝ) : ℝ :=
  (‖H‖ + m + 3) * (1 + ‖v‖) ^ 2

omit [FiniteDimensional ℝ Y] [FiniteDimensional ℝ Z] in
/-- A point near one where the treated block is positive is good once the changes leave the block
alone and are convex enough along `v`. -/
theorem isAxisGood_of_bounds {U : Set (((ℝ × Y) × Z) × stdSimplex ℝ (Fin (l + 1)))} (hU : IsOpen U)
    {f : ((ℝ × Y) × Z) × stdSimplex ℝ (Fin (l + 1)) → ℝ} (hf : IsSmoothAlongFibres f U) (v : Z)
    {q : ((ℝ × Y) × Z) × stdSimplex ℝ (Fin (l + 1))} (hq : q ∈ U)
    (H₀ : ((ℝ × Y) × Z) →L[ℝ] ((ℝ × Y) × Z) →L[ℝ] ℝ) {m : ℝ} (hm : 0 < m)
    (hmY : ∀ w : Y, m * ‖w‖ ^ 2 ≤ H₀ (inner₁ (0, w)) (inner₁ (0, w)))
    (hnear : ‖fibreDeriv (fibreDeriv f) q - H₀‖ ≤ m / 4)
    {h k₁ k₂ : ((ℝ × Y) × Z) × stdSimplex ℝ (Fin (l + 1)) → ℝ}
    (hh : IsAxisSmall v 1 h) (hhm : IsAxisSmall v (m / 4) h) (h₁ : IsAxisSmall v 1 k₁)
    (h₂ : IsSmoothAlongFibres k₂ univ) (hk : IsAxisSmall v 1 fun p ↦ k₁ p + k₂ p)
    (hblock : ∀ a b : ℝ × Y,
      fibreDeriv (fibreDeriv fun p ↦ k₁ p + k₂ p) q (inner₁ a) (inner₁ b) = 0)
    (hA : mixedBound H₀ v m + 1 + 2 * mixedBound H₀ v m ^ 2 / (m / 2) <
      fibreDeriv (fibreDeriv k₂) q (0, v) (0, v)) :
    IsAxisGood (fun p ↦ f p + h p + (k₁ p + k₂ p)) v q := by
  have hsU := hk.smooth.mono (subset_univ U)
  have hhU := hh.smooth.mono (subset_univ U)
  have hnv : ‖((0, v) : (ℝ × Y) × Z)‖ = ‖v‖ := by simp [Prod.norm_def]
  have hnw : ∀ w : Y, ‖(inner₁ ((0 : ℝ), w) : (ℝ × Y) × Z)‖ = ‖w‖ := fun w ↦ by
    simp [Prod.norm_def]
  have hnw' : ∀ w : Y, ‖((0 : ℝ), w)‖ = ‖w‖ := fun w ↦ by simp [Prod.norm_def]
  have hnf : ∀ a b, |fibreDeriv (fibreDeriv f) q a b - H₀ a b| ≤ m / 4 * ‖a‖ * ‖b‖ := fun a b ↦ by
    rw [← Real.norm_eq_abs, ← sub_apply, ← sub_apply]
    exact ((fibreDeriv (fibreDeriv f) q - H₀) a).le_of_opNorm_le
      ((fibreDeriv (fibreDeriv f) q - H₀).le_of_opNorm_le hnear a) b
  have hsum : ∀ a b, fibreDeriv (fibreDeriv fun p ↦ f p + h p + (k₁ p + k₂ p)) q a b =
      fibreDeriv (fibreDeriv f) q a b + fibreDeriv (fibreDeriv h) q a b +
        fibreDeriv (fibreDeriv fun p ↦ k₁ p + k₂ p) q a b := fun a b ↦ by
    rw [fibreDeriv_two_add_eqOn hU (f := fun p ↦ f p + h p) (hf.add hhU) hsU hq, add_apply,
      add_apply,
      fibreDeriv_two_add_eqOn hU hf hhU hq, add_apply, add_apply]
  have hM : ∀ x y : ℝ, 0 ≤ x → x ≤ y → (‖H₀‖ + m / 4 + 2) * x ≤ (‖H₀‖ + m + 3) * y :=
    fun x y hx hxy ↦ mul_le_mul (by linarith) hxy hx (by positivity)
  intro u hu
  refine pos_on_nextVec _ v (m := m / 2) (by positivity) le_rfl
    (M := mixedBound H₀ v m) (fun w ↦ ?_) (fun w ↦ ?_) ?_ ?_ hu
  · rw [hsum, hblock, add_zero]
    have e₁ := abs_le.1 (hnf (inner₁ (0, w)) (inner₁ (0, w)))
    have e₂ := abs_le.1 (hhm.abs_hessian_le q ((0 : ℝ), w) (inner₁ (0, w)))
    rw [hnw] at e₁ e₂
    rw [hnw'] at e₂
    linarith [hmY w, pow_two ‖w‖, mul_assoc (m / 4) ‖w‖ ‖w‖]
  · rw [hsum]
    have e₁ := hnf (inner₁ (0, w)) (0, v)
    have e₂ := hh.abs_hessian_le q ((0 : ℝ), w) (0, v)
    have e₃ := hk.abs_hessian_le q ((0 : ℝ), w) (0, v)
    have e₄ : |H₀ (inner₁ (0, w)) (0, v)| ≤ ‖H₀‖ * ‖w‖ * ‖v‖ := by
      refine (Real.norm_eq_abs _).symm.trans_le ?_
      simpa only [hnv, hnw] using H₀.le_opNorm₂ (inner₁ ((0 : ℝ), w)) ((0, v) : (ℝ × Y) × Z)
    rw [hnw, hnv] at e₁
    rw [hnw', hnv] at e₂ e₃
    have e₅ := mul_le_mul_of_nonneg_right (hM ‖v‖ ((1 + ‖v‖) ^ 2) (norm_nonneg v)
      (by linarith [sq_nonneg ‖v‖, norm_nonneg v, add_sq (1 : ℝ) ‖v‖])) (norm_nonneg w)
    rw [abs_le] at e₁ e₂ e₃ e₄ ⊢
    constructor <;> linarith
  · rw [hsum, fibreDeriv_two_add_eqOn isOpen_univ h₁.smooth h₂ (mem_univ q), add_apply, add_apply]
    have e₁ := abs_le.1 (hnf (0, v) (0, v))
    have e₂ := hh.neg_le_next q
    have e₃ := h₁.neg_le_next q
    have e₄ : |H₀ (0, v) (0, v)| ≤ ‖H₀‖ * ‖v‖ * ‖v‖ := by
      refine (Real.norm_eq_abs _).symm.trans_le ?_
      simpa only [hnv] using H₀.le_opNorm₂ ((0, v) : (ℝ × Y) × Z) ((0, v) : (ℝ × Y) × Z)
    rw [hnv] at e₁
    have hv : ‖v‖ * ‖v‖ ≤ (1 + ‖v‖) ^ 2 - 1 := by nlinarith [norm_nonneg v]
    have e₅ := mul_le_mul_of_nonneg_left hv (show 0 ≤ ‖H₀‖ + m / 4 by positivity)
    have e₆ : (‖H₀‖ + m / 4 + 2) * (1 + ‖v‖) ^ 2 ≤ mixedBound H₀ v m :=
      hM _ _ (sq_nonneg _) le_rfl
    have e₇ : 1 ≤ (1 + ‖v‖) ^ 2 := one_le_pow₀ (by linarith [norm_nonneg v])
    linarith [(abs_le.1 e₄).1, norm_nonneg H₀]
  · exact fun a b ↦ (((((hf.add hhU).add hsU).1 _ hq)).isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)).eq a b

/-- Cut-offs for a box: one in `x` equal to one on the half ball and one in `z` and the parameter
equal to one on the middle set, whose product vanishes off the box. -/
theorem exists_boxCutoff (y₀ : ℝ × Y) {r : ℝ} (hr : 0 < r)
    {V₂ V₃ : Set (Z × stdSimplex ℝ (Fin (l + 1)))} (hV₂c : IsCompact V₂) (hV₂₃ : V₂ ⊆ interior V₃) :
    ∃ (χ : ℝ × Y → ℝ) (κ : Z × stdSimplex ℝ (Fin (l + 1)) → ℝ), ContDiff ℝ ∞ χ ∧
      HasCompactSupport χ ∧ (∀ y, 0 ≤ χ y) ∧ (∀ y ∈ ball y₀ (r / 2), χ y = 1) ∧
      IsSmoothAlongFibres κ univ ∧ (∀ w ∈ V₂, κ w = 1) ∧
      ∀ q : ((ℝ × Y) × Z) × stdSimplex ℝ (Fin (l + 1)),
        ¬ (q.1.1 ∈ closedBall y₀ r ∧ (q.1.2, q.2) ∈ V₃) →
          χ q.1.1 = 0 ∨ (κ (q.1.2, q.2) = 0 ∧ (q.1.2, q.2) ∉ V₂) := by
  let χ : ContDiffBump y₀ := ⟨r / 2, 3 * r / 4, by positivity, by linarith⟩
  obtain ⟨κ, hκ, -, hκV, -, hκ1⟩ := exists_nonneg_cutoff hV₂c isOpen_interior hV₂₃
  refine ⟨χ, κ, χ.contDiff, χ.hasCompactSupport, χ.nonneg',
    fun y hy ↦ χ.one_of_mem_closedBall (ball_subset_closedBall hy), hκ, hκ1, fun q hq ↦ ?_⟩
  by_cases hy : q.1.1 ∈ closedBall y₀ r
  · have hw : (q.1.2, q.2) ∉ V₃ := fun hw ↦ hq ⟨hy, hw⟩
    exact .inr ⟨image_eq_zero_of_notMem_tsupport fun h ↦ hw (interior_subset (hκV h)),
      fun h ↦ hw (interior_subset (hV₂₃ h))⟩
  · refine .inl (χ.zero_of_le_dist ?_)
    rw [mem_closedBall, not_le] at hy
    change 3 * r / 4 ≤ _
    linarith

omit [FiniteDimensional ℝ Y] [FiniteDimensional ℝ Z] in
/-- Moves by the first variable times a polynomial, cut off inside a compact set, are as small as
their coefficients. -/
theorem exists_isAxisSmall_polynomialMove (v : Z) {χ : ℝ × Y → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {κ : Z × stdSimplex ℝ (Fin (l + 1)) → ℝ} (hκ : IsSmoothAlongFibres κ univ) (φ : Z →L[ℝ] ℝ)
    (r' : ℕ) {S : Set (((ℝ × Y) × Z) × stdSimplex ℝ (Fin (l + 1)))} (hS : IsCompact S)
    (hS0 : ∀ q ∉ S, χ q.1.1 = 0 ∨ κ (q.1.2, q.2) = 0) :
    ∃ B, 0 ≤ B ∧ ∀ (c : C(stdSimplex ℝ (Fin (l + 1)), Fin (r' + 1) → ℝ)) (δ : ℝ),
      (∀ p, ‖c p‖ ≤ δ) → IsAxisSmall v (B * δ)
        fun q ↦ κ (q.1.2, q.2) * (χ q.1.1 * q.1.1.1 * coordPolynomial φ (q.1.2, c q.2)) := by
  let g : Fin (r' + 1) → ((ℝ × Y) × Z) × stdSimplex ℝ (Fin (l + 1)) → ℝ :=
    fun j q ↦ κ (q.1.2, q.2) * (χ q.1.1 * q.1.1.1 * φ q.1.2 ^ (j : ℕ))
  have hsnd : IsSmoothAlongFibres (fun q : ((ℝ × Y) × Z) × stdSimplex ℝ (Fin (l + 1)) ↦ q.1.2)
      univ := IsSmoothAlongFibres.of_contDiff contDiff_snd
  have hg : ∀ j, IsSmoothAlongFibres (g j) univ := fun j ↦
    HigherBord.isSmoothAlongFibres_smul isOpen_univ
      (hκ.comp hsnd isOpen_univ isOpen_univ fun _ _ ↦ trivial)
      (IsSmoothAlongFibres.of_contDiff
        (g := fun x : (ℝ × Y) × Z ↦ χ x.1 * x.1.1 * φ x.2 ^ (j : ℕ))
        (((hχ.comp contDiff_fst).mul (contDiff_fst.comp contDiff_fst)).mul
          ((φ.contDiff.comp contDiff_snd).pow _)))
  choose B hB₀ hB using fun j ↦ exists_isAxisSmall_coeff v (hg j) hS hS.isClosed
    (fun q hq ↦ by rcases hS0 q hq with h | h <;> simp [g, h])
  refine ⟨∑ j, B j, Finset.sum_nonneg fun j _ ↦ hB₀ j, fun c δ hc ↦ ?_⟩
  have h := (isAxisSmall_sum Finset.univ fun j _ ↦ hB j (fun p ↦ c p j) δ
    ((continuous_apply j).comp c.continuous) fun p ↦ (norm_le_pi_norm (c p) j).trans (hc p))
  rw [← Finset.sum_mul] at h
  convert h using 1
  funext q
  simp only [g, coordPolynomial, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- The zeros of the fold equations after a small change form a graph over part of the middle, on
which the derivative along the first vector is smooth. -/
theorem exists_foldGraph {U : Set (((ℝ × Y) × Z) × stdSimplex ℝ (Fin (l + 1)))} (hU : IsOpen U)
    {f : ((ℝ × Y) × Z) × stdSimplex ℝ (Fin (l + 1)) → ℝ} (hf : IsSmoothAlongFibres f U) (v : Z)
    (A₀ : (ℝ × Y) ≃L[ℝ] ℝ × (Y →L[ℝ] ℝ)) {κ₀ r : ℝ} {y₀ : ℝ × Y}
    {V : Set (Z × stdSimplex ℝ (Fin (l + 1)))} (hV : IsOpen V)
    (hκA : 2 * κ₀ * ‖(A₀.symm : ℝ × (Y →L[ℝ] ℝ) →L[ℝ] ℝ × Y)‖ < 1)
    (hin : ∀ y ∈ ball y₀ r, ∀ w ∈ V, ((y, w.1), w.2) ∈ U ∧
      ‖firstDeriv (foldEquations f) ((y, w.1), w.2) - A₀‖ ≤ κ₀)
    {h : ((ℝ × Y) × Z) × stdSimplex ℝ (Fin (l + 1)) → ℝ} (hh : IsAxisSmall v κ₀ h) :
    ∃ (D : Set (Z × stdSimplex ℝ (Fin (l + 1))))
      (η : Z × stdSimplex ℝ (Fin (l + 1)) → ℝ × Y), IsOpen D ∧
      IsSmoothAlongFibres
        (fun w ↦ fibreDeriv (fun p ↦ f p + h p) ((η w, w.1), w.2) first) D ∧
      ∀ y ∈ ball y₀ r, ∀ w ∈ V, foldEquations (fun p ↦ f p + h p) ((y, w.1), w.2) = 0 →
        w ∈ D ∧ y = η w := by
  have hF : IsSmoothAlongFibres (fun p ↦ f p + h p) U :=
    hf.add (hh.smooth.mono (subset_univ U))
  obtain ⟨D, η, hD, hDV, hηs, hηB, -, hηuniq⟩ := exists_graph_of_near_equiv hU
    (isSmoothAlongFibres_foldEquations hU hF) (isOpen_ball (x := y₀) (ε := r)) (convex_ball y₀ r)
    hV (fun y hy w hw ↦ (hin y hy w hw).1) A₀ (κ := 2 * κ₀) hκA
    (fun y hy w hw ↦ by
      obtain ⟨hq, hk⟩ := hin y hy w hw
      refine (norm_sub_le_norm_sub_add_norm_sub _
        (firstDeriv (foldEquations f) ((y, w.1), w.2)) _).trans ?_
      linarith [norm_firstDeriv_foldEquations_sub_le hU hf hh hq])
  exact ⟨D, η, hD, (CobordismLow.DimensionTwo.isSmoothAlongFibres_clm_apply (hF.fibreDeriv hU)
    (HigherBord.isSmoothAlongFibres_const first) hU).comp
      (hηs.prodMk ((IsSmoothAlongFibres.of_contDiff contDiff_id).mono (subset_univ D))) hD hU
      (fun w hw ↦ (hin _ (hηB hw) w (hDV hw)).1), hηuniq⟩

omit [FiniteDimensional ℝ Y] in
/-- A small polynomial gives a function finite order on a compact set and a small function is
convex along the vector on the zeros of the sum there. -/
theorem exists_finiteOrder_convex (v : Z) {φ : Z →L[ℝ] ℝ} (hφ : φ v = 1) {r' : ℕ}
    (hr' : finrank ℝ Z + l < r') {D V K : Set (Z × stdSimplex ℝ (Fin (l + 1)))} (hD : IsOpen D)
    (hV : IsOpen V) {G : Z × stdSimplex ℝ (Fin (l + 1)) → ℝ} (hG : IsSmoothAlongFibres G D)
    (hK : IsCompact K) (hKD : K ⊆ D) (hKV : K ⊆ V) (A : ℝ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ (c : C(stdSimplex ℝ (Fin (l + 1)), Fin (r' + 1) → ℝ))
      (ψ : Z × stdSimplex ℝ (Fin (l + 1)) → ℝ), (∀ p, ‖c p‖ ≤ δ) ∧
      IsSmoothAlongFibres ψ univ ∧ tsupport ψ ⊆ V ∧
      (∀ q, |ψ q| ≤ η ∧ ‖fibreDeriv ψ q‖ ≤ η ∧ -η ≤ lieIter (fun _ ↦ v) ψ 2 q) ∧
      ∀ w ∈ K, G w + coordPolynomial φ (w.1, c w.2) = 0 → A < lieIter (fun _ ↦ v) ψ 2 w := by
  obtain ⟨c, hc, hord⟩ := exists_finiteOrder_lieIter hD hG hK hKD hφ hr' hδ
  have hQ : IsSmoothAlongFibres
      (fun w : Z × stdSimplex ℝ (Fin (l + 1)) ↦ coordPolynomial φ (w.1, c w.2)) univ :=
    IsSmoothAlongFibres.of_contDiff_param (contDiff_coordPolynomial φ) c.continuous univ
  set Z₀ := {w | w ∈ K ∧ G w + coordPolynomial φ (w.1, c w.2) = 0}
  have hZ₀ : IsCompact Z₀ := hK.of_isClosed_subset
    (((hG.continuousOn.add (hQ.continuousOn.mono (subset_univ D))).mono
      hKD).preimage_isClosed_of_isClosed hK.isClosed isClosed_singleton) fun w hw ↦ hw.1
  obtain ⟨ψ, hψ, -, hψV, hψη, hψA⟩ := exists_convex_of_finiteOrder v (hD.inter hV)
    (hG.add (hQ.mono (subset_univ D)) |>.mono inter_subset_left) hZ₀
    (fun w hw ↦ ⟨hKD hw.1, hKV hw.1⟩) (fun w hw ↦ ⟨hw.2, hord w hw.1⟩) A hη
  exact ⟨c, ψ, fun p ↦ (hc p).le, hψ, hψV.trans inter_subset_right, hψη,
    fun w hw h ↦ hψA w ⟨hw, h⟩⟩

omit [FiniteDimensional ℝ Y] [FiniteDimensional ℝ Z] in
/-- At a point of the axis of the moved family the fold equations of the old one hold, the
polynomial balances its derivative along the first vector, and the move leaves the block alone. -/
theorem foldEquations_of_isAxisPoint
    {U O : Set (((ℝ × Y) × Z) × stdSimplex ℝ (Fin (l + 1)))} (hU : IsOpen U) (hO : IsOpen O)
    {F k : ((ℝ × Y) × Z) × stdSimplex ℝ (Fin (l + 1)) → ℝ} (hF : IsSmoothAlongFibres F U)
    (hk : IsSmoothAlongFibres k univ) {Q ψ : Z × stdSimplex ℝ (Fin (l + 1)) → ℝ}
    (hQ : IsSmoothAlongFibres Q univ) (hψ : IsSmoothAlongFibres ψ univ)
    (he : EqOn k (fun x ↦ x.1.1.1 * Q (x.1.2, x.2) + ψ (x.1.2, x.2)) O) {v : Z}
    {q : ((ℝ × Y) × Z) × stdSimplex ℝ (Fin (l + 1))} (hqU : q ∈ U) (hqO : q ∈ O)
    (hpt : IsAxisPoint (fun p ↦ F p + k p) v q) :
    foldEquations F q = 0 ∧ fibreDeriv F q first + Q (q.1.2, q.2) = 0 ∧
      ∀ a b : ℝ × Y, fibreDeriv (fibreDeriv k) q (inner₁ a) (inner₁ b) = 0 := by
  obtain ⟨hk₁, hk₂, hk₃⟩ := plateau_move hk hQ hψ hO he hqO
  have hkU := hk.mono (subset_univ U)
  obtain ⟨hd, h11, -, -⟩ := hpt
  rw [fibreDeriv_add_eqOn hF hkU hqU] at hd
  rw [fibreDeriv_two_add_eqOn hU hF hkU hqU, add_apply, add_apply, hk₃ (1, 0) (1, 0),
    add_zero] at h11
  have hcrit : (fibreDeriv F q).comp treated = 0 := by
    have := congrArg (fun L ↦ ContinuousLinearMap.comp L
      (treated : Y →L[ℝ] (ℝ × Y) × Z)) hd
    simpa [ContinuousLinearMap.add_comp, hk₂] using this
  refine ⟨Prod.ext h11 hcrit, ?_, hk₃⟩
  have := DFunLike.congr_fun hd first
  rwa [add_apply, hk₁, zero_apply] at this

omit [FiniteDimensional ℝ Z] in
/-- The zeros of the fold equations over a compact part of the domain form a compact set. -/
theorem isCompact_foldZeros {U : Set (((ℝ × Y) × Z) × stdSimplex ℝ (Fin (l + 1)))} (hU : IsOpen U)
    {F : ((ℝ × Y) × Z) × stdSimplex ℝ (Fin (l + 1)) → ℝ} (hF : IsSmoothAlongFibres F U)
    {y₀ : ℝ × Y} {r : ℝ} {V : Set (Z × stdSimplex ℝ (Fin (l + 1)))} (hV : IsCompact V)
    (hin : ∀ y ∈ closedBall y₀ r, ∀ w ∈ V, ((y, w.1), w.2) ∈ U) :
    IsCompact {x : (ℝ × Y) × (Z × stdSimplex ℝ (Fin (l + 1))) |
      x ∈ closedBall y₀ r ×ˢ V ∧ foldEquations F ((x.1, x.2.1), x.2.2) = 0} :=
  ((isCompact_closedBall _ _).prod hV).of_isClosed_subset
    (((isSmoothAlongFibres_foldEquations hU hF).continuousOn.comp
      (f := fun x : (ℝ × Y) × (Z × stdSimplex ℝ (Fin (l + 1))) ↦ ((x.1, x.2.1), x.2.2))
      (Continuous.continuousOn (by fun_prop)) fun x hx ↦ hin _ hx.1 _ hx.2)
        |>.preimage_isClosed_of_isClosed (isClosed_closedBall.prod hV.isClosed) isClosed_singleton)
    fun x hx ↦ hx.1

/-- A factor `x` times `ε / (2 (x + 1))` is at most half of `ε`. -/
theorem mul_div_two_mul_add_one_le {x ε : ℝ} (hx : 0 ≤ x) (hε : 0 ≤ ε) :
    x * (ε / (2 * (x + 1))) ≤ ε / 2 := by
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
  nlinarith

/-- **The move in one box.** Over nested compact sets in a strip, an arbitrarily small move makes
the points of the axis of a little changed family good in the inner part. -/
theorem exists_lipsMove {U : Set (((ℝ × Y) × Z) × stdSimplex ℝ (Fin (l + 1)))} (hU : IsOpen U)
    {f : ((ℝ × Y) × Z) × stdSimplex ℝ (Fin (l + 1)) → ℝ} (hf : IsSmoothAlongFibres f U) (v : Z)
    {φ : Z →L[ℝ] ℝ} (hφ : φ v = 1) (A₀ : (ℝ × Y) ≃L[ℝ] ℝ × (Y →L[ℝ] ℝ)) {κ₀ m r : ℝ}
    (hκA : 2 * κ₀ * ‖(A₀.symm : ℝ × (Y →L[ℝ] ℝ) →L[ℝ] ℝ × Y)‖ < 1) (hm : 0 < m) (hr : 0 < r)
    {H₀ : ((ℝ × Y) × Z) →L[ℝ] ((ℝ × Y) × Z) →L[ℝ] ℝ}
    (hmY : ∀ w : Y, m * ‖w‖ ^ 2 ≤ H₀ (inner₁ (0, w)) (inner₁ (0, w))) {y₀ : ℝ × Y}
    {V₁ V₂ V₃ : Set (Z × stdSimplex ℝ (Fin (l + 1)))} (hV₁c : IsCompact V₁) (hV₂c : IsCompact V₂)
    (hV₃c : IsCompact V₃) (hV₁₂ : V₁ ⊆ interior V₂) (hV₂₃ : V₂ ⊆ interior V₃)
    (hin : ∀ y ∈ closedBall y₀ r, ∀ w ∈ V₃, ((y, w.1), w.2) ∈ U ∧
      ‖fibreDeriv (fibreDeriv f) ((y, w.1), w.2) - H₀‖ ≤ m / 4 ∧
      ‖firstDeriv (foldEquations f) ((y, w.1), w.2) - A₀‖ ≤ κ₀)
    {h : ((ℝ × Y) × Z) × stdSimplex ℝ (Fin (l + 1)) → ℝ}
    (hh : IsAxisSmall v (min (min 1 (m / 4)) κ₀) h) {ε : ℝ} (hε : 0 < ε) :
    ∃ h' S, IsAxisSmall v ε h' ∧ IsCompact S ∧ S ⊆ U ∧ (∀ q ∉ S, h' q = 0) ∧
      ∀ y ∈ closedBall y₀ (r / 4), ∀ w ∈ V₁,
        IsAxisPoint (fun p ↦ f p + h p + h' p) v ((y, w.1), w.2) →
          IsAxisGood (fun p ↦ f p + h p + h' p) v ((y, w.1), w.2) := by
  obtain ⟨χ, κ, hχ, hχc, hχ0, hχ1, hκ, hκ1, hS0⟩ := exists_boxCutoff y₀ hr hV₂c hV₂₃
  let e : (ℝ × Y) × (Z × stdSimplex ℝ (Fin (l + 1))) →
      ((ℝ × Y) × Z) × stdSimplex ℝ (Fin (l + 1)) := fun w ↦ ((w.1, w.2.1), w.2.2)
  have he : Continuous e := by fun_prop
  set S := e '' closedBall y₀ r ×ˢ V₃
  have hS : IsCompact S := ((isCompact_closedBall y₀ r).prod hV₃c).image he
  have hoff : ∀ q ∉ S, χ q.1.1 = 0 ∨ (κ (q.1.2, q.2) = 0 ∧ (q.1.2, q.2) ∉ V₂) := fun q hq ↦
    hS0 q fun h ↦ hq ⟨(q.1.1, (q.1.2, q.2)), h, rfl⟩
  obtain ⟨B, hB₀, hB⟩ := exists_isAxisSmall_polynomialMove v hχ hκ φ (finrank ℝ Z + l + 1) hS
    fun q hq ↦ (hoff q hq).imp_right And.left
  obtain ⟨Bψ, hBψ₀, hBψ⟩ := exists_isAxisSmall_product (P := stdSimplex ℝ (Fin (l + 1))) v hχ hχc
    hχ0
  have hball : closedBall y₀ (r / 4) ⊆ ball y₀ r := closedBall_subset_ball (by linarith)
  have hV₁₃ : V₁ ⊆ interior V₃ := fun w hw ↦ hV₂₃ (interior_subset (hV₁₂ hw))
  obtain ⟨D, η, hD, hG, huniq⟩ := exists_foldGraph hU hf v A₀ isOpen_interior hκA
    (fun y hy w hw ↦ (hin y (ball_subset_closedBall hy) w (interior_subset hw)).imp_right
      And.right) (hh.mono (min_le_right _ _))
  have hFs : IsSmoothAlongFibres (fun p ↦ f p + h p) U :=
    hf.add (hh.smooth.mono (subset_univ U))
  -- the zeros of the fold equations over the inner part
  set Zc : Set ((ℝ × Y) × (Z × stdSimplex ℝ (Fin (l + 1)))) :=
    {x | x ∈ closedBall y₀ (r / 4) ×ˢ V₁ ∧ foldEquations (fun p ↦ f p + h p) (e x) = 0}
  have hZc : IsCompact Zc := isCompact_foldZeros hU hFs hV₁c fun y hy w hw ↦
    (hin _ (ball_subset_closedBall (hball hy)) _ (interior_subset (hV₁₃ hw))).1
  set ε' := min ε 1
  have hε' : 0 < ε' := lt_min hε one_pos
  obtain ⟨c, ψ, hc, hψ, hψV, hψη, hψA⟩ := exists_finiteOrder_convex v hφ
    (Nat.lt_succ_self (finrank ℝ Z + l)) hD isOpen_interior hG (hZc.image continuous_snd)
    (by rintro _ ⟨x, ⟨⟨hy, hw⟩, h0⟩, rfl⟩; exact (huniq _ (hball hy) _ (hV₁₃ hw) h0).1)
    (by rintro _ ⟨x, hx, rfl⟩; exact hV₁₂ hx.1.2)
    (mixedBound H₀ v m + 1 + 2 * mixedBound H₀ v m ^ 2 / (m / 2))
    (δ := ε' / (2 * (B + 1))) (η := ε' / (2 * (Bψ + 1))) (by positivity) (by positivity)
  have hPs := (hB c _ hc).mono (mul_div_two_mul_add_one_le hB₀ hε'.le)
  have hψs : IsAxisSmall v (ε' / 2) fun q ↦ χ q.1.1 * ψ (q.1.2, q.2) :=
    (hBψ ψ _ hψ (fun w ↦ ⟨(hψη w).1, (hψη w).2.1⟩) fun w ↦
      lieIter_two_eq hψ v w ▸ (hψη w).2.2).mono (mul_div_two_mul_add_one_le hBψ₀ hε'.le)
  have hsmall := (hPs.add hψs).mono (show ε' / 2 + ε' / 2 ≤ ε' by linarith)
  refine ⟨_, S, hsmall.mono (min_le_left _ _), hS, ?_, fun q hq ↦ ?_, fun y hy w hw hpt ↦ ?_⟩
  · rintro _ ⟨⟨y, w⟩, ⟨hy, hw⟩, rfl⟩
    exact (hin y hy w hw).1
  · rcases hoff q hq with h | ⟨h, h'⟩
    · simp [h]
    · simp [h, image_eq_zero_of_notMem_tsupport fun h'' ↦ h' (interior_subset (hψV h''))]
  have hqU := hin y (ball_subset_closedBall (hball hy)) w (interior_subset (hV₁₃ hw))
  set O : Set (((ℝ × Y) × Z) × stdSimplex ℝ (Fin (l + 1))) :=
    {q | q.1.1 ∈ ball y₀ (r / 2) ∧ (q.1.2, q.2) ∈ interior V₂}
  have hO : IsOpen O := (isOpen_ball.preimage (by fun_prop)).inter
    (isOpen_interior.preimage (by fun_prop))
  have hqO : ((y, w.1), w.2) ∈ O := ⟨closedBall_subset_ball (by linarith) hy, hV₁₂ hw⟩
  obtain ⟨hzero, hQ0, hk₃⟩ := foldEquations_of_isAxisPoint hU hO hFs hsmall.smooth
    (IsSmoothAlongFibres.of_contDiff_param (contDiff_coordPolynomial φ) c.continuous univ) hψ
    (fun x hx ↦ by simp [hχ1 _ hx.1, hκ1 _ (interior_subset hx.2)]) hqU.1 hqO hpt
  have hψvv := hψA w ⟨(y, w), ⟨⟨hy, hw⟩, hzero⟩, rfl⟩
    (by rwa [← (huniq y (hball hy) w (hV₁₃ hw) hzero).2])
  rw [lieIter_two_eq hψ, ← hessian_of_eqOn_second hψ hO
    (fun x hx ↦ by simp [hχ1 _ hx.1] : EqOn (fun q ↦ χ q.1.1 * ψ (q.1.2, q.2))
      (fun x ↦ ψ (x.1.2, x.2)) O) hqO] at hψvv
  exact isAxisGood_of_bounds hU hf v hqU.1 H₀ hm hmY hqU.2.1
    (hh.mono ((min_le_left _ _).trans (min_le_left _ _)))
    (hh.mono ((min_le_left _ _).trans (min_le_right _ _)))
    (hPs.mono (by linarith [min_le_right ε 1])) hψs.smooth (hsmall.mono (min_le_right _ _))
    hk₃ hψvv

/-- **One box.** Near a point of the axis at which the first level is in position and the treated
block is positive, an arbitrarily small change supported in the domain makes the points of the
axis good, whatever small change was made before. -/
theorem exists_lipsBox {U : Set (((ℝ × Y) × Z) × stdSimplex ℝ (Fin (l + 1)))} (hU : IsOpen U)
    {f : ((ℝ × Y) × Z) × stdSimplex ℝ (Fin (l + 1)) → ℝ} (hf : IsSmoothAlongFibres f U) (v : Z)
    {φ : Z →L[ℝ] ℝ} (hφ : φ v = 1) {q₀ : ((ℝ × Y) × Z) × stdSimplex ℝ (Fin (l + 1))}
    (hq₀ : q₀ ∈ U) (hp : IsAxisPoint f v q₀)
    (h3 : fibreDeriv (fibreDeriv (fibreDeriv f)) q₀ first first first ≠ 0)
    (hY : ∀ w : Y, w ≠ 0 →
      0 < fibreDeriv (fibreDeriv f) q₀ (inner₁ (0, w)) (inner₁ (0, w))) :
    ∃ c ∈ 𝓝 q₀, IsCompact c ∧ c ⊆ U ∧ ∃ δ₀ > 0, ∀ h, IsAxisSmall v δ₀ h → ∀ ε > 0,
      ∃ h' S, IsAxisSmall v ε h' ∧ IsCompact S ∧ S ⊆ U ∧ (∀ q ∉ S, h' q = 0) ∧
        ∀ q ∈ c, IsAxisPoint (fun p ↦ f p + h p + h' p) v q →
          IsAxisGood (fun p ↦ f p + h p + h' p) v q := by
  obtain ⟨⟨y₀, z₀⟩, p₀⟩ := q₀
  obtain ⟨A₀, κ₀, m, r, V₃, hκ₀, hκA, hm, hmY', hr, hV₃c, hV₃n, hin⟩ :=
    exists_strip hU hf v hq₀ hp h3 hY
  have := FiniteDimensional.proper ℝ Z
  obtain ⟨V₂, hV₂n, hV₂₃, hV₂c⟩ := local_compact_nhds (interior_mem_nhds.2 hV₃n)
  obtain ⟨V₁, hV₁n, hV₁₂, hV₁c⟩ := local_compact_nhds (interior_mem_nhds.2 hV₂n)
  let e : (ℝ × Y) × (Z × stdSimplex ℝ (Fin (l + 1))) →
      ((ℝ × Y) × Z) × stdSimplex ℝ (Fin (l + 1)) := fun w ↦ ((w.1, w.2.1), w.2.2)
  let e' : ((ℝ × Y) × Z) × stdSimplex ℝ (Fin (l + 1)) →
      (ℝ × Y) × (Z × stdSimplex ℝ (Fin (l + 1))) := fun q ↦ (q.1.1, (q.1.2, q.2))
  refine ⟨e '' closedBall y₀ (r / 4) ×ˢ V₁, mem_of_superset
    ((by fun_prop : Continuous e').continuousAt.preimage_mem_nhds
      (prod_mem_nhds (closedBall_mem_nhds y₀ (by positivity : 0 < r / 4)) hV₁n))
    (fun q hq ↦ ⟨e' q, hq, rfl⟩),
    ((isCompact_closedBall _ _).prod hV₁c).image (by fun_prop), ?_,
    min (min 1 (m / 4)) κ₀, lt_min (lt_min one_pos (by positivity)) hκ₀, fun h hh ε hε ↦ ?_⟩
  · rintro _ ⟨⟨y, w⟩, ⟨hy, hw⟩, rfl⟩
    exact (hin y (closedBall_subset_closedBall (by linarith) hy) w
      (interior_subset (hV₂₃ (interior_subset (hV₁₂ hw))))).1
  obtain ⟨h', S, hsmall, hS, hSU, hoff, hgood⟩ := exists_lipsMove hU hf v hφ A₀ hκA hm hr hmY'
    hV₁c hV₂c hV₃c hV₁₂ hV₂₃ hin hh hε
  refine ⟨h', S, hsmall, hS, hSU, hoff, ?_⟩
  rintro _ ⟨⟨y, w⟩, ⟨hy, hw⟩, rfl⟩
  exact hgood y hy w hw

/-- **One axis.** If at the points of the axis in a compact set which are not good the first level
is in position and the treated block is positive, and they lie in an open part `W` of the domain,
an arbitrarily small change with compact support in `W` makes the points of the axis in the
compact set good. -/
theorem exists_axisMove {U W : Set (((ℝ × Y) × Z) × stdSimplex ℝ (Fin (l + 1)))} (hU : IsOpen U)
    {f : ((ℝ × Y) × Z) × stdSimplex ℝ (Fin (l + 1)) → ℝ} (hf : IsSmoothAlongFibres f U) (v : Z)
    {φ : Z →L[ℝ] ℝ} (hφ : φ v = 1) (hW : IsOpen W) (hWU : W ⊆ U)
    {C : Set (((ℝ × Y) × Z) × stdSimplex ℝ (Fin (l + 1)))} (hC : IsCompact C) (hCU : C ⊆ U)
    (hbad : ∀ q ∈ C, IsAxisPoint f v q → ¬ IsAxisGood f v q → q ∈ W ∧
      fibreDeriv (fibreDeriv (fibreDeriv f)) q first first first ≠ 0 ∧
      ∀ w : Y, w ≠ 0 → 0 < fibreDeriv (fibreDeriv f) q (inner₁ (0, w)) (inner₁ (0, w)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h S, IsAxisSmall v ε h ∧ IsCompact S ∧ S ⊆ W ∧ (∀ q ∉ S, h q = 0) ∧
      ∀ q ∈ C, IsAxisPoint (fun p ↦ f p + h p) v q → IsAxisGood (fun p ↦ f p + h p) v q :=
  exists_axisMove_of_boxes hU hf v hC hCU (fun q hq hp hg ↦ by
    obtain ⟨hqW, h3, hY⟩ := hbad q hq hp hg
    obtain ⟨c, hc, hcc, -, hbox⟩ := exists_lipsBox hW (hf.mono hWU) v hφ hqW hp h3 hY
    exact ⟨c, hc, hcc, hbox⟩) hε

end CobordismGeneral.FramedFunctions
