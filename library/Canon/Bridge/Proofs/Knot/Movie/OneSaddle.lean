/-
A cobordism on which the time has one critical point, a saddle, has Euler characteristic minus one.
-/
import Canon.BarNatan.MovieMap.Proofs.Euler
import Canon.Bridge.Proofs.Knot.Cobordism
import Canon.Lemmas.Riemannian.MaximumPrinciple
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.EulerChange
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.FineExistence
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Cobordisms with one saddle

If the time on a cobordism has a single critical point, at which the second derivative is
non-degenerate and takes both signs, every small shift of the cobordism has a single critical point
too, which is no extremum: away from the point the derivative of the time is bounded below, and
near it the gradient of the shifted time is close to an invertible linear map.  A fine shift shows
that the Euler characteristic is minus one.

## Main results

* `Knot.LinkCobordism.exists_forall_isShifted_existsUnique_isCriticalPoint`;
* `Knot.LinkCobordism.eulerCharacteristic_eq_neg_one_of_saddle`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Metric

namespace Knot

open Canon (SpaceTime IsSmallShift tangentSpan)

section Calculus

variable {φ : ℝ × ℝ → SpaceTime} {r : ℝ × ℝ} {w : SpaceTime → SpaceTime}

/-- The derivative of the time of a shifted point of a parametrization. -/
theorem fderiv_shiftedTime_apply (hφ : DifferentiableAt ℝ φ r) (hw : Differentiable ℝ w)
    (v : ℝ × ℝ) :
    fderiv ℝ (fun x => (φ x + w (φ x)).2) r v =
      (fderiv ℝ φ r v).2 + (fderiv ℝ w (φ r) (fderiv ℝ φ r v)).2 :=
  congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v)
    (((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).hasFDerivAt.comp r
      (hφ.hasFDerivAt.add ((hw _).hasFDerivAt.comp r hφ.hasFDerivAt))).fderiv)

/-- A shift changes the second derivative of the time in a parametrization by at most the products
of its derivatives with those of the parametrization. -/
theorem norm_fderiv_fderiv_shiftedTime_sub_le (hφ : ContDiffAt ℝ ∞ φ r) (hw : ContDiff ℝ ∞ w) :
    ‖fderiv ℝ (fderiv ℝ fun x => (φ x + w (φ x)).2) r -
        fderiv ℝ (fderiv ℝ fun x => (φ x).2) r‖ ≤
      ‖fderiv ℝ (fderiv ℝ w) (φ r)‖ * ‖fderiv ℝ φ r‖ * ‖fderiv ℝ φ r‖ +
        ‖fderiv ℝ w (φ r)‖ * ‖fderiv ℝ (fderiv ℝ φ) r‖ := by
  set π := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ
  have hd : ∀ᶠ x in 𝓝 r, DifferentiableAt ℝ φ x :=
    ((hφ.of_le (m := 1) (by simp)).eventually (by simp)).mono fun x hx =>
      hx.differentiableAt (by simp)
  have hw1 : Differentiable ℝ w := hw.differentiable (by simp)
  have h2 : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) r) r :=
    ((hφ.fderiv_right (m := 1) (by norm_cast)).differentiableAt (by simp)).hasFDerivAt
  have hw2 : HasFDerivAt (fun x => fderiv ℝ w (φ x))
      ((fderiv ℝ (fderiv ℝ w) (φ r)).comp (fderiv ℝ φ r)) r :=
    ((hw.fderiv_right (m := 1) (by norm_cast)).differentiable (by simp) _).hasFDerivAt.comp r
      hd.self_of_nhds.hasFDerivAt
  have h0 : HasFDerivAt (fun x => π.comp (fderiv ℝ φ x))
      ((ContinuousLinearMap.compL ℝ (ℝ × ℝ) SpaceTime ℝ π).comp (fderiv ℝ (fderiv ℝ φ) r)) r :=
    (ContinuousLinearMap.compL ℝ (ℝ × ℝ) SpaceTime ℝ π).hasFDerivAt.comp r h2
  have e0 : fderiv ℝ (fun x => (φ x).2) =ᶠ[𝓝 r] fun x => π.comp (fderiv ℝ φ x) :=
    hd.mono fun x hx => (π.hasFDerivAt.comp x hx.hasFDerivAt).fderiv
  have h1 := h0.add ((ContinuousLinearMap.compL ℝ (ℝ × ℝ) SpaceTime ℝ π).hasFDerivAt.comp r
    (hw2.clm_comp h2))
  have e1 : fderiv ℝ (fun x => (φ x + w (φ x)).2) =ᶠ[𝓝 r] fun x =>
      π.comp (fderiv ℝ φ x) + π.comp ((fderiv ℝ w (φ x)).comp (fderiv ℝ φ x)) :=
    hd.mono fun x hx => ContinuousLinearMap.ext fun v => fderiv_shiftedTime_apply hx hw1 v
  rw [e1.fderiv_eq, e0.fderiv_eq, h0.fderiv,
    (show HasFDerivAt (fun x => π.comp (fderiv ℝ φ x) +
      π.comp ((fderiv ℝ w (φ x)).comp (fderiv ℝ φ x))) _ r from h1).fderiv]
  refine (congrArg (fun L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ => ‖L‖)
    (add_sub_cancel_left _ _)).trans_le ?_
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun v u => ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    add_apply, ContinuousLinearMap.flip_apply, π, ContinuousLinearMap.coe_snd',
    map_add, Real.norm_eq_abs]
  refine (abs_add_le _ _).trans ?_
  rw [add_comm (‖fderiv ℝ (fderiv ℝ w) (φ r)‖ * ‖fderiv ℝ φ r‖ * ‖fderiv ℝ φ r‖), add_mul, add_mul]
  refine add_le_add ?_ ?_ <;> refine (Real.norm_eq_abs _).symm.trans_le ((norm_snd_le _).trans ?_)
  on_goal 1 => refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  on_goal 2 => refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
  · rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm₂ _ _ _).trans_eq
      (mul_assoc _ _ _)) (norm_nonneg _)
  · calc _ ≤ ‖fderiv ℝ (fderiv ℝ w) (φ r)‖ * (‖fderiv ℝ φ r‖ * ‖v‖) *
          (‖fderiv ℝ φ r‖ * ‖u‖) := by
          gcongr <;> exact ContinuousLinearMap.le_opNorm _ _
      _ = _ := by ring

/-- **Shifts of a saddle**: if the time in a parametrization has at `q` a critical point with a
second derivative that is non-degenerate and takes both signs, then on a ball about `q` every small
shift of the time has exactly one critical point, and takes both signs there as well. -/
theorem exists_forall_shiftedTime_existsUnique {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    (hφ : ContDiffOn ℝ ∞ φ V) {q : ℝ × ℝ} (hq : q ∈ V)
    (hc : fderiv ℝ (fun x => (φ x).2) q = 0)
    (hinj : Function.Injective (fderiv ℝ (fderiv ℝ fun x => (φ x).2) q)) {v₁ v₂ : ℝ × ℝ}
    (hpos : 0 < fderiv ℝ (fderiv ℝ fun x => (φ x).2) q v₁ v₁)
    (hneg : fderiv ℝ (fderiv ℝ fun x => (φ x).2) q v₂ v₂ < 0) :
    ∃ δ > 0, closedBall q δ ⊆ V ∧ ∃ η > 0, ∀ w, IsSmallShift η w → ∃ r₀ ∈ closedBall q δ,
      (∀ r ∈ closedBall q δ, fderiv ℝ (fun x => (φ x + w (φ x)).2) r = 0 ↔ r = r₀) ∧
        0 < fderiv ℝ (fderiv ℝ fun x => (φ x + w (φ x)).2) r₀ v₁ v₁ ∧
        fderiv ℝ (fderiv ℝ fun x => (φ x + w (φ x)).2) r₀ v₂ v₂ < 0 := by
  set π := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ
  have hat : ∀ x ∈ V, ContDiffAt ℝ ∞ φ x := fun x hx => hφ.contDiffAt (hV.mem_nhds hx)
  have hf : ∀ x ∈ V, ContDiffAt ℝ ∞ (fun y => (φ y).2) x := fun x hx =>
    π.contDiff.contDiffAt.comp x (hat x hx)
  set H := fderiv ℝ (fderiv ℝ fun x => (φ x).2) q
  obtain ⟨E, hE⟩ : ∃ E : (ℝ × ℝ) ≃L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ),
      (E : (ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ)) = H := by
    refine ⟨(H.toLinearMap.linearEquivOfInjective hinj ?_).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun x => rfl⟩
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := ℝ × ℝ) (F' := ℝ)).finrank_eq,
      Module.finrank_linearMap, Module.finrank_self, mul_one]
  set N := ‖(E.symm : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ × ℝ)‖₊
  have hN : (0 : ℝ) < N := by
    rcases E.subsingleton_or_norm_symm_pos with h | h
    · exact absurd (Subsingleton.elim ((1, 0) : ℝ × ℝ) 0) (by simp)
    · exact h
  set c := min ((N : ℝ)⁻¹ / 4) (min (H v₁ v₁ / (4 * (‖v₁‖ ^ 2 + 1)))
    (-H v₂ v₂ / (4 * (‖v₂‖ ^ 2 + 1))))
  have hneg' : 0 < -H v₂ v₂ := neg_pos.2 hneg
  have hc0 : 0 < c := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  set M := max ‖fderiv ℝ φ q‖ ‖fderiv ℝ (fderiv ℝ φ) q‖ + 1
  have hM : 0 < M := by positivity
  have hcont : ∀ᶠ x in 𝓝 q, x ∈ V ∧ ‖fderiv ℝ φ x‖ < M ∧ ‖fderiv ℝ (fderiv ℝ φ) x‖ < M ∧
      ‖fderiv ℝ (fderiv ℝ fun y => (φ y).2) x - H‖ < c := by
    have hD := (hat q hq).fderiv_right (m := ∞) (by simp)
    have hD2 := (hD.fderiv_right (m := ∞) (by simp)).continuousAt
    have hH := (((hf q hq).fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞)
      (by simp)).continuousAt
    exact (eventually_mem_set.2 (hV.mem_nhds hq)).and
      ((hD.continuousAt.norm.eventually_lt continuousAt_const
          (lt_add_of_le_of_pos (le_max_left _ _) one_pos)).and
        ((hD2.norm.eventually_lt continuousAt_const
          (lt_add_of_le_of_pos (le_max_right _ _) one_pos)).and
        ((hH.sub continuousAt_const).norm.eventually_lt continuousAt_const
          (by simpa [H] using hc0))))
  obtain ⟨δ, hδ, hball⟩ := nhds_basis_closedBall.eventually_iff.1 hcont
  have hcN : 4 * c ≤ (N : ℝ)⁻¹ := by linarith [show c ≤ (N : ℝ)⁻¹ / 4 from min_le_left _ _]
  refine ⟨δ, hδ, fun x hx => (hball hx).1, min (c / (M * M + M)) (((N : ℝ)⁻¹ - 2 * c) * δ / M),
    lt_min (by positivity) (div_pos (mul_pos (by linarith) hδ) hM), fun w hw => ?_⟩
  set η := min (c / (M * M + M)) (((N : ℝ)⁻¹ - 2 * c) * δ / M)
  have hη : η * (M * M + M) ≤ c := (le_div_iff₀ (by positivity)).1 (min_le_left _ _)
  set F := fun x => (φ x + w (φ x)).2
  have hF : ∀ x ∈ V, ContDiffAt ℝ ∞ F x := fun x hx => π.contDiff.contDiffAt.comp x
    ((hat x hx).add (hw.contDiff.contDiffAt.comp x (hat x hx)))
  have hnear : ∀ x ∈ closedBall q δ, ‖fderiv ℝ (fderiv ℝ F) x - H‖ ≤ 2 * c := fun x hx => by
    obtain ⟨hxV, h1, h2, h3⟩ := hball hx
    refine (norm_sub_le_norm_sub_add_norm_sub _ (fderiv ℝ (fderiv ℝ fun y => (φ y).2) x) _).trans ?_
    have h4 := norm_fderiv_fderiv_shiftedTime_sub_le (hat x hxV) hw.contDiff
    have h5 : ‖fderiv ℝ (fderiv ℝ w) (φ x)‖ * ‖fderiv ℝ φ x‖ * ‖fderiv ℝ φ x‖ +
        ‖fderiv ℝ w (φ x)‖ * ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ η * M * M + η * M := by
      have := hw.nonneg
      gcongr
      all_goals first
        | exact hw.norm_fderiv_fderiv_le _ | exact h1.le | exact hw.norm_fderiv_le _
    linarith
  have happ : ApproximatesLinearOn (fderiv ℝ F) (E : (ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ))
      (closedBall q δ) (2 * c).toNNReal := by
    rw [hE]
    intro x hx y hy
    rw [Real.coe_toNNReal _ (by positivity)]
    exact (convex_closedBall q δ).norm_image_sub_le_of_norm_fderiv_le'
      (fun z hz => ((hF z (hball hz).1).fderiv_right (m := 1) (by norm_cast)).differentiableAt
        (by simp)) hnear hy hx
  have hinjOn : InjOn (fderiv ℝ F) (closedBall q δ) := happ.injOn <| Or.inr <| by
    rw [← NNReal.coe_lt_coe, NNReal.coe_inv, Real.coe_toNNReal _ (by positivity)]
    show 2 * c < (N : ℝ)⁻¹
    linarith
  have h0 : (0 : (ℝ × ℝ) →L[ℝ] ℝ) ∈ closedBall (fderiv ℝ F q) (((N : ℝ)⁻¹ - 2 * c) * δ) := by
    rw [mem_closedBall, dist_zero_left]
    refine le_trans ?_ ((le_div_iff₀ hM).1 (min_le_right (c / (M * M + M)) _))
    refine ContinuousLinearMap.opNorm_le_bound _ (by have := hw.nonneg; positivity) fun v => ?_
    rw [fderiv_shiftedTime_apply ((hat q hq).differentiableAt (by simp))
      (hw.contDiff.differentiable (by simp))]
    have hz : (fderiv ℝ φ q v).2 = 0 := by
      have := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v) ((π.hasFDerivAt.comp q
        ((hat q hq).differentiableAt (by simp)).hasFDerivAt).fderiv.symm.trans hc)
      simpa [π] using this
    rw [hz, zero_add, mul_assoc]
    exact (norm_snd_le _).trans (((fderiv ℝ w (φ q)).le_opNorm _).trans
      (mul_le_mul (hw.norm_fderiv_le _) (((fderiv ℝ φ q).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hball (mem_closedBall_self hδ.le)).2.1.le (norm_nonneg _)))
        (norm_nonneg _) hw.nonneg))
  obtain ⟨r₀, hr₀, hzero⟩ :=
    happ.surjOn_closedBall_of_nonlinearRightInverse E.toNonlinearRightInverse hδ.le subset_rfl
      (by rw [Real.coe_toNNReal _ (by positivity)]; exact h0)
  refine ⟨r₀, hr₀, fun r hr => ⟨fun h => hinjOn hr hr₀ (h.trans hzero.symm), fun h => h ▸ hzero⟩,
    ?_, ?_⟩
  all_goals
    have key : ∀ v : ℝ × ℝ, |fderiv ℝ (fderiv ℝ F) r₀ v v - H v v| ≤ 2 * c * (‖v‖ ^ 2 + 1) := by
      intro v
      have := ((fderiv ℝ (fderiv ℝ F) r₀ - H).le_opNorm₂ v v).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hnear r₀ hr₀) (norm_nonneg _))
          (norm_nonneg _))
      simp only [sub_apply, Real.norm_eq_abs] at this
      nlinarith
  · have h := (le_div_iff₀ (by positivity)).1
      (show c ≤ H v₁ v₁ / (4 * (‖v₁‖ ^ 2 + 1)) from (min_le_right _ _).trans (min_le_left _ _))
    linarith [(abs_le.1 (key v₁)).1]
  · have h := (le_div_iff₀ (by positivity)).1
      (show c ≤ -H v₂ v₂ / (4 * (‖v₂‖ ^ 2 + 1)) from (min_le_right _ _).trans (min_le_right _ _))
    linarith [(abs_le.1 (key v₂)).2]

end Calculus

namespace LinkCobordism

variable {n₀ n₁ : ℕ} {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}

/-- A point of a shifted surface is critical exactly where the shifted tangent vectors are
horizontal. -/
theorem isCriticalPoint_add_iff (S : LinkCobordism L₀ L₁) {ε : ℝ} {w : SpaceTime → SpaceTime}
    (hw : IsSmallShift ε w) (hε : ε ≤ 1 / 2)
    {T : Canon.LinkCobordism L₀.toPeriodOne L₁.toPeriodOne} (hT : S.toSlab.IsShifted w T)
    {x : SpaceTime} (hx : x ∈ S.surface) :
    T.IsCriticalPoint (x + w x) ↔
      ∀ u ∈ tangentSpan S.surface x, (u + fderiv ℝ w x u).2 = 0 := by
  have hcar : T.carrier = (fun q => q + w q) '' S.surface := hT.carrier_eq
  unfold Canon.LinkCobordism.IsCriticalPoint
  rw [hcar]
  refine ⟨fun h u hu => h.2 _ ((hw.mem_tangentSpan_image_iff hε).2 ⟨u, hu, rfl⟩),
    fun h => ⟨mem_image_of_mem _ hx, fun v hv => ?_⟩⟩
  obtain ⟨u, hu, rfl⟩ := (hw.mem_tangentSpan_image_iff hε).1 hv
  exact h u hu

/-- **Shifts of a surface with one saddle**: if the time on a cobordism has only one critical
point, inside the slab, at which the second derivative is non-degenerate and takes both signs, so
every small shift has only one critical point, inside the slab and no extremum. -/
theorem exists_forall_isShifted_existsUnique_isCriticalPoint (S : LinkCobordism L₀ L₁)
    {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → SpaceTime} (hφ : IsPositiveChart S.carrier S.coframe V φ)
    {q : ℝ × ℝ} (hq : q ∈ V) (ht : (φ q).2 ∈ Ioo (0 : ℝ) 1)
    (hc : fderiv ℝ (fun x => (φ x).2) q = 0)
    (hinj : Function.Injective (fderiv ℝ (fderiv ℝ fun x => (φ x).2) q))
    (hpos : ∃ v, 0 < fderiv ℝ (fderiv ℝ fun x => (φ x).2) q v v)
    (hneg : ∃ v, fderiv ℝ (fderiv ℝ fun x => (φ x).2) q v v < 0)
    (honly : ∀ V' ψ, IsPositiveChart S.carrier S.coframe V' ψ → ∀ r ∈ V', ψ r ∈ S.surface →
      fderiv ℝ (fun x => (ψ x).2) r = 0 → ψ r = φ q) :
    ∃ η > 0, ∀ w, IsSmallShift η w → ∀ T, S.toSlab.IsShifted w T → ∃ m,
      T.IsCriticalPoint m ∧ m.2 ∈ Ioo (0 : ℝ) 1 ∧ (∀ p, T.IsCriticalPoint p → p = m) ∧
        ¬ IsLocalMinOn (fun z : SpaceTime => z.2) T.carrier m ∧
        ¬ IsLocalMaxOn (fun z : SpaceTime => z.2) T.carrier m := by
  set π := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ
  set V₁ := V ∩ φ ⁻¹' {p | p.2 ∈ Ioo (0 : ℝ) 1}
  have hV₁ : IsOpen V₁ := hφ.contDiffOn.continuousOn.isOpen_inter_preimage hφ.isOpen
    (isOpen_Ioo.preimage continuous_snd)
  have hsurf : ∀ x ∈ V₁, φ x ∈ S.surface := fun x hx =>
    ⟨hφ.mapsTo hx.1, hx.2.1.le, hx.2.2.le⟩
  obtain ⟨v₁, hv₁⟩ := hpos
  obtain ⟨v₂, hv₂⟩ := hneg
  obtain ⟨δ, hδ, hsub, η₀, hη₀, hnear⟩ := exists_forall_shiftedTime_existsUnique hV₁
    (hφ.contDiffOn.mono inter_subset_left) ⟨hq, ht⟩ hc hinj hv₁ hv₂
  obtain ⟨U₀, hU₀, himg₀⟩ := hφ.exists_isOpen_image
    ((ball_subset_closedBall.trans hsub).trans inter_subset_left) (isOpen_ball (x := q) (ε := δ))
  have hqU : φ q ∈ U₀ := (himg₀ ▸ mem_image_of_mem φ (mem_ball_self hδ) :
    φ q ∈ S.carrier ∩ U₀).2
  -- away from the saddle some tangent vector stays far from horizontal
  obtain ⟨η₁, hη₁, hfar⟩ : ∃ η > 0, ∀ w, IsSmallShift η w → ∀ x ∈ S.surface \ U₀,
      ∃ u ∈ tangentSpan S.surface x, (u + fderiv ℝ w x u).2 ≠ 0 := by
    refine IsCompact.induction_on (p := fun A => ∃ η > 0, ∀ w, IsSmallShift η w → ∀ x ∈ A,
      ∃ u ∈ tangentSpan S.surface x, (u + fderiv ℝ w x u).2 ≠ 0) (S.isCompact'.diff hU₀)
      ⟨1, one_pos, fun _ _ x hx => hx.elim⟩
      (fun A B hAB ⟨η, hη, hB⟩ => ⟨η, hη, fun w hw x hx => hB w hw x (hAB hx)⟩)
      (fun A B ⟨η, hη, hA⟩ ⟨η', hη', hB⟩ => ⟨min η η', lt_min hη hη', fun w hw x hx =>
        hx.elim (hA w (hw.mono (min_le_left _ _)) x) (hB w (hw.mono (min_le_right _ _)) x)⟩)
      fun x₀ hx₀ => ?_
    obtain ⟨V', ψ, hψ, r, hr, rfl⟩ := S.exists_chart' x₀ hx₀.1.1
    obtain ⟨v, hv⟩ : ∃ v, (fderiv ℝ ψ r v).2 ≠ 0 := by
      by_contra hall
      push Not at hall
      refine hx₀.2 (honly V' ψ hψ r hr hx₀.1 ?_ ▸ hqU)
      refine (π.hasFDerivAt.comp r (hψ.differentiableAt hr).hasFDerivAt).fderiv.trans ?_
      exact ContinuousLinearMap.ext fun v => hall v
    have hD : ContinuousOn (fun y => fderiv ℝ ψ y v) V' :=
      ((hψ.contDiffOn.continuousOn_fderiv_of_isOpen hψ.isOpen (by simp)).clm_apply
        continuousOn_const)
    set c := |(fderiv ℝ ψ r v).2| / 2
    set M := ‖fderiv ℝ ψ r v‖ + 1
    have hc0 : 0 < c := half_pos (abs_pos.2 hv)
    set W := V' ∩ (fun y => fderiv ℝ ψ y v) ⁻¹' {u | ‖u‖ < M ∧ c < |u.2|}
    have hW : IsOpen W := hD.isOpen_inter_preimage hψ.isOpen
      ((isOpen_lt continuous_norm continuous_const).inter
        (isOpen_lt continuous_const continuous_snd.abs))
    have hrW : r ∈ W := ⟨hr, lt_add_one _, half_lt_self (abs_pos.2 hv)⟩
    obtain ⟨U, hU, himg⟩ := hψ.exists_isOpen_image inter_subset_left hW
    have hrU : ψ r ∈ U := (himg ▸ mem_image_of_mem ψ hrW : ψ r ∈ S.carrier ∩ U).2
    refine ⟨(S.surface \ U₀) ∩ U, inter_mem_nhdsWithin _ (hU.mem_nhds hrU), c / M,
      by positivity, fun w hw x hx => ?_⟩
    obtain ⟨y, ⟨hy, hyM, hyc⟩, rfl⟩ : x ∈ ψ '' W := himg ▸ ⟨hx.1.1.1, hx.2⟩
    refine ⟨fderiv ℝ ψ y v, (S.tangentSpan_surface hψ hy hx.1.1).symm ▸ ⟨v, rfl⟩, fun h => ?_⟩
    have hb : |(fderiv ℝ w (ψ y) (fderiv ℝ ψ y v)).2| ≤ c / M * M :=
      (norm_snd_le _).trans (((fderiv ℝ w (ψ y)).le_opNorm _).trans
        (mul_le_mul (hw.norm_fderiv_le _) hyM.le (norm_nonneg _) (by positivity)))
    rw [div_mul_cancel₀ _ (by positivity : M ≠ 0)] at hb
    rw [Prod.snd_add] at h
    rw [eq_neg_of_add_eq_zero_left h, abs_neg] at hyc
    exact hyc.not_ge hb
  refine ⟨min (min η₀ η₁) (1 / 2), by positivity, fun w hw T hT => ?_⟩
  have hhalf : IsSmallShift (1 / 2) w := hw.mono (min_le_right _ _)
  obtain ⟨r₀, hr₀, huniq, hp, hn⟩ :=
    hnear w (hw.mono ((min_le_left _ _).trans (min_le_left _ _)))
  set F := fun x => (φ x + w (φ x)).2
  have hw1 : Differentiable ℝ w := hw.contDiff.differentiable (by simp)
  -- in the parametrization the critical points are those of the shifted time
  have hcrit : ∀ r ∈ closedBall q δ, (T.IsCriticalPoint (φ r + w (φ r)) ↔ r = r₀) := fun r hr => by
    obtain ⟨hrV, -⟩ := hsub hr
    rw [S.isCriticalPoint_add_iff hhalf le_rfl hT (hsurf r (hsub hr)),
      S.tangentSpan_surface hφ hrV (hsurf r (hsub hr)), ← huniq r hr]
    constructor
    · exact fun h => ContinuousLinearMap.ext fun v =>
        (fderiv_shiftedTime_apply (hφ.differentiableAt hrV) hw1 v).trans (h _ ⟨v, rfl⟩)
    · rintro h _ ⟨v, rfl⟩
      exact (fderiv_shiftedTime_apply (hφ.differentiableAt hrV) hw1 v).symm.trans
        (congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v) h)
  have hat : ContDiffAt ℝ ∞ φ r₀ :=
    hφ.contDiffOn.contDiffAt (hφ.isOpen.mem_nhds (hsub hr₀).1)
  have hF : ContDiffAt ℝ ∞ F r₀ := π.contDiff.contDiffAt.comp r₀
    (hat.add (hw.contDiff.contDiffAt.comp r₀ hat))
  have htend : Tendsto (fun x => φ x + w (φ x)) (𝓝 r₀) (𝓝[T.carrier] (φ r₀ + w (φ r₀))) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hat.continuousAt.add
      (hw.contDiff.continuous.continuousAt.comp hat.continuousAt), ?_⟩
    filter_upwards [hV₁.mem_nhds (hsub hr₀)] with x hx
    rw [hT.carrier_eq]
    exact mem_image_of_mem _ (hsurf x hx)
  refine ⟨φ r₀ + w (φ r₀), (hcrit r₀ hr₀).2 rfl,
    (hhalf.snd_mem_Ioo_iff le_rfl _).2 (hsub hr₀).2, fun p hpc => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := (hT.carrier_eq ▸ hpc.1 : p ∈ (fun z => z + w z) '' S.surface)
    by_cases hxU : x ∈ U₀
    · obtain ⟨r, hr, rfl⟩ : x ∈ φ '' ball q δ := himg₀ ▸ ⟨hx.1, hxU⟩
      rw [(hcrit r (ball_subset_closedBall hr)).1 hpc]
    · obtain ⟨u, hu, hne⟩ :=
        hfar w (hw.mono ((min_le_left _ _).trans (min_le_right _ _))) x ⟨hx, hxU⟩
      exact absurd ((S.isCriticalPoint_add_iff hhalf le_rfl hT hx).1 hpc u hu) hne
  · have hmin : IsLocalMin F r₀ := htend.eventually h
    linarith [hmin.fderiv_fderiv_nonneg (hF.of_le (by norm_cast)) v₂]
  · have hmin : IsLocalMin (fun x => -F x) r₀ := by
      filter_upwards [htend.eventually h] with x hx using neg_le_neg hx
    have h2 := hmin.fderiv_fderiv_nonneg (hF.neg.of_le (by norm_cast)) v₁
    rw [show (fderiv ℝ fun x => -F x) = fun x => -fderiv ℝ F x from
      funext fun x => fderiv_fun_neg, fderiv_fun_neg] at h2
    simp only [neg_apply] at h2
    linarith

/-- **The Euler characteristic of a cobordism with one saddle**: if the time on a cobordism
between drawn links has only one critical point, inside the slab, at which the second derivative
is non-degenerate and takes both signs, the Euler characteristic is minus one. -/
theorem eulerCharacteristic_eq_neg_one_of_saddle {X Y : Σ P : Diagram.PD, P.Orientation}
    {F : Frame X} {G : Frame Y} (S : LinkCobordism F.link G.link) {V : Set (ℝ × ℝ)}
    {φ : ℝ × ℝ → SpaceTime} (hφ : IsPositiveChart S.carrier S.coframe V φ) {q : ℝ × ℝ}
    (hq : q ∈ V) (ht : (φ q).2 ∈ Ioo (0 : ℝ) 1) (hc : fderiv ℝ (fun x => (φ x).2) q = 0)
    (hinj : Function.Injective (fderiv ℝ (fderiv ℝ fun x => (φ x).2) q))
    (hpos : ∃ v, 0 < fderiv ℝ (fderiv ℝ fun x => (φ x).2) q v v)
    (hneg : ∃ v, fderiv ℝ (fderiv ℝ fun x => (φ x).2) q v v < 0)
    (honly : ∀ V' ψ, IsPositiveChart S.carrier S.coframe V' ψ → ∀ r ∈ V', ψ r ∈ S.surface →
      fderiv ℝ (fun x => (ψ x).2) r = 0 → ψ r = φ q) :
    AlgebraicTopology.eulerCharacteristic S.surface = -1 := by
  obtain ⟨η, hη, hcrit⟩ :=
    S.exists_forall_isShifted_existsUnique_isCriticalPoint hφ hq ht hc hinj hpos hneg honly
  obtain ⟨w, hw, hall⟩ := Canon.LinkCobordism.exists_shift_forall_isFine
    (fun _ : Unit => S.toSlab)
    (fun _ => Canon.LinkCobordism.IsSliceAt.isGenericOver_of_drawing S.toSlab.slice_zero
      F.toDrawing)
    (fun _ => Canon.LinkCobordism.IsSliceAt.isGenericOver_of_drawing S.toSlab.slice_one
      G.toDrawing) hη
  obtain ⟨T, hiso, hcar, hfr, hfine⟩ := hall ()
  obtain ⟨m, hm, hmI, honly', hmin, hmax⟩ := hcrit w hw T ⟨hcar, hfr⟩
  have h := hfine.hasEulerChar_below_of_critical subset_rfl hm hmI (fun p hp _ => honly' p hp)
    (d := -1) (.inr ⟨rfl, hmin, hmax⟩) T.hasEulerChar_below_zero
  have hbelow : T.below 1 = T.carrier :=
    Set.ext fun p => ⟨fun hp => hp.1, fun hp => ⟨hp, (T.mem_slab p hp).2⟩⟩
  rw [hbelow] at h
  rw [← eulerCharacteristic_toSlab,
    Canon.LinkCobordism.eulerCharacteristic_eq_of_isotopic F.toDrawing G.toDrawing hiso,
    h.eulerCharacteristic_eq]
  norm_num

end LinkCobordism

end Knot

end
