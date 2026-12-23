/-
Holomorphic half-cylinders in coordinates near a closed orbit.
-/
import Canon.Lemmas.EmbeddedContact.Ends.Tube
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphAtInjOn
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Half-cylinders in coordinates near a closed orbit

A half-cylinder that tends to a closed curve is close to it at large heights.  There it lifts to the
coordinates near the curve.  If it is holomorphic, then so is the lift.

## Main results

* `EmbeddedContact.Ends.exists_tubeLift`: the lift.
* `EmbeddedContact.Ends.IsTube.exists_isHalfCylinder`: the lift is a half-cylinder close to the
  cylinder over the orbit.
-/

open Filter Topology Set Function Module
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact.Ends

/-- Properties that hold near each point of a circle hold near the circle. -/
theorem eventually_forall_of_periodic {A : Type*} [TopologicalSpace A] {a₀ : A} {P : ℝ → A → Prop}
    (h : ∀ θ, ∀ᶠ x in 𝓝 (a₀, θ), P x.2 x.1) (hP : ∀ a, Periodic (P · a) 1) :
    ∀ᶠ a in 𝓝 a₀, ∀ θ, P θ a := by
  filter_upwards [isCompact_Icc.eventually_forall_of_forall_eventually (K := Icc (0 : ℝ) 1)
    (P := fun a θ => P θ a) fun θ _ => h θ] with a ha θ
  obtain ⟨y, hy, h1⟩ := (hP a).exists_mem_Ico₀ one_pos θ
  exact h1 ▸ ha y (Ico_subset_Icc_self hy)

private theorem apply_add {M : Type*} {Ψ : ℝ × ℂ → M} (h1 : ∀ θ w, Ψ (θ + 1, w) = Ψ (θ, w)) (θ : ℝ)
    (a : ℝ × ℂ) : Ψ ((θ + 1, 0) + a) = Ψ ((θ, 0) + a) := by
  have h2 : ((θ + 1, 0) + a : ℝ × ℂ) = (θ + a.1 + 1, 0 + a.2) :=
    Prod.ext (add_right_comm θ 1 a.1) rfl
  rw [h2, h1]
  rfl

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {Ψ : ℝ × ℂ → M}

section Lift

variable (hΨ : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Ψ) (h1 : ∀ θ w, Ψ (θ + 1, w) = Ψ (θ, w))
include hΨ h1

/-- The differential of the coordinates is periodic. -/
private theorem mfderiv_add_one (θ : ℝ) (w : ℂ) :
    (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (θ + 1, w) : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (θ, w) := by
  have h2 : HasFDerivAt (fun p : ℝ × ℂ => (p.1 + 1, p.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod (.snd ℝ ℝ ℂ)) (θ, w) :=
    (hasFDerivAt_fst.add_const 1).prodMk hasFDerivAt_snd
  have h3 : Ψ ∘ (fun p : ℝ × ℂ => (p.1 + 1, p.2)) = Ψ := funext fun p => h1 p.1 p.2
  have h4 := (hΨ.mdifferentiable (by simp) (θ + 1, w)).hasMFDerivAt.comp (θ, w) h2.hasMFDerivAt
  rw [h3] at h4
  exact ContinuousLinearMap.ext fun v => (DFunLike.congr_fun h4.mfderiv v).symm

variable [IsManifold (𝓡 3) ∞ M]
  (hb : ∀ θ : ℝ, Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (θ, 0)))
include hb

/-- The coordinates are a local diffeomorphism near the curve. -/
private theorem eventually_bijective :
    ∀ᶠ w in 𝓝 (0 : ℂ), ∀ θ : ℝ, Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (θ, w)) :=
  eventually_forall_of_periodic (fun θ => (continuous_swap.tendsto ((0 : ℂ), θ)).eventually
    (Manifold.eventually_bijective_mfderiv (hΨ.contMDiffAt.of_le (by simp)) (hb θ))) fun w θ =>
      congrArg (fun L : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) => Bijective L)
        (mfderiv_add_one hΨ h1 θ w)

omit hb h1 in
private theorem isLocalDiffeomorphAt {p : ℝ × ℂ}
    (hp : Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ p)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Ψ p :=
  Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
    (.of_forall fun _ => hΨ.contMDiffAt) hp

/-- The coordinates are injective on small balls of the same size. -/
private theorem eventually_injective : ∀ᶠ a in 𝓝 (0 : (ℝ × ℂ) × (ℝ × ℂ)), ∀ θ : ℝ,
    Ψ ((θ, 0) + a.1) = Ψ ((θ, 0) + a.2) → a.1 = a.2 := by
  refine eventually_forall_of_periodic (fun θ => ?_) fun a θ => ?_
  · obtain ⟨U, hU, h2⟩ := (isLocalDiffeomorphAt hΨ (hb θ)).exists_injOn
    have h3 (f : (ℝ × ℂ) × (ℝ × ℂ) → ℝ × ℂ) (hf : Continuous f) (h0 : f 0 = 0) :
        ∀ᶠ x : ((ℝ × ℂ) × (ℝ × ℂ)) × ℝ in 𝓝 (0, θ), (x.2, 0) + f x.1 ∈ U := by
      have h4 : Continuous fun x : ((ℝ × ℂ) × (ℝ × ℂ)) × ℝ => (x.2, (0 : ℂ)) + f x.1 := by
        fun_prop
      exact h4.continuousAt.preimage_mem_nhds (by simpa [h0] using hU)
    filter_upwards [h3 _ continuous_fst rfl, h3 _ continuous_snd rfl] with x hx hx' h4
    exact add_left_cancel (h2 hx hx' h4)
  · simp only [apply_add h1]

/-- Points near the curve have coordinates. -/
private theorem mem_nhdsSet [T2Space M] {δ : ℝ} (hδ : 0 < δ) :
    {x : M × M | ∀ θ : ℝ, Ψ (θ, 0) = x.2 → ∃ a, ‖a‖ < δ ∧ Ψ ((θ, 0) + a) = x.1} ∈
      𝓝ˢ (diagonal M) := by
  refine mem_nhdsSet_iff_forall.2 ?_
  rintro ⟨x, y⟩ (rfl : x = y)
  refine eventually_forall_of_periodic (fun θ => ?_) fun x θ => ?_
  · have h2 : Tendsto (fun z : (M × M) × ℝ => Ψ (z.2, 0)) (𝓝 ((x, x), θ)) (𝓝 (Ψ (θ, 0))) :=
      (hΨ.continuous.comp (by fun_prop)).tendsto ((x, x), θ)
    have h3 : Tendsto (fun z : (M × M) × ℝ => z.1.2) (𝓝 ((x, x), θ)) (𝓝 x) :=
      (by fun_prop : Continuous fun z : (M × M) × ℝ => z.1.2).tendsto ((x, x), θ)
    by_cases hx : Ψ (θ, 0) = x
    · have h4 : Ψ '' Metric.ball (θ, 0) (δ / 2) ∈ 𝓝 x := by
        rw [← hx, ← (isLocalDiffeomorphAt hΨ (hb θ)).map_nhds_eq']
        exact image_mem_map (Metric.ball_mem_nhds _ (half_pos hδ))
      have h5 : Tendsto (fun z : (M × M) × ℝ => z.1.1) (𝓝 ((x, x), θ)) (𝓝 x) :=
        (by fun_prop : Continuous fun z : (M × M) × ℝ => z.1.1).tendsto ((x, x), θ)
      have h6 : Tendsto (fun z : (M × M) × ℝ => z.2) (𝓝 ((x, x), θ)) (𝓝 θ) :=
        continuous_snd.tendsto ((x, x), θ)
      filter_upwards [h5 h4, h6 (Metric.ball_mem_nhds θ (half_pos hδ))] with z ⟨p, hp, hpz⟩ hz _
      refine ⟨p - (z.2, 0), ?_, by rwa [add_sub_cancel]⟩
      have h7 : ‖((θ, 0) - (z.2, 0) : ℝ × ℂ)‖ < δ / 2 := by
        rw [Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _),
          norm_sub_rev]
        exact mem_ball_iff_norm.1 hz
      have h8 := norm_add_le (p - (θ, 0)) ((θ, 0) - (z.2, 0))
      rw [sub_add_sub_cancel] at h8
      linarith [mem_ball_iff_norm.1 hp]
    · filter_upwards [(h2.prodMk_nhds h3) (isClosed_diagonal.isOpen_compl.mem_nhds hx)] with z hz h4
      exact absurd h4 hz
  · simp only [apply_add h1, h1]

/-- **Half-cylinders close to a closed curve lift** to coordinates near the curve. -/
theorem exists_tubeLift [T2Space M] {P : ℂ → Prop} (hP : ∀ᶠ w in 𝓝 0, P w) {v : ℝ × ℝ → M} {s₀ : ℝ}
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ v {z | s₀ < z.1})
    (hv1 : ∀ s t, s₀ < s → v (s, t + 1) = v (s, t))
    (hW : ∀ W ∈ 𝓝ˢ (diagonal M), ∀ᶠ s in atTop, ∀ t, (v (s, t), Ψ (t, 0)) ∈ W) :
    ∃ s₁, s₀ < s₁ ∧ ∃ p : ℝ × ℝ → ℝ × ℂ, ContDiffOn ℝ ∞ p {z | s₁ < z.1} ∧
      (∀ z : ℝ × ℝ, s₁ < z.1 → P (p z).2 ∧ Ψ (p z) = v z) ∧
      (∀ s t, s₁ < s → p (s, t + 1) = p (s, t) + (1, 0)) ∧
      Tendsto (fun z => p z - (z.2, 0)) (comap Prod.fst atTop) (𝓝 0) := by
  -- the size of the balls
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_injective hΨ h1 hb)
  obtain ⟨δ', hδ', h3⟩ :=
    Metric.eventually_nhds_iff_ball.1 ((eventually_bijective hΨ h1 hb).and hP)
  have hinj {θ : ℝ} {a b : ℝ × ℂ} (ha : ‖a‖ < δ) (hb : ‖b‖ < δ)
      (hab : Ψ ((θ, 0) + a) = Ψ ((θ, 0) + b)) : a = b :=
    h2 (a, b) (mem_ball_zero_iff.2 (max_lt ha hb)) θ hab
  have hex {ε : ℝ} (hε : 0 < ε) : ∀ᶠ s in atTop, ∀ t : ℝ, ∃ a, ‖a‖ < ε ∧
      Ψ ((t, 0) + a) = v (s, t) :=
    (hW _ (mem_nhdsSet hΨ h1 hb hε)).mono fun s hs t => hs t t rfl
  obtain ⟨s₁, hs₁⟩ := ((eventually_gt_atTop s₀).and (hex (lt_min hδ hδ'))).exists_forall_of_atTop
  have h4 (z : ℝ × ℝ) (hz : s₁ < z.1) : ∃ a, ‖a‖ < min δ δ' ∧ Ψ ((z.2, 0) + a) = v z :=
    (hs₁ z.1 hz.le).2 z.2
  choose! a ha hav using h4
  have hs₀ : s₀ < s₁ := (hs₁ s₁ le_rfl).1
  have haδ (z : ℝ × ℝ) (hz : s₁ < z.1) : ‖a z‖ < δ := (ha z hz).trans_le (min_le_left _ _)
  let p (z : ℝ × ℝ) : ℝ × ℂ := (z.2, 0) + a z
  have hp (z : ℝ × ℝ) (hz : s₁ < z.1) := h3 (a z).2 (mem_ball_zero_iff.2
    (((norm_snd_le (a z)).trans_lt (ha z hz)).trans_le (min_le_right _ _)))
  have hpz (z : ℝ × ℝ) : p z = (z.2 + (a z).1, (a z).2) := Prod.ext rfl (zero_add _)
  have hU : IsOpen {z : ℝ × ℝ | s₁ < z.1} := isOpen_lt continuous_const continuous_fst
  have hsmooth (z : ℝ × ℝ) (hz : s₁ < z.1) : ContDiffAt ℝ ∞ p z := by
    have h4 : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Ψ (p z) :=
      isLocalDiffeomorphAt hΨ (hpz z ▸ (hp z hz).1 _)
    have h5 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ v z := hv.contMDiffAt
      ((isOpen_lt continuous_const continuous_fst).mem_nhds (hs₀.trans hz))
    have h6 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℂ) ∞ (fun y => h4.localInverse (v y)) z :=
      ContMDiffAt.comp z (by
        rw [← hav z hz]
        exact h4.localInverse_contMDiffAt) h5
    have h7 : h4.localInverse (v z) = p z := by
      rw [← hav z hz]
      exact h4.localInverse_left_inv h4.localInverse_mem_target
    have h8 : ∀ᶠ y in 𝓝 z, ‖h4.localInverse (v y) - (y.2, 0)‖ < δ := by
      have h8 : ContinuousAt (fun y : ℝ × ℝ => ‖h4.localInverse (v y) - (y.2, (0 : ℂ))‖) z :=
        (h6.continuousAt.sub (by fun_prop)).norm
      refine h8.eventually_lt continuousAt_const ?_
      rw [h7, add_sub_cancel_left]
      exact haδ z hz
    have h9 : ∀ᶠ x in 𝓝 (v z), Ψ (h4.localInverse x) = x := by
      rw [← hav z hz]
      exact h4.localInverse_eventuallyEq_right
    refine h6.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [h8, h5.continuousAt.eventually h9, hU.mem_nhds hz] with y h8 h9 hy
    rw [← sub_add_cancel (h4.localInverse (v y)) (y.2, 0), add_comm]
    refine congrArg ((y.2, 0) + ·) (hinj (θ := y.2) (haδ y hy) h8 ?_)
    rw [add_sub_cancel, h9, hav y hy]
  refine ⟨s₁, hs₀, p, fun z hz => (hsmooth z hz).contDiffWithinAt, fun z hz => ⟨?_, hav z hz⟩,
    fun s t hs => ?_, ?_⟩
  · rw [hpz]
    exact (hp z hz).2
  · have h4 : a (s, t + 1) = a (s, t) := hinj (θ := t + 1) (haδ _ hs) (haδ _ hs) (by
      rw [apply_add h1 t (a (s, t))]
      exact (hav (s, t + 1) hs).trans ((hv1 s t (hs₀.trans hs)).trans (hav (s, t) hs).symm))
    change (t + 1, (0 : ℂ)) + a (s, t + 1) = (t, 0) + a (s, t) + (1, 0)
    rw [h4, add_right_comm]
    exact congrArg (· + a (s, t)) (Prod.ext rfl (add_zero 0).symm)
  · refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [((hex (lt_min hδ hε)).and (eventually_gt_atTop s₁)).comap Prod.fst] with z hz
    obtain ⟨b, hb, hbv⟩ := hz.1 z.2
    have h4 : a z = b := hinj (haδ z hz.2) (hb.trans_le (min_le_left _ _))
      ((hav z hz.2).trans hbv.symm)
    rw [add_sub_cancel_left, h4, dist_zero_right]
    exact hb.trans_le (min_le_right _ _)

end Lift

variable [IsManifold (𝓡 3) ∞ M]
  {X : M → ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3)} {γ : ℝ → M} {T : ℝ}
  {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ}

/-- **Holomorphic half-cylinders in coordinates** near a closed orbit. -/
theorem IsTube.exists_isHalfCylinder (h : IsTube X γ T Ψ K) [T2Space M] (hT : 0 < T)
    {v : ℝ × ℝ → ℝ × M} {s₀ : ℝ} (hv : IsEndMap X γ T s₀ v) :
    ∃ s₁ u, IsHalfCylinder K s₁ u ∧ ∀ z, s₁ < z.1 → v z = (T * (u z).1, Ψ (u z).2) := by
  have hb (θ : ℝ) : Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (θ, 0)) := by
    let L : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (θ, 0)
    have h1 : Injective L := fun v w hvw =>
      congrArg Prod.snd (h.injective_tubeDeriv θ (a₁ := (0, v)) (a₂ := (0, w)) (Prod.ext rfl hvw))
    exact ⟨h1, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L.toLinearMap) (by simp [Complex.finrank_real_complex])).1 h1⟩
  obtain ⟨s₁, hs₀, p, hp, hpv, hp1, hp0⟩ := exists_tubeLift h.contMDiff h.map_add_one hb
    ((eventually_bijective h.contMDiff h.map_add_one hb).and h.eventually_comp)
    (v := fun z => (v z).2) (fun z hz => (hv.contMDiffOn z hz).snd)
    (fun s t hs => congrArg Prod.snd (hv.map_add_one s t hs)) fun W hW =>
      (hv.tendsto W hW).mono fun s hs t => by
        rw [h.map_zero]
        exact hs t
  have hU : IsOpen {z : ℝ × ℝ | s₁ < z.1} := isOpen_lt continuous_const continuous_fst
  let u (z : ℝ × ℝ) : ℝ × ℝ × ℂ := ((v z).1 / T, p z)
  have huv (z : ℝ × ℝ) (hz : s₁ < z.1) : v z = (T * (u z).1, Ψ (u z).2) :=
    Prod.ext (mul_div_cancel₀ _ hT.ne').symm (hpv z hz).2.symm
  have hsmooth : ContDiffOn ℝ ∞ u {z | s₁ < z.1} :=
    (contMDiffOn_iff_contDiffOn.1 fun z hz => ((hv.contMDiffOn z (hs₀.trans hz)).mono
      fun y hy => hs₀.trans hy).fst).div_const T |>.prodMk hp
  refine ⟨s₁, u, ⟨hsmooth, fun z hz => ?_, fun s t hs => ?_, ?_⟩, huv⟩
  · have h3 := ((hsmooth.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    have h4 : v =ᶠ[𝓝 z] fun y => (T * (u y).1, Ψ (u y).2) := eventually_of_mem (hU.mem_nhds hz) huv
    have h5 (e : ℝ × ℝ) : planeDeriv v z e = tubeDeriv T Ψ (p z) (fderiv ℝ u z e) := by
      have h6 := (h3.fst.const_mul T).congr_of_eventuallyEq (h4.fun_comp Prod.fst)
      have h7 := ((h.contMDiff.mdifferentiable (by simp) (p z)).hasMFDerivAt.comp z
        h3.snd.hasMFDerivAt).congr_of_eventuallyEq (h4.fun_comp Prod.snd)
      exact Prod.ext (DFunLike.congr_fun h6.fderiv e) (DFunLike.congr_fun h7.mfderiv e)
    obtain ⟨⟨h6, h7⟩, h8⟩ := hpv z hz
    have h9 : Injective (tubeDeriv T Ψ (p z)) := fun x y hxy =>
      Prod.ext (mul_left_cancel₀ hT.ne' (congrArg Prod.fst hxy))
        ((h6 (p z).1).1 (congrArg Prod.snd hxy))
    refine h9 ?_
    rw [map_add, _root_.map_zero, ← h5]
    refine (congrArg _ ?_).trans (hv.holomorphic z (hs₀.trans hz))
    refine (DFunLike.congr_fun (h7 (p z).1) (fderiv ℝ u z (0, 1))).trans ?_
    rw [h5, ← h8]
    rfl
  · exact Prod.ext ((congrArg (fun q => q.1 / T) (hv.map_add_one s t (hs₀.trans hs))).trans
      (add_zero _).symm) (hp1 s t hs)
  · exact hp0.congr fun z => Prod.ext (by rfl) (sub_zero (p z).2)

end EmbeddedContact.Ends
