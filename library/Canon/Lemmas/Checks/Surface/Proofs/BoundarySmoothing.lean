/-
Homeomorphisms of compact surfaces made smooth near the boundary by an isotopy.
-/
import Canon.Lemmas.FactorizationHomology.SurfaceExcision.PreimageIsotopy
import Canon.Lemmas.Links2.Proofs.MarkedSurface.BoundaryGerm
import Canon.Lemmas.FurtherTheorems.FibredClass.Proofs.CurveNear

/-!
# Homeomorphisms of compact surfaces made smooth near the boundary

A homeomorphism of compact surfaces becomes a local diffeomorphism near the boundary after an
isotopy which rests on a given closed set of the interior and on a given closed set of the boundary
at whose points the homeomorphism of the boundaries is a local diffeomorphism already.

Route: the homeomorphism of the boundary curves is a family of homeomorphisms of the circle.  The
lift of each of them to the line is smoothed by a cut-off function, linearly between the lift and a
smooth increasing function near it.  A collar of the boundary carries this isotopy, and then the
homeomorphism is made a product near the boundary.

## Main results

* `Checks.BorderedSmoothing.exists_isotopic_isLocalDiffeomorph_curve`: compact curves.
* `Checks.BorderedSmoothing.exists_isotopic_isLocalDiffeomorphAt_near_boundary`: compact surfaces.
-/

open Set Function Topology Filter
open scoped Manifold ContDiff Real unitInterval

namespace Checks.BorderedSmoothing

/-- A continuous increasing function that commutes with the turns of the line becomes smooth with
positive derivative, and keeps its values where the cut-off function `μ` is one, if it is smooth
with positive derivative on the support of `μ`. -/
theorem exists_contDiff_turn_eq {F μ : ℝ → ℝ} (hF : Continuous F) (hm : StrictMono F)
    (hs : ∀ (t : ℝ) (k : ℤ), F (t + k * (2 * π)) = F t + k * (2 * π)) (hμ : ContDiff ℝ ∞ μ)
    (hμI : ∀ t, μ t ∈ Icc (0 : ℝ) 1) (hμs : ∀ (t : ℝ) (k : ℤ), μ (t + k * (2 * π)) = μ t)
    (hr : ∀ t ∈ tsupport μ, ContDiffAt ℝ ∞ F t ∧ 0 < deriv F t) :
    ∃ K : ℝ → ℝ, ContDiff ℝ ∞ K ∧ (∀ t, 0 < deriv K t) ∧
      (∀ (t : ℝ) (k : ℤ), K (t + k * (2 * π)) = K t + k * (2 * π)) ∧ ∀ t, μ t = 1 → K t = F t := by
  have hπ := Real.two_pi_pos
  have hper : ∀ {g : ℝ → ℝ}, Continuous g → Periodic g (2 * π) → ∃ C > 0, ∀ t, |g t| ≤ C :=
    fun hg hp => by
      obtain ⟨C, hC⟩ := (hp.isBounded_of_continuous hπ.ne' hg).exists_norm_le
      exact ⟨max C 1, by positivity, fun t => (hC _ (mem_range_self t)).trans (le_max_left _ _)⟩
  obtain ⟨C, hC0, hC⟩ := hper (hF.sub continuous_id) fun t => by
    have := hs t 1
    simp only [Int.cast_one, one_mul] at this
    show F (t + 2 * π) - (t + 2 * π) = F t - t
    rw [this]
    ring
  obtain ⟨L, hL0, hL⟩ := hper (hμ.continuous_deriv (by simp)) fun t => by
    rw [← deriv_comp_add_const]
    exact congrArg (deriv · t) (funext fun t => by simpa using hμs t 1)
  -- a bound from below for the derivative on the support
  obtain ⟨m, hm0, hmF⟩ : ∃ m > 0, ∀ t ∈ tsupport μ, m ≤ deriv F t := by
    obtain ⟨m, hm0, h⟩ := ((isCompact_Icc (a := 0) (b := 2 * π)).inter_left
      (isClosed_tsupport μ)).exists_forall_le' (f := deriv F) (a := 0)
      (fun t ht => (((hr t ht.1).1.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply
        (continuousAt_const (y := (1 : ℝ)))).continuousWithinAt) fun t ht => (hr t ht.1).2
    refine ⟨m, hm0, fun t ht => ?_⟩
    have h1 := Int.floor_le (t / (2 * π))
    have h2 := Int.lt_floor_add_one (t / (2 * π))
    rw [le_div_iff₀ hπ] at h1
    rw [div_lt_iff₀ hπ] at h2
    have h3 := h (t + (-⌊t / (2 * π)⌋ : ℤ) * (2 * π)) ⟨?_, by push_cast; linarith,
      by push_cast; linarith⟩
    · rw [← deriv_comp_add_const, funext fun t => hs t _, deriv_add_const] at h3
      exact h3
    · have h4 := tsupport_comp_eq_preimage μ
        (Homeomorph.addRight ((-⌊t / (2 * π)⌋ : ℤ) * (2 * π)))
      rw [show μ ∘ Homeomorph.addRight ((-⌊t / (2 * π)⌋ : ℤ) * (2 * π)) = μ from
        funext fun t => hμs t _] at h4
      exact h4.subset ht
  obtain ⟨η, hη0, hη1, hηm⟩ : ∃ η > 0, η ≤ 1 ∧ η * (1 + 4 * L ^ 2 * C ^ 2) < m := by
    refine ⟨min 1 (m / (2 * (1 + 4 * L ^ 2 * C ^ 2))), by positivity, min_le_left _ _, ?_⟩
    calc _ ≤ m / (2 * (1 + 4 * L ^ 2 * C ^ 2)) * (1 + 4 * L ^ 2 * C ^ 2) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = m / 2 := by field_simp
      _ < m := half_lt_self hm0
  obtain ⟨K₀, hK, hKd, hKs, hKF⟩ := FurtherTheorems.FibredClass.exists_contDiff_turn_near hF
    hm.monotone hs (mul_pos hη0 hC0)
  let M : ℝ → ℝ := fun t => (1 - η) * K₀ t + η * t
  have hM : ∀ t, HasDerivAt M ((1 - η) * deriv K₀ t + η) t := fun t =>
    (((hK.differentiable (by simp) t).hasDerivAt.const_mul (1 - η)).add
      ((hasDerivAt_id t).const_mul η)).congr_deriv (by simp)
  have hMη : ∀ t, η ≤ (1 - η) * deriv K₀ t + η := fun t =>
    le_add_of_nonneg_left (mul_nonneg (sub_nonneg.2 hη1) (hKd t).le)
  have hMF : ∀ t, |F t - M t| ≤ 2 * (η * C) := fun t => by
    have h1 := abs_lt.1 (hKF t)
    have h2 := abs_le.1 (hC t)
    simp only [Pi.sub_apply, id] at h2
    simp only [M]
    rw [abs_le]
    constructor <;> nlinarith
  have hMc : ContDiff ℝ ∞ M := (contDiff_const.mul hK).add (contDiff_const.mul contDiff_id)
  have hoff : ∀ t ∉ tsupport μ, (fun t => μ t ^ 2 * F t + (1 - μ t ^ 2) * M t) =ᶠ[𝓝 t] M :=
    fun t ht => by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 ht] with t ht
      simp [ht]
  refine ⟨fun t => μ t ^ 2 * F t + (1 - μ t ^ 2) * M t, ?_, fun t => ?_, fun t k => ?_,
    fun t ht => ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun t => ?_
    by_cases ht : t ∈ tsupport μ
    · exact ((hμ.contDiffAt.pow 2).mul (hr t ht).1).add
        ((contDiffAt_const.sub (hμ.contDiffAt.pow 2)).mul hMc.contDiffAt)
    · exact hMc.contDiffAt.congr_of_eventuallyEq (hoff t ht)
  · by_cases ht : t ∈ tsupport μ
    · have hd := ((((hμ.differentiable (by simp) t).hasDerivAt.pow 2).mul
        ((hr t ht).1.differentiableAt (by simp)).hasDerivAt).add
          ((((hμ.differentiable (by simp) t).hasDerivAt.pow 2).const_sub 1).mul (hM t)))
      refine hd.deriv.symm ▸ ?_
      have h1 := hmF t ht
      have h2 := hMη t
      have h3 := abs_le.1 (hMF t)
      have h4 := abs_le.1 (hL t)
      have h5 := hμI t
      have h6 : |2 * μ t * deriv μ t * (F t - M t)| ≤ 2 * μ t * L * (2 * (η * C)) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg zero_le_two h5.1)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hL t) (mul_nonneg zero_le_two h5.1)) (hMF t)
          (abs_nonneg _) (by have := h5.1; positivity)
      have h7 := (abs_le.1 h6).1
      have h8 : 0 < μ t ^ 2 * m + (1 - μ t ^ 2) * η - 2 * μ t * L * (2 * (η * C)) := by
        have : 0 < m - η := by nlinarith [sq_nonneg (L * C)]
        refine (mul_pos_iff_of_pos_right this).1 ?_
        nlinarith [sq_nonneg (μ t * (m - η) - 2 * L * η * C), mul_pos hη0 (sub_pos.2 hηm)]
      have h9 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (μ t))
      have h10 := mul_le_mul_of_nonneg_left h2 (a := 1 - μ t ^ 2) (by nlinarith [h5.1, h5.2])
      simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
      linarith
    · rw [(hoff t ht).deriv_eq, (hM t).deriv]
      exact hη0.trans_le (hMη t)
  · simp only [M, hμs, hs, hKs]
    ring
  · simp [ht]

/-- A homeomorphism of the circle of degree one is joined to a diffeomorphism by an isotopy which
rests on a closed set at whose points it is a local diffeomorphism. -/
theorem exists_isotopy_circle_eq_of_degree {θ : Circle ≃ₜ Circle}
    (hθ : Circle.degree (θ : C(Circle, Circle)) = 1) {A : Set Circle} (hA : IsClosed A)
    (hreg : ∀ z ∈ A, IsLocalDiffeomorphAt (𝓡 1) (𝓡 1) ∞ θ z) :
    ∃ G : C(I × Circle, Circle), (∀ s, Bijective fun z => G (s, z)) ∧ (∀ z, G (0, z) = θ z) ∧
      (IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ fun z => G (1, z)) ∧ ∀ s, ∀ z ∈ A, G (s, z) = θ z := by
  obtain ⟨F, hFc, hFm, hF, hFs⟩ := Circle.exists_strictMono_lift θ hθ
  have hU : IsOpen {z | IsLocalDiffeomorphAt (𝓡 1) (𝓡 1) ∞ θ z} := isOpen_iff_mem_nhds.2
    fun z ⟨Φ, hz, h⟩ => mem_of_superset (Φ.open_source.mem_nhds hz) fun w hw => ⟨Φ, hw, h⟩
  obtain ⟨V, hV, hAV, hVU⟩ := normal_exists_closure_subset hA hU hreg
  obtain ⟨f, hf1, hf0, hfI⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡 1) (n := ⊤) hA
    (hAV.trans (interior_maximal subset_closure hV))
  have hfV : tsupport f ⊆ closure V := closure_minimal
    (fun z hz => by_contra fun h => hz (hf0 z h)) isClosed_closure
  obtain ⟨K, hK, hKd, hKs, hKF⟩ := exists_contDiff_turn_eq (μ := f ∘ Circle.exp) hFc hFm hFs
    (f.contMDiff.comp (Manifold.isLocalDiffeomorph_circleExp (n := ∞)).contMDiff).contDiff
    (fun t => hfI _) (fun t k => by
      simp only [comp_apply, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]) fun t ht => by
    have h1 := hVU (hfV (tsupport_comp_subset_preimage f Circle.exp.continuous ht))
    have h2 : IsLocalDiffeomorphAt 𝓘(ℝ) 𝓘(ℝ) ∞ F t :=
      FactorizationHomology.isLocalDiffeomorphAt_of_comp_left
        (Manifold.isLocalDiffeomorph_circleExp (F t)) hFc.continuousAt (by
          rw [show Circle.exp ∘ F = θ ∘ Circle.exp from funext hF]
          exact (Manifold.isLocalDiffeomorph_circleExp t).comp (K := 𝓡 1) (P := Circle) h1)
    refine ⟨h2.contMDiffAt.contDiffAt, (hFm.monotone.deriv_nonneg).lt_of_ne' fun h3 => ?_⟩
    have h4 := (h2.mfderivToContinuousLinearEquiv (by simp)).injective (a₁ := (1 : ℝ)) (a₂ := 0) (by
      rw [map_zero]
      show mfderiv 𝓘(ℝ) 𝓘(ℝ) F t (1 : ℝ) = 0
      rw [mfderiv_eq_fderiv]
      exact h3)
    exact one_ne_zero (α := ℝ) h4
  -- the linear isotopy of the lifts
  have hq : IsOpenQuotientMap Circle.exp :=
    ⟨Circle.exp_surjective, Circle.exp.continuous, Circle.isCoveringMap_exp.isOpenMap⟩
  obtain ⟨u, hu⟩ : ∃ u : C(Circle, ℝ), ∀ t, u (Circle.exp t) = K t - F t := by
    have h : FactorsThrough (⟨fun t => K t - F t, hK.continuous.sub hFc⟩ : C(ℝ, ℝ)) Circle.exp :=
      fun s t hst => by
        obtain ⟨k, rfl⟩ := Circle.exp_eq_exp.1 hst
        show K _ - F _ = K t - F t
        rw [hKs, hFs, add_sub_add_right_eq_sub]
    exact ⟨hq.isQuotientMap.lift _ h, DFunLike.congr_fun (hq.isQuotientMap.lift_comp _ h)⟩
  let H : ℝ → ℝ → ℝ := fun r t => F t + r * (K t - F t)
  have hH : ∀ r t, θ (Circle.exp t) * Circle.exp (r * u (Circle.exp t)) = Circle.exp (H r t) :=
    fun r t => by rw [hu, ← hF, Circle.exp_add]
  have hHs : ∀ (r t : ℝ) (k : ℤ), H r (t + k * (2 * π)) = H r t + k * (2 * π) := fun r t k => by
    simp only [H, hFs, hKs]
    ring
  have hHm : ∀ r : I, StrictMono (H r) := fun r x y hxy => by
    have h1 := mul_nonneg (sub_nonneg.2 r.2.2) (sub_pos.2 (hFm hxy)).le
    have h2 := strictMono_of_deriv_pos hKd hxy
    simp only [H]
    rcases r.2.1.lt_or_eq with h | h
    · linarith [mul_pos h (sub_pos.2 h2)]
    · simpa [← h] using hFm hxy
  refine ⟨⟨fun p => θ p.2 * Circle.exp (p.1 * u p.2), by fun_prop⟩, fun r => ⟨fun z w h => ?_,
    fun w => ?_⟩, fun z => by simp, fun z => ?_, fun r z hz => ?_⟩
  · obtain ⟨x, rfl⟩ := hq.surjective z
    obtain ⟨y, rfl⟩ := hq.surjective w
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((hH r x).symm.trans (h.trans (hH r y)))
    rw [← hHs] at hm
    rw [(hHm r).injective hm, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
  · obtain ⟨y, rfl⟩ := hq.surjective w
    obtain ⟨x, rfl⟩ := Circle.surjective_of_add_int_mul_two_pi (G := H r)
      (by have := hK.continuous; simp only [H]; fun_prop) (hHs r) y
    exact ⟨Circle.exp x, hH r x⟩
  · obtain ⟨x, rfl⟩ := hq.surjective z
    refine Manifold.isLocalDiffeomorphAt_of_comp_right (Manifold.isLocalDiffeomorph_circleExp x) ?_
    convert (FactorizationHomology.IncreasingMap.isLocalDiffeomorph ⟨K, hK, hKd⟩ x).comp (K := 𝓡 1)
      (P := Circle) (Manifold.isLocalDiffeomorph_circleExp (K x)) using 1
    exact funext fun y => (hH 1 y).trans (by simp [H])
  · obtain ⟨x, rfl⟩ := hq.surjective z
    refine (hH r x).trans ?_
    rw [← hF]
    simp [H, hKF x (hf1.self_of_nhdsSet _ hz)]

/-- A homeomorphism of the circle is joined to a diffeomorphism by an isotopy which rests on a
closed set at whose points it is a local diffeomorphism. -/
theorem exists_isotopy_circle_eq (θ : Circle ≃ₜ Circle) {A : Set Circle} (hA : IsClosed A)
    (hreg : ∀ z ∈ A, IsLocalDiffeomorphAt (𝓡 1) (𝓡 1) ∞ θ z) :
    ∃ G : C(I × Circle, Circle), (∀ s, Bijective fun z => G (s, z)) ∧ (∀ z, G (0, z) = θ z) ∧
      (IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ fun z => G (1, z)) ∧ ∀ s, ∀ z ∈ A, G (s, z) = θ z := by
  rcases Circle.degree_homeomorph θ with h | h
  · exact exists_isotopy_circle_eq_of_degree h hA hreg
  let inv : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle :=
    { toEquiv := Equiv.inv Circle
      contMDiff_toFun := contMDiff_id.inv
      contMDiff_invFun := contMDiff_id.inv }
  have hdeg : Circle.degree ((θ.trans (Homeomorph.inv Circle) : Circle ≃ₜ Circle) :
      C(Circle, Circle)) = 1 := by
    have e : ((θ.trans (Homeomorph.inv Circle) : Circle ≃ₜ Circle) : C(Circle, Circle)) =
        (⟨fun z : Circle => z ^ (-1 : ℤ), continuous_zpow _⟩ : C(Circle, Circle)).comp θ := by
      ext z
      simp
    rw [e, Circle.degree_comp, h, Circle.degree_zpow]
    norm_num
  obtain ⟨G, hb, h0, h1, hG⟩ := exists_isotopy_circle_eq_of_degree hdeg hA fun z hz =>
    (hreg z hz).comp (K := 𝓡 1) (P := Circle) (inv.isLocalDiffeomorph (θ z))
  exact ⟨⟨fun p => (G p)⁻¹, by fun_prop⟩, fun s => inv_involutive.bijective.comp (hb s),
    fun z => inv_eq_iff_eq_inv.2 (h0 z),
    fun z => (h1 z).comp (K := 𝓡 1) (P := Circle) (inv.isLocalDiffeomorph _),
    fun s z hz => inv_eq_iff_eq_inv.2 (hG s z hz)⟩

section Curve

variable {C C' : Type} [TopologicalSpace C] [T2Space C] [CompactSpace C]
  [ChartedSpace (EuclideanSpace ℝ (Fin 1)) C] [IsManifold (𝓡 1) ∞ C]
  [TopologicalSpace C'] [T2Space C'] [CompactSpace C']
  [ChartedSpace (EuclideanSpace ℝ (Fin 1)) C'] [IsManifold (𝓡 1) ∞ C']

/-- A homeomorphism of compact curves is a family of homeomorphisms of the circle. -/
theorem exists_circle_family (b : C ≃ₜ C') :
    ∃ (n : ℕ) (P : Fin n × Circle ≃ₜ C) (P' : Fin n × Circle ≃ₜ C') (θ : Fin n → Circle ≃ₜ Circle),
      (∀ i, IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ fun z => P (i, z)) ∧
      (∀ i, IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ fun z => P' (i, z)) ∧
      ∀ i z, b (P (i, z)) = P' (i, θ i z) := by
  obtain ⟨n, P, hP⟩ := Manifold.exists_homeomorph_fin_prod_circle (C := C)
  obtain ⟨m, P', hP'⟩ := Manifold.exists_homeomorph_fin_prod_circle (C := C')
  let Q : Fin n × Circle ≃ₜ Fin m × Circle := (P.trans b).trans P'.symm
  have h1 : ∀ i z, (Q (i, z)).1 = (Q (i, 1)).1 := fun i z =>
    PreconnectedSpace.constant inferInstance (f := fun z => (Q (i, z)).1) (by fun_prop)
  have h2 : ∀ i z, (Q.symm (i, z)).1 = (Q.symm (i, 1)).1 := fun i z =>
    PreconnectedSpace.constant inferInstance (f := fun z => (Q.symm (i, z)).1) (by fun_prop)
  let μ : Fin n ≃ Fin m :=
    { toFun := fun i => (Q (i, 1)).1
      invFun := fun i => (Q.symm (i, 1)).1
      left_inv := fun i => (h2 _ (Q (i, 1)).2).symm.trans
        (congrArg Prod.fst (Q.symm_apply_apply (i, 1)))
      right_inv := fun i => (h1 _ (Q.symm (i, 1)).2).symm.trans
        (congrArg Prod.fst (Q.apply_symm_apply (i, 1))) }
  have h3 : ∀ i z, Q (i, z) = (μ i, (Q (i, z)).2) := fun i z => Prod.ext (h1 i z) rfl
  have h4 : ∀ i z, Q.symm (μ i, z) = (i, (Q.symm (μ i, z)).2) := fun i z =>
    Prod.ext ((h2 _ z).trans (μ.symm_apply_apply i)) rfl
  let μ' : Fin n ≃ₜ Fin m := ⟨μ, by fun_prop, by fun_prop⟩
  refine ⟨n, P, (μ'.prodCongr (.refl Circle)).trans P', fun i =>
    { toFun := fun z => (Q (i, z)).2
      invFun := fun z => (Q.symm (μ i, z)).2
      left_inv := fun z => (congrArg (fun p => (Q.symm p).2) (h3 i z).symm).trans
        (congrArg Prod.snd (Q.symm_apply_apply (i, z)))
      right_inv := fun z => (congrArg (fun p => (Q p).2) (h4 i z).symm).trans
        (congrArg Prod.snd (Q.apply_symm_apply (μ i, z))) }, hP, fun i => hP' (μ i),
    fun i z => (P'.apply_symm_apply _).symm.trans (congrArg P' (h3 i z))⟩

/-- A homeomorphism of compact curves becomes a local diffeomorphism after an isotopy which rests on
a given closed set at whose points it is a local diffeomorphism. -/
theorem exists_isotopic_isLocalDiffeomorph_curve (b : C ≃ₜ C') {K : Set C} (hK : IsClosed K)
    (hb : ∀ y ∈ K, IsLocalDiffeomorphAt (𝓡 1) (𝓡 1) ∞ b y) :
    ∃ e : C ≃ₜ C, Canon.IsIsotopicToIdRel K e ∧ IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ (b ∘ e) := by
  obtain ⟨n, P, P', θ, hP, hP', hb'⟩ := exists_circle_family b
  choose G hGb hG0 hG1 hG using fun i => exists_isotopy_circle_eq (θ i)
    (hK.preimage (show Continuous fun z => P (i, z) by fun_prop)) fun z hz => by
      have h1 := (hP i z).comp (K := 𝓡 1) (P := C') (hb _ hz)
      rw [show b ∘ (fun z => P (i, z)) = (fun z => P' (i, z)) ∘ θ i from funext (hb' i)] at h1
      exact FactorizationHomology.isLocalDiffeomorphAt_of_comp_left (hP' i _)
        (θ i).continuous.continuousAt h1
  have hall : Continuous fun q : Fin n × I × Circle => G q.1 (q.2.1, q.2.2) :=
    continuous_prod_of_discrete_left.2 fun i => by fun_prop
  let F : I × C → C := fun q => b.symm (P' ((P.symm q.2).1, G (P.symm q.2).1 (q.1, (P.symm q.2).2)))
  have hF : Continuous F := by fun_prop
  have hFb : ∀ s, Bijective fun x => F (s, x) := fun s => by
    suffices h : Bijective fun p : Fin n × Circle => (p.1, G p.1 (s, p.2)) from
      b.symm.bijective.comp ((P'.bijective.comp h).comp P.symm.bijective)
    refine ⟨fun p q h => ?_, fun p => ?_⟩
    · obtain ⟨i, z⟩ := p
      obtain ⟨j, w⟩ := q
      obtain ⟨hij, hzw⟩ := Prod.mk.inj h
      obtain rfl : i = j := hij
      exact Prod.ext rfl ((hGb i s).1 hzw)
    · obtain ⟨z, hz⟩ := (hGb p.1 s).2 p.2
      exact ⟨(p.1, z), Prod.ext rfl hz⟩
  let e : C ≃ₜ C := (show Continuous (Equiv.ofBijective _ (hFb 1)) from
    hF.comp (Continuous.prodMk_right 1)).homeoOfEquivCompactToT2
  refine ⟨e, .of_bijective _ hF hFb (fun x => ?_) (fun x => rfl) fun s x hx => ?_, fun x => ?_⟩
  · obtain ⟨⟨i, z⟩, rfl⟩ := P.surjective x
    simp [F, hG0, ← hb']
  · obtain ⟨⟨i, z⟩, rfl⟩ := P.surjective x
    simp [F, hG i s z hx, ← hb']
  · obtain ⟨⟨i, z⟩, rfl⟩ := P.surjective x
    refine (hP i z).of_comp_right ?_
    convert (hG1 i z).comp (K := 𝓡 1) (P := C') (hP' i _) using 1
    funext w
    show b (F (1, P (i, w))) = _
    simp [F]

end Curve

section Surface

open Manifold (halfLineCoord halfLineMk)
open Published2.Links.SmoothPoints

variable {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
  [ChartedSpace (EuclideanHalfSpace 2) W] [IsManifold (𝓡∂ 2) ∞ W]

/-- The boundary of a compact surface has a smooth collar off a given closed set of the interior. -/
theorem exists_collar_disjoint {N : Set W} (hN : IsClosed N)
    (hNb : Disjoint N ((𝓡∂ 2).boundary W)) :
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary W) :=
      Manifold.BoundaryChart.boundaryChartedSpace 2 W
    ∃ c : EuclideanHalfSpace 1 × (𝓡∂ 2).boundary W → W,
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c ∧ IsOpenEmbedding c ∧
      (∀ y, c (halfLineMk 0, y) = y) ∧ Disjoint N (range c) := by
  let : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary W) :=
    Manifold.BoundaryChart.boundaryChartedSpace 2 W
  have : CompactSpace ((𝓡∂ 2).boundary W) := Manifold.compactSpace_boundary
  obtain ⟨c, hcl, hcinj, hc0, -, -⟩ := Manifold.exists_collar_boundary (F := W)
  have hcc := hcl.contMDiff.continuous
  obtain ⟨m, hm, hmN⟩ := (((isCompact_Icc (a := (0 : ℝ)) (b := 1)).image
    Manifold.continuous_halfLineMk).prod isCompact_univ |>.inter_right
      (hN.preimage hcc)).exists_forall_le' (a := 0)
    (Manifold.continuous_halfLineCoord.comp continuous_fst).continuousOn fun q hq =>
      (Manifold.halfLineCoord_nonneg q.1).lt_of_ne' fun h => hNb.le_bot ⟨hq.2, by
        rw [show q = (halfLineMk 0, q.2) from
          Prod.ext (by rw [← h]; exact (Manifold.halfLineMk_coord _).symm) rfl, hc0]
        exact q.2.2⟩
  have hδ : 0 < min m 1 := lt_min hm one_pos
  have hl := Manifold.isLocalDiffeomorph_shrunkCollar hcl hδ
  refine ⟨Manifold.shrunkCollar c (min m 1), hl, .of_continuous_injective_isOpenMap
    hl.contMDiff.continuous (Manifold.injective_shrunkCollar hcinj hδ) hl.isOpenMap, fun y => ?_,
    disjoint_right.2 ?_⟩
  · rw [Manifold.shrunkCollar_of_lt hδ, hc0]
    show halfLineCoord (halfLineMk 0) < min m 1 / 4
    rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl]
    exact div_pos hδ four_pos
  · rintro _ ⟨p, rfl⟩ hx
    obtain ⟨q, hq, hqp⟩ := Manifold.shrunkCollar_mem_image c hδ p
    obtain ⟨h1, h2⟩ := lt_min_iff.1 (show halfLineCoord q.1 < min m 1 from hq)
    exact h1.not_ge (hmN q ⟨⟨⟨halfLineCoord q.1, ⟨Manifold.halfLineCoord_nonneg _, h2.le⟩,
      Manifold.halfLineMk_coord _⟩, trivial⟩, show c q ∈ N from hqp ▸ hx⟩)

variable {W' : Type} [TopologicalSpace W'] [T2Space W'] [CompactSpace W']
  [ChartedSpace (EuclideanHalfSpace 2) W'] [IsManifold (𝓡∂ 2) ∞ W']

/-- **The boundary.**  A homeomorphism of compact surfaces becomes a local diffeomorphism near the
boundary after an isotopy which rests on a given closed set of the interior and on a given closed
set of the boundary at whose points the homeomorphism of the boundaries is a local
diffeomorphism. -/
theorem exists_isotopic_isLocalDiffeomorphAt_near_boundary (b : W ≃ₜ W')
    {bC : (𝓡∂ 2).boundary W → (𝓡∂ 2).boundary W'} (hbC : ∀ y, (bC y : W') = b y)
    {K : Set ((𝓡∂ 2).boundary W)} (hK : IsClosed K)
    (hKb : letI := Manifold.BoundaryChart.boundaryChartedSpace 2 W
      letI := Manifold.BoundaryChart.boundaryChartedSpace 2 W'
      ∀ y ∈ K, IsLocalDiffeomorphAt (𝓡 1) (𝓡 1) ∞ bC y)
    {N : Set W} (hN : IsClosed N) (hNb : Disjoint N ((𝓡∂ 2).boundary W)) :
    ∃ e : W ≃ₜ W, Canon.IsIsotopicToIdRel (Subtype.val '' K ∪ N) e ∧
      ∀ x ∈ (𝓡∂ 2).boundary W, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (b ∘ e) x := by
  let : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary W) :=
    Manifold.BoundaryChart.boundaryChartedSpace 2 W
  have : IsManifold (𝓡 1) ∞ ((𝓡∂ 2).boundary W) :=
    Manifold.BoundaryChart.isManifold_boundary 2 W
  let : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary W') :=
    Manifold.BoundaryChart.boundaryChartedSpace 2 W'
  have : IsManifold (𝓡 1) ∞ ((𝓡∂ 2).boundary W') :=
    Manifold.BoundaryChart.isManifold_boundary 2 W'
  have : CompactSpace ((𝓡∂ 2).boundary W) := Manifold.compactSpace_boundary
  have : CompactSpace ((𝓡∂ 2).boundary W') := Manifold.compactSpace_boundary
  have hmem : ∀ x, x ∈ (𝓡∂ 2).boundary W ↔ b x ∈ (𝓡∂ 2).boundary W' := fun x => by
    rw [← Canon.manifoldBoundary_eq_boundary, ← Canon.manifoldBoundary_eq_boundary,
      Canon.mem_manifoldBoundary_iff_of_isOpenEmbedding b.isOpenEmbedding]
  obtain ⟨c, hcl, hc, hc0, hcN⟩ := exists_collar_disjoint hN hNb
  obtain ⟨d, hdl, hd, hd0, hdN⟩ := exists_collar_disjoint (b.isClosedMap N hN)
    (disjoint_left.2 (by
      rintro _ ⟨x, hx, rfl⟩ h
      exact disjoint_left.1 hNb hx ((hmem x).2 h)))
  let β : (𝓡∂ 2).boundary W ≃ₜ (𝓡∂ 2).boundary W' := b.subtype hmem
  obtain rfl : bC = β := funext fun y => Subtype.ext (hbC y)
  obtain ⟨f, hf, hfreg⟩ := exists_isotopic_isLocalDiffeomorph_curve β hK hKb
  obtain ⟨T, hT, hTc⟩ := exists_isIsotopicToIdRel_collar hc hf
  let θ : (𝓡∂ 2).boundary W ≃ₜ (𝓡∂ 2).boundary W' := f.trans β
  obtain ⟨S, hS, hSc⟩ := exists_isIsotopicToIdRel_collar_eq hc
    (hd.comp (IsOpenEmbedding.id.prodMap θ.isOpenEmbedding)) (T.trans b) fun y => by
      show b (T (c (halfLineMk 0, y))) = d (halfLineMk 0, θ y)
      rw [hTc _ _ (by simp), hc0, hd0]
      rfl
  refine ⟨S.trans T, (hS.mono ?_).trans (hT.mono ?_), fun x hx => ?_⟩
  · rintro _ (⟨y, hy, rfl⟩ | hx)
    · exact .inl ⟨y, hc0 y⟩
    · have hxc := disjoint_left.1 hcN hx
      refine .inr ⟨hxc, fun ⟨q, hq⟩ => disjoint_left.1 hdN (mem_image_of_mem b hx) ?_⟩
      have hTx : T _ = _ := apply_eq_of_isIsotopicToIdRel hT (.inl hxc)
      exact ⟨_, hq.trans (congrArg b hTx)⟩
  · rintro _ (⟨y, hy, rfl⟩ | hx)
    · exact .inr ⟨(halfLineMk 0, y), ⟨trivial, hy⟩, hc0 y⟩
    · exact .inl (disjoint_left.1 hcN hx)
  · rw [← show c (halfLineMk 0, ⟨x, hx⟩) = x from hc0 _]
    refine (hcl _).of_comp_right ?_
    have h : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ (d ∘ Prod.map id θ)
        (halfLineMk 0, ⟨x, hx⟩) :=
      (((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph _).prodMap
        (hfreg ⟨x, hx⟩)).comp (K := 𝓡∂ 2) (P := W') (hdl _)
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst)
      continuous_const).mem_nhds (show halfLineCoord (halfLineMk 0) < 1 / 2 by simp)] with q hq
    exact hSc q (le_of_lt hq)

end Surface

end Checks.BorderedSmoothing
