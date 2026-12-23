/-
A piecewise-linear projection with the punctured Poincaré sphere as its set of zeros.
-/
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Basic
import Canon.Lemmas.BlobComplex.KirbySiebenmann.FibreProduct
import Canon.Lemmas.BlobComplex.KirbySiebenmann.GeneralTranslation
import Canon.Lemmas.BlobComplex.KirbySiebenmann.LevelTube
import Canon.Lemmas.BlobComplex.KirbySiebenmann.PLBrieskorn
import Canon.Lemmas.BlobComplex.KirbySiebenmann.PLBrieskornLink
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Proofs.PoincareSphere
import Canon.Lemmas.BlobComplex.KirbySiebenmann.RadialProjection
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# A flat projection onto the plane

Let `f : E → F` be a homogeneous piecewise-linear map that is linear near one of its zeros `p`, and
let `E` be the product of `A × F` and the line of `p`.  The graph of a convex function on `A × F`
meets each ray in `{f = 0}` but that of `p` once.  Far out it lies near the ray of `p`, so that `f`
is the projection to `F` there.  A general translation makes `f` a coordinate along straight
directions near its other zeros on the graph.

## Main results

* `KirbySiebenmann.exists_isFlatProjection`: the case of Brieskorn's polynomial.
-/

open Module Set Filter Topology PLTopology

namespace KirbySiebenmann

variable {A E F : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {f : E → F}

/-- Linear coordinates in which a linear map is one of the coordinates and a vector of its kernel is
a unit vector. -/
theorem exists_continuousLinearEquiv_apply_unit {L : E →ₗ[ℝ] F} (hL : Function.Surjective L) {p : E}
    (hp : p ≠ 0) (hLp : L p = 0) (h : finrank ℝ A + finrank ℝ F + 1 = finrank ℝ E) :
    ∃ e : ((A × F) × ℝ) ≃L[ℝ] E, e (0, 1) = p ∧ ∀ x, L (e x) = x.1.2 := by
  have hker : finrank ℝ (A × ℝ) = finrank ℝ (LinearMap.ker L) := by
    have h1 := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hL, finrank_top] at h1
    rw [finrank_prod, finrank_self]
    omega
  obtain ⟨α, hα⟩ := SeparatingDual.exists_continuousLinearEquiv_apply_eq (R := ℝ)
    (x := ContinuousLinearEquiv.ofFinrankEq hker (0, 1)) (y := ⟨p, hLp⟩) (by simp)
    (by simpa [Subtype.ext_iff] using hp)
  let ψ := ((ContinuousLinearEquiv.ofFinrankEq hker).trans α).toLinearEquiv
  have hψ : ψ (0, 1) = ⟨p, hLp⟩ := hα
  obtain ⟨r, hr⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hL)
  let g : ((A × F) × ℝ) →ₗ[ℝ] E := (LinearMap.ker L).subtype ∘ₗ ψ ∘ₗ
    (LinearMap.fst ℝ A F).prodMap .id + r ∘ₗ .snd ℝ A F ∘ₗ .fst ℝ (A × F) ℝ
  have hg (x) : L (g x) = x.1.2 := by simpa [g] using LinearMap.congr_fun hr x.1.2
  have hinj : Function.Injective g := by
    refine (injective_iff_map_eq_zero g).2 fun x hx => ?_
    have h1 : x.1.2 = 0 := by rw [← hg, hx, map_zero]
    have h2 : ψ (x.1.1, x.2) = 0 := by simpa [g, h1] using hx
    obtain ⟨h3, h4⟩ := Prod.mk_eq_zero.1 ((map_eq_zero_iff ψ ψ.injective).1 h2)
    exact Prod.ext (Prod.ext h3 h1) h4
  refine ⟨(LinearEquiv.ofInjectiveOfFinrankEq g hinj (by simp [h])).toContinuousLinearEquiv, ?_, hg⟩
  have h1 : g (0, 1) = p := by simp [g, hψ]
  exact h1

/-- A homogeneous map that is linear near one of its zeros is a coordinate in a cone around it. -/
theorem exists_coordinates_of_homogeneous (hf : ∀ t : ℝ, 0 < t → ∀ u, f (t • u) = t • f u)
    {L : E →ₗ[ℝ] F} (hL : Function.Surjective L) {p : E} (hp : p ≠ 0) (hfp : f p = 0)
    (hfL : ∀ᶠ u in 𝓝 p, f u = L u) (h : finrank ℝ A + finrank ℝ F + 1 = finrank ℝ E) :
    ∃ e : ((A × F) × ℝ) ≃L[ℝ] E, ∀ x s, ‖x‖ ≤ s → f (e (x, s)) = x.2 := by
  obtain ⟨e, hep, heL⟩ := exists_continuousLinearEquiv_apply_unit (A := A) hL hp
    (hfL.self_of_nhds ▸ hfp) h
  have h1 : Tendsto (fun x : A × F => e (x, 1)) (𝓝 0) (𝓝 p) := by
    have : Continuous fun x : A × F => e (x, 1) := by fun_prop
    simpa [hep] using this.tendsto 0
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (h1.eventually hfL)
  have hr' : 2 / r ≠ 0 := by positivity
  refine ⟨((ContinuousLinearEquiv.refl ℝ (A × F)).prodCongr
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 / r) hr'))).trans e, fun x s hx => ?_⟩
  change f (e (x, (2 / r) • s)) = x.2
  rcases ((norm_nonneg x).trans hx).eq_or_lt with rfl | hs
  · have h2 : f 0 = 0 := by simpa [two_smul] using hf 2 two_pos 0
    rw [norm_le_zero_iff.1 hx, smul_zero, Prod.mk_zero_zero, map_zero, h2, Prod.snd_zero]
  · have h3 : 0 < (2 / r) • s := by positivity
    have h4 : (x, (2 / r) • s) = ((2 / r) • s) • (((2 / r) • s)⁻¹ • x, (1 : ℝ)) := by
      rw [Prod.smul_mk, smul_inv_smul₀ h3.ne', smul_eq_mul _ (1 : ℝ), mul_one]
    rw [h4, map_smul, hf _ h3, hball, heL]
    · exact smul_inv_smul₀ h3.ne' _
    · rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg h3.le, inv_mul_lt_iff₀ h3]
      refine hx.trans_lt ?_
      rw [smul_eq_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hr.ne']
      linarith

/-- **The restriction to the graph of a norm.**  A homogeneous piecewise-linear map with straight
directions at its zeros gives a piecewise-linear projection with straight directions at its zeros,
and these form the link less a point. -/
theorem exists_projection_of_homogeneous (hn : IsPLOn (fun x : A × F => ‖x‖) univ)
    (hf : IsPLOn f univ) (hhom : ∀ t : ℝ, 0 < t → ∀ u, f (t • u) = t • f u)
    (hs : ∀ u ≠ 0, f u = 0 → ∃ v : F →ₗ[ℝ] E,
      ∀ᶠ p in 𝓝 (u, (0 : F)), f (p.1 + v p.2) = f p.1 + p.2)
    {e : ((A × F) × ℝ) ≃L[ℝ] E} (he : ∀ x s, ‖x‖ ≤ s → f (e (x, s)) = x.2)
    {M : Type*} [TopologicalSpace M] (hM : {u // f u = 0 ∧ ‖u‖ = 1} ≃ₜ M) :
    ∃ g : A × F → F, IsPLOn g univ ∧ (∀ x, 1 ≤ ‖x‖ → g x = x.2) ∧
      (∀ x, g x = 0 → ∃ v : F →ₗ[ℝ] A × F,
        ∀ᶠ p in 𝓝 (x, (0 : F)), g (p.1 + v p.2) = g p.1 + p.2) ∧
      ∃ y : M, Nonempty ({x // g x = 0} ≃ₜ ({y}ᶜ : Set M)) := by
  have hh : IsPLOn (fun x : A × F => e (x, 2 * ‖x‖ - 1 / 4)) univ :=
    (isPLOn_of_isLinearMap e.toLinearEquiv.toLinearMap.isLinear univ).comp
      ((isPLOn_id univ).prodMk (((isPLOn_of_isLinearMap (LinearMap.lsmul ℝ ℝ (2 : ℝ)).isLinear
        univ).comp hn fun _ _ => mem_univ _).sub (isPLOn_const _ univ))) fun _ _ => mem_univ _
  -- a small general translation
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 ((e.symm.continuous.tendsto 0).eventually
    (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 16)))
  obtain ⟨w, hw, hws⟩ := exists_translation_forall_exists_section hf hh hε
  obtain ⟨⟨b, d⟩, rfl⟩ := e.surjective w
  have hbd : ‖(b, d)‖ < 1 / 16 := by
    have h := hball (y := e (b, d)) (by rwa [dist_zero_right])
    rwa [map_zero, dist_zero_right, e.symm_apply_apply] at h
  have hb : ‖b‖ < 1 / 16 := (norm_fst_le (b, d)).trans_lt hbd
  have hd := abs_lt.1 ((norm_snd_le (b, d)).trans_lt hbd)
  set c : A × F := (0, b.2)
  have hc : ‖c‖ ≤ ‖b‖ := by simpa [c] using norm_snd_le b
  set k : A × F → F := fun x => f (e (x, 2 * ‖x‖ - 1 / 4) + e (b, d)) with hk
  have hfar (x t) (hx : 1 / 2 ≤ ‖x‖) (ht : 2 * ‖x‖ - 1 / 4 ≤ t) :
      f (e (x, t) + e (b, d)) = x.2 + b.2 := by
    rw [← map_add, Prod.mk_add_mk, he _ _ ((norm_add_le x b).trans (by linarith))]
    rfl
  refine ⟨fun x => k (x - c), (hf.comp (hh.add (isPLOn_const (e (b, d)) univ))
    fun _ _ => mem_univ _).comp ((isPLOn_id univ).sub (isPLOn_const c univ)) fun _ _ => mem_univ _,
    fun x hx => ?_, fun x hx => ?_, ?_⟩
  · have h1 := norm_sub_norm_le x c
    exact (hfar (x - c) _ (by linarith) le_rfl).trans (sub_add_cancel x.2 b.2)
  · have h0 : e (x - c, 2 * ‖x - c‖ - 1 / 4) + e (b, d) ≠ 0 := fun h => by
      rw [← map_add, map_eq_zero_iff e e.injective, Prod.mk_add_mk, Prod.mk_eq_zero,
        add_eq_zero_iff_eq_neg] at h
      have h1 := h.2
      rw [h.1, norm_neg] at h1
      linarith
    obtain ⟨v, hv⟩ := hws (x - c) hx (hs _ h0 hx)
    have h1 : Tendsto (fun p : (A × F) × F => (p.1 - c, p.2)) (𝓝 (x, 0)) (𝓝 (x - c, 0)) :=
      Continuous.tendsto' (by fun_prop) _ _ rfl
    refine ⟨v, (h1.eventually hv).mono fun p hp => ?_⟩
    change k (p.1 + v p.2 - c) = k (p.1 - c) + p.2
    rw [add_sub_right_comm]
    exact hp
  · -- far out a steeper graph has the same zeros
    let s : A × F → ℝ := fun x => max (2 * ‖x‖) (‖x‖ ^ 2) - 1 / 4
    have hsc : ConvexOn ℝ univ s :=
      (((convexOn_univ_norm.smul two_pos.le).sup
        (convexOn_univ_norm.pow (fun x _ => norm_nonneg x) 2)).add_const (-(1 / 4))).congr
        fun x _ => (sub_eq_add_neg _ _).symm
    have hgrow (C : ℝ) : ∃ R : ℝ, ∀ x, R ≤ ‖x‖ → C * ‖x‖ ≤ s x := by
      refine ⟨|C| + 1, fun x hx => le_sub_iff_add_le.2 (le_trans ?_ (le_max_right _ _))⟩
      nlinarith [le_abs_self C, abs_nonneg C]
    have hsb : s (-b) < -d := by
      have h1 : ‖b‖ ^ 2 ≤ 2 * ‖b‖ := by nlinarith [norm_nonneg b]
      simp only [s, norm_neg, max_eq_left h1]
      linarith
    obtain ⟨y, ⟨g⟩⟩ := exists_homeomorph_of_graph_inter_cone (e := e) (w := e (b, d))
      (Z := {u | f u = 0}) hsc (by fun_prop) hgrow (by simpa using hsb)
      (fun u (hu : f u = 0) t ht => (hhom t ht u).trans (by rw [hu, smul_zero]))
      (by simpa using he 0 1) hM
    refine ⟨y, ⟨.trans (.subtype (Homeomorph.addRight (-c)) fun x => ?_) g⟩⟩
    change k (x - c) = 0 ↔ f (e (x + -c, s (x + -c)) + e (b, d)) = 0
    rw [← sub_eq_add_neg]
    rcases le_total ‖x - c‖ 2 with h | h
    · have h1 : ‖x - c‖ ^ 2 ≤ 2 * ‖x - c‖ := by nlinarith [norm_nonneg (x - c)]
      simp only [k, s, max_eq_left h1]
    · have h1 : (1 / 2 : ℝ) ≤ ‖x - c‖ := by linarith
      rw [hfar _ (s (x - c)) h1 (sub_le_sub_right (le_max_left _ _) _), hk]
      simp only [hfar _ _ h1 le_rfl]

/-- Near a point at which no power lies on an axis the piecewise-linear Brieskorn map is linear. -/
theorem exists_eventually_plBrieskorn_eq {ι : Type*} [Fintype ι] {c : ι → ℂ} {a : ι → ℕ}
    (ha : ∀ i, a i ≠ 0) {p : ι → ℂ} (hre : ∀ i, (plPow (a i) (p i)).re ≠ 0)
    (him : ∀ i, (plPow (a i) (p i)).im ≠ 0) {i : ι} (hc : c i ≠ 0) :
    ∃ L : (ι → ℂ) →ₗ[ℝ] ℂ, Function.Surjective L ∧ ∀ᶠ u in 𝓝 p, plBrieskorn c a u = L u := by
  classical
  choose A hA using fun i => exists_linearEquiv_plPow (ha i) (hre i) (him i)
  refine ⟨∑ i, LinearMap.mulLeft ℝ (c i) ∘ₗ (A i).toLinearMap ∘ₗ LinearMap.proj i, fun t =>
    ⟨Pi.single i ((A i).symm ((c i)⁻¹ * t)), ?_⟩, ?_⟩
  · rw [LinearMap.sum_apply, Finset.sum_eq_single i]
    · simp [hc]
    · intro j _ hj
      simp [hj]
    · simp
  · have h : ∀ᶠ u in 𝓝 p, ∀ i, plPow (a i) (u i) = A i (u i) :=
      eventually_all.2 fun i => (continuous_apply i).continuousAt.eventually (hA i)
    filter_upwards [h] with u hu
    simp [plBrieskorn, hu]

/-- **A flat projection.**  Some piecewise-linear map to the plane is the projection off a bounded
set, is a coordinate along straight directions near its zeros, and has the punctured Poincaré sphere
as its set of zeros. -/
theorem exists_isFlatProjection : ∃ f : (Fin 3 → ℝ) × (Fin 2 → ℝ) → Fin 2 → ℝ,
    IsFlatProjection f ∧ IsPuncturedPoincareSphere {x // f x = 0} := by
  set a : Fin 3 → ℕ := ![2, 3, 5]
  set c : Fin 3 → ℂ := ![1, 2 + Complex.I, 3 + Complex.I]
  have ha (i) : a i ≠ 0 := by fin_cases i <;> simp [a]
  have hc (i) : c i ≠ 0 := by fin_cases i <;> simp [c, Complex.ext_iff]
  -- a zero none of whose terms lies on an axis
  let b : Fin 3 → ℂ := ![⟨-3, -7⟩, ⟨1, 1⟩, ⟨1, 1⟩]
  have hb (i) : (b i).re ≠ 0 ∧ (b i).im ≠ 0 := by fin_cases i <;> simp [b]
  choose p hp using fun i => surjective_plPow (ha i) (b i)
  have hp0 : p ≠ 0 := fun h => (hb 0).1 (by rw [← hp, h, Pi.zero_apply, plPow_zero_right]; rfl)
  have hFp : plBrieskorn c a p = 0 := by
    simp [plBrieskorn, hp, Fin.sum_univ_three, b, c, Complex.ext_iff]
    norm_num
  obtain ⟨L, hL, hpL⟩ := exists_eventually_plBrieskorn_eq ha (p := p)
    (fun i => hp i ▸ (hb i).1) (fun i => hp i ▸ (hb i).2) (hc 0)
  let T : ℂ ≃L[ℝ] (Fin 2 → ℝ) := .ofFinrankEq (by simp)
  have hhom (t : ℝ) (ht : 0 < t) (u) : T (plBrieskorn c a (t • u)) = t • T (plBrieskorn c a u) := by
    rw [plBrieskorn_smul c a ht, map_smul]
  obtain ⟨e, he⟩ := exists_coordinates_of_homogeneous (A := Fin 3 → ℝ) hhom
    (L := T.toLinearMap ∘ₗ L) (T.surjective.comp hL) hp0 (by rw [hFp, map_zero])
    (hpL.mono fun u hu => congrArg T hu) (by simp [finrank_pi_fintype])
  have hs (u : Fin 3 → ℂ) (hu : u ≠ 0) (hTu : T (plBrieskorn c a u) = 0) :
      ∃ v : (Fin 2 → ℝ) →ₗ[ℝ] Fin 3 → ℂ, ∀ᶠ q in 𝓝 (u, (0 : Fin 2 → ℝ)),
        T (plBrieskorn c a (q.1 + v q.2)) = T (plBrieskorn c a q.1) + q.2 := by
    obtain ⟨v, hv⟩ := exists_section_plBrieskorn hu ((map_eq_zero_iff T T.injective).1 hTu)
    have h1 : Tendsto (fun q : (Fin 3 → ℂ) × (Fin 2 → ℝ) => (q.1, T.symm q.2)) (𝓝 (u, 0))
      (𝓝 (u, 0)) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
    refine ⟨v ∘ₗ T.symm.toLinearMap, (h1.eventually hv).mono fun q hq => ?_⟩
    have h2 := congrArg T hq
    rwa [map_add, T.apply_symm_apply] at h2
  -- the link
  obtain ⟨M, tM, cM, mM, o, hM, ⟨g⟩⟩ :=
    Manifold3.exists_isRokhlinInvariantMod2_one_homeomorph_brieskornLink
  obtain ⟨g'⟩ := nonempty_homeomorph_brieskornLink ha hc continuous_norm
    (fun z hz => norm_pos_iff.2 hz) fun t z ht => by rw [norm_smul, Real.norm_of_nonneg ht]
  obtain ⟨f, ⟨hf, A, hA⟩, h1, h2, y, hy⟩ := exists_projection_of_homogeneous
    (isPLOn_norm_prod (isPLOn_norm univ) (isPLOn_norm univ) univ)
    ((isPLOn_of_isLinearMap T.toLinearMap.isLinear univ).comp (isPLOn_plBrieskorn c a univ)
      fun _ _ => mem_univ _) hhom hs he
    (.trans (.subtype (.refl _) fun u => and_congr_left' (map_eq_zero_iff T T.injective))
      (g.trans g').symm)
  refine ⟨f, ⟨continuousOn_univ.1 hf, fun x => ⟨univ, univ_mem, A, hA⟩,
    ⟨1, fun x v h => h1 _ ?_⟩, h2⟩, M, tM, cM, mM, o, y, hM, hy⟩
  rcases h with ⟨i, hi⟩ | h
  · exact hi.trans ((norm_le_pi_norm x i).trans (norm_fst_le (x, v)))
  · exact h.trans (norm_snd_le (x, v))

end KirbySiebenmann
