/-
Holomorphic curves in the product of the plane with a surface, near a point of the surface.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.CommonZeros
import Canon.Lemmas.FloerAnalysis.CLS.DomainBoundary
import Canon.Lemmas.FloerAnalysis.SheetCurves.Basic
import Canon.Lemmas.FloerAnalysis.Stab.AppendPointSmooth
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.LinearAlgebra.Lagrange

/-!
# Curves near a point of the surface

Near a point of the plane and the surface a holomorphic curve is the set of zeros of a holomorphic
function. This is a power of the parameter times a function that does not vanish on the surface.
The number of the zeros of the second function does not depend on the parameter, and the zeros are
a holomorphic unordered tuple of points.

## Main results

* `FloerAnalysis.exists_zeros_of_analyticAt`: the zeros of a function of two variables.
* `FloerAnalysis.IsSheetCurveAt.exists_tuple`: curves near a point of the surface.
* `FloerAnalysis.IsSheetCurveAt.exists_forall_eq_zero`: if the curve has no sheets near the point
  for some parameters close to `σ₀`, it has none for the others.
-/

open Filter Metric Polynomial Set SymmetricProductSpace Topology
open scoped ContDiff Manifold

noncomputable section

namespace FloerAnalysis

/-- **The zeros of a holomorphic function of two variables** near a point, over the first
variable: there is a fixed number of them, or the function vanishes on the line. -/
theorem exists_zeros_of_analyticAt {f : ℂ × ℂ → ℂ} {σ₀ w₀ : ℂ} (hf : AnalyticAt ℂ f (σ₀, w₀))
    (h0 : ∃ᶠ x in 𝓝 (σ₀, w₀), f x ≠ 0) {O : Set ℂ} (hO : O ∈ 𝓝 w₀) :
    ∃ r > 0, ball w₀ r ⊆ O ∧ ∃ (d : ℕ) (b : ℂ → Fin d → ℂ), (∀ i, b σ₀ i = w₀) ∧
      (∀ᶠ σ in 𝓝 σ₀, ∀ i, b σ i ∈ ball w₀ r) ∧
      (∀ z, DifferentiableAt ℂ (fun σ => ∏ i, (z - b σ i)) σ₀) ∧
      (∀ᶠ σ in 𝓝[≠] σ₀, ∀ w ∈ ball w₀ r,
        Nat.card {i // b σ i = w} = analyticOrderAt (fun w => f (σ, w)) w) ∧
      ((∀ w ∈ ball w₀ r, analyticOrderAt (fun w => f (σ₀, w)) w = ⊤) ∨
        ∀ w ∈ ball w₀ r, Nat.card {i // b σ₀ i = w} = analyticOrderAt (fun w => f (σ₀, w)) w) := by
  let q : ℂ × ℂ → ℂ := fun p => f (σ₀ + p.2, w₀ + p.1)
  have hqa : AnalyticAt ℂ q 0 := AnalyticAt.comp_of_eq
    (f := fun p : ℂ × ℂ => (σ₀ + p.2, w₀ + p.1)) hf
      ((analyticAt_const.add analyticAt_snd).prod (analyticAt_const.add analyticAt_fst)) (by simp)
  have hfr : ∃ᶠ p in 𝓝 0, q p ≠ 0 := by
    have h1 : Tendsto (fun x : ℂ × ℂ => (x.2 - w₀, x.1 - σ₀)) (𝓝 (σ₀, w₀)) (𝓝 0) :=
      (by fun_prop : Continuous fun x : ℂ × ℂ => (x.2 - w₀, x.1 - σ₀)).tendsto' _ _ (by simp)
    exact h1.frequently (h0.mono fun x hx => by simpa [q] using hx)
  obtain ⟨ρ, hρ, hU⟩ := Metric.eventually_nhds_iff_ball.1 hqa.eventually_analyticAt
  have hq : DifferentiableOn ℂ q (ball 0 ρ) := fun p hp =>
    (hU p hp).differentiableAt.differentiableWithinAt
  have hmem (p : ℂ × ℂ) : p ∈ ball (0 : ℂ × ℂ) ρ ↔ ‖p.1‖ < ρ ∧ ‖p.2‖ < ρ := by
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
  have hU0 : ∀ p ∈ ball (0 : ℂ × ℂ) ρ, (p.1, (0 : ℂ)) ∈ ball (0 : ℂ × ℂ) ρ := fun p hp =>
    (hmem _).2 ⟨((hmem p).1 hp).1, by simpa using hρ⟩
  obtain ⟨p₁, hp₁, hp₁ρ⟩ := (hfr.and_eventually (ball_mem_nhds 0 hρ)).exists
  have hp₁' := (hmem _).1 hp₁ρ
  have htop : analyticOrderAt (fun s => q (p₁.1, s)) 0 ≠ ⊤ := fun h => by
    have ha : AnalyticOnNhd ℂ (fun s => q (p₁.1, s)) (ball 0 ρ) :=
      (hq.comp (f := fun s : ℂ => (p₁.1, s)) (by fun_prop)
        fun s hs => (hmem _).2 ⟨hp₁'.1, by simpa using hs⟩).analyticOnNhd isOpen_ball
    exact hp₁ (ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball _ _).isPreconnected (mem_ball_self hρ) (analyticOrderAt_eq_top.1 h)
      (by simpa using hp₁'.2))
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 htop
  obtain ⟨k, q₁, hq₁, ⟨x, hx, hx0⟩, hk⟩ := FurtherTheory.exists_eq_pow_snd_mul isOpen_ball hU0
    (hU0 _ hp₁ρ) n hq hn.symm
  have ha : AnalyticOnNhd ℂ (fun w => q₁ (w, 0)) (ball 0 ρ) :=
    (hq₁.comp (f := fun w : ℂ => (w, (0 : ℂ))) (by fun_prop)
      fun w hw => (hmem _).2 ⟨by simpa using hw, by simpa using hρ⟩).analyticOnNhd isOpen_ball
  have hiso : ∀ᶠ w in 𝓝[≠] (0 : ℂ), q₁ (w, 0) ≠ 0 := by
    by_contra hcon
    exact hx0 (ha.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball _ _).isPreconnected (mem_ball_self hρ)
      (by simpa only [not_eventually, not_not] using hcon) (by simpa using ((hmem _).1 hx).1))
  have hO' : ∀ᶠ w in 𝓝 (0 : ℂ), w₀ + w ∈ O :=
    (by fun_prop : Continuous fun w => w₀ + w).tendsto' 0 w₀ (by simp) hO
  obtain ⟨r, hr, hrw⟩ := nhds_basis_closedBall.eventually_iff.1
    ((eventually_nhdsWithin_iff.1 hiso).and (Eventually.and (ball_mem_nhds (0 : ℂ) hρ) hO'))
  obtain ⟨W, hW, h0W, d, b, hb, -, hcard, hprod⟩ := FurtherTheory.exists_zeros_differentiableOn_prod
    (isOpen_ball (x := (0 : ℂ × ℂ)) (ε := ρ)) (q := fun p => q₁ (p.2, p.1))
    (hq₁.comp (f := fun p : ℂ × ℂ => (p.2, p.1)) (by fun_prop)
      fun p hp => (hmem _).2 ((hmem p).1 hp).symm)
    (y₀ := (0 : ℂ)) hr (fun w hw => (hmem _).2 ⟨by simpa using hρ, by simpa using (hrw hw).2.1⟩)
    fun w hw => (hrw (sphere_subset_closedBall hw)).1 (ne_of_mem_sphere hw hr.ne')
  have key {σ : ℂ} (h1 : σ - σ₀ ∈ W) (h2 : ‖σ - σ₀‖ < ρ) (h3 : (σ - σ₀) ^ k ≠ 0) {w : ℂ}
      (hw : w ∈ ball w₀ r) : Nat.card {i // w₀ + b (σ - σ₀) i = w} =
        analyticOrderAt (fun w => f (σ, w)) w := by
    have hw' : w - w₀ ∈ closedBall (0 : ℂ) r := by
      simpa [dist_eq_norm] using (mem_ball.1 hw).le
    have hwρ : ‖w - w₀‖ < ρ := by simpa using (hrw hw').2.1
    have h4 : (fun w => f (σ, w)) =ᶠ[𝓝 w]
        (fun _ => (σ - σ₀) ^ k) * ((fun w => q₁ (w, σ - σ₀)) ∘ fun w => w - w₀) := by
      have h5 : Continuous fun w => ‖w - w₀‖ := by fun_prop
      filter_upwards [h5.continuousAt.eventually_lt continuousAt_const hwρ] with z hz
      simpa [q] using hk (z - w₀, σ - σ₀) ((hmem _).2 ⟨hz, h2⟩)
    have h6 : AnalyticAt ℂ (fun w => q₁ (w, σ - σ₀)) (w - w₀) :=
      (hq₁.comp (f := fun w : ℂ => (w, σ - σ₀)) (by fun_prop)
        fun z hz => (hmem _).2 ⟨by simpa using hz, h2⟩).analyticAt
          (isOpen_ball.mem_nhds (by simpa using hwρ) : ball (0 : ℂ) ρ ∈ 𝓝 (w - w₀))
    have h7 : AnalyticAt ℂ (fun w => w - w₀) w := by fun_prop
    rw [analyticOrderAt_congr h4, analyticOrderAt_mul analyticAt_const (h6.comp_of_eq h7 rfl),
      analyticAt_const.analyticOrderAt_eq_zero.2 h3, zero_add,
      analyticOrderAt_comp_of_deriv_ne_zero h7 (by simp), ← hcard _ h1 _ hw']
    simp only [eq_sub_iff_add_eq']
  have hσ : Tendsto (fun σ => σ - σ₀) (𝓝 σ₀) (𝓝 0) :=
    (by fun_prop : Continuous fun σ => σ - σ₀).tendsto' _ _ (sub_self _)
  have hb0 (i) : b 0 i = 0 := by
    by_contra h2
    exact (hrw (mem_closedBall_zero_iff.2 (hb 0 h0W i).1.le)).1 h2 (hb 0 h0W i).2.2
  refine ⟨r, hr, fun w hw => ?_, d, fun σ i => w₀ + b (σ - σ₀) i, fun i => by simp [hb0], ?_,
    fun z => ?_, ?_, ?_⟩
  · have h1 : w - w₀ ∈ closedBall (0 : ℂ) r := by simpa [dist_eq_norm] using (mem_ball.1 hw).le
    simpa using (hrw h1).2.2
  · filter_upwards [hσ.eventually_mem (hW.mem_nhds h0W)] with σ hσ i
    simpa [dist_eq_norm] using (hb _ hσ i).1
  · have h1 : DifferentiableAt ℂ (fun s => ∏ i, (z - w₀ - b s i)) 0 :=
      (hprod (fun p => z - w₀ - p.2) (by fun_prop)).differentiableAt (hW.mem_nhds h0W)
    simp only [← sub_sub]
    exact DifferentiableAt.comp (g := fun s => ∏ i, (z - w₀ - b s i)) (f := (· - σ₀)) σ₀
      (by rwa [sub_self]) (by fun_prop)
  · filter_upwards [(hσ.eventually_mem (hW.mem_nhds h0W)).filter_mono nhdsWithin_le_nhds,
      (hσ.eventually_mem (ball_mem_nhds 0 hρ)).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with σ h1 h2 h3 w hw
    exact key h1 (by simpa using h2) (pow_ne_zero k (sub_ne_zero.2 h3)) hw
  · obtain rfl | hk0 := eq_or_ne k 0
    · exact Or.inr fun w hw => key (by simpa using h0W) (by simpa using hρ) (by simp) hw
    · refine Or.inl fun w hw => analyticOrderAt_eq_top.2 ?_
      filter_upwards [isOpen_ball.mem_nhds hw] with z hz
      have h1 : z - w₀ ∈ closedBall (0 : ℂ) r := by simpa [dist_eq_norm] using (mem_ball.1 hz).le
      simpa [q, hk0] using hk (z - w₀, 0)
        ((hmem _).2 ⟨by simpa using (hrw h1).2.1, by simpa using hρ⟩)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {N : ℂ → S → ℕ∞} {σ₀ : ℂ}

/-- An unordered tuple is holomorphic in a parameter if the products of the differences from fixed
numbers are, in a coordinate. -/
theorem mdifferentiableAt_mk_of_prod {κ : OpenPartialHomeomorph S ℂ}
    (hκ : κ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {d : ℕ} {b : ℂ → Fin d → ℂ}
    (hb : ∀ i, b σ₀ i ∈ κ.target) (h : ∀ z, DifferentiableAt ℂ (fun σ => ∏ i, (z - b σ i)) σ₀) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ)
      (fun σ => SymmetricProductSpace.mk fun i => κ.symm (b σ i)) σ₀ := by
  let P : ℂ → ℂ[X] := fun σ => ∏ i, (X - C (b σ i))
  have hP (σ) : (P σ).Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have hPd (σ) : (P σ).natDegree = d := by simp [P]
  have hr (σ) : (P σ).roots = Multiset.map (b σ) Finset.univ.val := by
    rw [← roots_multiset_prod_X_sub_C (Multiset.map (b σ) Finset.univ.val), Multiset.map_map]
    rfl
  let e : ℂ → Fin d → ℂ := fun σ i => (P σ).coeff i
  have he (σ) : monicPolynomial (e σ) = P σ := monicPolynomial_coeff (hP σ) (hPd σ)
  have hv : Set.InjOn (fun i : Fin (d + 1) => ((i : ℕ) : ℂ)) (Finset.univ : Finset (Fin (d + 1))) :=
    fun i _ j _ hij => Fin.ext (Nat.cast_injective hij)
  have hed : DifferentiableAt ℂ e σ₀ := differentiableAt_pi.2 fun j => by
    have h1 (σ) : e σ j = ∑ i : Fin (d + 1), (∏ k, (((i : ℕ) : ℂ) - b σ k)) *
        (Lagrange.basis Finset.univ (fun i : Fin (d + 1) => ((i : ℕ) : ℂ)) i).coeff j := by
      have h2 := Lagrange.eq_interpolate hv (f := P σ) (by
        rw [Finset.card_univ, Fintype.card_fin, degree_eq_natDegree (hP σ).ne_zero, hPd σ]
        exact_mod_cast Nat.lt_succ_self d)
      simp only [e]
      rw [h2, Lagrange.interpolate_apply, finsetSum_coeff]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [coeff_C_mul]
      simp [P, eval_prod]
    simp only [h1]
    exact DifferentiableAt.fun_sum fun i _ => (h _).mul_const _
  have hU (σ) : (SymmetricProductSpace.mk fun i => κ.symm (b σ i)) = (chart κ).symm (e σ) := by
    refine SymmetricProductSpace.ext ?_
    change _ = (monicPolynomial (e σ)).roots.map κ.symm
    rw [he, hr, Multiset.map_map, points_mk, List.ofFn_eq_map]
    rfl
  simp only [hU]
  have hc : MDifferentiableAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) (chart κ).symm (e σ₀) := by
    refine ((contMDiffOn_symm_of_mem_maximalAtlas (n := ω) (IsManifold.subset_maximalAtlas
      (chart_mem_atlas_symmetricProduct hκ))).contMDiffAt
        ((chart κ).open_target.mem_nhds fun z hz => ?_)).mdifferentiableAt (by simp)
    rw [he, hr] at hz
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hz
    exact hb i
  exact hc.comp σ₀ (mdifferentiableAt_iff_differentiableAt.2 hed)

open Classical in
/-- **A curve near a point of the surface** is given by a holomorphic unordered tuple of points, and
perhaps copies of the surface. -/
theorem IsSheetCurveAt.exists_tuple {p₀ : S} (h : IsSheetCurveAt N (σ₀, p₀)) {O : Set S}
    (hO : O ∈ 𝓝 p₀) :
    ∃ V ⊆ O, IsOpen V ∧ p₀ ∈ V ∧ ∃ (d : ℕ) (u : ℂ → SymmetricProductSpace S d),
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) u σ₀ ∧ (∀ p ∈ points (u σ₀), p = p₀) ∧
      (∀ᶠ σ in 𝓝 σ₀, ∀ p ∈ points (u σ), p ∈ V) ∧
      (∀ᶠ σ in 𝓝[≠] σ₀, ∀ p ∈ V, ((points (u σ)).count p : ℕ∞) = N σ p) ∧
      ((∀ p ∈ V, N σ₀ p = ⊤) ∨ ∀ p ∈ V, ((points (u σ₀)).count p : ℕ∞) = N σ₀ p) := by
  obtain ⟨κ, hκ, hp₀, f, hf, hf0, hN⟩ := h
  rw [nhds_prod_eq, eventually_prod_iff] at hN
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := hN
  have hO' : κ.target ∩ κ.symm ⁻¹' O ∩ {w | Q w} ∈ 𝓝 (κ p₀) :=
    inter_mem (inter_mem (κ.open_target.mem_nhds (κ.map_source hp₀))
      ((κ.continuousAt_symm (κ.map_source hp₀)).preimage_mem_nhds (by rwa [κ.left_inv hp₀]))) hQ
  obtain ⟨r, hr, hrO, d, b, hb0, hb, hprod, hcard, hcard0⟩ := exists_zeros_of_analyticAt hf hf0 hO'
  have hV {p : S} (hp : p ∈ κ.source ∩ κ ⁻¹' ball (κ p₀) r) {σ : ℂ}
      (hσ : ∀ i, b σ i ∈ ball (κ p₀) r) :
      (points (SymmetricProductSpace.mk fun i => κ.symm (b σ i))).count p =
        Nat.card {i // b σ i = κ p} := by
    rw [DomainBoundary.count_points_mk, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun i => ?_)
    rw [eq_comm, κ.eq_symm_apply hp.1 (hrO (hσ i)).1.1, eq_comm]
  refine ⟨κ.source ∩ κ ⁻¹' ball (κ p₀) r, fun p hp => ?_, κ.isOpen_inter_preimage isOpen_ball,
    ⟨hp₀, mem_ball_self hr⟩, d, fun σ => SymmetricProductSpace.mk fun i => κ.symm (b σ i),
    mdifferentiableAt_mk_of_prod hκ (fun i => hb0 i ▸ κ.map_source hp₀) hprod, fun p hp => ?_, ?_,
    ?_, ?_⟩
  · simpa [κ.left_inv hp.1] using (hrO hp.2).1.2
  · obtain ⟨i, rfl⟩ := mem_points_mk.1 hp
    rw [hb0, κ.left_inv hp₀]
  · filter_upwards [hb] with σ hσ p hp
    obtain ⟨i, rfl⟩ := mem_points_mk.1 hp
    have h1 := (hrO (hσ i)).1.1
    exact ⟨κ.map_target h1, by simpa [κ.right_inv h1] using hσ i⟩
  · filter_upwards [hcard, hb.filter_mono nhdsWithin_le_nhds, hP.filter_mono nhdsWithin_le_nhds]
      with σ hσ hσb hσP p hp
    rw [hV hp hσb, hσ _ hp.2, ← hPQ hσP (hrO hp.2).2, κ.left_inv hp.1]
  · refine hcard0.imp (fun h p hp => ?_) fun h p hp => ?_
    · rw [← h _ hp.2, ← hPQ hP.self_of_nhds (hrO hp.2).2, κ.left_inv hp.1]
    · rw [hV hp hb.self_of_nhds, h _ hp.2, ← hPQ hP.self_of_nhds (hrO hp.2).2, κ.left_inv hp.1]

/-- If the curve has no sheets near a point of the surface for some parameters close to `σ₀`, it has
none there for the others. -/
theorem IsSheetCurveAt.exists_forall_eq_zero {p : S} (h : IsSheetCurveAt N (σ₀, p)) {O : Set S}
    (hO : O ∈ 𝓝 p) (h0 : ∃ᶠ σ in 𝓝[≠] σ₀, ∀ q ∈ O, N σ q = 0 ∨ N σ q = ⊤) :
    ∃ V ∈ 𝓝 p, (∀ᶠ σ in 𝓝[≠] σ₀, ∀ q ∈ V, N σ q = 0) ∧ ∀ q ∈ V, N σ₀ q = 0 ∨ N σ₀ q = ⊤ := by
  classical
  obtain ⟨V, hVO, hV, hpV, d, u, -, -, hu, hN, hN₀⟩ := h.exists_tuple hO
  obtain rfl : d = 0 := by
    obtain ⟨σ, h1, h2, h3⟩ :=
      (h0.and_eventually (hN.and (hu.filter_mono nhdsWithin_le_nhds))).exists
    rw [← card_points (u σ), Multiset.card_eq_zero, Multiset.eq_zero_iff_forall_notMem]
    intro q hq
    have h4 := h2 q (h3 q hq)
    obtain h5 | h5 := h1 q (hVO (h3 q hq))
    · rw [h5, Nat.cast_eq_zero, Multiset.count_eq_zero] at h4
      exact h4 hq
    · exact ENat.natCast_ne_top _ (h4.trans h5)
  have h0 (σ) : points (u σ) = 0 := Multiset.card_eq_zero.1 (card_points (u σ))
  refine ⟨V, hV.mem_nhds hpV, hN.mono fun σ hσ q hq => ?_, fun q hq => ?_⟩
  · simpa [h0] using (hσ q hq).symm
  · exact hN₀.symm.imp (fun h => by simpa [h0] using (h q hq).symm) fun h => h q hq

end FloerAnalysis
