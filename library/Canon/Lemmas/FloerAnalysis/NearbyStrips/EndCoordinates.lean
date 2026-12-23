/-
Holomorphic coordinates of a symmetric product at the ends of a holomorphic disc.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.AllStrands
import Canon.Lemmas.FloerAnalysis.GenericCurves.PointVelocity
import Canon.Lemmas.FloerAnalysis.GenericCurves.SeparatedPoints
import Canon.Lemmas.FloerAnalysis.GenericCurves.ShiftProduct
import Canon.Lemmas.FloerAnalysis.NearbyStrips.Basic
import Canon.Lemmas.FloerAnalysis.TR.NearbySections

/-!
# Holomorphic coordinates at the ends of a disc

At an end a holomorphic disc of a symmetric product of a surface tends to a common point of the two
tori. Its points are different, and they are crossings of two curves. So their coordinates on the
surface are holomorphic coordinates of the symmetric product, in which the tori are tangent to
products of lines, and the lines have different directions. Beyond some time the charts along the
disc do not change, so they are compared with these coordinates uniformly.

## Main results

* `FloerAnalysis.NearbyStrips.exists_torus_coordinates`: coordinates at a common point of two tori.
* `FloerAnalysis.NearbyStrips.exists_end_coordinates`: coordinates at an end of a disc.
-/

open Complex Filter FloerAnalysis.TR FloerAnalysis.GenericCurves HeegaardFloer Metric
open Set SymmetricProductSpace Topology
open HeegaardFloer.CurveFamily (IsCurveFamily Crosses)
open scoped ContDiff ENNReal Manifold

noncomputable section

namespace FloerAnalysis.NearbyStrips

/-- A smooth map is nearly linear in some of its variables, near a point, uniformly for the others
in a compact set. -/
theorem exists_forall_norm_sub_fderiv_le {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : P × E → F} {K : Set P} {v₀ : E} (hK : IsCompact K)
    (hG : ∀ s ∈ K, ContDiffAt ℝ ∞ G (s, v₀)) :
    ContinuousOn (fun s => fderiv ℝ (fun v => G (s, v)) v₀) K ∧
    ∀ ε > 0, ∃ δ > 0, ∀ s ∈ K, ∀ v ∈ ball v₀ δ, ∀ w ∈ ball v₀ δ,
      ‖G (s, v) - G (s, w) - fderiv ℝ (fun v => G (s, v)) v₀ (v - w)‖ ≤ ε * ‖v - w‖ := by
  have h1 (s) (hs : s ∈ K) : ContinuousAt (fun a : P × E => fderiv ℝ (fun v => G (a.1, v)) a.2)
      (s, v₀) := by
    refine (ContDiffAt.fderiv (n := ∞) (m := 0) (f := fun (a : P × E) v => G (a.1, v))
      (g := fun a => a.2) ?_ contDiffAt_snd (by simp)).continuousAt
    exact ContDiffAt.comp ((s, v₀), v₀) (f := fun a : (P × E) × E => (a.1.1, a.2)) (hG s hs)
      (by fun_prop)
  have h2 (s) (hs : s ∈ K) : ContinuousAt (fun s => fderiv ℝ (fun v => G (s, v)) v₀) s :=
    ContinuousAt.comp (f := fun s => (s, v₀)) (h1 s hs) (by fun_prop)
  refine ⟨fun s hs => (h2 s hs).continuousWithinAt, fun ε hε => ?_⟩
  have h3 : ∀ᶠ v in 𝓝 v₀, ∀ s ∈ K, DifferentiableAt ℝ (fun v => G (s, v)) v ∧
      ‖fderiv ℝ (fun v => G (s, v)) v - fderiv ℝ (fun v => G (s, v)) v₀‖ < ε := by
    refine hK.eventually_forall_of_forall_eventually fun s hs => ?_
    have h3 : ContinuousAt (fun a : E × P => (a.2, a.1)) (v₀, s) := by fun_prop
    have h4 : ContinuousAt (fun a : E × P => fderiv ℝ (fun v => G (a.2, v)) a.1) (v₀, s) :=
      ContinuousAt.comp (g := fun a : P × E => fderiv ℝ (fun v => G (a.1, v)) a.2)
        (f := fun a : E × P => (a.2, a.1)) (x := (v₀, s)) (h1 s hs) h3
    have h5 : ContinuousAt (fun a : E × P => fderiv ℝ (fun v => G (a.2, v)) v₀) (v₀, s) :=
      ContinuousAt.comp (g := fun s => fderiv ℝ (fun v => G (s, v)) v₀)
        (f := fun a : E × P => a.2) (x := (v₀, s)) (h2 s hs) (by fun_prop)
    have h6 : ∀ᶠ a in 𝓝 (s, v₀), ContDiffAt ℝ 1 G a :=
      ((hG s hs).of_le (by simp)).eventually (by simp)
    have h7 : ∀ᶠ a : E × P in 𝓝 (v₀, s),
        ‖fderiv ℝ (fun v => G (a.2, v)) a.1 - fderiv ℝ (fun v => G (a.2, v)) v₀‖ < ε :=
      Tendsto.eventually_lt_const (by simpa using hε) (h4.sub h5).norm
    filter_upwards [h3.eventually h6, h7] with a h5 h6
    exact ⟨(h5.differentiableAt one_ne_zero).comp a.1 (f := fun v => (a.2, v)) (by fun_prop), h6⟩
  obtain ⟨δ, hδ, h4⟩ := Metric.eventually_nhds_iff_ball.1 h3
  refine ⟨δ, hδ, fun s hs v hv w hw => ?_⟩
  exact (convex_ball v₀ δ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun x hx => (h4 x hx s hs).1.hasFDerivAt.hasFDerivWithinAt) (fun x hx => (h4 x hx s hs).2.le)
    hw hv

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {g : ℕ}

/-- Near a tuple of different points these points are holomorphic functions of the tuple. -/
private theorem exists_points {p : Fin g → S} (hp : Function.Injective p) :
    ∃ (N : Set (SymmetricProductSpace S g)) (π : SymmetricProductSpace S g → Fin g → S),
      IsOpen N ∧ mk p ∈ N ∧ π (mk p) = p ∧ ∀ z ∈ N, mk (π z) = z ∧ ∀ i,
        π z i ∈ (chartAt ℂ (p i)).source ∧
        ContMDiffAt 𝓘(ℂ, Fin g → ℂ) 𝓘(ℂ) ω (fun z => π z i) z := by
  obtain ⟨U, hU, hd⟩ := (finite_range p).t2_separation
  set W : Fin g → Set S := fun i => U (p i) ∩ (chartAt ℂ (p i)).source with hWdef
  have hW (i) : IsOpen (W i) := (hU (p i)).2.inter (chartAt ℂ (p i)).open_source
  obtain ⟨π, hπ⟩ := exists_contMDiffAt_points hW fun i j hij =>
    (hd ⟨i, rfl⟩ ⟨j, rfl⟩ (hp.ne hij)).mono inter_subset_left inter_subset_left
  have hpW : p ∈ univ.pi W := fun i _ => ⟨(hU (p i)).1, mem_chart_source ℂ (p i)⟩
  refine ⟨mk '' univ.pi W, π, isOpenMap_mk _ (isOpen_set_pi finite_univ fun i _ => hW i),
    mem_image_of_mem _ hpW, (hπ p hpW).1, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  rw [(hπ q hq).1]
  exact ⟨rfl, fun i => ⟨(hq i trivial).2, (hπ q hq).2 i⟩⟩

variable {a b : Fin g → Circle → S}

omit [Nonempty S] in
/-- A point of a tuple that moves in the torus of a family of curves moves along a curve. -/
private theorem exists_eq_mul_velocity {c : Fin g → Circle → S} (hc : IsCurveFamily c) {γ : ℝ → S}
    {k : Fin g} {s : Circle} (h0 : γ 0 = c k s) (hγ : ContinuousAt γ 0)
    (hmem : ∀ᶠ t in 𝓝 0, γ t ∈ ⋃ j, range (c j)) {τ : ℂ}
    (hτ : HasDerivAt (fun t => chartAt ℂ (c k s) (γ t)) τ 0) :
    ∃ r : ℝ, τ = r * velocity (c k) s := by
  classical
  rw [← CurveFamily.isTangentVector_iUnion_iff hc]
  have h1 : (fun t => if γ t ∈ ⋃ j, range (c j) then γ t else c k s) =ᶠ[𝓝 0] γ :=
    hmem.mono fun t ht => if_pos ht
  refine ⟨_, h1.eq_of_nhds.trans h0, fun t => ?_, hγ.congr h1.symm,
    hτ.congr_of_eventuallyEq (h1.mono fun t ht => congrArg _ ht)⟩
  split_ifs with h
  · exact h
  · exact mem_iUnion.2 ⟨k, s, rfl⟩

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- The points of a tuple of a torus are on the curves. -/
private theorem mem_iUnion_of_mem_torus {A : Fin g → Set S} {q : Fin g → S}
    (hq : mk q ∈ torus A) (k : Fin g) : q k ∈ ⋃ j, A j := by
  obtain ⟨q', hq', h⟩ := hq
  have h1 : q k ∈ points (mk q') := h ▸ mem_points_mk.2 ⟨k, rfl⟩
  obtain ⟨j, hj⟩ := mem_points_mk.1 h1
  exact mem_iUnion.2 ⟨j, hj ▸ hq' j⟩

/-- **Holomorphic coordinates at a common point of two tori**, in which both are, to first order,
products of lines with different directions. -/
theorem exists_torus_coordinates (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    {x : SymmetricProductSpace S g} (hxa : x ∈ torus (range ∘ a)) (hxb : x ∈ torus (range ∘ b)) :
    ∃ (θ : Fin g → ℝ) (N : Set (SymmetricProductSpace S g))
      (F : SymmetricProductSpace S g → Fin g → ℂ) (E : (Fin g → ℂ) → SymmetricProductSpace S g),
      IsOpen N ∧ x ∈ N ∧ ContMDiffOn 𝓘(ℂ, Fin g → ℂ) 𝓘(ℂ, Fin g → ℂ) ω F N ∧
      ContMDiffAt 𝓘(ℝ, Fin g → ℂ) 𝓘(ℝ, Fin g → ℂ) ∞ E (F x) ∧ (∀ z ∈ N, E (F z) = z) ∧
      (∀ k, Real.sin (θ k) ≠ 0) ∧ ∀ (γ : ℝ → SymmetricProductSpace S g) (v : Fin g → ℂ), γ 0 = x →
        ContinuousAt γ 0 → HasDerivAt (fun t => F (γ t)) v 0 → ∀ k,
          ((∀ᶠ t in 𝓝 0, γ t ∈ torus (range ∘ b)) → (v k).im = 0) ∧
          ((∀ᶠ t in 𝓝 0, γ t ∈ torus (range ∘ a)) → (exp (-θ k * I) * v k).im = 0) := by
  obtain ⟨p, hp, rfl⟩ := hxa
  choose s hs using hp
  have hpb (k) : ∃ j t, b j t = p k := by simpa using mem_iUnion_of_mem_torus hxb k
  choose j t ht using hpb
  have hinj : Function.Injective p := fun k l hkl => by
    by_contra h
    exact disjoint_left.1 (ha.disjoint h) ⟨s k, hs k⟩ ⟨s l, (hs l).trans hkl.symm⟩
  obtain ⟨N, π, hN, hpN, hπp, hπ⟩ := exists_points hinj
  set A : Fin g → ℂ := fun k => velocity (a k) (s k)
  set B : Fin g → ℂ := fun k => velocity (b (j k)) (t k)
  have hA (k) : A k ≠ 0 := ha.velocity_ne_zero k _
  have hB (k) : B k ≠ 0 := hb.velocity_ne_zero _ _
  have hexp (r : ℝ) (w : ℂ) : exp (r * I) * (exp (-r * I) * w) = w := by
    rw [← mul_assoc, ← exp_add, ← add_mul, add_neg_cancel, zero_mul, exp_zero, one_mul]
  have hchart (k) : chartAt ℂ (p k) ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S :=
    IsManifold.chart_mem_maximalAtlas _
  refine ⟨fun k => arg (A k) - arg (B k), N,
    fun z k => exp (-arg (B k) * I) * chartAt ℂ (p k) (π z k),
    fun w => mk fun k => (chartAt ℂ (p k)).symm (exp (arg (B k) * I) * w k), hN, hpN,
    fun z hz => ContMDiffAt.contMDiffWithinAt (contMDiffAt_pi_space.2 fun k => ?_),
    contMDiffAt_mk fun k => ?_, fun z hz => ?_, fun k => ?_, fun γ v h0 hγ hv k => ?_⟩
  · exact (contDiff_const.mul contDiff_id).contMDiff.contMDiffAt.comp z
      ((contMDiffAt_of_mem_maximalAtlas (hchart k) ((hπ z hz).2 k).1).comp z ((hπ z hz).2 k).2)
  · refine ContMDiffAt.comp (g := (chartAt ℂ (p k)).symm) _
      (contMDiffAt_symm_of_mem_maximalAtlas (mem_maximalAtlas_real (hchart k)) ?_)
      (contDiff_const.mul (contDiff_apply ℝ ℂ k)).contMDiff.contMDiffAt
    rw [hexp, hπp]
    exact mem_chart_target ℂ (p k)
  · refine Eq.trans (congrArg SymmetricProductSpace.mk (funext fun k => ?_)) (hπ z hz).1
    rw [hexp, (chartAt ℂ (p k)).left_inv ((hπ z hz).2 k).1]
  · rw [Real.sin_sub, sin_arg, cos_arg (hB k), sin_arg, cos_arg (hA k)]
    have h1 := hab k (j k) (s k) (t k) ((hs k).trans (ht k).symm)
    have h2 := norm_ne_zero_iff.2 (hA k)
    have h3 := norm_ne_zero_iff.2 (hB k)
    intro h4
    refine h1 ?_
    field_simp at h4
    simp [mul_im]
    linarith
  · have hx := hπ _ hpN
    have key {c : Fin g → Circle → S} (hc : IsCurveFamily c) {i : Fin g} {σ : Circle}
        (hσ : c i σ = p k) (hm : ∀ᶠ t in 𝓝 0, γ t ∈ torus (range ∘ c)) :
        ∃ r : ℝ, v k = exp (-arg (B k) * I) * (r * velocity (c i) σ) := by
      obtain ⟨r, hr⟩ := exists_eq_mul_velocity hc (k := i) (s := σ) (γ := fun t => π (γ t) k)
        (τ := exp (arg (B k) * I) * v k) (by rw [h0, hπp, hσ])
        (ContinuousAt.comp_of_eq (hx.2 k).2.continuousAt hγ h0) (by
          filter_upwards [hm, hγ.eventually (hN.mem_nhds (h0 ▸ hpN))] with t h1 h2
          exact mem_iUnion_of_mem_torus (by rwa [(hπ _ h2).1]) k) (by
          refine ((hasDerivAt_pi.1 hv k).const_mul (exp (arg (B k) * I))).congr_of_eventuallyEq
            (.of_forall fun t => ?_)
          beta_reduce
          rw [hexp, hσ])
      exact ⟨r, by rw [← hr, ← mul_assoc, ← exp_add, neg_mul, neg_add_cancel, exp_zero, one_mul]⟩
    have him (r : ℝ) (C : ℂ) : (exp (-arg C * I) * (r * C)).im = 0 := by
      have h1 : exp (-arg C * I) * (r * C) = (r * ‖C‖ : ℝ) := calc
        _ = exp (-arg C * I) * (r * (‖C‖ * exp (arg C * I))) := by rw [norm_mul_exp_arg_mul_I]
        _ = r * ‖C‖ * (exp (arg C * I) * (exp (-arg C * I) * 1)) := by ring
        _ = _ := by rw [hexp]; simp
      rw [h1, ofReal_im]
    constructor
    · intro hm
      obtain ⟨r, hr⟩ := key hb (ht k) hm
      rw [hr, him]
    · intro hm
      obtain ⟨r, hr⟩ := key ha (hs k) hm
      rw [hr, ← mul_assoc, ← exp_add, ← him r (A k)]
      congr 3
      push_cast
      ring

variable {x y : SymmetricProductSpace S g} {Tα Tβ : Set (SymmetricProductSpace S g)}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {ξ : StripSections g p} {Φ : (ℝ × ℝ) × (Fin g → ℂ) → SymmetricProductSpace S g}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace S g → Fin g → ℂ} {V : Set ((ℝ × ℝ) × (Fin g → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace S g)} {ρ R : ℝ}

/-- An end of a disc and of a chart family along it. -/
private theorem exists_end (hu : IsWhitneyDisk Tα Tβ x y u)
    (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {ς : ℝ} (hς : ς = 1 ∨ ς = -1) :
    ∃ z₀, z₀ ∈ Tα ∩ Tβ ∧
      (∀ B ∈ 𝓝 z₀, ∃ T : ℝ, ∀ q ∈ strip, T ≤ ς * q.2 → stripForm u q ∈ B) ∧
      (∀ q : ℝ × ℝ, R < ς * q.2 → (q, (0 : Fin g → ℂ)) ∈ V → Φ (q, 0) = z₀) ∧
      ∀ (q : (ℝ × ℝ) × (Fin g → ℂ)) (t : ℝ), q ∈ V → R < ς * q.1.2 → R < ς * t →
        ((q.1.1, t), q.2) ∈ V ∧ Φ q = Φ ((q.1.1, t), q.2) := by
  obtain ⟨hx, hy⟩ := mem_inter_of_isWhitneyDisk hu
  obtain rfl | rfl := hς
  · refine ⟨y, hy, fun B hB => ?_, fun q hq hV => h.zero_pos q hV (by simpa using hq),
      fun q t hq h1 h2 => h.static_pos q t hq (by simpa using h1) (by simpa using h2)⟩
    obtain ⟨T, hT⟩ := StripDisc.exists_mapsTo_halfStrip_top hu hB
    exact ⟨T, fun q hq hTq => hT ⟨hq.1, by simpa using hTq⟩⟩
  · refine ⟨x, hx, fun B hB => ?_, fun q hq hV => h.zero_neg q hV (by linarith),
      fun q t hq h1 h2 => h.static_neg q t hq (by linarith) (by linarith)⟩
    obtain ⟨T, hT⟩ := StripDisc.exists_mapsTo_halfStrip_bot hu hB
    refine ⟨T, fun q hq hTq => ?_⟩
    simpa using hT (x := (q.1, -q.2)) ⟨hq.1, by simpa using hTq⟩

/-- **Holomorphic coordinates at an end** of a disc, in which the two tori are products of lines
with different directions. -/
theorem exists_end_coordinates (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    (hξ : IsSectionOf Φ ρ ξ u) (hab : Crosses a b) {ς : ℝ} (hς : ς = 1 ∨ ς = -1) :
    ∃ (K : ℝ) (θ : Fin g → ℝ) (N : Set (SymmetricProductSpace S g))
      (F : SymmetricProductSpace S g → Fin g → ℂ) (L : ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)),
      IsOpen N ∧ ContMDiffOn 𝓘(ℂ, Fin g → ℂ) 𝓘(ℂ, Fin g → ℂ) ω F N ∧ (∀ k, Real.sin (θ k) ≠ 0) ∧
      ContinuousOn L (Icc 0 1) ∧ (∀ s ∈ Icc (0 : ℝ) 1, ∀ v, ‖v‖ ≤ K * ‖L s v‖) ∧
      (∀ v ∈ realVectors g, ∀ k, (L 0 v k).im = 0 ∧ (exp (-θ k * I) * L 1 v k).im = 0) ∧
      ∀ ε > 0, ∃ T : ℝ, ∃ O ∈ 𝓝ˢ (diagonal (SymmetricProductSpace S g)), ∀ q ∈ strip, T ≤ ς * q.2 →
        ∀ z, (stripForm u q, z) ∈ O → stripForm u q ∈ N ∧ z ∈ N ∧ (q, z) ∈ W ∧
          ‖F z - F (stripForm u q) - L q.1 (Ψ (q, z) - CR.rep ξ q)‖ ≤
            ε * ‖Ψ (q, z) - CR.rep ξ q‖ := by
  obtain ⟨z₀, hz₀, hlim, hzero, hstatic⟩ := exists_end hu h hς
  obtain ⟨θ, N, F, E, hN, hzN, hF, hE, hEF, hθ, htan⟩ :=
    exists_torus_coordinates ha hb hab hz₀.1 hz₀.2
  set t₀ : ℝ := ς * (R + 1) with ht₀def
  have ht₀ : R < ς * t₀ := by obtain rfl | rfl := hς <;> simp [t₀]
  have hV (s) (hs : s ∈ Icc (0 : ℝ) 1) : ((s, t₀), (0 : Fin g → ℂ)) ∈ V :=
    h.subset_source ⟨⟨hs, trivial⟩, mem_ball_self h.radius_pos⟩
  have hΦ0 (s) (hs : s ∈ Icc (0 : ℝ) 1) : Φ ((s, t₀), 0) = z₀ := hzero _ ht₀ (hV s hs)
  have hΨ0 (s) (hs : s ∈ Icc (0 : ℝ) 1) : ((s, t₀), z₀) ∈ W ∧ Ψ ((s, t₀), z₀) = 0 := by
    simpa only [hΦ0 s hs] using h.left_inv _ (hV s hs)
  have hF' : ContMDiffAt 𝓘(ℝ, Fin g → ℂ) 𝓘(ℝ, Fin g → ℂ) ∞ F z₀ := by
    have h1 := hF.contMDiffAt (hN.mem_nhds hzN)
    exact ⟨h1.1, (h1.2.restrict_scalars ℝ).of_le le_top⟩
  -- the chart family in the coordinates, and its inverse
  set G : ℝ × (Fin g → ℂ) → Fin g → ℂ := fun a => F (Φ ((a.1, t₀), a.2))
  set M : ℝ × (Fin g → ℂ) → Fin g → ℂ := fun a => Ψ ((a.1, t₀), E a.2)
  have hG (s) (hs : s ∈ Icc (0 : ℝ) 1) : ContDiffAt ℝ ∞ G (s, 0) := by
    refine (ContMDiffAt.comp_of_eq (g := F) hF' (ContMDiffAt.comp (s, (0 : Fin g → ℂ)) (g := Φ)
      (f := fun a : ℝ × (Fin g → ℂ) => ((a.1, t₀), a.2))
      (h.contMDiffOn.contMDiffAt (h.isOpen_source.mem_nhds (hV s hs))) ?_) (hΦ0 s hs)).contDiffAt
    exact ContDiffAt.contMDiffAt (by fun_prop)
  have hM (s) (hs : s ∈ Icc (0 : ℝ) 1) : ContDiffAt ℝ ∞ M (s, F z₀) := by
    have h1 : ((s, t₀), E (F z₀)) ∈ W := by rw [hEF z₀ hzN]; exact (hΨ0 s hs).1
    refine (ContMDiffAt.comp (s, F z₀) (g := Ψ)
      (f := fun a : ℝ × (Fin g → ℂ) => ((a.1, t₀), E a.2))
      (h.contMDiffOn_inverse.contMDiffAt (h.isOpen_target.mem_nhds h1)) ?_).contDiffAt
    refine ContMDiffAt.prodMk (ContDiffAt.contMDiffAt (by fun_prop))
      (ContMDiffAt.comp (s, F z₀) (f := fun a : ℝ × (Fin g → ℂ) => a.2) hE
        (ContDiffAt.contMDiffAt (by fun_prop)))
  have hΦc (s) (hs : s ∈ Icc (0 : ℝ) 1) : ContinuousAt (fun v => Φ ((s, t₀), v)) 0 :=
    (h.contMDiffOn.continuousOn.continuousAt (h.isOpen_source.mem_nhds (hV s hs))).comp
      (f := fun v => ((s, t₀), v)) (by fun_prop)
  have hGd (s) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasFDerivAt (fun v => G (s, v)) (fderiv ℝ (fun v => G (s, v)) 0) 0 :=
    (((hG s hs).differentiableAt (by simp)).comp (0 : Fin g → ℂ) (f := fun v => (s, v))
      (by fun_prop)).hasFDerivAt
  obtain ⟨hLc, hL⟩ := exists_forall_norm_sub_fderiv_le isCompact_Icc hG
  obtain ⟨hMc, -⟩ := exists_forall_norm_sub_fderiv_le isCompact_Icc hM
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hMc
  refine ⟨K, θ, N, F, fun s => fderiv ℝ (fun v => G (s, v)) 0, hN, hF, hθ, hLc, fun s hs v => ?_,
    fun v hv k => ?_, fun ε hε => ?_⟩
  · have h1 : HasFDerivAt (fun w => M (s, w)) (fderiv ℝ (fun w => M (s, w)) (F z₀)) (G (s, 0)) := by
      rw [show G (s, 0) = F z₀ from congrArg F (hΦ0 s hs)]
      exact (((hM s hs).differentiableAt (by simp)).comp (F z₀) (f := fun w => (s, w))
        (by fun_prop)).hasFDerivAt
    have h2 : (fun v => M (s, G (s, v))) =ᶠ[𝓝 0] id := by
      have h3 : ContinuousAt (fun v : Fin g → ℂ => ((s, t₀), v)) 0 := by fun_prop
      filter_upwards [h3.eventually (h.isOpen_source.mem_nhds (hV s hs)),
        (hΦc s hs).eventually (hN.mem_nhds (show Φ _ ∈ N by rwa [hΦ0 s hs]))] with v h4 h5
      show Ψ ((s, t₀), E (F (Φ ((s, t₀), v)))) = v
      rw [hEF _ h5]
      exact (h.left_inv _ h4).2
    have h3 := (HasFDerivAt.comp (g := fun w => M (s, w)) 0 h1 (hGd s hs)).unique
      ((hasFDerivAt_id (𝕜 := ℝ) (0 : Fin g → ℂ)).congr_of_eventuallyEq h2)
    calc ‖v‖ = ‖fderiv ℝ (fun w => M (s, w)) (F z₀) (fderiv ℝ (fun v => G (s, v)) 0 v)‖ :=
          congrArg norm (DFunLike.congr_fun h3 v).symm
      _ ≤ K * _ := ContinuousLinearMap.le_of_opNorm_le _ (hK s hs) _
  · have h1 : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ (zero_smul ℝ v)
    have h2 : ∀ᶠ t : ℝ in 𝓝 0, t • v ∈ ball (0 : Fin g → ℂ) ρ ∧ t • v ∈ realVectors g :=
      (h1.eventually (ball_mem_nhds 0 h.radius_pos)).mono fun t ht =>
        ⟨ht, fun k => by simp [hv k]⟩
    have h3 (s) (hs : s ∈ Icc (0 : ℝ) 1) := htan (fun t => Φ ((s, t₀), t • v))
      (fderiv ℝ (fun v => G (s, v)) 0 v) (by rw [zero_smul, hΦ0 s hs])
      (ContinuousAt.comp_of_eq (g := fun v => Φ ((s, t₀), v)) (f := fun t : ℝ => t • v) (hΦc s hs)
        (by fun_prop) (zero_smul ℝ v)) (by
        refine HasFDerivAt.comp_hasDerivAt_of_eq (f := fun t : ℝ => t • v) 0 (hGd s hs) ?_ (by simp)
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const v) k
    exact ⟨(h3 0 (by simp)).1 (h2.mono fun t ht => (h.edge_zero t₀ _ ht.1).2 ht.2),
      (h3 1 (by simp)).2 (h2.mono fun t ht => (h.edge_one t₀ _ ht.1).2 ht.2)⟩
  · have := ChartedSpace.locallyCompactSpace (Fin g → ℂ) (SymmetricProductSpace S g)
    obtain ⟨δ, hδ, h1⟩ := hL ε hε
    have h2 : ∀ᶠ z in 𝓝 z₀, ∀ s ∈ Icc (0 : ℝ) 1, ((s, t₀), z) ∈ W ∧ Ψ ((s, t₀), z) ∈ ball 0 δ := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
      have h3 : ContinuousAt (fun a : SymmetricProductSpace S g × ℝ => ((a.2, t₀), a.1))
        (z₀, s) := by fun_prop
      have h4 := h.isOpen_target.mem_nhds (hΨ0 s hs).1
      exact h3.eventually (inter_mem h4 ((h.contMDiffOn_inverse.continuousOn.continuousAt
        h4).eventually (show ball 0 δ ∈ _ from (hΨ0 s hs).2.symm ▸ ball_mem_nhds 0 hδ)))
    obtain ⟨U, h3, hU, hzU⟩ := eventually_nhds_iff.1 (h2.and (hN.mem_nhds hzN))
    obtain ⟨B, hB, hBc, hBU⟩ := exists_mem_nhds_isClosed_subset (hU.mem_nhds hzU)
    obtain ⟨T, hT⟩ := hlim B hB
    -- nothing depends on the time
    have h4 (q) (hq : q ∈ strip) (hRq : R < ς * q.2) (z) (hz : z ∈ U) : (q, z) ∈ W ∧
        Ψ (q, z) = Ψ ((q.1, t₀), z) ∧ F z = G (q.1, Ψ ((q.1, t₀), z)) := by
      obtain ⟨h5, h6⟩ := h.right_inv _ ((h3 z hz).1 q.1 hq.1).1
      obtain ⟨h7, h8⟩ := hstatic _ q.2 h5 ht₀ hRq
      have h9 := h.left_inv _ h7
      rw [← h8, h6] at h9
      exact ⟨h9.1, h9.2, (congrArg F h6).symm⟩
    refine ⟨max T (R + 1), Bᶜ ×ˢ univ ∪ univ ×ˢ U, ?_, fun q hq hTq z hz => ?_⟩
    · refine ((hBc.isOpen_compl.prod isOpen_univ).union (isOpen_univ.prod hU)).mem_nhdsSet.2 ?_
      rintro ⟨z, w⟩ hzw
      obtain rfl : z = w := hzw
      by_cases hz : z ∈ B
      · exact .inr ⟨trivial, hBU hz⟩
      · exact .inl ⟨hz, trivial⟩
    · have huB := hT q hq ((le_max_left _ _).trans hTq)
      have hzU := (hz.resolve_left fun h => h.1 huB).2
      have hRq : R < ς * q.2 := (lt_add_one R).trans_le ((le_max_right _ _).trans hTq)
      obtain ⟨h5, h6, h7⟩ := h4 q hq hRq z hzU
      obtain ⟨-, h8, h9⟩ := h4 q hq hRq _ (hBU huB)
      refine ⟨(h3 _ (hBU huB)).2, (h3 z hzU).2, h5, ?_⟩
      rw [← (hξ.eq_inverse h hq).2, h6, h7, h8, h9]
      exact h1 q.1 hq.1 _ ((h3 z hzU).1 q.1 hq.1).2 _ ((h3 _ (hBU huB)).1 q.1 hq.1).2

end FloerAnalysis.NearbyStrips
