/-
The multiplicities at the two basepoints of discs and triangles of a winding frame.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DomainBoundary
import Canon.Lemmas.FloerAnalysis.HAT.Generators
import Canon.Lemmas.FloerAnalysis.HS.CrossingPaths
import Canon.Lemmas.FloerAnalysis.HS.TriangleDifference
import Canon.Lemmas.FloerAnalysis.HS.TriangleJumps
import Canon.Lemmas.FloerAnalysis.SURG.DiscLabel
import Canon.Lemmas.FloerAnalysis.SURG.WindingLevels

/-!
# The label identities of a winding frame

Across the core of the meridian at the radius of the longitude a domain jumps by the difference
of its values at the two basepoints.  So a disc of the knot's diagram has as this difference that
of the levels of its ends.  A disc of the surgered diagram has none, and the jump outside the band
counts the change of `k - a` less the turns in multiples of the slope.  A disc of the winding
family and the cores has neither, as a horizontal circle in the band crosses the winding curve
once.  A triangle to the level `coreGrading v` from the generator of `k` full turns over `σ` with
the distinguished point has the difference `t - coreGrading v`, `t = k - a - baseTurns σ`, exactly
when it does not jump across the winding curve outside the band.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.sub_eq_of_core_disc`.
* `FloerAnalysis.Surgery.WindingFrame.eq_of_winding_disc`, `winding_disc_identity`.
* `FloerAnalysis.Surgery.WindingFrame.eq_of_translate_disc`.
* `FloerAnalysis.Surgery.WindingFrame.triangle_identity`, `triangleClass_level_iff`.
-/

open Set Function Filter Topology HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open scoped Manifold Real ComplexConjugate

noncomputable section

namespace FloerAnalysis.Surgery

/-- An angle path that ends where it began up to turns passes each angle as often as it turns. -/
theorem crossCount_int_mul (θ s : ℝ) (m n : ℤ) :
    crossCount θ (s + m * (2 * π)) (s + n * (2 * π)) = n - m := by
  have e : ∀ l : ℤ, (s + l * (2 * π) - θ) / (2 * π) = (s - θ) / (2 * π) + l := fun l => by
    field_simp; ring
  rw [crossCount, e, e, Int.floor_add_intCast, Int.floor_add_intCast]
  ring

namespace WindingFrame

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {F : WindingFrame S d} {Hb H : Fin d → ℝ → ℝ} {a b : ℕ}

/-- Across the core of the meridian at the radius of the longitude a function that is constant
off a closed set jumps by its difference at the two basepoints, when the segment between them
meets the set in the core only. -/
theorem sub_eq_of_hasJump_core_segment {C : Set S} (hC : IsClosed C) {g : S → ℤ}
    (hg : ∀ u ∈ Cᶜ, ∀ v ∈ connectedComponentIn Cᶜ u, g v = g u) {n : ℤ}
    (hn : HasJump g (F.core F.μ) F.s₀ n)
    (hloc : ∀ᶠ y in 𝓝 (F.band F.μ (F.s₀, 0)), y ∈ C → y ∈ range (F.core F.μ))
    (hseg : ∀ t : ℝ, |t| ≤ 1 / 4 → t ≠ 0 → F.band F.μ (F.s₀, t) ∉ C) :
    g F.zPoint - g F.wPoint = n := by
  set p : S := F.band F.μ (F.s₀, 0)
  have hpt : F.core F.μ (Circle.exp F.s₀) = p := F.core_exp _ _
  have hw : HasDerivAt (fun t : ℝ => chartAt ℂ p (F.band F.μ (F.s₀, t)))
      (Isotopy.bandDeriv (F.band F.μ) (F.s₀, 0) (0, 1)) 0 :=
    ((F.isBand F.μ).hasFDerivAt_bandDeriv (F.s₀, 0)).comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_const (0 : ℝ) F.s₀).prodMk (hasDerivAt_id (0 : ℝ)))
  have hsgn : 0 < (conj (coordVelocity (F.core F.μ) p (Circle.exp F.s₀)) *
      Isotopy.bandDeriv (F.band F.μ) (F.s₀, 0) (0, 1)).im := by
    have hv : coordVelocity (F.core F.μ) p (Circle.exp F.s₀) =
        velocity (F.core F.μ) (Circle.exp F.s₀) := by
      rw [← hpt]
      exact tangentCoordChange_self (mem_extChartAt_source _)
    have hv' : velocity (F.core F.μ) (Circle.exp F.s₀) =
        Isotopy.bandDeriv (F.band F.μ) (F.s₀, 0) (1, 0) := by
      have := F.velocity_graph F.μ (h := 0) contDiff_const (fun _ => rfl)
        (fun _ => abs_zero.trans_lt one_pos) F.s₀
      simpa [core] using this
    have h := F.band_pos F.μ (F.s₀, 0) (by simp)
    rw [hv, hv', Complex.mul_im, Complex.conj_re, Complex.conj_im]
    simp only [signedArea] at h
    calc (0 : ℝ) < _ := h
      _ = _ := by rw [neg_mul, ← sub_eq_add_neg]; rfl
  exact (HS.sub_eq_of_crossing_path hC hg (F.isCurveFamily_core.injective F.μ)
    (F.isCurveFamily_core.contMDiff F.μ) (F.isCurveFamily_core.velocity_ne_zero F.μ) hn
    (hpt.symm ▸ hloc)
    (x₀ := p) (hpt ▸ mem_chart_source ℂ _) (τ := 1 / 4) (σ := fun t => F.band F.μ (F.s₀, t))
    (by norm_num) ((F.isBand F.μ).contMDiff.continuous.comp (by fun_prop)).continuousOn hpt.symm
    (fun t ht h0 h => hseg t (abs_le.2 ht) h0 h) hw).1 hsgn

/-- Across the core of the meridian at the radius of the longitude a function on the regions
jumps by its difference at the two basepoints. -/
theorem sub_eq_of_hasJump_core (a b : ℕ) {C : Set S} (hC : IsClosed C) {g : S → ℤ}
    (hg : ∀ u ∈ Cᶜ, ∀ v ∈ connectedComponentIn Cᶜ u, g v = g u)
    (hsub : C ⊆ circleSet F.lower ∪ circleSet (F.winding a b) ∪ circleSet F.core) {n : ℤ}
    (hn : HasJump g (F.core F.μ) F.s₀ n) : g F.zPoint - g F.wPoint = n := by
  set p : S := F.band F.μ (F.s₀, 0)
  have hcl : ∀ {c : Fin d → Circle → S}, CurveFamily.IsCurveFamily c → IsClosed (circleSet c) :=
    fun hc => DomainBoundary.isClosed_curves hc
  have hoth : p ∉ ⋃ j ∈ ({F.μ}ᶜ : Set (Fin d)), range (F.core j) := by
    intro h
    obtain ⟨j, hj, u, hu⟩ := mem_iUnion₂.1 h
    obtain ⟨s, -, hs⟩ := F.exists_core_eq j u
    exact hj (F.band_disjoint j F.μ (s, 0) (F.s₀, 0) (by simp) (by simp) (hs.symm.trans hu))
  have hloc : ∀ᶠ y in 𝓝 p, y ∈ C → y ∈ range (F.core F.μ) := by
    filter_upwards [((hcl F.isCurveFamily_lower).union (hcl (F.isCurveFamily_winding a b))
        |>.union ((Set.toFinite _).isClosed_biUnion fun j _ =>
          F.isCurveFamily_core.isClosed_range j)).isOpen_compl.mem_nhds
        (fun h => h.elim (fun h => h.elim (F.notMem_lower (by simp))
          (F.notMem_winding a b (by norm_num))) hoth)] with y hy hyC
    rcases hsub hyC with (h | h) | h
    · exact absurd (Or.inl (Or.inl h)) hy
    · exact absurd (Or.inl (Or.inr h)) hy
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      rcases eq_or_ne j F.μ with rfl | hne
      · exact hj
      · exact absurd (Or.inr (mem_iUnion₂.2 ⟨j, hne, hj⟩)) hy
  exact sub_eq_of_hasJump_core_segment hC hg hn hloc fun t ht h0 h =>
    (hsub h).elim (fun h => h.elim (F.notMem_lower (ht.trans_lt (by norm_num)))
      (F.notMem_winding a b ht)) (F.notMem_core (ht.trans_lt (by norm_num)) h0)

/-- A function on the regions of the winding family and the cores does not jump across the
winding curve at the height of a basepoint. -/
theorem eq_zero_of_hasJump_winding (a b : ℕ) {g : S → ℤ}
    (hg : ∀ u ∈ (circleSet (F.winding a b) ∪ circleSet F.core)ᶜ,
      ∀ v ∈ connectedComponentIn (circleSet (F.winding a b) ∪ circleSet F.core)ᶜ u, g v = g u)
    {n : ℤ} (hn : HasJump g (F.winding a b F.μ) (1 / 4) n) : n = 0 := by
  set s : ℝ := F.s₀ + windingShift (1 / 2) (1 / 4) a b (1 / 4)
  set p : S := F.band F.μ (s, 1 / 4)
  have hpt : F.winding a b F.μ (Circle.exp (1 / 4)) = p := by
    rw [winding_self, F.isRadius.windingCurve_exp (F.isBand _) a b (θ := 1 / 4) (by norm_num)]
  have hcore : ∀ r, F.band F.μ (r, 1 / 4) ∉ circleSet F.core := by
    intro r h
    obtain ⟨j, u, hu⟩ := mem_iUnion.1 h
    obtain ⟨q, -, hq⟩ := F.exists_core_eq j u
    rw [hq] at hu
    obtain rfl := F.band_disjoint j F.μ (q, 0) (r, 1 / 4) (by simp) (by norm_num) hu
    have := ((F.isBand F.μ).injective (q, 0) (r, 1 / 4) (by simp) (by norm_num) hu).1
    norm_num at this
  have hwind : ∀ r, F.band F.μ (r, 1 / 4) ∈ circleSet (F.winding a b) →
      F.band F.μ (r, 1 / 4) ∈ range (F.winding a b F.μ) ∧ ∃ k : ℤ, s - r = k * (2 * π) := by
    intro r h
    obtain ⟨j, u, hu⟩ := mem_iUnion.1 h
    have hu' := hu
    rcases F.winding_cases a b j u with ⟨hj, q, -, hq⟩ | ⟨hj, θ, hθ, -, hq⟩ | ⟨hj, hne, hq⟩ <;>
      rw [hq] at hu
    · exact absurd (F.band_disjoint j F.μ _ _
        ((translateHeight_spec.2.2 q).trans_lt (by norm_num)) (by norm_num) hu) hj
    · obtain ⟨h2, k, hk⟩ :=
        (F.isBand F.μ).injective (_, θ) (r, 1 / 4) (hθ.trans (by norm_num)) (by norm_num) hu
      obtain rfl : θ = 1 / 4 := h2
      exact ⟨⟨u, by subst hj; exact hu'⟩, k, hk⟩
    · exact absurd (F.eq_of_long_eq (p := (r, 1 / 4)) (by norm_num) hu).1 (hne _ (by norm_num))
  have hloc : ∀ᶠ y in 𝓝 (F.winding a b F.μ (Circle.exp (1 / 4))),
      y ∈ circleSet (F.winding a b) ∪ circleSet F.core → y ∈ range (F.winding a b F.μ) := by
    obtain ⟨V, hV, hpV, hVc⟩ :=
      exists_isOpen_arc (F.isCurveFamily_winding a b) F.μ (1 / 4) (A := univ) univ_mem
    filter_upwards [hV.mem_nhds hpV, (DomainBoundary.isClosed_curves
      F.isCurveFamily_core).isOpen_compl.mem_nhds (hpt ▸ hcore s)] with y hyV hyc hy
    obtain ⟨j, u, rfl⟩ := mem_iUnion.1 (hy.resolve_right hyc)
    exact (hVc j u hyV).1 ▸ mem_range_self u
  obtain ⟨e, -, hvel⟩ := F.isRadius.exists_velocity_windingCurve (F.isBand _) a b isMiddle
    (by norm_num) (θ := 1 / 4) (by norm_num)
  have hne : (conj (coordVelocity (F.winding a b F.μ) p (Circle.exp (1 / 4))) *
      Isotopy.bandDeriv (F.band F.μ) (s, 1 / 4) (1, 0)).im ≠ 0 := by
    have hv : coordVelocity (F.winding a b F.μ) p (Circle.exp (1 / 4)) =
        velocity (F.winding a b F.μ) (Circle.exp (1 / 4)) := by
      rw [← hpt]
      exact tangentCoordChange_self (mem_extChartAt_source _)
    rw [hv, winding_self, hvel]
    exact (F.isBand F.μ).im_conj_mul_ne_zero (by norm_num) (by norm_num)
  have hσ : HasDerivAt (fun t : ℝ => chartAt ℂ p (F.band F.μ (s + t, 1 / 4)))
      (Isotopy.bandDeriv (F.band F.μ) (s, 1 / 4) (1, 0)) 0 :=
    ((F.isBand F.μ).hasFDerivAt_bandDeriv (s, 1 / 4)).comp_hasDerivAt_of_eq (0 : ℝ)
      (((hasDerivAt_id (0 : ℝ)).const_add s).prodMk (hasDerivAt_const _ (1 / 4 : ℝ))) (by simp)
  obtain ⟨hpos, hneg⟩ := HS.sub_eq_of_crossing_path
    ((DomainBoundary.isClosed_curves (F.isCurveFamily_winding a b)).union
      (DomainBoundary.isClosed_curves F.isCurveFamily_core)) hg
    ((F.isCurveFamily_winding a b).injective F.μ) ((F.isCurveFamily_winding a b).contMDiff F.μ)
    ((F.isCurveFamily_winding a b).velocity_ne_zero F.μ) hn hloc
    (x₀ := p) (hpt ▸ mem_chart_source ℂ _) (τ := π) (σ := fun t => F.band F.μ (s + t, 1 / 4))
    Real.pi_pos ((F.isBand F.μ).contMDiff.continuous.comp (by fun_prop)).continuousOn
    (by rw [add_zero, hpt])
    (fun t ht h0 h => by
      obtain ⟨-, k, hk⟩ := hwind _ (h.resolve_right (hcore _))
      have hπ := Real.pi_pos
      have h1 : (k : ℝ) < 1 := by nlinarith [ht.1]
      have h2 : (-1 : ℝ) < k := by nlinarith [ht.2]
      have h1' : k < 1 := by exact_mod_cast h1
      have h2' : (-1 : ℤ) < k := by exact_mod_cast h2
      obtain rfl : k = 0 := by omega
      exact h0 (by simpa using hk)) hσ
  have hper : F.band F.μ (s + π, 1 / 4) = F.band F.μ (s + -π, 1 / 4) := by
    rw [← (F.isBand F.μ).periodic (s + -π) (1 / 4), show s + -π + 2 * π = s + π by ring]
  rcases lt_or_gt_of_ne hne with h | h
  · have := hneg h
    simp only [hper, sub_self] at this
    omega
  · have := hpos h
    simp only [hper, sub_self] at this
    omega

omit [RiemannSurface S] in
/-- Outside the band the winding curve misses the cores. -/
theorem winding_notMem_core {θ₁ : ℝ} (hθ₁ : θ₁ ∈ Icc (1 / 2 : ℝ) (2 * π - 1 / 2)) :
    F.winding a b F.μ (Circle.exp θ₁) ∉ circleSet F.core := by
  intro h
  obtain ⟨j, v, hv⟩ := mem_iUnion.1 h
  obtain ⟨-, s, r, hs, -, h'⟩ := F.winding_core_cases a b hv.symm
  rcases h' with ⟨hj, -⟩ | ⟨-, rfl, -⟩
  · exact hj rfl
  · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hs
    have hπ := Real.pi_pos
    have h1 : (0 : ℝ) < m := by nlinarith [hθ₁.1]
    have h2 : (m : ℝ) < 1 := by nlinarith [hθ₁.2]
    have h1' : (0 : ℤ) < m := by exact_mod_cast h1
    have h2' : m < 1 := by exact_mod_cast h2
    omega

/-- There is an angle outside the band at which the winding curve is off the lower circles. -/
theorem exists_cutAngle (a b : ℕ) : ∃ θ₁ ∈ Ioo (1 / 2 : ℝ) (2 * π - 1 / 2),
    F.winding a b F.μ (Circle.exp θ₁) ∉ circleSet F.lower := by
  have hfin : {u | F.winding a b F.μ u ∈ circleSet F.lower}.Finite := by
    refine ((finite_iUnion fun i => finite_crossings F.isCurveFamily_lower
      (F.isCurveFamily_winding a b) (F.crosses_lower_winding a b) i F.μ).image Prod.snd).subset ?_
    intro u hu
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 hu
    exact ⟨(t, u), mem_iUnion.2 ⟨i, ht⟩, rfl⟩
  have hinf : (Circle.exp '' Ioo (1 : ℝ) 2).Infinite :=
    (Ioo_infinite one_lt_two).image ((Circle.exp_injOn_Icc (a := 1) (b := 2)
      (by linarith [Real.two_le_pi])).mono Ioo_subset_Icc_self)
  obtain ⟨z, ⟨θ, hθ, rfl⟩, hz⟩ := hinf.exists_notMem_finite hfin
  exact ⟨θ, ⟨by linarith [hθ.1], by linarith [hθ.2, Real.two_le_pi]⟩, hz⟩

/-- The angles on the winding curve of a tuple. -/
theorem exp_eq_of_mk_winding {σ : Fin d → Circle} {s : Fin d → ℝ}
    (h : SymmetricProductSpace.mk (fun j => F.winding a b j (Circle.exp (s j))) =
      SymmetricProductSpace.mk fun j => F.winding a b j (σ j)) (j : Fin d) :
    Circle.exp (s j) = σ j :=
  congrFun ((isClosedEmbedding_mk_curves (F.isCurveFamily_winding a b)).injective
    (a₁ := fun j => Circle.exp (s j)) (a₂ := σ) h) j

variable [Nonempty S] {x y : SymmetricProductSpace S d}

/-- **Discs of the knot's diagram.** -/
theorem sub_eq_of_core_disc (hW : IsWindingData (F.band F.μ) F.lower F.core F.longFamily
    (F.level F.μ) F.μ F.s₀ (fun _ => id) F.map Hb H)
    (hx : x ∈ torus (range ∘ F.lower) ∩ torus (range ∘ F.core))
    (hy : y ∈ torus (range ∘ F.lower) ∩ torus (range ∘ F.core))
    {ψ : WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ F.core)) x y} {g : S → ℤ}
    (hg : IsDomain (range ∘ F.lower) (range ∘ F.core) ψ g) :
    g F.zPoint - g F.wPoint = F.coreGrading Hb x - F.coreGrading Hb y := by
  obtain ⟨M, hM⟩ := exists_bandLifts hW
  obtain ⟨-, -, s, t, -, -, -, -, -, hjb⟩ :=
    exists_boundary_jumps F.isCurveFamily_lower F.isCurveFamily_core hg
  have hoff : ∀ l, F.core F.μ (Circle.exp F.s₀) ∉ range (F.lower l) := fun l h => by
    rw [F.core_exp] at h
    exact F.notMem_lower (by simp) (mem_iUnion.2 ⟨l, h⟩)
  have hn := hjb F.μ F.s₀ hoff
  have hj := sub_eq_of_hasJump_core 0 0
    ((DomainBoundary.isClosed_curves F.isCurveFamily_lower).union
      (DomainBoundary.isClosed_curves F.isCurveFamily_core))
    (fun u hu v hv => hg.eq_of_mem_connectedComponentIn F.isCurveFamily_lower.isClosed_range
      F.isCurveFamily_core.isClosed_range hu hv)
    (union_subset (subset_union_left.trans subset_union_left) subset_union_right) hn
  have key := disc_label_identity F.isCurveFamily_lower F.isCurveFamily_core hg F.map
    (Ha := fun _ => 0) (Hb := fun j s => M j (s, 0))
    (fun j => isCircleLift_zero (F.map_lower j)) hM.isLift
    (na := 0) (nb := F.coreDegree) (fun _ _ => by simp) (fun j s => hM.add_two_pi j s 0)
    0 (fun _ => F.s₀) 0 (fun j => crossCount F.s₀ (s j) (t j))
    (fun _ h => absurd rfl h)
    (fun j hj' l => by
      rcases eq_or_ne j F.μ with rfl | hne
      · exact hoff l
      · exact absurd (if_neg hne) hj')
    (fun _ h => absurd rfl h)
    (fun j hj' => by
      rcases eq_or_ne j F.μ with rfl | hne
      · exact hn
      · exact absurd (if_neg hne) hj')
  have hzero : ∀ z, pointSum F.lower (fun k => cutLift 0 ((0 : Fin d → ℤ) k)
      ((0 : Fin d → ℝ) k)) z = 0 := fun z => by
    simp only [pointSum, cutLift]
    split <;> simp
  change _ + (F.coreSum M x - F.coreSum M y) + _ = 0 at key
  rw [coreSum_eq hM hx, coreSum_eq hM hy, hzero, hzero] at key
  simp only [coreDegree, Pi.zero_apply, zero_mul, ite_mul, one_mul, Int.cast_zero, zero_add,
    sub_self, Int.cast_ite, Finset.sum_ite_eq', Finset.mem_univ, if_true, Int.cast_sub,
    Int.cast_one] at key
  have hR : ((crossCount F.s₀ (s F.μ) (t F.μ) : ℤ) : ℝ) =
      ((F.coreGrading Hb x - F.coreGrading Hb y : ℤ) : ℝ) := by
    push_cast
    exact mul_right_cancel₀ Real.two_pi_pos.ne' (by linarith)
  rw [hj]
  exact_mod_cast hR

/-- **Discs of the surgered diagram** have one value at the two basepoints. -/
theorem eq_of_winding_disc
    {ψ : WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ F.winding a b)) x y} {g : S → ℤ}
    (hg : IsDomain (range ∘ F.lower) (range ∘ F.winding a b) ψ g) :
    g F.zPoint = g F.wPoint := by
  have h := F.mem_connectedComponentIn_zPoint a b
  refine (hg.eq_of_mem_connectedComponentIn F.isCurveFamily_lower.isClosed_range
    (F.isCurveFamily_winding a b).isClosed_range ?_ h).symm
  exact connectedComponentIn_nonempty_iff.1 ⟨_, h⟩

/-- **The label of discs of the surgered diagram.**  Between generators in the band `k - a` less
the turns changes by the slope times the jump outside the band. -/
theorem winding_disc_identity (hW : IsWindingData (F.band F.μ) F.lower F.core F.longFamily
    (F.level F.μ) F.μ F.s₀ (fun _ => id) F.map Hb H)
    {σ σ' : Fin d → Circle} (hσ : IsCrossingTuple (range ∘ F.lower) F.core σ)
    (hσ' : IsCrossingTuple (range ∘ F.lower) F.core σ') {k k' : ℕ} (hk : k ≤ a + b)
    (hk' : k' ≤ a + b)
    (hx : x = SymmetricProductSpace.mk fun j => F.winding a b j
      (windingTuple (fun _ => id) F.μ (1 / 2) (1 / 4) a b F.s₀ σ k j))
    (hy : y = SymmetricProductSpace.mk fun j => F.winding a b j
      (windingTuple (fun _ => id) F.μ (1 / 2) (1 / 4) a b F.s₀ σ' k' j))
    {ψ : WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ F.winding a b)) x y} {g : S → ℤ}
    (hg : IsDomain (range ∘ F.lower) (range ∘ F.winding a b) ψ g) :
    ∃ j : ℤ, (∀ θ₁ ∈ Icc (1 / 2 : ℝ) (2 * π - 1 / 2),
        F.winding a b F.μ (Circle.exp θ₁) ∉ circleSet F.lower →
          HasJump g (F.winding a b F.μ) θ₁ j) ∧
      ((k' : ℤ) - baseTurns F.s₀ F.μ Hb σ') - ((k : ℤ) - baseTurns F.s₀ F.μ Hb σ) =
        ((a : ℤ) + b + 1) * j := by
  obtain ⟨M, hM⟩ := exists_bandLifts hW
  obtain ⟨Hw, hHw⟩ := exists_windingLifts hW hM a b
  obtain ⟨-, -, s, t, -, -, hs, ht, -, hjb⟩ :=
    exists_boundary_jumps F.isCurveFamily_lower (F.isCurveFamily_winding a b) hg
  have hband : ∀ {τ : Fin d → Circle} {l : ℕ}, IsCrossingTuple (range ∘ F.lower) F.core τ →
      l ≤ a + b → |bandAngle (1 / 2) (1 / 4) a b F.s₀ (coreLevel F.s₀ (τ F.μ) - 2 * π * l)| <
        1 / 2 := fun hτ hl => by
    obtain ⟨e, he⟩ := hτ
    exact abs_lt.2 (isMiddle.bandAngle_spec (level_mem_Ioo (hW.coreLevel_mem_Ioo (he F.μ)) hl)).1
  have h1 := exp_eq_of_mk_winding (hs.trans hy) F.μ
  have h2 := exp_eq_of_mk_winding (ht.trans hx) F.μ
  rw [windingTuple, update_self] at h1 h2
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h2
  have hc : ∀ θ₁ ∈ Icc (1 / 2 : ℝ) (2 * π - 1 / 2), crossCount θ₁ (s F.μ) (t F.μ) = n - m :=
    fun θ₁ hθ₁ => by
      rw [crossCount, hm, hn, floor_band_sub_cut (hband hσ hk) hθ₁,
        floor_band_sub_cut (hband hσ' hk') hθ₁]
      ring
  have hjump : ∀ θ₁ ∈ Icc (1 / 2 : ℝ) (2 * π - 1 / 2),
      F.winding a b F.μ (Circle.exp θ₁) ∉ circleSet F.lower →
        HasJump g (F.winding a b F.μ) θ₁ (n - m) := fun θ₁ hθ₁ hoff =>
    hc θ₁ hθ₁ ▸ hjb F.μ θ₁ fun l h => hoff (mem_iUnion.2 ⟨l, h⟩)
  refine ⟨n - m, hjump, ?_⟩
  obtain ⟨θ₁, hθ₁', hoff⟩ := exists_cutAngle (F := F) a b
  have hθ₁ := Ioo_subset_Icc_self hθ₁'
  have key := disc_label_identity F.isCurveFamily_lower (F.isCurveFamily_winding a b) hg F.map
    (Ha := fun _ => 0) (Hb := Hw) (fun j => isCircleLift_zero (F.map_lower j)) hHw.isLift
    (na := 0) (nb := F.windingDegree a b) (fun _ _ => by simp) hHw.add_two_pi
    0 (fun _ => θ₁) 0 (fun _ => n - m) (fun _ h => absurd rfl h)
    (fun j hj' l => by
      rcases eq_or_ne j F.μ with rfl | hne
      · exact fun h => hoff (mem_iUnion.2 ⟨l, h⟩)
      · exact absurd (if_neg hne) hj')
    (fun _ h => absurd rfl h)
    (fun j hj' => by
      rcases eq_or_ne j F.μ with rfl | hne
      · exact hjump θ₁ hθ₁ hoff
      · exact absurd (if_neg hne) hj')
  have hzero : ∀ z, pointSum F.lower (fun k => cutLift 0 ((0 : Fin d → ℤ) k)
      ((0 : Fin d → ℝ) k)) z = 0 := fun z => by
    simp only [pointSum, cutLift]
    split <;> simp
  change _ + (F.windingSum a b Hw θ₁ x - F.windingSum a b Hw θ₁ y) + _ = 0 at key
  rw [hx, hy, windingSum_eq hM hHw hθ₁ hσ hk, windingSum_eq hM hHw hθ₁ hσ' hk', hzero,
    hzero] at key
  simp only [windingDegree, Pi.zero_apply, zero_mul, ite_mul, Int.cast_zero, zero_add, sub_self,
    Int.cast_ite, Finset.sum_ite_eq', Finset.mem_univ, if_true] at key
  have hR : ((((k' : ℤ) - baseTurns F.s₀ F.μ Hb σ') - ((k : ℤ) - baseTurns F.s₀ F.μ Hb σ) : ℤ) : ℝ) =
      ((((a : ℤ) + b + 1) * (n - m) : ℤ) : ℝ) := by
    push_cast at key ⊢
    exact mul_right_cancel₀ Real.two_pi_pos.ne' (by linarith)
  exact_mod_cast hR

/-- **Discs of the winding family and the cores** have one value at the two basepoints and do
not jump across the winding curve outside the band. -/
theorem eq_of_translate_disc (hW : IsWindingData (F.band F.μ) F.lower F.core F.longFamily
    (F.level F.μ) F.μ F.s₀ (fun _ => id) F.map Hb H)
    (hx : x ∈ torus (range ∘ F.winding a b) ∩ torus (range ∘ F.core))
    (hy : y ∈ torus (range ∘ F.winding a b) ∩ torus (range ∘ F.core))
    {ψ : WhitneyClass (torus (range ∘ F.winding a b)) (torus (range ∘ F.core)) x y} {g : S → ℤ}
    (hg : IsDomain (range ∘ F.winding a b) (range ∘ F.core) ψ g) :
    g F.zPoint = g F.wPoint ∧ ∀ θ₁ ∈ Icc (1 / 2 : ℝ) (2 * π - 1 / 2),
      HasJump g (F.winding a b F.μ) θ₁ 0 := by
  obtain ⟨M, hM⟩ := exists_bandLifts hW
  obtain ⟨Hw, hHw⟩ := exists_windingLifts hW hM a b
  obtain ⟨s, t, s', t', hs, ht, -, -, hja, hjb⟩ :=
    exists_boundary_jumps (F.isCurveFamily_winding a b) F.isCurveFamily_core hg
  have hzero : ∀ {z : SymmetricProductSpace S d} {r : Fin d → ℝ},
      z ∈ torus (range ∘ F.winding a b) ∩ torus (range ∘ F.core) →
      SymmetricProductSpace.mk (fun j => F.winding a b j (Circle.exp (r j))) = z →
        ∃ m : ℤ, r F.μ = 0 + m * (2 * π) := by
    rintro z r hz rfl
    obtain ⟨e, he⟩ := mk_mem_torus_iff.1 hz.2
    obtain ⟨v, hv⟩ := he F.μ
    obtain ⟨-, q, r', hq, -, h⟩ := F.winding_core_cases a b hv.symm
    rcases h with ⟨h, -⟩ | ⟨-, rfl, -⟩
    · exact absurd rfl h
    · exact Circle.exp_eq_exp.1 hq
  obtain ⟨m, hm⟩ := hzero hx hs
  obtain ⟨n, hn⟩ := hzero hy ht
  have hc : ∀ θ, crossCount θ (s F.μ) (t F.μ) = n - m := fun θ => by
    rw [hm, hn]
    exact crossCount_int_mul θ 0 m n
  have hconst : ∀ u ∈ (circleSet (F.winding a b) ∪ circleSet F.core)ᶜ,
      ∀ v ∈ connectedComponentIn (circleSet (F.winding a b) ∪ circleSet F.core)ᶜ u, g v = g u :=
    fun u hu v hv => hg.eq_of_mem_connectedComponentIn (F.isCurveFamily_winding a b).isClosed_range
      F.isCurveFamily_core.isClosed_range hu hv
  have hq : ∀ j, F.winding a b F.μ (Circle.exp (1 / 4)) ∉ range (F.core j) := by
    rintro j ⟨v, hv⟩
    obtain ⟨-, q, r, hq, -, h⟩ := F.winding_core_cases a b hv.symm
    rcases h with ⟨h, -⟩ | ⟨-, rfl, -⟩
    · exact h rfl
    · obtain ⟨l, hl⟩ := Circle.exp_eq_exp.1 hq
      have hπ := Real.pi_gt_three
      have h1 : (0 : ℝ) < l := by nlinarith
      have h2 : (l : ℝ) < 1 := by nlinarith
      have h1' : (0 : ℤ) < l := by exact_mod_cast h1
      have h2' : l < 1 := by exact_mod_cast h2
      omega
  have hnm : n - m = 0 := eq_zero_of_hasJump_winding a b hconst (hc (1 / 4) ▸ hja F.μ _ hq)
  have hjump : ∀ θ₁ ∈ Icc (1 / 2 : ℝ) (2 * π - 1 / 2), HasJump g (F.winding a b F.μ) θ₁ 0 :=
    fun θ₁ hθ₁ => hnm ▸ hc θ₁ ▸
      hja F.μ θ₁ fun l h => winding_notMem_core hθ₁ (mem_iUnion.2 ⟨l, h⟩)
  refine ⟨?_, hjump⟩
  have hoff : ∀ l, F.core F.μ (Circle.exp F.s₀) ∉ range (F.winding a b l) := fun l h => by
    rw [F.core_exp] at h
    exact F.notMem_winding a b (by norm_num) (mem_iUnion.2 ⟨l, h⟩)
  have hj := hjb F.μ F.s₀ hoff
  have hzw := sub_eq_of_hasJump_core a b
    ((DomainBoundary.isClosed_curves (F.isCurveFamily_winding a b)).union
      (DomainBoundary.isClosed_curves F.isCurveFamily_core)) hconst
    (union_subset (subset_union_right.trans subset_union_left) subset_union_right) hj
  obtain ⟨θ₁, hθ₁', -⟩ := exists_cutAngle (F := F) a b
  have hθ₁ := Ioo_subset_Icc_self hθ₁'
  have key := disc_label_identity (F.isCurveFamily_winding a b) F.isCurveFamily_core hg F.map
    (Ha := Hw) (Hb := fun j s => M j (s, 0)) hHw.isLift hM.isLift
    (na := F.windingDegree a b) (nb := F.coreDegree) hHw.add_two_pi
    (fun j s => hM.add_two_pi j s 0)
    (fun _ => θ₁) (fun _ => F.s₀) 0 (fun _ => crossCount F.s₀ (s' F.μ) (t' F.μ))
    (fun j hj' l => by
      rcases eq_or_ne j F.μ with rfl | hne
      · exact fun h => winding_notMem_core hθ₁ (mem_iUnion.2 ⟨l, h⟩)
      · exact absurd (if_neg hne) hj')
    (fun j hj' l => by
      rcases eq_or_ne j F.μ with rfl | hne
      · exact hoff l
      · exact absurd (if_neg hne) hj')
    (fun j hj' => by
      rcases eq_or_ne j F.μ with rfl | hne
      · exact hjump θ₁ hθ₁
      · exact absurd (if_neg hne) hj')
    (fun j hj' => by
      rcases eq_or_ne j F.μ with rfl | hne
      · exact hj
      · exact absurd (if_neg hne) hj')
  change F.windingSum a b Hw θ₁ y - F.windingSum a b Hw θ₁ x +
    (F.coreSum M x - F.coreSum M y) + _ = 0 at key
  have h1 := coreSum_sub_windingSum hM hHw hθ₁ hx
  have h2 := coreSum_sub_windingSum hM hHw hθ₁ hy
  simp only [coreDegree, Pi.zero_apply, mul_zero, ite_mul, one_mul, zero_mul, Int.cast_zero,
    zero_add, Int.cast_ite, Finset.sum_ite_eq', Finset.mem_univ, if_true] at key
  have hR : ((crossCount F.s₀ (s' F.μ) (t' F.μ) : ℤ) : ℝ) = ((0 : ℤ) : ℝ) := by
    push_cast
    exact mul_right_cancel₀ Real.two_pi_pos.ne' (by linarith)
  have := Int.cast_injective hR
  omega

/-- **The triangle identity.**  A triangle from the generator with `k` full turns over `σ` and
the distinguished point to `v` has for some jump `j` across the winding curve outside the band
`n_z - n_w + (coreGrading v - (k - a - baseTurns σ))` equal to the slope times `j`. -/
theorem triangle_identity (hW : IsWindingData (F.band F.μ) F.lower F.core F.longFamily
    (F.level F.μ) F.μ F.s₀ (fun _ => id) F.map Hb H)
    {σ : Fin d → Circle} (hσ : IsCrossingTuple (range ∘ F.lower) F.core σ) {k : ℕ}
    (hk : k ≤ a + b) {v : SymmetricProductSpace S d}
    (hv : v ∈ torus (range ∘ F.lower) ∩ torus (range ∘ F.core))
    (hx : x = SymmetricProductSpace.mk fun j => F.winding a b j
      (windingTuple (fun _ => id) F.μ (1 / 2) (1 / 4) a b F.s₀ σ k j))
    {ψ : TriangleClass (torus (range ∘ F.lower)) (torus (range ∘ F.winding a b))
      (torus (range ∘ F.core)) x (F.theta a b) v}
    {g : S → ℤ} (hg : HS.IsTriangleMultiplicities F.lower (F.winding a b) F.core ψ g) :
    ∃ j : ℤ, (∀ θ₁ ∈ Icc (1 / 2 : ℝ) (2 * π - 1 / 2),
        F.winding a b F.μ (Circle.exp θ₁) ∉ circleSet F.lower →
          HasJump g (F.winding a b F.μ) θ₁ j) ∧
      g F.zPoint - g F.wPoint +
          (F.coreGrading Hb v - ((k : ℤ) - a - baseTurns F.s₀ F.μ Hb σ)) =
        ((a : ℤ) + b + 1) * j := by
  induction ψ using Quot.ind with
  | mk u =>
  obtain ⟨u, hu⟩ := u
  have hwind := hg.hasWindingAt
  have hl := F.isCurveFamily_lower
  have hγ := F.isCurveFamily_winding a b
  have hβ := F.isCurveFamily_core
  obtain ⟨M, hM⟩ := exists_bandLifts hW
  obtain ⟨Hw, hHw⟩ := exists_windingLifts hW hM a b
  obtain ⟨f, hf, hfd⟩ := HS.exists_isTriangleDomain hl hγ hβ hu
  have hfg : ∀ w, w ∉ circleSet F.lower → w ∉ circleSet (F.winding a b) →
      w ∉ circleSet F.core → g w = f w := fun w h1 h2 h3 =>
    (hwind w (fun i h => h1 (mem_iUnion.2 ⟨i, h⟩)) (fun i h => h2 (mem_iUnion.2 ⟨i, h⟩))
      (fun i h => h3 (mem_iUnion.2 ⟨i, h⟩))).unique
      (hf w h1 h2 h3)
  have hmid : ∀ t : ℝ, |t| ≤ 1 / 4 → t ≠ 0 →
      g (F.band F.μ (F.s₀, t)) = f (F.band F.μ (F.s₀, t)) := fun t ht h0 =>
    hfg _ (F.notMem_lower (ht.trans_lt (by norm_num))) (F.notMem_winding a b ht)
      (F.notMem_core (ht.trans_lt (by norm_num)) h0)
  obtain ⟨V, hV⟩ := exists_isBoundaryLift hγ fun r hr => HS.mem_torus_second hu hr
  obtain ⟨hvert, -⟩ := Polygon.isPolygonMap_of_isWhitneyTriangle (q := SymmetricProductSpace.mk)
    (a := F.lower) (b := F.winding a b) (c := F.core) hu
  have hπ := Real.pi_pos
  have e1 : SymmetricProductSpace.mk (fun j => F.winding a b j (Circle.exp (V j π))) =
      SymmetricProductSpace.mk fun j => F.winding a b j (Circle.exp (F.thetaAngle j)) :=
    (hV.2 π ⟨le_rfl, by linarith⟩).trans (hvert 2 (by omega))
  have e2 : SymmetricProductSpace.mk (fun j => F.winding a b j (Circle.exp (V j (3 * π / 2)))) = x :=
    (hV.2 _ ⟨by linarith, le_rfl⟩).trans (hvert 3 le_rfl)
  have h1 := exp_eq_of_mk_winding e1 F.μ
  have h2 := exp_eq_of_mk_winding (e2.trans hx) F.μ
  rw [windingTuple, update_self] at h2
  rw [thetaAngle, if_pos rfl] at h1
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h2
  obtain ⟨e, he⟩ := hσ
  have hθk := abs_lt.2 (isMiddle.bandAngle_spec
    (level_mem_Ioo (a := a) (b := b) (hW.coreLevel_mem_Ioo (he F.μ)) hk)).1
  have hc : ∀ θ₁ ∈ Icc (1 / 2 : ℝ) (2 * π - 1 / 2),
      crossCount θ₁ (V F.μ π) (V F.μ (3 * π / 2)) = n - m := fun θ₁ hθ₁ => by
    rw [crossCount, hm, hn, floor_band_sub_cut hθk hθ₁,
      floor_band_sub_cut (by norm_num) hθ₁]
    ring
  have hjump : ∀ {φ : S → ℤ}, (∀ w, (∀ i, w ∉ range (F.lower i)) →
      (∀ i, w ∉ range (F.winding a b i)) → (∀ i, w ∉ range (F.core i)) →
        HasWindingAt w u (φ w)) → ∀ θ₁ ∈ Icc (1 / 2 : ℝ) (2 * π - 1 / 2),
      F.winding a b F.μ (Circle.exp θ₁) ∉ circleSet F.lower →
        HasJump φ (F.winding a b F.μ) θ₁ (n - m) := fun hφ θ₁ hθ₁ hoff =>
    hc θ₁ hθ₁ ▸ HS.hasJump_second hl hγ hβ hu hV hφ (fun l h => hoff (mem_iUnion.2 ⟨l, h⟩))
      fun l h => winding_notMem_core hθ₁ (mem_iUnion.2 ⟨l, h⟩)
  refine ⟨n - m, hjump hwind, ?_⟩
  obtain ⟨θ₁, hθ₁', hoff⟩ := exists_cutAngle (F := F) a b
  have hθ₁ := Ioo_subset_Icc_self hθ₁'
  have hcore : F.core F.μ (Circle.exp F.s₀) ∉ circleSet F.lower ∪ circleSet (F.winding a b) := by
    rw [F.core_exp]
    exact fun h => h.elim (F.notMem_lower (by simp)) (F.notMem_winding a b (by norm_num))
  obtain ⟨r, r', -, -, hr⟩ := hfd.third
  have hj := hr F.μ F.s₀ hcore
  have hset : (univ \ (circleSet F.lower ∪ circleSet (F.winding a b))) \ circleSet F.core =
      (circleSet F.lower ∪ circleSet (F.winding a b) ∪ circleSet F.core)ᶜ := by
    rw [sdiff_sdiff, compl_eq_univ_sdiff]
  have hzw := sub_eq_of_hasJump_core a b
    (((DomainBoundary.isClosed_curves hl).union (DomainBoundary.isClosed_curves hγ)).union
      (DomainBoundary.isClosed_curves hβ))
    (fun p hp q hq => hfd.const p (hset ▸ hp) q (hset ▸ hq)) subset_rfl hj
  have key := triangle_label_identity hl hγ hβ hu hf F.map_lower hHw.isLift hM.isLift
    hHw.add_two_pi (fun j s => hM.add_two_pi j s 0) (fun _ => θ₁) (fun _ => F.s₀)
    (fun _ => n - m) (fun _ => crossCount F.s₀ (r F.μ) (r' F.μ))
    (fun j hj' l => by
      rcases eq_or_ne j F.μ with rfl | hne
      · exact ⟨fun h => hoff (mem_iUnion.2 ⟨l, h⟩),
          fun h => winding_notMem_core hθ₁ (mem_iUnion.2 ⟨l, h⟩)⟩
      · exact absurd (if_neg hne) hj')
    (fun j hj' l => by
      rcases eq_or_ne j F.μ with rfl | hne
      · exact ⟨fun h => hcore (Or.inl (mem_iUnion.2 ⟨l, h⟩)),
          fun h => hcore (Or.inr (mem_iUnion.2 ⟨l, h⟩))⟩
      · exact absurd (if_neg hne) hj')
    (fun j hj' => by
      rcases eq_or_ne j F.μ with rfl | hne
      · exact hjump (fun w h1 h2 h3 => hf w (by simpa [circleSet] using h1)
          (by simpa [circleSet] using h2) (by simpa [circleSet] using h3)) θ₁ hθ₁ hoff
      · exact absurd (if_neg hne) hj')
    (fun j hj' => by
      rcases eq_or_ne j F.μ with rfl | hne
      · exact hj
      · exact absurd (if_neg hne) hj')
  change F.coreSum M (F.theta a b) - F.coreSum M v +
    (F.windingSum a b Hw θ₁ x - F.windingSum a b Hw θ₁ (F.theta a b)) + _ = 0 at key
  have hθd := coreSum_sub_windingSum hM hHw hθ₁ (F.theta_mem a b)
  rw [hx, windingSum_eq hM hHw hθ₁ ⟨e, he⟩ hk, coreSum_eq hM hv] at key
  simp only [coreDegree, windingDegree, ite_mul, one_mul, zero_mul, Int.cast_ite, Int.cast_zero,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, add_mul] at key
  rw [zPoint, wPoint, hmid (1 / 4) (by norm_num) (by norm_num),
    hmid (-(1 / 4)) (by norm_num) (by norm_num)]
  have hR : ((f (F.band F.μ (F.s₀, 1 / 4)) - f (F.band F.μ (F.s₀, -(1 / 4))) +
      (F.coreGrading Hb v - ((k : ℤ) - a - baseTurns F.s₀ F.μ Hb σ)) : ℤ) : ℝ) =
      ((((a : ℤ) + b + 1) * (n - m) : ℤ) : ℝ) := by
    rw [show f (F.band F.μ (F.s₀, 1 / 4)) - f (F.band F.μ (F.s₀, -(1 / 4))) = _ from hzw]
    push_cast at key hθd ⊢
    exact mul_right_cancel₀ Real.two_pi_pos.ne' (by linarith)
  exact_mod_cast hR

/-- **The classes of the middle.**  A triangle does not jump across the winding curve outside the
band exactly when the difference of its multiplicities at the basepoints is `t - coreGrading v`,
`t = k - a - baseTurns σ`. -/
theorem triangleClass_level_iff (hW : IsWindingData (F.band F.μ) F.lower F.core F.longFamily
    (F.level F.μ) F.μ F.s₀ (fun _ => id) F.map Hb H)
    {σ : Fin d → Circle} (hσ : IsCrossingTuple (range ∘ F.lower) F.core σ) {k : ℕ}
    (hk : k ≤ a + b) {v : SymmetricProductSpace S d}
    (hv : v ∈ torus (range ∘ F.lower) ∩ torus (range ∘ F.core))
    (hx : x = SymmetricProductSpace.mk fun j => F.winding a b j
      (windingTuple (fun _ => id) F.μ (1 / 2) (1 / 4) a b F.s₀ σ k j))
    {ψ : TriangleClass (torus (range ∘ F.lower)) (torus (range ∘ F.winding a b))
      (torus (range ∘ F.core)) x (F.theta a b) v}
    {g : S → ℤ} (hg : HS.IsTriangleMultiplicities F.lower (F.winding a b) F.core ψ g) {θ₁ : ℝ}
    (hθ₁ : θ₁ ∈ Icc (1 / 2 : ℝ) (2 * π - 1 / 2))
    (hoff : F.winding a b F.μ (Circle.exp θ₁) ∉ circleSet F.lower) :
    HasJump g (F.winding a b F.μ) θ₁ 0 ↔
      g F.zPoint - g F.wPoint =
        (k : ℤ) - a - baseTurns F.s₀ F.μ Hb σ - F.coreGrading Hb v := by
  obtain ⟨j, hj, he⟩ := triangle_identity hW hσ hk hv hx hg
  constructor
  · intro h
    rw [(hj θ₁ hθ₁ hoff).unique h, mul_zero] at he
    omega
  · intro h
    rw [h] at he
    have hp : ((a : ℤ) + b + 1) * j = 0 := by omega
    exact (mul_eq_zero.1 hp).resolve_left (by omega) ▸ hj θ₁ hθ₁ hoff

end WindingFrame

end FloerAnalysis.Surgery
