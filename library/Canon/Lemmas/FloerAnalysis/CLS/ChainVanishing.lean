/-
Additive invariants of paths vanish on the boundary of a function of compact support.
-/
import Canon.Lemmas.FloerAnalysis.CLS.CirclePosition
import Canon.Lemmas.FloerAnalysis.CLS.PathPotential
import Canon.Lemmas.FloerAnalysis.CLS.VertexBalance

/-!
# Boundaries are invisible to additive invariants of paths

Finitely many simple regular closed curves on a surface meet in finitely many points, and a
function is locally constant off them and jumps across them by the passages of paths along them.
Over finitely many closed sets on each of which an additive invariant of paths has a potential,
and whose edges lie on the curves, the function splits into pieces.  For each piece the invariant
only sees the potential at the common points, weighted by jumps that balance there, so it takes
the value zero on the paths.

## Main results

* `FloerAnalysis.IsArrangement.sum_stepSum_eq_zero`: the vanishing for one piece.
* `FloerAnalysis.IsArrangement.sum_curvePath_eq_zero_of_cover`: the vanishing, over sets with
  potentials.
-/

noncomputable section

namespace FloerAnalysis

open Set Filter Topology Function HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold Real

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {ι : Type*}

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- Distinct angles of one turn give distinct points of a simple curve. -/
theorem injOn_angle {c : Circle → S} (hc : Injective c) :
    InjOn (fun θ : ℝ => c (Circle.exp θ)) (Ico 0 (2 * π)) := fun a ha b hb h => by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hc h)
  have h1 : (m : ℝ) < 1 := by nlinarith [ha.2, hb.1, Real.pi_pos]
  have h2 : (-1 : ℝ) < m := by nlinarith [ha.1, hb.2, Real.pi_pos]
  have h1' : m < 1 := by exact_mod_cast h1
  have h2' : -1 < m := by exact_mod_cast h2
  obtain rfl : m = 0 := by omega
  simpa using hm

variable {g : ι → Circle → S} (hg : IsArrangement g)

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- The points on two of the curves. -/
def crossPoints (g : ι → Circle → S) : Set S :=
  {p | ∃ i j, i ≠ j ∧ p ∈ range (g i) ∧ p ∈ range (g j)}

include hg in
/-- An arrangement of finitely many curves has finitely many common points. -/
theorem IsArrangement.finite_crossPoints [Finite ι] : (crossPoints g).Finite := by
  refine (finite_iUnion fun z : {z : ι × ι // z.1 ≠ z.2} =>
    hg.finite_inter z.2).subset ?_
  rintro p ⟨i, j, h, hi, hj⟩
  exact mem_iUnion.2 ⟨⟨(i, j), h⟩, hi, hj⟩

/-- The jump of `f` across `c` at an angle, zero where there is none. -/
def arcJump (f : S → ℤ) (c : Circle → S) (θ : ℝ) : ℤ :=
  open Classical in if h : ∃ n, HasJump f c θ n then h.choose else 0

/-- The jump is the one that there is. -/
theorem arcJump_eq {f : S → ℤ} {c : Circle → S} {θ : ℝ} {n : ℤ} (h : HasJump f c θ n) :
    arcJump f c θ = n := by
  rw [arcJump, dif_pos ⟨n, h⟩]
  exact (Exists.choose_spec (⟨n, h⟩ : ∃ n, HasJump f c θ n)).unique h

/-- The jump has period `2π`. -/
theorem arcJump_add_two_pi (f : S → ℤ) (c : Circle → S) (θ : ℝ) :
    arcJump f c (θ + 2 * π) = arcJump f c θ := by
  have h : HasJump f c (θ + 2 * π) = HasJump f c θ := by
    funext n
    simp only [HasJump, sidePoint, Circle.exp_add, Circle.exp_two_pi, mul_one]
  unfold arcJump
  congr! 3

variable [RiemannSurface S] [Fintype ι]

include hg in
/-- Near a point of one curve only, a function that is locally constant off the curves has one
jump, which is zero where the function vanishes. -/
theorem IsArrangement.exists_jump {f : S → ℤ}
    (hf : ∀ p ∉ ⋃ i, range (g i), ∀ᶠ z in 𝓝 p, f z = f p) (i : ι) {θ : ℝ}
    (hθ : g i (Circle.exp θ) ∉ crossPoints g) :
    ∃ n : ℤ, ((∀ᶠ y in 𝓝 (g i (Circle.exp θ)), y ∉ range (g i) → f y = 0) → n = 0) ∧
      (∀ᶠ a in 𝓝 θ, HasJump f (g i) a n) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), sidePoint (g i) θ ε ∉ ⋃ j, range (g j) ∧
        sidePoint (g i) θ (-ε) ∉ ⋃ j, range (g j) := by
  set x := g i (Circle.exp θ) with hx
  have hcl : IsClosed (⋃ j ∈ {j | j ≠ i}, range (g j)) :=
    (Set.toFinite _).isClosed_biUnion fun j _ => (isCompact_range (hg.continuous j)).isClosed
  have hout : x ∉ ⋃ j ∈ {j | j ≠ i}, range (g j) := fun h => by
    obtain ⟨j, hj, hm⟩ := mem_iUnion₂.1 h
    exact hθ ⟨j, i, hj, hm, mem_range_self _⟩
  have hoff : ∀ᶠ y in 𝓝 x, y ∉ range (g i) → y ∉ ⋃ j, range (g j) := by
    filter_upwards [hcl.isOpen_compl.eventually_mem hout] with y hy hyi h
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    by_cases hji : j = i
    · exact hyi (hji ▸ hj)
    · exact hy (mem_iUnion₂.2 ⟨j, hji, hj⟩)
  obtain ⟨n, hn0, hn⟩ := exists_eventually_hasJump (hg.injective i) (hg.contMDiff i)
    (hg.velocity_ne_zero i) (mem_chart_source ℂ x)
    (hoff.mono fun y hy hyi => hf y (hy hyi))
  refine ⟨n, hn0, hn.mono fun a h => h.1, ?_⟩
  obtain ⟨L, R, hLR⟩ := exists_sides (hg.injective i) (hg.contMDiff i) (hg.velocity_ne_zero i)
    (mem_chart_source ℂ x) (f := fun _ => (0 : ℤ))
    (Eventually.of_forall fun _ _ => Eventually.of_forall fun _ => rfl)
  obtain ⟨hs, hσ⟩ := hLR.self_of_nhds
  have h0 : sidePoint (g i) θ 0 = x := by
    simp only [sidePoint, Complex.ofReal_zero, zero_mul, add_zero]
    exact (chartAt ℂ x).left_inv (mem_chart_source ℂ x)
  have hcont : ContinuousAt (sidePoint (g i) θ) 0 := by
    rw [ContinuousAt, h0]
    exact tendsto_sidePoint _ _
  have hpos : 0 < ((starRingEnd ℂ) (coordVelocity (g i) x (Circle.exp θ)) *
      (Complex.I * coordVelocity (g i) x (Circle.exp θ))).im := by
    rw [mul_left_comm, ← Complex.normSq_eq_conj_mul_self, Complex.I_mul_im, Complex.ofReal_re]
    exact Complex.normSq_pos.2 (coordVelocity_ne_zero (hg.velocity_ne_zero i _) hs)
  have hneg : Tendsto (fun ε : ℝ => sidePoint (g i) θ (-ε)) (𝓝[>] 0) (𝓝 x) :=
    (tendsto_sidePoint _ _).comp
      ((continuous_neg.tendsto' 0 0 neg_zero).mono_left nhdsWithin_le_nhds)
  filter_upwards [hσ _ h0 hcont _ (hasDerivAt_chartAt_sidePoint hs) hpos,
    ((tendsto_sidePoint (g i) θ).mono_left nhdsWithin_le_nhds).eventually hoff,
    hneg.eventually hoff] with ε ⟨h1, h2, _, _⟩ h3 h4
  exact ⟨h3 h1, h4 h2⟩

include hg in
/-- At a point of one curve only the jump is `arcJump`, and it is constant nearby. -/
theorem IsArrangement.hasJump_arcJump {f : S → ℤ}
    (hf : ∀ p ∉ ⋃ i, range (g i), ∀ᶠ z in 𝓝 p, f z = f p) (i : ι) {θ : ℝ}
    (hθ : g i (Circle.exp θ) ∉ crossPoints g) :
    HasJump f (g i) θ (arcJump f (g i) θ) ∧
      ∀ᶠ a in 𝓝 θ, arcJump f (g i) a = arcJump f (g i) θ := by
  obtain ⟨n, -, hn, -⟩ := hg.exists_jump hf i hθ
  rw [arcJump_eq hn.self_of_nhds]
  exact ⟨hn.self_of_nhds, hn.mono fun a h => arcJump_eq h⟩

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Fintype ι] in
/-- The angles in one turn of the points `P` on a curve of an arrangement. -/
theorem exists_angles {c : Circle → S} (hc : Injective c) {P : Set S} (hP : P.Finite) :
    ∃ T : Finset ℝ, (∀ v, v ∈ T ↔ v ∈ Ico 0 (2 * π) ∧ c (Circle.exp v) ∈ P) ∧
      ∀ θ, IsFree T θ θ → c (Circle.exp θ) ∉ P := by
  have hfin : {v | v ∈ Ico 0 (2 * π) ∧ c (Circle.exp v) ∈ P}.Finite :=
    (hP.subset (image_subset_iff.2 fun v hv => hv.2 :
      (fun v : ℝ => c (Circle.exp v)) '' {v | v ∈ Ico 0 (2 * π) ∧ c (Circle.exp v) ∈ P} ⊆ P)
      ).of_finite_image ((injOn_angle hc).mono fun v hv => hv.1)
  refine ⟨hfin.toFinset, fun v => by simp, fun θ hθ h => ?_⟩
  have hexp : Circle.exp (toIcoMod Real.two_pi_pos 0 θ) = Circle.exp θ :=
    Circle.exp_eq_exp.2 ⟨-toIcoDiv Real.two_pi_pos 0 θ, by
      have := self_sub_toIcoDiv_zsmul Real.two_pi_pos 0 θ
      rw [zsmul_eq_mul] at this
      push_cast
      linarith⟩
  refine hθ (toIcoMod Real.two_pi_pos 0 θ) ?_ (toIcoDiv Real.two_pi_pos 0 θ) ?_
  · rw [Set.Finite.mem_toFinset]
    exact ⟨by simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 θ, by rwa [hexp]⟩
  · have := self_sub_toIcoDiv_zsmul Real.two_pi_pos 0 θ
    rw [zsmul_eq_mul] at this
    constructor <;> linarith

variable {G : Type*} [AddCommGroup G] {Θ : ∀ ⦃x y : S⦄, Path x y → G}

include hg in
/-- For a function supported in a closed set with a potential the step sums of its jumps add up
to zero. -/
theorem IsArrangement.sum_stepSum_eq_zero (hΘ : IsPathInvariant Θ) {f : S → ℤ}
    (hf : ∀ p ∉ ⋃ i, range (g i), ∀ᶠ z in 𝓝 p, f z = f p) {D : Set S} (hD : IsClosed D)
    (hsupp : ∀ p ∉ ⋃ i, range (g i), p ∉ D → f p = 0) {h : S → G}
    (hh : ∀ (x y : S) (γ : Path x y), (∀ t, γ t ∈ D) → Θ γ = h y - h x)
    {P : Finset S} (hP : crossPoints g ⊆ P) {T : ι → Finset ℝ}
    (hT : ∀ i v, v ∈ T i ↔ v ∈ Ico 0 (2 * π) ∧ g i (Circle.exp v) ∈ (P : Set S))
    (hfree : ∀ i θ, IsFree (T i) θ θ → g i (Circle.exp θ) ∉ (P : Set S))
    (h0 : ∀ i, 0 ∈ T i) {δ : ℝ} (hδ : ∀ i, IsSeparated (T i) δ) :
    ∑ i, stepSum (T i) δ (primitive (hg.continuous i) Θ)
      (Θ (curvePath (g i) (hg.continuous i) 0 (2 * π))) (arcJump f (g i)) = 0 := by
  classical
  have hoff : ∀ i θ, IsFree (T i) θ θ → g i (Circle.exp θ) ∉ crossPoints g :=
    fun i θ hθ hc => hfree i θ hθ (hP hc)
  have hconst : ∀ i a b, a ≤ b → IsFree (T i) a b → arcJump f (g i) a = arcJump f (g i) b :=
    fun i a b => eq_of_isFree fun x hx => (hg.hasJump_arcJump hf i (hoff i x hx)).2
  have hin : ∀ i θ, IsFree (T i) θ θ → arcJump f (g i) θ ≠ 0 → g i (Circle.exp θ) ∈ D := by
    intro i θ hθ hne
    by_contra hnD
    obtain ⟨n, hn0, hn, -⟩ := hg.exists_jump hf i (hoff i θ hθ)
    refine hne ((arcJump_eq hn.self_of_nhds).trans (hn0 ?_))
    have hcl : IsClosed (⋃ j ∈ {j | j ≠ i}, range (g j)) :=
      (Set.toFinite _).isClosed_biUnion fun j _ => (isCompact_range (hg.continuous j)).isClosed
    have hout : g i (Circle.exp θ) ∉ ⋃ j ∈ {j | j ≠ i}, range (g j) := fun h' => by
      obtain ⟨j, hj, hm⟩ := mem_iUnion₂.1 h'
      exact hoff i θ hθ ⟨j, i, hj, hm, mem_range_self _⟩
    filter_upwards [hD.isOpen_compl.eventually_mem hnD,
      hcl.isOpen_compl.eventually_mem hout] with y hyD hy hyi
    refine hsupp y (fun h' => ?_) hyD
    obtain ⟨j, hj⟩ := mem_iUnion.1 h'
    by_cases hji : j = i
    · exact hyi (hji ▸ hj)
    · exact hy (mem_iUnion₂.2 ⟨j, hji, hj⟩)
  have hseg : ∀ i a b, a ≤ b → (∀ θ ∈ Icc a b, g i (Circle.exp θ) ∈ D) →
      primitive (hg.continuous i) Θ a - h (g i (Circle.exp a)) =
        primitive (hg.continuous i) Θ b - h (g i (Circle.exp b)) := by
    intro i a b hab hab'
    have e := hh _ _ (curvePath (g i) (hg.continuous i) a b) fun t => hab' _
      ⟨by nlinarith [t.2.1, t.2.2], by nlinarith [t.2.1, t.2.2]⟩
    rw [curvePath_eq_primitive (hg.continuous i) hΘ, sub_eq_sub_iff_add_eq_add] at e
    rw [sub_eq_sub_iff_add_eq_add]
    exact ((add_comm _ _).trans (e.symm.trans (add_comm _ _))).trans (by abel)
  have hstep : ∀ i, stepSum (T i) δ (primitive (hg.continuous i) Θ)
      (Θ (curvePath (g i) (hg.continuous i) 0 (2 * π))) (arcJump f (g i)) =
      ∑ v ∈ T i, (arcJump f (g i) (v - δ) - arcJump f (g i) (v + δ)) •
        h (g i (Circle.exp v)) := by
    intro i
    have hclosed : IsClosed {θ : ℝ | g i (Circle.exp θ) ∈ D} :=
      hD.preimage ((hg.continuous i).comp Circle.exp.continuous)
    rw [stepSum_eq_of_potential (hδ i) (h0 i)
      (c := fun θ => primitive (hg.continuous i) Θ θ - h (g i (Circle.exp θ)))
      (fun a b hab hfr => ⟨hconst i a b hab hfr, fun hne => hseg i a b hab fun θ hθ => ?_⟩)
      (fun v hv => ⟨fun hne => hseg i _ _ (by linarith [(hδ i).1]) fun θ hθ => ?_,
        fun hne => (hseg i _ _ (by linarith [(hδ i).1]) fun θ hθ => ?_).symm⟩)
      ⟨by rw [show 2 * π - δ = -δ + 2 * π by ring, arcJump_add_two_pi], fun _ => ?_⟩]
    · simp only [sub_sub_cancel]
    · exact hin i θ (fun v hv m hm => hfr v hv m ⟨hθ.1.trans hm.1, hm.2.trans hθ.2⟩)
        (hconst i a θ hθ.1 (fun v hv m hm => hfr v hv m ⟨hm.1, hm.2.trans hθ.2⟩) ▸ hne)
    · have hsub : Ico (v - δ) v ⊆ {θ : ℝ | g i (Circle.exp θ) ∈ D} := fun x hx => by
        have hfr : IsFree (T i) (v - δ) x :=
          (hδ i).isFree_left hv (by linarith [(hδ i).1]) hx.2
        exact hin i x (fun u hu m hm => hfr u hu m ⟨hx.1.trans hm.1, hm.2⟩)
          (hconst i _ x hx.1 hfr ▸ hne)
      exact hclosed.closure_subset_iff.2 hsub
        (by rw [closure_Ico (by linarith [(hδ i).1] : v - δ ≠ v)]; exact hθ)
    · have hsub : Ioc v (v + δ) ⊆ {θ : ℝ | g i (Circle.exp θ) ∈ D} := fun x hx => by
        have hfr : IsFree (T i) x (v + δ) :=
          (hδ i).isFree_right hv hx.1 (by linarith [(hδ i).1])
        exact hin i x (fun u hu m hm => hfr u hu m ⟨hm.1, hm.2.trans hx.2⟩)
          ((hconst i x _ hx.2 hfr).symm ▸ hne)
      exact hclosed.closure_subset_iff.2 hsub
        (by rw [closure_Ioc (by linarith [(hδ i).1] : v ≠ v + δ)]; exact hθ)
    · have hper : Circle.exp (2 * π - δ) = Circle.exp (-δ) := by
        rw [show 2 * π - δ = -δ + 2 * π by ring, Circle.exp_add, Circle.exp_two_pi, mul_one]
      rw [hper, show 2 * π - δ = -δ + 2 * π by ring,
        primitive_add_two_pi (hg.continuous i) hΘ]
      abel
  rw [Finset.sum_congr rfl fun i _ => hstep i]
  -- gather the terms at each point
  set θp : ι → S → ℝ := fun i p => invFunOn (fun v : ℝ => g i (Circle.exp v)) (Ico 0 (2 * π)) p
  have hθp : ∀ i, ∀ p ∈ range (g i),
      θp i p ∈ Ico 0 (2 * π) ∧ g i (Circle.exp (θp i p)) = p := fun i p hp => by
    have hex : ∃ v ∈ Ico 0 (2 * π), g i (Circle.exp v) = p := by
      obtain ⟨z, rfl⟩ := hp
      obtain ⟨a, rfl⟩ := Circle.exp_surjective z
      refine ⟨toIcoMod Real.two_pi_pos 0 a, by simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 a,
        congrArg (g i) (Circle.exp_eq_exp.2 ⟨-toIcoDiv Real.two_pi_pos 0 a, ?_⟩)⟩
      have := self_sub_toIcoDiv_zsmul Real.two_pi_pos 0 a
      rw [zsmul_eq_mul] at this
      push_cast
      linarith
    exact invFunOn_pos hex
  have hregroup : ∀ i, (∑ v ∈ T i, (arcJump f (g i) (v - δ) - arcJump f (g i) (v + δ)) •
      h (g i (Circle.exp v))) = ∑ p ∈ P, if p ∈ range (g i) then
        (arcJump f (g i) (θp i p - δ) - arcJump f (g i) (θp i p + δ)) • h p else 0 := by
    intro i
    rw [← Finset.sum_filter]
    refine Finset.sum_bij' (fun v _ => g i (Circle.exp v)) (fun p _ => θp i p) ?_ ?_ ?_ ?_ ?_
    · exact fun v hv => Finset.mem_filter.2 ⟨((hT i v).1 hv).2, mem_range_self _⟩
    · intro p hp
      obtain ⟨hpP, hpr⟩ := Finset.mem_filter.1 hp
      exact (hT i _).2 ⟨(hθp i p hpr).1, by rw [(hθp i p hpr).2]; exact hpP⟩
    · exact fun v hv => (injOn_angle (hg.injective i)).leftInvOn_invFunOn ((hT i v).1 hv).1
    · exact fun p hp => (hθp i p (Finset.mem_filter.1 hp).2).2
    · intro v hv
      rw [show θp i (g i (Circle.exp v)) = v from
        (injOn_angle (hg.injective i)).leftInvOn_invFunOn ((hT i v).1 hv).1]
  rw [Finset.sum_congr rfl fun i _ => hregroup i, Finset.sum_comm]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [← Finset.sum_filter, ← Finset.sum_smul]
  have hmem : ∀ i ∈ Finset.univ.filter fun i => p ∈ range (g i), θp i p ∈ T i := fun i hi => by
    have hr := (Finset.mem_filter.1 hi).2
    exact (hT i _).2 ⟨(hθp i p hr).1, by rw [(hθp i p hr).2]; exact hp⟩
  have hbal := sum_jumps_eq_zero hg.injective hg.contMDiff hg.velocity_ne_zero (p := p) hf ?_
    (Finset.univ.filter fun i => p ∈ range (g i)) (fun i => by simp) (fun i => θp i p)
    (fun i hi => (hθp i p (Finset.mem_filter.1 hi).2).2)
    (fun i => arcJump f (g i) (θp i p + δ)) (fun i => arcJump f (g i) (θp i p - δ))
    (fun i hi => ?_) (fun i hi => ?_)
  · rw [Finset.sum_sub_distrib, sub_eq_zero] at hbal
    rw [Finset.sum_sub_distrib, hbal, sub_self, zero_smul]
  · have hcl : IsClosed (crossPoints g \ {p}) :=
      (hg.finite_crossPoints.subset sdiff_subset).isClosed
    filter_upwards [hcl.isOpen_compl.eventually_mem fun h' => h'.2 rfl] with y hy hne i j hi hj
    exact by_contra fun hij => hy ⟨⟨i, j, hij, hi, hj⟩, hne⟩
  · filter_upwards [Ioc_mem_nhdsGT (show θp i p < θp i p + δ by linarith [(hδ i).1])] with a ha
    have hfr : IsFree (T i) a (θp i p + δ) :=
      (hδ i).isFree_right (hmem i hi) ha.1 (by linarith [(hδ i).1])
    rw [← hconst i a _ ha.2 hfr]
    exact (hg.hasJump_arcJump hf i
      (hoff i a fun u hu m hm => hfr u hu m ⟨hm.1, hm.2.trans ha.2⟩)).1
  · filter_upwards [Ico_mem_nhdsLT (show θp i p - δ < θp i p by linarith [(hδ i).1])] with a ha
    have hfr : IsFree (T i) (θp i p - δ) a :=
      (hδ i).isFree_left (hmem i hi) (by linarith [(hδ i).1]) ha.2
    rw [hconst i _ a ha.1 hfr]
    exact (hg.hasJump_arcJump hf i
      (hoff i a fun u hu m hm => hfr u hu m ⟨ha.1.trans hm.1, hm.2⟩)).1

include hg in
/-- An additive invariant of paths sums to zero on the paths along the curves whose passages are
the jumps of a function that vanishes off finitely many closed sets with potentials whose edges
lie on the curves. -/
theorem IsArrangement.sum_curvePath_eq_zero_of_cover (hΘ : IsPathInvariant Θ) {f : S → ℤ}
    (hf : ∀ p ∉ ⋃ i, range (g i), ∀ᶠ z in 𝓝 p, f z = f p) {n : ℕ} {D : Fin n → Set S}
    (hDc : ∀ m, IsClosed (D m))
    (hD : ∀ m, ∀ p ∉ ⋃ i, range (g i), ∀ᶠ z in 𝓝 p, z ∈ D m ↔ p ∈ D m)
    (hpot : ∀ m, ∃ h : S → G, ∀ (x y : S) (γ : Path x y), (∀ t, γ t ∈ D m) → Θ γ = h y - h x)
    (hsupp : ∀ p ∉ ⋃ i, range (g i), f p ≠ 0 → ∃ m, p ∈ D m) {s t : ι → ℝ}
    (hjump : ∀ i θ, (∀ j, j ≠ i → g i (Circle.exp θ) ∉ range (g j)) →
      (∀ m : ℤ, θ ≠ s i + m * (2 * π)) → (∀ m : ℤ, θ ≠ t i + m * (2 * π)) →
      HasJump f (g i) θ (crossCount θ (s i) (t i))) :
    ∑ i, Θ (curvePath (g i) (hg.continuous i) (s i) (t i)) = 0 := by
  classical
  set marks : Set S := (range fun i => g i (Circle.exp (s i))) ∪
    (range fun i => g i (Circle.exp (t i))) ∪ range fun i => g i (Circle.exp 0) with hmarks
  have hPfin : (crossPoints g ∪ marks).Finite :=
    hg.finite_crossPoints.union (((finite_range _).union (finite_range _)).union (finite_range _))
  set P : Finset S := hPfin.toFinset with hPdef
  choose T hT hfree using fun i => exists_angles (hg.injective i) P.finite_toSet
  have hmark : ∀ i θ, g i (Circle.exp θ) ∈ marks → g i (Circle.exp θ) ∈ (P : Set S) :=
    fun i θ h => by
      rw [hPdef, Set.Finite.coe_toFinset]
      exact Or.inr h
  have hangle : ∀ i θ, g i (Circle.exp θ) ∈ marks →
      ∃ v ∈ T i, ∃ m : ℤ, θ = v + m * (2 * π) := by
    intro i θ h
    refine ⟨toIcoMod Real.two_pi_pos 0 θ, (hT i _).2
      ⟨by simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 θ, ?_⟩,
      toIcoDiv Real.two_pi_pos 0 θ, ?_⟩
    · have hexp : Circle.exp (toIcoMod Real.two_pi_pos 0 θ) = Circle.exp θ :=
        Circle.exp_eq_exp.2 ⟨-toIcoDiv Real.two_pi_pos 0 θ, by
          have := self_sub_toIcoDiv_zsmul Real.two_pi_pos 0 θ
          rw [zsmul_eq_mul] at this
          push_cast
          linarith⟩
      rw [hexp]
      exact hmark i θ h
    · have := self_sub_toIcoDiv_zsmul Real.two_pi_pos 0 θ
      rw [zsmul_eq_mul] at this
      linarith
  have h0 : ∀ i, 0 ∈ T i := fun i => (hT i 0).2
    ⟨⟨le_rfl, Real.two_pi_pos⟩, hmark i 0 (Or.inr ⟨i, rfl⟩)⟩
  have hPcross : crossPoints g ⊆ P := fun p hp => by
    rw [hPdef, Set.Finite.coe_toFinset]
    exact Or.inl hp
  have hoff : ∀ i θ, IsFree (T i) θ θ → g i (Circle.exp θ) ∉ crossPoints g :=
    fun i θ hθ hc => hfree i θ hθ (hPcross hc)
  obtain ⟨δ, hδ⟩ := (eventually_all.2 fun i =>
    eventually_isSeparated (T := T i) fun v hv => ((hT i v).1 hv).1).exists
  set F : Fin n → S → ℤ :=
    fun m p => if p ∈ D m ∧ ∀ l < m, p ∉ D l then f p else 0 with hF
  have hFloc : ∀ m, ∀ p ∉ ⋃ i, range (g i), ∀ᶠ z in 𝓝 p, F m z = F m p := fun m p hp => by
    filter_upwards [hf p hp, eventually_all.2 fun l => hD l p hp] with z hz hl
    simp only [hF, hl, hz]
  have hsum : ∀ p ∉ ⋃ i, range (g i), ∑ m, F m p = f p := by
    intro p hp
    by_cases hex : ∃ m, p ∈ D m
    · have hne : (Finset.univ.filter fun m => p ∈ D m).Nonempty := by
        obtain ⟨m, hm⟩ := hex
        exact ⟨m, by simp [hm]⟩
      set m₀ := (Finset.univ.filter fun m => p ∈ D m).min' hne with hm₀
      have hm₀' : p ∈ D m₀ := (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2
      have hmin : ∀ l < m₀, p ∉ D l := fun l hl h =>
        not_le.2 hl (Finset.min'_le _ l (by simp [h]))
      rw [Finset.sum_eq_single m₀ (fun m _ hm => if_neg fun h => ?_) (by simp)]
      · exact if_pos ⟨hm₀', hmin⟩
      · rcases lt_or_gt_of_ne hm with hlt | hgt
        · exact hmin m hlt h.1
        · exact h.2 m₀ hgt hm₀'
    · rw [Finset.sum_eq_zero fun m _ => if_neg fun h => hex ⟨m, h.1⟩]
      exact (by_contra fun h => hex (hsupp p hp (Ne.symm h)))
  have hvanish : ∀ m, ∑ i, stepSum (T i) δ (primitive (hg.continuous i) Θ)
      (Θ (curvePath (g i) (hg.continuous i) 0 (2 * π))) (arcJump (F m) (g i)) = 0 := fun m => by
    obtain ⟨h, hh⟩ := hpot m
    exact hg.sum_stepSum_eq_zero hΘ (hFloc m) (hDc m)
      (fun p _ hpD => if_neg fun h' => hpD h'.1) hh hPcross hT hfree h0 hδ
  have hsteps : ∀ i, Θ (curvePath (g i) (hg.continuous i) (s i) (t i)) =
      ∑ m, stepSum (T i) δ (primitive (hg.continuous i) Θ)
        (Θ (curvePath (g i) (hg.continuous i) 0 (2 * π))) (arcJump (F m) (g i)) := by
    intro i
    have key : ∀ θ, IsFree (T i) θ θ →
        crossCount θ (s i) (t i) = ∑ m, arcJump (F m) (g i) θ := by
      intro θ hθ
      have hm : ∀ r, g i (Circle.exp r) ∈ marks → ∀ m : ℤ, θ ≠ r + m * (2 * π) :=
        fun r hr m e => hfree i θ hθ (by
          have hexp : Circle.exp θ = Circle.exp r := Circle.exp_eq_exp.2 ⟨m, e⟩
          rw [hexp]
          exact hmark i r hr)
      have hj := hjump i θ (fun j hj h => hoff i θ hθ ⟨j, i, hj, h, mem_range_self _⟩)
        (hm (s i) (Or.inl (Or.inl ⟨i, rfl⟩))) (hm (t i) (Or.inl (Or.inr ⟨i, rfl⟩)))
      obtain ⟨-, -, -, hside⟩ := hg.exists_jump hf i (hoff i θ hθ)
      have hFs : HasJump f (g i) θ (∑ m, arcJump (F m) (g i) θ) := by
        filter_upwards [hside, eventually_all.2 fun m =>
          (hg.hasJump_arcJump (hFloc m) i (hoff i θ hθ)).1] with ε hε hm'
        rw [← hsum _ hε.1, ← hsum _ hε.2, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun m _ => hm' m
      exact hj.unique hFs
    rw [curvePath_eq_primitive (hg.continuous i) hΘ, ← stepSum_crossCount (hδ i) (h0 i)
      (primitive_add_two_pi (hg.continuous i) hΘ) (hangle i _ (Or.inl (Or.inl ⟨i, rfl⟩)))
      (hangle i _ (Or.inl (Or.inr ⟨i, rfl⟩))), ← stepSum_finsetSum]
    refine stepSum_congr (h0 i) fun v hv => ⟨key _ ?_, key _ ?_⟩
    · exact (hδ i).isFree_left hv (by linarith [(hδ i).1]) (by linarith [(hδ i).1])
    · exact (hδ i).isFree_right hv (by linarith [(hδ i).1]) (by linarith [(hδ i).1])
  rw [Finset.sum_congr rfl fun i _ => hsteps i, Finset.sum_comm]
  exact Finset.sum_eq_zero fun m _ => hvanish m

end FloerAnalysis
