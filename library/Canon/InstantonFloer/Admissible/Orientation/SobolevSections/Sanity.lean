/-
Tests of the weighted Sobolev spaces over the cylinder.
-/
import Canon.InstantonFloer.Admissible.Orientation.SobolevSections
import Canon.Lemmas.GaugeAnalysis.EmptyWebFlat.Bundle
import Canon.Lemmas.GaugeAnalysis.TwistedTorusGauge
import Canon.Lemmas.GaugeAnalysis.WebCompactForm
import Canon.Lemmas.InstantonFloer.Admissible.SobolevSections.Completeness
import Canon.Lemmas.InstantonFloer.Admissible.SobolevSections.CovariantNorm
import Canon.Lemmas.InstantonFloer.Admissible.SobolevSections.Jump
import Canon.Lemmas.InstantonFloer.Admissible.SobolevSections.LinearizedOperator
import Canon.Lemmas.InstantonFloer.Admissible.SobolevSections.PlacedKink
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.Spaces

/-!
# Tests of the weighted Sobolev spaces over the cylinder

The norm is the sum over a finite cover of the bifold by compact parts of charts.  Such covers exist
if and only if the bifold is compact, and their norms are equivalent, so each of them gives the same
spaces.  The derivatives by a connection may replace those in the charts.  Cauchy sequences have
limits, so that operators of first order act on the spaces.

The spaces `exp (-ε t) L²_k` contain the smooth sections with compact support and those that decay
exponentially.  Their sections have values in the bundle and finite weighted norms.  For `ε > 0`
sections may stay constant towards `-∞` and must decay towards `+∞`.  Sections with a jump in time
tell `L²` from `L²₁`, and sections with a kink along a hyperplane tell the orders `k` and `k + 1`
apart.  Over the charts of a bifold the sections are equivariant under the local groups.

An operator of first order extends by continuity: each section in `exp (-ε t) L²₁` has one image.
On smooth sections the extension of a differential operator is the operator itself.  This holds for
the operators `d/dt + K_B` of paths `B` of connections, whose extensions are conjugate to those of
`d/dt + K_B - ε` without weights.  There is an explicit value on the twisted torus.
-/

noncomputable section

namespace InstantonFloer.Admissible.SobolevSanity

open scoped Manifold ContDiff Topology NNReal
open Set Filter MeasureTheory
open InstantonWeb

set_option maxSynthPendingDepth 3

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S}
  {P : BifoldBundle A} {w : FramePair A} {ε : ℝ}

/-- **The norm** is a finite sum over a cover by compact parts of charts.  There is such a cover if
and only if the bifold is compact. -/
theorem nonempty_covers_iff : (compactCovers A).Nonempty ↔ CompactSpace M :=
  compactCovers_nonempty_iff A

/-- Over a bifold that is not compact there are no such sections. -/
theorem eq_empty_of_not_compactSpace (h : ¬ CompactSpace M) (P : BifoldBundle A) (ε : ℝ) (k : ℕ) :
    sobolevSpace P ε k = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨_, _, _, _, _, hK, _⟩ => h (nonempty_covers_iff.1 hK)

/-- **The norms of two covers** are equivalent. -/
theorem exists_norm_le [IsManifold I ∞ M] [T2Space M] (P : BifoldBundle A)
    {K K' : Finset A.Index × (A.Index → Set (Coord 3))} (hK : K ∈ compactCovers A)
    (hK' : K' ∈ compactCovers A) (ε : ℝ) (k : ℕ) : ∃ c : ENNReal, c ≠ ⊤ ∧ ∀ φ ∈ testSections P,
      totalNormSq K ε k φ ≤ c * totalNormSq K' ε k φ :=
  exists_totalNormSq_le P hK hK' ε k

/-- **The completion** in the norm of one cover is the space. -/
theorem mem_iff_of_cover [IsManifold I ∞ M] [T2Space M]
    {K : Finset A.Index × (A.Index → Set (Coord 3))} (hK : K ∈ compactCovers A) {k : ℕ}
    {u : SectionClass A} : u ∈ sobolevSpace P ε k ↔
      ∃ (v : ℝ → FramePair A) (φ : ℕ → ℝ → FramePair A), Submodule.Quotient.mk v = u ∧
        (∀ n, φ n ∈ testSections P) ∧
          (∀ i, ∀ᵐ p, Tendsto (fun n => valueAt (φ n) i p) atTop (𝓝 (valueAt v i p))) ∧
            Tendsto (fun n : ℕ × ℕ => totalNormSq K ε k (φ n.1 - φ n.2)) atTop (𝓝 0) :=
  exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun h => tendsToIn_iff_of_mem hK h

/-- The spaces are vector spaces, and sections with more derivatives are sections with fewer. -/
theorem exists_submodule [CompactSpace M] (P : BifoldBundle A) (ε : ℝ) :
    ∃ V : ℕ → Submodule ℝ (SectionClass A), Antitone V ∧
      ∀ k, (V k : Set (SectionClass A)) = sobolevSpace P ε k :=
  ⟨_, FurtherProofs.InstantonKnot.Official.sobolevSubmodule_anti P ε, fun _ => rfl⟩

/-- The square of the norm of order one by the connection `d + Γ`, with the weight `exp (ε t)`. -/
def connectionNormSq (K : Finset A.Index × (A.Index → Set (Coord 3)))
    (Γ : A.Index → Coord 3 → End3 × (Fin 3 → End3) →L[ℝ] ℝ × Coord 3 →L[ℝ] End3 × (Fin 3 → End3))
    (ε : ℝ) (φ : ℝ → FramePair A) : ENNReal :=
  ∑ i ∈ K.1, ∫⁻ p in univ ×ˢ K.2 i, (‖Real.exp (ε * p.1) • valueAt φ i p‖ₑ ^ 2 +
    ‖fderiv ℝ (fun q : ℝ × Coord 3 => Real.exp (ε * q.1) • valueAt φ i q) p +
      Γ i p.2 (Real.exp (ε * p.1) • valueAt φ i p)‖ₑ ^ 2)

/-- **The norm by a connection**: derivatives `d + Γ` may replace the coordinate derivatives in the
norm of order one.  So the space does not depend on the connection. -/
theorem mem_iff_of_connection [T2Space M] {K : Finset A.Index × (A.Index → Set (Coord 3))}
    (hK : K ∈ compactCovers A)
    {Γ : A.Index → Coord 3 → End3 × (Fin 3 → End3) →L[ℝ] ℝ × Coord 3 →L[ℝ] End3 × (Fin 3 → End3)}
    (hΓ : ∀ i ∈ K.1, ContinuousOn (Γ i) (K.2 i)) {u : SectionClass A} : u ∈ sobolevSpace P ε 1 ↔
      ∃ (v : ℝ → FramePair A) (φ : ℕ → ℝ → FramePair A), Submodule.Quotient.mk v = u ∧
        (∀ n, φ n ∈ testSections P) ∧
          (∀ i, ∀ᵐ p, Tendsto (fun n => valueAt (φ n) i p) atTop (𝓝 (valueAt v i p))) ∧
            Tendsto (fun n : ℕ × ℕ => connectionNormSq K Γ ε (φ n.1 - φ n.2)) atTop (𝓝 0) :=
  exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ => and_congr_right fun h =>
    (tendsToIn_iff_of_mem hK h).trans (and_congr_right fun _ => tendsto_totalNormSq_one_iff hK hΓ ε
      fun n i => ((h n.1).2.1 i).sub ((h n.2).2.1 i))

/-- **Completeness**: a Cauchy sequence of smooth sections has a subsequence with a limit in the
space. -/
theorem exists_limit [T2Space M] {K : Finset A.Index × (A.Index → Set (Coord 3))}
    (hK : K ∈ compactCovers A) {k : ℕ} {φ : ℕ → ℝ → FramePair A} (hφ : ∀ n, φ n ∈ testSections P)
    (h : Tendsto (fun n : ℕ × ℕ => totalNormSq K ε k (φ n.1 - φ n.2)) atTop (𝓝 0)) :
    ∃ (ns : ℕ → ℕ) (v : ℝ → FramePair A), StrictMono ns ∧ TendsToIn ε k (fun n => φ (ns n)) v ∧
      (Submodule.Quotient.mk v : SectionClass A) ∈ sobolevSpace P ε k := by
  obtain ⟨ns, v, hns, hv⟩ := exists_tendsToIn_of_cauchy hK hφ h
  exact ⟨ns, v, hns, hv, v, _, rfl, fun n => hφ (ns n), hv⟩

/-- **Operators of first order** act from `exp (-ε t) L²₁` to `exp (-ε t) L²`. -/
theorem exists_image [T2Space M] {K : Finset A.Index × (A.Index → Set (Coord 3))}
    (hK : K ∈ compactCovers A) {D : (ℝ → FramePair A) → ℝ → FramePair A}
    (hD : ∀ φ ∈ testSections P, D φ ∈ testSections P)
    (hs : ∀ φ ∈ testSections P, ∀ ψ ∈ testSections P, D (φ - ψ) = D φ - D ψ) {c : ENNReal}
    (hc : c ≠ ⊤) (hb : ∀ φ ∈ testSections P, totalNormSq K ε 0 (D φ) ≤ c * totalNormSq K ε 1 φ)
    {u : SectionClass A} (hu : u ∈ sobolevSpace P ε 1) :
    ∃ w ∈ sobolevSpace P ε 0, IsImage P ε D u w :=
  exists_isImage hK hD hs hc hb hu

private theorem tendsToIn_const [CompactSpace M] (φ : ℝ → FramePair A) (ε : ℝ) (k : ℕ) :
    TendsToIn ε k (fun _ => φ) φ :=
  tendsToIn_iff.2 ⟨fun _ => .of_forall fun _ => tendsto_const_nhds, fun i C _ _ => by
    simp only [sub_self, FurtherProofs.InstantonKnot.Official.normSq_zero, tendsto_const_nhds]⟩

/-- Smooth sections with compact support lie in all the spaces. -/
theorem mk_mem_of_mem_testSections [CompactSpace M] {φ : ℝ → FramePair A}
    (hφ : φ ∈ testSections P) (ε : ℝ) (k : ℕ) :
    (Submodule.Quotient.mk φ : SectionClass A) ∈ sobolevSpace P ε k :=
  ⟨φ, fun _ => φ, rfl, fun _ => hφ, tendsToIn_const φ ε k⟩

private theorem mk_exp_smul_mem {u : ℝ → FramePair A} {k : ℕ}
    (hu : (Submodule.Quotient.mk u : SectionClass A) ∈ sobolevSpace P ε k) (δ : ℝ) :
    (Submodule.Quotient.mk fun t => Real.exp (δ * t) • u t : SectionClass A) ∈
      sobolevSpace P (ε - δ) k := by
  obtain ⟨v, φ, hv, hφ, h⟩ := hu
  exact ⟨expEquiv A δ v, fun n => expEquiv A δ (φ n), congrArg (classExp A δ) hv,
    fun n => expEquiv_mem_testSections δ (hφ n), h.expEquiv δ⟩

/-- **The weight**: the sections in `exp (-ε t) L²_k` are the products of `exp (-ε t)` with the
sections in `L²_k`. -/
theorem mk_mem_iff (u : ℝ → FramePair A) (ε : ℝ) (k : ℕ) :
    (Submodule.Quotient.mk u : SectionClass A) ∈ sobolevSpace P ε k ↔
      (Submodule.Quotient.mk fun t => Real.exp (ε * t) • u t : SectionClass A) ∈
        sobolevSpace P 0 k := by
  refine ⟨fun h => sub_self ε ▸ mk_exp_smul_mem h ε, fun h => ?_⟩
  have h1 := mk_exp_smul_mem h (-ε)
  rw [zero_sub, neg_neg] at h1
  refine (congrArg (· ∈ sobolevSpace P ε k) (congrArg _ (funext fun t => ?_))).mp h1
  rw [smul_smul, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_smul]

/-- Smooth sections that decay exponentially with their derivatives lie in the spaces of all orders
for all small weights. -/
theorem eventually_mk_mem_of_mem_cylinderSections [CompactSpace M] {u : ℝ → FramePair A}
    (hu : u ∈ cylinderSections P) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ k, (Submodule.Quotient.mk u : SectionClass A) ∈ sobolevSpace P ε k := by
  obtain ⟨h1, hs, δ, hδ, hd⟩ := hu
  have hv (i) : ContDiffOn ℝ ∞ (valueAt u i) (univ ×ˢ A.domain i) :=
    (hs i).1.prodMk (contDiffOn_pi.2 (hs i).2)
  filter_upwards [(continuous_abs.tendsto 0).eventually_lt_const (abs_zero.trans_lt hδ)] with ε hε k
  refine mk_mem_sobolevSpace h1 hv (fun i C hC hCA => ⟨δ - |ε|, sub_pos.2 hε, fun j => ?_⟩) k
  obtain ⟨c, hc⟩ := exists_bound_smul (ι := Unit) (a := fun _ q => Real.exp (ε * q.1))
    (fun _ => by fun_prop) (fun t => (Real.exp_pos (ε * t)).le)
    (fun t => (Real.exp_pos (-δ * |t|)).le)
    (fun j => ⟨|ε| ^ j, fun _ p => norm_iteratedFDeriv_exp_le ε j p⟩)
    (isOpen_univ.prod (A.isOpen_domain i)) (prod_mono_right hCA) (hv i)
    (fun j => exists_bound_valueAt hCA (hs i) (fun t => (Real.exp_pos _).le) (hd i C hC hCA j)) j
  refine ⟨|c|, fun p hp => (hc () p hp).trans ?_⟩
  refine (mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)).trans
    (mul_le_mul_of_nonneg_left ?_ (abs_nonneg c))
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h := (le_abs_self (ε * p.1)).trans_eq (abs_mul _ _)
  linarith

/-- The pair `w` until the time `-1`, then switched off smoothly. -/
def past (w : FramePair A) (t : ℝ) : FramePair A := Real.smoothTransition (-t) • w

/-- **The weight** `exp (ε t)` with `ε > 0` admits sections that are constant towards `-∞`. -/
theorem mk_past_mem [CompactSpace M] (hw : P.IsZeroForm w.1 ∧ P.IsOneForm w.2) (hε : 0 < ε)
    (k : ℕ) :
    (Submodule.Quotient.mk (past w) : SectionClass A) ∈ sobolevSpace P ε k := by
  refine mk_smul_mem_sobolevSpace hw (χ := fun t => Real.smoothTransition (-t)) (by fun_prop) hε
    (r := (Iic 0).indicator fun _ => 1) (fun t => indicator_nonneg (fun _ _ => zero_le_one) t)
    (fun j => ?_) (fun t => ?_) k
  · obtain ⟨c, hc⟩ := exists_norm_iteratedFDeriv_smoothTransition_le j
    refine ⟨c, fun t => ?_⟩
    by_cases ht : t ≤ 0
    · rw [indicator_of_mem (mem_Iic.2 ht), mul_one, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
        iteratedDeriv_comp_neg, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      exact hc _
    · have h : (fun t => Real.smoothTransition (-t)) =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [Ioi_mem_nhds (not_le.1 ht)] with s hs
        exact Real.smoothTransition.zero_of_nonpos (neg_nonpos.2 hs.le)
      rw [indicator_of_notMem (mt mem_Iic.1 ht), mul_zero, (h.iteratedFDeriv ℝ j).self_of_nhds,
        iteratedFDeriv_fun_zero]
      simp
  · by_cases ht : t ≤ 0
    · rw [indicator_of_mem (mem_Iic.2 ht), mul_one, abs_of_nonpos ht, neg_mul_neg]
    · rw [indicator_of_notMem (mt mem_Iic.1 ht), mul_zero]
      exact (Real.exp_pos _).le

/-- It admits none that are constant towards `+∞`. -/
theorem mk_future_notMem (hw : P.IsZeroForm w.1 ∧ P.IsOneForm w.2) (h0 : w ≠ 0) (hε : 0 ≤ ε)
    (k : ℕ) :
    (Submodule.Quotient.mk fun t => past w (-t) : SectionClass A) ∉ sobolevSpace P ε k :=
  mk_notMem_sobolevSpace hw h0 (measurableSet_Ici (a := 1)) Real.volume_Ici (fun t ht => by
    rw [past, neg_neg, Real.smoothTransition.one_of_one_le ht]
    exact one_smul ℝ w) (fun t ht => mul_nonneg hε (zero_le_one.trans ht)) k

/-- For `ε < 0` they may be constant towards `+∞`. -/
theorem mk_future_mem [CompactSpace M] (hw : P.IsZeroForm w.1 ∧ P.IsOneForm w.2) (hε : ε < 0)
    (k : ℕ) :
    (Submodule.Quotient.mk fun t => past w (-t) : SectionClass A) ∈ sobolevSpace P ε k := by
  simp only [past, neg_neg]
  refine mk_smul_mem_sobolevSpace hw Real.smoothTransition.contDiff (neg_pos.2 hε)
    (r := (Ici 0).indicator fun _ => 1) (fun t => indicator_nonneg (fun _ _ => zero_le_one) t)
    (fun j => ?_) (fun t => ?_) k
  · obtain ⟨c, hc⟩ := exists_norm_iteratedFDeriv_smoothTransition_le j
    refine ⟨c, fun t => ?_⟩
    by_cases ht : 0 ≤ t
    · rw [indicator_of_mem (mem_Ici.2 ht), mul_one]
      exact hc t
    · have h : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds (not_le.1 ht)] with s hs
        exact Real.smoothTransition.zero_of_nonpos hs.le
      rw [indicator_of_notMem (mt mem_Ici.1 ht), mul_zero, (h.iteratedFDeriv ℝ j).self_of_nhds,
        iteratedFDeriv_fun_zero]
      simp
  · by_cases ht : 0 ≤ t
    · rw [indicator_of_mem (mem_Ici.2 ht), mul_one, abs_of_nonneg ht, neg_neg]
    · rw [indicator_of_notMem (mt mem_Ici.1 ht), mul_zero]
      exact (Real.exp_pos _).le

/-- **The weight is fixed**: a section that decays like `exp (-c t)` towards `+∞` lies in
`exp (-ε t) L²_k` if and only if `ε < c`. -/
theorem mk_decaying_mem_iff [CompactSpace M] (hw : P.IsZeroForm w.1 ∧ P.IsOneForm w.2) (h0 : w ≠ 0)
    (ε c : ℝ) (k : ℕ) :
    (Submodule.Quotient.mk fun t => Real.exp (-c * t) • past w (-t) : SectionClass A) ∈
      sobolevSpace P ε k ↔ ε < c := by
  have e : (fun t => Real.exp (ε * t) • Real.exp (-c * t) • past w (-t)) =
      fun t => Real.exp ((ε - c) * t) • past w (-t) := funext fun t => by
    rw [smul_smul, ← Real.exp_add, ← add_mul, sub_eq_add_neg]
  rw [mk_mem_iff, e, ← mk_mem_iff]
  exact ⟨fun h => not_le.1 fun h' => mk_future_notMem hw h0 (sub_nonneg.2 h') k h,
    fun h => mk_future_mem hw (sub_neg.2 h) k⟩

/-- Constant sections lie in none of the spaces. -/
theorem mk_const_notMem (hw : P.IsZeroForm w.1 ∧ P.IsOneForm w.2) (h0 : w ≠ 0) (ε : ℝ) (k : ℕ) :
    (Submodule.Quotient.mk fun _ => w : SectionClass A) ∉ sobolevSpace P ε k := by
  rcases le_total 0 ε with h | h
  · exact mk_notMem_sobolevSpace hw h0 (measurableSet_Ici (a := 0)) Real.volume_Ici
      (fun _ _ => rfl) (fun t ht => mul_nonneg h ht) k
  · exact mk_notMem_sobolevSpace hw h0 (measurableSet_Iic (a := 0)) Real.volume_Iic
      (fun _ _ => rfl) (fun t ht => mul_nonneg_of_nonpos_of_nonpos h ht) k

/-- A pair that is switched on at the time `0` and off at the time `1` is in `exp (-ε t) L²` and not
in `exp (-ε t) L²₁`. -/
theorem mk_jump_mem_and_notMem [CompactSpace M] (hw : P.IsZeroForm w.1 ∧ P.IsOneForm w.2)
    (h0 : w ≠ 0) (ε : ℝ) :
    (Submodule.Quotient.mk (jump w) : SectionClass A) ∈ sobolevSpace P ε 0 \ sobolevSpace P ε 1 :=
  ⟨mk_jump_mem_sobolevSpace hw ε, mk_jump_notMem_sobolevSpace hw h0 ε 0⟩

/-- **The norm** of `exp (ε t) u` in `L²` over a compact part of a chart is finite. -/
theorem lintegral_lt_top {u : ℝ → FramePair A} {k : ℕ}
    (hu : (Submodule.Quotient.mk u : SectionClass A) ∈ sobolevSpace P ε k) {i : A.Index}
    {C : Set (Coord 3)} (hC : IsCompact C) (hCA : C ⊆ A.domain i) :
    ∫⁻ p in univ ×ˢ C, ‖Real.exp (ε * p.1) • valueAt u i p‖ₑ ^ 2 < ⊤ :=
  lintegral_lt_top_of_mem_sobolevSpace hu hC hCA

/-- The values lie in `so(3)` almost everywhere, outside the domain of a chart they are zero, and
changes of charts and frames carry them into each other: they are sections of the bundle. -/
theorem ae_value {u : ℝ → FramePair A} {k : ℕ}
    (hu : (Submodule.Quotient.mk u : SectionClass A) ∈ sobolevSpace P ε k) {i j : A.Index}
    {U : Set (Coord 3)} {ψ : Coord 3 → Coord 3} (hl : A.IsLift i j U ψ) :
    ∀ᵐ p : ℝ × Coord 3, star (valueAt u i p) = -valueAt u i p ∧
      (p.2 ∉ A.domain i → valueAt u i p = 0) ∧
      (p.2 ∈ U → (valueAt u j (p.1, ψ p.2)).1 * P.transition i j p.2 (ψ p.2) =
        P.transition i j p.2 (ψ p.2) * (valueAt u i p).1) := by
  filter_upwards [ae_star_eq_neg hu i, ae_mul_transition_eq hu hl] with p h1 h2
  exact ⟨h1.1, h1.2, h2⟩

/-- Changes of charts carry the 1-forms into each other. -/
theorem ae_oneForm {u : ℝ → FramePair A} {k : ℕ}
    (hu : (Submodule.Quotient.mk u : SectionClass A) ∈ sobolevSpace P ε k) {i j : A.Index}
    {U : Set (Coord 3)} {ψ : Coord 3 → Coord 3} (hl : A.IsLift i j U ψ) (μ : Fin 3) :
    ∀ᵐ p : ℝ × Coord 3, p.2 ∈ U → (∑ ν, jacobian ψ p.2 ν μ • (valueAt u j (p.1, ψ p.2)).2 ν) *
      P.transition i j p.2 (ψ p.2) = P.transition i j p.2 (ψ p.2) * (valueAt u i p).2 μ := by
  obtain ⟨v, φ, hv, hφ, ha, -⟩ := hu
  have h (i : A.Index) (μ : Fin 3) :
      ∀ᵐ p, Tendsto (fun n => (valueAt (φ n) i p).2 μ) atTop (𝓝 ((valueAt u i p).2 μ)) := by
    filter_upwards [ha i, (Submodule.Quotient.eq _).1 hv i] with p h h'
    rw [show valueAt u i p = valueAt v i p from (sub_eq_zero.1 h').symm]
    exact tendsto_pi_nhds.1 ((continuous_snd.tendsto _).comp h) μ
  filter_upwards [h i μ, ae_comp_of_isLift hl (ae_all_iff.2 (h j))] with p h1 h2 hp
  refine tendsto_nhds_unique ((tendsto_finsetSum _ fun ν _ =>
    ((h2 hp).2 ν).const_smul _).mul_const _) ((h1.const_mul _).congr fun n => ?_)
  exact (((hφ n).1 p.1).2.2.2.2 i j U ψ hl p.2 hp (h2 hp).1 μ).symm

/-- **Over an orbifold chart** the values are equivariant under the local group. -/
theorem ae_value_signAct {u : ℝ → FramePair A} {k : ℕ}
    (hu : (Submodule.Quotient.mk u : SectionClass A) ∈ sobolevSpace P ε k) {i : A.Index}
    {s : Fin 3 → ℤˣ} (hs : s ∈ signGroup (A.axes i)) :
    ∀ᵐ p : ℝ × Coord 3, p.2 ∈ A.domain i →
      (valueAt u i (p.1, signAct s p.2)).1 * P.transition i i p.2 (signAct s p.2) =
        P.transition i i p.2 (signAct s p.2) * (valueAt u i p).1 := by
  filter_upwards [ae_value hu (GaugeAnalysis.isLift_signAct i hs)] with p hp using hp.2.2

/-- **Kinks**: let `ℓ` be a linear form on `ℝ × ℝ³` which is not zero.  A section whose values near
a point of a chart are a constant times `ℓ ^ k` for `ℓ > 0` and zero elsewhere is not in `L²_{k+1}`.
So derivatives in all directions and of all orders count. -/
theorem mk_notMem_of_kink {u : ℝ → FramePair A} {i : A.Index} {p₀ : ℝ × Coord 3}
    (hp₀ : p₀.2 ∈ A.domain i) {ℓ : ℝ × Coord 3 →L[ℝ] ℝ} (hℓ : ℓ ≠ 0)
    {e : End3 × (Fin 3 → End3)} (he : e ≠ 0) (k : ℕ)
    (hu : ∀ᶠ p in 𝓝 p₀, valueAt u i p = (if 0 < ℓ (p - p₀) then ℓ (p - p₀) ^ k else 0) • e) :
    (Submodule.Quotient.mk u : SectionClass A) ∉ sobolevSpace P 0 (k + 1) :=
  mk_notMem_sobolevSpace_of_kink hp₀ hℓ he hu

/-- On a closed bifold there are such sections in `L²_k` near each free point. -/
theorem exists_kink [IsManifold I ∞ M] [T2Space M] [CompactSpace M] (P : BifoldBundle A)
    {i : A.Index} {x₀ : Coord 3} (hx₀ : A.IsRegularPoint i x₀) (t₀ : ℝ)
    {ℓ : ℝ × Coord 3 →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) (k : ℕ) {e : Fin 3 → End3}
    (he : ∀ μ, star (e μ) = -e μ) : ∃ u : ℝ → FramePair A,
      (∀ᶠ p in 𝓝 (t₀, x₀), valueAt u i p =
        (if 0 < ℓ (p - (t₀, x₀)) then ℓ (p - (t₀, x₀)) ^ k else 0) • (0, e)) ∧
          (Submodule.Quotient.mk u : SectionClass A) ∈ sobolevSpace P 0 k :=
  exists_kink_mem_sobolevSpace P hx₀ t₀ hℓ k he

/-- On a closed bifold the spaces of all orders differ. -/
theorem sobolevSpace_diff_nonempty [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [Nonempty M]
    (P : BifoldBundle A) (k : ℕ) : (sobolevSpace P 0 k \ sobolevSpace P 0 (k + 1)).Nonempty := by
  obtain ⟨i, x, hx, -⟩ := A.exists_chart (Classical.arbitrary M)
  obtain ⟨x₀, hx₀, hf⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    ((A.isOpen_domain i).measure_ne_zero volume ⟨x, hx⟩) (ae_restrict_of_ae (ae_isFree (A.axes i)))
  have hℓ : ContinuousLinearMap.fst ℝ ℝ (Coord 3) ≠ 0 := fun h =>
    one_ne_zero (α := ℝ) (DFunLike.congr_fun h (1, 0))
  have he : FlatModel.generator ≠ 0 := fun h => by
    have := congrArg (fun a : End3 => a (EuclideanSpace.single 1 1) 2) h
    simp [FlatModel.generator, FlatModel.ofMatrix_apply] at this
  obtain ⟨u, hu, h⟩ := exists_kink P ⟨hx₀, hf⟩ 0 hℓ k (e := fun _ => FlatModel.generator)
    fun _ => FlatModel.star_generator
  exact ⟨_, h, mk_notMem_of_kink hx₀ hℓ (fun h => he (congrFun (congrArg Prod.snd h) 0)) k hu⟩

/-- **The 3-sphere** with the Hopf link for its singular set is a closed bifold. -/
theorem sphere_sobolevSpace {r : ℝ} (hr : 0 < r) (k : ℕ) :
    (sobolevSpace (GaugeAnalysis.EmptyWebFlat.flatBundle hr) 0 k \
      sobolevSpace (GaugeAnalysis.EmptyWebFlat.flatBundle hr) 0 (k + 1)).Nonempty :=
  have : Nonempty ThreeSphere := ⟨toSphere 0⟩
  sobolevSpace_diff_nonempty _ k

/-- **Extension by continuity**: an operator of first order has one image at each section in
`exp (-ε t) L²₁`, and its extension gives this image. -/
theorem extend_eq_iff [T2Space M] {K : Finset A.Index × (A.Index → Set (Coord 3))}
    (hK : K ∈ compactCovers A) {D : (ℝ → FramePair A) → ℝ → FramePair A}
    (hD : ∀ φ ∈ testSections P, D φ ∈ testSections P)
    (hs : ∀ φ ∈ testSections P, ∀ ψ ∈ testSections P, D (φ - ψ) = D φ - D ψ) {c : ENNReal}
    (hc : c ≠ ⊤) (hb : ∀ φ ∈ testSections P, totalNormSq K ε 0 (D φ) ≤ c * totalNormSq K ε 1 φ)
    {u w : SectionClass A} (hu : u ∈ sobolevSpace P ε 1) : extend P ε D u = w ↔ IsImage P ε D u w :=
  (isImage_iff_extend_eq hK hD hs hc hb hu).symm

/-- On smooth sections with compact support the extension is the operator itself. -/
theorem extend_mk [T2Space M] {K : Finset A.Index × (A.Index → Set (Coord 3))}
    (hK : K ∈ compactCovers A) {D : (ℝ → FramePair A) → ℝ → FramePair A}
    (hD : ∀ φ ∈ testSections P, D φ ∈ testSections P)
    (hs : ∀ φ ∈ testSections P, ∀ ψ ∈ testSections P, D (φ - ψ) = D φ - D ψ) {c : ENNReal}
    (hc : c ≠ ⊤) (hb : ∀ φ ∈ testSections P, totalNormSq K ε 0 (D φ) ≤ c * totalNormSq K ε 1 φ)
    {φ : ℝ → FramePair A} (hφ : φ ∈ testSections P) :
    extend P ε D (Submodule.Quotient.mk φ) = Submodule.Quotient.mk (D φ) := by
  have : CompactSpace M := nonempty_covers_iff.1 ⟨K, hK⟩
  exact (extend_eq_iff hK hD hs hc hb (mk_mem_of_mem_testSections hφ ε 1)).2 ⟨φ, D φ, fun _ => φ,
    rfl, rfl, fun _ => hφ, tendsToIn_const φ ε 1, tendsToIn_const (D φ) ε 0⟩

variable (A) in
/-- The coefficients in the charts of the first derivatives in a differential operator. -/
abbrev LeadingPart : Type _ := A.Index → ℝ × Coord 3 →
  (ℝ × Coord 3 →L[ℝ] End3 × (Fin 3 → End3)) →L[ℝ] End3 × (Fin 3 → End3)

/-- The value at `v` of the differential operator with the coefficients `a` and `b` in the charts
is `v'`. -/
def IsValue (a : LeadingPart A)
    (b : A.Index → ℝ × Coord 3 → End3 × (Fin 3 → End3) →L[ℝ] End3 × (Fin 3 → End3))
    (v v' : ℝ → FramePair A) : Prop :=
  ∀ i, ∀ p : ℝ × Coord 3, p.2 ∈ A.domain i →
    valueAt v' i p = a i p (fderiv ℝ (valueAt v i) p) + b i p (valueAt v i p)

/-- **Differential operators** of first order whose coefficients `a` and `b` in the charts are
bounded for all times act as usual on all smooth sections in `exp (-ε t) L²₁`. -/
theorem extend_mk_of_differential [T2Space M] [CompactSpace M]
    {D : (ℝ → FramePair A) → ℝ → FramePair A} {a : LeadingPart A}
    {b : A.Index → ℝ × Coord 3 → End3 × (Fin 3 → End3) →L[ℝ] End3 × (Fin 3 → End3)}
    (hD : ∀ φ ∈ testSections P, D φ ∈ testSections P ∧ IsValue a b φ (D φ))
    (hc : ∀ i C, IsCompact C → C ⊆ A.domain i → ∃ c : ℝ, ∀ p ∈ univ ×ˢ C, ‖a i p‖ ≤ c ∧ ‖b i p‖ ≤ c)
    {v v' : ℝ → FramePair A}
    (hv : (Submodule.Quotient.mk v : SectionClass A) ∈ sobolevSpace P ε 1)
    (hs : ∀ i, ContDiffOn ℝ 1 (valueAt v i) (univ ×ˢ A.domain i)) (hv' : IsValue a b v v')
    (h0 : ∀ i, ∀ p : ℝ × Coord 3, p.2 ∉ A.domain i → valueAt v' i p = 0) :
    extend P ε D (Submodule.Quotient.mk v) = Submodule.Quotient.mk v' :=
  IsFirstOrder.extend_mk ⟨fun φ h => (hD φ h).1, fun φ h => (hD φ h).2, hc⟩ hv hs
    fun i p => ⟨hv' i p, h0 i p⟩

/-- **The time derivative** of a pair that is switched off smoothly, for `ε > 0`. -/
theorem extend_past [T2Space M] [CompactSpace M] {D : (ℝ → FramePair A) → ℝ → FramePair A}
    (hD : ∀ φ ∈ testSections P, D φ ∈ testSections P ∧ ∀ i, ∀ p : ℝ × Coord 3, p.2 ∈ A.domain i →
      HasDerivAt (fun t => valueAt φ i (t, p.2)) (valueAt (D φ) i p) p.1)
    (hw : P.IsZeroForm w.1 ∧ P.IsOneForm w.2) (hε : 0 < ε) :
    extend P ε D (Submodule.Quotient.mk (past w)) =
      Submodule.Quotient.mk fun t => deriv (fun s => Real.smoothTransition (-s)) t • w := by
  have ho (i) {p : ℝ × Coord 3} (hp : p.2 ∈ A.domain i) : (univ : Set ℝ) ×ˢ A.domain i ∈ 𝓝 p :=
    (isOpen_univ.prod (A.isOpen_domain i)).mem_nhds ⟨mem_univ _, hp⟩
  have hd {f : ℝ × Coord 3 → End3 × (Fin 3 → End3)} {p : ℝ × Coord 3} (hf : ContDiffAt ℝ 1 f p) :
      HasDerivAt (fun t => f (t, p.2)) (fderiv ℝ f p (1, 0)) p.1 :=
    (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  have hχ : ContDiff ℝ ∞ fun s => Real.smoothTransition (-s) := by fun_prop
  have hs (i) : ContDiffOn ℝ 1 (valueAt (past w) i) (univ ×ˢ A.domain i) :=
    ((hχ.comp contDiff_fst).of_le (by simp)).contDiffOn.smul
      ((((hw.1.1 i).prodMk (contDiffOn_pi.2 fun μ => hw.2.1 i μ)).of_le (by simp)).comp
        contDiffOn_snd fun p hp => hp.2)
  refine extend_mk_of_differential (a := fun _ _ => ContinuousLinearMap.apply ℝ _ (1, 0))
    (b := fun _ _ => 0) (fun φ hφ => ⟨(hD φ hφ).1, fun i p hp => ?_⟩) (fun i C _ _ =>
      ⟨max _ 0, fun _ _ => ⟨le_max_left _ _, norm_zero.trans_le (le_max_right _ _)⟩⟩)
        (mk_past_mem hw hε 1) hs (fun i p hp => ?_) fun i p hp => ?_
  · exact (((hD φ hφ).2 i p hp).unique (hd (((hφ.2.1 i).contDiffAt (ho i hp)).of_le
      (by simp)))).trans (add_zero _).symm
  · exact ((((hχ.differentiable (by simp) p.1).hasDerivAt.smul_const (w.1 i p.2, w.2 i p.2)).unique
      (hd ((hs i).contDiffAt (ho i hp)))).trans (add_zero _).symm)
  · have h : (w.1 i p.2, w.2 i p.2) = 0 := Prod.ext (hw.1.2.1 i p.2 hp) (hw.2.2.1 i p.2 hp)
    exact (congrArg (deriv (fun s => Real.smoothTransition (-s)) p.1 • ·) h).trans (smul_zero _)

/-- The operator `d/dt + K_B` that linearises the equation of trajectories along a path `B` of
connections and fixes the gauge, without a perturbation, over the charts. -/
def connectionOperator (g : BifoldMetric A) {U z : Set M} (L : SpinLift P (U \ (S ∪ z)))
    (B : ℝ → FrameOneForm A) (u : ℝ → FramePair A) (t : ℝ) : FramePair A :=
  (fun i => (A.domain i).indicator ((linearizedOperator g ([] : Perturbation A U z) L B u t).1 i),
    fun i => (A.domain i).indicator ((linearizedOperator g ([] : Perturbation A U z) L B u t).2 i))

/-- **The operators of paths of connections** extend to `exp (-ε t) L²₁`, and they act as usual on
all smooth sections there. -/
theorem extend_connectionOperator [T2Space M] [CompactSpace M] (hA : A.IsOriented)
    (g : BifoldMetric A) {U z : Set M} (L : SpinLift P (U \ (S ∪ z))) {B : ℝ → FrameOneForm A}
    (hB : ∀ t, P.IsConnection (B t))
    (hs : ∀ i, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => B p.1 i p.2) (univ ×ˢ A.domain i))
    (hb : ∀ i C, IsCompact C → C ⊆ A.domain i → ∃ c : ℝ, ∀ t, ∀ x ∈ C, ‖B t i x‖ ≤ c)
    {v : ℝ → FramePair A} (hv : (Submodule.Quotient.mk v : SectionClass A) ∈ sobolevSpace P ε 1)
    (hvs : ∀ i, ContDiffOn ℝ 1 (valueAt v i) (univ ×ˢ A.domain i)) :
    extend P ε (connectionOperator g L B) (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (connectionOperator g L B v) :=
  (isFirstOrder_linearizedOperator g hA L hB hs hb).extend_mk hv hvs fun i p => ⟨fun hp =>
    (Prod.ext (indicator_of_mem hp _) (indicator_of_mem hp _)).trans
      (valueAt_linearizedOperator g L B hp (((hvs i).contDiffAt ((isOpen_univ.prod
        (A.isOpen_domain i)).mem_nhds ⟨mem_univ _, hp⟩)).differentiableAt (by simp))),
    fun hp => Prod.ext (indicator_of_notMem hp _) (indicator_of_notMem hp _)⟩

/-- **The weight** may be moved to the operator: the product with `exp (ε t)` conjugates
`d/dt + K_B` on `exp (-ε t) L²₁` to `d/dt + K_B - ε` on `L²₁`. -/
theorem extend_connectionOperator_iff (hA : A.IsOriented) (g : BifoldMetric A) {U z : Set M}
    (L : SpinLift P (U \ (S ∪ z))) {B : ℝ → FrameOneForm A} (hB : ∀ t, P.IsConnection (B t))
    (hs : ∀ i, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => B p.1 i p.2) (univ ×ˢ A.domain i))
    (hb : ∀ i C, IsCompact C → C ⊆ A.domain i → ∃ c : ℝ, ∀ t, ∀ x ∈ C, ‖B t i x‖ ≤ c)
    {u v : ℝ → FramePair A} :
    extend P ε (connectionOperator g L B) (Submodule.Quotient.mk u) = Submodule.Quotient.mk v ↔
      extend P 0 (fun φ => connectionOperator g L B φ - ε • φ)
        (Submodule.Quotient.mk fun t => Real.exp (ε * t) • u t) =
          Submodule.Quotient.mk fun t => Real.exp (ε * t) • v t :=
  (classExp A ε).injective.eq_iff.symm.trans <| Eq.congr_left <|
    ((isFirstOrder_linearizedOperator g hA L hB hs hb).extend_sub_smul
      (fun i p => firstPart_smulRight g i p.2) ε (Submodule.Quotient.mk u)).symm

/-- Outside `exp (-ε t) L²₁` the extension is zero. -/
theorem extend_eq_zero {D : (ℝ → FramePair A) → ℝ → FramePair A} {u : SectionClass A}
    (hu : u ∉ sobolevSpace P ε 1) : extend P ε D u = 0 :=
  dif_neg fun ⟨_, ⟨v, _, φ, hv, _, hφ, h, _⟩, _⟩ => hu ⟨v, φ, hv, hφ, h⟩

/-- The identity of smooth sections extends to the identity. -/
theorem extend_id [CompactSpace M] {u : SectionClass A} (hu : u ∈ sobolevSpace P ε 1) :
    extend P ε id u = u := by
  have huniq : ∀ w, IsImage P ε id u w → w = u := by
    rintro w ⟨v, v', φ, rfl, rfl, -, h1, h2⟩
    refine (Submodule.Quotient.eq _).2 fun i => ?_
    filter_upwards [h1.1 i, h2.1 i] with p h h'
    exact sub_eq_zero.2 (tendsto_nhds_unique h' h)
  have hex : IsImage P ε id u u := by
    obtain ⟨v, φ, rfl, hφ, h⟩ := hu
    refine ⟨v, v, φ, rfl, rfl, hφ, h, tendsToIn_iff.2 ⟨h.1, fun i C hC hCA => ?_⟩⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h.tendsto_normSq hC hCA)
      (fun _ => zero_le) fun n => ?_
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (by norm_num))
  have h : ∃! w, IsImage P ε id u w := ⟨u, hex, huniq⟩
  rw [extend, dif_pos h]
  exact huniq _ h.choose_spec.1

/-- On the twisted torus, a closed 3-manifold with a bundle of non-trivial `w₂`, the spaces of order
zero and one differ for every weight, and neither is everything. -/
theorem torus_sobolevSpace (ε : ℝ) :
    (sobolevSpace GaugeAnalysis.TwistedTorus.bundle ε 0 \
        sobolevSpace GaugeAnalysis.TwistedTorus.bundle ε 1).Nonempty ∧
      sobolevSpace GaugeAnalysis.TwistedTorus.bundle ε 0 ≠ univ := by
  obtain ⟨w, h1, h2, -, h0⟩ :=
    GaugeAnalysis.TwistedTorus.exists_gauge_direction GaugeAnalysis.TwistedTorus.emptyLift
  exact ⟨⟨_, mk_jump_mem_and_notMem ⟨h1, h2⟩ h0 ε⟩, fun h =>
    mk_const_notMem ⟨h1, h2⟩ h0 ε 0 (h ▸ mem_univ _)⟩

open TorusModel GaugeAnalysis.TwistedTorus in
/-- **On the twisted torus** the operator of the flat connection takes the section
`χ(t) cos (π x₁) J` to `χ'(t) cos (π x₁) J + π χ(t) sin (π x₁) J dx₁`. -/
theorem torus_extend (hε : 0 < ε) :
    extend GaugeAnalysis.TwistedTorus.bundle ε (connectionOperator metric emptyLift 0)
        (Submodule.Quotient.mk fun t => (fun i => (atlas.domain i).indicator fun x =>
          (Real.smoothTransition (-t) * Real.cos (Real.pi * x 1)) • FlatModel.generator, 0)) =
      Submodule.Quotient.mk fun t => (fun i => (atlas.domain i).indicator fun x =>
          (deriv (fun s => Real.smoothTransition (-s)) t * Real.cos (Real.pi * x 1)) •
            FlatModel.generator,
        fun i => (atlas.domain i).indicator fun x => Pi.single 1 ((Real.smoothTransition (-t) *
          (Real.pi * Real.sin (Real.pi * x 1))) • FlatModel.generator)) := by
  have hw (c : ℝ) : (fun i => (atlas.domain i).indicator fun x =>
      (c * Real.cos (Real.pi * x 1)) • FlatModel.generator) = c • waveSection :=
    funext fun i => funext fun x => by by_cases hx : x ∈ atlas.domain i <;>
      simp [waveSection, hx, smul_smul]
  have hu : (fun t => (fun i => (atlas.domain i).indicator fun x =>
      (Real.smoothTransition (-t) * Real.cos (Real.pi * x 1)) • FlatModel.generator, 0)) =
        past ((waveSection, 0) : FramePair atlas) :=
    funext fun t => Prod.ext (hw _) (smul_zero _).symm
  rw [hu]
  simp only [hw]
  have hχ : ContDiff ℝ ∞ fun s => Real.smoothTransition (-s) := by fun_prop
  have hz : GaugeAnalysis.TwistedTorus.bundle.IsOneForm (0 : FrameOneForm atlas) :=
    (GaugeAnalysis.pairForms GaugeAnalysis.TwistedTorus.bundle).zero_mem.2
  refine (extend_connectionOperator (B := 0) (fun i j U ψ hl r hr => ?_) metric emptyLift
    (fun _ => isConnection_zero) (fun _ => contDiffOn_const) (fun _ _ _ _ => ⟨0, fun _ _ _ => ?_⟩)
    (mk_past_mem ⟨isZeroForm_waveSection, hz⟩ hε 1) fun i => ?_).trans ?_
  · rw [jacobian_lift hl hr, Matrix.det_one]
    exact one_pos
  · exact norm_zero.le
  · exact ((hχ.comp contDiff_fst).of_le (by simp)).contDiffOn.smul
      ((((isZeroForm_waveSection.1 i).prodMk contDiffOn_const).of_le (by simp)).comp
        contDiffOn_snd fun p hp => hp.2)
  · refine congrArg _ (funext fun t => Prod.ext (funext fun i => funext fun x => ?_)
      (funext fun i => funext fun x => ?_)) <;> by_cases hx : x ∈ atlas.domain i
    · have hr (κ : Fin 3) : raised metric (0 : FrameOneForm atlas) i κ = fun _ => 0 :=
        funext fun y => by simp [raised]
      have hd : deriv (fun s => Real.smoothTransition (-s) • waveSection i x) t =
          deriv (fun s => Real.smoothTransition (-s)) t • waveSection i x :=
        deriv_smul_const (hχ.differentiable (by simp) t) _
      simp [connectionOperator, linearizedOperator, extendedHessian, covAdjoint, past, hx, hr, hd,
        pderiv]
    · have h0 : waveSection i x = 0 := isZeroForm_waveSection.2.1 i x hx
      simp [connectionOperator, hx, h0]
    · funext μ
      have he : (waveSection i) =ᶠ[𝓝 x] fun y => Real.cos (Real.pi * y 1) • FlatModel.generator :=
        mem_of_superset ((atlas.isOpen_domain i).mem_nhds hx) fun y hy => indicator_of_mem hy _
      have hd : HasFDerivAt (fun y : Coord 3 => Real.cos (Real.pi * y 1) • FlatModel.generator)
          (((-Real.sin (Real.pi * x 1)) • (Real.pi • PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1)).smulRight
            FlatModel.generator) x :=
        ((((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1).hasFDerivAt).const_mul Real.pi).cos).smul_const _
      have hp : fderiv ℝ (Real.smoothTransition (-t) • waveSection i) x =
          Real.smoothTransition (-t) • _ :=
        ((hd.congr_of_eventuallyEq he).const_smul (Real.smoothTransition (-t))).fderiv
      simp [connectionOperator, linearizedOperator, extendedHessian, covDeriv, starTwo, covCurl,
        past, hx, pderiv, Perturbation.gradientDeriv, FlatModel.gradient_nil_eq, hp, smul_smul,
        mul_comm Real.pi, Pi.single_apply, eq_comm (a := μ)]
    · simp [connectionOperator, hx]

end InstantonFloer.Admissible.SobolevSanity

end
