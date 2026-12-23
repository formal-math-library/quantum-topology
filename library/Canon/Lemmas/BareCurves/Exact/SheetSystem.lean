/-
Systems of small windows with templates and functions on the branches of a perturbation.
-/
import Canon.Lemmas.BareCurves.Exact.BranchFunctions
import Canon.Lemmas.BareCurves.Exact.MixedCurves

/-!
# Systems of sheets

Small windows with templates, and functions on the branches of a perturbation that are their
coefficients.  If the coefficients are constant on the sheets of a curve, the curve is steady.

## Main definitions

* `BareCurves.SheetSystem`
* `BareCurves.SheetSystem.IsSteady`: steady curves.

## Main result

* `BareCurves.SheetSystem.isSteady_of_isCurveLimit`: limits of curves whose coefficients tend to
  functions that are constant on the sheets.
-/

open AlgebraicTopology Filter Manifold MeasureTheory Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}
  {J J₀ : ℝ → EndoField E X} {L : Set X} {m₀ : ℕ}

/-- The product of a cut-off function and a function that is locally constant where it is not
zero. -/
theorem contMDiff_mul_of_eventually_eq {u : BareMap L} {A b g : u.carrier → ℝ} (hA : Continuous A)
    (hb : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ b) {r r' : ℝ} (hr : r < r') (hb0 : ∀ p, r ≤ A p → b p = 0)
    (hg : ∀ p, A p < r' → ∀ᶠ q in 𝓝 p, g q = g p) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ fun p => b p * g p := fun p => by
  rcases lt_or_ge (A p) r' with h | h
  · exact (hb p).mul (contMDiffAt_const.congr_of_eventuallyEq (hg p h))
  · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hA.continuousAt.eventually (lt_mem_nhds (hr.trans_le h))] with q hq
    rw [hb0 q hq.le, zero_mul]

/-- The difference of two products. -/
private theorem abs_mul_sq_sub_le {z z₀ A A₀ B r : ℝ} (hz : z₀ ∈ Icc (0 : ℝ) 1) (hA : |A| ≤ 2 * B)
    (hA₀ : |A₀| ≤ 2 * B) (hr : |z - z₀| ≤ r) (h : z = 0 ∨ |A - A₀| ≤ r) :
    |z * A ^ 2 - z₀ * A₀ ^ 2| ≤ r * (4 * B ^ 2 + 4 * B) := by
  have hB : 0 ≤ B := by linarith [abs_nonneg A]
  have hr0 := (abs_nonneg _).trans hr
  have h1 {C : ℝ} (hC : |C| ≤ 2 * B) : C ^ 2 ≤ 4 * B ^ 2 := by
    nlinarith [sq_abs C, abs_nonneg C]
  rcases h with rfl | h
  · rw [zero_mul, zero_sub, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg A₀)]
    rw [zero_sub, abs_neg] at hr
    nlinarith [h1 hA₀, mul_le_mul hr (h1 hA₀) (sq_nonneg _) hr0]
  · have h2 : |(z - z₀) * A ^ 2| ≤ r * (4 * B ^ 2) := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg A)]
      exact mul_le_mul hr (h1 hA) (sq_nonneg _) hr0
    have h3 : |z₀ * ((A - A₀) * (A + A₀))| ≤ r * (4 * B) := by
      rw [abs_mul, abs_of_nonneg hz.1, abs_mul]
      refine (mul_le_of_le_one_left (by positivity) hz.2).trans (mul_le_mul h ?_ (abs_nonneg _) hr0)
      linarith [abs_add_le A A₀]
    calc |z * A ^ 2 - z₀ * A₀ ^ 2| = |(z - z₀) * A ^ 2 + z₀ * ((A - A₀) * (A + A₀))| := by
          congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)

/-- **A system of sheets** for the family `Λ` with the labels `D`: templates over small windows, and
functions on the branches that are their coefficients. -/
structure SheetSystem (Λ : Family σ J J₀ L) (D : Labels σ J L Λ.number (Fin m₀ → ℝ)) where
  /-- The number of templates. -/
  number : ℕ
  /-- The templates. -/
  template : Fin number → EndoField E X
  /-- The windows are `a e < 0`. -/
  a : Fin number → X → ℝ
  /-- The weights of the poles. -/
  κ : Fin number → X → ℝ
  /-- The weights of the means. -/
  ζ : Fin number → X → ℝ
  /-- Cut-off functions of the windows. -/
  β : Fin number → X → ℝ
  /-- The functions. -/
  f : ℝ → ∀ u : BareMap L, Fin Λ.number → Fin number → u.carrier → ℝ
  /-- Their bound. -/
  bound : ℝ
  isWindowSystem : Sheets.IsWindowSystem σ J L a κ ζ
  isBranchFunction : Sheets.IsBranchFunction Λ D f bound
  contMDiff : ∀ e, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (β e)
  mem_Icc : ∀ e x, β e x ∈ Icc (0 : ℝ) 1
  eq_one : ∀ e x, a e x ≤ -4 → β e x = 1
  eq_zero : ∀ e x, -31 / 8 ≤ a e x → β e x = 0
  template_eq_zero : ∀ e x, ζ e x = 0 → template e x = 0

namespace SheetSystem

variable {Λ : Family σ J J₀ L} {D : Labels σ J L Λ.number (Fin m₀ → ℝ)} (S : SheetSystem Λ D)
  (R₀ : Fin m₀ → EndoField E X) (μ : ℝ → ∀ u : BareMap L, Measure u.carrier)
  (𝒜 : Set (relativeHomology ℤ (univ : Set X) L (subset_univ L) 2)) (n : ℤ) (ε η : ℝ)

/-- **Steady curves**: the coefficients of their structures are `g e`, cut off, and these functions
are constant on the sheets. -/
structure IsSteady (t : ℝ) (u : BareMap L) (k : Fin Λ.number) (s : ℝ)
    (g : Fin S.number → u.carrier → ℝ) : Prop where
  mem_Icc : s ∈ Icc (0 : ℝ) 1
  abs_le : ∀ e p, |g e p| ≤ S.bound
  eventually_eq : ∀ e p, S.a e (u.toFun p) < -15 / 4 → ∀ᶠ p' in 𝓝 p, g e p' = g e p
  sqDist_le : Sheets.sqDist S.ζ (μ t u) (fun e p => S.β e (u.toFun p) * g e p)
    (fun e p => s * S.f t u k e p) ≤ η
  isNearCurve : IsNearCurve σ J 𝒜 n ε t u fun p =>
    Λ.mixedBranch R₀ D S.template t u k s (fun e => S.β e (u.toFun p) * g e p) p

variable {S R₀ μ 𝒜 n ε η}

/-- The coefficients of steady curves are smooth. -/
theorem contMDiff_mul {u : BareMap L} (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun) (e : Fin S.number)
    {g : u.carrier → ℝ} (hg : ∀ p, S.a e (u.toFun p) < -15 / 4 → ∀ᶠ p' in 𝓝 p, g p' = g p) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ fun p => S.β e (u.toFun p) * g p :=
  contMDiff_mul_of_eventually_eq ((S.isWindowSystem.isWeight e).continuous_left.comp
    u.continuous_toFun) ((S.contMDiff e).comp hu) (by norm_num) (fun p hp => S.eq_zero e _ hp) hg

/-- They are bounded. -/
theorem abs_mul_le (e : Fin S.number) (x : X) {c : ℝ} (hc : |c| ≤ S.bound) :
    |S.β e x * c| ≤ S.bound := by
  rw [abs_mul, abs_of_nonneg (S.mem_Icc e x).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (S.mem_Icc e x).2).trans hc

section Limit

variable [FiniteDimensional ℝ E] {δ : ℝ} (h : Λ.IsNear R₀ D δ)
  (hR : IsSmallTemplate σ J L S.template S.bound δ) (hJ : ∀ t, IsAlmostComplexStructure (J t))
  (hσ : ∀ t, (σ t).IsTamed (J t)) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 100) (hε : 20 * δ ≤ ε)
  (hμ : HasLimits σ J μ)
  {ι : Type 1} {l : Filter ι} [l.NeBot] {τ : ι → ℝ} {u : ι → BareMap L} {k : ι → Fin Λ.number}
  {s : ι → ℝ} {y : ∀ x, Fin S.number → (u x).carrier → ℝ} (hs : ∀ x, s x ∈ Icc (0 : ℝ) 1)
  (hy : ∀ x e, Continuous (y x e)) (hyB : ∀ x e p, |y x e p| ≤ S.bound)
  (hu : ∀ x, IsNearCurve σ J 𝒜 n ε (τ x) (u x) fun p =>
    Λ.mixedBranch R₀ D S.template (τ x) (u x) (k x) (s x) (fun e => y x e p) p)
  (hd : ∀ x, Sheets.sqDist S.ζ (μ (τ x) (u x)) (y x)
    (fun e p => s x * S.f (τ x) (u x) (k x) e p) ≤ η)
  {K : Set X} (hK : IsCompact K) (huK : ∀ x p, (u x).toFun p ∈ K)
  (hμu : ∀ x, ∃ ν, IsAreaMeasure (u x) (σ (τ x)) ν)
  {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {v : BareMap L} {P : Finset v.carrier}
  {ψ : ∀ x, v.carrier → (u x).carrier} (hv : IsCurveLimit σ J ε l τ u (fun x p =>
    Λ.mixedBranch R₀ D S.template (τ x) (u x) (k x) (s x) (fun e => y x e p) p) t v P ψ)
  {k₀ : Fin Λ.number} (hk : Λ.IsBranchLimit D l t P (fun x => (τ x, ⟨u x, ψ x⟩)) k k₀) {s₀ : ℝ}
  (hss : Tendsto s l (𝓝 s₀)) {g : Fin S.number → v.carrier → ℝ} (hgB : ∀ e p, |g e p| ≤ S.bound)
  (hg : ∀ e p, S.a e (v.toFun p) < -15 / 4 → ∀ᶠ p' in 𝓝 p, g e p' = g e p)
  (hyg : ∀ O, IsOpen O → ↑P ⊆ O → ∀ r > 0, ∀ᶠ x in l, ∀ p ∉ O, ∀ e,
    S.ζ e ((u x).toFun (ψ x p)) = 0 ∨ |y x e (ψ x p) - g e p| ≤ r)
include h hR hJ hσ hδ hδ' hε hμ hs hy hyB hu hd hK huK hμu ht hv hk hss hgB hg hyg

/-- **Limits of curves** are steady if their coefficients tend to functions that are constant on the
sheets. -/
theorem isSteady_of_isCurveLimit : S.IsSteady R₀ μ 𝒜 n ε η t v k₀ s₀ g := by
  have hb : Tendsto (fun x => (τ x, (⟨u x, ψ x⟩ : Σ v' : BareMap L, v.carrier → v'.carrier))) l
    (𝓝 t ×ˢ nearly (σ t) (J t) v P) := hv.tendsto
  have hs₀ : s₀ ∈ Icc (0 : ℝ) 1 := isClosed_Icc.mem_of_tendsto hss (.of_forall hs)
  have ha (e) : Continuous fun p => S.a e (v.toFun p) :=
    (S.isWindowSystem.isWeight e).continuous_left.comp v.continuous_toFun
  have hB0 (e) (p : v.carrier) : 0 ≤ S.bound := (abs_nonneg _).trans (hgB e p)
  have hβg (e) (p : v.carrier) := S.abs_mul_le e (v.toFun p) (hgB e p)
  -- smooth coefficients on the domain of the limit
  have h1 (e) : ∃ b : v.carrier → ℝ, (∀ p, |b p| ≤ 1) ∧
      (∀ p, S.a e (v.toFun p) ≤ -63 / 16 → b p = 1) ∧
        ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ fun p => b p * g e p := by
    obtain ⟨b, hb0, hb1, hb⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) (𝓡∂ 2)
      (isClosed_le continuous_const (ha e)) (isClosed_le (ha e) continuous_const)
      (disjoint_left.2 fun p (h1 : -31 / 8 ≤ S.a e (v.toFun p))
        (h2 : S.a e (v.toFun p) ≤ -63 / 16) => by linarith)
    exact ⟨b, fun p => abs_le.2 ⟨by linarith [(hb p).1], (hb p).2⟩, fun p hp => hb1 hp,
      contMDiff_mul_of_eventually_eq (ha e) b.contMDiff (by norm_num) (fun p hp => hb0 hp) (hg e)⟩
  choose b hb0 hb1 hb2 using h1
  have hv' := h.isNearCurve_mixedBranch hR hJ hσ hδ hδ' hε hu hK huK hμu ht hv hk hs₀ hss
    (y₀ := fun p e => b e p * g e p)
    (contMDiff_pi_space.2 hb2) (fun p e => by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hb0 _ _)).trans (hgB e p))
    fun O hO hPO r hr => by
      filter_upwards [hyg O hO hPO r hr, eventually_all.2 fun e => hb.eventually
        (Sheets.eventually_isNear (S.isWindowSystem.isWeight e).continuous_left hO hPO
          (by norm_num : (0 : ℝ) < 1 / 16))] with x h1 h2 p hp e
      by_cases h3 : S.ζ e ((u x).toFun (ψ x p)) = 0
      · exact .inl (S.template_eq_zero e _ h3)
      · have h4 := abs_le.1 ((h2 e).abs_sub_le p hp)
        have h5 : S.a e (v.toFun p) ≤ -63 / 16 := by
          linarith [S.isWindowSystem.le e _ h3, show S.a e ((u x).toFun (ψ x p)) -
            S.a e (v.toFun p) ≥ -(1 / 16) from h4.1]
        rw [hb1 e p h5, one_mul]
        exact .inr ((h1 p hp e).resolve_left h3)
  have hv'' : v.IsHolomorphic fun p => Λ.mixedBranch R₀ D S.template t v k₀ s₀
      (fun e => S.β e (v.toFun p) * g e p) p := by
    refine (isHolomorphic_congr fun p => ?_).1 hv'.isHolomorphic
    have h1 : ∑ e, (b e p * g e p) • S.template e (v.toFun p) =
        ∑ e, (S.β e (v.toFun p) * g e p) • S.template e (v.toFun p) := by
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases h2 : S.ζ e (v.toFun p) = 0
      · rw [S.template_eq_zero e _ h2, smul_zero, smul_zero]
      · have h3 := S.isWindowSystem.le e _ h2
        rw [hb1 e p (h3.trans (by norm_num)), S.eq_one e _ h3]
    exact congrArg (mixedStructure (E := E) _ _ _ · s₀) h1
  have hd' : Tendsto (fun x => Sheets.sqDist S.ζ (μ (τ x) (u x)) (y x)
      (fun e p => s x * S.f (τ x) (u x) (k x) e p)) l (𝓝 (Sheets.sqDist S.ζ (μ t v)
        (fun e p => S.β e (v.toFun p) * g e p) fun e p => s₀ * S.f t v k₀ e p)) := by
    refine tendsto_finsetSum _ fun e _ => ?_
    have hζ (w : BareMap L) : Continuous fun p => S.ζ e (w.toFun p) :=
      (S.isWindowSystem.continuous e).comp w.continuous_toFun
    have hβv := (S.contMDiff_mul hv''.1 e (hg e)).continuous
    have hf := S.isBranchFunction
    have hsf {c b : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (hb : |b| ≤ S.bound) : |c * b| ≤ S.bound := by
      rw [abs_mul, abs_of_nonneg hc.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hc.2).trans hb
    have hAB {b b' : ℝ} (hb : |b| ≤ S.bound) (hb' : |b'| ≤ S.bound) : |b - b'| ≤ 2 * S.bound :=
      (abs_sub b b').trans (by linarith)
    refine hμ.tendsto_integral hb (B := (2 * S.bound) ^ 2)
      (f := fun x p => S.ζ e ((u x).toFun p) * (y x e p - s x * S.f (τ x) (u x) (k x) e p) ^ 2)
      (g := fun p => S.ζ e (v.toFun p) * (S.β e (v.toFun p) * g e p - s₀ * S.f t v k₀ e p) ^ 2)
      (fun x => (hζ _).mul (((hy x e).sub ((hf.continuous _ _ _ _).const_mul _)).pow 2))
      (.of_forall fun x p => ?_)
      ((hζ _).mul ((hβv.sub ((hf.continuous _ _ _ _).const_mul _)).pow 2))
      fun O hO hPO r hr => ?_
    · have h1 := hAB (hyB x e p) (hsf (hs x) (hf.abs_le (τ x) (u x) (k x) e p))
      rw [abs_mul, abs_of_nonneg (S.isWindowSystem.mem_Icc e _).1,
        abs_of_nonneg (sq_nonneg (_ - _))]
      exact (mul_le_of_le_one_left (sq_nonneg _) (S.isWindowSystem.mem_Icc e _).2).trans
        (sq_le_sq.2 (h1.trans (le_abs_self _)))
    · obtain ⟨r₁, hr₁, hr₁'⟩ : ∃ r₁ > 0, 0 ≤ S.bound →
          r₁ * (2 + 2 * S.bound) * (4 * S.bound ^ 2 + 4 * S.bound) ≤ r := by
        have h1 : 0 ≤ (2 + 2 * |S.bound|) * (4 * S.bound ^ 2 + 4 * |S.bound|) := by positivity
        refine ⟨r / ((2 + 2 * |S.bound|) * (4 * S.bound ^ 2 + 4 * |S.bound|) + 1), by positivity,
          fun h2 => ?_⟩
        rw [abs_of_nonneg h2] at h1 ⊢
        rw [mul_assoc, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        nlinarith
      filter_upwards [hyg O hO hPO r₁ hr₁, hb.eventually (Sheets.eventually_isNear
        (S.isWindowSystem.continuous e) hO hPO hr₁), hb.eventually (Sheets.eventually_isNear
        (S.contMDiff e).continuous hO hPO hr₁), hf.convergesOff hb hk e O hO hPO r₁ hr₁,
        hss.eventually (Metric.closedBall_mem_nhds s₀ hr₁)] with x h1 h2 h3 h4 h5 p hp
      have h0 := hB0 e p
      refine (abs_mul_sq_sub_le (S.isWindowSystem.mem_Icc e _)
        (hAB (hyB x e _) (hsf (hs x) (hf.abs_le (τ x) (u x) (k x) e _)))
        (hAB (hβg e p) (hsf hs₀ (hf.abs_le t v k₀ e p))) ((h2.abs_sub_le p hp).trans ?_) ?_).trans
          (hr₁' h0)
      · nlinarith
      · refine or_iff_not_imp_left.2 fun h6 => ?_
        have h7 := abs_le.1 ((h1 p hp e).resolve_left h6)
        have h8 : |(1 - S.β e (v.toFun p)) * g e p| ≤ r₁ * S.bound := by
          rw [abs_mul, ← S.eq_one e _ (S.isWindowSystem.le e _ h6)]
          exact mul_le_mul (h3.abs_sub_le p hp) (hgB e p) (abs_nonneg _) hr₁.le
        have h9 : |s x * (S.f (τ x) (u x) (k x) e (ψ x p) - S.f t v k₀ e p)| ≤ r₁ := by
          rw [abs_mul, abs_of_nonneg (hs x).1]
          exact (mul_le_of_le_one_left (abs_nonneg _) (hs x).2).trans (h4 p hp)
        have h10 : |(s x - s₀) * S.f t v k₀ e p| ≤ r₁ * S.bound := by
          rw [abs_mul]
          exact mul_le_mul ((Real.dist_eq _ _).symm.trans_le h5) (hf.abs_le _ _ _ _ _)
            (abs_nonneg _) hr₁.le
        have h8 := abs_le.1 h8
        have h9 := abs_le.1 h9
        have h10 := abs_le.1 h10
        exact abs_le.2 ⟨by linarith, by linarith⟩
  have h1 (p x) := h.mixedBranch_mul_self hR hJ hσ hδ hδ' ht v k₀ hs₀ (hβg · p) p x
  exact ⟨hs₀, hgB, hg, le_of_tendsto hd' (.of_forall hd), ht, fun p x => (h1 p x).1,
    fun p => isWithin_mono (hσ t) (by positivity) hε (h1 p _).2, hv'', hv'.le_eulerCharacteristic,
    hv'.exists_hasClass⟩

end Limit

end SheetSystem

end BareCurves
