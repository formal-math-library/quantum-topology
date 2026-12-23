import Canon.Lemmas.BareCurves.Sheets.Stable
import Canon.Lemmas.BareCurves.Sheets.PointIntegral

/-!
# Integrals over several points that depend continuously on a bare map

Let functions of two points of the domain of a bare map depend continuously on the map. Then so do
the integrals of their functions over several points.

## Main result

* `BareCurves.Sheets.tendsto_pointIntegral`
-/

open Filter Manifold MeasureTheory Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves.Sheets

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {L : Set X}

/-- The functions `F t v` of `n` points of the domain of `v` depend continuously on the map `v`. -/
private structure IsStableOn (σ : ℝ → SymplecticForm 𝓘(ℝ, E) X) (J : ℝ → EndoField E X) {n : ℕ}
    (F : ℝ → ∀ v : BareMap L, (Fin n → v.carrier) → ℝ) : Prop where
  continuous : ∀ t v, Continuous (F t v)
  exists_abs_le : ∀ (t : ℝ) (u : BareMap L) (P : Finset u.carrier), ∃ B,
    ∀ᶠ q in 𝓝 t ×ˢ nearly (σ t) (J t) u P, ∀ x, |F q.1 q.2.1 x| ≤ B
  tendsto : ∀ (t : ℝ) (u : BareMap L) (P : Finset u.carrier) (O : Set u.carrier), IsOpen O →
    ↑P ⊆ O → ∀ ε > 0, ∀ᶠ q in 𝓝 t ×ˢ nearly (σ t) (J t) u P, ∀ p : Fin n → u.carrier,
      (∀ i, p i ∉ O) → |F q.1 q.2.1 (fun i => q.2.2 (p i)) - F t u p| ≤ ε

variable {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J : ℝ → EndoField E X}

/-- Functions of stable functions of two points. -/
private theorem isStableOn_comp {m : ℕ} {k : Fin m → ℝ → ∀ v : BareMap L, v.carrier → v.carrier → ℝ}
    (hk : ∀ l, IsStable σ J (k l)) {n : ℕ} {Φ : (Fin n → Fin n → Fin m → ℝ) → ℝ}
    (hΦ : Continuous Φ) : IsStableOn σ J fun t (v : BareMap L) (p : Fin n → v.carrier) =>
      Φ fun i j l => k l t v (p i) (p j) := by
  have hc (t : ℝ) (v : BareMap L) : Continuous fun p : Fin n → v.carrier =>
      Φ fun i j l => k l t v (p i) (p j) :=
    hΦ.comp (continuous_pi fun i => continuous_pi fun j => continuous_pi fun l =>
      ((hk l).continuous t v).comp
        (by fun_prop : Continuous fun p : Fin n → v.carrier => (p i, p j)))
  refine ⟨hc, fun t u P => ?_, fun t u P O hO hP ε hε => ?_⟩
  · choose B hB using fun l => (hk l).exists_abs_le t u P
    obtain ⟨C, hC⟩ := (isCompact_univ_pi fun _ : Fin n => isCompact_univ_pi fun _ : Fin n =>
      isCompact_univ_pi fun l => isCompact_Icc (a := -B l) (b := B l)).exists_bound_of_continuousOn
        hΦ.continuousOn
    refine ⟨C, (eventually_all.2 hB).mono fun q hq x => hC _ ?_⟩
    exact fun i _ j _ l _ => abs_le.1 (hq l _ _)
  · refine (eventually_forall_abs_sub_le (S := Fin n → u.carrier) (O := {p | ∃ i, p i ∈ O})
      (f := fun q p => Φ fun i j l => k l q.1 q.2.1 (q.2.2 (p i)) (q.2.2 (p j)))
      (g := fun p => Φ fun i j l => k l t u (p i) (p j)) (fun l hl a ha a₀ ha₀ => ?_) hε).mono
        fun q hq p hp => hq p (by simpa using hp)
    have ha₁ (i : Fin n) := ((continuous_apply i).tendsto a₀).comp ha₀
    rw [← sub_self (Φ fun i j l => k l t u (a₀ i) (a₀ j))]
    exact ((hΦ.tendsto _).comp (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j =>
      tendsto_pi_nhds.2 fun l => (hk l).tendsto_apply hl hO hP (fun q h => ha q ⟨i, h⟩)
        (fun q h => ha q ⟨j, h⟩) (ha₁ i) (ha₁ j))).sub (((hc t u).tendsto a₀).comp ha₀)

namespace IsStableOn

variable {n : ℕ}

/-- Stable functions converge along points that converge off the nodes. -/
private theorem tendsto_apply {F : ℝ → ∀ v : BareMap L, (Fin n → v.carrier) → ℝ}
    (hF : IsStableOn σ J F) {t : ℝ} {u : BareMap L} {P : Finset u.carrier}
    {l : Filter (ℝ × Σ v : BareMap L, u.carrier → v.carrier)}
    (hl : l ≤ 𝓝 t ×ˢ nearly (σ t) (J t) u P) {O : Set u.carrier} (hO : IsOpen O) (hP : ↑P ⊆ O)
    {a : (ℝ × Σ v : BareMap L, u.carrier → v.carrier) → Fin n → u.carrier} (ha : ∀ q i, a q i ∉ O)
    {a₀ : Fin n → u.carrier} (ha₀ : Tendsto a l (𝓝 a₀)) :
    Tendsto (fun q => F q.1 q.2.1 fun i => q.2.2 (a q i)) l (𝓝 (F t u a₀)) := by
  have h1 : Tendsto (fun q => F q.1 q.2.1 (fun i => q.2.2 (a q i)) - F t u (a q)) l (𝓝 0) :=
    Metric.tendsto_nhds.2 fun ε hε => by
      filter_upwards [hl (hF.tendsto t u P O hO hP (ε / 2) (half_pos hε))] with q hq
      rw [Real.dist_0_eq_abs]
      exact (hq _ (ha q)).trans_lt (half_lt_self hε)
  simpa using h1.add (((hF.continuous t u).tendsto a₀).comp ha₀)

/-- **Integrals over one point** of stable functions are stable. -/
private theorem integral {μ : ℝ → ∀ u : BareMap L, Measure u.carrier} (hμ : HasLimits σ J μ)
    {F : ℝ → ∀ v : BareMap L, (Fin (n + 1) → v.carrier) → ℝ} (hF : IsStableOn σ J F) :
    IsStableOn σ J fun t v (p : Fin n → v.carrier) => ∫ z, F t v (Fin.cons z p) ∂μ t v := by
  have hfin := hμ.1
  have h1 (t : ℝ) (v : BareMap L) :
      Continuous fun x : (Fin n → v.carrier) × v.carrier => F t v (Fin.cons x.2 x.1) :=
    (hF.continuous t v).comp
      (Continuous.finCons (A := fun _ => v.carrier) continuous_snd continuous_fst)
  have h2 (t : ℝ) (v : BareMap L) : Continuous fun p : Fin n → v.carrier =>
      ∫ z, F t v (Fin.cons z p) ∂μ t v := by
    have : SecondCountableTopology (EuclideanHalfSpace 2) :=
      inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
    have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) v.carrier
    simpa using continuous_parametric_integral_of_continuous (μ := μ t v) (h1 t v) isCompact_univ
  -- the integrands are bounded
  have h3 (t : ℝ) (u : BareMap L) (P : Finset u.carrier) : ∃ B,
      (∀ᶠ q in 𝓝 t ×ˢ nearly (σ t) (J t) u P, ∀ x, |F q.1 q.2.1 x| ≤ B) ∧ ∀ x, |F t u x| ≤ B := by
    obtain ⟨B₁, hB₁⟩ := hF.exists_abs_le t u P
    obtain ⟨B₂, hB₂⟩ := isCompact_univ.exists_bound_of_continuousOn (hF.continuous t u).continuousOn
    exact ⟨max B₁ B₂, hB₁.mono fun q h x => (h x).trans (le_max_left _ _),
      fun x => (hB₂ x (mem_univ _)).trans (le_max_right _ _)⟩
  refine ⟨h2, fun t u P => ?_, fun t u P O hO hP ε hε => ?_⟩
  · obtain ⟨B, hB, -⟩ := h3 t u P
    have h4 := hμ.2 t u P tendsto_id (fun _ _ => 1) (fun _ => 1) 1 (fun _ => measurable_const)
      (by simp) (by simp) continuousOn_const fun O _ _ ε hε => .of_forall fun q p _ => by
        simpa using hε.le
    simp only [integral_const, smul_eq_mul, mul_one] at h4
    refine ⟨|B| * ((μ t u).real univ + 1), ?_⟩
    filter_upwards [hB, h4.eventually_le_const (lt_add_one _)] with q h5 h6 x
    exact (norm_integral_le_of_norm_le_const (f := fun z => F q.1 q.2.1 (Fin.cons z x))
      (.of_forall fun z => (h5 _).trans (le_abs_self B))).trans
        (mul_le_mul_of_nonneg_left h6 (abs_nonneg B))
  · obtain ⟨B, hB, hB'⟩ := h3 t u P
    have hclip {x : ℝ} (hx : |x| ≤ B) : max (-|B|) (min |B| x) = x := by
      have hx' := abs_le.1 (hx.trans (le_abs_self B))
      rw [min_eq_right hx'.2, max_eq_right hx'.1]
    refine (eventually_forall_abs_sub_le (S := Fin n → u.carrier) (O := {p | ∃ i, p i ∈ O})
      (f := fun q p => ∫ z, F q.1 q.2.1 (Fin.cons z fun i => q.2.2 (p i)) ∂μ q.1 q.2.1)
      (g := fun p => ∫ z, F t u (Fin.cons z p) ∂μ t u) (fun l hl a ha a₀ ha₀ => ?_) hε).mono
        fun q hq p hp => hq p (by simpa using hp)
    have h4 := hμ.2 t u P (tendsto_id'.2 hl) (fun q z => max (-|B|) (min |B|
      (F q.1 q.2.1 (Fin.cons z fun i => q.2.2 (a q i))))) (fun z => F t u (Fin.cons z a₀)) |B|
      (fun q => (continuous_const.max (continuous_const.min ((h1 q.1 q.2.1).comp
        (.prodMk_right fun i => q.2.2 (a q i))))).measurable)
      (fun q x => abs_le.2 ⟨le_max_left _ _, max_le (neg_le_self (abs_nonneg B)) (min_le_left _ _)⟩)
      (fun p => (hB' _).trans (le_abs_self B))
      ((h1 t u).comp (.prodMk_right a₀)).continuousOn fun O' hO' hP' ε' hε' =>
        eventually_forall_abs_sub_le (fun l' hl' b hb b₀ hb₀ => ?_) hε'
    · have h5 := ((h2 t u).tendsto a₀).comp ha₀
      rw [← sub_self (∫ z, F t u (Fin.cons z a₀) ∂μ t u)]
      refine (h4.congr' ?_).sub h5
      filter_upwards [hl hB] with q hq
      exact integral_congr_ae (.of_forall fun z => hclip (hq _))
    · have h5 := hF.tendsto_apply (hl'.trans hl) (hO.inter hO') (subset_inter hP hP')
        (a := fun q => Fin.cons (b q) (a q)) (fun q => Fin.cases (fun h => hb q h.2)
          fun i h => ha q ⟨i, h.1⟩) (hb₀.finCons (A := fun _ => u.carrier) (ha₀.mono_left hl'))
      have h6 := (tendsto_const_nhds (x := -|B|)).max ((tendsto_const_nhds (x := |B|)).min h5)
      rw [hclip (hB' _)] at h6
      rw [← sub_self (F t u (Fin.cons b₀ a₀))]
      refine (h6.congr fun q => ?_).sub ((((h1 t u).comp (.prodMk_right a₀)).tendsto b₀).comp hb₀)
      exact congrArg (fun x => max (-|B|) (min |B| (F q.1 q.2.1 x)))
        (funext (Fin.cases rfl fun i => rfl))

/-- Integrals of stable functions over all points converge. -/
private theorem tendsto_pointIntegral {μ : ℝ → ∀ u : BareMap L, Measure u.carrier}
    (hμ : HasLimits σ J μ) {F : ℝ → ∀ v : BareMap L, (Fin n → v.carrier) → ℝ}
    (hF : IsStableOn σ J F) (t : ℝ) (u : BareMap L) (P : Finset u.carrier) :
    Tendsto (fun q => pointIntegral (μ q.1 q.2.1) n (F q.1 q.2.1)) (𝓝 t ×ˢ nearly (σ t) (J t) u P)
      (𝓝 (pointIntegral (μ t u) n (F t u))) := by
  induction n with
  | zero =>
    exact (hF.tendsto_apply le_rfl isOpen_univ (subset_univ _) (a := fun _ => Fin.elim0)
      (fun _ i => i.elim0) tendsto_const_nhds).congr fun q =>
        congrArg (F q.1 q.2.1) (Subsingleton.elim _ _)
  | succ n ih => exact ih (hF.integral hμ)

end IsStableOn

/-- **Integrals of functions of stable functions over several points** depend continuously on the
map. -/
theorem tendsto_pointIntegral {μ : ℝ → ∀ u : BareMap L, Measure u.carrier} (hμ : HasLimits σ J μ)
    {m : ℕ} {k : Fin m → ℝ → ∀ v : BareMap L, v.carrier → v.carrier → ℝ}
    (hk : ∀ l, IsStable σ J (k l)) (n : ℕ) {Φ : (Fin n → Fin n → Fin m → ℝ) → ℝ} (hΦ : Continuous Φ)
    (t : ℝ) (u : BareMap L) (P : Finset u.carrier) :
    Tendsto (fun q => pointIntegral (μ q.1 q.2.1) n fun p =>
        Φ fun i j l => k l q.1 q.2.1 (p i) (p j)) (𝓝 t ×ˢ nearly (σ t) (J t) u P)
      (𝓝 (pointIntegral (μ t u) n fun p => Φ fun i j l => k l t u (p i) (p j))) :=
  (isStableOn_comp hk hΦ).tendsto_pointIntegral hμ t u P

end BareCurves.Sheets
