/-
Weights for means over sheets, as functions of the map.
-/
import Canon.Lemmas.BareCurves.Exact.MeanLabels

/-!
# Weights for the means over sheets

## Main definitions

* `BareCurves.share`: multiples of numbers with a given sum.
* `BareCurves.SheetSystem.weight`: the weights of the parameters.

## Main result

* `BareCurves.SheetSystem.exists_forall_one_le_sum_weight`: at the curves for the combinations of
  means only parameters with gaps have a weight.
-/

open AlgebraicTopology Filter Manifold MeasureTheory Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

section Shares

variable {T : Type*} (I : Finset T) (x : ℝ) (q : T → ℝ)

/-- **Shares**: multiples of the numbers `q j`, with sum one unless `x` or the sum of these numbers
is small. -/
def share (j : T) : ℝ :=
  max 0 (min 1 (min (4 * x - 1) (4 * ∑ j ∈ I, q j - 1))) * (q j / max (1 / 4) (∑ j ∈ I, q j))

variable {I x q}

theorem share_nonneg (hq : ∀ j, 0 ≤ q j) (j : T) : 0 ≤ share I x q j :=
  mul_nonneg (le_max_left _ _) (div_nonneg (hq j) (by positivity))

theorem sum_share : ∑ j ∈ I, share I x q j =
    max 0 (min 1 (min (4 * x - 1) (4 * ∑ j ∈ I, q j - 1))) := by
  simp only [share]
  rw [← Finset.mul_sum, ← Finset.sum_div]
  rcases le_total (∑ j ∈ I, q j) (1 / 4) with h | h
  · rw [max_eq_left, zero_mul]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (by linarith))
  · rw [max_eq_right h, div_self (by linarith), mul_one]

theorem sum_share_mem_Icc : ∑ j ∈ I, share I x q j ∈ Icc (0 : ℝ) 1 := by
  rw [sum_share]
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem sum_share_eq_one (hx : 1 / 2 ≤ x) (hq : 1 / 2 ≤ ∑ j ∈ I, q j) :
    ∑ j ∈ I, share I x q j = 1 := by
  rw [sum_share, min_eq_left (le_min (by linarith) (by linarith)), max_eq_right zero_le_one]

theorem share_eq_zero (hx : x ≤ 1 / 4) (j : T) : share I x q j = 0 := by
  rw [share, max_eq_left, zero_mul]
  exact (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith))

theorem share_ne_zero {j : T} (h : share I x q j ≠ 0) : q j ≠ 0 := fun h' =>
  h (by rw [share, h', zero_div, mul_zero])

end Shares

namespace SheetSystem

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}
  {J J₀ : ℝ → EndoField E X} {m₀ : ℕ}

section General

variable {L : Set X} {Λ : Family σ J J₀ L} {D : Labels σ J L Λ.number (Fin m₀ → ℝ)}
  (S : SheetSystem Λ D) {μ : ℝ → ∀ u : BareMap L, Measure u.carrier}

/-- **Continuous functions of maps** that are zero if, and nearly only if, there are gaps. -/
theorem exists_gapFunctions (hμ : HasLimits σ J μ) : ∃ G : S.Parameter → ℝ → BareMap L → ℝ,
    (∀ j, IsMapContinuous σ J L (G j)) ∧ (∀ j t u, 0 ≤ G j t u) ∧
    (∀ j t u, (∀ e, Sheets.HasGap (S.a e) (S.κ e) μ (j.1 e).1 (-3) ((j.1 e).2 / 8) (j.1 e).2 t u) →
      G j t u = 0) ∧
    ∀ j t u, (μ t u).IsOpenPosMeasure → G j t u = 0 → ∀ e, Sheets.HasGap (S.a e) (S.κ e) μ
      (j.1 e).1 (-7 / 2) ((j.1 e).2 / 4) ((j.1 e).2 / 2) t u := by
  choose F hF hF0 hF1 hF2 using fun (j : S.Parameter) e => Sheets.exists_gapFunction
    (S.isWindowSystem.isWeight e) (S.isWindowSystem.isWindow e) hμ (j.1 e).1 (-3) ((j.1 e).2 / 8)
      (j.1 e).2
  refine ⟨fun j t u => ∑ e, F j e t u, fun j t u P => tendsto_finsetSum _ fun e _ => hF j e t u P,
    fun j t u => Finset.sum_nonneg fun e _ => hF0 j e t u, fun j t u h =>
      Finset.sum_eq_zero fun e _ => hF1 j e t u (h e), fun j t u hμ h e => ?_⟩
  have hj := j.2 e
  exact hF2 j e t u hμ ((Finset.sum_eq_zero_iff_of_nonneg fun e _ => hF0 j e t u).1 h e
    (Finset.mem_univ e)) _ (by norm_num) _ _ (by linarith) (by linarith)

variable (μ) in
/-- **The weights of the parameters** at the map `u`: one if they are good, and zero if they are far
from it. -/
def weight (G : S.Parameter → ℝ → BareMap L → ℝ) (r N t : ℝ) (u : BareMap L) (j : S.Parameter) :
    ℝ :=
  Sheets.cutoff (N * G j t u) *
    Sheets.cutoff (Sheets.variance S.a S.κ S.ζ μ S.f j.1 t u / (4 * r))

variable {S} {G : S.Parameter → ℝ → BareMap L → ℝ} {r N t : ℝ} {u : BareMap L} {j : S.Parameter}

theorem weight_nonneg : 0 ≤ S.weight μ G r N t u j :=
  mul_nonneg (Sheets.cutoff_nonneg _) (Sheets.cutoff_nonneg _)

theorem mul_lt_of_weight_ne_zero (h : S.weight μ G r N t u j ≠ 0) : N * G j t u < 1 / 2 := by
  by_contra! h'
  exact left_ne_zero_of_mul h (Sheets.cutoff_eq_zero h')

theorem variance_lt_of_weight_ne_zero (hr : 0 < r) (h : S.weight μ G r N t u j ≠ 0) :
    Sheets.variance S.a S.κ S.ζ μ S.f j.1 t u < 2 * r := by
  by_contra! h'
  refine right_ne_zero_of_mul h (Sheets.cutoff_eq_zero ?_)
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- Good parameters have the weight one. -/
theorem weight_eq_one (hr : 0 < r) (h : S.IsGood μ r j t u) (hG : G j t u = 0) :
    S.weight μ G r N t u j = 1 := by
  rw [weight, hG, mul_zero, Sheets.cutoff_eq_one (by norm_num), one_mul]
  refine Sheets.cutoff_eq_one ?_
  rw [div_le_iff₀ (by positivity)]
  linarith [h.variance_lt]

/-- The weights are continuous functions of maps. -/
theorem isMapContinuous_weight (hμ : HasLimits σ J μ) (hD : Λ.IsLabelledBy D)
    (hσ : ∀ t, (σ t).IsTamed (J t)) (hG : IsMapContinuous σ J L (G j)) (r N : ℝ) :
    IsMapContinuous σ J L fun t u => S.weight μ G r N t u j := fun t u P =>
  (Sheets.uniformContinuous_cutoff.continuous.tendsto _).comp ((hG t u P).const_mul N) |>.mul
    ((Sheets.uniformContinuous_cutoff.continuous.tendsto _).comp ((Sheets.isMapContinuous_variance
      S.isWindowSystem hμ S.isBranchFunction hD hσ j.2 t u P).div_const (4 * r)))

/-- So are their shares. -/
theorem isMapContinuous_share (hμ : HasLimits σ J μ) (hD : Λ.IsLabelledBy D)
    (hσ : ∀ t, (σ t).IsTamed (J t)) (hG : ∀ j, IsMapContinuous σ J L (G j))
    {ρ : ℝ → BareMap L → ℝ} (hρ : IsMapContinuous σ J L ρ) (r N : ℝ) (I : Finset S.Parameter)
    (j : S.Parameter) :
    IsMapContinuous σ J L fun t u => share I (ρ t u) (S.weight μ G r N t u) j := by
  intro t u P
  have h1 (j : S.Parameter) := isMapContinuous_weight hμ hD hσ (hG j) r N t u P
  have h2 := tendsto_finsetSum I fun j _ => h1 j
  exact (tendsto_const_nhds.max (tendsto_const_nhds.min ((((hρ t u P).const_mul 4).sub_const 1).min
    ((h2.const_mul 4).sub_const 1)))).mul ((h1 j).div (tendsto_const_nhds.max h2)
      (lt_max_of_lt_left (by norm_num)).ne')

end General

variable [FiniteDimensional ℝ E] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X} {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {w : X → V}
  {Λ : Family σ J J₀ (range i)} {D : Labels σ J (range i) Λ.number (Fin m₀ → ℝ)}
  {S : SheetSystem Λ D} {R₀ : Fin m₀ → EndoField E X}
  {μ : ℝ → ∀ u : BareMap (range i), Measure u.carrier} {δ ε r : ℝ} {K : Set X} {n m : ℤ}
  {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} [T2Space X]

/-- **Exact weights.**  For large `N` the weights at the curves for their combinations of means are
those of parameters with gaps, and their sum is not small. -/
theorem exists_forall_one_le_sum_weight (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    (hi : ∀ t, (σ t).IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i))
    (hJ : ∀ t, IsAlmostComplexStructure (J t)) (hσ : ∀ t, (σ t).IsTamed (J t))
    (hμ : HasLimits σ J μ) (h : Λ.IsNear R₀ D δ)
    (hR : IsSmallTemplate σ J (range i) S.template S.bound δ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 100)
    (hε : 20 * δ ≤ ε) (hK : IsCompact K) (hε' : IsCurveScale σ J 𝒜 n K ε)
    (hμ' : ∀ t (u : BareMap (range i)), ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun →
      (∀ p, 0 ≤ areaDensity (σ t) u p) → IsAreaMeasure u (σ t) (μ t u))
    {ρ : ℝ → BareMap (range i) → ℝ} (hρ : IsMapContinuous σ J (range i) ρ)
    (hm : ∀ t u k s g, S.IsSteady R₀ μ 𝒜 n ε (2 * r) t u k s g → 1 / 4 ≤ ρ t u →
      eulerCharacteristic u.carrier ≤ m) {I : Finset S.Parameter} (hI : I.Nonempty)
    (hI' : ∀ t u k s g, S.IsSteady R₀ μ 𝒜 n ε (2 * r) t u k s g → 1 / 4 ≤ ρ t u →
      eulerCharacteristic u.carrier = m → Nonempty u.carrier → ∃ j ∈ I, S.IsGood μ r j t u)
    (hr : 0 < r) {G : S.Parameter → ℝ → BareMap (range i) → ℝ}
    (hG : ∀ j, IsMapContinuous σ J (range i) (G j)) (hGnn : ∀ j t u, 0 ≤ G j t u)
    (hG0 : ∀ j t u, (∀ e, Sheets.HasGap (S.a e) (S.κ e) μ (j.1 e).1 (-3) ((j.1 e).2 / 8) (j.1 e).2
      t u) → G j t u = 0)
    (hG1 : ∀ j t u, (μ t u).IsOpenPosMeasure → G j t u = 0 → ∀ e, Sheets.HasGap (S.a e) (S.κ e) μ
      (j.1 e).1 (-7 / 2) ((j.1 e).2 / 4) ((j.1 e).2 / 2) t u) :
    ∃ N > 0, ∀ t u k, IsNearCurve σ J 𝒜 n ε t u (fun p => Λ.mixedBranch R₀ D S.template t u k
        (∑ j ∈ I, share I (ρ t u) (S.weight μ G r N t u) j)
        (fun e => S.combination μ I (share I (ρ t u) (S.weight μ G r N t u)) t u k e p) p) →
      1 / 4 ≤ ρ t u → eulerCharacteristic u.carrier = m →
        1 ≤ ∑ j ∈ I, S.weight μ G r N t u j ∧ ∀ j ∈ I, 1 ≤ N * G j t u ∨ ∀ e, Sheets.HasGap (S.a e)
          (S.κ e) μ (j.1 e).1 (-7 / 2) ((j.1 e).2 / 4) ((j.1 e).2 / 2) t u := by
  by_contra! hcon
  choose t u k hu hρu hχ hbad using fun x : ULift.{1} ℕ => hcon (x.down + 1) (by positivity)
  let α (x : ULift.{1} ℕ) : S.Parameter → ℝ :=
    share I (ρ (t x) (u x)) (S.weight μ G r (x.down + 1) (t x) (u x))
  have hα (x j) : 0 ≤ α x j := share_nonneg (fun _ => weight_nonneg) j
  have hα1 (x) : ∑ j ∈ I, α x j ≤ 1 := sum_share_mem_Icc.2
  have hsum (x) (h : ∃ j ∈ I, S.IsGood μ r j (t x) (u x)) :
      1 ≤ ∑ j ∈ I, S.weight μ G r (x.down + 1) (t x) (u x) j := by
    obtain ⟨j, hj, h⟩ := h
    have h1 : S.weight μ G r (x.down + 1) (t x) (u x) j = 1 :=
      weight_eq_one hr h (hG0 _ _ _ h.hasGap)
    exact h1.symm.trans_le (Finset.single_le_sum
      (f := S.weight μ G r (x.down + 1) (t x) (u x)) (fun _ _ => weight_nonneg) hj)
  have hne (x) : Nonempty (u x).carrier := by
    by_contra hx
    have := not_nonempty_iff.1 hx
    obtain ⟨j, hj⟩ := hI
    obtain ⟨j', hj', -, e, he⟩ := hbad x (hsum x ⟨j, hj, fun e p => isEmptyElim p, by
      simpa [Sheets.variance, Sheets.sqDist, (μ (t x) (u x)).eq_zero_of_isEmpty] using hr⟩)
    exact he fun p => isEmptyElim p
  let l : Ultrafilter (ULift.{1} ℕ) := Ultrafilter.of (map ULift.up atTop)
  have hl : Tendsto (fun x : ULift.{1} ℕ => (x.down + 1 : ℝ)) l atTop := by
    have h1 : Tendsto (fun n : ℕ => (n + 1 : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    exact Tendsto.mono_left (tendsto_map'_iff.2 h1) (Ultrafilter.of_le _)
  obtain ⟨t₀, v, P, ψ, k₀, α₀, hv, hαα, hpos, hst⟩ := exists_isCurveLimit_combination h hR hJ hσ hδ
    hδ' hε hK hε' hμ hμ' l hα hα1 (by positivity : 0 ≤ 2 * r) (fun x j _ hj =>
      (variance_lt_of_weight_ne_zero hr (share_ne_zero hj)).le) hu
  have hb := hv.tendsto
  -- parameters without gaps at the limit have no weight
  have hGv (j : S.Parameter) (hj : 0 < G j t₀ v) :
      ∀ᶠ x in l, 1 ≤ (x.down + 1) * G j (t x) (u x) := by
    filter_upwards [((hG j t₀ v P).comp hb).eventually (lt_mem_nhds (half_lt_self hj)),
      hl.eventually_ge_atTop (2 / G j t₀ v)] with x h1 h2
    calc (1 : ℝ) = 2 / G j t₀ v * (G j t₀ v / 2) := by field_simp
      _ ≤ _ := mul_le_mul h2 (le_of_lt h1) (half_pos hj).le (by positivity)
  have hgap (j) (hj : j ∈ I) (hj' : α₀ j ≠ 0) : G j t₀ v = 0 := by
    by_contra hGj
    refine hj' (tendsto_nhds_unique (hαα j hj) (tendsto_const_nhds.congr' ?_))
    filter_upwards [hGv j ((hGnn j t₀ v).lt_of_ne' hGj)] with x hx
    by_contra hx'
    linarith [mul_lt_of_weight_ne_zero (share_ne_zero (Ne.symm hx'))]
  have hvs := hst fun j hj hj' => hG1 j t₀ v hpos (hgap j hj hj')
  have hρv : 1 / 4 ≤ ρ t₀ v := ge_of_tendsto ((hρ t₀ v P).comp hb) (.of_forall hρu)
  have hvm : eulerCharacteristic v.carrier = m := by
    obtain ⟨x, hx, -⟩ := hv.eventually_hasClass.exists
    exact (hm _ _ _ _ _ hvs hρv).antisymm ((hχ x).symm.trans_le hx)
  have hvne : Nonempty v.carrier := by
    obtain ⟨x, hx⟩ := (hb.eventually (Sheets.eventually_isNear (continuous_const (y := (0 : ℝ)))
      isOpen_univ (subset_univ _) one_pos)).exists
    exact (hx.exists_abs_sub_le (hne x).some (by simp)).nonempty
  obtain ⟨j, hj, hjv⟩ := hI' _ _ _ _ _ hvs hρv hvm hvne
  have h1 : ∀ j ∈ I, ∀ᶠ x in l, 1 ≤ (x.down + 1) * G j (t x) (u x) ∨ ∀ e,
      Sheets.HasGap (S.a e) (S.κ e) μ (j.1 e).1 (-7 / 2) ((j.1 e).2 / 4) ((j.1 e).2 / 2) (t x)
        (u x) := fun j _ => by
    rcases (hGnn j t₀ v).eq_or_lt with hGj | hGj
    · filter_upwards [hb.eventually (eventually_all.2 fun e =>
        (hG1 j t₀ v hpos hGj.symm e).eventually hw hJ hσ hi hc (S.isWindowSystem.isWeight e)
          (S.isWindowSystem.isWindow e) hμ P)] with x hx
      exact .inr fun e => hx e (hvm.trans_le (hχ x).ge)
    · exact (hGv j hGj).mono fun x => .inl
  obtain ⟨x, h2, h3⟩ := ((hb.eventually (hjv.eventually hw hi hc hJ hσ hμ h.isLabelledBy P)).and
    ((Filter.eventually_all_finset I).2 h1)).exists
  obtain ⟨j', hj', h4, e, he⟩ := hbad x (hsum x ⟨j, hj, h2 (hvm.trans_le (hχ x).ge)⟩)
  exact (h3 j' hj').elim (not_le.2 h4) fun h5 => he (h5 e)

end SheetSystem

end BareCurves
