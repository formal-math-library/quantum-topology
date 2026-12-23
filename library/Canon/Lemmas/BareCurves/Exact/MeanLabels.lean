/-
Coefficients that are combinations of means over sheets.
-/
import Canon.Lemmas.BareCurves.Exact.GoodParameters

/-!
# Combinations of means over sheets

Several parameters of the means are used at the same time, with weights that depend on the map.

## Main definition

* `BareCurves.SheetSystem.combination`

## Main result

* `BareCurves.SheetSystem.exists_isCurveLimit_combination`: limits of the curves that have these
  combinations as coefficients.
-/

open AlgebraicTopology Filter Manifold MeasureTheory Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}
  {J J₀ : ℝ → EndoField E X} {L : Set X} {m₀ : ℕ}

namespace SheetSystem

variable {Λ : Family σ J J₀ L} {D : Labels σ J L Λ.number (Fin m₀ → ℝ)} (S : SheetSystem Λ D)
  (μ : ℝ → ∀ u : BareMap L, Measure u.carrier) (I : Finset S.Parameter)

/-- **Combinations of means** over the sheets for several parameters, with the weights `α`. -/
def combination (α : S.Parameter → ℝ) (t : ℝ) (u : BareMap L) (k : Fin Λ.number)
    (e : Fin S.number) (p : u.carrier) : ℝ :=
  ∑ j ∈ I, α j * Sheets.means S.a S.κ S.ζ μ j.1 t u (S.f t u k) e p

variable {S μ I} (hμ : HasLimits σ J μ) {α : S.Parameter → ℝ} (hα : ∀ j, 0 ≤ α j)
  (hα' : ∑ j ∈ I, α j ≤ 1) {t : ℝ} {u : BareMap L} {k : Fin Λ.number}
include hμ

/-- They are smooth. -/
theorem contMDiff_combination (e : Fin S.number) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (S.combination μ I α t u k e) :=
  contMDiff_finsetSum fun j _ => contMDiff_const.mul
    (S.isWindowSystem.contMDiff_means hμ j.2 t (S.isBranchFunction.continuous t u k) e)

include hα hα'

/-- They are bounded. -/
theorem abs_combination_le (e : Fin S.number) (p : u.carrier) :
    |S.combination μ I α t u k e p| ≤ S.bound := by
  have hB := (abs_nonneg _).trans (S.isBranchFunction.abs_le t u k e p)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum fun j _ => ?_)
    ((Finset.sum_mul I α S.bound).symm.trans_le (mul_le_of_le_one_left hB hα')))
  rw [abs_mul, abs_of_nonneg (hα j)]
  exact mul_le_mul_of_nonneg_left
    (S.isWindowSystem.abs_means_le hμ (S.isBranchFunction.abs_le t u k) e p) (hα j)

/-- They are near the functions. -/
theorem sqDist_combination_le {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ j ∈ I, α j ≠ 0 → Sheets.variance S.a S.κ S.ζ μ S.f j.1 t u ≤ η) :
    Sheets.sqDist S.ζ (μ t u) (S.combination μ I α t u k)
      (fun e p => (∑ j ∈ I, α j) * S.f t u k e p) ≤ η := by
  have := hμ.1 t u
  let M (j : S.Parameter) := Sheets.means S.a S.κ S.ζ μ j.1 t u (S.f t u k)
  have hc (j : S.Parameter) (e) : Integrable (fun p => S.ζ e (u.toFun p) *
      (M j e p - S.f t u k e p) ^ 2) (μ t u) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (.of_compactSpace _)
    exact ((S.isWindowSystem.continuous e).comp u.continuous_toFun).mul
      (((S.isWindowSystem.contMDiff_means hμ j.2 t (S.isBranchFunction.continuous t u k)
        e).continuous.sub (S.isBranchFunction.continuous t u k e)).pow 2)
  have h0 (k) (f : Fin S.number → u.carrier → ℝ) : 0 ≤ Sheets.sqDist S.ζ (μ t u) f (S.f t u k) :=
    Finset.sum_nonneg fun e _ => integral_nonneg fun p =>
      mul_nonneg (S.isWindowSystem.mem_Icc e _).1 (sq_nonneg _)
  calc _ ≤ ∑ e, ∑ j ∈ I, α j * ∫ p, S.ζ e (u.toFun p) * (M j e p - S.f t u k e p) ^ 2 ∂μ t u := by
        refine Finset.sum_le_sum fun e _ => ?_
        simp only [← integral_const_mul]
        rw [← integral_finsetSum _ fun j _ => (hc j e).const_mul _]
        refine integral_mono_of_nonneg (.of_forall fun p => mul_nonneg
          (S.isWindowSystem.mem_Icc e _).1 (sq_nonneg _))
          (integrable_finsetSum _ fun j _ => (hc j e).const_mul _) (.of_forall fun p => ?_)
        have h1 : S.combination μ I α t u k e p - (∑ j ∈ I, α j) * S.f t u k e p =
            ∑ j ∈ I, α j * (M j e p - S.f t u k e p) := by
          simp only [combination, Finset.sum_mul, mul_sub, Finset.sum_sub_distrib, M]
        have h2 := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul I
          (r := fun j => α j * (M j e p - S.f t u k e p)) (f := α)
          (g := fun j => α j * (M j e p - S.f t u k e p) ^ 2) (fun j _ => hα j)
          (fun j _ => mul_nonneg (hα j) (sq_nonneg _)) fun j _ => le_of_eq (by ring)
        have h3 := h2.trans (mul_le_of_le_one_left (Finset.sum_nonneg fun j _ =>
          mul_nonneg (hα j) (sq_nonneg _)) hα')
        refine ((congrArg (S.ζ e (u.toFun p) * · ^ 2) h1).trans_le (mul_le_mul_of_nonneg_left h3
          (S.isWindowSystem.mem_Icc e _).1)).trans_eq ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ j ∈ I, α j * Sheets.sqDist S.ζ (μ t u) (M j) (S.f t u k) := by
        rw [Finset.sum_comm]
        simp only [Sheets.sqDist, Finset.mul_sum]
    _ ≤ ∑ j ∈ I, α j * η := by
        refine Finset.sum_le_sum fun j hj => ?_
        rcases eq_or_ne (α j) 0 with h1 | h1
        · rw [h1, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left ((Finset.single_le_sum (f := fun k => Sheets.sqDist S.ζ
            (μ t u) (Sheets.means S.a S.κ S.ζ μ j.1 t u (S.f t u k)) (S.f t u k))
            (fun k _ => h0 k _) (Finset.mem_univ k)).trans (h j hj h1)) (hα j)
    _ ≤ η := (Finset.sum_mul I α η).symm.trans_le (mul_le_of_le_one_left hη hα')

omit hα hα'

/-- **They converge** if the weights do. -/
theorem convergesOff_combination {ι : Type 1} {l : Filter ι} {P : Finset u.carrier}
    {b : ι → ℝ × Σ v : BareMap L, u.carrier → v.carrier}
    (hb : Tendsto b l (𝓝 t ×ˢ nearly (σ t) (J t) u P)) {k' : ι → Fin Λ.number}
    (hk : Λ.IsBranchLimit D l t P b k' k) {α' : ι → S.Parameter → ℝ}
    (hα : ∀ j ∈ I, Tendsto (α' · j) l (𝓝 (α j))) (e : Fin S.number) :
    ConvergesOff l P b (fun x => S.combination μ I (α' x) (b x).1 (b x).2.1 (k' x) e)
      (S.combination μ I α t u k e) := by
  have hf := S.isBranchFunction
  refine convergesOff_of_tendsto (contMDiff_combination hμ e).continuous
    fun l' hl O hO hP p hp p₀ hp₀ => tendsto_finsetSum _ fun j hj => ((hα j hj).mono_left hl).mul ?_
  exact ((S.isWindowSystem.convergesOff_means hμ hb j.2
    (g := fun x => S.f (b x).1 (b x).2.1 (k' x)) (g₀ := S.f t u k) (fun x => hf.continuous _ _ _)
    (fun x => hf.abs_le _ _ _) (hf.continuous _ _ _) (hf.convergesOff hb hk) e).mono hl).tendsto
    (S.isWindowSystem.contMDiff_means hμ j.2 t (hf.continuous t u k) e).continuous hO hP hp hp₀

/-- **They are constant on the sheets** if there are gaps. -/
theorem eventually_combination_eq (h : ∀ j ∈ I, α j ≠ 0 → ∀ e, Sheets.HasGap (S.a e) (S.κ e) μ
      (j.1 e).1 (-7 / 2) ((j.1 e).2 / 4) ((j.1 e).2 / 2) t u) (e : Fin S.number) {p : u.carrier}
    (hp : S.a e (u.toFun p) < -7 / 2) :
    ∀ᶠ p' in 𝓝 p, S.combination μ I α t u k e p' = S.combination μ I α t u k e p := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) u.carrier
  have ha := S.isWindowSystem.isWeight e
  obtain ⟨N, ⟨hN, hpN, hNc⟩, hNa⟩ :=
    (LocallyConnectedSpace.open_connected_basis p).mem_iff.1
      ((ha.continuous_left.comp u.continuous_toFun).continuousAt.eventually_lt_const hp)
  filter_upwards [hN.mem_nhds hpN] with p' hp'
  refine Finset.sum_congr rfl fun j hj => ?_
  rcases eq_or_ne (α j) 0 with h1 | h1
  · rw [h1, zero_mul, zero_mul]
  · refine congrArg (α j * ·) (Sheets.sheetMean_eq_of_isPreconnected (j.2 e)
      ((Sheets.isStable_link ha (S.isWindowSystem.isWindow e) hμ _).continuous t u)
      hNc.isPreconnected (fun q hq z hz => h j hj h1 e q z (le_of_lt (hNa hq)) ?_) _ hp' hpN)
    exact (S.isWindowSystem.le e _ hz).trans (by norm_num)

omit hμ

/-- **Curves for combinations of means have limits.**  If there are gaps, the limit is steady. -/
theorem exists_isCurveLimit_combination [FiniteDimensional ℝ E] [T2Space X]
    {R₀ : Fin m₀ → EndoField E X} {δ ε η : ℝ} {K : Set X} {n : ℤ}
    {𝒜 : Set (relativeHomology ℤ (univ : Set X) L (subset_univ L) 2)} (h : Λ.IsNear R₀ D δ)
    (hR : IsSmallTemplate σ J L S.template S.bound δ) (hJ : ∀ t, IsAlmostComplexStructure (J t))
    (hσ : ∀ t, (σ t).IsTamed (J t)) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 100) (hε : 20 * δ ≤ ε)
    (hK : IsCompact K) (hε' : IsCurveScale σ J 𝒜 n K ε) (hμ : HasLimits σ J μ)
    (hμ' : ∀ t (u : BareMap L), ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun →
      (∀ p, 0 ≤ areaDensity (σ t) u p) → IsAreaMeasure u (σ t) (μ t u))
    {ι : Type 1} (l : Ultrafilter ι) {t : ι → ℝ} {u : ι → BareMap L} [∀ x, Nonempty (u x).carrier]
    {k : ι → Fin Λ.number} {α : ι → S.Parameter → ℝ} (hα : ∀ x j, 0 ≤ α x j)
    (hα' : ∀ x, ∑ j ∈ I, α x j ≤ 1) (hη : 0 ≤ η)
    (hαη : ∀ x, ∀ j ∈ I, α x j ≠ 0 → Sheets.variance S.a S.κ S.ζ μ S.f j.1 (t x) (u x) ≤ η)
    (hu : ∀ x, IsNearCurve σ J 𝒜 n ε (t x) (u x) fun p => Λ.mixedBranch R₀ D S.template (t x) (u x)
      (k x) (∑ j ∈ I, α x j) (fun e => S.combination μ I (α x) (t x) (u x) (k x) e p) p) :
    ∃ t₀ v P ψ k₀ α₀, IsCurveLimit σ J ε l t u (fun x p => Λ.mixedBranch R₀ D S.template (t x) (u x)
        (k x) (∑ j ∈ I, α x j) (fun e => S.combination μ I (α x) (t x) (u x) (k x) e p) p)
          t₀ v P ψ ∧ (∀ j ∈ I, Tendsto (α · j) l (𝓝 (α₀ j))) ∧ (μ t₀ v).IsOpenPosMeasure ∧
      ((∀ j ∈ I, α₀ j ≠ 0 → ∀ e, Sheets.HasGap (S.a e) (S.κ e) μ (j.1 e).1 (-7 / 2)
        ((j.1 e).2 / 4) ((j.1 e).2 / 2) t₀ v) → S.IsSteady R₀ μ 𝒜 n ε η t₀ v k₀ (∑ j ∈ I, α₀ j)
          (S.combination μ I α₀ t₀ v k₀)) := by
  obtain ⟨t₀, ht₀, v, P, ψ, hv⟩ := hε'.exists_isCurveLimit l t u _ hu
  have hb := hv.tendsto
  obtain ⟨k₀, hk⟩ := h.isLabelledBy.exists_isBranchLimit (hσ t₀) hb k
  -- limits of the weights
  have h1 (j : S.Parameter) : ∃ a, 0 ≤ a ∧ (j ∈ I → Tendsto (α · j) l (𝓝 a)) := by
    by_cases hj : j ∈ I
    · obtain ⟨a, ha, ha'⟩ := isCompact_Icc.ultrafilter_le_nhds (l.map (α · j))
        (tendsto_principal.2 (.of_forall fun x => (⟨hα x j, (Finset.single_le_sum
          (f := α x) (fun _ _ => hα x _) hj).trans (hα' x)⟩ : α x j ∈ Icc (0 : ℝ) 1)))
      exact ⟨a, ha.1, fun _ => ha'⟩
    · exact ⟨0, le_rfl, fun h => (hj h).elim⟩
  choose α₀ hα₀ hαα using h1
  have hs : Tendsto (fun x => ∑ j ∈ I, α x j) l (𝓝 (∑ j ∈ I, α₀ j)) := tendsto_finsetSum _ hαα
  have hs₀ : ∑ j ∈ I, α₀ j ≤ 1 := le_of_tendsto hs (.of_forall hα')
  have hsI : ∑ j ∈ I, α₀ j ∈ Icc (0 : ℝ) 1 := ⟨Finset.sum_nonneg fun j _ => hα₀ j, hs₀⟩
  have hyy (e) := convergesOff_combination hμ hb hk hαα e
  have harea (x) := hμ' (t x) (u x) (hu x).isHolomorphic.1
    ((hε'.isNearlyHolomorphic (hu x)).areaDensity_nonneg (hJ _) (hσ _))
  have hy₀ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin S.number → ℝ) ∞
      fun p e => S.combination μ I α₀ t₀ v k₀ e p :=
    contMDiff_pi_space.2 fun e => contMDiff_combination hμ e
  have hB₀ (p e) := abs_combination_le (t := t₀) (u := v) (k := k₀) hμ hα₀ hs₀ e p
  -- the limit is a curve
  have hvc := h.isNearCurve_mixedBranch hR hJ hσ hδ hδ' hε (s := fun x => ∑ j ∈ I, α x j)
    (y := fun x p e => S.combination μ I (α x) (t x) (u x) (k x) e p) hu hK
    (fun x => hε'.mem (hu x)) (fun x => ⟨_, harea x⟩) ht₀ hv hk hsI hs
    (y₀ := fun p e => S.combination μ I α₀ t₀ v k₀ e p) hy₀ hB₀ fun O hO hPO η hη =>
      (eventually_all.2 fun e => hyy e O hO hPO η hη).mono fun x hx p hp e => .inr (hx e p hp)
  have hsm := h.contMDiff_mixedBranch hR hJ hσ hδ hδ' ht₀ v k₀ hsI
    (y := fun p e => S.combination μ I α₀ t₀ v k₀ e p) hy₀ hB₀
  have hpos := hε'.isOpenPosMeasure hvc hsm
    (hμ' t₀ v hvc.isHolomorphic.1 ((hε'.isNearlyHolomorphic hvc).areaDensity_nonneg (hJ _) (hσ _)))
  refine ⟨t₀, v, P, ψ, k₀, α₀, hv, hαα, hpos, fun hgap => ?_⟩
  have hcomb (x e p) := abs_combination_le (t := t x) (u := u x) (k := k x) hμ (hα x) (hα' x) e p
  exact isSteady_of_isCurveLimit h hR hJ hσ hδ hδ' hε hμ (s := fun x => ∑ j ∈ I, α x j)
    (y := fun x e p => S.combination μ I (α x) (t x) (u x) (k x) e p)
    (fun x => ⟨Finset.sum_nonneg fun j _ => hα x j, hα' x⟩)
    (fun x e => (contMDiff_combination hμ e).continuous) hcomb hu
    (fun x => sqDist_combination_le hμ (hα x) (hα' x) hη (hαη x)) hK (fun x => hε'.mem (hu x))
    (fun x => ⟨_, harea x⟩) ht₀ hv hk hs (g := S.combination μ I α₀ t₀ v k₀) (fun e p => hB₀ p e)
    (fun e p hp => eventually_combination_eq hμ hgap e (hp.trans (by norm_num)))
    fun O hO hPO r hr => (eventually_all.2 fun e => hyy e O hO hPO r hr).mono
      fun x hx p hp e => .inr (hx e p hp)

end SheetSystem

end BareCurves
