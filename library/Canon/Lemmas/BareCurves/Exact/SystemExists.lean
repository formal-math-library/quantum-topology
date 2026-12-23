/-
Systems of sheets that describe a small perturbation exist.
-/
import Canon.Lemmas.BareCurves.Exact.Basic
import Canon.Lemmas.BareCurves.Exact.FrameFunctions
import Canon.Lemmas.BareCurves.Exact.GoodParameters
import Canon.Lemmas.BareCurves.Exact.SheetParameters
import Canon.Lemmas.BareCurves.Exact.SmallSheets
import Canon.Lemmas.BareCurves.Exact.SmallWindows

/-!
# Systems of sheets exist

The coefficients of a small perturbation in a frame of the endomorphisms are nearly constant on the
sheets over small windows, so they are near their means.

## Main definition

* `BareCurves.SheetSystem.IsAdapted`: systems that describe a perturbation.

## Main result

* `BareCurves.exists_forall_isAdapted`
-/

open AlgebraicTopology Filter Manifold MeasureTheory Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}
  {J J₀ : ℝ → EndoField E X} {m₀ : ℕ}

/-- **The system describes the perturbation** `Λ`: its functions are the coefficients of the
corrections along maps to `K`, its templates are small with support in `O`, and there are good
parameters for all curves. -/
structure SheetSystem.IsAdapted {L : Set X} {Λ : Family σ J J₀ L}
    {D : Labels σ J L Λ.number (Fin m₀ → ℝ)} (S : SheetSystem Λ D) (R₀ : Fin m₀ → EndoField E X)
    (μ : ℝ → ∀ u : BareMap L, Measure u.carrier)
    (𝒜 : Set (relativeHomology ℤ (univ : Set X) L (subset_univ L) 2)) (n : ℤ) (ε : ℝ) (K O : Set X)
    (ρ : ℝ → BareMap L → ℝ) (b δ r : ℝ) : Prop where
  isSmallTemplate : IsSmallTemplate σ J L S.template S.bound δ
  isWindowed : IsWindowed L O S.template fun e => {x | S.a e x < -7 / 2}
  exists_isGood : ∀ t u J', IsNearCurve σ J 𝒜 n ε t u J' → (μ t u).IsOpenPosMeasure →
    ∃ j, S.IsGood μ r j t u
  sum_smul : ∀ t u k p, u.toFun p ∈ K → ∑ e, S.f t u k e p • S.template e (u.toFun p) =
    ρ t u • Λ.correctionAt R₀ D t u k p (u.toFun p)
  f_eq_zero : ∀ t u k p, Λ.correctionAt R₀ D t u k p (u.toFun p) = 0 → ∀ e, S.f t u k e p = 0
  isWithin : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x (y : Fin S.number → ℝ), IsWithin (σ t) (J t)
    (b * √(∑ e, S.ζ e x * y e ^ 2)) x (∑ e, y e • S.template e x) 0

/-- Combinations with coefficients of any size. -/
theorem apply_sum_smul_le (p : Seminorm ℝ E) {q : ℕ} {F : Fin q → E →L[ℝ] E} {B η : ℝ} (hB : 0 < B)
    (h : ∀ y : Fin q → ℝ, (∀ j, |y j| ≤ B) → ∀ v, p ((∑ j, y j • F j) v) ≤ η * p v) {z : Fin q → ℝ}
    {c : ℝ} (hz : ∀ j, |z j| ≤ c) (hc : 0 ≤ c) (v : E) :
    p ((∑ j, z j • F j) v) ≤ η / B * c * p v := by
  rcases hc.eq_or_lt with rfl | hc
  · have h1 : ∑ j, z j • F j = 0 := Finset.sum_eq_zero fun j _ => by
      rw [abs_nonpos_iff.1 (hz j), zero_smul]
    rw [h1, mul_zero, zero_mul]
    exact (map_zero p).le
  · have h1 := h (fun j => B / c * z j) (fun j => by
      rw [abs_mul, abs_of_pos (by positivity), div_mul_eq_mul_div, div_le_iff₀ hc]
      exact mul_le_mul_of_nonneg_left (hz j) hB.le) v
    have h2 : ∑ j, z j • F j = (c / B) • ∑ j, (B / c * z j) • F j := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul]
      congr 1
      field_simp
    calc _ = c / B * p ((∑ j, (B / c * z j) • F j) v) := by
          rw [h2, smul_apply, map_smul_eq_mul,
            Real.norm_of_nonneg (by positivity)]
      _ ≤ c / B * (η * p v) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring

variable [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {i : M → X} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {w : X → V} {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {n : ℤ}
  {K : Set X} {a ε : ℝ} {μ : ℝ → ∀ u : BareMap (range i), Measure u.carrier}

/-- **Systems of sheets exist** for small perturbations. -/
theorem exists_forall_isAdapted (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    (hJ : ∀ t, IsSmoothFamily J t) (hσ : ∀ t, (σ t).IsTamed (J t)) (hσ' : IsContinuousFamily σ J)
    (hi : ∀ t, (σ t).IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i)) (hK : IsCompact K)
    (hε : IsCurveScale σ J 𝒜 n K ε)
    (ha : ∀ t u J', IsNearCurve σ J 𝒜 n ε t u J' → area u (σ t) ≤ a) (hμ : HasLimits σ J μ)
    (hμ' : ∀ t (u : BareMap (range i)), ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun →
      (∀ p, 0 ≤ areaDensity (σ t) u p) → IsAreaMeasure u (σ t) (μ t u)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ b > 0, ∃ δ' > 0, ∀ {J₀ : ℝ → EndoField E X} (Λ : Family σ J J₀ (range i)) {m₀ : ℕ}
      (R₀ : Fin m₀ → EndoField E X) (D : Labels σ J (range i) Λ.number (Fin m₀ → ℝ)),
      Λ.IsNear R₀ D δ' → ∀ O C : Set X, IsOpen O → Disjoint O (range i) → IsClosed C → C ⊆ O →
      (∀ t u k p, ∀ x ∉ C, Λ.correctionAt R₀ D t u k p x = 0) →
      ∀ ρ : ℝ → BareMap (range i) → ℝ, IsMapContinuous σ J (range i) ρ →
      (∀ t u, ρ t u ∈ Icc (0 : ℝ) 1) → (∀ t ∉ Icc (0 : ℝ) 1, ∀ u, ρ t u = 0) → ∀ r > 0,
      ∃ S : SheetSystem Λ D, S.IsAdapted R₀ μ 𝒜 n ε K O ρ b δ r := by
  have hJ' (t) := (hJ t).isAlmostComplexStructure
  obtain ⟨q, F, B, hB, δ₁, hδ₁, hF, -, hFB, h1⟩ :=
    exists_forall_isBranchFunction (range i) hJ hσ hσ' hK hδ
  refine ⟨δ / B, by positivity, δ₁, hδ₁,
    fun Λ m₀ R₀ D hΛ O C hO hOi hC hCO hcorr ρ hρ hρ' hρ0 r hr => ?_⟩
  obtain ⟨f, hf, hfF, hf0⟩ := h1 Λ R₀ D hΛ ρ hρ hρ' hρ0
  obtain ⟨C', hC', hC'O, hwin⟩ := Sheets.exists_isWindowSystem hw hJ' hσ hi hc hO hOi
    (hK.inter_right hC) (inter_subset_right.trans hCO)
  have hC'i := hOi.mono_left hC'O
  -- the size of the windows
  obtain ⟨η, hη, hηr⟩ : ∃ η > 0, Λ.number * (q * (η ^ 2 * |a| + 8 * B ^ 2 * η)) < r := by
    have h2 : Tendsto (fun η : ℝ => Λ.number * (q * (η ^ 2 * |a| + 8 * B ^ 2 * η))) (𝓝[>] 0)
        (𝓝 0) := by
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      exact (by fun_prop : Continuous fun η : ℝ =>
        Λ.number * (q * (η ^ 2 * |a| + 8 * B ^ 2 * η))).tendsto' 0 0 (by simp)
    obtain ⟨η, h3, h4⟩ := ((h2.eventually (gt_mem_nhds hr)).and self_mem_nhdsWithin).exists
    exact ⟨η, h4, h3⟩
  obtain ⟨δ₂, hδ₂, hsheet⟩ := hf.exists_forall_abs_sub_le hΛ.isLabelledBy hw hJ' hσ hc hε hμ hμ' hC'
    hC'i hη
  obtain ⟨N, A, κ, ζ, β, hsys, hκ, hsize, hζsm, hζC, hβ, hζ1, hζK⟩ := hwin δ₂ hδ₂
  let e : Fin (N * q) ≃ Fin N × Fin q := finProdFinEquiv.symm
  let S : SheetSystem Λ D :=
    { number := N * q
      template := fun l x => ζ (e l).1 x • F (e l).2 x
      a := fun l => A (e l).1
      κ := fun l => κ (e l).1
      ζ := fun l => ζ (e l).1
      β := fun l => β (e l).1
      f := fun t u k l => f t u k (e l).2
      bound := B
      isWindowSystem := ⟨fun l => hsys.isWeight _, fun l => hsys.isWindow _,
        fun l => hsys.continuous _, fun l => hsys.mem_Icc _, fun l => hsys.le _⟩
      isBranchFunction := ⟨fun t u k l => hf.continuous t u k _, fun t u k l => hf.abs_le t u k _,
        fun hb hk l => hf.convergesOff hb hk _⟩
      contMDiff := fun l => (hβ _).1
      mem_Icc := fun l x => ((hβ _).2 x).1
      eq_one := fun l x => ((hβ _).2 x).2.1
      eq_zero := fun l x => ((hβ _).2 x).2.2
      template_eq_zero := fun l x hx => by rw [hx, zero_smul] }
  have hsum {G : Type} [AddCommMonoid G] (g : Fin N → Fin q → G) :
      ∑ l, g (e l).1 (e l).2 = ∑ j, ∑ l, g l j :=
    (e.sum_comp fun x => g x.1 x.2).trans (Fintype.sum_prod_type_right _)
  have hζ0 (l x) : 0 ≤ ζ l x := (hsys.mem_Icc l x).1
  -- combinations of the templates in terms of the frame
  have hcomb (x : X) (y : Fin (N * q) → ℝ) : ∑ l, y l • S.template l x =
      ∑ j, (∑ l, ζ l x * y (e.symm (l, j))) • F j x := by
    have h2 := hsum fun l j => y (e.symm (l, j)) • ζ l x • F j x
    simp only [Prod.mk.eta, e.symm_apply_apply] at h2
    refine h2.trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun l _ => by rw [smul_smul, mul_comm]
  have htemp : IsTemplate (range i) S.template :=
    ⟨fun l x => (hF _ x).smul (hζsm _ x), C', hC', hC'i, fun l x hx =>
      S.template_eq_zero l x (by_contra fun h => hx (hζC _ x h))⟩
  refine ⟨S, ⟨htemp, fun t ht y hy x => ?_⟩, ⟨htemp, fun l => isOpen_lt
    (hsys.isWeight _).continuous_left continuous_const, fun l => ⟨C' ∩ {x | A (e l).1 x ≤ -4},
      hC'.inter_right (isClosed_le (hsys.isWeight _).continuous_left continuous_const),
      fun x hx => ⟨lt_of_le_of_lt hx.2 (by norm_num : (-4 : ℝ) < -7 / 2), hC'O hx.1⟩, fun x hx =>
        S.template_eq_zero l x (by_contra fun h => hx ⟨hζC _ x h, hsys.le _ x h⟩)⟩⟩, ?_,
    fun t u k p hp => ?_, fun t u k p h l => hf0 t u k p h _, fun t ht x y => ?_⟩
  · refine (congrArg (IsWithin (σ t) (J t) δ x · 0) (hcomb x y)).mpr (hFB t ht _ (fun j => ?_) x)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun l _ => ?_).trans
      ((Finset.sum_mul _ (fun l => ζ l x) B).symm.trans_le (mul_le_of_le_one_left hB.le (hζ1 x))))
    rw [abs_mul, abs_of_nonneg (hζ0 l x)]
    exact mul_le_mul_of_nonneg_left (hy _) (hζ0 l x)
  · intro t u J' hu hμu
    have := hμ.1 t u
    choose ν c hc0 hgap hmean using fun l => Sheets.exists_hasGap (t := t) (hsys.isWeight l) (hκ l)
      (hsys.isWindow l) hμ (hsys.isWindow l t u ∅ (Sheets.neBot_nearly (hε.isNearlyHolomorphic hu)))
      (hsys.continuous l) (hζ0 l) (hsys.le l)
    obtain ⟨Z, hZ, hZη, hZf⟩ := hsheet t u J' hu
    refine ⟨⟨fun l => (ν (e l).1, c (e l).1), fun l => hc0 _⟩, fun l => hgap _, ?_⟩
    let T (l j k) := Sheets.sheetMean (A l) (κ l) (ζ l) μ (ν l) (c l) t u (f t u k j)
    have h2 (k l j) : ∫ p, ζ l (u.toFun p) * (T l j k p - f t u k j p) ^ 2 ∂μ t u ≤
        η ^ 2 * ∫ p, ζ l (u.toFun p) ∂μ t u + 8 * B ^ 2 * ∫ p in Z, ζ l (u.toFun p) ∂μ t u := by
      refine hmean l _ B η Z (hf.continuous t u k j) (hf.abs_le t u k j) hZ
        fun p hp z hz hpζ hzζ hpz => ?_
      have hA {y} (hy : ζ l (u.toFun y) ≠ 0) : A l (u.toFun y) < 0 :=
        (hsys.le l _ hy).trans_lt (by norm_num)
      have hA' {y} (hy : y ∈ connectedComponentIn {x | A l (u.toFun x) < 0} p) :
          A l (u.toFun y) < 0 :=
        connectedComponentIn_subset {x | A l (u.toFun x) < 0} p hy
      exact hZf _ isPreconnected_connectedComponentIn (fun x hx y hy => hsize l _ (hA' hx) _
        (hA' hy)) p ⟨mem_connectedComponentIn (hA hpζ), hp⟩ z ⟨hpz, hz⟩ (hζC l _ hpζ) (hζC l _ hzζ)
          k j
    have h3 (k) : Sheets.sqDist S.ζ (μ t u) (Sheets.means S.a S.κ S.ζ μ
        (fun l => (ν (e l).1, c (e l).1)) t u (S.f t u k)) (S.f t u k) ≤
          q * (η ^ 2 * |a| + 8 * B ^ 2 * η) := by
      have h4 (ν' : Measure u.carrier) [IsFiniteMeasure ν'] :
          ∑ l, ∫ p, ζ l (u.toFun p) ∂ν' ≤ ν'.real univ := by
        have hint (l) : Integrable (fun p => ζ l (u.toFun p)) ν' :=
          ((hsys.continuous l).comp u.continuous_toFun).integrable_of_hasCompactSupport
            (.of_compactSpace _)
        rw [← integral_finsetSum _ fun l _ => hint l]
        refine (integral_mono (integrable_finsetSum _ fun l _ => hint l) (integrable_const 1)
          fun p => hζ1 _).trans_eq ?_
        simp
      have h5 : (μ t u).real univ ≤ |a| :=
        ((hμ' t u hu.isHolomorphic.1 ((hε.isNearlyHolomorphic hu).areaDensity_nonneg (hJ' t)
          (hσ t))).real_univ.trans_le (ha t u J' hu)).trans (le_abs_self a)
      calc _ = ∑ j, ∑ l, ∫ p, ζ l (u.toFun p) * (T l j k p - f t u k j p) ^ 2 ∂μ t u :=
            hsum fun l j => ∫ p, ζ l (u.toFun p) * (T l j k p - f t u k j p) ^ 2 ∂μ t u
        _ ≤ ∑ j : Fin q, (η ^ 2 * |a| + 8 * B ^ 2 * η) := by
            refine Finset.sum_le_sum fun j _ => (Finset.sum_le_sum fun l _ => h2 k l j).trans ?_
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            refine add_le_add (mul_le_mul_of_nonneg_left ((h4 _).trans h5) (by positivity))
              (mul_le_mul_of_nonneg_left ((h4 _).trans ?_) (by positivity))
            rwa [measureReal_restrict_apply_univ]
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine ((Finset.sum_le_sum fun k _ => h3 k).trans_eq ?_).trans_lt hηr
    simp
  · have h2 := hsum fun l j => f t u k j p • ζ l (u.toFun p) • F j (u.toFun p)
    have h3 : ∑ j, ∑ l, f t u k j p • ζ l (u.toFun p) • F j (u.toFun p) =
        (∑ l, ζ l (u.toFun p)) • ∑ j, f t u k j p • F j (u.toFun p) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun l _ => smul_comm _ _ _
    refine (h2.trans h3).trans ?_
    rw [hfF t u k p hp]
    by_cases hpC : u.toFun p ∈ C
    · rw [hζK _ ⟨hp, hpC⟩, one_smul]
    · rw [hcorr t u k p _ hpC, smul_zero, smul_zero]
  · refine (congrArg (IsWithin (σ t) (J t) _ x · 0) (hcomb x y)).mpr
      ((isWithin_zero_iff_structureNorm (hσ t) (by positivity)).2 (apply_sum_smul_le
        (structureNorm (hσ t) x) hB (fun y hy => (isWithin_zero_iff_structureNorm (hσ t) hδ.le).1
          (hFB t ht y hy x)) (fun j => Real.abs_le_sqrt ?_) (Real.sqrt_nonneg _)))
    have h2 := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (r := fun l => ζ l x * y (e.symm (l, j))) (f := fun l => ζ l x)
      (g := fun l => ζ l x * y (e.symm (l, j)) ^ 2) (fun l _ => hζ0 l x)
      (fun l _ => mul_nonneg (hζ0 l x) (sq_nonneg _)) fun l _ => le_of_eq (by ring)
    have h3 (j) : 0 ≤ ∑ l, ζ l x * y (e.symm (l, j)) ^ 2 :=
      Finset.sum_nonneg fun l _ => mul_nonneg (hζ0 l x) (sq_nonneg _)
    have h4 := hsum fun l j => ζ l x * y (e.symm (l, j)) ^ 2
    simp only [Prod.mk.eta, e.symm_apply_apply] at h4
    exact (h2.trans (mul_le_of_le_one_left (h3 j) (hζ1 x))).trans ((Finset.single_le_sum
      (f := fun j => ∑ l, ζ l x * y (e.symm (l, j)) ^ 2) (fun j _ => h3 j)
      (Finset.mem_univ j)).trans_eq h4.symm)

end BareCurves
