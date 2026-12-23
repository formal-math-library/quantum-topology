/-
Exact families of perturbations near a given one.
-/
import Canon.Lemmas.BareCurves.AreaLimit
import Canon.Lemmas.BareCurves.Exact.BranchLabels
import Canon.Lemmas.BareCurves.Exact.Merge
import Canon.Lemmas.BareCurves.Exact.SheetWeights
import Canon.Lemmas.BareCurves.Exact.SystemExists
import Canon.Lemmas.BareCurves.MeanSolutions
import Canon.Lemmas.BareCurves.PathLevel.MixedChange
import Canon.Lemmas.BareCurves.PathLevel.TemplateBounds

/-!
# Exact families exist

A small perturbation is replaced, on a set of maps, by one that is given by labels.  These are means
over the sheets of the curves, so they are constant on the sheets of the solutions.

## Main result

* `BareCurves.exists_forall_isExact`
-/

open AlgebraicTopology Filter Function Manifold MeasureTheory Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A B C Y : E →L[ℝ] E}

/-- Mixed structures for the ratio one. -/
theorem mixedStructure_one : mixedStructure A C B Y 1 = conjugateStructure A (C + Y) := by
  rw [mixedStructure, sub_self, zero_smul, add_zero]

/-- Without a correction, mixed structures do not depend on the ratio. -/
theorem mixedStructure_eq_of_correction_eq_zero (h : correction A C B = 0) (s : ℝ) :
    mixedStructure A C B Y s = mixedStructure A C B Y 0 := by
  simp only [mixedStructure, h, smul_zero]

end Pointwise

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}
  {J : ℝ → EndoField E X}

section Mean

variable {J₀ : ℝ → EndoField E X} {m₀ : ℕ} {L : Set X}

/-- The family may be less near. -/
theorem Family.IsNear.mono {Λ : Family σ J J₀ L} {R₀ : Fin m₀ → EndoField E X}
    {D : Labels σ J L Λ.number (Fin m₀ → ℝ)} {δ δ' : ℝ} (h : Λ.IsNear R₀ D δ)
    (hσ : ∀ t, (σ t).IsTamed (J t)) (hδ : 0 ≤ δ) (hδ' : δ ≤ δ') : Λ.IsNear R₀ D δ' where
  isTemplate := h.isTemplate
  isLabelledBy := h.isLabelledBy
  isSmoothFamily := h.isSmoothFamily
  isWithin t ht x := isWithin_mono (hσ t) hδ hδ' (h.isWithin t ht x)
  isWithin_branch t ht u k p x := isWithin_mono (hσ t) hδ hδ' (h.isWithin_branch t ht u k p x)
  isWithin_label t ht u k p x := isWithin_mono (hσ t) hδ hδ' (h.isWithin_label t ht u k p x)

variable [FiniteDimensional ℝ E]

/-- **Structures with coefficients near those of the corrections** are near the branches in the
mean. -/
theorem SheetSystem.IsAdapted.isMeanWithin {Λ : Family σ J J₀ L}
    {D : Labels σ J L Λ.number (Fin m₀ → ℝ)} {S : SheetSystem Λ D} {R₀ : Fin m₀ → EndoField E X}
    {μ : ℝ → ∀ u : BareMap L, Measure u.carrier}
    {𝒜 : Set (relativeHomology ℤ (univ : Set X) L (subset_univ L) 2)} {n : ℤ} {ε : ℝ} {K O : Set X}
    {ρ : ℝ → BareMap L → ℝ} {b δ r : ℝ} (hS : S.IsAdapted R₀ μ 𝒜 n ε K O ρ b δ r)
    (h : Λ.IsNear R₀ D δ) (hJ : ∀ t, IsAlmostComplexStructure (J t)) (hσ : ∀ t, (σ t).IsTamed (J t))
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 100) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {u : BareMap L}
    (hμ : IsAreaMeasure u (σ t) (μ t u)) (huK : ∀ p, u.toFun p ∈ K) {k : Fin Λ.number} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hsρ : s * ρ t u = s) {y : Fin S.number → u.carrier → ℝ}
    (hy : ∀ e, Continuous (y e)) (hyB : ∀ e p, |y e p| ≤ S.bound) {η : ℝ}
    (hd : Sheets.sqDist S.ζ (μ t u) y (fun e p => s * S.f t u k e p) ≤ η ^ 2) :
    IsMeanWithin (σ t) (J t) (10 * b * η) u
      (fun p => Λ.mixedBranch R₀ D S.template t u k s (fun e => y e p) p) (Λ.branch t u k) := by
  intro μ' hμ'
  have hf (e) : Continuous (S.f t u k e) := S.isBranchFunction.continuous t u k e
  have hζ (e) : Continuous fun p => S.ζ e (u.toFun p) :=
    (S.isWindowSystem.continuous e).comp u.continuous_toFun
  let q (p : u.carrier) : ℝ := ∑ e, S.ζ e (u.toFun p) * (y e p - s * S.f t u k e p) ^ 2
  have hq : Continuous q := continuous_finsetSum _ fun e _ =>
    (hζ e).mul (((hy e).sub (continuous_const.mul (hf e))).pow 2)
  have hq0 (p) : 0 ≤ q p := Finset.sum_nonneg fun e _ =>
    mul_nonneg (S.isWindowSystem.mem_Icc e _).1 (sq_nonneg _)
  refine ⟨fun p => 10 * (b * √(q p)), continuous_const.mul (continuous_const.mul hq.sqrt), ?_,
    fun p => ?_⟩
  · have h1 (φ : u.carrier → ℝ) (hφ : Continuous φ) : ∫ p, φ p ∂μ' = ∫ p, φ p ∂μ t u :=
      (hμ'.2 φ hφ).trans (hμ.2 φ hφ).symm
    have := hμ.1
    have h2 : ∫ p, q p ∂μ t u ≤ η ^ 2 := by
      refine le_of_eq_of_le (integral_finsetSum _ fun e _ => ?_) hd
      exact ((hζ e).mul (((hy e).sub (continuous_const.mul (hf e))).pow 2))
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h3 : Continuous fun p => (10 * (b * √(q p))) ^ 2 := by fun_prop
    refine (h1 _ h3).trans_le ?_
    calc ∫ p, (10 * (b * √(q p))) ^ 2 ∂μ t u = (10 * b) ^ 2 * ∫ p, q p ∂μ t u := by
          rw [← integral_const_mul]
          refine integral_congr_ae (.of_forall fun p => ?_)
          beta_reduce
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (hq0 p)]
          ring
      _ ≤ (10 * b) ^ 2 * η ^ 2 := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ ≤ _ := by
          rw [← mul_pow]
          refine le_mul_of_one_le_right (sq_nonneg _) (le_add_of_nonneg_right ?_)
          rw [← hμ.real_univ]
          exact measureReal_nonneg
  · have hx := huK p
    generalize hxu : u.toFun p = x at hx
    have h3 := (isWithin_mixedStructure (hJ t) (hσ t) (x := x)
      ((h.isSmoothFamily t).isAlmostComplexStructure.comp_self x) (Λ.comp_self t u k p x) hδ hδ'
      (h.isWithin t ht x) (h.isWithin_branch t ht u k p x) (h.isWithin_label t ht u k p x)
      (hS.isSmallTemplate.isWithin t ht (fun e => y e p) (fun e => hyB e p) x) hs).2.2.2.2.2
    refine h3 _ fun v => ?_
    have h4 := hS.isWithin t ht x (fun e => y e p - s * S.f t u k e p) v
    have h5 := hS.sum_smul t u k p (huK p)
    rw [hxu] at h5
    have h6 : ∑ e, (y e p - s * S.f t u k e p) • S.template e x =
        ∑ e, y e p • S.template e x - s • Λ.correctionAt R₀ D t u k p x := by
      rw [← hsρ, mul_smul, ← h5, hsρ, Finset.smul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun e _ => by rw [sub_smul, mul_smul]
    have h7 : q p = ∑ e, S.ζ e x * (y e p - s * S.f t u k e p) ^ 2 := by simp only [q, hxu]
    rw [sub_zero, h6] at h4
    rw [h7]
    exact h4

omit [FiniteDimensional ℝ E] in
/-- Small endomorphisms, multiplied by numbers up to one and added. -/
theorem isWithin_smul_add {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X} (hσ : σ.IsTamed J)
    {x : X} {A B : E →L[ℝ] E} {c ε ε' : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (hε : 0 ≤ ε) (hε' : 0 ≤ ε')
    (hA : IsWithin σ J ε x A 0) (hB : IsWithin σ J ε' x B 0) :
    IsWithin σ J (ε + ε') x (c • A + B) 0 := by
  rw [isWithin_zero_iff_structureNorm hσ hε] at hA
  rw [isWithin_zero_iff_structureNorm hσ hε'] at hB
  refine (isWithin_zero_iff_structureNorm hσ (by positivity)).2 fun v => ?_
  refine (map_add_le_add (structureNorm hσ x) (c • A v) (B v)).trans ?_
  rw [map_smul_eq_mul, Real.norm_of_nonneg hc.1, add_mul]
  exact add_le_add ((mul_le_of_le_one_left (apply_nonneg _ _) hc.2).trans (hA v)) (hB v)

end Mean

variable [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {i : M → X} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {w : X → V} {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {n : ℤ}
  {K : Set X} {a ε₀ : ℝ}

/-- **Exact families exist.**  The small family `Γ` is described by the labels `D`, which do not
depend on the point of the domain, up to a correction.  On the set of maps where the function `ρ` is
large the corrections are replaced by labels that are constant on the sheets of the solutions. -/
theorem exists_forall_isExact (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    (hJ : ∀ t, IsSmoothFamily J t) (hσ : ∀ t, (σ t).IsTamed (J t)) (hσ' : IsContinuousFamily σ J)
    (hi : ∀ t, (σ t).IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i)) (hK : IsCompact K)
    (hε₀ : 0 < ε₀) (hA : ∀ t ∈ Icc (0 : ℝ) 1, IsConfined (σ t) (J t) 𝒜 n K a ε₀) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ δ' > 0, ∀ {J₀ : ℝ → EndoField E X} (Γ : Family σ J J₀ (range i)) {m₀ : ℕ}
      (R₀ : Fin m₀ → EndoField E X) (D : Labels σ J (range i) Γ.number (Fin m₀ → ℝ)),
      Γ.IsNear R₀ D δ' → (∀ t u k p q, D.label t u k p = D.label t u k q) →
      (∃ B, ∀ t u k p, ‖D.label t u k p‖ ≤ B) →
      ∀ (O C : Set X) (W₀ : Fin m₀ → Set X), IsWindowed (range i) O R₀ W₀ → IsOpen O →
      Disjoint O (range i) → IsClosed C → C ⊆ O →
      (∀ t u k p, ∀ x ∉ C, Γ.correctionAt R₀ D t u k p x = 0) → ∀ m ≥ n,
      ∀ ρ : ℝ → BareMap (range i) → ℝ, IsMapContinuous σ J (range i) ρ →
      (∀ t u, ρ t u ∈ Icc (0 : ℝ) 1) → (∀ t ∉ Icc (0 : ℝ) 1, ∀ u, ρ t u = 0) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Γ.solutions 𝒜 (m + 1) t, ρ t u = 0) → ∀ r > 0,
      ∃ (Γ' : Family σ J J₀ (range i)) (h : Γ'.number = Γ.number) (N : ℕ)
        (R : Fin N → EndoField E X) (W : Fin N → Set X)
        (D' : Labels σ J (range i) Γ'.number (Fin N → ℝ)) (ρ' : ℝ → BareMap (range i) → ℝ),
        IsMapContinuous σ J (range i) ρ' ∧ Γ'.IsExact 𝒜 m (Icc 0 1) O ρ' R W D' ∧
        (∀ t u, 0 < ρ' t u → 1 / 2 < ρ t u) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Γ'.solutions 𝒜 m t, 1 / 2 < ρ t u → 0 < ρ' t u) ∧
        (∀ t u, ρ t u ≤ 1 / 4 → ∀ k, Γ'.branch t u k = Γ.branch t u (Fin.cast h k)) ∧
        -- without a correction along `u` a branch changes at points with corrections only
        (∀ t u k, (∀ p, Γ.correctionAt R₀ D t u (Fin.cast h k) p (u.toFun p) = 0) →
          ∀ p x, Γ.correctionAt R₀ D t u (Fin.cast h k) p x = 0 →
            Γ'.branch t u k p x = Γ.branch t u (Fin.cast h k) p x) ∧
        (∀ x, (∀ j, R j x = 0) → ∀ t u k p, Γ.branch t u (Fin.cast h k) p x = J₀ t x →
          Γ'.branch t u k p x = J₀ t x) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ u k p x, IsWithin (σ t) (J t) δ x (Γ'.branch t u k p x) (J t x) ∧
          IsWithin (σ t) (J t) δ x (∑ j, D'.label t u k p j • R j x) 0) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ u, IsNearlyHolomorphic (σ t) (J t) u → (∀ p, u.toFun p ∈ K) →
          ∀ k, IsMeanWithin (σ t) (J t) r u (Γ'.branch t u k) (Γ.branch t u (Fin.cast h k)) := by
  classical
  have hJ' (t) := (hJ t).isAlmostComplexStructure
  obtain ⟨ε₁, hε₁, hscale⟩ := exists_forall_isCurveScale hw hJ hσ hσ' hi hc hK hε₀ hA
  obtain ⟨ε₂, hε₂, hmean⟩ := exists_forall_of_isMeanWithin hw hJ hσ hσ' hi hc hK hε₀ hA
  obtain ⟨μ, hμ, hμ'⟩ := exists_areaMeasures hw hJ hσ hσ' hi hc
  obtain ⟨ε, hε, hε0, hε1, hε2⟩ : ∃ ε > 0, ε ≤ ε₀ ∧ ε ≤ ε₁ ∧ ε ≤ ε₂ :=
    ⟨min ε₀ (min ε₁ ε₂), by positivity, by simp, by simp, by simp⟩
  have hε' : IsCurveScale σ J 𝒜 n K ε := hscale ε ⟨hε, hε1⟩
  have ha (t u J') (h : IsNearCurve σ J 𝒜 n ε t u J') : area u (σ t) ≤ a :=
    (hA t h.mem_Icc u J' (fun p => isWithin_mono (hσ t) hε.le hε0 (h.isWithin p)) h.isHolomorphic
      h.le_eulerCharacteristic h.exists_hasClass).2
  -- small numbers
  obtain ⟨δ₁, hδ₁, hδ1, hδ2, hδ3⟩ : ∃ δ₁ > 0, 20 * δ₁ ≤ δ ∧ 20 * δ₁ ≤ ε ∧ δ₁ ≤ 1 / 100 :=
    ⟨min (δ / 20) (min (ε / 20) (1 / 100)), by positivity, by
      linarith [min_le_left (δ / 20) (min (ε / 20) (1 / 100))], by
      linarith [(min_le_right (δ / 20) (min (ε / 20) (1 / 100))).trans (min_le_left _ _)],
      (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨b, hb, δ₂, hδ₂, hsys⟩ := exists_forall_isAdapted hw hJ hσ hσ' hi hc hK hε' ha hμ hμ' hδ₁
  refine ⟨min ε₂ (min δ₁ δ₂), by positivity, fun {J₀} Γ {m₀} R₀ D hΓ hDD hDB O C W₀ hW₀ hO hOi hC
    hCO hcorr m hm ρ hρ hρ1 hρ0 hρm r hr => ?_⟩
  have hΓ₁ : Γ.IsNear R₀ D δ₁ := hΓ.mono hσ (by positivity)
    ((min_le_right _ _).trans (min_le_left _ _))
  -- curves that are steady
  obtain ⟨η, hη, hQ⟩ := hmean Γ (fun t ht u k p x => isWithin_mono (hσ t) (by positivity)
    (min_le_left _ _) (hΓ.isWithin_branch t ht u k p x))
    (fun t u => ρ t u < 1 / 4 ∨ eulerCharacteristic u.carrier ≤ m) fun t ht u hu P => by
      by_cases hum : eulerCharacteristic u.carrier ≤ m
      · exact .of_forall fun q hq => .inr (hq.trans hum)
      · have h1 : ρ t u < 1 / 4 := by
          rw [hρm t ht u ⟨hu.1, by omega, hu.2.2⟩]
          norm_num
        filter_upwards [(hρ t u P).eventually (gt_mem_nhds h1)] with q hq _ using .inl hq
  obtain ⟨r₁, hr₁, hr₁η⟩ : ∃ r₁ > 0, 2 * r₁ = (min η r / (10 * b)) ^ 2 :=
    ⟨(min η r / (10 * b)) ^ 2 / 2, by have := lt_min hη hr; positivity, by ring⟩
  have hbη : 10 * b * (min η r / (10 * b)) = min η r := by field_simp
  let ρS (t : ℝ) (u : BareMap (range i)) : ℝ := min 1 (4 * ρ t u)
  have hρS : IsMapContinuous σ J (range i) ρS := fun t u P =>
    tendsto_const_nhds.min ((hρ t u P).const_mul 4)
  obtain ⟨S, hS⟩ := hsys Γ R₀ D (hΓ.mono hσ (by positivity) ((min_le_right _ _).trans
    (min_le_right _ _))) O C hO hOi hC hCO hcorr ρS hρS (fun t u => ⟨le_min zero_le_one
      (by linarith [(hρ1 t u).1]), min_le_left _ _⟩) (fun t ht u => by simp [ρS, hρ0 t ht u]) r₁ hr₁
  have hR := hS.isSmallTemplate
  have hρS1 {t u} (h : 1 / 4 ≤ ρ t u) : ρS t u = 1 := min_eq_left (by linarith)
  have hsteady (t u k s g) (h : S.IsSteady R₀ μ 𝒜 n ε (2 * r₁) t u k s g) (h' : 1 / 4 ≤ ρ t u) :
      eulerCharacteristic u.carrier ≤ m := by
    have h1 := hε'.isNearlyHolomorphic h.isNearCurve
    have h2 := hS.isMeanWithin hΓ₁ hJ' hσ hδ₁.le hδ3 h.isNearCurve.mem_Icc
      (hμ' t u h1.1 (h1.areaDensity_nonneg (hJ' t) (hσ t))) (hε'.mem h.isNearCurve) (k := k)
      h.mem_Icc (by rw [hρS1 h', mul_one]) (fun e => (S.contMDiff_mul h1.1 e
        (h.eventually_eq e)).continuous) (fun e p => S.abs_mul_le e _ (h.abs_le e p))
      (hr₁η ▸ h.sqDist_le)
    rw [hbη] at h2
    exact (hQ t u _ k (h.isNearCurve.mono hσ hε.le hε2) (h2.mono (by positivity)
      (min_le_left _ _))).resolve_left h'.not_gt
  -- parameters of the means and their weights
  obtain ⟨I₀, hI₀⟩ := SheetSystem.exists_finset_isGood hw hi hc hJ' hσ hμ hΓ₁ hR hδ₁.le hδ3 hδ2 hK
    hε' hμ' hS.exists_isGood hρ hsteady
  let I : Finset S.Parameter := insert ⟨fun _ => (0, 1), fun _ => one_pos⟩ I₀
  obtain ⟨G, hG, hGnn, hG0, hG1⟩ := S.exists_gapFunctions hμ
  obtain ⟨N, hN, hgap⟩ := SheetSystem.exists_forall_one_le_sum_weight hw hi hc hJ' hσ hμ hΓ₁ hR
    hδ₁.le hδ3 hδ2 hK hε' hμ' hρ hsteady (I := I) (Finset.insert_nonempty _ _)
    (fun t u k s g h h1 h2 h3 => (hI₀ t u k s g h h1 h2 h3).imp fun j hj =>
      ⟨Finset.mem_insert_of_mem hj.1, hj.2⟩) hr₁ hG hGnn hG0 hG1
  let α (t : ℝ) (u : BareMap (range i)) : S.Parameter → ℝ :=
    share I (ρ t u) (S.weight μ G r₁ N t u)
  have hα (t u j) : 0 ≤ α t u j := share_nonneg (fun _ => SheetSystem.weight_nonneg) j
  have hα1 (t u) : ∑ j ∈ I, α t u j ∈ Icc (0 : ℝ) 1 := sum_share_mem_Icc
  have hαc (j) : IsMapContinuous σ J (range i) fun t u => α t u j :=
    SheetSystem.isMapContinuous_share hμ hΓ₁.isLabelledBy hσ hG hρ r₁ N I j
  have hα0 {t u} (h : ρ t u ≤ 1 / 4) (j) : α t u j = 0 := share_eq_zero h j
  let s (t : ℝ) (u : BareMap (range i)) : ℝ := ∑ j ∈ I, α t u j
  have hs : IsMapContinuous σ J (range i) s := fun t u P =>
    tendsto_finsetSum I fun j _ => hαc j t u P
  let y (t : ℝ) (u : BareMap (range i)) (k : Fin Γ.number) (p : u.carrier) : Fin S.number → ℝ :=
    fun e => S.combination μ I (α t u) t u k e p
  have hy (t u k) : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin S.number → ℝ) ∞ (y t u k) :=
    contMDiff_pi_space.2 fun e => SheetSystem.contMDiff_combination hμ e
  have hyB (t u k p e) : |y t u k p e| ≤ S.bound :=
    SheetSystem.abs_combination_le hμ (hα t u) (hα1 t u).2 e p
  have hyc (t : ℝ) (u : BareMap (range i)) (P : Finset u.carrier)
      (l : Ultrafilter (ℝ × Σ v : BareMap (range i), u.carrier → v.carrier)) (k k₀ : Fin Γ.number)
      (hl : ↑l ≤ 𝓝 t ×ˢ nearly (σ t) (J t) u P)
      (hk : Γ.IsBranchLimit D (l : Filter _) t P id (fun _ => k) k₀) (O : Set u.carrier)
      (hO : IsOpen O) (hP : ↑P ⊆ O) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ q : ℝ × Σ v : BareMap (range i), u.carrier → v.carrier in l, ∀ p ∉ O,
        ‖y q.1 q.2.1 k (q.2.2 p) - y t u k₀ p‖ ≤ ε := by
    have h1 (e) := SheetSystem.convergesOff_combination hμ (I := I) (α := α t u) (b := id) hl hk
      (α' := fun q => α q.1 q.2.1) (fun j _ => (hαc j t u P).mono_left hl) e O hO hP ε hε
    filter_upwards [eventually_all.2 h1] with q hq p hp
    exact (pi_norm_le_iff_of_nonneg hε.le).2 fun e => hq e p hp
  have hs0 {t u} (h : ρ t u ≤ 1 / 4) : s t u = 0 := Finset.sum_eq_zero fun j _ => hα0 h j
  have hy0 {t u} (h : s t u = 0) (k p) : y t u k p = 0 := funext fun e =>
    Finset.sum_eq_zero fun j hj => by
      rw [(Finset.sum_eq_zero_iff_of_nonneg fun j _ => hα t u j).1 h j hj, zero_mul]
  obtain ⟨D₁, hD₁, hD₁'⟩ := hΓ₁.isLabelledBy.exists_labels hσ
    (g := fun t u k p => (D.label t u k p, y t u k p))
    (fun t u k => (D.contMDiff t u k).prodMk_space (hy t u k))
    fun t u P l k k₀ hl hk O hO hP ε hε => by
      filter_upwards [hk O hO hP ∅ isCompact_empty ε hε, hyc t u P l k k₀ hl hk O hO hP ε hε] with
        q h1 h2 p hp
      exact norm_prod_le_iff.2 ⟨(h1 p hp).1, h2 p hp⟩
  let Γ' : Family σ J J₀ (range i) := Γ.mix D₁ (s := s) hJ' hσ hΓ₁.isSmoothFamily hΓ₁.isTemplate
    hR.toIsTemplate hD₁' hs hα1 (fun t ht u => hs0 (by rw [hρ0 t ht u]; norm_num))
    (fun t u h k p => by rw [hD₁]; exact hy0 h k p) hδ₁.le hδ3 fun t ht u k p x =>
      ⟨hΓ₁.isWithin t ht x, hΓ₁.isWithin_branch t ht u k p x, by
        rw [hD₁]; exact hΓ₁.isWithin_label t ht u k p x, by
        rw [hD₁]; exact hR.isWithin t ht _ (hyB t u k p) x⟩
  have hmixed (t) (ht : t ∈ Icc (0 : ℝ) 1) (u k p x) {z : Fin S.number → ℝ}
      (hz : ∀ e, |z e| ≤ S.bound) := isWithin_mixedStructure (hJ' t) (hσ t) (x := x)
    ((hΓ₁.isSmoothFamily t).isAlmostComplexStructure.comp_self x) (Γ.comp_self t u k p x) hδ₁.le hδ3
    (hΓ₁.isWithin t ht x) (hΓ₁.isWithin_branch t ht u k p x) (hΓ₁.isWithin_label t ht u k p x)
    (hR.isWithin t ht z hz x) (hα1 t u)
  have hbr0 {t u} (h : s t u = 0) (k : Fin Γ.number) : Γ'.branch t u k = Γ.branch t u k := if_pos h
  have hbr1 {t u} (h : s t u ≠ 0) (k : Fin Γ.number) : Γ'.branch t u k = fun p =>
      Γ.mixedBranch R₀ D S.template t u k (s t u) (y t u k p) p := by
    refine (if_neg h).trans ?_
    rw [hD₁]
    rfl
  have hbr {t} (ht : t ∈ Icc (0 : ℝ) 1) (u) (k : Fin Γ.number) : Γ'.branch t u k = fun p =>
      Γ.mixedBranch R₀ D S.template t u k (s t u) (y t u k p) p := by
    by_cases h : s t u = 0
    · rw [hbr0 h]
      funext p x
      have h1 := (hmixed t ht u k p x (z := 0) fun e => by
        simpa using (abs_nonneg _).trans (hyB t u k p e)).2.2.2.1
      rw [hy0 h, h]
      simp only [Family.mixedBranch, mixedField, Pi.zero_apply, zero_smul, Finset.sum_const_zero]
      exact h1.symm
    · exact hbr1 h k
  have hwithin (t) (ht : t ∈ Icc (0 : ℝ) 1) (u) (k : Fin Γ.number) (p x) :
      IsWithin (σ t) (J t) (20 * δ₁) x (Γ'.branch t u k p x) (J t x) := by
    rw [hbr ht]
    exact (hmixed t ht u k p x (hyB t u k p)).2.1
  -- the new branches are near the old ones
  have hmeanΓ (t) (ht : t ∈ Icc (0 : ℝ) 1) (u : BareMap (range i))
      (hu : IsNearlyHolomorphic (σ t) (J t) u) (huK : ∀ p, u.toFun p ∈ K) (k : Fin Γ.number) :
      IsMeanWithin (σ t) (J t) (min η r) u (Γ'.branch t u k) (Γ.branch t u k) := by
    rw [hbr ht, ← hbη]
    refine hS.isMeanWithin hΓ₁ hJ' hσ hδ₁.le hδ3 ht
      (hμ' t u hu.1 (hu.areaDensity_nonneg (hJ' t) (hσ t))) huK (hα1 t u) ?_ (fun e =>
        (SheetSystem.contMDiff_combination hμ e).continuous) (fun e p => hyB t u k p e) ?_
    · rcases le_or_gt (ρ t u) (1 / 4) with h | h
      · rw [show ∑ j ∈ I, α t u j = 0 from hs0 h, zero_mul]
      · rw [hρS1 h.le, mul_one]
    · rw [← hr₁η]
      exact SheetSystem.sqDist_combination_le hμ (hα t u) (hα1 t u).2 (by positivity) fun j _ hj =>
        (SheetSystem.variance_lt_of_weight_ne_zero hr₁ (share_ne_zero hj)).le
  have hnear {t} (ht : t ∈ Icc (0 : ℝ) 1) {u} (hu : u ∈ Γ'.solutions 𝒜 m t) :
      ∃ k : Fin Γ.number, IsNearCurve σ J 𝒜 n ε t u (Γ'.branch t u k) := by
    obtain ⟨⟨k, hk⟩, hu1, hu2⟩ := hu
    exact ⟨k, ht, Γ'.comp_self t u k, fun p => isWithin_mono (hσ t) (by positivity) hδ2
      (hwithin t ht u k p _), hk, hm.le.trans hu1, hu2⟩
  have hχ {t} (ht : t ∈ Icc (0 : ℝ) 1) {u} (hu : u ∈ Γ'.solutions 𝒜 m t) (h : 1 / 4 ≤ ρ t u) :
      eulerCharacteristic u.carrier = m := by
    obtain ⟨k, hk⟩ := hnear ht hu
    have hk' := (hmeanΓ t ht u (hε'.isNearlyHolomorphic hk) (hε'.mem hk) k).mono (by positivity)
      (min_le_left _ _)
    exact ((hQ t u _ k (hk.mono hσ hε.le hε2) hk').resolve_left h.not_gt).antisymm hu.2.1
  -- the labels
  obtain ⟨B, hB⟩ := hDB
  have hρS0 (t u) : ρS t u ∈ Icc (0 : ℝ) 1 :=
    ⟨le_min zero_le_one (by linarith [(hρ1 t u).1]), min_le_left _ _⟩
  obtain ⟨D', hD', -⟩ := hΓ₁.isLabelledBy.exists_labels hσ
    (g := fun t u k p => Fin.append (ρS t u • D.label t u k p) (y t u k p))
    (fun t u k => contMDiff_pi_space.2 fun j => by
      induction j using Fin.addCases with
      | left j =>
        simp only [Fin.append_left]
        exact contMDiff_const.mul (contMDiff_pi_space.1 (D.contMDiff t u k) j)
      | right e =>
        simp only [Fin.append_right]
        exact contMDiff_pi_space.1 (hy t u k) e) fun t u P l k k₀ hl hk O hO hP ε hε => by
      have h1 := ((hρS t u P).mono_left hl).eventually (Metric.ball_mem_nhds _
        (show 0 < ε / (2 * (|B| + 1)) by positivity))
      filter_upwards [hk O hO hP ∅ isCompact_empty (ε / 2) (half_pos hε), h1,
        hyc t u P l k k₀ hl hk O hO hP ε hε] with q h1 h2 h3 p hp
      refine (pi_norm_le_iff_of_nonneg hε.le).2 fun j => ?_
      induction j using Fin.addCases with
      | left j =>
        simp only [Pi.sub_apply, Fin.append_left, Pi.smul_apply, smul_eq_mul]
        have h4 := (norm_le_pi_norm _ j).trans (h1 p hp).1
        have h5 := ((norm_le_pi_norm _ j).trans (hB q.1 q.2.1 k (q.2.2 p))).trans (le_abs_self B)
        rw [Real.dist_eq] at h2
        rw [show ρS q.1 q.2.1 * D.label q.1 q.2.1 k (q.2.2 p) j - ρS t u * D.label t u k₀ p j =
          (ρS q.1 q.2.1 - ρS t u) * D.label q.1 q.2.1 k (q.2.2 p) j +
            ρS t u * (D.label q.1 q.2.1 k (q.2.2 p) j - D.label t u k₀ p j) by ring]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, Real.norm_of_nonneg (hρS0 t u).1]
        have h6 : ‖ρS q.1 q.2.1 - ρS t u‖ * ‖D.label q.1 q.2.1 k (q.2.2 p) j‖ ≤
            ε / (2 * (|B| + 1)) * (|B| + 1) :=
          mul_le_mul h2.le (h5.trans (by linarith)) (norm_nonneg _) (by positivity)
        have h7 : ρS t u * ‖D.label q.1 q.2.1 k (q.2.2 p) j - D.label t u k₀ p j‖ ≤ ε / 2 :=
          (mul_le_of_le_one_left (norm_nonneg _) (hρS0 t u).2).trans h4
        have h8 : ε / (2 * (|B| + 1)) * (|B| + 1) = ε / 2 := by field_simp
        linarith
      | right e =>
        simp only [Pi.sub_apply, Fin.append_right]
        exact (norm_le_pi_norm _ e).trans (h3 p hp)
  have hD'1 (t u k p) : D'.label t u k p = Fin.append (ρS t u • D.label t u k p) (y t u k p) :=
    congrFun (congrFun (congrFun (congrFun hD' t) u) k) p
  let R : Fin (m₀ + S.number) → EndoField E X := Fin.append R₀ S.template
  have hRW := hW₀.append hS.isWindowed
  have hsum (t u k p x) : ∑ j, D'.label t u k p j • R j x =
      ρS t u • ∑ j, D.label t u k p j • R₀ j x + ∑ e, y t u k p e • S.template e x := by
    rw [Fin.sum_univ_add, Finset.smul_sum, hD'1]
    simp only [R, Fin.append_left, Fin.append_right, Pi.smul_apply, smul_eq_mul, mul_smul]
  have hlabel (t) (ht : t ∈ Icc (0 : ℝ) 1) (u k p x) :
      IsWithin (σ t) (J t) (δ₁ + δ₁) x (∑ j, D'.label t u k p j • R j x) 0 := by
    rw [hsum]
    exact isWithin_smul_add (hσ t) (hρS0 t u) hδ₁.le hδ₁.le (hΓ₁.isWithin_label t ht u k p x)
      (hR.isWithin t ht _ (hyB t u k p) x)
  have hlabel0 {t} (ht : t ∉ Icc (0 : ℝ) 1) (u k p) : D'.label t u k p = 0 := by
    have h1 : ρ t u = 0 := hρ0 t ht u
    have h2 : ρS t u = 0 := by simp [ρS, h1]
    rw [hD'1, h2, zero_smul, hy0 (hs0 (by rw [h1]; norm_num))]
    exact funext fun j => by induction j using Fin.addCases <;> simp
  -- endomorphisms near those of the labels do not reach `-1`
  obtain ⟨c₁, hc₁, hc₁'⟩ := hRW.isTemplate.exists_forall_isWithin_mul_norm hJ hσ hσ'
  have hunit : ∃ r > 0, ∀ t u k p c, ‖c - D'.label t u k p‖ ≤ r → ‖c‖ ≤ r⁻¹ ∧
      ∀ x, IsUnit (1 + ∑ j, c j • structureAt (R j) x : E →L[ℝ] E) := by
    have hB' (t u k p) : ‖D'.label t u k p‖ ≤ |B| + |S.bound| := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
      rw [hD'1]
      induction j using Fin.addCases with
      | left j =>
        rw [Fin.append_left, Pi.smul_apply, smul_eq_mul, norm_mul, Real.norm_of_nonneg (hρS0 t u).1]
        refine (mul_le_of_le_one_left (norm_nonneg _) (hρS0 t u).2).trans ?_
        linarith [(norm_le_pi_norm _ j).trans (hB t u k p), le_abs_self B, abs_nonneg S.bound]
      | right e =>
        rw [Fin.append_right, Real.norm_eq_abs]
        linarith [hyB t u k p e, le_abs_self S.bound, abs_nonneg B]
    obtain ⟨r, hr, hr1, hr2⟩ : ∃ r > 0, c₁ * r ≤ 1 / 2 ∧ |B| + |S.bound| + r ≤ r⁻¹ := by
      refine ⟨(2 * c₁ + |B| + |S.bound| + 2)⁻¹, by positivity, ?_, ?_⟩
      · rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
        linarith [abs_nonneg B, abs_nonneg S.bound]
      · rw [inv_inv]
        have h1 : (2 * c₁ + |B| + |S.bound| + 2)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by linarith [abs_nonneg B, abs_nonneg S.bound])
        linarith
    refine ⟨r, hr, fun t u k p c hcr => ⟨?_, fun x => ?_⟩⟩
    · calc ‖c‖ = ‖D'.label t u k p + (c - D'.label t u k p)‖ := by rw [add_sub_cancel]
        _ ≤ _ := (norm_add_le _ _).trans ((add_le_add (hB' t u k p) hcr).trans hr2)
    · have h1 (t') (ht' : t' ∈ Icc (0 : ℝ) 1) :
          IsWithin (σ t') (J t') (1 / 2) x (∑ j, (c - D'.label t u k p) j • R j x) 0 :=
        isWithin_mono (hσ t') (by positivity) ((mul_le_mul_of_nonneg_left hcr hc₁).trans hr1)
          (hc₁' t' ht' _ x)
      by_cases ht : t ∈ Icc (0 : ℝ) 1
      · have h2 := isWithin_smul_add (hσ t) (x := x) ⟨zero_le_one, le_rfl⟩ (by positivity)
          (by positivity) (hlabel t ht u k p x) (h1 t ht)
        have h3 : (∑ j, c j • structureAt (R j) x : E →L[ℝ] E) =
            (1 : ℝ) • ∑ j, D'.label t u k p j • structureAt (R j) x +
              ∑ j, (c - D'.label t u k p) j • structureAt (R j) x := by
          rw [one_smul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by rw [← add_smul, Pi.sub_apply, add_sub_cancel]
        rw [h3]
        exact isUnit_one_add_of_isWithin (hσ t) (by positivity)
          (show δ₁ + δ₁ + 1 / 2 < 1 by linarith) h2
      · rw [hlabel0 ht, sub_zero] at h1
        exact isUnit_one_add_of_isWithin (hσ 0) (by positivity) (by norm_num) (h1 0 (by simp))
  -- the set of maps on which there are labels
  let ρ' (t : ℝ) (u : BareMap (range i)) : ℝ :=
    min (ρ t u) (∑ j ∈ I, S.weight μ G r₁ N t u j) - 1 / 2
  have hρ' : IsMapContinuous σ J (range i) ρ' := fun t u P =>
    ((hρ t u P).min (tendsto_finsetSum I fun j _ =>
      SheetSystem.isMapContinuous_weight hμ hΓ₁.isLabelledBy hσ (hG j) r₁ N t u P)).sub_const _
  have hρ'1 {t u} (h : 0 < ρ' t u) : 1 / 2 < ρ t u ∧ s t u = 1 := by
    have h1 := lt_min_iff.1 (sub_pos.1 h)
    exact ⟨h1.1, sum_share_eq_one h1.1.le h1.2.le⟩
  have hIcc {t u} (h : 1 / 2 < ρ t u) : t ∈ Icc (0 : ℝ) 1 := by
    by_contra ht
    rw [hρ0 t ht u] at h
    norm_num at h
  have hgap' {t} (ht : t ∈ Icc (0 : ℝ) 1) {u} (hu : u ∈ Γ'.solutions 𝒜 m t) (h : 1 / 2 < ρ t u) :
      1 ≤ ∑ j ∈ I, S.weight μ G r₁ N t u j ∧ ∀ j ∈ I, 1 ≤ N * G j t u ∨ ∀ e, Sheets.HasGap (S.a e)
        (S.κ e) μ (j.1 e).1 (-7 / 2) ((j.1 e).2 / 4) ((j.1 e).2 / 2) t u := by
    obtain ⟨k, hk⟩ := hnear ht hu
    rw [hbr ht] at hk
    exact hgap t u k hk (by linarith) (hχ ht hu (by linarith))
  have hbranch (t u) (h : 0 < ρ' t u) (k : Fin Γ.number) (p) :
      Γ'.branch t u k p = movedField R (J₀ t) (D'.label t u k p) := by
    obtain ⟨h1, h2⟩ := hρ'1 h
    rw [hbr (hIcc h1), h2]
    funext x
    have h3 := hsum t u k p x
    rw [hρS1 (by linarith), one_smul] at h3
    exact mixedStructure_one.trans (congrArg _ h3.symm)
  -- the labels are constant on the sheets
  let 𝒰 : Set (ℝ × BareMap (range i)) := {q | ∀ j ∈ I, 1 / 2 < N * G j q.1 q.2 ∨ ∀ e,
    Sheets.HasGap (S.a e) (S.κ e) μ (j.1 e).1 (-7 / 2) ((j.1 e).2 / 4) ((j.1 e).2 / 2) q.1 q.2}
  have h𝒰 : IsMapOpen σ J 𝒰 := fun q hq P => by
    have h1 (j) (hj : j ∈ I) : ∀ᶠ q' in 𝓝 q.1 ×ˢ nearly (σ q.1) (J q.1) q.2 P,
        eulerCharacteristic q.2.carrier ≤ eulerCharacteristic q'.2.1.carrier →
          1 / 2 < N * G j q'.1 q'.2.1 ∨ ∀ e, Sheets.HasGap (S.a e) (S.κ e) μ (j.1 e).1 (-7 / 2)
            ((j.1 e).2 / 4) ((j.1 e).2 / 2) q'.1 q'.2.1 := by
      rcases hq j hj with h1 | h1
      · filter_upwards [((hG j q.1 q.2 P).const_mul N).eventually (lt_mem_nhds h1)] with q' h2 _
          using .inl h2
      · filter_upwards [eventually_all.2 fun e => (h1 e).eventually hw hJ' hσ hi hc
          (S.isWindowSystem.isWeight e) (S.isWindowSystem.isWindow e) hμ P] with q' h2 h3
          using .inr fun e => h2 e h3
    exact ((Filter.eventually_all_finset I).2 h1).mono fun q' h2 h3 j hj => h2 j hj h3
  have hconst (q) (hq : q ∈ 𝒰) (k : Fin Γ.number) (j : Fin (m₀ + S.number)) (p)
      (hp : q.2.toFun p ∈ (Fin.append W₀ fun e => {x | S.a e x < -7 / 2}) j) :
      ∀ᶠ p' in 𝓝 p, D'.label q.1 q.2 k p' j = D'.label q.1 q.2 k p j := by
    simp only [hD'1]
    induction j using Fin.addCases with
    | left j =>
      simp only [Fin.append_left, Pi.smul_apply]
      exact .of_forall fun p' => by rw [hDD q.1 q.2 k p' p]
    | right e =>
      simp only [Fin.append_right] at hp ⊢
      exact SheetSystem.eventually_combination_eq hμ (fun j hj hj' => (hq j hj).resolve_left
        fun h1 => h1.not_gt (SheetSystem.mul_lt_of_weight_ne_zero (share_ne_zero hj'))) e hp
  -- nothing changes without corrections
  have hcorr0 (t u) (k : Fin Γ.number)
      (h : ∀ p, Γ.correctionAt R₀ D t u k p (u.toFun p) = 0) (p x)
      (hx : Γ.correctionAt R₀ D t u k p x = 0) : Γ'.branch t u k p x = Γ.branch t u k p x := by
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    swap
    · rw [hbr0 (hs0 (by rw [hρ0 t ht u]; norm_num)) k]
    have h1 : y t u k p = 0 := funext fun e => Finset.sum_eq_zero fun j _ => by
      have h2 : S.f t u k e = 0 := funext fun z => hS.f_eq_zero t u k z (h z) e
      simp [Sheets.means, Sheets.sheetMean, Sheets.linkedIntegral, h2]
    rw [hbr ht]
    have h2 := (hmixed t ht u k p x (z := 0) fun e => by
      simpa using (abs_nonneg _).trans (hyB t u k p e)).2.2.2.1
    simp only [h1, Family.mixedBranch, mixedField, Pi.zero_apply, zero_smul,
      Finset.sum_const_zero]
    exact (mixedStructure_eq_of_correction_eq_zero hx _).trans h2
  have hsupp (x) (hx : ∀ j, R j x = 0) (t u) (k : Fin Γ.number) (p)
      (h : Γ.branch t u k p x = J₀ t x) : Γ'.branch t u k p x = J₀ t x := by
    by_cases h1 : s t u = 0
    · rw [hbr0 h1, h]
    have h2 (j) : R₀ j x = 0 := (Fin.append_left R₀ S.template j).symm ▸ hx (Fin.castAdd _ j)
    have h3 (j) : S.template j x = 0 :=
      (Fin.append_right R₀ S.template j).symm ▸ hx (Fin.natAdd _ j)
    rw [hbr1 h1]
    simp only [Family.mixedBranch, mixedField, h, h2, h3, smul_zero, Finset.sum_const_zero]
    exact mixedStructure_self _ _
  exact ⟨Γ', rfl, m₀ + S.number, R, Fin.append W₀ fun e => {x | S.a e x < -7 / 2}, D', ρ', hρ',
    ⟨⟨hRW, hunit, hbranch⟩, fun t ht u hu h => hχ ht hu (by linarith [(hρ'1 h).1]),
      fun t ht u hu h => ⟨𝒰, h𝒰, fun j hj => ((hgap' ht hu (hρ'1 h).1).2 j hj).imp_left fun h1 => by
        linarith, hconst⟩⟩, fun t u h => (hρ'1 h).1,
    fun t ht u hu h => sub_pos.2 (lt_min h (by linarith [(hgap' ht hu h).1])),
    fun t u h k => hbr0 (hs0 h) k, hcorr0, hsupp,
    fun t ht u k p x => ⟨isWithin_mono (hσ t) (by positivity) hδ1 (hwithin t ht u k p x),
      isWithin_mono (hσ t) (by positivity) (by linarith) (hlabel t ht u k p x)⟩,
    fun t ht u hu huK k => (hmeanΓ t ht u hu huK k).mono (by positivity) (min_le_right _ _)⟩

end BareCurves
