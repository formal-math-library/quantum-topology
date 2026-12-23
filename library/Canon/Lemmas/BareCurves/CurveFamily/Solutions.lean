/-
Solutions of nonlinear Cauchy-Riemann equations with parameters.
-/
import Canon.Lemmas.BareCurves.CurveFamily.Estimate
import Canon.Lemmas.BareCurves.CurveFamily.Regularity
import Canon.Lemmas.BareCurves.CurveFamily.Variation
import Canon.Lemmas.BareCurves.Linear.Realisation

/-!
# Solutions of Cauchy-Riemann equations with parameters

If the linearised equation is onto, then the solutions near a given one are a smooth family over a
ball of its kernel.  The solutions are found by the theorem of implicit functions in Banach spaces,
and are smooth by regularity.

## Main results

* `BareCurves.exists_solutions`: the smooth family of all solutions near zero.
* `BareCurves.exists_solutions_of_coordinates`: the same with given coordinates.
-/

open Filter Metric Set SkeinCount Topology
open ContinuousLinearMap (HasLeftInverse)
open scoped Manifold ContDiff

noncomputable section

namespace BareCurves

private local instance : Fact ((1 : ENNReal) ≤ 4) := ⟨by norm_num⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [CompactSpace S] {n : ℕ}

/-- Smooth forms and the range of an operator fill the space of forms. -/
theorem exists_operator_add_eq (A : potentials S n) (e : FormSpace S n) :
    ∃ (u : MapSpace S n) (f : antilinearForms S n), operator A u + ofForm S n f = e := by
  have hL := isFredholm_operator A
  have hfin : FiniteDimensional ℝ (FormSpace S n ⧸ (operator A).range) := hL.finite_coker
  have : IsClosed ((operator A).range : Set (FormSpace S n)) := hL.isClosed_range
  have hd : DenseRange ((operator A).range.mkQ ∘ₗ ofForm S n) :=
    (Submodule.Quotient.mk_surjective (operator A).range).denseRange.comp (denseRange_ofForm S n)
      continuous_quot_mk
  have hc := (LinearMap.range ((operator A).range.mkQ ∘ₗ ofForm S n)).closed_of_finiteDimensional
  obtain ⟨f, hf⟩ : (operator A).range.mkQ e ∈
      LinearMap.range ((operator A).range.mkQ ∘ₗ ofForm S n) :=
    hc.closure_subset_iff.2 le_rfl (by simpa [LinearMap.coe_range] using hd _)
  obtain ⟨u, hu⟩ : e - ofForm S n f ∈ (operator A).range := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
    exact hf.symm
  exact ⟨u, f, eq_sub_iff_add_eq.1 hu⟩

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {m d : ℕ} {ρ : ℝ}
  {j : P × (Fin m → ℝ) → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
  {J : P × (Fin m → ℝ) → S × (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)}
  {b : P × (Fin m → ℝ) → TangentBundle (𝓡∂ 2) S × (Fin n → ℂ) → (Fin n → ℂ)}

/-- Coordinates of the kernel of the linearised equation. -/
theorem exists_coordinates (h : IsCurveFamily ρ j J b) (y₀ : Fin d → Fin m → ℝ)
    (z₀ : Fin d → realFunctions S n)
    (hker : ∀ (y : Fin m → ℝ), ∀ z ∈ realFunctions S n, (∀ p v, linearTerm b (0, y) z p v = 0) ↔
      ∃! c : Fin d → ℝ, y = ∑ i, c i • y₀ i ∧ z = ∑ i, c i • (z₀ i).1) :
    ∃ κ : (Fin m → ℝ) × C(S, Fin n → ℂ) →L[ℝ] (Fin d → ℝ),
      ∀ i, κ (y₀ i, toMap (z₀ i)) = Pi.single i 1 := by
  obtain ⟨A, hA, g, hAg⟩ := exists_linearTerm_eq h
  let ι : (Fin d → ℝ) →ₗ[ℝ] (Fin m → ℝ) × C(S, Fin n → ℂ) :=
    Fintype.linearCombination ℝ fun i => (y₀ i, toMap (z₀ i))
  have hι : Function.Injective ι := by
    refine (injective_iff_map_eq_zero ι).2 fun c hc => ?_
    obtain ⟨c₀, -, h1⟩ := (hker 0 0 (zero_mem _)).1 fun p v => by
      have h1 : linearTerm b (0, 0) (0 : realFunctions S n).1 p v =
          (dbarForm 0 + termForm ⟨A, hA⟩ 0 + g (0, 0)).1 p v := (hAg (0, 0) _ p v).1
      refine h1.trans ?_
      rw [show g (0, (0 : Fin m → ℝ)) = 0 from map_zero g, map_zero, map_zero]
      simp
    simp only [ι, Fintype.linearCombination_apply, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum,
      Prod.smul_mk, Prod.fst_zero, Prod.snd_zero] at hc
    have h2 : ∑ i, c i • (z₀ i).1 = 0 := funext fun p => by
      have h3 := congrArg (fun f : C(S, Fin n → ℂ) => f p) hc.2
      simp only [ContinuousMap.sum_apply, ContinuousMap.smul_apply] at h3
      rwa [Finset.sum_apply]
    exact (h1 c ⟨hc.1.symm, h2.symm⟩).trans (h1 0 ⟨by simp, by simp⟩).symm
  let ι' : (Fin d → ℝ) →L[ℝ] (Fin m → ℝ) × C(S, Fin n → ℂ) := ι.toContinuousLinearMap
  obtain ⟨κ, hκ⟩ := HasLeftInverse.of_injective_of_isClosed_range_of_closedComplement_range
    (f := ι') hι ι'.range.closed_of_finiteDimensional (.of_finiteDimensional ι'.range)
  refine ⟨κ, fun i => ?_⟩
  have h1 := hκ (Pi.single i 1)
  rwa [show ι' (Pi.single i 1) = (y₀ i, toMap (z₀ i)) from
    (Fintype.linearCombination_apply_single ℝ _ i 1).trans (one_smul ℝ _)] at h1

omit [BorderedRiemannSurface S] [CompactSpace S] in
/-- The coordinates of linear combinations. -/
theorem coordinates_sum {y₀ : Fin d → Fin m → ℝ}
    {z₀ : Fin d → realFunctions S n} {κ : (Fin m → ℝ) × C(S, Fin n → ℂ) →L[ℝ] (Fin d → ℝ)}
    (hκ : ∀ i, κ (y₀ i, toMap (z₀ i)) = Pi.single i 1) (c : Fin d → ℝ) :
    κ (∑ i, c i • y₀ i, toMap (∑ i, c i • z₀ i)) = c := by
  have h1 : (∑ i, c i • y₀ i, toMap (∑ i, c i • z₀ i)) = ∑ i, c i • (y₀ i, toMap (z₀ i)) := by
    simp only [map_sum, map_smul, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, Prod.smul_mk, and_self]
  rw [h1, map_sum]
  simp only [map_smul, hκ]
  exact (pi_eq_sum_univ' c).symm

/-- The linearised equation and coordinates of its kernel. -/
theorem exists_linearised (h : IsCurveFamily ρ j J b)
    (hs : ∀ f ∈ antilinearForms S n, ∃ (y : Fin m → ℝ), ∃ z ∈ realFunctions S n, ∀ p v,
      linearTerm b (0, y) z p v = f p v)
    (y₀ : Fin d → Fin m → ℝ) (z₀ : Fin d → realFunctions S n)
    (hker : ∀ (y : Fin m → ℝ), ∀ z ∈ realFunctions S n, (∀ p v, linearTerm b (0, y) z p v = 0) ↔
      ∃ c : Fin d → ℝ, y = ∑ i, c i • y₀ i ∧ z = ∑ i, c i • (z₀ i).1)
    (κ : (Fin m → ℝ) × C(S, Fin n → ℂ) →L[ℝ] (Fin d → ℝ))
    (hκ : ∀ i, κ (y₀ i, toMap (z₀ i)) = Pi.single i 1) :
    ∃ (A : potentials S n) (g : P × (Fin m → ℝ) →ₗ[ℝ] antilinearForms S n),
      (∀ y v p e, A.1 p v e + (g y).1 p e =
        fderiv ℝ (fun x : (P × (Fin m → ℝ)) × (Fin n → ℂ) => b x.1 (⟨p, e⟩, x.2)) 0 (y, v)) ∧
      (∀ e c, ∃ y u, operator A u + ofForm S n (g (0, y)) = e ∧ κ (y, inclusion S n u) = c) ∧
      ∀ y u, operator A u + ofForm S n (g (0, y)) = 0 →
        y = ∑ i, κ (y, inclusion S n u) i • y₀ i ∧
          u = ∑ i, κ (y, inclusion S n u) i • ofMap S n (z₀ i) := by
  obtain ⟨A, hA, g, hAg⟩ := exists_linearTerm_eq h
  have hlin (y : Fin m → ℝ) (z : realFunctions S n) (p : S) (v : EuclideanSpace ℝ (Fin 2)) :
      linearTerm b (0, y) z.1 p v = (dbarForm z + termForm ⟨A, hA⟩ z + g (0, y)).1 p v :=
    (hAg (0, y) z.1 p v).1
  refine ⟨⟨A, hA⟩, g, fun y v p e => (hAg y (fun _ => v) p e).2, fun e c => ?_, fun y u hu => ?_⟩
  · obtain ⟨u, f, hf⟩ := exists_operator_add_eq ⟨A, hA⟩ e
    obtain ⟨y, z, hz, hyz⟩ := hs f.1 f.2
    have h1 : f = dbarForm ⟨z, hz⟩ + termForm ⟨A, hA⟩ ⟨z, hz⟩ + g (0, y) :=
      Subtype.ext (funext fun p => ContinuousLinearMap.ext fun v =>
        (hyz p v).symm.trans (hlin y ⟨z, hz⟩ p v))
    let c' := c - κ (y, inclusion S n (u + ofMap S n ⟨z, hz⟩))
    let w := ∑ i, c' i • z₀ i
    have h2 : dbarForm w + termForm ⟨A, hA⟩ w + g (0, ∑ i, c' i • y₀ i) = 0 :=
      Subtype.ext (funext fun p => ContinuousLinearMap.ext fun v => (hlin _ w p v).symm.trans
        ((hker _ w.1 w.2).2 ⟨c', rfl, by simp [w]⟩ p v))
    refine ⟨y + ∑ i, c' i • y₀ i, u + ofMap S n ⟨z, hz⟩ + ofMap S n w, ?_, ?_⟩
    · have h3 : ((0 : P), y + ∑ i, c' i • y₀ i) = (0, y) + (0, ∑ i, c' i • y₀ i) := by simp
      have h4 : ofForm S n (dbarForm w + termForm ⟨A, hA⟩ w) +
          ofForm S n (g (0, ∑ i, c' i • y₀ i)) = 0 := by
        rw [← map_add, h2, map_zero]
      rw [h1, map_add] at hf
      rw [h3, map_add, map_add, map_add, map_add, operator_ofMap, operator_ofMap, ← hf]
      rw [← sub_eq_zero] at h4 ⊢
      rw [← h4]
      abel
    · have h3 : (y + ∑ i, c' i • y₀ i, inclusion S n (u + ofMap S n ⟨z, hz⟩ + ofMap S n w)) =
          (y, inclusion S n (u + ofMap S n ⟨z, hz⟩)) + (∑ i, c' i • y₀ i, toMap w) := by
        rw [map_add (inclusion S n) (u + ofMap S n ⟨z, hz⟩), inclusion_ofMap w]
        rfl
      rw [h3, map_add, coordinates_sum hκ]
      exact add_sub_cancel _ _
  · obtain ⟨z, rfl⟩ := mem_range_ofMap (A := ⟨A, hA⟩) (f := -g (0, y))
      ((eq_neg_of_add_eq_zero_left hu).trans (map_neg (ofForm S n) _).symm)
    rw [operator_ofMap, ← map_add] at hu
    have h1 := ofForm_injective (hu.trans (map_zero _).symm)
    obtain ⟨c, rfl, h3⟩ := (hker y z.1 z.2).1 fun p v => by
      rw [hlin, h1]
      rfl
    obtain rfl : z = ∑ i, c i • z₀ i := Subtype.ext (by simpa using h3)
    rw [inclusion_ofMap, coordinates_sum hκ, map_sum]
    simp only [map_smul, and_self]

theorem discMap_eq_zero (h : IsCurveFamily ρ j J b) {y : P × (Fin m → ℝ)} (hy : ‖y‖ < ρ)
    {w : realFunctions S n} (hw : ∀ p, ‖w.1 p‖ < ρ)
    (he : ∀ p v, familyTerm (j y) (J y) (b y) w.1 p v = 0) (x : Centre S) :
    discMap x j J b (y, ofMap S n w) = 0 := by
  rw [discMap_ofMap h x hy hw (f := 0) fun p v => by simp [he], map_zero, map_zero]

theorem eq_zero_of_discForm {f : FormSpace S n} (hf : ∀ x : Centre S, discForm x f = 0) :
    f = 0 := by
  obtain ⟨K, -, hK⟩ := exists_norm_form_le S n
  exact norm_le_zero_iff.1 ((hK f 0 le_rfl fun x => by rw [hf, norm_zero]).trans_eq (mul_zero K))

/-- **Solutions in Banach spaces.** -/
theorem exists_banach_solutions [CompleteSpace P] (h : IsCurveFamily ρ j J b)
    (hs : ∀ f ∈ antilinearForms S n, ∃ (y : Fin m → ℝ), ∃ z ∈ realFunctions S n, ∀ p v,
      linearTerm b (0, y) z p v = f p v)
    (y₀ : Fin d → Fin m → ℝ) (z₀ : Fin d → realFunctions S n)
    (hker : ∀ (y : Fin m → ℝ), ∀ z ∈ realFunctions S n, (∀ p v, linearTerm b (0, y) z p v = 0) ↔
      ∃ c : Fin d → ℝ, y = ∑ i, c i • y₀ i ∧ z = ∑ i, c i • (z₀ i).1)
    (κ : (Fin m → ℝ) × C(S, Fin n → ℂ) →L[ℝ] (Fin d → ℝ))
    (hκ : ∀ i, κ (y₀ i, toMap (z₀ i)) = Pi.single i 1) :
    ∃ (r : ℝ) (φ : P × (Fin d → ℝ) → (Fin m → ℝ) × MapSpace S n), 0 < r ∧ r ≤ ρ ∧
      ContDiffOn ℝ ∞ φ (ball 0 r) ∧ φ 0 = 0 ∧
      (∀ c, fderiv ℝ φ 0 (0, c) = (∑ i, c i • y₀ i, ∑ i, c i • ofMap S n (z₀ i))) ∧
      (∀ x ∈ ball 0 r, ((x.1, (φ x).1), (φ x).2) ∈ smallPairs S n (P × (Fin m → ℝ)) ρ ∧
        (∀ i : Centre S, discMap i j J b ((x.1, (φ x).1), (φ x).2) = 0) ∧
          κ ((φ x).1, inclusion S n (φ x).2) = x.2) ∧
      ∀ (x : P × (Fin d → ℝ)) (y : Fin m → ℝ) (u : MapSpace S n), ‖x‖ < r → ‖y‖ < r → ‖u‖ < r →
        (∀ i : Centre S, discMap i j J b ((x.1, y), u) = 0) → κ (y, inclusion S n u) = x.2 →
          φ x = (y, u) := by
  obtain ⟨A, g, hAg, hs', hk⟩ := exists_linearised h hs y₀ z₀ hker κ hκ
  obtain ⟨Φ, hΦ, hΦN⟩ := exists_familyMap h
  have hD := fderiv_familyMap h hΦ hΦN hAg
  let M : (P × (Fin d → ℝ)) × ((Fin m → ℝ) × MapSpace S n) →L[ℝ] (P × (Fin m → ℝ)) × MapSpace S n :=
    ((.fst ℝ P _ ∘L .fst ℝ _ _).prod (.fst ℝ _ (MapSpace S n) ∘L .snd ℝ _ _)).prod
      (.snd ℝ _ _ ∘L .snd ℝ _ _)
  let N : (P × (Fin d → ℝ)) × ((Fin m → ℝ) × MapSpace S n) →L[ℝ] (Fin d → ℝ) :=
    κ ∘L ((ContinuousLinearMap.fst ℝ _ _).prod (inclusion S n ∘L .snd ℝ _ _)) ∘L .snd ℝ _ _ -
      .snd ℝ P _ ∘L .fst ℝ _ _
  let Ψ (w : (P × (Fin d → ℝ)) × ((Fin m → ℝ) × MapSpace S n)) : FormSpace S n × (Fin d → ℝ) :=
    (Φ (M w), N w)
  have hM (w : (P × (Fin d → ℝ)) × ((Fin m → ℝ) × MapSpace S n)) (hw : w ∈ ball 0 ρ) :
      M w ∈ smallPairs S n (P × (Fin m → ℝ)) ρ := by
    have hw1 := mem_ball_zero_iff.1 hw
    exact ⟨max_lt ((norm_fst_le w.1).trans_lt ((norm_fst_le w).trans_lt hw1))
      ((norm_fst_le w.2).trans_lt ((norm_snd_le w).trans_lt hw1)),
        (norm_inclusion_le _).trans_lt ((norm_snd_le w.2).trans_lt ((norm_snd_le w).trans_lt hw1))⟩
  have hΨ : ContDiffOn ℝ ∞ Ψ (ball 0 ρ) :=
    (hΦ.comp M.contDiff.contDiffOn hM).prodMk N.contDiff.contDiffOn
  have h0 : (0 : (P × (Fin m → ℝ)) × MapSpace S n) ∈ smallPairs S n (P × (Fin m → ℝ)) ρ := by
    simpa using hM 0 (mem_ball_self h.pos)
  have hΦ0 : Φ 0 = 0 := eq_zero_of_discForm fun x => by
    have h1 := discMap_eq_zero h (y := 0) (w := 0) (by simpa using h.pos)
      (fun p => by simpa using h.pos) (familyTerm_zero h) x
    rw [map_zero] at h1
    exact (hΦN 0 h0 x).trans h1
  have hΨ0 : Ψ 0 = 0 := by
    simp only [Ψ, map_zero, hΦ0, Prod.mk_zero_zero]
  have hΨD : HasFDerivAt Ψ ((fderiv ℝ Φ 0 ∘L M).prod N) 0 := by
    have h1 : HasFDerivAt Φ (fderiv ℝ Φ 0) (M 0) := by
      rw [map_zero]
      exact ((hΦ.contDiffAt (isOpen_smallPairs.mem_nhds h0)).differentiableAt (by simp)).hasFDerivAt
    exact (h1.comp 0 M.hasFDerivAt).prodMk N.hasFDerivAt
  have hΨ1 (c : Fin d → ℝ) (v : (Fin m → ℝ) × MapSpace S n) : fderiv ℝ Ψ 0 ((0, c), v) =
      (operator A v.2 + ofForm S n (g (0, v.1)), κ (v.1, inclusion S n v.2) - c) := by
    rw [hΨD.fderiv]
    exact Prod.ext (hD (0, v.1) v.2) rfl
  have hbij : Function.Bijective fun v => fderiv ℝ Ψ 0 (0, v) := by
    have h1 (v : (Fin m → ℝ) × MapSpace S n) : fderiv ℝ Ψ 0 (0, v) =
        (operator A v.2 + ofForm S n (g (0, v.1)), κ (v.1, inclusion S n v.2)) :=
      (hΨ1 0 v).trans (by rw [sub_zero])
    refine ⟨(injective_iff_map_eq_zero (fderiv ℝ Ψ 0 ∘L .inr ℝ _ _)).2 fun v hv => ?_, fun e => ?_⟩
    · have h2 := (h1 v).symm.trans hv
      obtain ⟨h3, h4⟩ := hk v.1 v.2 (congrArg Prod.fst h2)
      have h5 : κ (v.1, inclusion S n v.2) = 0 := congrArg Prod.snd h2
      rw [h5] at h3 h4
      exact Prod.ext (h3.trans (by simp)) (h4.trans (by simp))
    · obtain ⟨y, u, h2, h3⟩ := hs' e.1 e.2
      exact ⟨(y, u), (h1 (y, u)).trans (Prod.ext h2 h3)⟩
  obtain ⟨ε, hε, φ, hφ, hφ0, hφ1, hφ2⟩ := HolomorphicDisc.exists_smooth_solution h.pos hΨ hΨ0 hbij
  have hφc : ContinuousAt φ 0 := hφ.continuousOn.continuousAt (ball_mem_nhds 0 hε)
  obtain ⟨r₁, hr₁, h1⟩ := Metric.eventually_nhds_iff_ball.1
    (hφc.eventually (show ∀ᶠ v in 𝓝 (φ 0), v ∈ ball 0 ρ by
      rw [hφ0]
      exact ball_mem_nhds 0 h.pos))
  refine ⟨min (min ε ρ) r₁, φ, lt_min (lt_min hε h.pos) hr₁, (min_le_left _ _).trans
    (min_le_right _ _), hφ.mono (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))), hφ0,
      fun c => ?_, fun x hx => ?_, fun x y u hx hy hu he hc => ?_⟩
  · have h2 : HasFDerivAt Ψ (fderiv ℝ Ψ 0) (0, φ 0) := by
      rw [hφ0]
      exact hΨD.differentiableAt.hasFDerivAt
    have h3 : HasFDerivAt φ (fderiv ℝ φ 0) 0 :=
      ((hφ.contDiffAt (ball_mem_nhds 0 hε)).differentiableAt (by simp)).hasFDerivAt
    have h4 : HasFDerivAt (𝕜 := ℝ) (fun x => Ψ (x, φ x)) 0 0 := by
      refine (hasFDerivAt_const 0 0).congr_of_eventuallyEq ?_
      filter_upwards [ball_mem_nhds 0 hε] with x hx
      exact hφ1 x (mem_ball_zero_iff.1 hx)
    have h5 : HasFDerivAt (fun x => Ψ (x, φ x)) _ 0 :=
      h2.comp 0 (f := fun x => (x, φ x)) ((hasFDerivAt_id 0).prodMk h3)
    have h6 : fderiv ℝ Ψ 0 ((0, c), fderiv ℝ φ 0 (0, c)) = 0 :=
      DFunLike.congr_fun (h5.unique h4) (0, c)
    rw [hΨ1] at h6
    have h7 := hk _ _ (congrArg Prod.fst h6)
    rw [sub_eq_zero.1 (congrArg Prod.snd h6)] at h7
    exact Prod.ext h7.1 h7.2
  · have hx := mem_ball_zero_iff.1 hx
    have h2 : (x, φ x) ∈ ball 0 ρ := mem_ball_zero_iff.2 <|
      max_lt (hx.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
        (mem_ball_zero_iff.1 (h1 x (mem_ball_zero_iff.2 (hx.trans_le (min_le_right _ _)))))
    have h3 : Ψ (x, φ x) = 0 := hφ1 x (hx.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    exact ⟨hM _ h2, fun i => (hΦN _ (hM _ h2) i).symm.trans
      ((congrArg (discForm i) (congrArg Prod.fst h3)).trans (map_zero _)),
        sub_eq_zero.1 (congrArg Prod.snd h3)⟩
  · have h2 : (x, (y, u)) ∈ ball 0 ρ := mem_ball_zero_iff.2 <|
      max_lt (hx.trans_le ((min_le_left _ _).trans (min_le_right _ _))) <|
        max_lt (hy.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
          (hu.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    exact hφ2 x (y, u) (hx.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      (max_lt (hy.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
        (hu.trans_le ((min_le_left _ _).trans (min_le_left _ _))))
      (Prod.ext (eq_zero_of_discForm fun i => (hΦN _ (hM _ h2) i).trans (he i)) (sub_eq_zero.2 hc))

/-- **Solutions of Cauchy-Riemann equations with parameters**, with given coordinates.  If the
linearised equation is onto, with `m` parameters, and its kernel has the basis `(y₀ i, z₀ i)`, then
the solutions near zero are a smooth family over a ball of `ℝ ^ d`, also in the further parameters
`P`.  The coordinates are the values of a linear map `κ` that is given. -/
theorem exists_solutions_of_coordinates [CompleteSpace P] (h : IsCurveFamily ρ j J b)
    (hs : ∀ f ∈ antilinearForms S n, ∃ (y : Fin m → ℝ), ∃ z ∈ realFunctions S n, ∀ p v,
      linearTerm b (0, y) z p v = f p v)
    (y₀ : Fin d → Fin m → ℝ) (z₀ : Fin d → realFunctions S n)
    (hker : ∀ (y : Fin m → ℝ), ∀ z ∈ realFunctions S n, (∀ p v, linearTerm b (0, y) z p v = 0) ↔
      ∃ c : Fin d → ℝ, y = ∑ i, c i • y₀ i ∧ z = ∑ i, c i • (z₀ i).1)
    (κ : (Fin m → ℝ) × C(S, Fin n → ℂ) →L[ℝ] (Fin d → ℝ))
    (hκ : ∀ i, κ (y₀ i, toMap (z₀ i)) = Pi.single i 1) :
    ∃ r > 0, ∃ (y : P × (Fin d → ℝ) → Fin m → ℝ) (z : P × (Fin d → ℝ) → C(S, Fin n → ℂ)),
      ContDiffOn ℝ ∞ (fun x => (y x, z x)) (ball 0 r) ∧
      ContMDiffOn (𝓘(ℝ, P × (Fin d → ℝ)).prod (𝓡∂ 2)) 𝓘(ℝ, Fin n → ℂ) ∞
        (fun x : (P × (Fin d → ℝ)) × S => z x.1 x.2) (ball 0 r ×ˢ univ) ∧
      y 0 = 0 ∧ z 0 = 0 ∧
      (∀ c, fderiv ℝ y 0 (0, c) = ∑ i, c i • y₀ i ∧
        fderiv ℝ z 0 (0, c) = ∑ i, c i • toMap (z₀ i)) ∧
      (∀ x ∈ ball (0 : P × (Fin d → ℝ)) r, ⇑(z x) ∈ realFunctions S n ∧ κ (y x, z x) = x.2 ∧
        ∀ p v, familyTerm (j (x.1, y x)) (J (x.1, y x)) (b (x.1, y x)) (z x) p v = 0) ∧
      ∃ ε > 0, ∀ e y' (z' : C(S, Fin n → ℂ)), ⇑z' ∈ realFunctions S n →
        ‖e‖ < ε → ‖y'‖ < ε → ‖z'‖ < ε →
        (∀ p v, familyTerm (j (e, y')) (J (e, y')) (b (e, y')) z' p v = 0) →
          (e, κ (y', z')) ∈ ball (0 : P × (Fin d → ℝ)) r ∧
            y (e, κ (y', z')) = y' ∧ z (e, κ (y', z')) = z' := by
  obtain ⟨r, φ, hr, hrρ, hφ, hφ0, hφd, hφs, hφu⟩ := exists_banach_solutions h hs y₀ z₀ hker κ hκ
  let q (x : P × (Fin d → ℝ)) : P × (Fin m → ℝ) := (x.1, (φ x).1)
  let u (x : P × (Fin d → ℝ)) : MapSpace S n := (φ x).2
  have hq : ContDiffOn ℝ ∞ q (ball 0 r) := contDiffOn_fst.prodMk hφ.fst
  have hu : ContDiffOn ℝ ∞ u (ball 0 r) := hφ.snd
  have hq0 : q 0 = 0 := by simp [q, hφ0]
  have hu0 : u 0 = 0 := by simp [u, hφ0]
  obtain ⟨r', hr', hrr, h1, h2⟩ := exists_contMDiffOn_inclusion h hr hrρ hq hu hq0 hu0
    (fun x hx => (hφs x hx).1) fun x hx => (hφs x hx).2.1
  obtain ⟨ε, hε, h3⟩ := exists_norm_ofMap_lt h hr'
  have h4 : HasFDerivAt φ (fderiv ℝ φ 0) 0 :=
    ((hφ.contDiffAt (ball_mem_nhds 0 hr)).differentiableAt (by simp)).hasFDerivAt
  have h5 : 0 < r' / (‖κ‖ + 1) := by positivity
  refine ⟨r', hr', fun x => (φ x).1, fun x => inclusion S n (u x),
    (hφ.fst.prodMk ((inclusion S n).contDiff.comp_contDiffOn hu)).mono (ball_subset_ball hrr), h1,
      congrArg Prod.fst hφ0, ?_, fun c => ⟨?_, ?_⟩, fun x hx => ⟨⟨fun p => ?_, fun p hp k =>
        inclusion_im _ hp k⟩, (hφs x (ball_subset_ball hrr hx)).2.2, h2 x hx⟩,
        min (min ρ r') (min ε (r' / (‖κ‖ + 1))), lt_min (lt_min h.pos hr') (lt_min hε h5),
          fun e y' z' hz' he hy hz h6 => ?_⟩
  · exact (congrArg (inclusion S n) hu0).trans (map_zero _)
  · rw [h4.fst.fderiv]
    exact congrArg Prod.fst (hφd c)
  · refine (DFunLike.congr_fun ((inclusion S n).hasFDerivAt.comp 0 h4.snd).fderiv (0, c)).trans ?_
    refine (congrArg (inclusion S n) (congrArg Prod.snd (hφd c))).trans ?_
    simp only [map_sum, map_smul, inclusion_ofMap]
  · exact ((h1 (x, p) ⟨hx, mem_univ p⟩).contMDiffAt
      ((isOpen_ball.prod isOpen_univ).mem_nhds ⟨hx, mem_univ p⟩)).comp p
        (contMDiffAt_const.prodMk contMDiffAt_id)
  · let w : realFunctions S n := ⟨z', hz'⟩
    obtain ⟨he1, he2⟩ := lt_min_iff.1 he
    obtain ⟨hy1, hy2⟩ := lt_min_iff.1 hy
    have hz1 (p : S) := lt_min_iff.1 ((z'.norm_coe_le_norm p).trans_lt hz)
    have h7 := discMap_eq_zero h (y := (e, y')) (w := w)
      (max_lt (he1.trans_le (min_le_left _ _)) (hy1.trans_le (min_le_left _ _)))
      (fun p => (hz1 p).1.trans_le (min_le_left _ _)) h6
    have h8 := h3 (e, y') w
      (max_lt (he2.trans_le (min_le_left _ _)) (hy2.trans_le (min_le_left _ _)))
      (fun p => (hz1 p).2.trans_le (min_le_left _ _)) h7
    have h9 : ‖κ (y', z')‖ < r' := by
      have h10 : ‖(y', z')‖ ≤ r' / (‖κ‖ + 1) := max_le (hy2.trans_le (min_le_right _ _)).le
        ((lt_min_iff.1 hz).2.trans_le (min_le_right _ _)).le
      refine (κ.le_opNorm_of_le h10).trans_lt ?_
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      linarith
    have h10 := hφu (e, κ (y', z')) y' (ofMap S n w)
      ((max_lt (he1.trans_le (min_le_right _ _)) h9).trans_le hrr)
      ((hy1.trans_le (min_le_right _ _)).trans_le hrr) (h8.trans_le hrr) h7 rfl
    exact ⟨mem_ball_zero_iff.2 (max_lt (he1.trans_le (min_le_right _ _)) h9),
      congrArg Prod.fst h10, congrArg (fun v => inclusion S n v.2) h10⟩

/-- **Solutions of Cauchy-Riemann equations with parameters.**  If the linearised equation is onto,
with `m` parameters, and its kernel has the basis `(y₀ i, z₀ i)`, then the solutions near zero are a
smooth family over a ball of `ℝ ^ d`, also in the further parameters `P`. -/
theorem exists_solutions [CompleteSpace P] (h : IsCurveFamily ρ j J b)
    (hs : ∀ f ∈ antilinearForms S n, ∃ (y : Fin m → ℝ), ∃ z ∈ realFunctions S n, ∀ p v,
      linearTerm b (0, y) z p v = f p v)
    (y₀ : Fin d → Fin m → ℝ) (z₀ : Fin d → S → Fin n → ℂ) (hz₀ : ∀ i, z₀ i ∈ realFunctions S n)
    (hker : ∀ (y : Fin m → ℝ), ∀ z ∈ realFunctions S n, (∀ p v, linearTerm b (0, y) z p v = 0) ↔
      ∃! c : Fin d → ℝ, y = ∑ i, c i • y₀ i ∧ z = ∑ i, c i • z₀ i) :
    ∃ r > 0, ∃ (y : P × (Fin d → ℝ) → Fin m → ℝ) (z : P × (Fin d → ℝ) → S → Fin n → ℂ),
      ContDiffOn ℝ ∞ y (ball 0 r) ∧
      ContMDiffOn (𝓘(ℝ, P × (Fin d → ℝ)).prod (𝓡∂ 2)) 𝓘(ℝ, Fin n → ℂ) ∞
        (fun x : (P × (Fin d → ℝ)) × S => z x.1 x.2) (ball 0 r ×ˢ univ) ∧
      y 0 = 0 ∧ z 0 = 0 ∧
      (∀ c, fderiv ℝ y 0 (0, c) = ∑ i, c i • y₀ i ∧
        ∀ p, fderiv ℝ (fun x => z x p) 0 (0, c) = ∑ i, c i • z₀ i p) ∧
      (∀ x ∈ ball (0 : P × (Fin d → ℝ)) r, z x ∈ realFunctions S n ∧
        ∀ p v, familyTerm (j (x.1, y x)) (J (x.1, y x)) (b (x.1, y x)) (z x) p v = 0) ∧
      ∃ ε > 0, ∀ e y', ∀ z' ∈ realFunctions S n, ‖e‖ < ε → ‖y'‖ < ε → (∀ p, ‖z' p‖ < ε) →
        (∀ p v, familyTerm (j (e, y')) (J (e, y')) (b (e, y')) z' p v = 0) →
          ∃! c, (e, c) ∈ ball (0 : P × (Fin d → ℝ)) r ∧ y (e, c) = y' ∧ z (e, c) = z' := by
  obtain ⟨κ, hκ⟩ := exists_coordinates h y₀ (fun i => ⟨z₀ i, hz₀ i⟩) hker
  have hc (c c' : Fin d → ℝ) (h1 : ∑ i, c i • y₀ i = ∑ i, c' i • y₀ i)
      (h2 : ∑ i, c i • z₀ i = ∑ i, c' i • z₀ i) : c = c' := by
    have h3 : ∑ i, c i • (⟨z₀ i, hz₀ i⟩ : realFunctions S n) = ∑ i, c' i • ⟨z₀ i, hz₀ i⟩ :=
      Subtype.ext (by simpa using h2)
    rw [← coordinates_sum hκ c, h1, h3, coordinates_sum hκ]
  obtain ⟨r, hr, y, z, h1, h2, h3, h4, h5, h6, ε, hε, h7⟩ := exists_solutions_of_coordinates h hs y₀
    (fun i => ⟨z₀ i, hz₀ i⟩) (fun y z hz => ⟨fun h => ((hker y z hz).1 h).exists, fun ⟨c, h1, h2⟩ =>
      (hker y z hz).2 ⟨c, ⟨h1, h2⟩, fun c' h =>
        hc _ _ (h.1.symm.trans h1) (h.2.symm.trans h2)⟩⟩) κ hκ
  refine ⟨r, hr, y, fun x => z x, h1.fst, h2, h3, congrArg DFunLike.coe h4, fun c => ⟨(h5 c).1,
    fun p => ?_⟩, fun x hx => ⟨(h6 x hx).1, (h6 x hx).2.2⟩, ε, hε,
    fun e y' z' hz' he hy hz h8 => ?_⟩
  · have h9 := ((h1.snd.contDiffAt (ball_mem_nhds 0 hr)).differentiableAt (by simp)).hasFDerivAt
    refine (DFunLike.congr_fun ((ContinuousMap.evalCLM ℝ p).hasFDerivAt.comp 0 h9).fderiv
      (0, c)).trans ?_
    refine (congrArg (fun f : C(S, Fin n → ℂ) => f p) (h5 c).2).trans ?_
    simp only [ContinuousMap.sum_apply, ContinuousMap.smul_apply]
    rfl
  · obtain ⟨h9, h10, h11⟩ := h7 e y' (toMap ⟨z', hz'⟩) hz' he hy
      ((ContinuousMap.norm_lt_iff _ hε).2 hz) h8
    refine ⟨_, ⟨h9, h10, congrArg DFunLike.coe h11⟩, fun c hc => (h6 (e, c) hc.1).2.1.symm.trans ?_⟩
    have h12 : z (e, c) = toMap ⟨z', hz'⟩ := DFunLike.coe_injective hc.2.2
    rw [hc.2.1, h12]

end BareCurves
