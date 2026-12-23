/-
Almost complex structures and symplectic forms at nearby times are uniformly close on compact sets.
-/
import Canon.Lemmas.BareCurves.Family
import Canon.Lemmas.BareCurves.TameCurves

/-!
# Nearby times

A path of almost complex structures that are tamed by a path of symplectic forms gives at each time
a norm for endomorphisms, `SkeinCount.IsWithin`.  On a compact set the norms at nearby times are
comparable, so that structures near one of the path are near all structures at nearby times.

## Main results

* `BareCurves.eventually_isWithin_of_continuousAt`: continuous families near a point.
* `BareCurves.IsSmoothFamily.eventually_isWithin`: smooth families are uniformly continuous on
  compact sets.
* `BareCurves.IsContinuousFamily.exists_nearby`: comparison at nearby times.
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f f' : E [⋀^Fin 2]→L[ℝ] ℝ}
  {A A' : E →L[ℝ] E}

/-- Near the form `f` and the structure `A` the values on complex lines are at least half and at
most twice as large. -/
theorem apply_le_two_mul (hA : ∀ v, A (A v) = -v) (h0 : ∀ v, 0 ≤ f ![v, A v]) {M δ : ℝ}
    (hM : 0 ≤ M) (hf : ∀ v v', |f ![v, v']| ≤ M * √(f ![v, A v]) * √(f ![v', A v'])) (hδ : 0 ≤ δ)
    (hδ' : δ ≤ 1 / 20) (hδM : δ * M ≤ 1 / 4) {v : E}
    (h : f ![(A' - A) v, A ((A' - A) v)] ≤ δ ^ 2 * f ![v, A v])
    (h' : ∀ v w, |f' ![v, w] - f ![v, w]| ≤ δ * (f ![v, A v] + f ![w, A w])) :
    f ![v, A v] ≤ 2 * f' ![v, A' v] ∧ f' ![v, A' v] ≤ 2 * f ![v, A v] := by
  have hAv : f ![A v, A (A v)] = f ![v, A v] := by
    rw [hA, apply_two_neg, ← apply_two_swap]
  have h1 : A' v = A v + (A' - A) v := by simp
  have h2 : f ![A' v, A (A' v)] ≤ 4 * f ![v, A v] := by
    have := apply_two_sub_le h0 (A v) (-((A' - A) v))
    rw [apply_two_neg_neg, sub_neg_eq_add, ← h1, hAv] at this
    have h3 : δ ^ 2 * f ![v, A v] ≤ 1 * f ![v, A v] :=
      mul_le_mul_of_nonneg_right (by nlinarith) (h0 v)
    linarith
  have h3 : |f ![v, (A' - A) v]| ≤ 1 / 4 * f ![v, A v] := by
    refine (hf _ _).trans ?_
    have h4 : √(f ![(A' - A) v, A ((A' - A) v)]) ≤ δ * √(f ![v, A v]) := by
      refine (Real.sqrt_le_sqrt h).trans_eq ?_
      rw [Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ]
    calc M * √(f ![v, A v]) * √(f ![(A' - A) v, A ((A' - A) v)])
        ≤ M * √(f ![v, A v]) * (δ * √(f ![v, A v])) := by gcongr
      _ = δ * M * (√(f ![v, A v]) * √(f ![v, A v])) := by ring
      _ = δ * M * f ![v, A v] := by rw [Real.mul_self_sqrt (h0 v)]
      _ ≤ _ := mul_le_mul_of_nonneg_right hδM (h0 v)
  have h4 := h' v (A' v)
  have h5 : δ * (f ![v, A v] + f ![A' v, A (A' v)]) ≤ 1 / 4 * f ![v, A v] := by
    have := mul_le_mul_of_nonneg_left h2 hδ
    have h6 := mul_le_mul_of_nonneg_right hδ' (h0 v)
    linarith
  have h6 : f ![v, A' v] = f ![v, A v] + f ![v, (A' - A) v] := by
    rw [← apply_two_add, ← h1]
  rw [abs_le] at h3 h4
  constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]

end Pointwise

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- The members of a smooth family are almost complex structures. -/
theorem IsSmoothFamily.isAlmostComplexStructure {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {J : P → EndoField E X} {t₀ : P} (hJ : IsSmoothFamily J t₀) :
    IsAlmostComplexStructure (J t₀) := by
  obtain ⟨O, hO, h, -⟩ := hJ
  exact h t₀ (mem_of_mem_nhds hO)

/-- A continuous family of endomorphisms is close to one of them near each point. -/
theorem eventually_isWithin_of_continuousAt [FiniteDimensional ℝ E] {P : Type} [TopologicalSpace P]
    {σ : SymplecticForm 𝓘(ℝ, E) X} {J : P → EndoField E X} {t₀ : P} {x₀ : X}
    (hJ : ContinuousAt (fun q : P × X => Bundle.TotalSpace.mk'
      (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
      (J q.1 q.2)) (t₀, x₀)) (ht : σ.IsTamed (J t₀)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ q : P × X in 𝓝 (t₀, x₀), IsWithin σ (J t₀) δ q.2 (J q.1 q.2) (J t₀ q.2) := by
  obtain ⟨S, _, A, T, hS, -, hA, hT, hnear⟩ := exists_tangentCoordinates (V := ℝ) (w := fun _ => 0)
    σ hJ contMDiff_const
  have hA' : ContinuousAt (fun x => A (t₀, x)) x₀ :=
    ContinuousAt.comp (f := fun x : X => (t₀, x)) hA (by fun_prop)
  obtain ⟨c, hc, _, -, hcu⟩ := exists_eventually_mul_sq_le hS hA' fun u hu => by
    obtain ⟨h1, -, h3⟩ := hnear.self_of_nhds u (J t₀ x₀ u)
    have h4 : ∀ v, v = u → 0 < S x₀ ![v, A (t₀, x₀) v] → 0 < S x₀ ![u, A (t₀, x₀) u] := by
      rintro _ rfl h
      exact h
    exact h4 _ (hT u) ((ht x₀ u hu).trans_eq (h1.trans (by rw [h3])))
  have h1 : ∀ᶠ q : P × X in 𝓝 (t₀, x₀), ‖S q.2‖ * (‖A (t₀, q.2)‖ * ‖A q - A (t₀, q.2)‖ ^ 2) <
      δ ^ 2 * c := by
    have h2 : ContinuousAt (fun q : P × X => S q.2) (t₀, x₀) :=
      ContinuousAt.comp (f := Prod.snd) hS continuousAt_snd
    have h3 : ContinuousAt (fun q : P × X => A (t₀, q.2)) (t₀, x₀) :=
      ContinuousAt.comp (f := fun q : P × X => (t₀, q.2)) hA (by fun_prop)
    refine (h2.norm.mul (h3.norm.mul ((hA.sub h3).norm.pow 2))).eventually_lt continuousAt_const ?_
    simpa using by positivity
  filter_upwards [h1, continuousAt_snd.eventually (hnear.and hcu)] with q hq ⟨hx, hx'⟩ v
  obtain ⟨t, x⟩ := q
  obtain ⟨h2, -, h3⟩ := hx v (J t₀ x v)
  have h4 : T x ((J t x - J t₀ x) v) = (A (t, x) - A (t₀, x)) (T x v) := by
    rw [sub_apply, map_sub, h3, h3, sub_apply]
  obtain ⟨h5, -, h6⟩ := hx ((J t x - J t₀ x) v) (J t₀ x ((J t x - J t₀ x) v))
  rw [h2, h5, h3, h6, h4]
  set u := T x v
  set B := A (t, x) - A (t₀, x)
  calc S x ![B u, A (t₀, x) (B u)] ≤ ‖S x‖ * ‖B u‖ * ‖A (t₀, x) (B u)‖ :=
        (le_abs_self _).trans (abs_apply_two_le _ _ _)
    _ ≤ ‖S x‖ * (‖B‖ * ‖u‖) * (‖A (t₀, x)‖ * (‖B‖ * ‖u‖)) := by
        gcongr
        · exact B.le_opNorm u
        · exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact B.le_opNorm u)
    _ = ‖S x‖ * (‖A (t₀, x)‖ * ‖B‖ ^ 2) * ‖u‖ ^ 2 := by ring
    _ ≤ δ ^ 2 * c * ‖u‖ ^ 2 := by gcongr
    _ = δ ^ 2 * (c * ‖u‖ ^ 2) := by ring
    _ ≤ _ := by gcongr; exact (hx' u).1

/-- A smooth family of structures is close to one of them on compact sets. -/
theorem IsSmoothFamily.eventually_isWithin [FiniteDimensional ℝ E] {P : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] {σ : SymplecticForm 𝓘(ℝ, E) X}
    {J : P → EndoField E X} {t₀ : P} (hJ : IsSmoothFamily J t₀) (ht : σ.IsTamed (J t₀)) {K : Set X}
    (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝 t₀, ∀ x ∈ K, IsWithin σ (J t₀) δ x (J t x) (J t₀ x) := by
  obtain ⟨O, hO, -, hJO⟩ := hJ
  exact hK.eventually_forall_of_forall_eventually fun x _ => eventually_isWithin_of_continuousAt
    (hJO.contMDiffAt (prod_mem_nhds hO univ_mem)).continuousAt ht hδ

/-- At nearby times the forms have similar values on complex lines, also for structures near those
of the family. -/
theorem IsContinuousFamily.exists_forall_le_two_mul [FiniteDimensional ℝ E] {P : Type}
    [TopologicalSpace P] {σ : P → SymplecticForm 𝓘(ℝ, E) X} {J : P → EndoField E X}
    (hσ' : IsContinuousFamily σ J) {t₀ : P} (hJ : IsAlmostComplexStructure (J t₀))
    (hσ : (σ t₀).IsTamed (J t₀)) {K : Set X} (hK : IsCompact K) {r : ℝ} (hr : 0 < r) :
    ∃ δ > 0, δ ≤ r ∧ ∀ᶠ t in 𝓝 t₀, ∀ x ∈ K,
      ∀ A' : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x,
        IsWithin (σ t₀) (J t₀) δ x A' (J t₀ x) → ∀ v,
          (σ t₀).toFun x ![v, J t₀ x v] ≤ 2 * (σ t).toFun x ![v, A' v] ∧
          (σ t).toFun x ![v, A' v] ≤ 2 * (σ t₀).toFun x ![v, J t₀ x v] := by
  obtain ⟨M, hM, hMK⟩ := exists_forall_abs_le (V := ℝ) (w := fun _ => 0) (σ t₀) hJ hσ
    contMDiff_const hK
  obtain ⟨δ, hδ, hδr, hδ1, hδM⟩ : ∃ δ > 0, δ ≤ r ∧ δ ≤ 1 / 20 ∧ δ * M ≤ 1 / 4 := by
    refine ⟨min r (min (1 / 20) (1 / (4 * (M + 1)))), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), ?_⟩
    calc _ ≤ 1 / (4 * (M + 1)) * M :=
          mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hM
      _ ≤ 1 / 4 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
  refine ⟨δ, hδ, hδr, (hσ' t₀ K hK δ hδ).mono fun t ht x hx A' hA' v => ?_⟩
  exact apply_le_two_mul (E := E) (f := (σ t₀).toFun x) (f' := (σ t).toFun x) (A := J t₀ x)
    (A' := A') (fun v => congrArg (fun L => L v) (hJ.comp_self x)) (apply_nonneg_of_isTamed _ hσ x)
    hM (hMK x hx).1 hδ.le hδ1 hδM (hA' v) (ht x hx)

/-- **Nearby times**: a structure that is close to that of one time is close to those of all nearby
times. -/
theorem IsContinuousFamily.exists_nearby [FiniteDimensional ℝ E] {P : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] {σ : P → SymplecticForm 𝓘(ℝ, E) X}
    {J : P → EndoField E X} (hσ' : IsContinuousFamily σ J) {t₀ : P} (hJ : IsSmoothFamily J t₀)
    (hσ : ∀ t, (σ t).IsTamed (J t)) {K : Set X} (hK : IsCompact K) {r : ℝ} (hr : 0 < r) :
    ∃ ε > 0, ∃ N : Set P, IsOpen N ∧ t₀ ∈ N ∧ ∀ t ∈ N, ∀ x ∈ K,
      (∀ A' : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x,
        IsWithin (σ t) (J t) ε x A' (J t x) → IsWithin (σ t₀) (J t₀) r x A' (J t₀ x) ∧
          (∀ v, (σ t₀).toFun x ![v, A' v] ≤ 4 * (σ t).toFun x ![v, A' v]) ∧
          ∀ s ∈ N, IsWithin (σ s) (J s) (1 / 2) x A' (J s x) ∧
            ∀ v, (σ s).toFun x ![v, J s x v] ≤ 4 * (σ s).toFun x ![v, A' v]) ∧
      ∀ A B : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x, ∀ η,
        IsWithin (σ t) (J t) η x A B → IsWithin (σ t₀) (J t₀) (2 * η) x A B := by
  have hJ₀ := hJ.isAlmostComplexStructure
  obtain ⟨δ, hδ, hδr, hδt⟩ := hσ'.exists_forall_le_two_mul hJ₀ (hσ t₀) hK
    (lt_min hr (by norm_num : (0 : ℝ) < 1 / 8))
  obtain ⟨N, hN, hNo, ht₀⟩ := mem_nhds_iff.1
    (hδt.and (hJ.eventually_isWithin (hσ t₀) hK (by positivity : 0 < δ / 4)))
  have key {t : P} (ht : t ∈ N) {x : X} (hx : x ∈ K) (v : TangentSpace 𝓘(ℝ, E) x) :
      (σ t₀).toFun x ![v, J t₀ x v] ≤ 2 * (σ t).toFun x ![v, J t x v] ∧
        (σ t).toFun x ![v, J t x v] ≤ 2 * (σ t₀).toFun x ![v, J t₀ x v] :=
    (hN ht).1 x hx (J t x) (isWithin_mono (hσ t₀) (by positivity) (by linarith) ((hN ht).2 x hx)) v
  have h1 {t : P} (ht : t ∈ N) {x : X} (hx : x ∈ K)
      {A B : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {η : ℝ}
      (h : IsWithin (σ t) (J t) η x A B) : IsWithin (σ t₀) (J t₀) (2 * η) x A B := fun v => by
    have h2 := mul_le_mul_of_nonneg_left (key ht hx v).2 (sq_nonneg η)
    linarith [(key ht hx ((A - B) v)).1, h v]
  have h2 {t : P} (ht : t ∈ N) {x : X} (hx : x ∈ K)
      {A B : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {η : ℝ}
      (h : IsWithin (σ t₀) (J t₀) η x A B) : IsWithin (σ t) (J t) (2 * η) x A B := fun v => by
    have h3 := mul_le_mul_of_nonneg_left (key ht hx v).1 (sq_nonneg η)
    linarith [(key ht hx ((A - B) v)).2, h v]
  refine ⟨δ / 8, by positivity, N, hNo, ht₀, fun t ht x hx => ⟨fun A' hA' => ?_,
    fun A B η h => h1 ht hx h⟩⟩
  have h3 : IsWithin (σ t₀) (J t₀) (δ / 2) x A' (J t₀ x) := by
    have h4 := isWithin_symm (h1 ht hx hA')
    rw [show 2 * (δ / 8) = δ / 4 by ring] at h4
    have h5 := isWithin_two_mul (hσ t₀) h4 ((hN ht).2 x hx)
    rwa [show 2 * (δ / 4) = δ / 2 by ring] at h5
  have h4 := isWithin_mono (hσ t₀) (by positivity) (half_le_self hδ.le) h3
  refine ⟨isWithin_mono (hσ t₀) hδ.le (hδr.trans (min_le_left _ _)) h4, fun v => ?_,
    fun s hs => ⟨?_, fun v => ?_⟩⟩
  · linarith [((hN ht).1 x hx A' h4 v).1, ((hN ht₀).1 x hx A' h4 v).2]
  · have h5 := isWithin_two_mul (hσ t₀) (isWithin_symm h3)
      (isWithin_symm (isWithin_mono (hσ t₀) (by positivity) (by linarith) ((hN hs).2 x hx)))
    exact isWithin_mono (hσ s) (by positivity) (by linarith [hδr.trans (min_le_right _ _)])
      (h2 hs hx h5)
  · linarith [(key hs hx v).2, ((hN hs).1 x hx A' h4 v).1]

end BareCurves
