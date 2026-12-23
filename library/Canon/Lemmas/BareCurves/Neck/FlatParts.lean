/-
Parts of a curve over which a rotation of the normal planes is constant in flat coordinates.
-/
import Canon.Lemmas.BareCurves.Linear.Forms
import Canon.Lemmas.BareCurves.Linear.Leibniz
import Canon.Lemmas.BareCurves.Linear.Rotation
import Canon.Lemmas.BareCurves.Neck.FlatFields

/-!
# Flat parts of a curve

Near a node a rotation of the normal planes of a curve is constant in flat coordinates.  There the
normal fields are pairs of functions, and those that solve the normal equation are pairs of
holomorphic functions.

## Main definitions

* `BareCurves.IsFlatPart`: the rotation is constant in flat coordinates.
* `BareCurves.flatField φ u F`: fields with given coordinates.
* `BareCurves.flatForm φ u β F`: forms with given coordinates.

## Main results

* `BareCurves.IsFlatPart.chartVector_normalOperator`: **the normal equation** in the coordinates.
* `BareCurves.IsFlatPart.smul_flatField_mem`, `BareCurves.IsFlatPart.flatForm_mem`: functions give
  normal sections and forms.
* `BareCurves.IsFlatPart.exists_section`, `BareCurves.IsFlatPart.exists_near_section`: fields are
  continued to a flat part.
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

section Functions

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {n m : ℕ}

/-- The operator commutes with complex linear maps. -/
theorem dbar_of_eventually_eq_clm (N : (Fin n → ℂ) →L[ℂ] (Fin m → ℂ)) {F : S → Fin n → ℂ}
    {G : S → Fin m → ℂ} {p : S} (hF : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) F p)
    (hG : ∀ᶠ q in 𝓝 p, G q = N (F q)) (a : EuclideanSpace ℝ (Fin 2)) :
    dbar G p a = N (dbar F p a) := by
  have h1 (a) : mvfderiv (𝓡∂ 2) G p a = N (mvfderiv (𝓡∂ 2) F p a) :=
    congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin m → ℂ) => L a)
      (((N.restrictScalars ℝ).hasMFDerivAt.comp p hF.hasMFDerivAt).congr_of_eventuallyEq hG).mfderiv
  refine (congrArg₂ (fun a b => a + Complex.I • b) (h1 a) (h1 (turn a))).trans ?_
  rw [← map_smul, ← map_add]
  rfl
/-- The operator on two functions that are cut off. -/
theorem dbar_of_eventually_eq_cutoff {β : S → ℝ} {F G Z : S → Fin n → ℂ} {p : S}
    (hβ : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ) β p)
    (hF : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) F p)
    (hG : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) G p)
    (hZ : ∀ᶠ q in 𝓝 p, Z q = (1 - β q) • F q + β q • G q) :
    dbar Z p = (1 - β p) • dbar F p + β p • dbar G p - gradTerm n β p (F p - G p) := by
  have h1 (a) : mvfderiv (𝓡∂ 2) Z p a = (1 - β p) • mvfderiv (𝓡∂ 2) F p a +
      β p • mvfderiv (𝓡∂ 2) G p a - mvfderiv (𝓡∂ 2) β p a • (F p - G p) := by
    have h2 : Z =ᶠ[𝓝 p] F + β • (G - F) := hZ.mono fun q hq => by
      rw [hq]
      change _ = F q + β q • (G q - F q)
      module
    have h3 : mvfderiv (𝓡∂ 2) Z p = mvfderiv (𝓡∂ 2) (F + β • (G - F)) p := h2.mfderiv_eq
    rw [h3, mvfderiv_add hF (hβ.smul (hG.sub hF)), mvfderiv_smul hβ (hG.sub hF),
      mvfderiv_sub hG hF]
    simp only [add_apply, smul_apply, sub_apply, ContinuousLinearMap.smulRight_apply, Pi.sub_apply]
    module
  refine ContinuousLinearMap.ext fun a =>
    (congrArg₂ (fun a b => a + Complex.I • b) (h1 a) (h1 (turn a))).trans ?_
  simp only [sub_apply, add_apply, smul_apply, gradTerm_apply]
  change _ = (1 - β p) • (mvfderiv (𝓡∂ 2) F p a + Complex.I • mvfderiv (𝓡∂ 2) F p (turn a)) +
    β p • (mvfderiv (𝓡∂ 2) G p a + Complex.I • mvfderiv (𝓡∂ 2) G p (turn a)) -
      (mvfderiv (𝓡∂ 2) β p a • (F p - G p) + Complex.I • mvfderiv (𝓡∂ 2) β p (turn a) • (F p - G p))
  simp only [← Complex.coe_smul]
  module
end Functions

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {M : Type} {i : M → X}

/-- The vectors that are real in flat coordinates are tangent to the threefold. -/
theorem IsFlatChart.exists_threefoldDeriv_eq [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {J₀ : ℝ → EndoField E X} {φ : ℝ → X → Fin 3 → ℂ}
    {U : Set (ℝ × X)} (h : IsFlatChart J₀ i φ U) {t : ℝ} {m : M} (hm : (t, i m) ∈ U)
    (hi : MDifferentiableAt (𝓡 3) 𝓘(ℝ, E) i m)
    (hi' : Function.Injective (threefoldDeriv (E := E) i m)) {z : Fin 3 → ℂ}
    (hz : ∀ k, (z k).im = 0) :
    ∃ v, chartVector (E := E) (φ t) (i m) (threefoldDeriv i m v) = z := by
  obtain ⟨D, hD, hDi, -⟩ := h.exists_hasMFDerivAt hm
  have hD' : chartVector (E := E) (φ t) (i m) = D := hD.mfderiv
  let L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] Fin 3 → ℝ :=
    LinearMap.pi fun k => Complex.reCLM.toLinearMap ∘ₗ LinearMap.proj k ∘ₗ
      (D.comp (threefoldDeriv i m)).toLinearMap
  have h1 (v k) : ((L v k : ℝ) : ℂ) = D (threefoldDeriv i m v) k :=
    Complex.ext rfl (h.im_apply_mfderiv hm hD hi v k).symm
  have h2 : Function.Injective L := fun v w hvw => hi' (hDi (funext fun k => by
    rw [← h1, ← h1, hvw]))
  obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 h2
    fun k => (z k).re
  refine ⟨v, funext fun k => ?_⟩
  rw [hD', ← h1, hv]
  exact Complex.ext rfl (hz k).symm

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- On the part `V` of the curve `u` the rotation `I` is constant in the flat coordinates `φ`, where
it turns `ξ` to `(0, 0, 1)`, and `(0, 0, 1)` to `-ξ`. -/
structure IsFlatPart (J : EndoField E X) (i : M → X) (u : S → X) (I : S → E →L[ℝ] E)
    (φ : X → Fin 3 → ℂ) (ξ : Fin 3 → ℂ) (l : S → (Fin 3 → ℂ) →L[ℂ] ℂ) (V : Set S) : Prop where
  isOpen : IsOpen V
  exists_isFlatChart : ∃ (J₀ : ℝ → EndoField E X) (ψ : ℝ → X → Fin 3 → ℂ) (U : Set (ℝ × X))
    (t : ℝ), J₀ t = J ∧ ψ t = φ ∧ IsFlatChart J₀ i ψ U ∧ ∀ p ∈ V, (t, u p) ∈ U
  turn_apply : ∀ p ∈ V, ∀ v, let z := chartVector (E := E) φ (u p) v
    chartVector φ (u p) (I p v) = l p z • ![0, 0, 1] - z 2 • ξ
  eventually_eq : ∀ p ∈ V, ∀ᶠ q in 𝓝 p, l q = l p
  form_apply : ∀ p ∈ V, l p ξ = 1 ∧ l p ![0, 0, 1] = 0
  apply_two : ξ 2 = 0
  im_eq_zero : ∀ p ∈ V, p ∈ (𝓡∂ 2).boundary S → ∀ k, (ξ k).im = 0

/-- The field with the coordinates `F`. -/
def flatField (φ : X → Fin 3 → ℂ) (u : S → X) (F : S → Fin 3 → ℂ) (p : S) : E :=
  (chartVector (E := E) φ (u p)).inverse (F p)

/-- The form with the coordinates `F dbar β`. -/
def flatForm (φ : X → Fin 3 → ℂ) (u : S → X) (β : S → ℝ) (F : S → Fin 3 → ℂ) (p : S) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] E :=
  (chartVector (E := E) φ (u p)).inverse.comp (gradTerm 3 β p (F p))

/-- The coordinates of fields that span the normal planes. -/
def flatFrame (ξ : Fin 3 → ℂ) : Fin 4 → Fin 3 → ℂ :=
  ![ξ, Complex.I • ξ, ![0, 0, 1], Complex.I • ![0, 0, 1]]

/-- Forms that are combinations of given ones where `β` is not constant. -/
theorem exists_flatForm_eq (φ : X → Fin 3 → ℂ) (u : S → X) {β : S → ℝ}
    {ξ : Fin 3 → ℂ} {F : S → Fin 3 → ℂ} {c d : S → ℂ} {A : Set S}
    (hF : ∀ p ∈ A, F p = c p • ξ + d p • ![0, 0, 1]) : ∃ a : Fin 4 → S → ℝ,
      (∀ p, p ∈ A ∨ (∃ c, β =ᶠ[𝓝 p] fun _ => c) → flatForm (E := E) φ u β F p =
        ∑ j, a j p • flatForm φ u β (fun _ => flatFrame ξ j) p) ∧
      ∀ j p, a j p = 0 ∨ p ∈ A ∧ |a j p| ≤ max ‖c p‖ ‖d p‖ := by
  classical
  refine ⟨fun j p => if p ∈ A then ![(c p).re, (c p).im, (d p).re, (d p).im] j else 0,
    fun p hp => ?_, fun j p => ?_⟩
  · by_cases hpA : p ∈ A
    · have h1 : F p = (c p).re • ξ + (c p).im • Complex.I • ξ + (d p).re • ![0, 0, 1] +
          (d p).im • Complex.I • ![0, 0, 1] := by
        rw [hF p hpA]
        nth_rw 1 [← Complex.re_add_im (c p), ← Complex.re_add_im (d p)]
        simp only [← Complex.coe_smul]
        module
      simp only [flatForm, h1, map_add, map_smul, ContinuousLinearMap.comp_add,
        ContinuousLinearMap.comp_smul, Fin.sum_univ_four, if_pos hpA]
      rfl
    · obtain ⟨c, hc⟩ := hp.resolve_left hpA
      simp [hpA, flatForm, gradTerm_eq_zero hc]
  · beta_reduce
    split_ifs with hp
    · refine .inr ⟨hp, ?_⟩
      fin_cases j
      exacts [le_max_of_le_left (Complex.abs_re_le_norm _),
        le_max_of_le_left (Complex.abs_im_le_norm _),
        le_max_of_le_right (Complex.abs_re_le_norm _),
        le_max_of_le_right (Complex.abs_im_le_norm _)]
    · exact .inl rfl

namespace IsFlatPart

variable {J : EndoField E X} {u : S → X} {I : S → E →L[ℝ] E} {φ : X → Fin 3 → ℂ} {ξ : Fin 3 → ℂ}
  {l : S → (Fin 3 → ℂ) →L[ℂ] ℂ} {V : Set S} (h : IsFlatPart J i u I φ ξ l V)
include h

/-- Smaller flat parts. -/
theorem mono {V' : Set S} (hV : V' ⊆ V) (hV' : IsOpen V') : IsFlatPart J i u I φ ξ l V' where
  isOpen := hV'
  exists_isFlatChart := by
    obtain ⟨J₀, ψ, U, t, h1, h2, h3, h4⟩ := h.exists_isFlatChart
    exact ⟨J₀, ψ, U, t, h1, h2, h3, fun p hp => h4 p (hV hp)⟩
  turn_apply p hp := h.turn_apply p (hV hp)
  eventually_eq p hp := h.eventually_eq p (hV hp)
  form_apply p hp := h.form_apply p (hV hp)
  apply_two := h.apply_two
  im_eq_zero p hp := h.im_eq_zero p (hV hp)

/-- The coordinates of the curve are smooth. -/
theorem contMDiffAt_chart (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) {p : S} (hp : p ∈ V) :
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) ∞ (fun q => φ (u q)) p := by
  obtain ⟨J₀, ψ, U, t, rfl, rfl, h1, h2⟩ := h.exists_isFlatChart
  exact (h1.contMDiffAt (h2 p hp)).comp p (hu p)

section Point

variable {p : S} (hp : p ∈ V)
include hp

theorem isInvertible (hE : Module.finrank ℝ E = 6) :
    (chartVector (E := E) φ (u p)).IsInvertible := by
  obtain ⟨J₀, ψ, U, t, rfl, rfl, h1, h2⟩ := h.exists_isFlatChart
  exact h1.isInvertible_chartVector hE (h2 p hp)

theorem chartVector_structure (v : E) :
    chartVector (E := E) φ (u p) (structureAt J (u p) v) =
      Complex.I • chartVector (E := E) φ (u p) v := by
  obtain ⟨J₀, ψ, U, t, rfl, rfl, h1, h2⟩ := h.exists_isFlatChart
  exact h1.mfderiv_structure _ (h2 p hp) v

/-- The normal part of a vector in the coordinates. -/
theorem chartVector_normal (v : E) : chartVector (E := E) φ (u p) (-I p (I p v)) =
    l p (chartVector (E := E) φ (u p) v) • ξ + chartVector (E := E) φ (u p) v 2 • ![0, 0, 1] := by
  have h1 := h.turn_apply p hp (I p v)
  rw [h.turn_apply p hp v] at h1
  have h2 : (![0, 0, 1] : Fin 3 → ℂ) 2 = 1 := rfl
  rw [map_neg, h1]
  simp only [map_sub, map_smul, (h.form_apply p hp).1, (h.form_apply p hp).2, Pi.sub_apply,
    Pi.smul_apply, h.apply_two, h2, smul_eq_mul, mul_zero, mul_one]
  module

/-- Vectors with the coordinates `c ξ + d (0, 0, 1)` are normal. -/
theorem form_apply_smul_add {z : Fin 3 → ℂ} (hz : ∃ c d : ℂ, z = c • ξ + d • ![0, 0, 1]) :
    l p z • ξ + z 2 • ![0, 0, 1] = z := by
  obtain ⟨c, d, rfl⟩ := hz
  have h2 : (![0, 0, 1] : Fin 3 → ℂ) 2 = 1 := rfl
  simp only [map_add, map_smul, (h.form_apply p hp).1, (h.form_apply p hp).2, Pi.add_apply,
    Pi.smul_apply, h.apply_two, h2, smul_eq_mul, mul_zero, mul_one, add_zero, zero_add]

variable (hE : Module.finrank ℝ E = 6)
include hE

theorem chartVector_flatField (F : S → Fin 3 → ℂ) :
    chartVector (E := E) φ (u p) (flatField φ u F p) = F p :=
  (h.isInvertible hp hE).self_apply_inverse _

theorem injective : Function.Injective (chartVector (E := E) φ (u p)) :=
  (h.isInvertible hp hE).injective

end Point

variable [IsManifold 𝓘(ℝ, E) ∞ X]

section Operator

variable {z : S → E} (hz : IsSmoothAlong u z) {p : S} (hp : p ∈ V)
include hz hp

/-- The coordinates of smooth fields are smooth. -/
theorem mdifferentiableAt_chartVector : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ)
    (fun q => chartVector φ (u q) (z q)) p := by
  obtain ⟨J₀, ψ, U, t, rfl, rfl, h1, h2⟩ := h.exists_isFlatChart
  exact (h1.contMDiffAt_chartVector (h2 p hp) (hz p)).mdifferentiableAt (by simp)

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  (hu : IsBorderedCurve J i u)
include hu

/-- The linearised equation in the coordinates. -/
theorem chartVector_linearisedEquation (a : EuclideanSpace ℝ (Fin 2)) :
    chartVector φ (u p) (linearisedEquation J u z p a) =
      dbar (fun q => chartVector φ (u q) (z q)) p a := by
  obtain ⟨J₀, ψ, U, t, rfl, rfl, h1, h2⟩ := h.exists_isFlatChart
  exact h1.chartVector_linearisedEquation hu.isAlmostComplexStructure hu.isHolomorphic hz
    (h2 p hp) a

/-- Over a flat part the linearised equation commutes with the rotation. -/
theorem linearisedEquation_turn_apply (hI : IsNormalRotation J u I) :
    linearisedEquation J u (fun q => I q (z q)) p = (I p).comp (linearisedEquation J u z p) := by
  refine ContinuousLinearMap.ext fun a => h.injective hp hu.finrank_eq ?_
  rw [ContinuousLinearMap.comp_apply, h.turn_apply p hp,
    h.chartVector_linearisedEquation (hI.1 z hz) hp hu, h.chartVector_linearisedEquation hz hp hu]
  refine dbar_of_eventually_eq_clm ((l p).smulRight ![0, 0, 1] -
    (ContinuousLinearMap.proj 2 : (Fin 3 → ℂ) →L[ℂ] ℂ).smulRight ξ)
    (h.mdifferentiableAt_chartVector hz hp) ?_ a
  filter_upwards [h.isOpen.mem_nhds hp, h.eventually_eq p hp] with q hq hq'
  rw [h.turn_apply q hq, hq']
  rfl

/-- Over a flat part the normal operator commutes with the rotation. -/
theorem normalOperator_one (hI : IsNormalRotation J u I) :
    normalOperator J u I 1 z p = normalOperator J u I 0 z p := by
  refine ContinuousLinearMap.ext fun a => ?_
  simp only [normalOperator, h.linearisedEquation_turn_apply hz hp hu hI]
  simp [← add_smul]

variable (hn : ∀ q, I q (I q (z q)) = -z q)
include hn

/-- The normal equation in the coordinates. -/
theorem chartVector_normalOperator (a : EuclideanSpace ℝ (Fin 2)) :
    chartVector φ (u p) (normalOperator J u I 0 z p a) =
      dbar (fun q => chartVector φ (u q) (z q)) p a := by
  have h1 : normalOperator J u I 0 z p a = -I p (I p (linearisedEquation J u z p a)) := by
    simp [normalOperator]
  rw [h1, h.chartVector_normal hp, h.chartVector_linearisedEquation hz hp hu]
  refine (dbar_of_eventually_eq_clm ((l p).smulRight ξ +
    (ContinuousLinearMap.proj 2 : (Fin 3 → ℂ) →L[ℂ] ℂ).smulRight ![0, 0, 1])
    (h.mdifferentiableAt_chartVector hz hp) ?_ a).symm
  filter_upwards [h.isOpen.mem_nhds hp, h.eventually_eq p hp] with q hq hq'
  have h2 := h.chartVector_normal hq (z q)
  rw [hn, neg_neg, hq'] at h2
  exact h2

/-- The normal equation for a field that is the sum of two solutions, which are cut off. -/
theorem normalOperator_eq {β : S → ℝ} (hβ : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ) β p)
    {F G : S → Fin 3 → ℂ} (hF : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) F p)
    (hG : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) G p)
    (hFG : ∀ᶠ q in 𝓝 p, chartVector φ (u q) (z q) = (1 - β q) • F q + β q • G q)
    (hF0 : dbar F p = 0) (hG0 : dbar G p = 0) :
    normalOperator J u I 0 z p = -flatForm φ u β (F - G) p := by
  refine ContinuousLinearMap.ext fun a => h.injective hp hu.finrank_eq ?_
  have h3 : chartVector φ (u p) (flatForm φ u β (F - G) p a) = gradTerm 3 β p (F p - G p) a :=
    (h.isInvertible hp hu.finrank_eq).self_apply_inverse _
  rw [h.chartVector_normalOperator hz hp hu hn, dbar_of_eventually_eq_cutoff hβ hF hG hFG, hF0, hG0]
  refine Eq.trans ?_ ((map_neg (chartVector φ (u p)) _).trans (congrArg Neg.neg h3)).symm
  simp

end Operator

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  (hu : IsBorderedCurve J i u)
include hu

/-- Holomorphic functions of the coordinates are holomorphic on the curve. -/
theorem dbar_comp_eq_zero {n : ℕ} {p : S} (hp : p ∈ V) {H : (Fin 3 → ℂ) → Fin n → ℂ}
    (hH : DifferentiableAt ℂ H (φ (u p))) : dbar (fun q => H (φ (u q))) p = 0 := by
  have h1 := (h.contMDiffAt_chart hu.contMDiff hp).mdifferentiableAt (by simp)
  have h2 := (hH.hasFDerivAt.restrictScalars ℝ).hasMFDerivAt.comp p h1.hasMFDerivAt
  have h3 (a) : mvfderiv (𝓡∂ 2) (fun q => φ (u q)) p (turn a) =
      Complex.I • mvfderiv (𝓡∂ 2) (fun q => φ (u q)) p a := by
    have h4 (a) : mvfderiv (𝓡∂ 2) (fun q => φ (u q)) p a =
        chartVector (E := E) φ (u p) (curveDeriv u p a) := by
      obtain ⟨J₀, ψ, U, t, rfl, rfl, h5, h6⟩ := h.exists_isFlatChart
      exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 3 → ℂ) => L a)
        (mfderiv_comp p ((h5.contMDiffAt (h6 p hp)).mdifferentiableAt (by simp))
          ((hu.contMDiff p).mdifferentiableAt (by simp)))
    refine (h4 _).trans (Eq.trans ?_ (congrArg (Complex.I • ·) (h4 a)).symm)
    rw [hu.isHolomorphic, h.chartVector_structure hp]
  have h4 (a) : mvfderiv (𝓡∂ 2) (fun q => H (φ (u q))) p a =
      fderiv ℂ H (φ (u p)) (mvfderiv (𝓡∂ 2) (fun q => φ (u q)) p a) :=
    congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ) => L a) h2.mfderiv
  refine ContinuousLinearMap.ext fun a =>
    (congrArg₂ (fun a b => a + Complex.I • b) (h4 a) (h4 (turn a))).trans ?_
  rw [h3, map_smul, smul_smul, Complex.I_mul_I, neg_one_smul, add_neg_cancel]
  rfl

variable {β : S → ℝ} (hβ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ β)
include hβ

/-- Functions give normal sections, after they are cut off. -/
theorem smul_flatField_mem (hβV : tsupport β ⊆ V) {F : S → Fin 3 → ℂ}
    (hF : ∀ p ∈ tsupport β, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) ∞ F p ∧
      (∃ c d : ℂ, F p = c • ξ + d • ![0, 0, 1]) ∧ (p ∈ (𝓡∂ 2).boundary S → ∀ k, (F p k).im = 0)) :
    (fun p => β p • flatField (E := E) φ u F p) ∈ normalSections u i I := by
  have h0 {p} (hp : β p ≠ 0) : p ∈ tsupport β := subset_tsupport _ hp
  have hE := hu.finrank_eq
  have hn {p} (hp : p ∈ tsupport β) :
      -I p (I p (flatField (E := E) φ u F p)) = flatField φ u F p := by
    refine h.injective (hβV hp) hE ((h.chartVector_normal (hβV hp) _).trans ?_)
    rw [h.chartVector_flatField (hβV hp) hE]
    exact h.form_apply_smul_add (hβV hp) (hF p hp).2.1
  refine ⟨fun p => contMDiffAt_field_iff.2 ⟨hu.contMDiff p, ?_⟩, fun p => ?_, fun p hp => ?_⟩
  · simp only [map_smul]
    refine contMDiffAt_smul_of_tsupport (hβ p) fun hp => (contMDiffAt_field_iff.1 ?_).2
    obtain ⟨J₀, ψ, U, t, rfl, rfl, h1, h2⟩ := h.exists_isFlatChart
    exact h1.contMDiffAt_inverse (h2 _ (hβV hp)) hE (hu.contMDiff p) (hF p hp).1
  · by_cases hp : β p = 0
    · simp [hp]
    · rw [map_smul, map_smul, ← smul_neg]
      exact congrArg _ (neg_eq_iff_eq_neg.1 (hn (h0 hp)))
  · obtain ⟨m, hm⟩ := hu.mapsTo hp
    by_cases hp' : β p = 0
    · exact ⟨m, hm, 0, by simp [hp']⟩
    · obtain ⟨v, hv⟩ : ∃ v, threefoldDeriv i m v = flatField (E := E) φ u F p := by
        obtain ⟨J₀, ψ, U, t, rfl, rfl, h1, h2⟩ := h.exists_isFlatChart
        obtain ⟨v, hv⟩ := h1.exists_threefoldDeriv_eq (t := t) (m := m) (by
          rw [hm]
          exact h2 p (hβV (h0 hp'))) (hu.isSmoothEmbedding.contMDiff.mdifferentiable (by simp) m)
          (fun a b hab => sub_eq_zero.1 (hu.isTotallyReal m (a - b) 0 (by simp [hab])))
          ((hF p (h0 hp')).2.2 hp)
        refine ⟨v, h.injective (hβV (h0 hp')) hE ?_⟩
        rw [h.chartVector_flatField (hβV (h0 hp')) hE, ← hv, hm]
      refine ⟨m, hm, β p • v, ?_⟩
      beta_reduce
      rw [map_smul, map_smul, map_smul, ← smul_neg, hv, hn (h0 hp')]

/-- **Sections over a flat part.**  A normal field `z` off the flat part is continued to the flat
part by a solution with the coordinates `G`; the normal equation sees their difference where they
are cut off. -/
theorem exists_section (hβV : tsupport β ⊆ V) {z : S → E}
    (hz : (fun p => (1 - β p) • z p) ∈ normalSections u i I) {G : S → Fin 3 → ℂ}
    (hG : ∀ p ∈ V, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) ∞ G p ∧
      (∃ c d : ℂ, G p = c • ξ + d • ![0, 0, 1]) ∧ (p ∈ (𝓡∂ 2).boundary S → ∀ k, (G p k).im = 0))
    (hG0 : ∀ p ∈ V, dbar G p = 0) (hz0 : ∀ p ∈ V, β =ᶠ[𝓝 p] 1 ∨
      MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (fun q => chartVector φ (u q) (z q)) p ∧
        dbar (fun q => chartVector φ (u q) (z q)) p = 0) :
    (fun p => (1 - β p) • z p + β p • flatField φ u G p) ∈ normalSections u i I ∧ ∀ p ∈ V,
      normalOperator J u I 0 (fun p => (1 - β p) • z p + β p • flatField φ u G p) p =
        -flatForm φ u β (fun q => chartVector φ (u q) (z q) - G q) p := by
  have hE := hu.finrank_eq
  obtain ⟨U0, hU⟩ := exists_normalSections_eq (I := I) (i := i) hu.contMDiff fun p hp =>
    (hu.mapsTo hp).imp fun m hm => ⟨hm, fun m' hm' =>
      hu.isSmoothEmbedding.isEmbedding.injective (hm'.trans hm.symm)⟩
  have h1 : (fun p => (1 - β p) • z p + β p • flatField φ u G p) ∈ normalSections u i I := by
    have h2 := h.smul_flatField_mem hu hβ hβV fun p hp => hG p (hβV hp)
    rw [← hU] at hz h2 ⊢
    exact U0.add_mem hz h2
  refine ⟨h1, fun p hp => ?_⟩
  have hGp := (hG p hp).1.mdifferentiableAt (by simp)
  have h2 : ∀ᶠ q in 𝓝 p, chartVector φ (u q) ((1 - β q) • z q + β q • flatField φ u G q) =
      (1 - β q) • chartVector φ (u q) (z q) + β q • G q := by
    filter_upwards [h.isOpen.mem_nhds hp] with q hq
    rw [map_add, map_smul, map_smul, h.chartVector_flatField hq hE]
  rcases hz0 p hp with h3 | ⟨h3, h4⟩
  · have h4 := h.normalOperator_eq (F := G) (G := G) h1.1 hp hu h1.2.1
      ((hβ p).mdifferentiableAt (by simp)) hGp hGp (by
        filter_upwards [h2, h3] with q hq hq'
        rw [hq, hq']
        simp) (hG0 p hp) (hG0 p hp)
    rw [h4]
    simp [flatForm, gradTerm_eq_zero h3]
  · exact h.normalOperator_eq h1.1 hp hu h1.2.1 ((hβ p).mdifferentiableAt (by simp)) h3 hGp h2
      h4 (hG0 p hp)

/-- **Solutions over thin parts as sections over the discs.**  Over the flat part the normal field
`z` has the coordinates `G + x σ ξ` with `G` holomorphic, up to small terms.  It is continued by
`G`, and the small terms enter the equation. -/
theorem exists_near_section (hβV : tsupport β ⊆ V) {z : S → E}
    (hz : (fun p => (1 - β p) • z p) ∈ normalSections u i I)
    {G : S → Fin 3 → ℂ} (hG : ∀ p ∈ V, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) ∞ G p ∧
      (∃ c d : ℂ, G p = c • ξ + d • ![0, 0, 1]) ∧ (p ∈ (𝓡∂ 2).boundary S → ∀ k, (G p k).im = 0))
    (hG0 : ∀ p ∈ V, dbar G p = 0) {A : Set S} (hA : A ⊆ V)
    (hβA : ∀ p ∈ V \ A, ∃ c, β =ᶠ[𝓝 p] fun _ => c) (hzn : ∀ p ∈ A, I p (I p (z p)) = -z p)
    (hz0 : ∀ p ∈ V, β =ᶠ[𝓝 p] 1 ∨
      MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (fun q => chartVector φ (u q) (z q)) p ∧
        dbar (fun q => chartVector φ (u q) (z q)) p = 0) (σ : S → ℂ) (x : ℝ) :
    ∃ w ∈ normalSections u i I, ∃ a : Fin 4 → S → ℝ, (∀ p, β p = 0 → w p = z p) ∧
      (∀ p ∈ V, β p = 1 → chartVector φ (u p) (w p) = G p) ∧
      (∀ p ∈ V, normalOperator J u I 0 w p + x • flatForm φ u β (fun q => σ q • ξ) p =
        ∑ j, a j p • flatForm φ u β (fun _ => flatFrame ξ j) p) ∧
      ∀ j p, a j p = 0 ∨ p ∈ A ∧ |a j p| ≤
        max ‖l p (chartVector (E := E) φ (u p) (z p) - G p) - x * σ p‖
          ‖(chartVector (E := E) φ (u p) (z p) - G p) 2‖ := by
  obtain ⟨h1, h2⟩ := h.exists_section hu hβ hβV hz hG hG0 hz0
  let F (p : S) : Fin 3 → ℂ := chartVector (E := E) φ (u p) (z p) - G p
  have h3 (p) (hp : p ∈ A) : x • σ p • ξ - F p = (-(l p (F p) - x * σ p)) • ξ +
      (-F p 2) • ![0, 0, 1] := by
    have h4 := h.chartVector_normal (hA hp) (z p)
    rw [hzn p hp, neg_neg] at h4
    obtain ⟨c, d, hcd⟩ := (hG p (hA hp)).2.1
    have h5 := h.form_apply_smul_add (hA hp) (z := F p) ⟨_ - c, _ - d, by
      simp only [F]
      rw [h4, hcd]
      module⟩
    conv_lhs => rw [← h5]
    simp only [← Complex.coe_smul]
    module
  obtain ⟨a, h4, h5⟩ := exists_flatForm_eq (E := E) φ u (β := β) h3
  refine ⟨_, h1, a, fun p hp => by simp [hp], fun p hp hp' => ?_, fun p hp => ?_, fun j p => ?_⟩
  · simp [hp', h.chartVector_flatField hp hu.finrank_eq]
  · rw [h2 p hp, ← h4 p ((em (p ∈ A)).imp_right fun h6 => hβA p ⟨hp, h6⟩)]
    simp only [flatForm, map_sub, map_smul, ContinuousLinearMap.comp_sub,
      ContinuousLinearMap.comp_smul, F]
    abel
  · simpa only [norm_neg] using h5 j p

variable [BorderedRiemannSurface S]

/-- Forms with values in the normal planes. -/
theorem flatForm_mem {F : S → Fin 3 → ℂ} (hF : ∀ p, (∃ c, β =ᶠ[𝓝 p] fun _ => c) ∨
      p ∈ V ∧ ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) ∞ F p ∧ ∃ c d : ℂ, F p = c • ξ + d • ![0, 0, 1]) :
    flatForm φ u β F ∈ bundleForms J u fun p => -(I p).comp (I p) := by
  have h0 {p : S} (hp : ∃ c, β =ᶠ[𝓝 p] fun _ => c) : ∀ᶠ q in 𝓝 p,
      flatForm (E := E) φ u β F q = 0 := by
    obtain ⟨c, hc⟩ := hp
    filter_upwards [hc.eventuallyEq_nhds] with q hq
    rw [flatForm, gradTerm_eq_zero hq, zero_apply, ContinuousLinearMap.comp_zero]
  refine ⟨fun v => ?_, fun p a => ?_⟩
  · have hpr : ContMDiff (𝓡∂ 2).tangent (𝓡∂ 2) ∞ fun w : TangentBundle (𝓡∂ 2) S => w.1 :=
      Bundle.contMDiff_proj _
    rcases hF v.1 with hc | ⟨hp, hFp, -⟩
    · have h2 : ContMDiffAt (𝓡∂ 2).tangent 𝓘(ℝ, E).tangent ∞ (fun w : TangentBundle (𝓡∂ 2) S =>
          (⟨u w.1, (0 : E)⟩ : TangentBundle 𝓘(ℝ, E) X)) v :=
        contMDiffAt_field_iff.2 ⟨(hu.contMDiff.comp hpr) v, by simpa using contMDiffAt_const⟩
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [(hpr v).continuousAt.eventually (h0 hc)] with w hw
      exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E =>
        (⟨u w.1, L w.2⟩ : TangentBundle 𝓘(ℝ, E) X)) hw
    · obtain ⟨J₀, ψ, U, t, rfl, rfl, h1, h2⟩ := h.exists_isFlatChart
      refine h1.contMDiffAt_inverse (f := fun w : TangentBundle (𝓡∂ 2) S => u w.1) (h2 _ hp)
        hu.finrank_eq ((hu.contMDiff.comp hpr) v) (z := fun w => gradTerm 3 β w.1 (F w.1) w.2) ?_
      have h3 := contMDiffAt_mfderiv (v := v) (hβ v.1)
      have h4 := (contMDiffAt_mfderiv (v := ⟨v.1, turn v.2⟩) (hβ v.1)).comp v
        contMDiff_turn.contMDiffAt
      have h5 := hFp.comp v (hpr v)
      exact (h3.smul h5).add ((contDiff_const_smul Complex.I).contMDiff.contMDiffAt.comp v
        (h4.smul h5))
  · rcases hF p with hc | ⟨hp, -, hn⟩
    · simp [(h0 hc).self_of_nhds]
    · have h3 (a) : chartVector φ (u p) (flatForm φ u β F p a) = gradTerm 3 β p (F p) a :=
        (h.isInvertible hp hu.finrank_eq).self_apply_inverse _
      constructor
      · refine h.injective hp hu.finrank_eq ((h.chartVector_normal hp _).trans ?_)
        rw [h3]
        refine h.form_apply_smul_add hp ?_
        obtain ⟨c, d, hcd⟩ := hn
        refine ⟨(differential β p a + Complex.I * differential β p (turn a)) * c,
          (differential β p a + Complex.I * differential β p (turn a)) * d, ?_⟩
        rw [gradTerm_apply, hcd]
        simp only [← Complex.coe_smul]
        module
      · refine h.injective hp hu.finrank_eq ?_
        rw [map_neg, h.chartVector_structure hp, h3, h3, gradTerm_apply, gradTerm_apply, turn_turn,
          map_neg]
        simp only [← Complex.coe_smul, smul_add, smul_smul, ← mul_assoc, Complex.I_mul_I]
        push_cast
        module

end IsFlatPart

end BareCurves

end
