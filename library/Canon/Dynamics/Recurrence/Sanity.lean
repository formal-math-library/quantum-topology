import Canon.Dynamics.Recurrence
import Mathlib.Dynamics.Minimal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Canon.Geometry.Manifold.Riemannian.GradientFlow
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

open Set MeasureTheory
open scoped Pointwise

section Measure

/-- A symmetric interval is disjoint from its translate by more than its length. -/
theorem Icc_inter_image_add_const_eq_empty {a t : ℝ} (ht : 2 * a < t) :
    Icc (-a) a ∩ (fun x ↦ x + t) '' Icc (-a) a = ∅ := by
  rw [image_add_const_Icc]
  ext x
  simp only [mem_inter_iff, mem_Icc, mem_empty_iff_false, iff_false]
  rintro ⟨⟨_, h1⟩, h2, _⟩
  linarith

/-- The intervals `[-n, n]` exhaust the line. -/
theorem iUnion_Icc_neg_natCast : ⋃ n : ℕ, Icc (-(n : ℝ)) n = univ :=
  eq_univ_of_forall fun x ↦ by
    obtain ⟨n, hn⟩ := exists_nat_ge |x|
    exact mem_iUnion.2 ⟨n, abs_le.1 hn⟩

/-- Under translation, `[-n, n]` eventually does not return. -/
theorem isEventuallyNonreturning_translation_Icc (n : ℕ) :
    IsEventuallyNonreturning (fun t x : ℝ ↦ x + t) volume (Icc (-(n : ℝ)) n) :=
  ⟨measurableSet_Icc, 2 * n + 1, by positivity, fun t ht ↦ by
    show volume (Icc (-(n : ℝ)) n ∩ (fun x ↦ x + t) '' Icc (-(n : ℝ)) n) = 0
    rw [Icc_inter_image_add_const_eq_empty (by linarith)]
    exact measure_empty⟩

/-- A null set eventually does not return, even under the trivial flow, under which it returns
at every time: non-return is measured by `μ`. -/
theorem isEventuallyNonreturning_id_singleton :
    IsEventuallyNonreturning (fun (_ : ℝ) (x : ℝ) ↦ x) volume {0} :=
  ⟨measurableSet_singleton 0, 1, one_pos, fun _ _ ↦ by simp⟩

/-- Translation on the line is not recurrent. -/
theorem not_isRecurrentFlow_translation : ¬ IsRecurrentFlow (fun t x : ℝ ↦ x + t) volume := by
  intro h
  obtain ⟨t, ht, hne⟩ := h (Icc (-1) 1) measurableSet_Icc
    (by rw [Real.volume_Icc, Ne, ENNReal.ofReal_eq_zero]; norm_num) 3 (by norm_num)
  apply hne
  show volume (Icc (-1 : ℝ) 1 ∩ (fun x ↦ x + t) '' Icc (-1) 1) = 0
  rw [Icc_inter_image_add_const_eq_empty (by linarith)]
  exact measure_empty

/-- Translation on the line is dissipative. -/
theorem isDissipativeFlow_translation : IsDissipativeFlow (fun t x : ℝ ↦ x + t) volume :=
  ⟨fun n ↦ Icc (-(n : ℝ)) n, isEventuallyNonreturning_translation_Icc, by
    rw [iUnion_Icc_neg_natCast, compl_univ]
    exact measure_empty⟩

/-- The trivial flow on the line is recurrent. -/
theorem isRecurrentFlow_id : IsRecurrentFlow (fun (_ : ℝ) (x : ℝ) ↦ x) volume :=
  fun _ _ hA T _ ↦ ⟨T, le_rfl, by simpa only [image_id', inter_self] using hA⟩

/-- The trivial flow on the line is not dissipative. -/
theorem not_isDissipativeFlow_id : ¬ IsDissipativeFlow (fun (_ : ℝ) (x : ℝ) ↦ x) volume := by
  rintro ⟨A, hA, hcov⟩
  have hnull : volume (⋃ n, A n) = 0 := measure_iUnion_null fun n ↦ by
    obtain ⟨-, T, -, h⟩ := hA n
    simpa only [image_id', inter_self] using h (T + 1) (by linarith)
  have h' := measure_union_null hnull hcov
  rw [union_compl_self, Real.volume_univ] at h'
  exact ENNReal.top_ne_zero h'

/-- The unit-speed recurrenceRotation `φ_t(x) = x + t` of the circle `ℝ/ℤ`. -/
noncomputable def recurrenceRotation (t : ℝ) (x : UnitAddCircle) : UnitAddCircle := x + t

/-- At integer times the recurrenceRotation of `ℝ/ℤ` is the identity. -/
theorem rotation_natCast (N : ℕ) : recurrenceRotation N = id := by
  funext x
  have h : ((N : ℝ) : UnitAddCircle) = 0 := (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨N, by simp⟩
  simp [recurrenceRotation, h]

/-- The recurrenceRotation of the circle is recurrent. -/
theorem isRecurrentFlow_rotation : IsRecurrentFlow recurrenceRotation volume := fun _ _ hA T _ ↦
  ⟨⌈T⌉₊, Nat.le_ceil T, by rwa [rotation_natCast, image_id, inter_self]⟩

/-- The recurrenceRotation of the circle is not dissipative, although a point meets every orbit
and never returns. -/
theorem not_isDissipativeFlow_rotation : ¬ IsDissipativeFlow recurrenceRotation volume := by
  rintro ⟨A, hA, hcov⟩
  have hnull : volume (⋃ n, A n) = 0 := measure_iUnion_null fun n ↦ by
    obtain ⟨-, T, -, h⟩ := hA n
    have h' := h ((⌈T + 1⌉₊ : ℕ) : ℝ) (by have := Nat.le_ceil (T + 1); linarith)
    rwa [rotation_natCast, image_id, inter_self] at h'
  have h' := measure_union_null hnull hcov
  rw [union_compl_self, UnitAddCircle.measure_univ] at h'
  exact one_ne_zero h'

/-- Translation on the line has a Hopf decomposition with empty recurrent part. -/
theorem exists_hopfDecomposition_translation :
    ∃ D : HopfDecomposition (fun t x : ℝ ↦ x + t) volume, D.recurrentPart = ∅ :=
  ⟨{ dissipativePart := univ
     exists_eq_iUnion := ⟨fun n ↦ Icc (-(n : ℝ)) n, isEventuallyNonreturning_translation_Icc,
       iUnion_Icc_neg_natCast.symm⟩
     ae_subset := fun _ _ ↦ Filter.Eventually.of_forall fun x _ ↦ mem_univ x },
    compl_univ⟩

/-- For translation on the line, the recurrent part of every Hopf decomposition is null. -/
theorem volume_recurrentPart_translation
    (D : HopfDecomposition (fun t x : ℝ ↦ x + t) volume) : volume D.recurrentPart = 0 := by
  refine measure_mono_null (t := ⋃ n : ℕ, Icc (-(n : ℝ)) n \ D.dissipativePart) ?_
    (measure_iUnion_null fun n ↦
      ae_le_set.1 (D.ae_subset _ (isEventuallyNonreturning_translation_Icc n)))
  intro x hx
  have hx' : x ∈ ⋃ n : ℕ, Icc (-(n : ℝ)) n := by
    rw [iUnion_Icc_neg_natCast]
    exact mem_univ x
  obtain ⟨n, hn⟩ := mem_iUnion.1 hx'
  exact mem_iUnion.2 ⟨n, hn, hx⟩

/-- For the trivial flow on the line, the dissipative part of every Hopf decomposition is null. -/
theorem volume_dissipativePart_id
    (D : HopfDecomposition (fun (_ : ℝ) (x : ℝ) ↦ x) volume) : volume D.dissipativePart = 0 := by
  obtain ⟨A, hA, hD⟩ := D.exists_eq_iUnion
  rw [hD]
  refine measure_iUnion_null fun n ↦ ?_
  obtain ⟨-, T, -, h⟩ := hA n
  simpa only [image_id', inter_self] using h (T + 1) (by linarith)

end Measure

section Minimal

variable (G : Type*) {α : Type*} [Group G] [MulAction G α] [TopologicalSpace α]

/-- The empty set is not a minimal set. -/
theorem not_isMinimalSet_empty : ¬ MulAction.IsMinimalSet G (∅ : Set α) :=
  fun h ↦ Set.not_nonempty_empty h.1

/-- In a T₁ space, a fixed point is a minimal set. -/
theorem isMinimalSet_singleton_of_fixed [T1Space α] (x : α) (hx : ∀ g : G, g • x = x) :
    MulAction.IsMinimalSet G ({x} : Set α) :=
  ⟨singleton_nonempty x, isClosed_singleton, fun g ↦ by simp [smul_set_singleton, hx],
    fun _ hL hne _ _ ↦ hne.subset_singleton_iff.1 hL⟩

/-- The whole (nonempty) space is a minimal set exactly when the action is minimal in Mathlib's
sense (every orbit is dense). -/
theorem isMinimalSet_univ_iff [Nonempty α] [ContinuousConstSMul G α] :
    MulAction.IsMinimalSet G (univ : Set α) ↔ MulAction.IsMinimal G α := by
  rw [isMinimal_iff_isClosed_smul_invariant G]
  constructor
  · rintro ⟨-, -, -, h⟩ s hs hinv
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact Or.inl rfl
    · exact Or.inr (h s (subset_univ s) hne hs hinv)
  · intro h
    exact ⟨univ_nonempty, isClosed_univ, fun _ ↦ subset_univ _,
      fun L _ hne hL hinv ↦ (h L hL hinv).resolve_left hne.ne_empty⟩

end Minimal

noncomputable section HopfGeodesicFlow

open Real

namespace GeodesicFlowH2

/-- The Minkowski form `⟨a, b⟩ = -a₀b₀ + a₁b₁ + a₂b₂` on `ℝ^{2,1} = ℝ × ℝ × ℝ`. -/
def minkowski (a b : ℝ × ℝ × ℝ) : ℝ := -(a.1 * b.1) + a.2.1 * b.2.1 + a.2.2 * b.2.2

/-- `(x, v)` is a unit tangent vector of the hyperboloid `ℍ²`: `⟨x, x⟩ = -1`, `x₀ > 0`,
`⟨x, v⟩ = 0` and `⟨v, v⟩ = 1`. -/
def IsUnitTangentH2 (p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) : Prop :=
  minkowski p.1 p.1 = -1 ∧ 0 < p.1.1 ∧ minkowski p.1 p.2 = 0 ∧ minkowski p.2 p.2 = 1

/-- The unit tangent bundle `T¹ℍ²` of the hyperbolic plane, in the hyperboloid model. -/
abbrev UnitTangentH2 : Type := {p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) // IsUnitTangentH2 p}

/-- On `T¹ℍ²`, `v₀² + 1 ≤ x₀²`: the time component of `v` is dominated by that of `x`. -/
theorem sq_add_one_le_sq {p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hp : IsUnitTangentH2 p) :
    p.2.1 ^ 2 + 1 ≤ p.1.1 ^ 2 := by
  rcases p with ⟨⟨x₀, x₁, x₂⟩, ⟨v₀, v₁, v₂⟩⟩
  obtain ⟨hxx, -, hxv, hvv⟩ := hp
  simp only [minkowski] at hxx hxv hvv ⊢
  have key : x₀ ^ 2 - 1 - v₀ ^ 2 = (x₁ * v₂ - x₂ * v₁) ^ 2 := by
    linear_combination (-(x₀ ^ 2 - 1) - (x₁ ^ 2 + x₂ ^ 2 - x₀ ^ 2 + 1)) * hvv -
      (1 + v₀ ^ 2) * hxx + (2 * x₀ * v₀ + (x₁ * v₁ + x₂ * v₂ - x₀ * v₀)) * hxv
  nlinarith [sq_nonneg (x₁ * v₂ - x₂ * v₁)]

/-- On `T¹ℍ²`, `x₀ + v₀ > 0` and `x₀ - v₀ > 0`. -/
theorem add_pos_and_sub_pos {p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hp : IsUnitTangentH2 p) :
    0 < p.1.1 + p.2.1 ∧ 0 < p.1.1 - p.2.1 := by
  have h := sq_add_one_le_sq hp
  have h0 := hp.2.1
  constructor <;> nlinarith [sq_nonneg (p.1.1 + p.2.1), sq_nonneg (p.1.1 - p.2.1)]

/-- The time component of `φ_t(x, v)` in exponential form. -/
theorem cosh_mul_add_sinh_mul (t a b : ℝ) :
    cosh t * a + sinh t * b = (exp t * (a + b) + exp (-t) * (a - b)) / 2 := by
  rw [cosh_eq, sinh_eq]
  ring

/-- The geodesic flow on `T¹ℍ²`: `φ_t(x, v) = (cosh t · x + sinh t · v, sinh t · x + cosh t · v)`,
the unit-speed geodesic through `x` in direction `v` with its velocity. -/
def geodesicFlow (t : ℝ) (p : UnitTangentH2) : UnitTangentH2 :=
  ⟨(cosh t • p.1.1 + sinh t • p.1.2, sinh t • p.1.1 + cosh t • p.1.2), by
    obtain ⟨hxx, hx0, hxv, hvv⟩ := p.2
    have hcs := cosh_sq_sub_sinh_sq t
    simp only [minkowski] at hxx hxv hvv
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [minkowski, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linear_combination cosh t ^ 2 * hxx + 2 * cosh t * sinh t * hxv + sinh t ^ 2 * hvv - hcs
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      rw [cosh_mul_add_sinh_mul]
      obtain ⟨h1, h2⟩ := add_pos_and_sub_pos p.2
      positivity
    · simp only [minkowski, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linear_combination cosh t * sinh t * hxx + (cosh t ^ 2 + sinh t ^ 2) * hxv +
        cosh t * sinh t * hvv
    · simp only [minkowski, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linear_combination sinh t ^ 2 * hxx + 2 * cosh t * sinh t * hxv + cosh t ^ 2 * hvv + hcs⟩

/-- Geodesic polar coordinates on `T¹ℍ²`: the base point `(cosh r, sinh r cos α, sinh r sin α)`
and the unit vector at angle `θ` from the radial direction. -/
def polarFrame (q : ℝ × ℝ × ℝ) : UnitTangentH2 :=
  ⟨((cosh q.1, sinh q.1 * cos q.2.1, sinh q.1 * sin q.2.1),
    (cos q.2.2 * sinh q.1, cos q.2.2 * cosh q.1 * cos q.2.1 - sin q.2.2 * sin q.2.1,
      cos q.2.2 * cosh q.1 * sin q.2.1 + sin q.2.2 * cos q.2.1)), by
    have h1 := sin_sq_add_cos_sq q.2.1
    have h2 := cosh_sq_sub_sinh_sq q.1
    have h3 := sin_sq_add_cos_sq q.2.2
    refine ⟨?_, cosh_pos q.1, ?_, ?_⟩ <;> simp only [minkowski]
    · linear_combination sinh q.1 ^ 2 * h1 - h2
    · linear_combination cos q.2.2 * cosh q.1 * sinh q.1 * h1
    · linear_combination (cos q.2.2 ^ 2 * cosh q.1 ^ 2 + sin q.2.2 ^ 2) * h1 +
        cos q.2.2 ^ 2 * h2 + h3⟩

/-- The Liouville density `sinh r dr dα dθ` on `r > 0`, `α, θ ∈ [0, 2π)`. -/
def liouvilleDensity : Measure (ℝ × ℝ × ℝ) :=
  (volume.restrict (Ioi 0 ×ˢ Ico 0 (2 * π) ×ˢ Ico 0 (2 * π))).withDensity
    fun q ↦ ENNReal.ofReal (sinh q.1)

/-- The Liouville measure of `T¹ℍ²`: hyperbolic area `sinh r dr dα` times arc length `dθ` on the
fibre circle, as the pushforward of `liouvilleDensity` by geodesic polar coordinates. -/
def liouville : Measure UnitTangentH2 :=
  liouvilleDensity.map polarFrame

/-- The unit tangent vectors over the ball of radius `arcosh n` about `e₀`. -/
def ballBundle (n : ℕ) : Set UnitTangentH2 := {p | p.1.1.1 ≤ n}

/-- The Liouville measure of `T¹ℍ²` is not zero. -/
theorem liouville_ne_zero : liouville ≠ 0 := by
  have hc : Continuous polarFrame := Continuous.subtype_mk (by fun_prop) _
  intro h
  have hu := congrArg (fun μ : Measure UnitTangentH2 ↦ μ univ) h
  simp only [liouville, Measure.coe_zero, Pi.zero_apply] at hu
  rw [Measure.map_apply hc.measurable MeasurableSet.univ, preimage_univ,
    liouvilleDensity, withDensity_apply_eq_zero'
      (by fun_prop : AEMeasurable (fun q : ℝ × ℝ × ℝ ↦ ENNReal.ofReal (sinh q.1)) _),
    inter_univ, Measure.restrict_apply' (by measurability)] at hu
  have hsub : Ioi 0 ×ˢ Ico 0 (2 * π) ×ˢ Ico 0 (2 * π) ⊆
      {q : ℝ × ℝ × ℝ | ENNReal.ofReal (sinh q.1) ≠ 0} ∩
        Ioi 0 ×ˢ Ico 0 (2 * π) ×ˢ Ico 0 (2 * π) := fun q hq ↦
    ⟨by
      have hr : -q.1 < q.1 := by linarith [mem_Ioi.1 hq.1]
      have := exp_lt_exp.2 hr
      simp only [mem_ofPred_eq, ne_eq, ENNReal.ofReal_eq_zero, not_le, sinh_eq]
      linarith, hq⟩
  have h0 := measure_mono_null hsub hu
  rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Ioi, Real.volume_Ico, sub_zero] at h0
  simp at h0
  linarith [pi_pos]

/-- The balls `ballBundle n` exhaust `T¹ℍ²`. -/
theorem iUnion_ballBundle : ⋃ n, ballBundle n = univ :=
  eq_univ_of_forall fun p ↦ mem_iUnion.2 ⟨⌈p.1.1.1⌉₊, show p.1.1.1 ≤ _ from Nat.le_ceil _⟩

/-- Under the geodesic flow, the unit tangent vectors over a ball eventually do not return. -/
theorem isEventuallyNonreturning_ballBundle (n : ℕ) :
    IsEventuallyNonreturning geodesicFlow liouville (ballBundle n) := by
  refine ⟨measurableSet_le (by fun_prop) measurable_const, 4 * (n : ℝ) ^ 2 + 1, by positivity,
    fun t ht ↦ ?_⟩
  convert measure_empty (μ := liouville)
  refine eq_empty_of_forall_notMem fun q ⟨hq, p, hp, hpq⟩ ↦ ?_
  subst hpq
  simp only [ballBundle, mem_ofPred_eq, geodesicFlow, Prod.fst_add, Prod.smul_fst,
    smul_eq_mul] at hp hq
  rw [cosh_mul_add_sinh_mul] at hq
  obtain ⟨ha, hb⟩ := add_pos_and_sub_pos p.2
  have hab := sq_add_one_le_sq p.2
  have hE := add_one_le_exp t
  have hE' := exp_pos (-t)
  set a := p.1.1.1 + p.1.2.1
  set b := p.1.1.1 - p.1.2.1
  have hab' : 1 ≤ a * b := by simp only [a, b]; nlinarith
  have hb2 : b ≤ 2 * n := by simp only [b]; linarith
  have hEa : exp t * a ≤ 2 * n := by nlinarith [mul_pos hE' hb]
  nlinarith [mul_le_mul_of_nonneg_right hEa hb.le, mul_le_mul_of_nonneg_left hab' (exp_pos t).le,
    mul_le_mul_of_nonneg_left hb2 (show (0 : ℝ) ≤ 2 * n by positivity)]

end GeodesicFlowH2

open GeodesicFlowH2

/-- The Hopf decomposition of the geodesic flow on the unit tangent bundle `T¹ℍ²` of the
hyperbolic plane, with its Liouville measure. `ℍ²` is a complete hyperbolic surface of infinite
volume, and the decomposition is totally dissipative: `D = T¹ℍ²` is the union of the unit tangent
vectors over the balls about `e₀`, each of which eventually does not return, and `R = ∅`
(`hopfDecomposition_prepWitness_recurrentPart`); `D` has nonzero Liouville measure
(`liouville_dissipativePart_prepWitness_ne_zero`).
See more: Thurston, The Geometry and Topology of Three-Manifolds, §9.9, proof of Theorem 9.9.1.
Catalogue: qt-def-hopf-decomposition. -/
def hopfDecomposition_prepWitness : HopfDecomposition geodesicFlow liouville where
  dissipativePart := univ
  exists_eq_iUnion :=
    ⟨ballBundle, isEventuallyNonreturning_ballBundle, iUnion_ballBundle.symm⟩
  ae_subset := fun _ _ ↦ Filter.Eventually.of_forall fun x _ ↦ mem_univ x

/-- The geodesic flow of `ℍ²` has empty recurrent part.
Catalogue: qt-def-hopf-decomposition. -/
theorem hopfDecomposition_prepWitness_recurrentPart :
    hopfDecomposition_prepWitness.recurrentPart = ∅ :=
  compl_univ

/-- The dissipative part of the geodesic flow of `ℍ²` carries Liouville measure: the witness is
not the zero-measure case. Catalogue: qt-def-hopf-decomposition. -/
theorem liouville_dissipativePart_prepWitness_ne_zero :
    liouville hopfDecomposition_prepWitness.dissipativePart ≠ 0 :=
  Measure.measure_univ_ne_zero.2 liouville_ne_zero

end HopfGeodesicFlow

section GradientFlowAgreement

open scoped Manifold

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- On a Hilbert space `F` with its standard Riemannian metric, the Riemannian gradient of
`HasMGradientAt` is Mathlib's gradient `HasGradientAt`: `v` is the gradient of `h` at `x` exactly
when `dh_x(w) = ⟪v, w⟫` for every `w`, the source's defining relation `g(grad h, w) = dh(w)`.
Catalogue: qt-con-gradient-flow. -/
theorem hasMGradientAt_iff_hasGradientAt (h : F → ℝ) (x v : F) :
    HasMGradientAt 𝓘(ℝ, F) h x v ↔ HasGradientAt h v x := by
  have e : (innerSL ℝ v : F →L[ℝ] ℝ) = InnerProductSpace.toDual ℝ F v :=
    ContinuousLinearMap.ext fun w ↦ by
      rw [innerSL_apply_apply, InnerProductSpace.toDual_apply_apply]
  rw [hasGradientAt_iff_hasFDerivAt, ← e]
  exact hasMFDerivAt_iff_hasFDerivAt

/-- The source's standard model: on a Hilbert space, `h(y) = ‖y‖² / 2` has Riemannian gradient
`x` at `x` (so its negative gradient flow is `φ_t(x) = e^{−t} x`).
Catalogue: qt-con-gradient-flow. -/
theorem hasMGradientAt_norm_sq_div_two (x : F) :
    HasMGradientAt 𝓘(ℝ, F) (fun y : F ↦ ‖y‖ ^ 2 / 2) x x := by
  rw [hasMGradientAt_iff_hasGradientAt, hasGradientAt_iff_hasFDerivAt]
  have hd := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.mul_const (1 / 2 : ℝ)
  have hf : (fun y : F ↦ ‖y‖ ^ 2 / 2) = fun y ↦ ‖y‖ ^ 2 * (1 / 2) := by
    funext y
    ring
  rw [hf]
  refine hd.congr_fderiv ?_
  ext w
  simp only [smul_apply, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul,
    nsmul_eq_mul]
  ring

end GradientFlowAgreement

