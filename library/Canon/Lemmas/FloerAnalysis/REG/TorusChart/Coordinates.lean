/-
Coefficients of a path of almost complex structures under a change of coordinates, and the uniform
bounds near a point that follow from taming there.
-/
import Canon.Lemmas.HeegaardFloer.PathCoefficients
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Tactic

/-!
# A path of structures in changed coordinates

`changeCoords A G` is the field `A` of endomorphisms, given in coordinates `y`, written in the
coordinates `z` with `y = G z`.  When `A` squares to `-1` so does it, and a solution of
`f_s + A f_t = 0` goes to one of the changed equation.  Near a point, positivity of `ω (v, A v)`
and injectivity of `v ↦ (P v, P (A v))` hold uniformly in a compact parameter.

## Main results

* `FloerAnalysis.TorusChart.changeCoords`, `FloerAnalysis.TorusChart.fderiv_symm_comp_apply_eq`: the change of
  coordinates and of the equation.
* `FloerAnalysis.TorusChart.coefficients_sq`: the chart coefficients of an almost complex path square to `-1`.
* `FloerAnalysis.TorusChart.exists_pos_lower_bound`: a positive homogeneous quantity is bounded below near a
  point, uniformly in the parameter.
-/

open Filter Topology Set
open scoped Manifold ContDiff

namespace FloerAnalysis.TorusChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The field of endomorphisms `A`, given in coordinates `y`, in the coordinates `z` with
`y = G z`. -/
noncomputable def changeCoords (A : ℝ × E → E →L[ℝ] E) (G : OpenPartialHomeomorph E E) :
    ℝ × E → E →L[ℝ] E := fun p =>
  (fderiv ℝ G.symm (G p.2)).comp ((A (p.1, G p.2)).comp (fderiv ℝ G p.2))

/-- On the source of a diffeomorphism the derivative of the inverse after the derivative is the
identity. -/
theorem fderiv_symm_apply_fderiv {G : OpenPartialHomeomorph E E}
    (hG : ContDiffOn ℝ ∞ G G.source) (hG' : ContDiffOn ℝ ∞ G.symm G.target) {z : E}
    (hz : z ∈ G.source) (v : E) : fderiv ℝ G.symm (G z) (fderiv ℝ G z v) = v := by
  have h1 : DifferentiableAt ℝ G z :=
    (hG.contDiffAt (G.open_source.mem_nhds hz)).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ G.symm (G z) :=
    (hG'.contDiffAt (G.open_target.mem_nhds (G.map_source hz))).differentiableAt (by simp)
  have h3 := (h2.hasFDerivAt.comp z h1.hasFDerivAt).congr_of_eventuallyEq
    (f₁ := id) ((G.eventually_left_inverse hz).mono fun y hy => hy.symm)
  exact (ContinuousLinearMap.ext_iff.1 (h3.unique (hasFDerivAt_id z)) v).trans rfl

/-- On the source of a diffeomorphism the derivative after that of the inverse is the identity. -/
theorem fderiv_apply_fderiv_symm {G : OpenPartialHomeomorph E E}
    (hG : ContDiffOn ℝ ∞ G G.source) (hG' : ContDiffOn ℝ ∞ G.symm G.target) {z : E}
    (hz : z ∈ G.source) (v : E) : fderiv ℝ G z (fderiv ℝ G.symm (G z) v) = v := by
  have := fderiv_symm_apply_fderiv (G := G.symm) hG' hG (G.map_source hz) v
  rwa [OpenPartialHomeomorph.symm_symm, G.left_inv hz] at this

/-- In new coordinates a field that squares to `-1` still does. -/
theorem changeCoords_sq {A : ℝ × E → E →L[ℝ] E} {G : OpenPartialHomeomorph E E}
    (hG : ContDiffOn ℝ ∞ G G.source) (hG' : ContDiffOn ℝ ∞ G.symm G.target) {s : ℝ} {z : E}
    (hz : z ∈ G.source) (hA : ∀ v, A (s, G z) (A (s, G z) v) = -v) (v : E) :
    changeCoords A G (s, z) (changeCoords A G (s, z) v) = -v := by
  simp only [changeCoords, ContinuousLinearMap.comp_apply]
  rw [fderiv_apply_fderiv_symm hG hG' hz, hA, map_neg, fderiv_symm_apply_fderiv hG hG' hz]

/-- In new coordinates a smooth field is smooth. -/
theorem contDiffOn_changeCoords {A : ℝ × E → E →L[ℝ] E} {G : OpenPartialHomeomorph E E}
    {K : Set ℝ} {T : Set E} (hA : ContDiffOn ℝ ∞ A (K ×ˢ T)) (hT : G.target ⊆ T)
    (hG : ContDiffOn ℝ ∞ G G.source) (hG' : ContDiffOn ℝ ∞ G.symm G.target) :
    ContDiffOn ℝ ∞ (changeCoords A G) (K ×ˢ G.source) := by
  have hsnd : ContDiffOn ℝ ∞ (fun p : ℝ × E => G p.2) (K ×ˢ G.source) :=
    hG.comp contDiffOn_snd fun p hp => hp.2
  have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × E => fderiv ℝ G.symm (G p.2)) (K ×ˢ G.source) :=
    (hG'.fderiv_of_isOpen G.open_target (by simp)).comp hsnd fun p hp => G.map_source hp.2
  have h2 : ContDiffOn ℝ ∞ (fun p : ℝ × E => A (p.1, G p.2)) (K ×ˢ G.source) :=
    hA.comp (contDiffOn_fst.prodMk hsnd) fun p hp => ⟨hp.1, hT (G.map_source hp.2)⟩
  have h3 : ContDiffOn ℝ ∞ (fun p : ℝ × E => fderiv ℝ G p.2) (K ×ˢ G.source) :=
    (hG.fderiv_of_isOpen G.open_source (by simp)).comp contDiffOn_snd fun p hp => hp.2
  exact h1.clm_comp (h2.clm_comp h3)

/-- A map read in new coordinates: the combination `D f a + A (s, f) (D f b)` of its derivatives is
carried by the derivative of the change of coordinates to the same one for the changed field. -/
theorem fderiv_symm_comp_apply_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : ℝ × E → E →L[ℝ] E} {G : OpenPartialHomeomorph E E}
    (hG : ContDiffOn ℝ ∞ G G.source) (hG' : ContDiffOn ℝ ∞ G.symm G.target) {f : X → E} {x : X}
    (hf : DifferentiableAt ℝ f x) (hx : f x ∈ G.target) (s : ℝ) (a b : X) :
    fderiv ℝ (G.symm ∘ f) x a +
        changeCoords A G (s, G.symm (f x)) (fderiv ℝ (G.symm ∘ f) x b) =
      fderiv ℝ G.symm (f x) (fderiv ℝ f x a + A (s, f x) (fderiv ℝ f x b)) := by
  have h2 : DifferentiableAt ℝ G.symm (f x) :=
    (hG'.contDiffAt (G.open_target.mem_nhds hx)).differentiableAt (by simp)
  have h := fderiv_apply_fderiv_symm hG hG' (G.map_target hx) (fderiv ℝ f x b)
  rw [G.right_inv hx] at h
  rw [fderiv_comp x h2 hf]
  simp only [changeCoords, ContinuousLinearMap.comp_apply, map_add, G.right_inv hx]
  rw [h]

/-- The chart coefficients of a path of almost complex structures square to `-1` on the chart. -/
theorem coefficients_sq {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ, E) ∞ X]
    {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {s : ℝ}
    (hJ : ∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x), J s x (J s x v) = -v) {x₀ : X} {y : E}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target) (v : E) :
    HeegaardFloer.PathCoefficients.coefficients J x₀ (s, y)
        (HeegaardFloer.PathCoefficients.coefficients J x₀ (s, y) v) = -v := by
  have : IsManifold 𝓘(ℝ, E) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have h := ContinuousLinearMap.ext_iff.1
    (HeegaardFloer.PathCoefficients.coefficients_comp J J x₀ (p := (s, y)) hy) v
  refine h.symm.trans ?_
  have h1 := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓘(ℝ, E)) hy
  rw [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] at h1
  show mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) ((extChartAt 𝓘(ℝ, E) x₀).symm y)
      (J s _ (J s _ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm y v))) = -v
  rw [hJ, map_neg]
  exact congrArg Neg.neg (ContinuousLinearMap.ext_iff.1 h1 v)

section Uniform

variable [FiniteDimensional ℝ E] {Z : Type*} [TopologicalSpace Z]

/-- A continuous homogeneous quantity of degree `m`, positive on non-zero vectors at every point of
a compact parameter set over one point, is bounded below by a multiple of `‖v‖ ^ m` over a
neighbourhood of that point. -/
theorem exists_pos_lower_bound {P : Type*} [TopologicalSpace P] {K : Set P} (hK : IsCompact K)
    {U : Set Z} (hU : IsOpen U) {z₀ : Z} (hz₀ : z₀ ∈ U) {q : P × Z → E → ℝ} {m : ℕ} (hm : m ≠ 0)
    (hq : ContinuousOn (fun p : (P × Z) × E => q p.1 p.2) ((K ×ˢ U) ×ˢ univ))
    (hhom : ∀ p v, ∀ t : ℝ, 0 ≤ t → q p (t • v) = t ^ m * q p v)
    (hpos : ∀ s ∈ K, ∀ v, v ≠ 0 → 0 < q (s, z₀) v) :
    ∃ c > 0, ∀ᶠ z in 𝓝 z₀, z ∈ U ∧ ∀ s ∈ K, ∀ v, c * ‖v‖ ^ m ≤ q (s, z) v := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  set C : Set (P × E) := K ×ˢ Metric.sphere (0 : E) 1
  have hC : IsCompact C := hK.prod (isCompact_sphere 0 1)
  have hcont : ContinuousOn (fun p : (P × E) × Z => q (p.1.1, p.2) p.1.2) (C ×ˢ U) :=
    hq.comp (Continuous.continuousOn (by fun_prop :
      Continuous fun p : (P × E) × Z => ((p.1.1, p.2), p.1.2)))
      fun p hp => ⟨⟨hp.1.1, hp.2⟩, mem_univ _⟩
  obtain ⟨c, hc, hcC⟩ : ∃ c > 0, ∀ p ∈ C, c < q (p.1, z₀) p.2 := by
    rcases C.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    obtain ⟨p, hp, hmin⟩ := hC.exists_isMinOn h
      (hcont.comp (continuousOn_id.prodMk continuousOn_const) fun q hq => ⟨hq, hz₀⟩)
    have hpp : 0 < q (p.1, z₀) p.2 := hpos _ hp.1 _ (ne_of_mem_of_not_mem hp.2 (by simp))
    exact ⟨q (p.1, z₀) p.2 / 2, half_pos hpp, fun p' hp' => (half_lt_self hpp).trans_le (hmin hp')⟩
  have hnear : ∀ p ∈ C, ∀ᶠ w : (P × E) × Z in 𝓝 (p, z₀),
      w.1 ∈ C → w.2 ∈ U → c ≤ q (w.1.1, w.2) w.1.2 := by
    intro p hp
    have h := (hcont (p, z₀) ⟨hp, hz₀⟩).eventually (eventually_ge_nhds (hcC p hp))
    rw [eventually_nhdsWithin_iff] at h
    exact h.mono fun w hw h1 h2 => hw ⟨h1, h2⟩
  refine ⟨c, hc, (hU.eventually_mem hz₀).mp ?_⟩
  filter_upwards [hC.eventually_forall_of_forall_eventually
    (P := fun z p => p ∈ C → z ∈ U → c ≤ q (p.1, z) p.2)
    fun p hp => (continuous_swap.tendsto (z₀, p)).eventually (hnear p hp)] with z hz hzU
  refine ⟨hzU, fun s hs v => ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · have h0 := hhom (s, z) 0 0 le_rfl
    simp only [smul_zero, zero_pow hm, zero_mul] at h0
    simp [h0, zero_pow hm]
  · have h1 : c ≤ q (s, z) (‖v‖⁻¹ • v) :=
      hz (s, ‖v‖⁻¹ • v) ⟨hs, by simp [norm_smul, hv]⟩ ⟨hs, by simp [norm_smul, hv]⟩ hzU
    rw [hhom _ _ _ (by positivity), inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)] at h1
    exact h1

end Uniform

end FloerAnalysis.TorusChart
