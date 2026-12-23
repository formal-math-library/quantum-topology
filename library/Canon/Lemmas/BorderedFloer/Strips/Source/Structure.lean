/-
The complex structures of the deformed sources in the coordinates of the fixed source.
-/
import Canon.Lemmas.BorderedFloer.Strips.Source.Atlas

/-!
# The structures of the deformed sources in fixed coordinates

In a coordinate of the fixed source the structure in which a deformed map is holomorphic is the
structure of the plane pulled back by the deformed map.

## Main results

* `BorderedFloer.Strips.DeformationData.fderiv_change_pulledStructure`: it is the structure of the
  deformed source.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric StableMappingClass.Moduli

noncomputable section

namespace BorderedFloer.Strips

open EuclideanHalfSpace DiscBranchedCover BorderedRiemannSurface

/-- Maps equal near a point pull back the same structure there. -/
theorem pulledStructure_congr {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) :
    pulledStructure f z = pulledStructure g z := by
  obtain ⟨h1, h2⟩ := wirtinger_congr h
  ext v
  rw [pulledStructure_apply, pulledStructure_apply, h1, h2]

/-- The pulled back structure of a smooth family is smooth where the family is regular. -/
theorem contDiffAt_pulledStructure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℂ → ℂ} {O : Set ℂ} (hO : IsOpen O)
    (hF : ContDiffOn ℝ ∞ (fun q : E × ℂ => F q.1 q.2) (univ ×ˢ O)) {b : E} {z : ℂ} (hz : z ∈ O)
    (h : ‖wirtingerBar (F b) z‖ < ‖wirtinger (F b) z‖) :
    ContDiffAt ℝ ∞ (fun q : E × ℂ => pulledStructure (F q.1) q.2) (b, z) := by
  have hS : IsOpen (univ ×ˢ O : Set (E × ℂ)) := isOpen_univ.prod hO
  have hmem : (b, z) ∈ (univ ×ˢ O : Set (E × ℂ)) := ⟨mem_univ b, hz⟩
  set G : E × ℂ → ℂ →L[ℝ] ℂ :=
    fun q => (fderiv ℝ (fun q : E × ℂ => F q.1 q.2) q).comp (ContinuousLinearMap.inr ℝ E ℂ)
  have hG : ∀ v : ℂ, ContDiffAt ℝ ∞ (fun q => G q v) (b, z) := fun v =>
    (((hF.fderiv_of_isOpen hS (m := ∞) (by simp)).contDiffAt (hS.mem_nhds hmem)).clm_comp
      contDiffAt_const).clm_apply contDiffAt_const
  have heq : ∀ q ∈ (univ ×ˢ O : Set (E × ℂ)), fderiv ℝ (F q.1) q.2 = G q := fun q hq => by
    exact (((hF.contDiffAt (hS.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt.comp q.2
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2)).fderiv
  set A : E × ℂ → ℂ := fun q => (G q 1 - Complex.I * G q Complex.I) / 2 with hAdef
  set B : E × ℂ → ℂ := fun q => (G q 1 + Complex.I * G q Complex.I) / 2 with hBdef
  have hA : ContDiffAt ℝ ∞ A (b, z) := ((hG 1).sub (contDiffAt_const.mul (hG _))).div_const 2
  have hB : ContDiffAt ℝ ∞ B (b, z) := ((hG 1).add (contDiffAt_const.mul (hG _))).div_const 2
  have hAB : ∀ q ∈ (univ ×ˢ O : Set (E × ℂ)),
      wirtinger (F q.1) q.2 = A q ∧ wirtingerBar (F q.1) q.2 = B q := fun q hq => by
    simp [wirtinger, wirtingerBar, heq q hq, hAdef, hBdef]
  rw [(hAB _ hmem).1, (hAB _ hmem).2] at h
  have hA0 : A (b, z) ≠ 0 := fun h0 => by
    rw [h0, norm_zero] at h
    exact absurd h (norm_nonneg _).not_gt
  have hμ : ContDiffAt ℝ ∞ (fun q => B q / A q) (b, z) := by
    exact (hB.mul (hA.inv hA0)).congr_of_eventuallyEq (.of_forall fun q => div_eq_mul_inv _ _)
  have hn : ContDiffAt ℝ ∞ (fun q => (Complex.normSq (B q / A q) : ℂ)) (b, z) := by
    refine (hμ.mul (Complex.conjCLE.contDiff.contDiffAt.comp _ hμ)).congr_of_eventuallyEq
      (.of_forall fun q => ?_)
    exact (Complex.mul_conj _).symm
  have hne : (1 : ℂ) - (Complex.normSq (B (b, z) / A (b, z)) : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_ne_zero,
      Complex.normSq_eq_norm_sq, norm_div, div_pow, sub_ne_zero]
    exact ((div_lt_one (by positivity)).2 (pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero)).ne'
  refine ContDiffAt.congr_of_eventuallyEq
    ((((contDiffAt_const (c := Complex.I)).mul ((contDiffAt_const (c := (1 : ℂ))).add hn)).mul
      (((contDiffAt_const (c := (1 : ℂ))).sub hn).inv hne)).smul
        (contDiffAt_const (c := ContinuousLinearMap.id ℝ ℂ))
      |>.add ((((contDiffAt_const (c := 2 * Complex.I)).mul hμ).mul
        (((contDiffAt_const (c := (1 : ℂ))).sub hn).inv hne)).smul
          (contDiffAt_const (c := (Complex.conjCLE : ℂ →L[ℝ] ℂ)))))
    ?_
  filter_upwards [hS.mem_nhds hmem] with q hq
  simp [pulledStructure, (hAB q hq).1, (hAB q hq).2, div_eq_mul_inv]

namespace DeformationData

variable {X : Type*} [TopologicalSpace X] [cs : ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] {v : X → ℂ} {ι κ : Type*} [Fintype ι] [Fintype κ]
  (D : DeformationData v ι κ) {P Q : Set X}

/-- Inside, a regular deformed map is regular or holomorphic in the fixed coordinates. -/
theorem norm_wirtingerBar_deform_lt_or_eq_zero (hv : StripCover.IsStripMap v P Q)
    {b : D.Parameter} (hb : D.IsRegular b)
    {e : OpenPartialHomeomorph X (EuclideanHalfSpace 2)}
    (he : e ∈ atlas (EuclideanHalfSpace 2) X) {z : ℂ} (hz : 0 < z.im)
    (ht : ofComplex z ∈ e.target) :
    ‖wirtingerBar (fun w => D.deform b (param e w)) z‖ <
        ‖wirtinger (fun w => D.deform b (param e w)) z‖ ∨
      wirtingerBar (fun w => D.deform b (param e w)) z = 0 := by
  by_cases hp : param e z ∈ D.inner
  · exact .inr (wirtinger_of_differentiableAt (D.differentiableAt_deform_inner b he hz ht hp)).2
  · exact .inl (D.norm_wirtingerBar_deform_lt hv hb he hz ht hp)

/-- In an adapted structure the derivative of a change from a fixed coordinate is complex linear
for the structure pulled back by the deformed map. -/
theorem fderiv_change_pulledStructure (hv : StripCover.IsStripMap v P Q) {b : D.Parameter}
    (hb : D.IsRegular b)
    {C : ChartedSpace (EuclideanHalfSpace 2) X}
    (hC : IsAdapted C (cy := cs) (@DeformationData.deform X _ cs v ι κ _ D b))
    {e : OpenPartialHomeomorph X (EuclideanHalfSpace 2)} (he : e ∈ cs.atlas)
    {e' : OpenPartialHomeomorph X (EuclideanHalfSpace 2)} (he' : e' ∈ C.atlas) {z : ℂ}
    (hz : 0 < z.im) (ht : ofComplex z ∈ (e.symm ≫ₕ e').source) (w : ℂ) :
    fderiv ℝ (fun u => coord e' (param e u)) z
        (pulledStructure (fun u => @DeformationData.deform X _ cs v ι κ _ D b (param e u)) z w) =
      Complex.I * fderiv ℝ (fun u => coord e' (param e u)) z w := by
  exact @IsAdapted.intertwines X _ C cs _ hC e he e' he' z hz ht
    (@norm_wirtingerBar_deform_lt_or_eq_zero X _ cs _ v ι κ _ _ D P Q hv b hb e he z hz ht.1) w

end DeformationData

end BorderedFloer.Strips
