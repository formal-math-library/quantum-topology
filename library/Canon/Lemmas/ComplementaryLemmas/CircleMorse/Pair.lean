/-
The Morse complex of the circle with itself.
-/
import Canon.Lemmas.ComplementaryLemmas.CircleMorse.AllSigns
import Canon.Lemmas.ComplementaryLemmas.CircleMorse.Reverse

/-!
# The Morse complex of the circle with itself

The defining function of the whole circle is the constant `1`, so `f₁ - ε₀f₀` is constant and only a
perturbation makes it Morse.  With the real part as perturbation the Morse complex has one generator
in degree `0` and one in degree `1`, and its differential is zero, as the cohomology of the circle
requires.
-/

open Set Filter Bundle Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.CircleMorse

/-- The whole circle with the defining function `1`. -/
def whole (C : AnalyticGeometricCategory.{0}) :
    OpenWithDefiningFunction C.sets (𝓡 1) Circle where
  carrier := univ
  mem_sets := C.univ_mem _ _
  definingFunction _ := 1
  isDefiningFunction := ⟨fun _ => zero_le_one, by simp⟩
  continuous_definingFunction := continuous_const
  contMDiffOn_definingFunction := contMDiffOn_const
  graph_mem_sets := by
    rw [← image_univ]
    have h : Continuous fun x : Circle => (x, (1 : ℝ)) := continuous_id.prodMk continuous_const
    exact C.image_mem (𝓡 1) _ _ (contMDiff_id.prodMk contMDiff_const) h.isProperMap _
      (C.univ_mem _ _)

/-- On the whole circle there are no boundary conditions. -/
theorem isDirectedPair_neg_re {g : ContMDiffRiemannianMetric (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
    (fun z : Circle => TangentSpace (𝓡 1) z)} (hg : ∀ z, g.inner z (turn z) (turn z) = 1) :
    IsDirectedPair (𝓡 1) (fun _ => (1 : ℝ) - 1 / 2) (fun _ => (1 : ℝ) - 1 / 2) (-re) g := by
  have h0 : (1 : ℝ) - 1 / 2 ≠ 0 := by norm_num
  refine ⟨fun x _ _ => contMDiff_re.neg x, -grad, fun x w => ?_,
    isMorseSmaleOn_neg (isMorseSmaleOn _), fun _ _ h => (h0 h).elim, fun _ _ h => (h0 h).elim⟩
  rw [mfderiv_neg]
  exact (congrArg (fun L : TangentSpace (𝓡 1) x →L[ℝ] ℝ => L w)
    (map_neg (g.inner x) (grad x))).trans (congrArg Neg.neg (inner_grad hg x w))

/-- The choices for the morphisms from the circle to itself: the perturbation is minus the real
part. -/
def pair (C : AnalyticGeometricCategory.{0}) : (whole C).MorsePair (whole C) where
  η₀ := 1 / 2
  η₁ := 1 / 2
  ε := 1
  η₀_pos := by norm_num
  η₁_pos := by norm_num
  ε_pos := one_pos
  metric := exists_metric.choose
  hasDirectedGradient := by
    have h0 : (1 : ℝ) - 1 / 2 ≠ 0 := by norm_num
    refine ⟨fun _ => 0, fun x w => ?_, fun _ _ h => (h0 h).elim, fun _ _ h => (h0 h).elim⟩
    show _ = mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (fun _ : Circle => Real.log 1 - 1 * Real.log 1) x w
    rw [mfderiv_const, map_zero]
    rfl
  perturbation := -re
  isDirectedPair := by
    have e : (fun x : Circle => Real.log 1 - 1 * Real.log 1 + (-re) x) = -re := by
      funext x
      simp
    exact (e ▸ isDirectedPair_neg_re exists_metric.choose_spec : IsDirectedPair (𝓡 1)
      (fun _ => (1 : ℝ) - 1 / 2) (fun _ => (1 : ℝ) - 1 / 2)
        (fun x => Real.log 1 - 1 * Real.log 1 + (-re) x) _)
  isCompact_region := (isClosed_const (p := (1 / 2 : ℝ) ≤ 1 ∧ (1 / 2 : ℝ) ≤ 1)).isCompact
  isCompact_closure := isClosed_closure.isCompact
  not_isStratifiedCriticalValue₁ := by
    refine ⟨_, (frontier_univ (X := Circle)).symm ▸
      isConormalOfStratification_empty (C.univ_mem _ _), ?_⟩
    rintro r hr ⟨x, -, h⟩
    exact absurd (h.trans_le hr.2) (show ¬ (1 : ℝ) ≤ 1 / 2 by norm_num)
  not_isStratifiedCriticalValue₀ := by
    rintro r hr ⟨x, -, h⟩
    exact absurd (h.trans_le hr.2) (show ¬ (1 : ℝ) ≤ 1 / 2 by norm_num)

/-- The region of the pair is the whole circle, and the function is the real part. -/
theorem region_eq : {_x : Circle | (1 / 2 : ℝ) < 1 ∧ (1 / 2 : ℝ) < 1} = univ ∧
    (fun x : Circle => 1 * Real.log 1 - Real.log 1 - (-re) x) = re := by
  constructor
  · exact eq_univ_of_forall fun _ => ⟨by norm_num, by norm_num⟩
  · funext x
    simp

theorem mem_criticalPoints {x : Circle} :
    x ∈ criticalPoints (𝓡 1) univ re ↔ x = bottom ∨ x = 1 := by
  refine ⟨fun h => eq_of_im_eq_zero (mfderiv_re_eq_zero_iff.1 h.2.2), fun h => ⟨mem_univ _,
    contMDiff_re.mdifferentiable (by simp) _, mfderiv_re_eq_zero_iff.2 ?_⟩⟩
  rcases h with rfl | rfl
  exacts [im_bottom, im_one]

theorem eq_of_morseIndex {p q : Circle} (hp : p ∈ criticalPoints (𝓡 1) univ re)
    (hq : q ∈ criticalPoints (𝓡 1) univ re)
    (h : morseIndex (𝓡 1) re q = morseIndex (𝓡 1) re p + 1) : p = bottom ∧ q = 1 := by
  rcases mem_criticalPoints.1 hp with rfl | rfl <;> rcases mem_criticalPoints.1 hq with rfl | rfl
  · simp at h
  · exact ⟨rfl, rfl⟩
  · rw [morseIndex_one, morseIndex_bottom] at h
    simp at h
  · simp at h

/-- The generators are the lowest point and the highest point. -/
theorem generators_pair (C : AnalyticGeometricCategory.{0}) :
    (pair C).generators = {bottom, 1} := by
  have h : (pair C).generators = criticalPoints (𝓡 1) univ re :=
    congrArg₂ (criticalPoints (𝓡 1)) region_eq.1 region_eq.2
  ext x
  rw [h, mem_criticalPoints]
  rfl

/-- The Morse differential of the real part is zero. -/
theorem isMorseDifferential_zero {g : ContMDiffRiemannianMetric (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
    (fun z : Circle => TangentSpace (𝓡 1) z)} (hg : ∀ z, g.inner z (turn z) (turn z) = 1)
    {W : Set Circle} {F : Circle → ℝ} (hW : W = univ) (hF : F = re) :
    IsMorseDifferential (𝓡 1) g W F (fun p => orient (turn p.1) _) 0 := by
  subst hW hF
  rintro ⟨p, hp⟩ ⟨q, hq⟩
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := eq_of_morseIndex hp hq h
    exact isSignedFlowCount_zero hg
  · rfl

/-- The Morse complex of the circle with itself. -/
def morseComplex (C : AnalyticGeometricCategory.{0}) :
    OpenWithDefiningFunction.MorseComplex (pair C) where
  orientation p := orient (turn p.1) _
  μ₁ := 0
  isMorseDifferential :=
    isMorseDifferential_zero exists_metric.choose_spec region_eq.1 region_eq.2
  μ₁_comp_μ₁ _ _ := rfl

/-- The real part has no other Morse differential, whatever the orientations. -/
theorem eq_zero_of_isMorseDifferential {g : ContMDiffRiemannianMetric (𝓡 1) ∞
    (EuclideanSpace ℝ (Fin 1)) (fun z : Circle => TangentSpace (𝓡 1) z)}
    (hg : ∀ z, g.inner z (turn z) (turn z) = 1) {W : Set Circle} {F : Circle → ℝ} (hW : W = univ)
    (hF : F = re) {o : ∀ p : criticalPoints (𝓡 1) W F, MorseOrientation (𝓡 1) g W F p}
    {μ : criticalPoints (𝓡 1) W F → criticalPoints (𝓡 1) W F →₀ ℤ}
    (h : IsMorseDifferential (𝓡 1) g W F o μ) : μ = 0 := by
  subst hW hF
  refine funext fun ⟨p, hp⟩ => Finsupp.ext fun ⟨q, hq⟩ => ?_
  have h := h ⟨p, hp⟩ ⟨q, hq⟩
  split_ifs at h with hi
  · obtain ⟨rfl, rfl⟩ := eq_of_morseIndex hp hq hi
    exact eq_zero_of_isSignedFlowCount hg h
  · exact h

/-- Every Morse complex of the circle with itself has zero differential, so that it calculates the
cohomology of the circle. -/
theorem μ₁_eq_zero {C : AnalyticGeometricCategory.{0}}
    (D : OpenWithDefiningFunction.MorseComplex (pair C)) : D.μ₁ = 0 :=
  eq_zero_of_isMorseDifferential exists_metric.choose_spec region_eq.1 region_eq.2
    D.isMorseDifferential

end ComplementaryLemmas.CircleMorse
