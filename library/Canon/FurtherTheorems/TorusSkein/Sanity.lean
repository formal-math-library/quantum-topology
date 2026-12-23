/-
Tests for the two resolutions of the crossing of two curves of an oriented surface.
-/
import Canon.Lemmas.FurtherTheorems.TorusSkein.Coordinate
import Canon.Lemmas.FurtherTheorems.TorusSkein.SkeinTriple
import Canon.Lemmas.FurtherTheorems.TorusSkein.SlopeLink
import Canon.Lemmas.Skein.HeightMirror
import Canon.FurtherTheorems.TorusSkein

/-!
# Tests for the resolutions of a crossing

On every oriented surface the product of the classes of two curves which cross once is the
combination of the classes of the two resolutions which the skein relation gives, and the deformed
commutator of the two classes is a multiple of the class of the first resolution.  On the torus
every crossing of two curves which cross once has resolutions; they are unique up to isotopy, and
they are the only two curves which cross both curves once.
-/

namespace FurtherTheorems.TorusSkein

open Set Skein
open scoped Manifold ContDiff

section Properties

variable {E H F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace F] [ChartedSpace H F]
  [IsManifold I ∞ F] [T2Space F] {o : Manifold.Orientation I F} {K₁ K₂ K₃ K₄ : Knot.Link I F 1}

/-- The product of two curves which cross once is `A` times the first resolution plus `A⁻¹` times
the second one. -/
theorem curveClass_mul_of_isResolutionPair (h : IsResolutionPair o K₁ K₂ K₃ K₄) (R : Type*)
    [CommRing R] (A : Rˣ) :
    curveClass o R A K₁.carrier * curveClass o R A K₂.carrier =
      (A : R) • curveClass o R A K₃.carrier + ((A⁻¹ : Rˣ) : R) • curveClass o R A K₄.carrier :=
  h.mul_eq R A

/-- Exchanging the two curves exchanges the two resolutions of their crossing. -/
theorem isResolutionPair_swap (h : IsResolutionPair o K₁ K₂ K₃ K₄) :
    IsResolutionPair o K₂ K₁ K₄ K₃ := by
  obtain ⟨hc, Lp, L0, Li, ht, hp, h0, hi⟩ := h
  -- the reflection in the height does not move the vertical links and reverses the orientation
  have hV (K : Knot.Link I F 1) : (verticalLink K).map heightMirror = verticalLink K := by
    refine FramedLink.ext ((SkeinAlgebra.coe_map_heightMirror o _).trans ?_)
    unfold verticalLink FramedLink.ofSet
    split_ifs with h
    · show Prod.map id (Neg.neg : ℝ → ℝ) '' (inwardCopy I K.carrier ×ˢ Icc (-1 : ℝ) 1) =
        inwardCopy I K.carrier ×ˢ Icc (-1 : ℝ) 1
      rw [prodMap_image_prod, image_id, image_neg_eq_neg]
      simp
    · simp
  have hm {L L' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)} (h : L.IsotopicB L') :
      (L.map heightMirror : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)).IsotopicB (L'.map heightMirror) :=
    h.map contMDiff_heightMirror injective_heightMirror (preserves_heightMirror o)
  refine ⟨hc.symm, _, _, _, isSkeinTriple_neg_iff.1
    (ht.map contMDiff_heightMirror injective_heightMirror (preserves_heightMirror o)), ?_, ?_, ?_⟩
  · simpa only [SkeinAlgebra.map_heightMirror_stack o, hV] using hm hp
  · simpa only [hV] using hm hi
  · simpa only [hV] using hm h0

/-- The deformed commutator of two curves which cross once is `A² - A⁻²` times the first
resolution. -/
theorem commutator_of_isResolutionPair (h : IsResolutionPair o K₁ K₂ K₃ K₄) (R : Type*)
    [CommRing R] (A : Rˣ) :
    (A : R) • (curveClass o R A K₁.carrier * curveClass o R A K₂.carrier) -
        ((A⁻¹ : Rˣ) : R) • (curveClass o R A K₂.carrier * curveClass o R A K₁.carrier) =
      ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) • curveClass o R A K₃.carrier := by
  rw [h.mul_eq, (isResolutionPair_swap h).mul_eq]
  simp only [smul_add, smul_smul, sub_smul, pow_two, A.mul_inv, A.inv_mul]
  abel

/-- Reversing the orientation of the surface exchanges the two resolutions. -/
theorem isResolutionPair_neg_iff :
    IsResolutionPair (-o) K₁ K₂ K₃ K₄ ↔ IsResolutionPair o K₁ K₂ K₄ K₃ := by
  have h : thickenedOrientation (-o) = -thickenedOrientation o := Manifold.Orientation.neg_prod _ _
  simp only [IsResolutionPair, h, isSkeinTriple_neg_iff]
  constructor <;> exact fun ⟨hc, Lp, L0, Li, ht, hp, h0, hi⟩ => ⟨hc, Lp, Li, L0, ht, hp, hi, h0⟩

/-- Non-example: a curve does not cross itself once, so there is no crossing to resolve. -/
theorem not_isResolutionPair_self : ¬ IsResolutionPair o K₁ K₁ K₃ K₄ := fun h =>
  Surface.not_crossOnce_self _ h.1

end Properties
section Torus

variable {o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)}
  {K K₁ K₂ K₃ K₄ L₃ L₄ : Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 1}

/-- Two curves of the torus which cross once have two resolutions which are not isotopic and cross
both curves once. -/
theorem exists_isResolutionPair (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle))
    (h : Surface.CrossOnce K₁.carrier K₂.carrier) :
    ∃ K₃ K₄ : Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 1, IsResolutionPair o K₁ K₂ K₃ K₄ ∧
      (Surface.CrossOnce K₃.carrier K₁.carrier ∧ Surface.CrossOnce K₃.carrier K₂.carrier) ∧
      (Surface.CrossOnce K₄.carrier K₁.carrier ∧ Surface.CrossOnce K₄.carrier K₂.carrier) ∧
      ¬ Surface.IsotopicB K₃.carrier K₄.carrier := by
  obtain ⟨p, w, hw⟩ := exists_hasSlope ![K₁, K₂]
  obtain ⟨K₃, -, h₃₁, h₃₂⟩ := (hw 0).exists_crossOnce (hw 1) h (Or.inl rfl)
  obtain ⟨K₄, h₄₁, h₄₂, h₃₄⟩ := exists_crossOnce_not_isotopicB h h₃₁ h₃₂
  rcases isResolutionPair_cases o h h₃₁ h₃₂ h₄₁ h₄₂ h₃₄ with ⟨h', -⟩ | ⟨h', -⟩
  · exact ⟨K₃, K₄, h', ⟨h₃₁, h₃₂⟩, ⟨h₄₁, h₄₂⟩, h₃₄⟩
  · exact ⟨K₄, K₃, h', ⟨h₄₁, h₄₂⟩, ⟨h₃₁, h₃₂⟩, fun e => h₃₄ e.symm⟩

/-- The resolutions of a crossing on the torus are unique up to isotopy. -/
theorem isotopicB_of_isResolutionPair (h : IsResolutionPair o K₁ K₂ K₃ K₄)
    (h' : IsResolutionPair o K₁ K₂ L₃ L₄) :
    Surface.IsotopicB K₃.carrier L₃.carrier ∧ Surface.IsotopicB K₄.carrier L₄.carrier := by
  -- the coordinates of the product at the slopes of two resolutions, for the standard orientation
  have key {K₃ K₄ L₃ L₄ : Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 1}
      (h : IsResolutionPair Surface.torusOrientation K₁ K₂ K₃ K₄)
      (h' : IsResolutionPair Surface.torusOrientation K₁ K₂ L₃ L₄) :
      Surface.IsotopicB K₃.carrier L₃.carrier ∧ Surface.IsotopicB K₄.carrier L₄.carrier := by
    obtain ⟨M₃, M₄, hM, ⟨h₃, -⟩, ⟨h₄, -⟩, -⟩ :=
      exists_isResolutionPair Surface.torusOrientation h.1
    have hiso {K₃ K₄ : Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 1}
        (h : IsResolutionPair Surface.torusOrientation K₁ K₂ K₃ K₄) :
        Surface.IsotopicB M₃.carrier K₃.carrier ∧ Surface.IsotopicB M₄.carrier K₄.carrier := by
      obtain ⟨p, w, hw⟩ := exists_hasSlope ![K₁, M₃, M₄, K₃, K₄]
      have d₃ := (hw 1).det_eq (hw 0) h₃
      have d₄ := (hw 2).det_eq (hw 0) h₄
      have e := (hM.mul_eq ℚ (Units.mk0 2 two_ne_zero)).symm.trans
        (h.mul_eq ℚ (Units.mk0 2 two_ne_zero))
      have hco {x y : ℤ × ℤ} (h : x.1 * y.2 - x.2 * y.1 = 1 ∨ x.1 * y.2 - x.2 * y.1 = -1) :
          IsCoprime x.1 x.2 := by
        rcases h with h | h
        · exact ⟨y.2, -y.1, by linarith⟩
        · exact ⟨-y.2, y.1, by linarith⟩
      have hval {x : ℤ × ℤ} (hx : IsCoprime x.1 x.2) :
          (2 : ℚ) * (if w 1 = x ∨ w 1 = -x then 1 else 0) +
              2⁻¹ * (if w 2 = x ∨ w 2 = -x then 1 else 0) =
            2 * (if w 3 = x ∨ w 3 = -x then 1 else 0) +
              2⁻¹ * (if w 4 = x ∨ w 4 = -x then 1 else 0) := by
        obtain ⟨φ, hφ⟩ := exists_slope_coordinate ℚ (Units.mk0 2 two_ne_zero) hx
        have e' := congrArg φ e
        rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul, hφ p M₃ (w 1) (hw 1),
          hφ p M₄ (w 2) (hw 2), hφ p K₃ (w 3) (hw 3), hφ p K₄ (w 4) (hw 4)] at e'
        simpa using e'
      constructor
      · refine (hw 1).isotopicB (hw 3) (ne_zero_of_det d₃).1 ?_
        by_contra h0
        have h1 := hval (hco d₃)
        rw [if_pos (Or.inl rfl), if_neg h0] at h1
        split_ifs at h1 <;> norm_num at h1
      · refine (hw 2).isotopicB (hw 4) (ne_zero_of_det d₄).1 ?_
        by_contra h0
        have h1 := hval (hco d₄)
        rw [if_pos (Or.inl rfl : w 2 = w 2 ∨ _), if_neg h0] at h1
        split_ifs at h1 <;> norm_num at h1
    exact ⟨(hiso h).1.symm.trans (hiso h').1, (hiso h).2.symm.trans (hiso h').2⟩
  rcases Manifold.Orientation.eq_or_eq_neg o Surface.torusOrientation with rfl | rfl
  · exact key h h'
  · exact (key (isResolutionPair_neg_iff.1 h) (isResolutionPair_neg_iff.1 h')).symm

/-- On the torus the two resolutions are the only curves which cross both curves once. -/
theorem isotopicB_or_isotopicB_of_isResolutionPair (h : IsResolutionPair o K₁ K₂ K₃ K₄)
    (h₁ : Surface.CrossOnce K.carrier K₁.carrier) (h₂ : Surface.CrossOnce K.carrier K₂.carrier) :
    Surface.IsotopicB K.carrier K₃.carrier ∨ Surface.IsotopicB K.carrier K₄.carrier := by
  obtain ⟨M₃, M₄, hM, ⟨h₃₁, h₃₂⟩, ⟨h₄₁, h₄₂⟩, h₃₄⟩ := exists_isResolutionPair o h.1
  obtain ⟨e₃, e₄⟩ := isotopicB_of_isResolutionPair hM h
  exact (isotopicB_or_isotopicB_of_crossOnce h.1 h₃₁ h₃₂ h₄₁ h₄₂ h₃₄ K h₁ h₂).imp
    (fun e => e.trans e₃) fun e => e.trans e₄

/-- Non-example: on the torus the two resolutions cannot be exchanged. -/
theorem not_isResolutionPair_of_isResolutionPair (h : IsResolutionPair o K₁ K₂ K₃ K₄) :
    ¬ IsResolutionPair o K₁ K₂ K₄ K₃ := fun h' => by
  obtain ⟨M₃, M₄, hM, -, -, h₃₄⟩ := exists_isResolutionPair o h.1
  exact h₃₄ ((isotopicB_of_isResolutionPair hM h).1.trans
    (isotopicB_of_isResolutionPair hM h').2.symm)

/-- Example: on the torus with its standard orientation, the crossing of the horizontal circle
`w = 1`, above, with the vertical circle `z = 1` is resolved into the diagonal and the
antidiagonal. -/
theorem exists_isResolutionPair_circles :
    ∃ K₁ K₂ K₃ K₄ : Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 1,
      K₁.carrier = {x | x.2 = 1} ∧ K₂.carrier = {x | x.1 = 1} ∧
      (K₃.carrier = range fun z : Circle => (z, z)) ∧
      (K₄.carrier = range fun z : Circle => (z, z⁻¹)) ∧
      IsResolutionPair Surface.torusOrientation K₁ K₂ K₃ K₄ := by
  obtain ⟨K₁, K₂, K₃, K₄, ⟨h₁, h₂, h₃, h₄⟩, hc, h⟩ := exists_isSkeinTriple_circles
  refine ⟨K₁, K₂, K₃, K₄, ?_, ?_, by simpa [torusCurve] using h₃, by simpa [torusCurve] using h₄,
    hc, (h verticalLink fun _ => rfl).1⟩
  · rw [h₁, torusCurve, Torus.range_slopeMap_one_zero]
  · rw [h₂, torusCurve, Torus.range_slopeMap_zero_one]

end Torus

end FurtherTheorems.TorusSkein
