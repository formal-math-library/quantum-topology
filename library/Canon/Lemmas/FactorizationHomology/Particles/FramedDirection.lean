import Canon.Lemmas.FactorizationHomology.FramedTranslation
import Canon.Lemmas.FactorizationHomology.PlaneShrink
import Canon.Lemmas.FactorizationHomology.SurfaceExcision.InteriorEquivalence
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Framed planes that move around the origin

A small framed plane moves by translations along a circle around the origin of the plane, and
comes back without a turn: the difference of the images of two of its points is constant.

## Main definitions and results

* `FactorizationHomology.Surface.complexCoordinate`: the complex coordinate of the plane.
* `FactorizationHomology.Surface.exists_loop_of_planes`
-/

open CategoryTheory TopologicalSpace

noncomputable section

namespace FactorizationHomology.Surface

/-- The complex coordinate of the plane. -/
def complexCoordinate (s : Bool) : C(plane.{0} s, ℂ) where
  toFun x := ⟨ModelDisk.toPlane x 0, ModelDisk.toPlane x 1⟩
  continuous_toFun := by
    have h (i : Fin 2) : Continuous fun x : ModelDisk.{0} (Orthant ∅) => ModelDisk.toPlane x i :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.comp
        ModelDisk.continuous_toPlane
    exact Complex.equivRealProdCLM.symm.continuous.comp ((h 0).prodMk (h 1))

/-- The point of the plane with complex coordinate `t / 2`. -/
def halfPoint (s : Bool) (t : ℝ) : plane.{0} s :=
  ModelDisk.ofPlane !₂[t / 2, 0]

/-- A framed plane moves around the origin by translations. -/
theorem exists_loop_of_planes (O : Opens (plane.{0} true))
    (hO : ∀ x, complexCoordinate true x ≠ 0 → x ∈ O) : ∃ r : ℝ, 0 < r ∧ r < 2 ∧
      ∃ e : C(stdSimplex ℝ (Fin 2), plane.{0} true ⟶ (plane.{0} true).restrict O),
        e (stdSimplex.vertex 0) = e (stdSimplex.vertex 1) ∧
          ∀ p (t : ℝ), t = 1 ∨ t = -1 → complexCoordinate true
            (Hom.toContinuousMap (e p ≫ ofRestrict _ O) (halfPoint true t)) =
              2 * Complex.exp (2 * Real.pi * Complex.I * p 1) + t * r := by
  let a := IncreasingMap.arctanBox 0 (half_pos one_pos)
  let c : ℝ → EuclideanSpace ℝ (Fin 2) := fun θ => !₂[2 * Real.cos θ, 2 * Real.sin θ]
  let f : ℝ → (plane.{0} true ⟶ plane.{0} true) := fun θ =>
    planeProdHom true a a ≫ planeTranslation (c θ)
  have hc : Continuous c := by fun_prop
  have hf : Continuous f := (continuous_comp true _ _ _).comp
    (continuous_const.prodMk (continuous_planeTranslation.comp hc))
  have hval (θ x) : complexCoordinate true (Hom.toContinuousMap (f θ) x) =
      2 * Complex.exp (θ * Complex.I) + ⟨1 / 2 * Real.arctan (ModelDisk.toPlane x 0),
        1 / 2 * Real.arctan (ModelDisk.toPlane x 1)⟩ := by
    have h : complexCoordinate true (Hom.toContinuousMap (f θ) x) =
        ⟨0 + 1 / 2 * Real.arctan (ModelDisk.toPlane x 0) + 2 * Real.cos θ,
          0 + 1 / 2 * Real.arctan (ModelDisk.toPlane x 1) + 2 * Real.sin θ⟩ := rfl
    rw [h]
    apply Complex.ext <;> simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, add_comm]
  have hr (θ) : Set.range (Hom.toContinuousMap (f θ)) ⊆
      Set.range (Hom.toContinuousMap (ofRestrict (plane.{0} true) O)) := by
    rintro _ ⟨x, rfl⟩
    refine ⟨⟨_, hO _ fun h => ?_⟩, toContinuousMap_ofRestrict _ O _⟩
    rw [hval, add_eq_zero_iff_eq_neg] at h
    have h₁ := congrArg norm h
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, norm_neg] at h₁
    have h₂ := Complex.norm_le_abs_re_add_abs_im
      ⟨1 / 2 * Real.arctan (ModelDisk.toPlane x 0), 1 / 2 * Real.arctan (ModelDisk.toPlane x 1)⟩
    have h₃ (y : ℝ) : |1 / 2 * Real.arctan y| < 1 := by
      rw [abs_lt]
      constructor <;> linarith [Real.arctan_lt_pi_div_two y, Real.neg_pi_div_two_lt_arctan y,
        Real.pi_le_four]
    rw [Complex.norm_ofNat, mul_one] at h₁
    linarith [h₃ (ModelDisk.toPlane x 0), h₃ (ModelDisk.toPlane x 1)]
  choose g hg using fun θ => exists_comp_eq_of_range_subset (ofRestrict _ O) (f θ) (hr θ)
  have he := isEmbedding_comp (ofRestrict (plane.{0} true) O) (plane.{0} true)
  have hp : Continuous fun p : stdSimplex ℝ (Fin 2) => 2 * Real.pi * p 1 :=
    continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val)
  refine ⟨1 / 2 * Real.arctan (1 / 2), ?_, ?_, ⟨fun p => g (2 * Real.pi * p 1),
    (he.continuous_iff.2 (hf.congr fun θ => (hg θ).symm)).comp hp⟩, ?_, fun p t ht => ?_⟩
  · have := Real.arctan_pos.2 (half_pos one_pos)
    positivity
  · linarith [Real.arctan_lt_pi_div_two (1 / 2), Real.pi_le_four]
  · refine he.injective ((hg _).trans (Eq.trans ?_ (hg _).symm))
    simp [f, c]
  · refine (congrArg (fun h => complexCoordinate true (Hom.toContinuousMap h _)) (hg _)).trans
      ((hval _ _).trans (congrArg₂ (· + ·) ?_ ?_))
    · push_cast
      ring_nf
    · change (⟨1 / 2 * Real.arctan (t / 2), 1 / 2 * Real.arctan 0⟩ : ℂ) = _
      rcases ht with rfl | rfl
      · apply Complex.ext <;> simp
      · rw [neg_div, Real.arctan_neg]
        apply Complex.ext <;> simp

end FactorizationHomology.Surface

end
