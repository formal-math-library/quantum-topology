/-
Vectors of the complexification of a vector bundle from their coordinates.
-/
import Canon.Lemmas.ComparisonTheorems.FramingNumber.ComplexSections
import Canon.Lemmas.Manifold.ChernWeil.CrossFrame

/-!
# Vectors of the complexification from coordinates

The coordinates of a smooth section of the complexification of a real vector bundle, in the frames
of the bundle, give a continuous family of vectors of the complexification.

## Main definitions

* `ComparisonTheorems.FramingNumber.coordinateVector`: the vector with given coordinates.

## Main results

* `ComparisonTheorems.FramingNumber.continuous_coordinateVector`: the continuous family.
-/

open AlgebraicTopology Bundle Module Set Topology ChernWeil Matrix
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.FramingNumber

attribute [local instance] ringHomIsometric_algebraMap finiteDimensional_complexified

section Fibre

variable {n : ℕ} {T : Type} [AddCommGroup T] [Module ℝ T] [TopologicalSpace T] [ContinuousSMul ℝ T]

/-- The complex combinations of real vectors. -/
def complexCombination (e : Fin n → T) : (Fin n → ℂ) →ₗ[ℂ] Complexified T where
  toFun w := ∑ a, w a • realVector (e a)
  map_add' w w' := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => add_smul (w a) (w' a) (realVector (e a))
  map_smul' c w := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ => mul_smul c (w a) (realVector (e a))

/-- The value of a real one-form on a complex combination. -/
theorem complexCombination_apply (e : Fin n → T) (w : Fin n → ℂ) (ℓ : T →L[ℝ] ℝ) :
    complexCombination e w ℓ = ∑ a, w a * (ℓ (e a) : ℂ) := by
  change (∑ a, w a • realVector (e a)) ℓ = _
  rw [_root_.sum_apply]
  rfl

/-- Real vectors with dual one-forms are independent over `ℂ`. -/
theorem complexCombination_injective {e : Fin n → T} {ℓ : Fin n → T →L[ℝ] ℝ}
    (h : ∀ a b, ℓ a (e b) = if a = b then 1 else 0) :
    Function.Injective (complexCombination e) := by
  refine (injective_iff_map_eq_zero _).2 fun w hw => funext fun a => ?_
  have h1 := complexCombination_apply e w (ℓ a)
  rw [hw] at h1
  simpa [h, apply_ite] using h1.symm

/-- The complex combinations of real combinations of vectors. -/
theorem complexCombination_mulVec {e e' : Fin n → T} {C : Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ b, e' b = ∑ a, C a b • e a) (w : Fin n → ℂ) :
    complexCombination e (C.map Complex.ofReal *ᵥ w) = complexCombination e' w := by
  refine ContinuousLinearMap.ext fun ℓ => ?_
  rw [complexCombination_apply, complexCombination_apply]
  simp only [h, map_sum, map_smul, mulVec, dotProduct, map_apply, Finset.sum_mul, Finset.mul_sum,
    smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring

end Fibre

variable {n : ℕ} {X : Type} [TopologicalSpace X] {ι : Type*}
  {Z : VectorBundleCore ℝ X (EuclideanSpace ℝ (Fin n)) ι}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {B : Type} [TopologicalSpace B] [ChartedSpace H' B] {j : B → X}

variable (Z) in
/-- The vector of the complexification of a fibre with given coordinates. -/
def coordinateVector (x : X) : (Fin n → ℂ) →ₗ[ℂ] Complexified (Z.Fiber x) :=
  complexCombination (T := Z.Fiber x) fun a => EuclideanSpace.single a (1 : ℝ)

variable (Z) in
/-- The vector determines the coordinates. -/
theorem coordinateVector_injective (x : X) : Function.Injective (coordinateVector Z x) :=
  complexCombination_injective (T := Z.Fiber x)
    (ℓ := fun a => EuclideanSpace.proj (𝕜 := ℝ) a) fun a b => by
      change (EuclideanSpace.single b (1 : ℝ)) a = _
      simp

/-- The vectors with given coordinates in a complex frame. -/
theorem coordinateVector_mulVec_injective {T : ι → B → Matrix (Fin n) (Fin n) ℂ}
    (hT : IsComplexFrame J Z j T) (y : B) :
    Function.Injective ((coordinateVector Z (j y)).comp (T (Z.indexAt (j y)) y).mulVecLin) := by
  refine (coordinateVector_injective Z (j y)).comp (Function.LeftInverse.injective
    (g := fun v => (T (Z.indexAt (j y)) y).adjugate *ᵥ v) fun v => ?_)
  refine (mulVec_mulVec _ _ _).trans ?_
  rw [adjugate_mul, hT.det_eq_one _ y (Z.mem_baseSet_at _), one_smul, one_mulVec]

/-- The vector of a section in the frame `i`. -/
theorem coordinateVector_eq {s : ι → B → Fin n → ℂ} (hs : IsComplexSection J Z j s) {i : ι} {y : B}
    (hi : j y ∈ Z.baseSet i) : coordinateVector Z (j y) (s (Z.indexAt (j y)) y) =
      complexCombination (fun b => FrameForms.constantSection (Z := Z) i
        (EuclideanSpace.single b (1 : ℝ)) (j y)) (s i y) := by
  rw [hs.eq_mulVec i _ y ⟨hi, Z.mem_baseSet_at _⟩]
  set L := Z.coordChange i (Z.indexAt (j y)) (j y)
  have h1 : complexMatrix n L =
      (Matrix.of fun a b => L (EuclideanSpace.single b 1) a).map Complex.ofReal := by
    ext a b
    exact complexMatrix_apply L a b
  rw [h1]
  refine complexCombination_mulVec (T := Z.Fiber (j y)) (fun b => ?_) (s i y)
  have h2 (v : EuclideanSpace ℝ (Fin n)) : v = ∑ a, v a • EuclideanSpace.single a (1 : ℝ) := by
    ext a
    simp [Pi.single_apply]
  exact h2 (L (EuclideanSpace.single b 1))

/-- **The vectors of a smooth section** are a continuous family. -/
theorem continuous_coordinateVector (hj : Continuous j) {s : ι → B → Fin n → ℂ}
    (hs : IsComplexSection J Z j s) :
    Continuous fun y => (⟨j y, coordinateVector Z (j y) (s (Z.indexAt (j y)) y)⟩ :
      TotalSpace (Complexified (EuclideanSpace ℝ (Fin n))) fun x => Complexified (Z.Fiber x)) := by
  refine continuous_iff_continuousAt.2 fun y₀ => ?_
  set i := Z.indexAt (j y₀)
  have hW : IsOpen (j ⁻¹' Z.baseSet i) := (Z.isOpen_baseSet i).preimage hj
  refine ContinuousOn.continuousAt (continuousOn_iff_continuous_domRestrict.2 ?_)
    (hW.mem_nhds (Z.mem_baseSet_at (j y₀)))
  have h1 : Continuous fun y : j ⁻¹' Z.baseSet i => (⟨j y, ∑ b, s i y b •
      realVector (FrameForms.constantSection (Z := Z) i (EuclideanSpace.single b (1 : ℝ)) (j y))⟩ :
      TotalSpace (Complexified (EuclideanSpace ℝ (Fin n))) fun x => Complexified (Z.Fiber x)) := by
    refine continuous_sum_smul (hj.comp continuous_subtype_val) (fun b => ?_) fun b => ?_
    · exact continuous_iff_continuousAt.2 fun y => ((continuous_apply b).continuousAt.comp
        (hs.contMDiffAt i y y.2).continuousAt).comp continuous_subtype_val.continuousAt
    · refine continuous_realVector ?_
      have h2 := (Z.localTriv i).toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
        (f := fun y : j ⁻¹' Z.baseSet i => (j y, EuclideanSpace.single b (1 : ℝ)))
        ((hj.comp continuous_subtype_val).prodMk continuous_const) fun y =>
          (Z.localTriv i).mem_target.2 y.2
      exact h2
  refine h1.congr fun y => ?_
  exact congrArg (TotalSpace.mk (j y)) (coordinateVector_eq hs y.2).symm

end ComparisonTheorems.FramingNumber
