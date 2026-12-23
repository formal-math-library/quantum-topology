/-
The standard once-bordered surfaces, their handlebodies and the boundary model of a cobordism.
-/
import Canon.AlgebraicTopology.SingularChainComplex.Homology
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The standard surfaces `F_g`

The surface `F_g` lies in `ℝ³`: it is the square `[-1, 1]² × 0` with `g` handles standing on it,
spread evenly along the first axis.  In the stretched first coordinate `X = (g + 1) (q₀ + 1) / 2`,
which runs from `0` to `g + 1` over the square, the handle `i` is the surface of the tube of
radius `1/12` about the upper semicircle of radius `1/4` centred at `X = i + 1` on that axis.  So
all the handles of all the surfaces are congruent in these coordinates and their feet lie in
`|X - (i + 1)| ≤ 1/3`, `|q₁| ≤ 1/12`.  Below the square lies a cube, and filling the tubes gives
the handlebody `V_g`, whose boundary contains `F_g` with complement the open disc made of the
other five faces of the cube.

The boundary of a cobordism from `F_g` to `F_f` is modelled on the boundary of the cube
`[-1, 1]³` with `g` handles on its top and `f` tunnels in its bottom: it is the union of
`F_g` moved to height `1`, the four vertical faces, and `F_f` moved to height `-1`.

## Main definitions

* `FiniteTypeFoundations.standardSurface g`, `standardHandlebody g`: `F_g` and `V_g`.
* `FiniteTypeFoundations.meridianClass i`, `parallelClass i`: the classes `α_i` and `β_i`.
* `FiniteTypeFoundations.surfaceLagrangian g`: the subgroup `A_g`.
* `FiniteTypeFoundations.modelSurface g f`: the model of the boundary of a cobordism.
-/

open CategoryTheory AlgebraicTopology Set

noncomputable section

namespace FiniteTypeFoundations

/-- Three-space with its coordinates. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- The first integral homology of a space. -/
abbrev firstHomology (X : Type) [TopologicalSpace X] : ModuleCat.{0} ℤ :=
  (singularHomologyB ℤ 1).obj (TopCat.of X)

/-- The map in first integral homology induced by a continuous map. -/
abbrev firstHomologyMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    firstHomology X →ₗ[ℤ] firstHomology Y :=
  ((singularHomologyB ℤ 1).map (TopCat.ofHom f)).hom

/-- The stretched first coordinate, running from `0` to `g + 1` over the square, measured from
the centre `i + 1` of handle `i`. -/
def handleCoord (g : ℕ) (i : Fin g) (q : Space) : ℝ :=
  ((g : ℝ) + 1) / 2 * (q 0 + 1) - ((i : ℕ) + 1)

/-- The square of the distance to the core circle of handle `i`, in the stretched coordinates. -/
def coreDistSq (g : ℕ) (i : Fin g) (q : Space) : ℝ :=
  (√(handleCoord g i q ^ 2 + q 2 ^ 2) - 1 / 4) ^ 2 + q 1 ^ 2

/-- The surface `F_g ⊆ ℝ³`: the square `[-1, 1]² × 0`, without the feet of the `g` handles,
together with the surfaces of the upper halves of the tubes of radius `1/12` about the circles
of radius `1/4` in the plane of the first and third axes, in the stretched coordinates.  It is a
compact connected surface of genus `g` whose boundary is the boundary of the square, oriented
by the normal out of `V_g`, upward on the square.

See more: chm-functorial-lmo-invariant p.8
Convention: the handles are half tubes, round after the stretch x ↦ (g+1)(x+1)/2, centred at 1, …, g and numbered from 0 upwards. F_g is the set with the orientation that ℝ³ gives it by the normal pointing out of V_g, upward on the square: the embedding fixes it, so it is no further datum. -/
def standardSurface (g : ℕ) : Set Space :=
  {q | |q 0| ≤ 1 ∧ |q 1| ≤ 1 ∧ 0 ≤ q 2 ∧
    ((q 2 = 0 ∧ ∀ i, (1 / 12) ^ 2 ≤ coreDistSq g i q) ∨
      ∃ i, coreDistSq g i q = (1 / 12) ^ 2)}

/-- The standard handlebody `V_g` of genus `g`: the cube `[-1, 1]² × [-2, 0]` with the solid
half tubes of the `g` handles attached to its top face.  The surface `F_g` lies in its frontier,
and the rest of the frontier is the open disc made of the other five faces.

See more: chm-functorial-lmo-invariant p.8
Convention: the cube is placed below the square of F_g, so it is the cube with handles of the source translated. -/
def standardHandlebody (g : ℕ) : Set Space :=
  {q | |q 0| ≤ 1 ∧ |q 1| ≤ 1 ∧
    (q 2 ∈ Icc (-2) 0 ∨ 0 ≤ q 2 ∧ ∃ i, coreDistSq g i q ≤ (1 / 12) ^ 2)}

/-- `F_g` lies in `V_g`. -/
theorem standardSurface_subset_standardHandlebody (g : ℕ) :
    standardSurface g ⊆ standardHandlebody g := by
  rintro q ⟨h0, h1, h2, ⟨hq, -⟩ | ⟨i, hi⟩⟩
  · exact ⟨h0, h1, Or.inl ⟨by rw [hq]; norm_num, hq.le⟩⟩
  · exact ⟨h0, h1, Or.inr ⟨h2, i, hi.le⟩⟩

/-- The inclusion of `F_g` in `V_g`. -/
def handlebodyInclusion (g : ℕ) : C(standardSurface g, standardHandlebody g) :=
  ⟨inclusion (standardSurface_subset_standardHandlebody g),
    continuous_inclusion (standardSurface_subset_standardHandlebody g)⟩

section Curves

variable {g : ℕ} (i : Fin g)

/-- The point of three-space with stretched first coordinate `i + 1 + X` and the other two
coordinates `y`, `z`. -/
def handlePoint (X y z : ℝ) : Space :=
  !₂[2 * (((i : ℕ) : ℝ) + 1 + X) / ((g : ℝ) + 1) - 1, y, z]

theorem handleCoord_handlePoint (j : Fin g) (X y z : ℝ) :
    handleCoord g j (handlePoint i X y z) = X + ((i : ℕ) - (j : ℕ) : ℝ) := by
  have : ((g : ℝ) + 1) ≠ 0 := by positivity
  simp [handleCoord, handlePoint]
  field_simp
  ring

theorem abs_handlePoint_zero_le {X : ℝ} (hX : |X| ≤ 1) (y z : ℝ) :
    |handlePoint i X y z 0| ≤ 1 := by
  have hi : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.isLt
  have hi0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
  have hg : (0 : ℝ) < (g : ℝ) + 1 := by positivity
  rw [abs_le] at hX
  show |2 * (((i : ℕ) : ℝ) + 1 + X) / ((g : ℝ) + 1) - 1| ≤ 1
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ hg, div_le_iff₀ hg]
  constructor <;> linarith

/-- The circle round the top of handle `i`, run once: the point of angle `θ` lies at height
`1/4 + cos θ / 12` over the centre of the handle, with second coordinate `sin θ / 12`. -/
def meridianPoint (θ : ℝ) : Space :=
  handlePoint i 0 (Real.sin θ / 12) (1 / 4 + Real.cos θ / 12)

theorem meridianPoint_mem (θ : ℝ) : meridianPoint i θ ∈ standardSurface g := by
  have hc := Real.neg_one_le_cos θ
  have hs := Real.abs_sin_le_one θ
  refine ⟨abs_handlePoint_zero_le i (by simp) _ _, ?_, ?_, Or.inr ⟨i, ?_⟩⟩
  · show |Real.sin θ / 12| ≤ 1
    rw [abs_div]; norm_num; linarith
  · show 0 ≤ 1 / 4 + Real.cos θ / 12
    linarith
  · rw [coreDistSq, meridianPoint, handleCoord_handlePoint, sub_self, add_zero]
    show (√(0 ^ 2 + (1 / 4 + Real.cos θ / 12) ^ 2) - 1 / 4) ^ 2 + (Real.sin θ / 12) ^ 2 = _
    have e : (0 : ℝ) ≤ 1 / 4 + Real.cos θ / 12 := by linarith
    rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq e]
    linear_combination (1 / 144 : ℝ) * Real.sin_sq_add_cos_sq θ

/-- The circle through the two feet of handle `i`, run once, of radius `1/3` in the stretched
coordinates: it passes over the handle in the upper half of the plane `q₁ = 0` and returns in
the square through negative values of `q₁`. -/
def parallelPoint (φ : ℝ) : Space :=
  handlePoint i (Real.cos φ / 3) (min 0 (Real.sin φ / 3)) (max 0 (Real.sin φ / 3))

theorem parallelPoint_mem (φ : ℝ) : parallelPoint i φ ∈ standardSurface g := by
  have hc := Real.abs_cos_le_one φ
  have hs := abs_le.1 (Real.abs_sin_le_one φ)
  have hsq := Real.sin_sq_add_cos_sq φ
  refine ⟨abs_handlePoint_zero_le i (by rw [abs_div]; norm_num; linarith) _ _, ?_, le_max_left _ _,
    ?_⟩
  · show |min 0 (Real.sin φ / 3)| ≤ 1
    exact abs_le.2 ⟨le_min (by norm_num) (by linarith), (min_le_left _ _).trans zero_le_one⟩
  · rcases le_total 0 (Real.sin φ / 3) with h | h
    · refine Or.inr ⟨i, ?_⟩
      rw [coreDistSq, parallelPoint, handleCoord_handlePoint, sub_self, add_zero]
      show (√((Real.cos φ / 3) ^ 2 + max 0 (Real.sin φ / 3) ^ 2) - 1 / 4) ^ 2 +
        min 0 (Real.sin φ / 3) ^ 2 = _
      have e : (Real.cos φ / 3) ^ 2 + (Real.sin φ / 3) ^ 2 = (1 / 3) ^ 2 := by
        linear_combination (1 / 9 : ℝ) * hsq
      rw [max_eq_right h, min_eq_left h, e, Real.sqrt_sq (by norm_num)]
      norm_num
    · refine Or.inl ⟨max_eq_left h, fun j => ?_⟩
      rw [coreDistSq, parallelPoint, handleCoord_handlePoint]
      show _ ≤ (√(_ ^ 2 + max 0 (Real.sin φ / 3) ^ 2) - 1 / 4) ^ 2 + min 0 (Real.sin φ / 3) ^ 2
      rw [max_eq_left h, min_eq_right h, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]
      rcases eq_or_ne j i with rfl | hj
      · rw [sub_self, add_zero, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        nlinarith [sq_abs (Real.cos φ), abs_nonneg (Real.cos φ)]
      · have hd : (1 : ℝ) ≤ |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| := by
          rcases lt_or_gt_of_ne (fun e : (j : ℕ) = i => hj (Fin.ext e)) with hji | hji
          · have : ((j : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast hji
            exact le_trans (by linarith) (le_abs_self _)
          · have : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast hji
            exact le_trans (by linarith) (neg_le_abs _)
        have hx : |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| ≤
            |Real.cos φ / 3 + (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ))| + |Real.cos φ / 3| := by
          have := abs_sub (Real.cos φ / 3 + (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ))) (Real.cos φ / 3)
          simpa using this
        rw [abs_div (Real.cos φ), abs_of_pos (by norm_num : (0 : ℝ) < 3)] at hx
        nlinarith [sq_nonneg (Real.sin φ / 3)]

/-- The homology class in `F_g` of a loop given by a periodic map into three-space. -/
def loopHomology (γ : ℝ → Space) (hc : Continuous γ) (hmem : ∀ t, γ t ∈ standardSurface g)
    (hp : γ (2 * Real.pi) = γ 0) : firstHomology (standardSurface g) :=
  Hurewicz.loopClass (ULift.moduleEquiv (R := ℤ) (M := ℤ)) (⟨γ 0, hmem 0⟩ : standardSurface g)
    (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      { toFun := fun t => ⟨γ (2 * Real.pi * (t : ℝ)), hmem _⟩
        continuous_toFun := by fun_prop
        source' := by simp
        target' := by simpa using hp })))

theorem continuous_meridianPoint : Continuous (meridianPoint i) := by
  unfold meridianPoint handlePoint; fun_prop

theorem continuous_parallelPoint : Continuous (parallelPoint i) := by
  unfold parallelPoint handlePoint; fun_prop

/-- The class `α_i` in `H₁(F_g; ℤ)` of the meridian of handle `i`.

See more: chm-functorial-lmo-invariant p.8; chm-functorial-lmo-invariant p.9
Convention: α_i stands for the class in H₁(F_g) of the based loop α_i, as in A_g = ⟨α_1, …, α_g⟩; the meridian starts at the top of the handle in the increasing direction of the second axis. -/
def meridianClass : firstHomology (standardSurface g) :=
  loopHomology (meridianPoint i) (continuous_meridianPoint i) (meridianPoint_mem i)
    (by simp [meridianPoint])

/-- The class `β_i` in `H₁(F_g; ℤ)` of the parallel of handle `i`.

See more: chm-functorial-lmo-invariant p.8; chm-functorial-lmo-invariant p.10
Convention: β_i stands for the class in H₁(F_g) of the based loop β_i, as in B_g = ⟨β_1, …, β_g⟩; the parallel runs over the handle in the decreasing direction of the first axis and back in the square where the second coordinate is negative. -/
def parallelClass : firstHomology (standardSurface g) :=
  loopHomology (parallelPoint i) (continuous_parallelPoint i) (parallelPoint_mem i)
    (by simp [parallelPoint])

end Curves

/-- The subgroup `A_g` of `H₁(F_g; ℤ)`: the classes which vanish in the handlebody `V_g`.

See more: chm-functorial-lmo-invariant p.9 -/
def surfaceLagrangian (g : ℕ) : Submodule ℤ (firstHomology (standardSurface g)) :=
  LinearMap.ker (firstHomologyMap (handlebodyInclusion g))

/-- The base point `*` of `F_g`, the middle of the front edge of the square. -/
def surfaceBasepoint (g : ℕ) : standardSurface g :=
  ⟨!₂[0, -1, 0], by simp, by simp, by simp, Or.inl ⟨by simp, fun i => by
    simp only [coreDistSq]
    refine le_trans (by norm_num) (le_add_of_nonneg_left (sq_nonneg _))⟩⟩

/-- The subgroup `B_g` of `H₁(F_g; ℤ)` spanned by the classes of the parallels, a complement
of `A_g`.

See more: chm-functorial-lmo-invariant p.10
Convention: given by its spanning classes β_i; the source also describes it as the kernel into the cube with tunnels. -/
def surfaceComplement (g : ℕ) : Submodule ℤ (firstHomology (standardSurface g)) :=
  Submodule.span ℤ (range (parallelClass (g := g)))

/-- The unit vector of the third axis. -/
def vertical : Space :=
  !₂[0, 0, 1]

/-- The four vertical faces `∂([-1, 1]²) × [-1, 1]` of the cube. -/
def sideFaces : Set Space :=
  {q | max |q 0| |q 1| = 1 ∧ |q 2| ≤ 1}

/-- The model of the boundary of a cobordism from `F_g` to `F_f`: the surface `F_g` raised to
height `1`, the vertical faces, and `F_f` lowered to height `-1`, glued along the boundary
squares.  It is the boundary of the cube with `g` handles on top and `f` tunnels at the bottom,
a closed connected surface.  A cobordism orients its boundary as that of this body: as `F_g` on
the top and opposite to `F_f` at the bottom.

See more: chm-functorial-lmo-invariant p.8
Convention: this is only the boundary ∂C of the cube C with f tunnels and g handles, the domain of the parametrisation in the definition of a cobordism, not C itself. It lies in ℝ³, so its orientation as ∂C, by the normal out of C, is fixed by the embedding and is no further datum, as for F_g. The side is the rim max(|x|, |y|) = 1 of the square, taken with the heights from -1 to 1. -/
def modelSurface (g f : ℕ) : Set Space :=
  (· + vertical) '' standardSurface g ∪ sideFaces ∪ (· - vertical) '' standardSurface f

/-- The top surface in the model. -/
def modelTop (g f : ℕ) : C(standardSurface g, modelSurface g f) :=
  ⟨fun q => ⟨q.1 + vertical, Or.inl (Or.inl ⟨q.1, q.2, rfl⟩)⟩, by fun_prop⟩

/-- The bottom surface in the model. -/
def modelBottom (g f : ℕ) : C(standardSurface f, modelSurface g f) :=
  ⟨fun q => ⟨q.1 - vertical, Or.inr ⟨q.1, q.2, rfl⟩⟩, by fun_prop⟩

/-- The vertical faces in the model. -/
def modelSide (g f : ℕ) : C(sideFaces, modelSurface g f) :=
  ⟨fun q => ⟨q.1, Or.inl (Or.inr q.2)⟩, by fun_prop⟩

end FiniteTypeFoundations

end
