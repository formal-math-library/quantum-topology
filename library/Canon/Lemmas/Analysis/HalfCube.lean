/-
The triangle and the prism over it as chains of affine simplices.
-/
import Canon.Lemmas.Analysis.CubeTriangulation
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The triangle and the prism over it

The triangle `{(s, t) | 0 ≤ t ≤ s ≤ 1}` is one of the two simplices of the square, and the prism
`{(u, s, t) | t ≤ s}` over it consists of the three simplices of the cube in which the second
coordinate comes before the third.

## Main results

* `CubeTriangulation.sbdry_triangleChain`, `CubeTriangulation.sbdry_halfCubeChain`: the
  boundaries.
* `CubeTriangulation.setIntegral_triangle`, `CubeTriangulation.setIntegral_halfCube`: the
  integrals over the simplices as iterated integrals.
* `CubeTriangulation.integral_triangle_deriv_sub`: Green's formula on the triangle.
-/

open Finset MeasureTheory Equiv SingularSubdivision
open scoped ContinuousMap

namespace CubeTriangulation

variable {k m : ℕ} {X : Type*} [TopologicalSpace X]

/-! ### The boundaries -/

/-- The triangle `t ≤ s` as a chain, pushed along `F`. -/
noncomputable def triangleChain (F : C(Fin 2 → ℝ, X)) : SChain X 2 :=
  Finsupp.single (F.comp (simplexMap 1)) 1

/-- The prism `t ≤ s` over the triangle as a chain: the simplices of the cube in which the
coordinate `s` comes before `t`, pushed along `F`. -/
noncomputable def halfCubeChain (F : C(Fin 3 → ℝ, X)) : SChain X 3 :=
  ∑ π ∈ univ.filter (fun π : Perm (Fin 3) => π.symm 1 < π.symm 2),
    ((Perm.sign π : ℤˣ) : ℤ) • Finsupp.single (F.comp (simplexMap π)) 1

/-- The diagonal `x ↦ (x, x)` of the square. -/
def diagonal : C(Fin 1 → ℝ, Fin 2 → ℝ) :=
  ⟨fun x => ![x 0, x 0], by fun_prop⟩

/-- The diagonal `(u, x) ↦ (u, x, x)` of the prism. -/
def prismDiagonal : C(Fin 2 → ℝ, Fin 3 → ℝ) :=
  ⟨fun y => ![y 0, y 1, y 1], by fun_prop⟩

theorem side_apply_three (c : ℝ) (y : Fin 2 → ℝ) :
    side 0 c y = ![c, y 0, y 1] ∧ side 1 c y = ![y 0, c, y 1] ∧
      side 2 c y = ![y 0, y 1, c] := by
  refine ⟨?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;> rfl

theorem filter_prism :
    (univ.filter fun π : Perm (Fin 3) => π.symm 1 < π.symm 2) =
      {1, swap 0 1, finRotate 3} := by
  decide

theorem cubeChain_one (F : C(Fin 1 → ℝ, X)) :
    cubeChain F = Finsupp.single (F.comp (simplexMap 1)) 1 :=
  (Fintype.sum_subsingleton _ (1 : Perm (Fin 1))).trans (by simp)

theorem cubeChain_two (F : C(Fin 2 → ℝ, X)) :
    cubeChain F = Finsupp.single (F.comp (simplexMap 1)) 1 -
      Finsupp.single (F.comp (simplexMap (swap 0 1))) 1 := by
  rw [cubeChain, show (univ : Finset (Perm (Fin 2))) = {1, swap 0 1} by decide,
    Finset.sum_insert (by decide), Finset.sum_singleton, Perm.sign_one, Perm.sign_swap (by decide)]
  simp [sub_eq_add_neg]

/-- The boundary of the triangle. -/
theorem sbdry_triangleChain (F : C(Fin 2 → ℝ, X)) :
    sbdry X 1 (triangleChain F) = cubeChain (F.comp (side 0 1)) - cubeChain (F.comp diagonal) +
      cubeChain (F.comp (side 1 0)) := by
  have h0 : (simplexMap (1 : Perm (Fin 2))).comp (face 1 0) = (side 0 1).comp (simplexMap 1) := by
    refine ContinuousMap.ext fun t => funext fun j => ?_
    simp only [ContinuousMap.comp_apply, simplexMap_face, side, ContinuousMap.coe_mk]
    fin_cases j <;> simp [simplexMap_apply, vertex, Perm.one_def, Fin.sum_univ_two,
      Fin.insertNth_zero']
  have h1 : (simplexMap (1 : Perm (Fin 2))).comp (face 1 1) =
      diagonal.comp (simplexMap 1) := by
    refine ContinuousMap.ext fun t => funext fun j => ?_
    simp only [ContinuousMap.comp_apply, simplexMap_face, diagonal, ContinuousMap.coe_mk]
    fin_cases j <;> simp [simplexMap_apply, vertex, Perm.one_def, Fin.sum_univ_two, Fin.succAbove]
  have h2 : (simplexMap (1 : Perm (Fin 2))).comp (face 1 2) = (side 1 0).comp (simplexMap 1) := by
    refine ContinuousMap.ext fun t => funext fun j => ?_
    simp only [ContinuousMap.comp_apply, simplexMap_face, side, ContinuousMap.coe_mk]
    fin_cases j <;> simp [simplexMap_apply, vertex, Perm.one_def, Fin.sum_univ_two, Fin.succAbove,
      Fin.insertNth, Fin.succAboveCases]
  rw [triangleChain, sbdry_single]
  refine (Fin.sum_univ_three _).trans ?_
  simp only [ContinuousMap.comp_assoc, h0, h1, h2, cubeChain_one]
  simp [sub_eq_add_neg]

/-- The boundary of the prism over the triangle: the triangles at `u = 1` and `u = 0`, and the
squares over the sides `s = 1`, `s = t` and `t = 0` of the triangle. -/
theorem sbdry_halfCubeChain (F : C(Fin 3 → ℝ, X)) :
    sbdry X 2 (halfCubeChain F) =
      triangleChain (F.comp (side 0 1)) - triangleChain (F.comp (side 0 0)) -
        cubeChain (F.comp (side 1 1)) + cubeChain (F.comp prismDiagonal) -
          cubeChain (F.comp (side 2 0)) := by
  have hR : (finRotate 3).symm 0 = 2 ∧ (finRotate 3).symm 1 = 0 ∧ (finRotate 3).symm 2 = 1 := by
    decide
  have hP0 : (simplexMap (1 : Perm (Fin 3))).comp (face 2 0) =
      (side 0 1).comp (simplexMap 1) := by
    refine ContinuousMap.ext fun t => funext fun j => ?_
    simp only [ContinuousMap.comp_apply, simplexMap_face]
    fin_cases j <;>
      simp [simplexMap_apply, vertex, Perm.one_def, side_apply_three, Fin.sum_univ_three,
        Fin.succAbove]
  have hP2 : (simplexMap (1 : Perm (Fin 3))).comp (face 2 2) =
      prismDiagonal.comp (simplexMap 1) := by
    refine ContinuousMap.ext fun t => funext fun j => ?_
    simp only [ContinuousMap.comp_apply, simplexMap_face]
    fin_cases j <;>
      simp [simplexMap_apply, vertex, Perm.one_def, prismDiagonal, Fin.sum_univ_three,
        Fin.succAbove]
  have hP3 : (simplexMap (1 : Perm (Fin 3))).comp (face 2 3) =
      (side 2 0).comp (simplexMap 1) := by
    refine ContinuousMap.ext fun t => funext fun j => ?_
    simp only [ContinuousMap.comp_apply, simplexMap_face]
    fin_cases j <;>
      simp [simplexMap_apply, vertex, Perm.one_def, side_apply_three, Fin.sum_univ_three,
        Fin.succAbove]
  have hQ0 : (simplexMap (swap 0 1 : Perm (Fin 3))).comp (face 2 0) =
      (side 1 1).comp (simplexMap 1) := by
    refine ContinuousMap.ext fun t => funext fun j => ?_
    simp only [ContinuousMap.comp_apply, simplexMap_face]
    fin_cases j <;>
      simp [simplexMap_apply, vertex, Perm.one_def, side_apply_three, swap_apply_def,
        Fin.sum_univ_three, Fin.succAbove]
  have hQ1 : (simplexMap (swap 0 1 : Perm (Fin 3))).comp (face 2 1) =
      (simplexMap (1 : Perm (Fin 3))).comp (face 2 1) := by
    refine ContinuousMap.ext fun t => funext fun j => ?_
    simp only [ContinuousMap.comp_apply, simplexMap_face]
    fin_cases j <;>
      simp [vertex, Perm.one_def, swap_apply_def, Fin.sum_univ_three, Fin.succAbove]
  have hQ3 : (simplexMap (swap 0 1 : Perm (Fin 3))).comp (face 2 3) =
      (side 2 0).comp (simplexMap (swap 0 1)) := by
    refine ContinuousMap.ext fun t => funext fun j => ?_
    simp only [ContinuousMap.comp_apply, simplexMap_face]
    fin_cases j <;>
      simp [simplexMap_apply, vertex, side_apply_three, swap_apply_def, Fin.sum_univ_three,
        Fin.succAbove]
  have hR0 : (simplexMap (finRotate 3)).comp (face 2 0) =
      (side 1 1).comp (simplexMap (swap 0 1)) := by
    refine ContinuousMap.ext fun t => funext fun j => ?_
    simp only [ContinuousMap.comp_apply, simplexMap_face]
    fin_cases j <;>
      simp [simplexMap_apply, vertex, side_apply_three, hR, Fin.sum_univ_three, Fin.succAbove]
  have hR1 : (simplexMap (finRotate 3)).comp (face 2 1) =
      prismDiagonal.comp (simplexMap (swap 0 1)) := by
    refine ContinuousMap.ext fun t => funext fun j => ?_
    simp only [ContinuousMap.comp_apply, simplexMap_face]
    fin_cases j <;>
      simp [simplexMap_apply, vertex, prismDiagonal, hR, Fin.sum_univ_three, Fin.succAbove]
  have hR2 : (simplexMap (finRotate 3)).comp (face 2 2) =
      (simplexMap (swap 0 1 : Perm (Fin 3))).comp (face 2 2) := by
    refine ContinuousMap.ext fun t => funext fun j => ?_
    simp only [ContinuousMap.comp_apply, simplexMap_face]
    fin_cases j <;>
      simp [vertex, hR, swap_apply_def, Fin.sum_univ_three, Fin.succAbove]
  have hR3 : (simplexMap (finRotate 3)).comp (face 2 3) =
      (side 0 0).comp (simplexMap 1) := by
    refine ContinuousMap.ext fun t => funext fun j => ?_
    simp only [ContinuousMap.comp_apply, simplexMap_face]
    fin_cases j <;>
      simp [simplexMap_apply, vertex, Perm.one_def, side_apply_three, hR, Fin.sum_univ_three,
        Fin.succAbove]
  have hs : ∀ σ : C(Splx 3, X), sbdry X 2 (Finsupp.single σ 1) =
      Finsupp.single (σ.comp (face 2 0)) 1 - Finsupp.single (σ.comp (face 2 1)) 1 +
        Finsupp.single (σ.comp (face 2 2)) 1 - Finsupp.single (σ.comp (face 2 3)) 1 := fun σ => by
    rw [sbdry_single]
    refine (Fin.sum_univ_four _).trans ?_
    simp [sub_eq_add_neg, pow_succ]
  rw [halfCubeChain, filter_prism, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, Perm.sign_one, Perm.sign_swap (by decide),
    sign_finRotate]
  simp only [map_add, map_smul, hs, ContinuousMap.comp_assoc, hP0, hP2, hP3, hQ0, hQ1, hQ3,
    hR0, hR1, hR2, hR3, cubeChain_two, triangleChain]
  simp
  abel

/-! ### The integrals -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The chambers in which the coordinate `i` comes before `j` fill the half `x j ≤ x i` of the
cube. -/
theorem iUnion_chamber_before {i j : Fin k} (hij : i ≠ j) :
    ⋃ π : {π : Perm (Fin k) // π.symm i < π.symm j}, chamber π.1 =
      Set.Icc (0 : Fin k → ℝ) 1 ∩ {y | y j ≤ y i} := by
  ext y
  simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨⟨π, hπ⟩, hy, hanti⟩ => ⟨⟨fun l => (hy l).1, fun l => (hy l).2⟩, ?_⟩, ?_⟩
  · simpa using hanti hπ.le
  rintro ⟨h, hle⟩
  let key : Fin k → ℝ ×ₗ ℕ := fun l => toLex (-y l, if l = i then 0 else 1)
  have hmono := Tuple.monotone_sort key
  refine ⟨⟨Tuple.sort key, lt_of_not_ge fun hle' => ?_⟩, fun l => ⟨h.1 l, h.2 l⟩, fun a b hab => ?_⟩
  · have := hmono hle'
    simp only [Function.comp_apply, apply_symm_apply] at this
    rcases Prod.Lex.le_iff.1 this with hlt | ⟨_, hlt⟩
    · simp only [key, ofLex_toLex] at hlt
      linarith
    · simp [key, hij.symm] at hlt
  · rcases Prod.Lex.le_iff.1 (hmono hab) with hlt | ⟨heq, _⟩
    · simp only [key, Function.comp_apply, ofLex_toLex] at hlt
      linarith
    · simp only [key, Function.comp_apply, ofLex_toLex] at heq
      linarith

/-- The simplices in which `i` comes before `j` compute the integral over half of the cube. -/
theorem sum_filter_setIntegral_comp_linearPart {i j : Fin k} (hij : i ≠ j)
    (ρ : (Fin k → ℝ) → E) (hρ : Continuous ρ) :
    ∑ π ∈ univ.filter (fun π : Perm (Fin k) => π.symm i < π.symm j),
        ∫ x in corner k, ρ (linearPart π x) =
      ∫ y in Set.Icc (0 : Fin k → ℝ) 1 ∩ {y | y j ≤ y i}, ρ y := by
  rw [← iUnion_chamber_before hij,
    integral_iUnion_ae (fun π => (measurableSet_chamber π.1).nullMeasurableSet)
      (fun π σ h => aedisjoint_chamber (Subtype.coe_injective.ne h)), tsum_fintype,
    Finset.sum_subtype (p := fun π : Perm (Fin k) => π.symm i < π.symm j) _ (by simp)]
  · exact Finset.sum_congr rfl fun π _ => setIntegral_chamber π.1 ρ
  · rw [iUnion_chamber_before hij]
    exact hρ.integrableOn_Icc.mono_set Set.inter_subset_left

theorem measurable_cons (a : ℝ) :
    Measurable fun y : Fin m → ℝ => (Fin.cons a y : Fin (m + 1) → ℝ) :=
  (Continuous.finCons (A := fun _ : Fin (m + 1) => ℝ) continuous_const continuous_id).measurable

/-- The integral over a measurable part of the cube is that of the integrals over its slices. -/
theorem setIntegral_cube_inter_succ {A : Set (Fin (m + 1) → ℝ)} (hA : MeasurableSet A)
    (ρ : (Fin (m + 1) → ℝ) → E) (hρ : Continuous ρ) :
    ∫ y in Set.Icc (0 : Fin (m + 1) → ℝ) 1 ∩ A, ρ y =
      ∫ a in (0 : ℝ)..1, ∫ y in Set.Icc (0 : Fin m → ℝ) 1 ∩ (fun y => Fin.cons a y) ⁻¹' A,
        ρ (Fin.cons a y) := by
  rw [← setIntegral_indicator hA,
    setIntegral_cube_succ' _ (hρ.integrableOn_Icc.indicator hA)]
  refine intervalIntegral.integral_congr fun a _ => ?_
  rw [← setIntegral_indicator (measurable_cons a hA)]
  rfl

variable [CompleteSpace E]

/-- The integral over the triangle `t ≤ s`. -/
theorem setIntegral_square_below_diagonal (ρ : (Fin 2 → ℝ) → E) (hρ : Continuous ρ) :
    ∫ y in Set.Icc (0 : Fin 2 → ℝ) 1 ∩ {y | y 1 ≤ y 0}, ρ y =
      ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..s, ρ ![s, t] := by
  rw [setIntegral_cube_inter_succ
    (measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _)) ρ hρ]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [Set.uIcc_of_le zero_le_one] at hs
  rw [setIntegral_cube_inter_succ
    (measurable_cons s (measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _))) _
    (by fun_prop),
    ← intervalIntegral.integral_indicator hs]
  refine intervalIntegral.integral_congr fun t _ => ?_
  by_cases hts : t ≤ s
  · rw [Set.indicator_of_mem (show t ∈ {x | x ≤ s} from hts), Set.inter_eq_left.2 fun y _ => ?_,
      setIntegral_cube_zero]
    · exact congrArg ρ (by ext i; fin_cases i <;> rfl)
    · exact hts
  · rw [Set.indicator_of_notMem (show t ∉ {x | x ≤ s} from hts)]
    exact setIntegral_measure_zero _
      (measure_mono_null (fun y hy => (hts hy.2).elim) (measure_empty (μ := volume)))

/-- The simplex of the triangle computes the iterated integral. -/
theorem setIntegral_triangle (ρ : (Fin 2 → ℝ) → E) (hρ : Continuous ρ) :
    ∫ x in corner 2, ρ (linearPart 1 x) = ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..s, ρ ![s, t] := by
  rw [← setIntegral_square_below_diagonal ρ hρ,
    ← sum_filter_setIntegral_comp_linearPart (i := 0) (j := 1) (by decide) ρ hρ,
    show (univ.filter fun π : Perm (Fin 2) => π.symm 0 < π.symm 1) = {1} by decide,
    Finset.sum_singleton]

/-- The simplices of the prism over the triangle compute the iterated integral. -/
theorem setIntegral_halfCube (ρ : (Fin 3 → ℝ) → E) (hρ : Continuous ρ) :
    ∑ π ∈ univ.filter (fun π : Perm (Fin 3) => π.symm 1 < π.symm 2),
        ∫ x in corner 3, ρ (linearPart π x) =
      ∫ u in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..s, ρ ![u, s, t] := by
  rw [sum_filter_setIntegral_comp_linearPart (by decide) ρ hρ, setIntegral_cube_inter_succ
    (measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _)) ρ hρ]
  refine intervalIntegral.integral_congr fun u _ => ?_
  exact setIntegral_square_below_diagonal _ (by fun_prop)

/-! ### Green's formula -/

/-- **Green's formula on the triangle** `t ≤ s`. -/
theorem integral_triangle_deriv_sub {p q : ℝ → ℝ → E}
    (hp : ContDiff ℝ 1 (Function.uncurry p)) (hq : ContDiff ℝ 1 (Function.uncurry q)) :
    ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..s, (deriv (fun x => q x t) s - deriv (p s) t) =
      (∫ t in (0 : ℝ)..1, q 1 t) + (∫ s in (0 : ℝ)..1, p s 0) -
        ∫ x in (0 : ℝ)..1, (p x x + q x x) := by
  set P : ℝ × ℝ → E := Function.uncurry p
  set Q : ℝ × ℝ → E := Function.uncurry q
  set DP := fderiv ℝ P
  set DQ := fderiv ℝ Q
  have hdP : ∀ z, HasFDerivAt P (DP z) z := fun z =>
    (hp.differentiable one_ne_zero z).hasFDerivAt
  have hdQ : ∀ z, HasFDerivAt Q (DQ z) z := fun z =>
    (hq.differentiable one_ne_zero z).hasFDerivAt
  have cP : Continuous DP := hp.continuous_fderiv one_ne_zero
  have cQ : Continuous DQ := hq.continuous_fderiv one_ne_zero
  have dp : ∀ s t, HasDerivAt (p s) (DP (s, t) (0, 1)) t := fun s t =>
    (hdP (s, t)).comp_hasDerivAt (f := fun x => (s, x)) t
      ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))
  have dq : ∀ s t, HasDerivAt (fun x => q x t) (DQ (s, t) (1, 0)) s := fun s t =>
    (hdQ (s, t)).comp_hasDerivAt (f := fun x => (x, t)) s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))
  simp only [fun s t => (dp s t).deriv, fun s t => (dq s t).deriv]
  have hP : ∀ s, ∫ t in (0 : ℝ)..s, DP (s, t) (0, 1) = p s s - p s 0 := fun s =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => dp s t)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
  -- After `t = s x` the derivative along `s` splits into two exact derivatives.
  have hQ : ∀ s, ∫ t in (0 : ℝ)..s, DQ (s, t) (1, 0) =
      (∫ x in (0 : ℝ)..1, (Q (s, s * x) + s • DQ (s, s * x) (1, x))) - q s s := fun s => by
    have hx : ∀ x, HasDerivAt (fun x => x • Q (s, s * x))
        (Q (s, s * x) + x • s • DQ (s, s * x) (0, 1)) x := fun x => by
      have h1 : HasDerivAt (fun x => (s, s * x)) ((0 : ℝ), s) x := by
        simpa using (hasDerivAt_const x s).prodMk ((hasDerivAt_id x).const_mul s)
      have h2 := (hasDerivAt_id x).fun_smul ((hdQ (s, s * x)).comp_hasDerivAt x h1)
      rw [show ((0 : ℝ), s) = s • ((0 : ℝ), (1 : ℝ)) by simp, map_smul] at h2
      simpa [add_comm] using h2
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hx x)
      (Continuous.intervalIntegrable (by fun_prop) (0 : ℝ) 1)
    simp only [mul_one, one_smul, zero_smul, sub_zero] at hint
    rw [show q s s = Q (s, s) from rfl, ← hint, ← intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have hsub : ∀ x, Q (s, s * x) + s • DQ (s, s * x) (1, x) -
        (Q (s, s * x) + x • s • DQ (s, s * x) (0, 1)) = s • DQ (s, s * x) (1, 0) := fun x => by
      rw [show ((1 : ℝ), x) = (1, 0) + x • ((0 : ℝ), (1 : ℝ)) by simp, map_add, map_smul,
        smul_add, smul_comm s x]
      abel
    simp only [hsub]
    rw [intervalIntegral.integral_smul,
      intervalIntegral.smul_integral_comp_mul_left (f := fun t => DQ (s, t) (1, 0)), mul_zero,
      mul_one]
  have hs : ∀ x s, HasDerivAt (fun s => s • Q (s, s * x))
      (Q (s, s * x) + s • DQ (s, s * x) (1, x)) s := fun x s => by
    have h1 : HasDerivAt (fun s => (s, s * x)) ((1 : ℝ), x) s := by
      simpa using (hasDerivAt_id s).prodMk ((hasDerivAt_id s).mul_const x)
    simpa [add_comm] using (hasDerivAt_id s).fun_smul ((hdQ (s, s * x)).comp_hasDerivAt s h1)
  have hswap : ∫ s in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, (Q (s, s * x) + s • DQ (s, s * x) (1, x)) =
      ∫ t in (0 : ℝ)..1, q 1 t := by
    rw [intervalIntegral_intervalIntegral_swap]
    · refine intervalIntegral.integral_congr fun x _ => ?_
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hs x s)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      simp [Q]
    · refine (Continuous.integrableOn_Icc (a := ((0 : ℝ), (0 : ℝ))) (b := (1, 1))
        (by fun_prop)).mono_set ?_
      rw [← Set.Icc_prod_Icc, Set.uIoc_of_le zero_le_one]
      exact Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
  calc ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..s, (DQ (s, t) (1, 0) - DP (s, t) (0, 1))
      = ∫ s in (0 : ℝ)..1, ((∫ x in (0 : ℝ)..1, (Q (s, s * x) + s • DQ (s, s * x) (1, x))) -
          q s s - (p s s - p s 0)) := by
        refine intervalIntegral.integral_congr fun s _ => ?_
        rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _), hP, hQ]
    _ = _ := by
        have cI : Continuous fun s : ℝ =>
            ∫ x in (0 : ℝ)..1, (Q (s, s * x) + s • DQ (s, s * x) (1, x)) :=
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) _ _
        have cq : Continuous fun s => q s s :=
          hq.continuous.comp (continuous_id.prodMk continuous_id)
        have cp : Continuous fun s => p s s :=
          hp.continuous.comp (continuous_id.prodMk continuous_id)
        have cp0 : Continuous fun s => p s 0 :=
          hp.continuous.comp (continuous_id.prodMk continuous_const)
        have hA : Continuous fun s => (∫ x in (0 : ℝ)..1,
            (Q (s, s * x) + s • DQ (s, s * x) (1, x))) - q s s := cI.sub cq
        have hB : Continuous fun s => p s s - p s 0 := cp.sub cp0
        rw [intervalIntegral.integral_sub (hA.intervalIntegrable _ _) (hB.intervalIntegrable _ _),
          intervalIntegral.integral_sub (cI.intervalIntegrable _ _) (cq.intervalIntegrable _ _),
          intervalIntegral.integral_sub (cp.intervalIntegrable _ _) (cp0.intervalIntegrable _ _),
          hswap, intervalIntegral.integral_add (cp.intervalIntegrable _ _)
            (cq.intervalIntegrable _ _)]
        abel

end CubeTriangulation
