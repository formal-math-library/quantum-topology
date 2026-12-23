import Canon.AlgebraicGeometry.Toric.Polytope
import Canon.Lemmas.ComplementaryLemmas.Toric.CrossPolytope
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Convex.Strict.Extreme
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

open Polynomial Set
open scoped Pointwise

namespace PolytopeSanity

/-- A point has dimension `0`. -/
lemma faceDim_singleton (x : ℝ) : ({x} : Set ℝ).faceDim = 0 := by
  simp [faceDim]

/-- The segment `[0,1]` has dimension `1`. -/
lemma faceDim_Icc : (Icc (0 : ℝ) 1).faceDim = 1 := by
  have h1 : (1 : ℝ) ∈ vectorSpan ℝ (Icc (0 : ℝ) 1) := by
    simpa using vsub_mem_vectorSpan ℝ (right_mem_Icc.2 zero_le_one : (1 : ℝ) ∈ Icc 0 1)
      (left_mem_Icc.2 zero_le_one : (0 : ℝ) ∈ Icc 0 1)
  have h : vectorSpan ℝ (Icc (0 : ℝ) 1) = ⊤ :=
    Submodule.eq_top_iff'.2 fun x ↦ by simpa using Submodule.smul_mem _ x h1
  rw [faceDim, h]
  simp

/-- The only nonempty exposed face of a point is the point. -/
lemma exposed_singleton_iff (x : ℝ) (F : Set ℝ) :
    IsExposed ℝ {x} F ∧ F.Nonempty ↔ F = {x} :=
  ⟨fun ⟨hF, hne⟩ ↦ (Set.Nonempty.subset_singleton_iff hne).1 hF.subset,
    by rintro rfl; exact ⟨IsExposed.refl _, singleton_nonempty x⟩⟩

/-- The nonempty exposed faces of `[0,1]` are `{0}`, `{1}` and `[0,1]`. -/
lemma exposed_Icc_iff (F : Set ℝ) :
    IsExposed ℝ (Icc (0 : ℝ) 1) F ∧ F.Nonempty ↔ F = {0} ∨ F = {1} ∨ F = Icc 0 1 := by
  constructor
  · rintro ⟨hF, hne⟩
    obtain ⟨l, rfl⟩ := hF hne
    obtain ⟨c, hl⟩ : ∃ c : ℝ, ∀ x : ℝ, l x = x * c := ⟨l 1, fun x ↦ by simpa using l.map_smul x 1⟩
    simp only [hl]
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    rcases lt_trichotomy c 0 with h | h | h
    · refine Or.inl (Set.ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩)
      · obtain ⟨hx, hmax⟩ := hx
        have := hmax 0 h0
        rw [mem_singleton_iff]; nlinarith [hx.1]
      · rw [mem_singleton_iff] at hx; subst hx
        exact ⟨h0, fun y hy ↦ by nlinarith [hy.1]⟩
    · refine Or.inr (Or.inr (Set.ext fun x ↦ ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, fun y _ ↦ ?_⟩⟩))
      rw [h, mul_zero, mul_zero]
    · refine Or.inr (Or.inl (Set.ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩))
      · obtain ⟨hx, hmax⟩ := hx
        have := hmax 1 h1
        rw [mem_singleton_iff]; nlinarith [hx.2]
      · rw [mem_singleton_iff] at hx; subst hx
        exact ⟨h1, fun y hy ↦ by nlinarith [hy.2]⟩
  · rintro (rfl | rfl | rfl)
    · refine ⟨fun _ ↦ ⟨-ContinuousLinearMap.id ℝ ℝ, Set.ext fun x ↦ ⟨?_, ?_⟩⟩, singleton_nonempty _⟩
      · rintro rfl
        exact ⟨left_mem_Icc.2 zero_le_one, fun y hy ↦ by simp; linarith [hy.1]⟩
      · rintro ⟨hx, hmax⟩
        have := hmax 0 (left_mem_Icc.2 zero_le_one)
        simp at this
        exact le_antisymm this hx.1
    · refine ⟨fun _ ↦ ⟨ContinuousLinearMap.id ℝ ℝ, Set.ext fun x ↦ ⟨?_, ?_⟩⟩, singleton_nonempty _⟩
      · rintro rfl
        exact ⟨right_mem_Icc.2 zero_le_one, fun y hy ↦ by simpa using hy.2⟩
      · rintro ⟨hx, hmax⟩
        have := hmax 1 (right_mem_Icc.2 zero_le_one)
        simp at this
        exact le_antisymm hx.2 this
    · exact ⟨IsExposed.refl _, nonempty_Icc.2 zero_le_one⟩

/-- The standard `d`-simplex is a simplicial polytope. -/
theorem isSimplicialPolytope_stdSimplex (d : ℕ) :
    (stdSimplex ℝ (Fin (d + 1))).IsSimplicialPolytope := by
  classical
  refine ⟨⟨Finset.univ.image fun i ↦ Pi.single i 1, ?_⟩, fun F hF _ _ ↦ ?_⟩
  · rw [Finset.coe_image, Finset.coe_univ, Set.image_univ,
      convexHull_rangle_single_eq_stdSimplex ℝ (Fin (d + 1))]
  · have hext : F.extremePoints ℝ ⊆
        Set.range fun i : Fin (d + 1) ↦ (Pi.single i 1 : Fin (d + 1) → ℝ) := by
      refine hF.isExtreme.extremePoints_subset_extremePoints.trans ?_
      rw [← convexHull_rangle_single_eq_stdSimplex ℝ (Fin (d + 1))]
      exact extremePoints_convexHull_subset
    have hlin : LinearIndependent ℝ fun i : Fin (d + 1) ↦ (Pi.single i 1 : Fin (d + 1) → ℝ) := by
      convert (Pi.basisFun ℝ (Fin (d + 1))).linearIndependent using 1
      funext i
      simp
    exact hlin.affineIndependent.range.mono hext

/-- The segment `[0,1]` is simplicial; its vertex `{0}` is a simplex although `0` is not
linearly independent. -/
theorem isSimplicialPolytope_Icc : (Icc (0 : ℝ) 1).IsSimplicialPolytope := by
  classical
  refine ⟨⟨{0, 1}, ?_⟩, fun F hF hne hFP ↦ ?_⟩
  · rw [Finset.coe_insert, Finset.coe_singleton, convexHull_pair, segment_eq_Icc zero_le_one]
  · rcases (exposed_Icc_iff F).1 ⟨hF, hne⟩ with rfl | rfl | rfl
    · exact (affineIndependent_of_subsingleton ℝ ((↑) : ({0} : Set ℝ) → ℝ)).mono
        (extremePoints_subset)
    · exact (affineIndependent_of_subsingleton ℝ ((↑) : ({1} : Set ℝ) → ℝ)).mono
        (extremePoints_subset)
    · exact absurd rfl hFP

/-- The cube `[0,1]^3`. -/
def cube : Set (Fin 3 → ℝ) := Set.univ.pi fun _ ↦ Icc 0 1

/-- Its top face `{x ∈ cube | x₂ = 1}`, exposed by the third coordinate. -/
def cubeTop : Set (Fin 3 → ℝ) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).toExposed cube

/-- The top face is the square `[0,1]^2 × {1}`. -/
lemma cubeTop_eq :
    cubeTop = Set.univ.pi fun i : Fin 3 ↦ if i = 2 then Icc (1 : ℝ) 1 else Icc 0 1 := by
  ext x
  change (x ∈ cube ∧ ∀ y ∈ cube, y 2 ≤ x 2) ↔ _
  simp only [cube, mem_univ_pi]
  constructor
  · rintro ⟨hx, hmax⟩ i
    split_ifs with hi
    · subst hi
      exact ⟨hmax (fun _ ↦ 1) (fun _ ↦ ⟨zero_le_one, le_rfl⟩), (hx 2).2⟩
    · exact hx i
  · intro hx
    refine ⟨fun i ↦ ?_, fun y hy ↦ ?_⟩
    · have := hx i
      by_cases hi : i = 2
      · rw [if_pos hi] at this; exact ⟨zero_le_one.trans this.1, this.2⟩
      · rw [if_neg hi] at this; exact this
    · have h2 := hx 2
      rw [if_pos rfl] at h2
      exact (hy 2).2.trans h2.1

/-- Four coplanar vertices of the top face `cubeTop`. -/
def cubeTopVerts : Fin 4 → Fin 3 → ℝ := ![![0, 0, 1], ![1, 0, 1], ![0, 1, 1], ![1, 1, 1]]

/-- Test, non-instance: the cube `[0,1]^3` is not simplicial; its top face is a square, whose
four vertices are affinely dependent. -/
theorem not_isSimplicialPolytope_cube : ¬ cube.IsSimplicialPolytope := by
  rintro ⟨-, h⟩
  have hexp : IsExposed ℝ cube cubeTop :=
    fun _ ↦ ⟨ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2, rfl⟩
  have hne : cubeTop.Nonempty := ⟨fun _ ↦ 1, by
    rw [cubeTop_eq]; intro i _; by_cases hi : i = 2 <;> simp [hi]⟩
  have hP : cubeTop ≠ cube := by
    intro he
    have : (fun _ ↦ (0 : ℝ)) ∈ cubeTop := he ▸ fun _ _ ↦ ⟨le_rfl, zero_le_one⟩
    rw [cubeTop_eq] at this
    simpa using this 2 (mem_univ _)
  have hmem (j : Fin 4) : cubeTopVerts j ∈ cubeTop.extremePoints ℝ := by
    rw [cubeTop_eq, extremePoints_pi]
    intro i _
    fin_cases j <;> fin_cases i <;> simp [cubeTopVerts, extremePoints_Icc]
  have hinj : Function.Injective cubeTopVerts := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [cubeTopVerts, funext_iff, Fin.forall_fin_succ]
  let f : Fin 4 ↪ cubeTop.extremePoints ℝ :=
    ⟨fun j ↦ ⟨cubeTopVerts j, hmem j⟩, fun i j hij ↦ hinj (congrArg Subtype.val hij)⟩
  have hai : AffineIndependent ℝ cubeTopVerts := (h cubeTop hexp hne hP).comp_embedding f
  rw [affineIndependent_iff_of_fintype] at hai
  have hw : ∑ i, (![1, -1, -1, 1] : Fin 4 → ℝ) i = 0 := by simp [Fin.sum_univ_four]
  have := hai ![1, -1, -1, 1] hw (by
    rw [Finset.weightedVSub_eq_linear_combination _ hw]
    ext i; fin_cases i <;> simp [Fin.sum_univ_four, cubeTopVerts])
  simpa using this 0

/-- Degenerate case: the point `{5}` has exactly one vertex (`f_0 = 1`). -/
theorem faceNumber_singleton : ({5} : Set ℝ).faceNumber 0 = 1 := by
  have h : ∀ F : Set ℝ, (IsExposed ℝ ({5} : Set ℝ) F ∧ F.Nonempty ∧ F.faceDim = 0) ↔
      F ∈ ({{5}} : Set (Set ℝ)) := fun F ↦ by
    rw [← and_assoc, exposed_singleton_iff, mem_singleton_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rw [h]; exact faceDim_singleton 5⟩⟩
  rw [faceNumber, Nat.card_congr (Equiv.subtypeEquivRight h), Nat.card_coe_set_eq, ncard_singleton]

/-- The segment `[0,1]` has two vertices (`f_0 = 2`). -/
theorem faceNumber_Icc_zero : (Icc (0 : ℝ) 1).faceNumber 0 = 2 := by
  have h : ∀ F : Set ℝ, (IsExposed ℝ (Icc (0 : ℝ) 1) F ∧ F.Nonempty ∧ F.faceDim = 0) ↔
      F ∈ ({{0}, {1}} : Set (Set ℝ)) := fun F ↦ by
    rw [← and_assoc, exposed_Icc_iff]
    simp only [mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨h | h | h, hd⟩
      · exact Or.inl h
      · exact Or.inr h
      · subst h; rw [faceDim_Icc] at hd; exact absurd hd one_ne_zero
    · rintro (h | h) <;> subst h <;> exact ⟨by simp, faceDim_singleton _⟩
  rw [faceNumber, Nat.card_congr (Equiv.subtypeEquivRight h), Nat.card_coe_set_eq,
    ncard_pair (by simp)]

/-- `h(Σ_3, t) = 1 + t + t^2 + t^3` from the tetrahedron's face vector `(4, 6, 4)`. -/
theorem hOfFVector_tetrahedron :
    hOfFVector 3 (fun i ↦ Nat.choose 4 (i + 1)) = 1 + X + X ^ 2 + X ^ 3 := by
  simp only [hOfFVector, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.choose]
  ring

/-- The square, `f = (4, 4)`: `h = 1 + 2t + t^2`. -/
theorem hOfFVector_square : hOfFVector 2 (fun _ ↦ 4) = 1 + 2 * X + X ^ 2 := by
  simp only [hOfFVector, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  ring

/-- The g-polynomial of `1 + t + ⋯ + t^d` is `1`. -/
theorem gOfH_geom (d : ℕ) : gOfH d (∑ k ∈ Finset.range (d + 1), (X : ℤ[X]) ^ k) = 1 := by
  have h : (1 - X) * ∑ k ∈ Finset.range (d + 1), (X : ℤ[X]) ^ k = 1 - X ^ (d + 1) := by
    have := geom_sum_mul (X : ℤ[X]) (d + 1)
    linear_combination -this
  rw [gOfH, h, Finset.sum_eq_single 0]
  · simp
  · intro l hl hl0
    rw [Finset.mem_range] at hl
    have hd : l ≠ d + 1 := by omega
    simp [coeff_one, coeff_X_pow, hl0, hd]
  · simp

/-- The square: `g = 1 + t`. -/
theorem gOfH_square : gOfH 2 (1 + 2 * X + X ^ 2) = 1 + X := by
  have h : (1 - X) * (1 + 2 * X + X ^ 2 : ℤ[X]) = 1 + X - X ^ 2 - X ^ 3 := by ring
  rw [gOfH, h]
  simp [Finset.sum_range_succ, coeff_one, coeff_X, coeff_X_pow, monomial_one_one_eq_X]

/-- Degenerate case: a point has `h = 1`. -/
theorem simplicialHPolynomial_singleton : ({5} : Set ℝ).simplicialHPolynomial = 1 := by
  simp [simplicialHPolynomial, hOfFVector, faceDim_singleton]

/-- Example `h(Σ_1, t) = 1 + t` for the segment, from its face vector `f_0 = 2`. -/
theorem simplicialHPolynomial_Icc : (Icc (0 : ℝ) 1).simplicialHPolynomial = X + 1 := by
  rw [simplicialHPolynomial, faceDim_Icc, hOfFVector, Finset.sum_range_one, faceNumber_Icc_zero]
  show (X - 1) ^ 1 + ((2 : ℕ) : ℤ[X]) * (X - 1) ^ 0 = X + 1
  push_cast
  ring

/-- The g-polynomial of `h = 1` in dimension `0` is `1`. -/
lemma gOfH_zero_one : gOfH 0 1 = 1 := by
  simp [gOfH]

/-- `g(Σ_1, t) = 1` for the segment. -/
theorem gOfH_Icc : gOfH (Icc (0 : ℝ) 1).faceDim (Icc (0 : ℝ) 1).simplicialHPolynomial = 1 := by
  rw [faceDim_Icc, simplicialHPolynomial_Icc]
  have h : (1 - X) * (X + 1 : ℤ[X]) = 1 - X ^ 2 := by ring
  simp [gOfH, h]

/-- On a point, one step of Stanley's recursion gives `1`. -/
lemma toricHPolynomialAux_one_singleton (x : ℝ) : toricHPolynomialAux 1 ({x} : Set ℝ) = 1 := by
  rw [toricHPolynomialAux, faceDim_singleton, finsum_eq_zero_of_forall_eq_zero]
  · simp
  · intro F
    have hp : ¬ (IsExposed ℝ {x} F ∧ F.Nonempty ∧ F ≠ {x}) := fun ⟨hF, hne, hFP⟩ ↦
      hFP ((exposed_singleton_iff x F).1 ⟨hF, hne⟩)
    have : IsEmpty (IsExposed ℝ {x} F ∧ F.Nonempty ∧ F ≠ {x}) := ⟨hp⟩
    exact finsum_of_isEmpty _

/-- Degenerate case: a point has toric `h = 1`. -/
theorem toricHPolynomial_singleton : ({5} : Set ℝ).toricHPolynomial = 1 := by
  rw [toricHPolynomial, faceDim_singleton]
  exact toricHPolynomialAux_one_singleton 5

/-- Agreement with (19) on the simplicial segment: toric `h([0,1]) = 1 + t`. -/
theorem toricHPolynomial_Icc : (Icc (0 : ℝ) 1).toricHPolynomial = X + 1 := by
  have hfaces : ∀ F : Set ℝ, (IsExposed ℝ (Icc (0 : ℝ) 1) F ∧ F.Nonempty ∧ F ≠ Icc 0 1) ↔
      F ∈ ({{0}, {1}} : Set (Set ℝ)) := fun F ↦ by
    rw [← and_assoc, exposed_Icc_iff]
    simp only [mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨h | h | h, hne⟩
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h hne
    · rintro (rfl | rfl)
      · refine ⟨Or.inl rfl, fun h ↦ ?_⟩
        have : (1 : ℝ) ∈ ({0} : Set ℝ) := by rw [h]; exact right_mem_Icc.2 zero_le_one
        simp at this
      · refine ⟨Or.inr (Or.inl rfl), fun h ↦ ?_⟩
        have : (0 : ℝ) ∈ ({1} : Set ℝ) := by rw [h]; exact left_mem_Icc.2 zero_le_one
        simp at this
  rw [toricHPolynomial, faceDim_Icc, toricHPolynomialAux, faceDim_Icc]
  simp only [hfaces]
  rw [finsum_mem_pair (by simp : ({0} : Set ℝ) ≠ {1}), faceDim_singleton, faceDim_singleton,
    toricHPolynomialAux_one_singleton, toricHPolynomialAux_one_singleton, gOfH_zero_one]
  show (X - 1) ^ 1 + (1 * (X - 1) ^ 0 + 1 * (X - 1) ^ 0) = (X + 1 : ℤ[X])
  ring

section Box

/-- The side `{0}`, `[0,1]` or `{1}` of a sub-box, by the sign `-1`, `0` or `1`. -/
def side : SignType → Set ℝ
  | .zero => Icc 0 1
  | .neg => {0}
  | .pos => {1}

/-- Every side lies in `[0,1]`. -/
lemma side_subset (s : SignType) : side s ⊆ Icc 0 1 := by
  cases s <;> simp [side]

/-- A fixed side is a single point. -/
lemma eq_of_mem_side {s : SignType} (hs : s ≠ 0) {x y : ℝ} (hx : x ∈ side s) (hy : y ∈ side s) :
    x = y := by
  cases s
  · exact absurd rfl hs
  · simp_all [side]
  · simp_all [side]

/-- Every side is nonempty. -/
lemma side_nonempty (s : SignType) : (side s).Nonempty := by
  cases s
  · exact ⟨0, by simp [side]⟩
  · exact ⟨0, by simp [side]⟩
  · exact ⟨1, by simp [side]⟩

/-- The side determines the sign. -/
lemma side_injective : Function.Injective side := by
  intro s t h
  cases s <;> cases t <;> simp_all [side, Set.ext_iff]
  all_goals
    have h0 := h 0
    have h1 := h 1
    first | (norm_num at h0; done) | norm_num at h1

variable {n : ℕ}

/-- The sub-box of `[0,1]^n` with sides given by a sign pattern. -/
def box (τ : Fin n → SignType) : Set (Fin n → ℝ) := Set.univ.pi fun i ↦ side (τ i)

/-- Every sub-box is nonempty. -/
lemma box_nonempty (τ : Fin n → SignType) : (box τ).Nonempty :=
  univ_pi_nonempty_iff.2 fun _ ↦ side_nonempty _

/-- The sub-box determines its sign pattern. -/
lemma box_injective : Function.Injective (box (n := n)) := by
  intro τ τ' h
  funext i
  apply side_injective
  rw [← eval_image_univ_pi (box_nonempty τ), ← eval_image_univ_pi (box_nonempty τ')]
  exact congrArg _ h

/-- Refine a sign pattern by the signs of the coefficients `c` on its free coordinates. -/
noncomputable def refineSigns (τ : Fin n → SignType) (c : Fin n → ℝ) : Fin n → SignType :=
  fun i ↦ if τ i = 0 then SignType.sign (c i) else τ i

/-- Changing the `i`-th coordinate to `a` changes `Σ c_j x_j` by `c_i (a - x_i)`. -/
lemma sum_update (c x : Fin n → ℝ) (i : Fin n) (a : ℝ) :
    ∑ j, c j * Function.update x i a j = ∑ j, c j * x j + c i * (a - x i) := by
  have : ∑ j, c j * Function.update x i a j - ∑ j, c j * x j = c i * (a - x i) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · simp [mul_sub]
    · intro j _ hj; simp [Function.update_of_ne hj]
    · simp
  linarith

/-- A free or fixed coordinate may be moved within its side. -/
lemma update_mem_box {τ : Fin n → SignType} {x : Fin n → ℝ} (hx : x ∈ box τ) {i : Fin n}
    {a : ℝ} (ha : a ∈ side (τ i)) : Function.update x i a ∈ box τ := by
  intro j _
  by_cases hj : j = i
  · subst hj; simpa using ha
  · rw [Function.update_of_ne hj]; exact hx j trivial

/-- The maximisers of `x ↦ Σ c_i x_i` on a sub-box form the refined sub-box. -/
lemma argmax_box (τ : Fin n → SignType) (c : Fin n → ℝ) :
    {x ∈ box τ | ∀ y ∈ box τ, ∑ i, c i * y i ≤ ∑ i, c i * x i} = box (refineSigns τ c) := by
  ext x
  constructor
  · rintro ⟨hx, hmax⟩ i -
    simp only [refineSigns]
    split_ifs with h0
    · have hxi : x i ∈ Icc (0 : ℝ) 1 := by simpa [h0, side] using hx i trivial
      rcases lt_trichotomy (c i) 0 with hc | hc | hc
      · have := hmax _ (update_mem_box hx (i := i) (a := 0) (by simp [h0, side]))
        rw [sum_update] at this
        rw [sign_neg hc]; simp only [side, mem_singleton_iff]; nlinarith [hxi.1]
      · rw [hc, sign_zero]; exact hxi
      · have := hmax _ (update_mem_box hx (i := i) (a := 1) (by simp [h0, side]))
        rw [sum_update] at this
        rw [sign_pos hc]; simp only [side, mem_singleton_iff]; nlinarith [hxi.2]
    · exact hx i trivial
  · intro hx
    have hxτ : x ∈ box τ := fun i _ ↦ by
      have := hx i trivial
      simp only [refineSigns] at this
      split_ifs at this with h0
      · show x i ∈ side (τ i); rw [h0]; exact side_subset _ this
      · exact this
    refine ⟨hxτ, fun y hy ↦ Finset.sum_le_sum fun i _ ↦ ?_⟩
    have hxi := hx i trivial
    simp only [refineSigns] at hxi
    split_ifs at hxi with h0
    · have hyi : y i ∈ Icc (0 : ℝ) 1 := by simpa [h0, side] using hy i trivial
      rcases lt_trichotomy (c i) 0 with hc | hc | hc
      · rw [sign_neg hc] at hxi; simp only [side, mem_singleton_iff] at hxi
        rw [hxi]; nlinarith [hyi.1]
      · rw [hc]; simp
      · rw [sign_pos hc] at hxi; simp only [side, mem_singleton_iff] at hxi
        rw [hxi]; nlinarith [hyi.2]
    · rw [eq_of_mem_side h0 (hy i trivial) hxi]

/-- A linear functional on `ℝ^n` is `x ↦ Σ l(e_i) x_i`. -/
lemma apply_eq_sum (l : (Fin n → ℝ) →L[ℝ] ℝ) (x : Fin n → ℝ) :
    l x = ∑ i, l (Pi.single i 1) * x i := by
  conv_lhs => rw [pi_eq_sum_univ x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm]
  congr 2
  funext j
  simp [Pi.single_apply, eq_comm]

/-- The `i`-th standard basis vector, in the form of `pi_eq_sum_univ`. -/
lemma indicator_eq_single (i : Fin n) : (fun j ↦ if i = j then (1 : ℝ) else 0) = Pi.single i 1 := by
  funext j
  simp [Pi.single_apply, eq_comm]

/-- The sign of a sign, cast to `ℝ`, is itself. -/
lemma sign_coe_signType (s : SignType) : SignType.sign (s : ℝ) = s := by
  cases s <;> simp

/-- The nonempty exposed faces of a sub-box are the sub-boxes refining it. -/
lemma exposed_box_iff (τ : Fin n → SignType) (F : Set (Fin n → ℝ)) :
    IsExposed ℝ (box τ) F ∧ F.Nonempty ↔ ∃ τ', (∀ i, τ i ≠ 0 → τ' i = τ i) ∧ F = box τ' := by
  constructor
  · rintro ⟨hF, hne⟩
    obtain ⟨l, rfl⟩ := hF hne
    obtain ⟨c, hc⟩ : ∃ c : Fin n → ℝ, ∀ x, l x = ∑ i, c i * x i := ⟨_, apply_eq_sum l⟩
    refine ⟨refineSigns τ c, fun i hi ↦ by simp [refineSigns, hi], ?_⟩
    rw [← argmax_box]
    simp_rw [hc]
  · rintro ⟨τ', hτ', rfl⟩
    let L : (Fin n → ℝ) →L[ℝ] ℝ := ∑ i, ((τ' i : SignType) : ℝ) • ContinuousLinearMap.proj i
    have hL : ∀ x, L x = ∑ i, ((τ' i : SignType) : ℝ) * x i := fun x ↦ by
      rw [sum_apply]; rfl
    have hr : refineSigns τ (fun i ↦ ((τ' i : SignType) : ℝ)) = τ' := funext fun i ↦ by
      unfold refineSigns
      split_ifs with h
      · exact sign_coe_signType _
      · exact (hτ' i h).symm
    refine ⟨fun _ ↦ ⟨L, ?_⟩, box_nonempty _⟩
    simp_rw [hL]
    rw [argmax_box, hr]

/-- A sub-box has dimension the number of its free coordinates. -/
lemma faceDim_box (τ : Fin n → SignType) :
    (box τ).faceDim = (Finset.univ.filter fun i ↦ τ i = 0).card := by
  have h : vectorSpan ℝ (box τ) =
      Submodule.span ℝ (range fun i : {i // τ i = 0} ↦ (Pi.single (i : Fin n) 1 : Fin n → ℝ)) := by
    apply le_antisymm
    · rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      show x - y ∈ _
      rw [pi_eq_sum_univ (x - y)]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [indicator_eq_single]
      by_cases hi : τ i = 0
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
      · rw [Pi.sub_apply, eq_of_mem_side hi (hx i trivial) (hy i trivial), sub_self, zero_smul]
        exact zero_mem _
    · rw [Submodule.span_le]
      rintro _ ⟨⟨i, hi⟩, rfl⟩
      obtain ⟨p, hp⟩ := box_nonempty τ
      have h1 := update_mem_box hp (i := i) (a := 1) (by simp [hi, side])
      have h0 := update_mem_box hp (i := i) (a := 0) (by simp [hi, side])
      have he : (Pi.single i 1 : Fin n → ℝ) = Function.update p i 1 -ᵥ Function.update p i 0 := by
        funext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
      show Pi.single i 1 ∈ (vectorSpan ℝ (box τ) : Set (Fin n → ℝ))
      rw [he]
      exact vsub_mem_vectorSpan ℝ h1 h0
  have hli :
      LinearIndependent ℝ fun i : {i // τ i = 0} ↦ (Pi.single (i : Fin n) 1 : Fin n → ℝ) := by
    convert (Pi.basisFun ℝ (Fin n)).linearIndependent.comp _ Subtype.val_injective using 1
    funext i
    simp
  rw [faceDim, h, finrank_span_eq_card hli, Fintype.card_subtype]

/-- The number of free coordinates of a sign pattern. -/
def freeCount (τ : Fin n → SignType) : ℕ := (Finset.univ.filter fun i ↦ τ i = 0).card

/-- The sign patterns refining `τ`: the nonempty faces of `box τ`. -/
def refinements (τ : Fin n → SignType) : Finset (Fin n → SignType) :=
  Finset.univ.filter fun τ' ↦ ∀ i, τ i ≠ 0 → τ' i = τ i

/-- `faceDim_box` in terms of `freeCount`. -/
lemma faceDim_box_eq_freeCount (τ : Fin n → SignType) : (box τ).faceDim = freeCount τ :=
  faceDim_box τ

/-- A refinement has fewer free coordinates. -/
lemma filter_subset_of_mem_refinements {τ τ' : Fin n → SignType} (h : τ' ∈ refinements τ) :
    (Finset.univ.filter fun i ↦ τ' i = 0) ⊆ Finset.univ.filter fun i ↦ τ i = 0 := by
  intro i
  simp only [refinements, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
  intro hi
  by_contra h0
  exact h0 (h i h0 ▸ hi)

/-- A proper refinement has strictly fewer free coordinates. -/
lemma freeCount_lt_of_mem_refinements {τ τ' : Fin n → SignType} (h : τ' ∈ refinements τ)
    (hne : τ' ≠ τ) : freeCount τ' < freeCount τ := by
  refine Finset.card_lt_card ⟨filter_subset_of_mem_refinements h, fun hsub ↦ hne ?_⟩
  funext i
  simp only [refinements, Finset.mem_filter, Finset.mem_univ, true_and] at h
  by_cases hi : τ i = 0
  · rw [hi]
    simpa using hsub (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)
  · exact h i hi

/-- There are `2^(k - |A|)` refinements of `τ` whose free coordinates are `A`. -/
lemma card_fiber (τ : Fin n → SignType) (A : Finset (Fin n))
    (hA : A ⊆ Finset.univ.filter fun i ↦ τ i = 0) :
    ((refinements τ).filter fun τ' ↦ (Finset.univ.filter fun i ↦ τ' i = 0) = A).card =
      2 ^ (freeCount τ - A.card) := by
  classical
  let t : Fin n → Finset SignType := fun i ↦
    if τ i ≠ 0 then {τ i} else if i ∈ A then {0} else {-1, 1}
  have hAτ : ∀ i ∈ A, τ i = 0 := fun i hi ↦ by simpa using hA hi
  have h : ((refinements τ).filter fun τ' ↦ (Finset.univ.filter fun i ↦ τ' i = 0) = A) =
      Fintype.piFinset t := by
    ext τ'
    simp only [refinements, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
      Finset.ext_iff]
    constructor
    · rintro ⟨h1, h2⟩ i
      simp only [t]
      split_ifs with hi hiA
      · simpa using h1 i hi
      · simpa using (h2 i).2 hiA
      · have : τ' i ≠ 0 := fun h0 ↦ hiA ((h2 i).1 h0)
        generalize τ' i = s at this; cases s <;> simp_all
    · intro h
      have key : ∀ i, τ i = 0 → (τ' i = 0 ↔ i ∈ A) := fun i hi ↦ by
        have := h i
        simp only [t, hi, ne_eq, not_true_eq_false, if_false] at this
        split_ifs at this with hiA
        · simpa [hiA] using this
        · simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h' | h' <;> simp [h', hiA]
      refine ⟨fun i hi ↦ by simpa [t, hi] using h i, fun i ↦ ?_⟩
      by_cases hi : τ i = 0
      · exact key i hi
      · have h' : τ' i = τ i := by simpa [t, hi] using h i
        rw [h']
        exact ⟨fun h0 ↦ absurd h0 hi, fun hiA ↦ absurd (hAτ i hiA) hi⟩
  have hcard : ∀ i, (t i).card =
      if i ∈ (Finset.univ.filter fun i ↦ τ i = 0) \ A then 2 else 1 := fun i ↦ by
    simp only [t, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hi : τ i = 0 <;> by_cases hiA : i ∈ A <;> simp [hi, hiA]
  rw [h, Fintype.card_piFinset]
  simp_rw [hcard]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, Finset.card_sdiff_of_subset hA]
  rfl

/-- Summing a function of the number of free coordinates over the refinements of `τ`. -/
lemma sum_refinements {M : Type*} [AddCommMonoid M] (τ : Fin n → SignType) (G : ℕ → M) :
    ∑ τ' ∈ refinements τ, G (freeCount τ') =
      ∑ j ∈ Finset.range (freeCount τ + 1),
        (freeCount τ).choose j • 2 ^ (freeCount τ - j) • G j := by
  classical
  set S := Finset.univ.filter fun i ↦ τ i = 0
  have hmaps : ∀ τ' ∈ refinements τ, (Finset.univ.filter fun i ↦ τ' i = 0) ∈ S.powerset :=
    fun τ' h ↦ Finset.mem_powerset.2 (filter_subset_of_mem_refinements h)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have : ∀ A ∈ S.powerset, ∑ τ' ∈ (refinements τ).filter
      (fun τ' ↦ (Finset.univ.filter fun i ↦ τ' i = 0) = A), G (freeCount τ') =
      2 ^ (freeCount τ - A.card) • G A.card := fun A hA ↦ by
    rw [Finset.sum_congr rfl fun τ' hτ' ↦ by rw [freeCount, (Finset.mem_filter.1 hτ').2],
      Finset.sum_const, card_fiber τ A (Finset.mem_powerset.1 hA)]
  rw [Finset.sum_congr rfl this]
  exact Finset.sum_powerset_apply_card (fun m ↦ 2 ^ (freeCount τ - m) • G m)

/-- `g(t) = 1` for `h = 1 + t` in dimension `1`. -/
lemma gOfH_one_segment : gOfH 1 (X + 1) = 1 := by
  have h : (1 - X) * (X + 1 : ℤ[X]) = 1 - X ^ 2 := by ring
  simp [gOfH, h]

/-- The toric h-polynomials of the `k`-cube for `k ≤ 3`. -/
noncomputable def cubeH : ℕ → ℤ[X]
  | 0 => 1
  | 1 => X + 1
  | 2 => 1 + 2 * X + X ^ 2
  | _ => 1 + 5 * X + 5 * X ^ 2 + X ^ 3

/-- The values `cubeH k` satisfy Stanley's recursion on the `k`-cube, whose `j`-faces
number `C(k,j) 2^(k-j)`. -/
lemma cubeH_rec {k : ℕ} (hk : k ≤ 3) : (X - 1) ^ k + ∑ j ∈ Finset.range k,
    k.choose j • 2 ^ (k - j) • (gOfH j (cubeH j) * (X - 1) ^ (k - 1 - j)) = cubeH k := by
  interval_cases k
  · simp [cubeH]
  · simp [cubeH, gOfH_zero_one]; ring
  · simp [Finset.sum_range_succ, cubeH, gOfH_zero_one, gOfH_one_segment]; ring
  · simp [Finset.sum_range_succ, cubeH, gOfH_zero_one, gOfH_one_segment, gOfH_square]; ring

/-- Stanley's recursion on the sub-boxes with at most three free coordinates. -/
lemma toricHPolynomialAux_box (m : ℕ) (τ : Fin n → SignType) (hk : freeCount τ ≤ 3)
    (hm : freeCount τ + 1 ≤ m) : toricHPolynomialAux m (box τ) = cubeH (freeCount τ) := by
  induction m generalizing τ with
  | zero => omega
  | succ m ih =>
    classical
    have hfaces : ∀ F : Set (Fin n → ℝ), (IsExposed ℝ (box τ) F ∧ F.Nonempty ∧ F ≠ box τ) ↔
        F ∈ box '' (((refinements τ).erase τ : Finset _) : Set (Fin n → SignType)) := fun F ↦ by
      rw [← and_assoc, exposed_box_iff]
      simp only [mem_image, Finset.coe_erase, mem_sdiff, Finset.mem_coe, mem_singleton_iff,
        refinements, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨τ', h, rfl⟩, hne⟩
        exact ⟨τ', ⟨h, fun he ↦ hne (he ▸ rfl)⟩, rfl⟩
      · rintro ⟨τ', ⟨h, hne⟩, rfl⟩
        exact ⟨⟨τ', h, rfl⟩, fun he ↦ hne (box_injective he)⟩
    rw [toricHPolynomialAux, faceDim_box_eq_freeCount]
    simp only [hfaces]
    rw [finsum_mem_image box_injective.injOn, finsum_mem_coe_finset]
    have hτ : τ ∈ refinements τ := by simp [refinements]
    have hsum : ∑ τ' ∈ (refinements τ).erase τ, gOfH (box τ').faceDim
        (toricHPolynomialAux m (box τ')) * (X - 1) ^ (freeCount τ - 1 - (box τ').faceDim) =
        ∑ τ' ∈ (refinements τ).erase τ,
          (fun j ↦ gOfH j (cubeH j) * (X - 1) ^ (freeCount τ - 1 - j)) (freeCount τ') := by
      refine Finset.sum_congr rfl fun τ' hτ' ↦ ?_
      obtain ⟨hne, hτ'⟩ := Finset.mem_erase.1 hτ'
      have hlt := freeCount_lt_of_mem_refinements hτ' hne
      rw [faceDim_box_eq_freeCount, ih τ' (by omega) (by omega)]
    rw [hsum, Finset.sum_erase_eq_sub hτ,
      sum_refinements τ fun j ↦ gOfH j (cubeH j) * (X - 1) ^ (freeCount τ - 1 - j),
      Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero, one_smul, one_smul,
      add_sub_cancel_right]
    exact cubeH_rec hk

/-- The cube `[0,1]^3` is the sub-box with no fixed coordinate. -/
lemma cube_eq_box : cube = box (0 : Fin 3 → SignType) := rfl

/-- The toric h-polynomial of the cube `[0,1]^3` is `1 + 5t + 5t² + t³`. Its six square
faces are not simplices and enter with `g(square) = 1 + t`; eq. (19) on the same face numbers
`(8, 12, 6)` gives `1 - t + 5t² + t³`. -/
theorem toricHPolynomial_cube : cube.toricHPolynomial = 1 + 5 * X + 5 * X ^ 2 + X ^ 3 := by
  have hfree : freeCount (0 : Fin 3 → SignType) = 3 := by decide
  rw [toricHPolynomial, cube_eq_box, faceDim_box_eq_freeCount, hfree,
    toricHPolynomialAux_box 4 0 (by rw [hfree]) (by rw [hfree]), hfree]
  rfl

/-- The extreme points of a side are among `0` and `1`. -/
lemma extremePoints_side_subset (s : SignType) : (side s).extremePoints ℝ ⊆ {0, 1} := by
  cases s
  · simp [side, extremePoints_Icc zero_le_one]
  · simp [side, extremePoints_singleton]
  · simp [side, extremePoints_singleton]

/-- A sub-box with one free coordinate `i` has at most two extreme points. -/
lemma extremePoints_box_subset {τ : Fin n → SignType} {i : Fin n} (hi : ∀ k, k ≠ i → τ k ≠ 0)
    {p : Fin n → ℝ} (hp : p ∈ box τ) :
    (box τ).extremePoints ℝ ⊆ {Function.update p i 0, Function.update p i 1} := by
  intro x hx
  have hxb := hx.1
  rw [box, extremePoints_pi] at hx
  have hxi : x i = 0 ∨ x i = 1 := by simpa using extremePoints_side_subset _ (hx i trivial)
  have hxp : x = Function.update p i (x i) := by
    funext k
    by_cases hk : k = i
    · subst hk; simp
    · rw [Function.update_of_ne hk]
      exact eq_of_mem_side (hi k hk) (hxb k trivial) (hp k trivial)
  rcases hxi with h | h <;> rw [hxp, h] <;> simp

/-- At most two points are affinely independent. -/
lemma affineIndependent_of_subset_pair {E : Type*} [AddCommGroup E] [Module ℝ E] {s : Set E}
    {a b : E} (h : s ⊆ {a, b}) : AffineIndependent ℝ ((↑) : s → E) := by
  by_cases hab : a = b
  · subst hab
    have : Subsingleton s := ((subsingleton_singleton (a := a)).anti (by simpa using h)).coe_sort
    exact affineIndependent_of_subsingleton ℝ _
  · refine (affineIndependent_of_ne ℝ hab).range.mono ?_
    rwa [Matrix.range_cons_cons_empty]

/-- The square `[0,1]^2`. -/
def square : Set (Fin 2 → ℝ) := Set.univ.pi fun _ ↦ Icc 0 1

/-- The square is the convex hull of its four corners. -/
lemma square_eq_convexHull : ∃ s : Finset (Fin 2 → ℝ), square = convexHull ℝ (s : Set _) := by
  have hext : square.extremePoints ℝ = Set.univ.pi fun _ ↦ ({0, 1} : Set ℝ) := by
    rw [square, extremePoints_pi]
    simp [extremePoints_Icc zero_le_one]
  have hfin : (square.extremePoints ℝ).Finite := by
    rw [hext]; exact Set.Finite.pi fun _ ↦ toFinite _
  refine ⟨hfin.toFinset, ?_⟩
  rw [Set.Finite.coe_toFinset, ← (hfin.isClosed_convexHull (𝕜 := ℝ)).closure_eq]
  exact (closure_convexHull_extremePoints (isCompact_univ_pi fun _ ↦ isCompact_Icc)
    (convex_pi fun _ _ ↦ convex_Icc 0 1)).symm

/-- The square `[0,1]^2` is simplicial (its proper faces are corners and edges), although
it is not a simplex. This separates ⸢simplicial⸣ from ⸢simplex⸣. -/
theorem isSimplicialPolytope_square :
    (Set.univ.pi fun _ : Fin 2 ↦ Icc (0 : ℝ) 1).IsSimplicialPolytope := by
  refine ⟨square_eq_convexHull, fun F hF hne hFP ↦ ?_⟩
  have hsq : (Set.univ.pi fun _ : Fin 2 ↦ Icc (0 : ℝ) 1) = box (0 : Fin 2 → SignType) := rfl
  rw [hsq] at hF hFP
  obtain ⟨τ, -, rfl⟩ := (exposed_box_iff 0 F).1 ⟨hF, hne⟩
  obtain ⟨j, hj⟩ : ∃ j, τ j ≠ 0 := by
    by_contra h
    push Not at h
    exact hFP (congrArg box (funext h))
  obtain ⟨p, hp⟩ := box_nonempty τ
  have hi : ∀ k, k ≠ j + 1 → τ k ≠ 0 := fun k hk ↦ by
    fin_cases j <;> fin_cases k <;> simp_all
  exact affineIndependent_of_subset_pair (extremePoints_box_subset hi hp)

end Box

/-- A rational, non-lattice segment `[0, 1/2] ⊆ ℝ^1` is a rational polytope. -/
theorem isRationalPolytope_half :
    (convexHull ℝ {(0 : Fin 1 → ℝ), fun _ ↦ 1 / 2}).IsRationalPolytope := by
  refine ⟨{0, fun _ ↦ 1 / 2}, ?_⟩
  rw [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton]
  congr 3 <;> funext i <;> simp

/-- Degenerate case: the empty set is a rational polytope. -/
theorem isRationalPolytope_empty : (∅ : Set (Fin 2 → ℝ)).IsRationalPolytope := ⟨∅, by simp⟩

/-- `(2, 2) ∈ C([0,1])`: the cone is dilated (`2 ∈ 2·[0,1]`). -/
theorem mem_latticeCone_two_two :
    ((fun _ ↦ 2, 2) : (Fin 1 → ℤ) × ℕ) ∈ latticeCone (Icc (0 : Fin 1 → ℝ) 1) (convex_Icc 0 1) := by
  refine Or.inr ⟨fun _ ↦ 1, ⟨fun _ ↦ zero_le_one, fun _ ↦ le_rfl⟩, ?_⟩
  funext i
  norm_num

/-- `(2, 1) ∉ C([0,1])`: `2 ∉ [0,1]`. -/
theorem not_mem_latticeCone_two_one :
    ((fun _ ↦ 2, 1) : (Fin 1 → ℤ) × ℕ) ∉ latticeCone (Icc (0 : Fin 1 → ℝ) 1) (convex_Icc 0 1) := by
  rintro (h | ⟨x, hx, hxe⟩)
  · simp at h
  · have h1 := congrFun hxe 0
    have h2 : x 0 ≤ 1 := hx.2 0
    simp at h1
    linarith

/-- The lattice point `(1, 1)` of the cone over `[0,1]`. -/
def vertexOne : latticeCone (Icc (0 : Fin 1 → ℝ) 1) (convex_Icc 0 1) :=
  ⟨(fun _ ↦ 1, 1), Or.inr ⟨fun _ ↦ 1, ⟨fun _ ↦ zero_le_one, fun _ ↦ le_rfl⟩, by funext i; simp⟩⟩

/-- `χ^{(1,1)}` has degree `1`. -/
theorem single_mem_polytopeGrading_one : AddMonoidAlgebra.single vertexOne (1 : ℚ) ∈
    polytopeGrading ℚ (Icc (0 : Fin 1 → ℝ) 1) (convex_Icc 0 1) 1 :=
  AddMonoidAlgebra.single_mem_gradeBy _ _ _

/-- `χ^{(1,1)}` does not have degree `0`. -/
theorem single_not_mem_polytopeGrading_zero : AddMonoidAlgebra.single vertexOne (1 : ℚ) ∉
    polytopeGrading ℚ (Icc (0 : Fin 1 → ℝ) 1) (convex_Icc 0 1) 0 := by
  rw [AddMonoidAlgebra.mem_gradeBy_iff]
  intro h
  have := h (by simp : vertexOne ∈ ((AddMonoidAlgebra.single vertexOne (1 : ℚ)).coeff.support :
    Set _))
  simp [vertexOne] at this

/-- Degenerate case: the variety with empty moment polytope is empty. -/
theorem isEmpty_toricVarietyOfMomentPolytope_empty (k : Type) [Field k] :
    IsEmpty (ComplementaryLemmas.toricVarietyOfMomentPolytope k (∅ : Set (Fin 2 → ℝ))
      isRationalPolytope_empty) := by
  refine ⟨fun x ↦ ?_⟩
  let y : ProjectiveSpectrum (polytopeGrading k (∅ : Set (Fin 2 → ℝ)) convex_empty) := x
  apply y.not_irrelevant_le
  intro a ha
  have ha0 : a ∈ polytopeGrading k (∅ : Set (Fin 2 → ℝ)) convex_empty 0 := by
    rw [AddMonoidAlgebra.mem_gradeBy_iff]
    intro m _
    rcases m.2 with h | ⟨x, hx, _⟩
    · simp [h]
    · simp at hx
  have : a = 0 := by
    rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
      DirectSum.decompose_of_mem_same _ ha0] at ha
    exact ha
  rw [this]
  exact zero_mem _

/-- The point `{0} ⊆ ℝ^1` is a rational polytope. -/
theorem isRationalPolytope_zero : ({0} : Set (Fin 1 → ℝ)).IsRationalPolytope :=
  ⟨{0}, by simp; rfl⟩

/-- Non-degenerate case: the variety whose moment polytope is a point is nonempty. The ring
`k[C({0})] = k[t]` is a domain, and its zero ideal is a relevant homogeneous prime, since
`t = χ^{(0,1)}` has degree `1`. -/
theorem nonempty_toricVarietyOfMomentPolytope_zero (k : Type) [Field k] :
    Nonempty (ComplementaryLemmas.toricVarietyOfMomentPolytope k ({0} : Set (Fin 1 → ℝ))
      isRationalPolytope_zero) := by
  let C := latticeCone ({0} : Set (Fin 1 → ℝ)) (convex_singleton 0)
  have : UniqueSums C :=
    UniqueSums.of_injective_addHom C.subtype.toAddHom Subtype.val_injective inferInstance
  let 𝒜 := polytopeGrading k ({0} : Set (Fin 1 → ℝ)) (convex_singleton 0)
  let e : C := ⟨(0, 1), Or.inr (by simp; rfl)⟩
  have hI : (⊥ : HomogeneousIdeal 𝒜).toIdeal.IsPrime := by
    simpa using Ideal.isPrime_bot
  let y : ProjectiveSpectrum 𝒜 := ⟨⊥, hI, fun hle ↦ ?_⟩
  · exact ⟨y⟩
  · have hs : AddMonoidAlgebra.single e (1 : k) ∈ 𝒜 1 := AddMonoidAlgebra.single_mem_gradeBy _ _ _
    have hmem : AddMonoidAlgebra.single e (1 : k) ∈ HomogeneousIdeal.irrelevant 𝒜 := by
      rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
        DirectSum.decompose_of_mem_ne 𝒜 hs one_ne_zero]
    have h0 : AddMonoidAlgebra.single e (1 : k) ∈ (⊥ : Ideal _) :=
      HomogeneousIdeal.toIdeal_bot (𝒜 := 𝒜) ▸ hle hmem
    rw [Ideal.mem_bot, AddMonoidAlgebra.single_eq_zero] at h0
    exact one_ne_zero h0

/-- The lattice point `(1, 1)` lies in the polar dual `[-1, 1]^2` of the square `conv(±e_1, ±e_2)`,
though not in the square. Catches the cone over `P` in place of the one over its dual. -/
theorem mem_polarLatticeCone_square : ((fun _ ↦ 1, 1) : (Fin 2 → ℤ) × ℕ) ∈
    ComplementaryLemmas.polarLatticeCone (convexHull ℝ (Set.range (fun i ↦ Pi.single i (1 : ℝ)) ∪
      Set.range fun i ↦ -Pi.single i (1 : ℝ) : Set (Fin 2 → ℝ))) :=
  (ComplementaryLemmas.Toric.forall_mem_crossPolytope_iff _ _).2 (by simp)

/-- Test (Example 4.1.4): the toric variety of the square `conv(±e_1, ±e_2)` is `ℙ¹ × ℙ¹`, that of
the octahedron `conv(±e_1, ±e_2, ±e_3)` is `(ℙ¹)³`, and so on in every dimension. -/
theorem exists_isLimit_toricVarietyOfPolytope (k : Type) [Field k] (d : ℕ) :
    ∃ (s : toricVarietyOfPolytope k (convexHull ℝ (Set.range (fun i ↦ Pi.single i (1 : ℝ)) ∪
        Set.range fun i ↦ -Pi.single i (1 : ℝ) : Set (Fin d → ℝ))) ⟶ AlgebraicGeometry.Spec (.of k))
      (π : Fin d → (CategoryTheory.Over.mk s ⟶ AlgebraicGeometry.projectiveLine k)),
      Nonempty (CategoryTheory.Limits.IsLimit (CategoryTheory.Limits.Fan.mk _ π)) :=
  ComplementaryLemmas.Toric.exists_isLimit_toricVarietyOfPolytope k d

/-- If `0` lies inside `P`, the lattice points are those of the cone over the polar dual of `P`. -/
theorem latticeCone_polar {d : ℕ} {P : Set (Fin d → ℝ)} (hP : 0 ∈ interior P)
    (h : Convex ℝ {u : Fin d → ℝ | ∀ v ∈ P, -1 ≤ ∑ i, u i * v i}) :
    latticeCone _ h = ComplementaryLemmas.polarLatticeCone P := by
  refine AddSubmonoid.ext fun ⟨m, n⟩ ↦ ⟨?_, fun hmn ↦ ?_⟩
  · rintro (hp | ⟨u, hu, hm⟩) v hv
    · obtain ⟨rfl, rfl⟩ := Prod.mk_eq_zero.1 hp
      simp
    · have h := mul_le_mul_of_nonneg_left (hu v hv) n.cast_nonneg
      rw [Finset.mul_sum] at h
      refine (neg_eq_neg_one_mul (n : ℝ) ▸ mul_comm (n : ℝ) (-1) ▸ h).trans_eq
        (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [← congrFun hm i, ← mul_assoc]
      rfl
  · rcases n.eq_zero_or_pos with rfl | hn
    · left
      have ht : Filter.Tendsto (fun t : ℝ ↦ t • fun i ↦ (m i : ℝ)) (nhdsWithin 0 (Iio 0))
          (nhds 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' ?_ _ _ (zero_smul _ _))
        fun_prop
      obtain ⟨t, htP, ht⟩ := ((ht.eventually (mem_interior_iff_mem_nhds.1 hP)).and
        self_mem_nhdsWithin).exists
      have h := hmn _ htP
      simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum, CharP.cast_eq_zero,
        neg_zero] at h
      have h := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg (m i : ℝ)).1
        (le_antisymm (nonpos_of_mul_nonneg_right h ht) (Finset.sum_nonneg fun i _ ↦
          mul_self_nonneg (m i : ℝ)))
      exact Prod.ext (funext fun i ↦ by simpa using h i (Finset.mem_univ i)) rfl
    · refine Or.inr ⟨(n : ℝ)⁻¹ • fun i ↦ (m i : ℝ), fun v hv ↦ ?_,
        smul_inv_smul₀ (Nat.cast_ne_zero.2 hn.ne') _⟩
      have h := hmn v hv
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
      rw [← div_eq_inv_mul, le_div_iff₀ (Nat.cast_pos.2 hn), neg_one_mul]
      exact h

/-- Agreement: passing to the polar dual exchanges the toric variety of `P`, whose fan is made of
the cones over the faces of `P`, and the one with moment polytope `P`. -/
theorem toricVarietyOfPolytope_eq {k : Type} [Field k] {d : ℕ} {P : Set (Fin d → ℝ)}
    (hP : 0 ∈ interior P)
    (h : IsRationalPolytope {u : Fin d → ℝ | ∀ v ∈ P, -1 ≤ ∑ i, u i * v i}) :
    toricVarietyOfPolytope k P = ComplementaryLemmas.toricVarietyOfMomentPolytope k _ h :=
  congrArg (fun S : AddSubmonoid ((Fin d → ℤ) × ℕ) ↦ AlgebraicGeometry.Proj
    (AddMonoidAlgebra.gradeBy k ((AddMonoidHom.snd (Fin d → ℤ) ℕ).comp S.subtype)))
      (latticeCone_polar hP _).symm

/-- The moment map sends the fixed point `e_i` to its weight `w_i`. -/
theorem momentMap_single {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ} (w : ι → Fin d → ℤ)
    (i : ι) : LinearTorusAction.momentMap w (Pi.single i 1) = fun j ↦ (w i j : ℝ) := by
  have h1 : ∀ j, ‖(Pi.single i (1 : ℂ) : ι → ℂ) j‖ ^ 2 = if j = i then 1 else 0 := fun j ↦ by
    rw [Pi.single_apply]
    split_ifs <;> simp
  simp [LinearTorusAction.momentMap, h1]

/-- The moment map is invariant under `ℂ^*`, so it descends to `ℙ(ℂ^ι)`. -/
theorem momentMap_smul {ι : Type*} [Fintype ι] {d : ℕ} (w : ι → Fin d → ℤ) (c : ℂ) (hc : c ≠ 0)
    (z : ι → ℂ) : LinearTorusAction.momentMap w (c • z) = LinearTorusAction.momentMap w z := by
  have hc2 : ‖c‖ ^ 2 ≠ 0 := by positivity
  have hn : ∀ x, ‖c * z x‖ ^ 2 = ‖c‖ ^ 2 * ‖z x‖ ^ 2 := fun x ↦ by simp [mul_pow]
  simp only [LinearTorusAction.momentMap, Pi.smul_apply, smul_eq_mul, hn, mul_smul]
  rw [← Finset.mul_sum, ← Finset.smul_sum, smul_smul]
  congr 1
  rw [mul_inv, mul_comm (‖c‖ ^ 2)⁻¹, mul_assoc, inv_mul_cancel₀ hc2, mul_one]

/-- Weights `0, 1` and `z = (1, 2)`: `μ(z) = (1·0 + 4·1)/5 = 4/5` (squared norms). -/
theorem momentMap_two_points :
    LinearTorusAction.momentMap ![![0], ![1]] ![1, 2] = ![4 / 5] := by
  ext j
  fin_cases j
  norm_num [LinearTorusAction.momentMap, Fin.sum_univ_two]

/-- The moment polytope of the two fixed points is the set of their weights, not the segment. -/
theorem momentPolytope_fixedPoints :
    LinearTorusAction.momentPolytope ![![0], ![1]] {Pi.single 0 1, Pi.single 1 1} =
      {![0], ![1]} := by
  rw [LinearTorusAction.momentPolytope, Set.image_pair, momentMap_single, momentMap_single]
  have h0 : (fun j ↦ ((![![0], ![1]] : Fin 2 → Fin 1 → ℤ) 0 j : ℝ)) = ![0] := by
    ext j; fin_cases j; simp
  have h1 : (fun j ↦ ((![![0], ![1]] : Fin 2 → Fin 1 → ℤ) 1 j : ℝ)) = ![1] := by
    ext j; fin_cases j; simp
  rw [h0, h1]

/-- The coordinate line `z₁ = 0` maps to the weight of `e₀`. -/
theorem momentPolytope_coordinateLine :
    LinearTorusAction.momentPolytope ![![0], ![1]] {z : Fin 2 → ℂ | z 1 = 0 ∧ z 0 ≠ 0} =
      {![0]} := by
  ext v
  simp only [LinearTorusAction.momentPolytope, mem_image, mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨z, ⟨hz1, -⟩, rfl⟩
    ext j
    fin_cases j
    simp [LinearTorusAction.momentMap, Fin.sum_univ_two, hz1]
  · rintro rfl
    refine ⟨Pi.single 0 1, ⟨by simp, by simp⟩, ?_⟩
    rw [momentMap_single]
    ext j; fin_cases j; simp

section Gauge

variable {k g : Type*} [CommRing k] [LieRing g] [LieAlgebra k g]

/-- The residue pairing: `m(A = a t^0)(x = b t^{-1}) = κ(a, b)`. -/
theorem gaugeMomentMap_residue (κ : LinearMap.BilinForm k g) (n : LieSubalgebra k g) (a : g)
    (b : n) : LieAlgebra.gaugeMomentMap κ n (HahnSeries.single 0 a) (HahnSeries.single (-1) b) =
      κ a b := by
  show ∑ᶠ m : ℤ, κ ((HahnSeries.single 0 a).coeff m) ((HahnSeries.single (-1) b).coeff (-1 - m)) =
    κ a b
  rw [finsum_eq_single _ 0]
  · simp
  · intro m hm
    simp [hm]

/-- No residue: `m(A = a t^0)(x = b t^0) = 0`. -/
theorem gaugeMomentMap_no_residue (κ : LinearMap.BilinForm k g) (n : LieSubalgebra k g) (a : g)
    (b : n) :
    LieAlgebra.gaugeMomentMap κ n (HahnSeries.single 0 a) (HahnSeries.single 0 b) = 0 := by
  show ∑ᶠ m : ℤ, κ ((HahnSeries.single 0 a).coeff m) ((HahnSeries.single 0 b).coeff (-1 - m)) = 0
  apply finsum_eq_zero_of_forall_eq_zero
  intro m
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · simp [HahnSeries.coeff_single, hm]

end Gauge

end PolytopeSanity
