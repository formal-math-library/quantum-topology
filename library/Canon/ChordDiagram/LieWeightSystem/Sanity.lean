/-
Tests for the weight system of a Lie algebra with a representation on several circles.
-/
import Canon.ChordDiagram.LieWeightSystem
import Canon.Lemmas.Lie.NormalisedCasimir
import Canon.LieSuper.ChordWeightSystem.Sanity
import Canon.LieSuper.WeightSystem.Sanity
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Tests for `Canon.ChordDiagram.LieWeightSystem`

The value at the diagram of any Gauss code is its state sum.  A diagram without chords has the
value `(dim V) ^ m`, a single chord on one circle the trace of the Casimir operator, the crossing
and the nested pairs of chords the sums of `tr(g_i g_j g_i g_j)` and `tr(g_i g_i g_j g_j)`.

For the two-by-two complex matrices with the form `tr(X Y) / 2`, the basis `1, σ_x, σ_y, σ_z` and
the defining representation, the crossing pair of chords has the value `8` and the nested pair
`32`, so the order of the chord ends counts; a chord that joins two circles has the value `4`,
one with both ends on one of them `16`, so the circles count.  The form `tr(X Y) / 2` is
invariant; in the power series a diagram with `d` chords stands at `h ^ d`, the crossing pair
with the coefficient `8`.

For `sl₂`, its Killing form and the vector representation a chord has the value `3/4`.  On one
circle the weight system is that of a Lie superalgebra without odd part.
-/

noncomputable section

namespace ChordDiagram

namespace LieWeightSystemSanity

attribute [local instance 100] LieRing.ofAssociativeRing

section General

variable {K : Type*} [CommRing K] {L : Type*} [LieRing L] [LieAlgebra K L]
  {V : Type*} [AddCommGroup V] [Module K V] [Module.Free K V] [Module.Finite K V]
  {ι : Type*} [Fintype ι] [DecidableEq ι] (B : LinearMap.BilinForm K L) (hB : B.lieInvariant L)
  (b : Module.Basis ι K L) (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)
  (ρ : L →ₗ⁅K⁆ Module.End K V)

omit [Module.Free K V] [Module.Finite K V] in
/-- The value at the diagram of a Gauss code is the state sum of the code, whichever code of
the diagram is taken. -/
theorem lieWeightSystem_of {m : ℕ} (w : Fin m → List ℕ) (hw : IsCode w) :
    lieWeightSystem B hB b hb ρ m (Space.of K (OnCircles.mk w hw)) = lieStateSum b ρ w := by
  show Finsupp.linearCombination K (OnCircles.lift (lieStateSum (m := m) b ρ))
    (Finsupp.single (OnCircles.mk w hw) 1) = _
  rw [Finsupp.linearCombination_single, one_smul]
  exact OnCircles.lift_mk _ (fun u r _ => lieStateSum_rotate _ ρ u r)
    (fun u f _ hf => lieStateSum_map _ ρ u f hf) hw

/-- The diagram without chords on `m` circles has the value `(dim V) ^ m`. -/
theorem lieWeightSystem_empty [Nontrivial K] (m : ℕ)
    (hw : IsCode (fun _ : Fin m => ([] : List ℕ))) :
    lieWeightSystem B hB b hb ρ m (Space.of K (OnCircles.mk (fun _ : Fin m => []) hw)) =
      (Module.finrank K V : K) ^ m := by
  rw [lieWeightSystem_of, lieStateSum_eq b ρ _ (s := ∅)
    (by ext a; simp [mem_flat])]
  simp [traceProd, stateOps, LinearMap.trace_one]

omit [DecidableEq ι] in
/-- A state on a single letter is an element of the index set. -/
theorem sum_singleton_fun {M : Type*} [AddCommMonoid M] (F : (↥({0} : Finset ℕ) → ι) → M) :
    ∑ σ, F σ = ∑ i, F fun _ => i := by
  refine (Fintype.sum_bijective (fun (i : ι) (_ : ↥({0} : Finset ℕ)) => i)
    ⟨fun i j h => congrFun h ⟨0, by simp⟩, fun σ => ⟨σ ⟨0, by simp⟩, funext fun a => ?_⟩⟩
    _ _ fun _ => rfl).symm
  exact congrArg σ (Subtype.ext (Finset.mem_singleton.1 a.2).symm)

omit [DecidableEq ι] in
/-- A state on two letters is a pair of elements of the index set. -/
theorem sum_pair_fun {M : Type*} [AddCommMonoid M] (F : (↥({0, 1} : Finset ℕ) → ι) → M) :
    ∑ σ, F σ = ∑ i, ∑ j, F fun a => if a.1 = 0 then i else j := by
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_bijective
    (fun (p : ι × ι) (a : ↥({0, 1} : Finset ℕ)) => if a.1 = 0 then p.1 else p.2)
    ⟨fun p q h => Prod.ext (by simpa using congrFun h ⟨0, by simp⟩)
      (by simpa using congrFun h ⟨1, by simp⟩),
      fun σ => ⟨(σ ⟨0, by simp⟩, σ ⟨1, by simp⟩), funext fun a => ?_⟩⟩ _ _ fun _ => rfl).symm
  obtain ⟨a, ha⟩ := a
  rcases Finset.mem_insert.1 ha with rfl | ha'
  · simp
  · obtain rfl := Finset.mem_singleton.1 ha'
    simp

omit [Module.Free K V] [Module.Finite K V] in
/-- One chord on one circle: the trace of the Casimir operator `∑ ρ(g_i)²`. -/
theorem lieWeightSystem_chord (hw : IsCode (![[0, 0]] : Fin 1 → List ℕ)) :
    lieWeightSystem B hB b hb ρ 1 (Space.of K (OnCircles.mk ![[0, 0]] hw)) =
      ∑ i, LinearMap.trace K V (ρ (b i) * ρ (b i)) := by
  rw [lieWeightSystem_of, lieStateSum_eq b ρ _ (s := {0}) (by decide), sum_singleton_fun]
  simp [traceProd, stateOps]

/-- One chord has the value `dim V` times the scalar by which the Casimir operator acts. -/
theorem lieWeightSystem_chord_of_casimir [Nontrivial K] {c : K}
    (hc : ∑ i, ρ (b i) * ρ (b i) = c • 1) (hw : IsCode (![[0, 0]] : Fin 1 → List ℕ)) :
    lieWeightSystem B hB b hb ρ 1 (Space.of K (OnCircles.mk ![[0, 0]] hw)) =
      Module.finrank K V * c := by
  rw [lieWeightSystem_chord, ← map_sum, hc, map_smul, LinearMap.trace_one, smul_eq_mul, mul_comm]

omit [Module.Free K V] [Module.Finite K V] B hB hb ρ in
/-- For the Killing form and the adjoint representation one chord has the value `dim g`. -/
theorem lieWeightSystem_chord_adjoint [Module.Free K L] [Module.Finite K L]
    (hb : ∀ i j, killingForm K L (b i) (b j) = if i = j then 1 else 0)
    (hw : IsCode (![[0, 0]] : Fin 1 → List ℕ)) :
    lieWeightSystem (killingForm K L) (LieModule.traceForm_lieInvariant K L L) b hb
      (LieAlgebra.ad K L) 1 (Space.of K (OnCircles.mk ![[0, 0]] hw)) = Fintype.card ι := by
  rw [lieWeightSystem_chord]
  have h : ∀ i, LinearMap.trace K L (LieAlgebra.ad K L (b i) * LieAlgebra.ad K L (b i)) = 1 :=
    fun i => by
      rw [Module.End.mul_eq_comp, ← killingForm_apply_apply, hb, if_pos rfl]
  simp [h]

omit [Module.Free K V] [Module.Finite K V] in
/-- Two crossing chords: the ends are multiplied in the order in which they are met. -/
theorem lieWeightSystem_crossed (hw : IsCode (![[0, 1, 0, 1]] : Fin 1 → List ℕ)) :
    lieWeightSystem B hB b hb ρ 1 (Space.of K (OnCircles.mk ![[0, 1, 0, 1]] hw)) =
      ∑ i, ∑ j, LinearMap.trace K V (ρ (b i) * (ρ (b j) * (ρ (b i) * ρ (b j)))) := by
  rw [lieWeightSystem_of, lieStateSum_eq b ρ _ (s := {0, 1}) (by decide), sum_pair_fun]
  simp [traceProd, stateOps]

omit [Module.Free K V] [Module.Finite K V] in
/-- Two chords side by side. -/
theorem lieWeightSystem_nested (hw : IsCode (![[0, 0, 1, 1]] : Fin 1 → List ℕ)) :
    lieWeightSystem B hB b hb ρ 1 (Space.of K (OnCircles.mk ![[0, 0, 1, 1]] hw)) =
      ∑ i, ∑ j, LinearMap.trace K V (ρ (b i) * (ρ (b i) * (ρ (b j) * ρ (b j)))) := by
  rw [lieWeightSystem_of, lieStateSum_eq b ρ _ (s := {0, 1}) (by decide), sum_pair_fun]
  simp [traceProd, stateOps]

omit [Module.Free K V] [Module.Finite K V] in
/-- A chord joining two circles: the traces are taken circle by circle and multiplied. -/
theorem lieWeightSystem_bridge (hw : IsCode (![[0], [0]] : Fin 2 → List ℕ)) :
    lieWeightSystem B hB b hb ρ 2 (Space.of K (OnCircles.mk ![[0], [0]] hw)) =
      ∑ i, LinearMap.trace K V (ρ (b i)) * LinearMap.trace K V (ρ (b i)) := by
  rw [lieWeightSystem_of, lieStateSum_eq b ρ _ (s := {0}) (by decide), sum_singleton_fun]
  simp [traceProd, stateOps, Fin.prod_univ_two]

omit [Module.Free K V] [Module.Finite K V] in
/-- In the series the term of degree `d` gives the coefficient of `h ^ d`. -/
theorem coeff_lieWeightSeries {m : ℕ} (x : Space.Completed K m) (d : ℕ) :
    PowerSeries.coeff d (lieWeightSeries B hB b hb ρ m x) =
      lieWeightSystem B hB b hb ρ m (x.term d) := by
  show PowerSeries.coeff d (PowerSeries.mk fun d => lieWeightSystem B hB b hb ρ m (x.term d)) = _
  rw [PowerSeries.coeff_mk]

omit [Module.Free K V] [Module.Finite K V] in
/-- The series of a single chord, standing in degree one: its value times `h`. -/
theorem lieWeightSeries_chord (hw : IsCode (![[0, 0]] : Fin 1 → List ℕ))
    (x : Space.Completed K 1)
    (hx : ∀ d, x.term d = if d = 1 then Space.of K (OnCircles.mk ![[0, 0]] hw) else 0) :
    lieWeightSeries B hB b hb ρ 1 x =
      PowerSeries.C (∑ i, LinearMap.trace K V (ρ (b i) * ρ (b i))) * PowerSeries.X := by
  ext d
  rw [coeff_lieWeightSeries, hx, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
  by_cases hd : d = 1
  · rw [if_pos hd, if_pos hd, mul_one, lieWeightSystem_chord]
  · rw [if_neg hd, if_neg hd, mul_zero, map_zero]

end General

section Pauli

open Matrix Complex

/-- The form `tr(X Y) / 2` on the two-by-two matrices. -/
def halfTrace : LinearMap.BilinForm ℂ (Matrix (Fin 2) (Fin 2) ℂ) :=
  LinearMap.mk₂ ℂ (fun X Y => (X * Y).trace / 2)
    (fun X X' Y => by simp [add_mul, add_div]) (fun a X Y => by simp [mul_div_assoc])
    (fun X Y Y' => by simp [mul_add, add_div]) (fun a X Y => by simp [mul_div_assoc])

/-- The form `tr(X Y) / 2` is invariant. -/
theorem halfTrace_lieInvariant :
    halfTrace.lieInvariant (Matrix (Fin 2) (Fin 2) ℂ) := fun x y z => by
  simp [halfTrace, Ring.lie_def, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply]
  ring

/-- The coordinates of a matrix in `1, σ_x, σ_y, σ_z`. -/
def pauliCoords : Matrix (Fin 2) (Fin 2) ℂ ≃ₗ[ℂ] (Fin 4 → ℂ) where
  toFun X := ![(X 0 0 + X 1 1) / 2, (X 0 1 + X 1 0) / 2, (X 0 1 - X 1 0) * I / 2,
    (X 0 0 - X 1 1) / 2]
  invFun v := !![v 0 + v 3, v 1 - v 2 * I; v 1 + v 2 * I, v 0 - v 3]
  map_add' X Y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' a X := by ext i; fin_cases i <;> simp <;> ring
  left_inv X := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring_nf <;> simp [I_sq] <;> ring
  right_inv v := by
    ext i
    fin_cases i <;> simp <;> ring_nf <;> simp [I_sq] <;> ring

/-- The basis `1, σ_x, σ_y, σ_z`. -/
def pauli : Module.Basis (Fin 4) ℂ (Matrix (Fin 2) (Fin 2) ℂ) := .ofEquivFun pauliCoords

/-- The members of the basis. -/
theorem pauli_apply (i : Fin 4) : pauli i =
    ![(1 : Matrix (Fin 2) (Fin 2) ℂ), !![0, 1; 1, 0], !![0, -I; I, 0], !![1, 0; 0, -1]] i := by
  rw [pauli, Module.Basis.coe_ofEquivFun]
  ext a c
  fin_cases i <;> fin_cases a <;> fin_cases c <;> simp [pauliCoords]

/-- The basis is orthonormal. -/
theorem halfTrace_pauli (i j : Fin 4) :
    halfTrace (pauli i) (pauli j) = if i = j then 1 else 0 := by
  rw [pauli_apply, pauli_apply]
  fin_cases i <;> fin_cases j <;>
    simp [halfTrace, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply]

/-- The defining representation. -/
def defining : Matrix (Fin 2) (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ (Fin 2 → ℂ) :=
  (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin 2)).toAlgHom

/-- The trace in the defining representation is the trace of the matrix. -/
theorem trace_defining (X : Matrix (Fin 2) (Fin 2) ℂ) :
    LinearMap.trace ℂ (Fin 2 → ℂ) (defining X) = X.trace :=
  Matrix.trace_toLin'_eq X

/-- The trace of a product of four operators of the defining representation. -/
theorem trace_defining_four (X Y Z W : Matrix (Fin 2) (Fin 2) ℂ) :
    LinearMap.trace ℂ (Fin 2 → ℂ) (defining X * (defining Y * (defining Z * defining W))) =
      (X * (Y * (Z * W))).trace := by
  simp only [defining, AlgHom.coe_toLieHom, ← map_mul]
  exact Matrix.trace_toLin'_eq _

/-- Crossing chords have the value `8`. -/
theorem pauli_crossed (hw : IsCode (![[0, 1, 0, 1]] : Fin 1 → List ℕ)) :
    lieWeightSystem halfTrace halfTrace_lieInvariant pauli halfTrace_pauli defining 1
      (Space.of ℂ (OnCircles.mk ![[0, 1, 0, 1]] hw)) = 8 := by
  rw [lieWeightSystem_crossed]
  simp only [trace_defining_four, Fin.sum_univ_four, pauli_apply]
  simp [Matrix.trace, Fin.sum_univ_two]
  norm_num

/-- Chords side by side have the value `32`. -/
theorem pauli_nested (hw : IsCode (![[0, 0, 1, 1]] : Fin 1 → List ℕ)) :
    lieWeightSystem halfTrace halfTrace_lieInvariant pauli halfTrace_pauli defining 1
      (Space.of ℂ (OnCircles.mk ![[0, 0, 1, 1]] hw)) = 32 := by
  rw [lieWeightSystem_nested]
  simp only [trace_defining_four, Fin.sum_univ_four, pauli_apply]
  simp [Matrix.trace, Fin.sum_univ_two]
  norm_num

/-- A chord between two circles has the value `4`. -/
theorem pauli_bridge (hw : IsCode (![[0], [0]] : Fin 2 → List ℕ)) :
    lieWeightSystem halfTrace halfTrace_lieInvariant pauli halfTrace_pauli defining 2
      (Space.of ℂ (OnCircles.mk ![[0], [0]] hw)) = 4 := by
  rw [lieWeightSystem_bridge]
  simp only [trace_defining, Fin.sum_univ_four, pauli_apply]
  simp [Matrix.trace, Fin.sum_univ_two]
  norm_num

/-- A chord with both ends on one of two circles has the value `16`. -/
theorem pauli_isolated (hw : IsCode (![[0, 0], []] : Fin 2 → List ℕ)) :
    lieWeightSystem halfTrace halfTrace_lieInvariant pauli halfTrace_pauli defining 2
      (Space.of ℂ (OnCircles.mk ![[0, 0], []] hw)) = 16 := by
  rw [lieWeightSystem_of, lieStateSum_eq _ _ _ (s := {0}) (by decide), sum_singleton_fun]
  have hsq : ∀ X, LinearMap.trace ℂ (Fin 2 → ℂ) (defining X * defining X) = (X * X).trace := by
    intro X
    simp only [defining, AlgHom.coe_toLieHom, ← map_mul]
    exact Matrix.trace_toLin'_eq _
  simp [traceProd, stateOps, Fin.prod_univ_two, hsq, Fin.sum_univ_four, pauli_apply, Matrix.trace,
    Fin.sum_univ_two, Matrix.mul_apply, LinearMap.trace_one]
  norm_num

/-- The series with the chord between two circles as its only term, in degree one. -/
def bridgeSeries (hw : IsCode (![[0], [0]] : Fin 2 → List ℕ)) : Space.Completed ℂ 2 :=
  fun d => if h : (OnCircles.mk ![[0], [0]] hw).order = d then
    ⟨Space.of ℂ (OnCircles.mk ![[0], [0]] hw), Submodule.subset_span ⟨_, h, rfl⟩⟩ else 0

/-- The series of a diagram with one chord is its value times `h`. -/
theorem pauli_series_bridge (hw : IsCode (![[0], [0]] : Fin 2 → List ℕ)) :
    lieWeightSeries halfTrace halfTrace_lieInvariant pauli halfTrace_pauli defining 2
      (bridgeSeries hw) = 4 * PowerSeries.X := by
  have ho : (OnCircles.mk ![[0], [0]] hw).order = 1 := by
    rw [OnCircles.order_mk]
    rfl
  ext d
  rw [coeff_lieWeightSeries, show (4 : PowerSeries ℂ) = PowerSeries.C 4 from (map_ofNat _ 4).symm,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
  unfold Space.Completed.term bridgeSeries
  by_cases hd : d = 1
  · subst hd
    rw [dif_pos ho, if_pos rfl, mul_one]
    exact pauli_bridge hw
  · rw [dif_neg fun h => hd (h.symm.trans ho), if_neg hd, mul_zero]
    exact map_zero _

/-- The weight system is not zero and tells crossing from nested chords. -/
theorem pauli_crossed_ne_nested (hw : IsCode (![[0, 1, 0, 1]] : Fin 1 → List ℕ))
    (hw' : IsCode (![[0, 0, 1, 1]] : Fin 1 → List ℕ)) :
    lieWeightSystem halfTrace halfTrace_lieInvariant pauli halfTrace_pauli defining 1
        (Space.of ℂ (OnCircles.mk ![[0, 1, 0, 1]] hw)) ≠
      lieWeightSystem halfTrace halfTrace_lieInvariant pauli halfTrace_pauli defining 1
        (Space.of ℂ (OnCircles.mk ![[0, 0, 1, 1]] hw')) := by
  rw [pauli_crossed, pauli_nested]
  norm_num

/-- The series with the crossing pair of chords as its only term, in degree two. -/
def crossedSeries (hw : IsCode (![[0, 1, 0, 1]] : Fin 1 → List ℕ)) : Space.Completed ℂ 1 :=
  fun d => if h : (OnCircles.mk ![[0, 1, 0, 1]] hw).order = d then
    ⟨Space.of ℂ (OnCircles.mk ![[0, 1, 0, 1]] hw), Submodule.subset_span ⟨_, h, rfl⟩⟩ else 0

/-- The series of a diagram with two chords is its value times `h ^ 2`, with no factorial. -/
theorem pauli_series_crossed (hw : IsCode (![[0, 1, 0, 1]] : Fin 1 → List ℕ)) :
    lieWeightSeries halfTrace halfTrace_lieInvariant pauli halfTrace_pauli defining 1
      (crossedSeries hw) = 8 * PowerSeries.X ^ 2 := by
  have ho : (OnCircles.mk ![[0, 1, 0, 1]] hw).order = 2 := by
    rw [OnCircles.order_mk]
    rfl
  ext d
  rw [coeff_lieWeightSeries, show (8 : PowerSeries ℂ) = PowerSeries.C 8 from (map_ofNat _ 8).symm,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  unfold Space.Completed.term crossedSeries
  by_cases hd : d = 2
  · subst hd
    rw [dif_pos ho, if_pos rfl, mul_one]
    exact pauli_crossed hw
  · rw [dif_neg fun h => hd (h.symm.trans ho), if_neg hd, mul_zero]
    exact map_zero _

end Pauli

section Link

open LieSuper

variable {K : Type*} [Field K] [CharZero K] {L : Type*} [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [CharZero K] [Fintype κ] [DecidableEq κ] in
/-- The product along a word with the same factors at first and last occurrences. -/
theorem wordProd_self {α A : Type*} [DecidableEq α] [Monoid A] (x : α → A) (w : List α) :
    wordProd x x w = (w.map x).prod := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [wordProd, ih]

/-- **The link with the weight system of Lie superalgebras.**  On one circle, for a Lie
superalgebra without odd part whose bracket is that of `L` and whose form has the orthonormal
basis `b`, the weight system is `LieSuperalgebraB.chordWeightSystem` of the matrices of `ρ`. -/
theorem lieWeightSystem_eq_chordWeightSystem (g : LieSuperalgebraB K L) (hg : g.part 1 = ⊥)
    (B : LinearMap.BilinForm K L) (hM : g.IsMetrized B) (hB : B.lieInvariant L)
    (b : Module.Basis ι K L) (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)
    (ρ : L →ₗ⁅K⁆ Module.End K (κ → K))
    (hρ : g.IsRepresentation (fun _ => 0)
      (LinearMap.toMatrix'.toLinearMap ∘ₗ (ρ : L →ₗ[K] Module.End K (κ → K)))) (x : Space K 1) :
    lieWeightSystem B hB b hb ρ 1 x =
      g.chordWeightSystem K B (fun _ => 0)
        (LinearMap.toMatrix'.toLinearMap ∘ₗ (ρ : L →ₗ[K] Module.End K (κ → K))) x := by
  classical
  have hdual : ∀ i, B.dualBasis hM.nondegenerate b i = b i := fun i => by
    refine sub_eq_zero.1 (hM.nondegenerate.1 _ ?_)
    intro y
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
    refine LinearMap.congr_fun (b.ext fun j => ?_) y
    rw [LinearMap.BilinForm.apply_dualBasis_left, hb]
    simp [eq_comm]
  suffices h : lieWeightSystem B hB b hb ρ 1 = g.chordWeightSystem K B (fun _ => 0)
      (LinearMap.toMatrix'.toLinearMap ∘ₗ (ρ : L →ₗ[K] Module.End K (κ → K))) from
    LinearMap.congr_fun h x
  have key : ∀ D : OnCircles 1, lieWeightSystem B hB b hb ρ 1 (Space.of K D) =
      g.chordWeightSystem K B (fun _ => 0)
        (LinearMap.toMatrix'.toLinearMap ∘ₗ (ρ : L →ₗ[K] Module.End K (κ → K)))
        (Space.of K D) := by
    rintro ⟨D, hD⟩
    obtain ⟨w, hw, rfl⟩ := hD
    change lieWeightSystem B hB b hb ρ 1 (Space.of K (OnCircles.mk w hw)) =
      LieSuperalgebraB.chordWeightSystem K g B (fun _ => 0) _ (Space.of K (OnCircles.mk w hw))
    set s := (w 0).toFinset with hs
    let v : List ↥s := (w 0).attach.map fun a => ⟨a.1, List.mem_toFinset.2 a.2⟩
    have hv : v.map Subtype.val = w 0 := by
      simp [v, List.map_map, Function.comp_def]
    have hcount : ∀ a : ↥s, v.count a = 2 := fun a => by
      rw [← List.count_map_of_injective v _ Subtype.val_injective, hv]
      have := hw 0 a.1 (List.mem_toFinset.1 a.2)
      rwa [Fin.sum_univ_one] at this
    have hw0 : w = fun _ : Fin 1 => v.map Subtype.val := funext fun c => by
      rw [hv, Subsingleton.elim c 0]
    have hwv : IsCode (fun _ : Fin 1 => v.map Subtype.val) := hw0 ▸ hw
    have hmk : OnCircles.mk w hw = OnCircles.mk _ hwv := by congr 1
    have hflat : (flat w).toFinset = s := by
      ext a
      simp [mem_flat, hs]
    rw [lieWeightSystem_of, lieStateSum_eq b ρ w hflat, hmk,
      LieSuperalgebraB.ChordWeightSystemSanity.chordWeightSystem_of_even K hM hρ,
      LieSuper.WeightSystemSanity.coe_universalWeightSystem_mk_map_of_part_one_eq_bot g hM hg b v
        (fun a => by convert hcount a)
        Subtype.val Subtype.val_injective hwv, map_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [hdual, wordProd_self, map_list_prod, List.map_map, traceProd, Fin.prod_univ_one,
      stateOps]
    rw [← hv, List.map_map]
    have hpt : ∀ l : List (Module.End K (κ → K)),
        LinearMap.trace K (κ → K) l.prod = Matrix.trace (l.map LinearMap.toMatrix').prod := by
      intro l
      rw [LinearMap.trace_eq_matrix_trace K (Pi.basisFun K κ), LinearMap.toMatrix_eq_toMatrix']
      exact congrArg Matrix.trace (map_list_prod LinearMap.toMatrixAlgEquiv' l)
    rw [hpt, List.map_map]
    refine congrArg Matrix.trace (congrArg List.prod (List.map_congr_left fun a _ => ?_))
    simp only [Function.comp_apply, dif_pos a.2]
    unfold LieSuperalgebraB.IsRepresentation.envelopingMap
    rw [LieSuper.UniversalEnveloping.lift_ι]
    rfl
  refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun D => LinearMap.ext_ring ?_)
  exact key D

end Link

section KillingSlTwo

open Complex LieAlgebra.SpecialLinear

/-- The square root of `8`. -/
def rootEight : ℂ := (Real.sqrt 8 : ℝ)

/-- Its square is `8`. -/
theorem rootEight_mul_self : rootEight * rootEight = 8 := by
  rw [rootEight, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- It is not zero. -/
theorem rootEight_ne_zero : rootEight ≠ 0 :=
  left_ne_zero_of_mul (rootEight_mul_self ▸ (by norm_num : (8 : ℂ) ≠ 0))

/-- Membership of a matrix in `sl₂`. -/
theorem mem_slTwo (c : Fin 3 → ℂ) :
    rootEight⁻¹ • !![c 0, c 1 - c 2 * I; c 1 + c 2 * I, -c 0] ∈ sl (Fin 2) ℂ := by
  refine LinearMap.mem_ker.2 ?_
  simp [Matrix.trace_fin_two]

/-- Coordinates in `h / √8`, `(e + f) / √8`, `i (f - e) / √8`. -/
def slTwoCoords : sl (Fin 2) ℂ ≃ₗ[ℂ] (Fin 3 → ℂ) where
  toFun X := ![rootEight * X.val 0 0, rootEight * (X.val 0 1 + X.val 1 0) / 2,
    rootEight * (X.val 0 1 - X.val 1 0) * I / 2]
  invFun c := ⟨rootEight⁻¹ • !![c 0, c 1 - c 2 * I; c 1 + c 2 * I, -c 0], mem_slTwo c⟩
  map_add' X Y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' a X := by ext i; fin_cases i <;> simp <;> ring
  left_inv X := by
    have h8 : rootEight ≠ 0 := rootEight_ne_zero
    have ht : X.val 0 0 + X.val 1 1 = 0 := by
      have := LinearMap.mem_ker.1 X.property
      simpa [Matrix.trace_fin_two] using this
    apply Subtype.ext
    refine Matrix.ext fun i j => ?_
    show (rootEight⁻¹ • (_ : Matrix (Fin 2) (Fin 2) ℂ)) i j = X.val i j
    fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring_nf <;> (try simp [I_sq]) <;>
      (try ring)
    linear_combination -ht
  right_inv c := by
    have h8 : rootEight ≠ 0 := rootEight_ne_zero
    ext i
    fin_cases i <;> simp <;> field_simp <;> ring_nf <;> simp [I_sq]

/-- The basis `h / √8`, `(e + f) / √8`, `i (f - e) / √8` of `sl₂`. -/
def slTwoBasis : Module.Basis (Fin 3) ℂ (sl (Fin 2) ℂ) := .ofEquivFun slTwoCoords

/-- The members of the basis. -/
theorem slTwoBasis_val (i : Fin 3) : (slTwoBasis i).val =
    rootEight⁻¹ • ![!![(1 : ℂ), 0; 0, -1], !![0, 1; 1, 0], !![0, -I; I, 0]] i := by
  rw [slTwoBasis, Module.Basis.coe_ofEquivFun]
  ext a c
  fin_cases i <;> fin_cases a <;> fin_cases c <;> simp [slTwoCoords]

/-- The basis is orthonormal for the Killing form. -/
theorem killingForm_slTwoBasis (i j : Fin 3) :
    killingForm ℂ (sl (Fin 2) ℂ) (slTwoBasis i) (slTwoBasis j) = if i = j then 1 else 0 := by
  rw [LieAlgebra.Sl2Chevalley.killingForm_eq, LinearMap.smul_apply, LinearMap.smul_apply]
  change (4 : ℂ) * ((slTwoBasis i).val * (slTwoBasis j).val).trace = _
  rw [slTwoBasis_val, slTwoBasis_val]
  fin_cases i <;> fin_cases j <;> simp [Matrix.trace_fin_two] <;>
    field_simp <;>
    simp [show rootEight ^ 2 = 8 from (pow_two _).trans rootEight_mul_self, I_sq] <;> norm_num

/-- The vector representation of `sl₂`. -/
def slTwoVector : sl (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ (Fin 2 → ℂ) :=
  (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin 2)).toAlgHom.toLieHom.comp (sl (Fin 2) ℂ).incl

/-- **The source's case:** for `sl₂`, its Killing form and the vector representation a chord on a
circle has the value `3/4`, the crossing pair `-3/32` and the nested pair `9/32`. -/
theorem slTwo_killing_values (h₁ : IsCode (![[0, 0]] : Fin 1 → List ℕ))
    (h₂ : IsCode (![[0, 1, 0, 1]] : Fin 1 → List ℕ))
    (h₃ : IsCode (![[0, 0, 1, 1]] : Fin 1 → List ℕ)) :
    lieWeightSystem (killingForm ℂ (sl (Fin 2) ℂ))
        (LieModule.traceForm_lieInvariant ℂ _ _) slTwoBasis killingForm_slTwoBasis slTwoVector 1
        (Space.of ℂ (OnCircles.mk ![[0, 0]] h₁)) = 3 / 4 ∧
      lieWeightSystem (killingForm ℂ (sl (Fin 2) ℂ))
        (LieModule.traceForm_lieInvariant ℂ _ _) slTwoBasis killingForm_slTwoBasis slTwoVector 1
        (Space.of ℂ (OnCircles.mk ![[0, 1, 0, 1]] h₂)) = -3 / 32 ∧
      lieWeightSystem (killingForm ℂ (sl (Fin 2) ℂ))
        (LieModule.traceForm_lieInvariant ℂ _ _) slTwoBasis killingForm_slTwoBasis slTwoVector 1
        (Space.of ℂ (OnCircles.mk ![[0, 0, 1, 1]] h₃)) = 9 / 32 := by
  have tr : ∀ X, LinearMap.trace ℂ (Fin 2 → ℂ) (Matrix.toLinAlgEquiv' X) = X.trace :=
    fun X => Matrix.trace_toLin'_eq X
  have he : ∀ i, slTwoVector (slTwoBasis i) = Matrix.toLinAlgEquiv' (slTwoBasis i).val :=
    fun i => rfl
  rw [lieWeightSystem_chord, lieWeightSystem_crossed, lieWeightSystem_nested]
  simp only [he, ← map_mul, tr, Fin.sum_univ_three, slTwoBasis_val]
  refine ⟨?_, ?_, ?_⟩ <;> simp [Matrix.trace_fin_two] <;>
    field_simp <;> ring_nf <;>
    simp [show rootEight ^ 2 = 8 from (pow_two _).trans rootEight_mul_self,
      show rootEight ^ 4 = 64 by
        linear_combination (rootEight * rootEight + 8) * rootEight_mul_self,
      I_sq] <;>
    norm_num

end KillingSlTwo

end LieWeightSystemSanity

end ChordDiagram

end
