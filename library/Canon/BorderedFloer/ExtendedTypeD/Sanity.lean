/-
Tests for the extended torus algebra and for extendable type D structures.
-/
import Canon.BorderedFloer.ExtendedTypeD
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Pi

/-!
# Tests for extended type D structures
-/

namespace BorderedFloer.ExtendedTypeDTest

open BorderedFloer ExtendedTorusAlgebra

local instance decidableEqDualNumber : DecidableEq (DualNumber (ZMod 2)) :=
  fun a b => decidable_of_iff (a.fst = b.fst ∧ a.snd = b.snd)
    ⟨fun h => TrivSqZeroExt.ext h.1 h.2, fun h => h ▸ ⟨rfl, rfl⟩⟩

/-- `U` times the matrix unit at `(i, j)`, the path from `i` to `j + 4`. -/
def eps (i j : Fin 4) : extendedTorusSubalgebra :=
  epsPart fun a b => if a = i ∧ b = j then 1 else 0

/-- The Reeb element of a run among the labels `1, 2, 3`, in the extended algebra. -/
def run (S : Finset (ZMod 4)) : extendedTorusSubalgebra :=
  ofTorus (TorusAlgebra.ρ S)

/-- The four letters `ρ₀, ρ₁, ρ₂, ρ₃`. -/
def letter (i : Fin 4) : extendedTorusSubalgebra :=
  ![eps 3 0, run {1}, run {2}, run {3}] i

/-- The letters run between the idempotents as in the quiver. -/
theorem letter_idem :
    ι 0 * letter 1 * ι 1 = letter 1 ∧ ι 1 * letter 2 * ι 0 = letter 2 ∧
      ι 0 * letter 3 * ι 1 = letter 3 ∧ ι 1 * letter 0 * ι 0 = letter 0 := by
  decide +kernel

/-- The quadratic relations. -/
theorem letter_mul_prev : ∀ i, letter i * letter (i - 1) = 0 := by
  decide +kernel

/-- A path that meets the base point twice vanishes. -/
theorem zero_twice :
    letter 0 * letter 1 * letter 2 * letter 3 * letter 0 = 0 := by
  decide +kernel

/-- The longest path, of seven letters, is not zero. -/
theorem seven_letters :
    letter 1 * letter 2 * letter 3 * letter 0 * letter 1 * letter 2 * letter 3 ≠ 0 := by
  decide +kernel

/-- `U` is the sum of the four cycles of length four. -/
theorem U_eq_cycles :
    U = letter 1 * letter 2 * letter 3 * letter 0 + letter 2 * letter 3 * letter 0 * letter 1 +
      letter 3 * letter 0 * letter 1 * letter 2 + letter 0 * letter 1 * letter 2 * letter 3 := by
  decide +kernel

/-- `U` is central. -/
theorem U_central (a : extendedTorusSubalgebra) : U * a = a * U := by
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  simp [U, epsPart, Matrix.mul_apply, Matrix.one_apply, mul_comm]

theorem U_ne_zero : U ≠ 0 := by
  decide +kernel

/-- The source's paths have at most one letter `ρ₀`: whatever stands between two of them, the
product vanishes. -/
theorem rho_zero_mul_rho_zero (a : extendedTorusSubalgebra) :
    letter 0 * a * letter 0 = 0 := by
  have h (B C : Matrix (Fin 4) (Fin 4) (ZMod 2)) : epsPart B * a * epsPart C = 0 := by
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    show ((epsPart B).1 * a.1 * (epsPart C).1) i j = 0
    simp only [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun m _ => ?_
    apply TrivSqZeroExt.ext <;> simp [epsPart]
  exact h _ _

/-- So `U` is nilpotent in `Ã` itself: each term of its square meets the base point twice. -/
theorem U_mul_U : U * U = 0 := by
  decide +kernel

/-- Every element is an element of the torus algebra plus a combination of paths through the
base point. -/
theorem decomposition (a : extendedTorusSubalgebra) :
    a = ofTorus (reduce a) + epsPart (a.1.map TrivSqZeroExt.snd) := by
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  show a.1 i j = _
  apply TrivSqZeroExt.ext <;>
    simp [ofTorus, reduce, epsPart, Algebra.ofId_apply, TrivSqZeroExt.algebraMap_eq_inl]
  rfl

/-- Setting `ρ₀` to zero is onto the torus algebra. -/
theorem reduce_surjective : Function.Surjective reduce :=
  fun a => ⟨ofTorus a, reduce_ofTorus a⟩

theorem reduce_letters :
    reduce (letter 0) = 0 ∧ reduce (letter 1) = TorusAlgebra.ρ {1} ∧
      reduce (letter 2) = TorusAlgebra.ρ {2} ∧ reduce (letter 3) = TorusAlgebra.ρ {3} ∧
      reduce U = 0 := by
  decide +kernel

/-- What is killed is the ideal of `ρ₀`: each path through the base point is a product with a
factor `ρ₀`. -/
theorem eps_eq_mul_rho_zero : ∀ i j : Fin 4,
    eps i j = ![run {1, 2, 3}, run {2, 3}, run {3}, ι 1] i * letter 0 *
      ![ι 0, run {1}, run {1, 2}, run {1, 2, 3}] j := by
  decide +kernel

/-- The number of elements: `2 ^ 24`, for two idempotents and twenty-two paths. -/
theorem natCard_eq : Nat.card extendedTorusSubalgebra = 2 ^ 24 := by
  have e : extendedTorusSubalgebra ≃
      torusSubalgebra × Matrix (Fin 4) (Fin 4) (ZMod 2) :=
    { toFun := fun a => (reduce a, a.1.map TrivSqZeroExt.snd)
      invFun := fun x => ofTorus x.1 + epsPart x.2
      left_inv := fun a => (decomposition a).symm
      right_inv := fun x => by
        refine Prod.ext (by simp [reduce_ofTorus, reduce_epsPart]) (Matrix.ext fun i j => ?_)
        simp [ofTorus, epsPart, TrivSqZeroExt.algebraMap_eq_inl] }
  have e' : torusSubalgebra ≃ (Fin 8 → ZMod 2) :=
    { toFun := fun a => ![TorusAlgebra.e₀ a, TorusAlgebra.e₁ a, TorusAlgebra.r₁ a,
        TorusAlgebra.r₂ a, TorusAlgebra.r₃ a, TorusAlgebra.r₁₂ a, TorusAlgebra.r₂₃ a,
        TorusAlgebra.r₁₂₃ a]
      invFun := fun v =>
        TorusAlgebra.ofCoeffs (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)
      left_inv := TorusAlgebra.ofCoeffs_coeff
      right_inv := fun v => by ext i; fin_cases i <;> rfl }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_congr e', Matrix, Nat.card_fun, Nat.card_fun,
    Nat.card_fun]
  simp

/-- The invariant of a solid torus: one generator with the loop `ρ₁₂`. -/
def solid : TypeD (Fin 1) where
  idem _ := 0
  δ := !![TorusAlgebra.ρ {1, 2}]
  idem_mul_δ_mul_idem x y := by fin_cases x <;> fin_cases y <;> decide +kernel
  δ_mul_δ := by decide +kernel

/-- Its extension adds the loop `ρ₃₀`. -/
def solidExtended : ExtendedTypeD (Fin 1) where
  idem _ := 0
  δ := !![run {1, 2} + run {3} * letter 0]
  idem_mul_δ_mul_idem x y := by fin_cases x <;> fin_cases y <;> decide +kernel
  δ_mul_δ := by decide +kernel

theorem solidExtended_underlying : solidExtended.underlying = solid := by
  have h : solidExtended.δ.map reduce = solid.δ := by decide +kernel
  simp only [ExtendedTypeD.underlying, h]
  rfl

theorem solid_isExtendable : solid.IsExtendable :=
  ⟨solidExtended, solidExtended_underlying⟩

theorem solid_isReduced : solid.IsReduced := by
  unfold TypeD.IsReduced
  decide +kernel

/-- The curve of slope one: `x → ρ₁₂₃ y → ρ₂ x`, extended by `ρ₃₀₁` and `ρ₀`. -/
def slope : TypeD (Fin 2) where
  idem := ![0, 1]
  δ := !![0, TorusAlgebra.ρ {1, 2, 3}; TorusAlgebra.ρ {2}, 0]
  idem_mul_δ_mul_idem x y := by fin_cases x <;> fin_cases y <;> decide +kernel
  δ_mul_δ := by decide +kernel

/-- The extension of the curve of slope one. -/
def slopeExtended : ExtendedTypeD (Fin 2) where
  idem := ![0, 1]
  δ := !![0, run {1, 2, 3} + run {3} * letter 0 * run {1}; run {2} + letter 0, 0]
  idem_mul_δ_mul_idem x y := by fin_cases x <;> fin_cases y <;> decide +kernel
  δ_mul_δ := by decide +kernel

theorem slope_isExtendable : slope.IsExtendable := by
  refine ⟨slopeExtended, ?_⟩
  have h : slopeExtended.δ.map reduce = slope.δ := by decide +kernel
  simp only [ExtendedTypeD.underlying, h]
  rfl

theorem slope_isReduced : slope.IsReduced := by
  unfold TypeD.IsReduced
  decide +kernel

/-- One generator without differential. -/
def single (i : ZMod 2) : TypeD (Fin 1) where
  idem _ := i
  δ := 0
  idem_mul_δ_mul_idem _ _ := by simp
  δ_mul_δ := by simp

theorem single_isReduced (i : ZMod 2) : (single i).IsReduced := fun _ _ => ⟨rfl, rfl⟩

/-- A generator without differential is not extendable. -/
theorem single_not_isExtendable (i : ZMod 2) : ¬ (single i).IsExtendable := by
  rintro ⟨E, hE⟩
  have hi : E.idem 0 = i := congrArg (fun N => N.idem 0) hE
  have hd : reduce (E.δ 0 0) = 0 := congrArg (fun N => N.δ 0 0) hE
  have h := congrFun (congrFun E.δ_mul_δ 0) 0
  rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.diagonal_apply_eq, decomposition (E.δ 0 0), hd,
    map_zero, zero_add, hi] at h
  have h0 : ∀ B : Matrix (Fin 4) (Fin 4) (ZMod 2), epsPart B * epsPart B = 0 := fun B =>
    Subtype.ext (Matrix.ext fun a b => by simp [epsPart, Matrix.mul_apply])
  rw [h0] at h
  have h5 : ∀ j : ZMod 2, (0 : extendedTorusSubalgebra) ≠ U * ι j := by decide +kernel
  exact h5 i h

/-- A cancelling pair `a → b` with coefficient one. -/
def pair : TypeD (Fin 2) where
  idem := ![0, 0]
  δ := !![0, TorusAlgebra.ι 0; 0, 0]
  idem_mul_δ_mul_idem x y := by fin_cases x <;> fin_cases y <;> decide +kernel
  δ_mul_δ := by decide +kernel

/-- An idempotent coefficient is what reducedness forbids. -/
theorem pair_not_isReduced : ¬ pair.IsReduced := by
  unfold TypeD.IsReduced
  decide +kernel

/-- The same pair at the other idempotent. -/
def pairOne : TypeD (Fin 2) where
  idem := ![1, 1]
  δ := !![0, TorusAlgebra.ι 1; 0, 0]
  idem_mul_δ_mul_idem x y := by fin_cases x <;> fin_cases y <;> decide +kernel
  δ_mul_δ := by decide +kernel

theorem pairOne_not_isReduced : ¬ pairOne.IsReduced := by
  unfold TypeD.IsReduced
  decide +kernel

/-- A structure need not be reduced to be extendable. -/
theorem pair_isExtendable : pair.IsExtendable := by
  let E : ExtendedTypeD (Fin 2) :=
    { idem := ![0, 0]
      δ := !![0, ι 0; U * ι 0, 0]
      idem_mul_δ_mul_idem := fun x y => by fin_cases x <;> fin_cases y <;> decide +kernel
      δ_mul_δ := by decide +kernel }
  refine ⟨E, ?_⟩
  have h : E.δ.map reduce = pair.δ := by decide +kernel
  simp only [ExtendedTypeD.underlying, h]
  rfl

section Isomorphism

variable {G G' : Type*} [Fintype G] [DecidableEq G] [Fintype G'] [DecidableEq G']

/-- Extendability only depends on the isomorphism class of the structure. -/
theorem isExtendable_of_iso {N : TypeD G} {N' : TypeD G'}
    (f : Matrix G G' torusSubalgebra) (g : Matrix G' G torusSubalgebra)
    (hf : N.IsCompatible N' f) (hg : N'.IsCompatible N g)
    (hfg : f * g = N.idMatrix) (hgf : g * f = N'.idMatrix) (hδ : g * N.δ * f = N'.δ)
    (h : N.IsExtendable) : N'.IsExtendable := by
  obtain ⟨E, rfl⟩ := h
  have hu : ∀ i : ZMod 2, TorusAlgebra.ι i * TorusAlgebra.ι i = TorusAlgebra.ι i := by
    decide +kernel
  have hl : ∀ x y, ι (N'.idem x) * ofTorus (g x y) = ofTorus (g x y) := fun x y => by
    rw [ExtendedTorusAlgebra.ι, ← map_mul, ← hg x y, ← mul_assoc, ← mul_assoc, hu]
  have hr : ∀ x y, ofTorus (f x y) * ι (N'.idem y) = ofTorus (f x y) := fun x y => by
    rw [ExtendedTorusAlgebra.ι, ← map_mul, ← hf x y, mul_assoc, hu]
  let F := f.map ofTorus
  let K := g.map ofTorus
  have hFK : F * K = Matrix.diagonal fun x => ι (E.idem x) := by
    rw [← Matrix.map_mul, hfg, TypeD.idMatrix, Matrix.diagonal_map (map_zero ofTorus)]
    rfl
  have hE : ∀ x y, ι (E.idem x) * E.δ x y = E.δ x y := fun x y => by
    rw [← E.idem_mul_δ_mul_idem x y, ← mul_assoc, ← mul_assoc, ExtendedTorusAlgebra.ι,
      ← map_mul, hu]
  let D := K * E.δ * F
  have hD : D * D = Matrix.diagonal fun y => U * ι (N'.idem y) := by
    have h1 : (Matrix.diagonal fun x => ι (E.idem x)) * E.δ = E.δ :=
      Matrix.ext fun x y => by rw [Matrix.diagonal_mul, hE]
    calc D * D = K * (E.δ * ((F * K) * E.δ)) * F := by simp only [D, Matrix.mul_assoc]
      _ = K * (E.δ * E.δ) * F := by rw [hFK, h1]
      _ = (Matrix.diagonal fun _ => U) * (K * F) := by
          have h2 : (Matrix.diagonal fun x => ι (E.idem x)) * F = F := by
            refine Matrix.ext fun x b => ?_
            rw [Matrix.diagonal_mul, ExtendedTorusAlgebra.ι]
            show ofTorus _ * ofTorus (f x b) = ofTorus (f x b)
            rw [← map_mul, ← hf x b, ← mul_assoc, ← mul_assoc]
            exact congrArg (fun z => ofTorus (z * f x b * TorusAlgebra.ι (N'.idem b))) (hu _)
          have h4 : K * (Matrix.diagonal fun _ => U) = (Matrix.diagonal fun _ => U) * K :=
            Matrix.ext fun a x => by rw [Matrix.mul_diagonal, Matrix.diagonal_mul, U_central]
          rw [E.δ_mul_δ, ← Matrix.diagonal_mul_diagonal, ← Matrix.mul_assoc K, h4,
            Matrix.mul_assoc, h2, Matrix.mul_assoc]
      _ = Matrix.diagonal fun y => U * ι (N'.idem y) := by
          rw [← Matrix.map_mul, hgf, TypeD.idMatrix, Matrix.diagonal_map (map_zero ofTorus),
            Matrix.diagonal_mul_diagonal]
          rfl
  refine ⟨⟨N'.idem, D, fun x y => ?_, hD⟩, ?_⟩
  · simp only [D, Matrix.mul_apply, K, F, Matrix.map_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    calc ι (N'.idem x) * (ofTorus (g x b) * E.δ b a * ofTorus (f a y)) * ι (N'.idem y)
        = ι (N'.idem x) * ofTorus (g x b) * E.δ b a * (ofTorus (f a y) * ι (N'.idem y)) := by
          simp only [mul_assoc]
      _ = _ := by rw [hl, hr]
  · have h3 : D.map reduce = N'.δ := by
      rw [← hδ]
      simp [D, K, F, Matrix.map_mul, Matrix.map_map, Function.comp_def, reduce_ofTorus,
        ExtendedTypeD.underlying]
    simp only [ExtendedTypeD.underlying, h3]

end Isomorphism

end BorderedFloer.ExtendedTypeDTest
