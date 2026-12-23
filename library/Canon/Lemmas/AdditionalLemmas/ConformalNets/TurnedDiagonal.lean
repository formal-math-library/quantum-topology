/-
Two copies of the diagonal operators among the operators on the plane.
-/
import Canon.Lemmas.ConformalNet.SmallNets
import Canon.Lemmas.ConformalNet.UnitMap
import Mathlib.Algebra.Star.UnitaryStarAlgAut

/-!
# A turned copy of the diagonal operators

The diagonal operators on `ℂ²` lie among all operators in two ways: in place, and turned by a
reflection in a line that is no axis. Transposition fixes both copies, and they do not commute with
each other.

## Main definitions

* `AdditionalLemmas.TurnedDiagonal.turned`: the diagonal operators, in place or turned.

## Main results

* `AdditionalLemmas.TurnedDiagonal.turned_mul_turned_ne`: the two copies do not commute.
-/

open VonNeumannAlgebra VonNeumannAlgebra.Plane ConformalNet ConformalNet.Exchange
  ConformalNet.SmallNets

noncomputable section

namespace AdditionalLemmas.TurnedDiagonal

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

/-- The matrix of a reflection in a line that is no axis. -/
def mirrorMatrix : Matrix (Fin 2) (Fin 2) ℂ := !![3 / 5, 4 / 5; 4 / 5, -3 / 5]

/-- The reflection is its own adjoint. -/
theorem star_mirrorMatrix : star (op mirrorMatrix) = op mirrorMatrix := by
  refine (map_star op mirrorMatrix).symm.trans (congrArg op (Matrix.ext fun i j => ?_))
  fin_cases i <;> fin_cases j <;> simp [mirrorMatrix, neg_div]

/-- The reflection is its own inverse. -/
theorem mirrorMatrix_mul_mirrorMatrix : op mirrorMatrix * op mirrorMatrix = 1 := by
  refine (map_mul op _ _).symm.trans ((congrArg op (Matrix.ext fun i j => ?_)).trans (map_one op))
  fin_cases i <;> fin_cases j <;> norm_num [mirrorMatrix]

/-- The reflection. -/
def mirror : unitary (Space →L[ℂ] Space) :=
  ⟨op mirrorMatrix, Unitary.mem_iff.2 (by
    rw [star_mirrorMatrix]
    exact ⟨mirrorMatrix_mul_mirrorMatrix, mirrorMatrix_mul_mirrorMatrix⟩)⟩

/-- The operators on the plane, in place or turned, as a bit prescribes. -/
def turn : Bool → (Space →L[ℂ] Space) →⋆ₐ[ℂ] (Space →L[ℂ] Space)
  | false => StarAlgHom.id ℂ _
  | true => Unitary.conjStarAlgAut ℂ (Space →L[ℂ] Space) mirror

/-- The matrix of a turned operator. -/
theorem mat_turn_true (x : Space →L[ℂ] Space) :
    mat (turn true x) = mirrorMatrix * mat x * mirrorMatrix := by
  show mat (op mirrorMatrix * x * star (op mirrorMatrix)) = _
  rw [star_mirrorMatrix, mat_mul, mat_mul, mat_op]

/-- The diagonal operators among all operators, in place or turned. -/
def turned (b : Bool) : diag.toStarSubalgebra →ₗ[ℂ] planeAlg.Elements where
  toFun x := ⟨turn b x.1, mem_allOperators (H := Space) _⟩
  map_add' x y := Subtype.ext (map_add (turn b) x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul (turn b) c x.1)

/-- It preserves the unit. -/
theorem turned_one (b : Bool) : turned b 1 = 1 := Subtype.ext (map_one (turn b))

/-- It commutes with adjoints. -/
theorem turned_star (b : Bool) (x : diag.toStarSubalgebra) :
    turned b (star x) = star (turned b x) :=
  Subtype.ext (map_star (turn b) x.1)

/-- It is multiplicative. -/
theorem turned_mul (b : Bool) (x y : diag.toStarSubalgebra) :
    turned b (x * y) = turned b x * turned b y :=
  Subtype.ext (map_mul (turn b) x.1 y.1)

/-- It is normal. -/
theorem isNormalMap_turned (b : Bool) :
    IsNormalMap fun x : diag.toStarSubalgebra => ((turned b x).1 : Space →L[ℂ] Space) :=
  isNormalMap_of_finiteDimensional (H := Space) (K := Space)
    ((turn b).toAlgHom.toLinearMap.comp diag.toStarSubalgebra.subtype.toAlgHom.toLinearMap)
    fun x => NonUnitalStarAlgHom.norm_apply_le (turn b) x.1

/-- Transposition, or the identity, preserves the unit. -/
theorem transposeMap_one (b : Bool) : transposeMap b 1 = 1 := Subtype.ext (transposePower_one b)

/-- It commutes with adjoints. -/
theorem transposeMap_star (b : Bool) (x : planeAlg.Elements) :
    transposeMap b (star x) = star (transposeMap b x) :=
  Subtype.ext (transposePower_star b x.1)

/-- Transposition reverses products. -/
theorem transposeMap_mul_rev (x y : planeAlg.Elements) :
    transposeMap true (x * y) = transposeMap true y * transposeMap true x :=
  Subtype.ext (transpose_mul x.1 y.1)

/-- Two transpositions compose. -/
theorem transposeMap_transposeMap (a b : Bool) (x : planeAlg.Elements) :
    transposeMap a (transposeMap b x) = transposeMap (xor a b) x :=
  Subtype.ext (transposePower_transposePower a b x.1)

/-- Transposition is injective. -/
theorem transposeMap_injective (b : Bool) : Function.Injective (transposeMap b) := fun _ _ h =>
  Subtype.ext (transposePower_injective b (congrArg Subtype.val h))

/-- Transposition is normal. -/
theorem isNormalMap_transposeMap (b : Bool) :
    IsNormalMap fun x : planeAlg.Elements => ((transposeMap b x).1 : Space →L[ℂ] Space) :=
  isNormalMap_of_finiteDimensional (H := Space) (K := Space) ((transposePower b).comp
    (allOperators Space).toStarSubalgebra.subtype.toAlgHom.toLinearMap)
    fun x => norm_transposePower_le b x.1

/-- Transposition fixes the scalars. -/
theorem transposeMap_unitMap (b : Bool) (x : scalarAlgebra.Elements) :
    transposeMap b (unitMap planeAlg x) = unitMap planeAlg x :=
  (map_smul (transposeMap b) (value x) 1).trans (congrArg _ (transposeMap_one b))

/-- Transposition fixes both copies. -/
theorem transposeMap_turned (a b : Bool) (x : diag.toStarSubalgebra) :
    transposeMap a (turned b x) = turned b x := by
  cases a
  · rfl
  obtain ⟨h₁, h₂⟩ := mem_diag_iff.1 x.2
  refine Subtype.ext (mat_injective ((mat_op _).trans (Matrix.ext fun i j => ?_)))
  show mat (turn b x.1) j i = mat (turn b x.1) i j
  cases b
  · show mat x.1 j i = mat x.1 i j
    fin_cases i <;> fin_cases j <;> simp [h₁, h₂]
  · rw [mat_turn_true, Matrix.eta_fin_two (mat x.1), h₁, h₂, mirrorMatrix, Matrix.mul_fin_two,
      Matrix.mul_fin_two]
    fin_cases i <;> fin_cases j <;> simp <;> ring

/-- The two copies do not commute. -/
theorem turned_mul_turned_ne :
    turned true ⟨first, first_mem_diag⟩ * turned false ⟨first, first_mem_diag⟩ ≠
      turned false ⟨first, first_mem_diag⟩ * turned true ⟨first, first_mem_diag⟩ := fun h => by
  have h₀ : turn true first * first = first * turn true first := congrArg Subtype.val h
  have hf : mat first = !![1, 0; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [first]
  have h₁ := congrArg (fun a => mat a 0 1) h₀
  simp only [mat_mul, mat_turn_true, hf, mirrorMatrix, Matrix.mul_fin_two] at h₁
  norm_num at h₁

end AdditionalLemmas.TurnedDiagonal
