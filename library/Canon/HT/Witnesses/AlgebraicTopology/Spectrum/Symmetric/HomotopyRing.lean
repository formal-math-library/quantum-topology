import Canon.AlgebraicTopology.Spectrum.Symmetric.HomotopyRing
import Mathlib.Topology.Instances.Matrix

open CategoryTheory

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.HomotopyRing

/-- `J(i, j)`: real `j × i` matrices, the linear maps `ℝⁱ → ℝʲ`. -/
abbrev MatHom (i j : ℕ) : Type := Matrix (Fin j) (Fin i) ℝ

instance (i j : ℕ) : CompactlyGeneratedSpace (MatHom i j) :=
  inferInstanceAs (CompactlyGeneratedSpace (Fin j → Fin i → ℝ))

/-- The T-category with objects `ℕ`, `J(i, j)` the linear maps `ℝⁱ → ℝʲ` as matrices with the
Euclidean topology, based at `0`, composition given by the matrix product `g * f`, and units
the identity matrices.
See more: Schwede, Symmetric spectra, Definition 7.39, p. 169. -/
def matrixTCategory : BasedTopCategory.{0} where
  ob := ℕ
  Hom := MatHom
  top _ _ := inferInstance
  cg _ _ := inferInstance
  wh _ _ _ f := (isCompact_range f.continuous).isClosed
  base _ _ := 0
  comp f g := g * f
  kcont_comp _ _ _ _ f := (continuous_snd.matrix_mul continuous_fst).comp f.continuous
  base_comp g := Matrix.mul_zero g
  comp_base f := Matrix.zero_mul f
  id _ := 1
  id_comp f := Matrix.mul_one f
  comp_id f := Matrix.one_mul f
  assoc f g h := (Matrix.mul_assoc h g f).symm

/-- `J(1, 1) = ℝ` is not a point: the unit `1` of `ℝ¹` is not the basepoint `0`. -/
theorem matrixTCategory_id_ne_base : matrixTCategory.id (1 : ℕ) ≠
    matrixTCategory.base (1 : ℕ) (1 : ℕ) :=
  one_ne_zero (α := Matrix (Fin 1) (Fin 1) ℝ)

end HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.HomotopyRing
