/-
The braiding of modules of a quantum group as the flip after the universal R-matrix.
-/
import Canon.QuantumGroup.RootVector
import Canon.QuantumGroup.WeightModule
import Canon.QuantumInvariant.WeightForm
import Canon.RootSystem.ReducedWord
import Mathlib.Algebra.Algebra.Tower
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# The flip after the universal R-matrix

On the tensor product of two modules of finite dimension and type 1 over a quantum group `U_q(𝔤)`
the universal R-matrix acts as an operator `R`, which is given by a formula.  The braiding of the
two modules is the map `v ⊗ w ↦ flip (R (v ⊗ w))`.  The library's `QuantumGroup.IsRMatrixBraiding`
describes this map by its properties.

## Main definitions

* `FurtherNotions.universalRMatrix C s V W w`: the operator `R` on `V ⊗ W`.
* `FurtherNotions.rMatrixBraiding C s V W w`: the braiding `V ⊗ W → W ⊗ V`.
-/

open scoped TensorProduct

open QuantumGroup

noncomputable section

namespace FurtherNotions

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type*} [Field k] (s : kˣ)
  (V W : Type*) [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [Module (Uq k (s ^ C.index) (RootDatum.rootLattice C)) V]
  [IsScalarTower k (Uq k (s ^ C.index) (RootDatum.rootLattice C)) V]
  [Module (Uq k (s ^ C.index) (RootDatum.rootLattice C)) W]
  [IsScalarTower k (Uq k (s ^ C.index) (RootDatum.rootLattice C)) W]

open Classical in
/-- The operator `1_x` on a module that is the direct sum of its weight spaces: the projection onto
the weight space of weight `x` along the sum of the others.  It is zero on a module in which these
two subspaces are not complementary. -/
def weightIdempotent (x : I → ℤ) : Module.End k V :=
  let X (y : I → ℤ) : Submodule k V :=
    weightSpace (s ^ C.index) (RootDatum.rootLattice C) V (C.weight y)
  if h : IsCompl (X x) (⨆ y : {y // y ≠ x}, X y) then (X x).projection _ h else 0

/-- The **universal R-matrix** of the quantum group `U_q(𝔤)` of a Cartan datum of finite type, as an
operator on the tensor product of two modules of finite dimension and type 1, where `q` is not a
root of unity.  For `𝔤 = sl₂` it is

`R = R₀ ∑ q ^ (n (n - 1) / 2) (q - q⁻¹) ^ n / [n]_q! E ^ n ⊗ F ^ n`,
`R₀ = ∑ q ^ (x y / 2) 1_x ⊗ 1_y`.

In general `R₀ = ∑ q ^ (x, y) 1_x ⊗ 1_y`, and in the place of the sum over `n` there is a product of
such sums, one for every positive root.  They stand in the order of the letters of `w`, a reduced
word of the longest element of the Weyl group.  The sum of a letter `i` has its root vectors `E_γ`,
`F_γ` in the place of `E`, `F`, and `q ^ (d i)` in the place of `q`.

Here `q = s ^ D`, where `D` is the determinant of the Cartan matrix, and `q ^ (x, y)` is
`s ^ (D (x, y))`.  A weight is the vector of its coordinates in the fundamental weights.

If `Δ` is the coproduct of `U_q(𝔤)` with `Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i`, then `R Δ(u) = Δᵒᵖ(u) R`.

See more: egno-tensor-categories p.217
See more: liu-peng-proof-labastida-marino p.8
Convention: for `sl₂`, where `D = 2`, `s` is the square root of `q` that Etingof et al. fix. Liu and Peng, whose formula is that for `sl_N`, write `q` for the square of this `q`. The root vectors are Lusztig's. Infinite sums and missing projections, which do not occur for the modules above, count as zero. -/
def universalRMatrix (w : {w : List I // C.IsLongestWord w}) : Module.End k (V ⊗[k] W) :=
  let q : kˣ := s ^ C.index
  (∑ᶠ p : (I → ℤ) × (I → ℤ), ((s ^ C.scaledWeightForm p.1 p.2 : kˣ) : k) •
      TensorProduct.map (weightIdempotent C s V p.1) (weightIdempotent C s W p.2)) *
    (List.ofFn fun r : Fin (w : List I).length =>
      let v : kˣ := q ^ C.d ((w : List I).get r)
      ∑ᶠ n : ℕ, ((v : k) ^ (n * (n - 1) / 2) * ((v : k) - (v⁻¹ : kˣ)) ^ n / qFactorial v n) •
        TensorProduct.map (Algebra.lsmul k k V (Uq.posRootVector k q C w r ^ n))
          (Algebra.lsmul k k W (Uq.negRootVector k q C w r ^ n))).prod

/-- The **braiding** `V ⊗ W → W ⊗ V` of two modules of finite dimension and type 1 over the quantum
group `U_q(𝔤)`: the map `v ⊗ w ↦ flip (R (v ⊗ w))`, where `R` is the universal R-matrix.  It does
not depend on the reduced word in the formula for `R`.

See more: egno-tensor-categories p.217
See more: egno-tensor-categories p.286
See more: liu-peng-proof-labastida-marino p.8 -/
def rMatrixBraiding (w : {w : List I // C.IsLongestWord w}) : V ⊗[k] W →ₗ[k] W ⊗[k] V :=
  (TensorProduct.comm k V W).toLinearMap ∘ₗ universalRMatrix C s V W w

end FurtherNotions

end
