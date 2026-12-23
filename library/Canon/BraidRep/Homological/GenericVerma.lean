import Canon.Lemmas.LawrenceKrammer.QuantumParameters
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.QuantumGroup.RootLatticePresentation
import Canon.Hopf.TensorPowerRep
import Canon.QuantumGroup.Hopf
import Canon.LinearAlgebra.TensorPowerSite
import Canon.QuantumGroup.CartanSlTwo
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The generic Verma module of quantum `sl₂` and its braiding

Let `q` and `s` be units of a field `k`, standing for `e^ħ` and `e^(ħλ)`.  The generic Verma
module of Jackson and Kerler is the space `V` with basis `v_0, v_1, …` on which `E` lowers the
index with coefficient one, `K v_j = s q^(-2j) v_j` and `F v_j = [j+1]_q [λ-j]_q v_(j+1)`.  It is
the Verma module of highest weight `s` when no coefficient of `F` vanishes, as for generic `q`
and `s`; for the other weights it is its dual.  The tensor powers of `V` are modules through the
coproduct of `U = U_q(sl₂)`, and the universal R-matrix gives an operator on `V ⊗ V`, normalised
to fix `v_0 ⊗ v_0`.

The highest weight spaces are modules over the ring `ℤ[q^{±1}, s^{±1}]` of Laurent polynomials, in
the tensor powers of the free module with basis `v_0, v_1, …`; over a field they are recovered by
extension of scalars.

## Main definitions

* `QuantumGroup.GenericVerma.rep q s`: the action of `U` on `V = ℕ →₀ k`.
* `QuantumGroup.GenericVerma.powRep q s n`: the action of `U` on `V^{⊗n}`.
* `QuantumGroup.GenericVerma.braiding q s`: the normalised R-matrix followed by the flip.
* `QuantumGroup.GenericVerma.commutant q s n`: the endomorphisms of the module `V^{⊗n}`.
* `QuantumGroup.GenericVerma.weightOperator q s n`: the action of `K` on `V^{⊗n}`.
* `QuantumGroup.GenericVerma.level k n l`: the vectors `l` steps below the top of `V^{⊗n}`.
* `QuantumGroup.GenericVerma.highest n l`: the highest weight space `W_{n,l}` over
  `ℤ[q^{±1}, s^{±1}]`.
* `QuantumGroup.GenericVerma.highestBaseChange q s n l`: its extension of scalars to a field.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace GenericVerma

noncomputable section

variable {k : Type*} [Field k] (q s : kˣ)

/-- The scalar `[j+1]_q [λ-j]_q = [j+1]_q (s q^(-j) - s⁻¹ q^j) / (q - q⁻¹)` by which `F` maps
`v_j` to `v_(j+1)`, and by which `E F` multiplies `v_j`. -/
def lowerCoeff (j : ℕ) : k :=
  qInt q ((j : ℤ) + 1) * ((s : k) * ((q ^ (-(j : ℤ)) : kˣ) : k) -
    ((s⁻¹ : kˣ) : k) * ((q ^ (j : ℤ) : kˣ) : k)) / ((q : k) - ((q⁻¹ : kˣ) : k))

/-- The operator `E v_(j+1) = v_j`, with `E v_0 = 0`. -/
def opE : Module.End k (ℕ →₀ k) :=
  Finsupp.linearCombination k fun j => if j = 0 then 0 else Finsupp.single (j - 1) (1 : k)

/-- The operator `F v_j = lowerCoeff j • v_(j+1)`. -/
def opF : Module.End k (ℕ →₀ k) :=
  Finsupp.linearCombination k fun j => lowerCoeff q s j • Finsupp.single (j + 1) (1 : k)

/-- The operator that multiplies every basis vector `v_j` by the scalar `c j`. -/
def opDiag (c : ℕ → k) : Module.End k (ℕ →₀ k) :=
  Finsupp.linearCombination k fun j => c j • Finsupp.single j (1 : k)

theorem opE_single_zero : opE (k := k) (Finsupp.single 0 1) = 0 := by
  rw [opE, Finsupp.linearCombination_single, one_smul, if_pos rfl]

theorem opE_single_succ (j : ℕ) :
    opE (k := k) (Finsupp.single (j + 1) 1) = Finsupp.single j 1 := by
  rw [opE, Finsupp.linearCombination_single, one_smul, if_neg j.succ_ne_zero, Nat.add_sub_cancel]

theorem opF_single (j : ℕ) :
    opF q s (Finsupp.single j 1) = lowerCoeff q s j • Finsupp.single (j + 1) 1 := by
  rw [opF, Finsupp.linearCombination_single, one_smul]

theorem opDiag_single (c : ℕ → k) (j : ℕ) :
    opDiag c (Finsupp.single j 1) = c j • Finsupp.single j 1 := by
  rw [opDiag, Finsupp.linearCombination_single, one_smul]

/-- Two operators on `V` that agree on the basis vectors are equal. -/
theorem end_ext {f g : Module.End k (ℕ →₀ k)}
    (h : ∀ j, f (Finsupp.single j 1) = g (Finsupp.single j 1)) : f = g :=
  Finsupp.lhom_ext' fun j => LinearMap.ext_ring (h j)

/-- The operator `K v_j = s q^(-2j) v_j`, an automorphism. -/
def opK : (Module.End k (ℕ →₀ k))ˣ where
  val := opDiag fun j => ((s * q ^ (-2 * (j : ℤ)) : kˣ) : k)
  inv := opDiag fun j => (((s * q ^ (-2 * (j : ℤ)))⁻¹ : kˣ) : k)
  val_inv := end_ext fun j => by
    rw [Module.End.mul_apply, opDiag_single, map_smul, opDiag_single, smul_smul,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul, Module.End.one_apply]
  inv_val := end_ext fun j => by
    rw [Module.End.mul_apply, opDiag_single, map_smul, opDiag_single, smul_smul,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul, Module.End.one_apply]

/-- `K E K⁻¹ = q² E` on `V`. -/
theorem opK_opE :
    (opK q s : Module.End k (ℕ →₀ k)) * opE * (((opK q s)⁻¹ :
        (Module.End k (ℕ →₀ k))ˣ) : Module.End k (ℕ →₀ k)) =
      ((q ^ (2 : ℤ) : kˣ) : k) • opE := end_ext fun j => by
  simp only [opK, Units.inv_mk, Module.End.mul_apply, LinearMap.smul_apply, opDiag_single,
    map_smul]
  rcases j with _ | j
  · simp [opE_single_zero]
  · rw [opE_single_succ, opDiag_single, smul_smul]
    congr 1
    rw [← Units.val_mul, mul_inv, mul_mul_mul_comm, inv_mul_cancel, one_mul, ← zpow_neg,
      ← zpow_add]
    congr 2
    push_cast
    ring

/-- `K F K⁻¹ = q⁻² F` on `V`. -/
theorem opK_opF :
    (opK q s : Module.End k (ℕ →₀ k)) * opF q s * (((opK q s)⁻¹ :
        (Module.End k (ℕ →₀ k))ˣ) : Module.End k (ℕ →₀ k)) =
      ((q ^ (-2 : ℤ) : kˣ) : k) • opF q s := end_ext fun j => by
  simp only [opK, Units.inv_mk, Module.End.mul_apply, LinearMap.smul_apply, opDiag_single,
    map_smul, opF_single, smul_smul]
  congr 1
  have h : (s * q ^ (-2 * (j : ℤ)))⁻¹ * (s * q ^ (-2 * ((j + 1 : ℕ) : ℤ))) = q ^ (-2 : ℤ) := by
    rw [mul_inv, mul_mul_mul_comm, inv_mul_cancel, one_mul, ← zpow_neg, ← zpow_add]
    congr 1
    push_cast
    ring
  rw [← h]
  push_cast
  ring

/-- The difference of two consecutive products `E F` is `(K - K⁻¹) / (q - q⁻¹)`. -/
theorem lowerCoeff_succ_sub (j : ℕ) :
    lowerCoeff q s (j + 1) - lowerCoeff q s j =
      ((q : k) - ((q⁻¹ : kˣ) : k))⁻¹ * (((s * q ^ (-2 * ((j : ℤ) + 1)) : kˣ) : k) -
        (((s * q ^ (-2 * ((j : ℤ) + 1)))⁻¹ : kˣ) : k)) := by
  have h1 := sub_inv_mul_qInt q ((j : ℤ) + 1 + 1)
  have h2 := sub_inv_mul_qInt q ((j : ℤ) + 1)
  simp only [lowerCoeff]
  simp only [Units.val_zpow_eq_zpow_val, Units.val_mul, Units.val_inv_eq_inv_val, Nat.cast_add,
    Nat.cast_one, zpow_add₀ q.ne_zero, zpow_one, zpow_neg, neg_mul, two_mul]
    at h1 h2 ⊢
  by_cases hd : (q : k) - (q : k)⁻¹ = 0
  · simp [hd]
  generalize qInt q ((j : ℤ) + 1 + 1) = A at h1 ⊢
  generalize qInt q ((j : ℤ) + 1) = B at h2 ⊢
  have hx : (q : k) ^ (j : ℤ) ≠ 0 := zpow_ne_zero _ q.ne_zero
  generalize (q : k) ^ (j : ℤ) = x at h1 h2 hx ⊢
  have hq := q.ne_zero
  have hs := s.ne_zero
  have hd2 : (q : k) ^ 2 - 1 ≠ 0 := by
    intro h
    apply hd
    field_simp
    linear_combination h
  apply mul_left_cancel₀ hd
  field_simp at h1 h2 ⊢
  apply mul_left_cancel₀ hd2
  linear_combination ((s : k) ^ 2 - x ^ 2 * (q : k) ^ 2) * h1 -
    ((q : k) ^ 2 * (s : k) ^ 2 - x ^ 2 * (q : k) ^ 2) * h2

/-- `E F - F E = (K - K⁻¹) / (q - q⁻¹)` on `V`. -/
theorem opE_opF :
    opE * opF q s - opF q s * opE =
      ((q : k) - ((q⁻¹ : kˣ) : k))⁻¹ • ((opK q s : Module.End k (ℕ →₀ k)) -
        (((opK q s)⁻¹ : (Module.End k (ℕ →₀ k))ˣ) : Module.End k (ℕ →₀ k))) :=
  end_ext fun j => by
  simp only [opK, Units.inv_mk, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply,
    opDiag_single, opF_single, map_smul, opE_single_succ, ← sub_smul, smul_smul]
  rcases j with _ | j
  · rw [opE_single_zero, map_zero, sub_zero]
    congr 1
    simp [lowerCoeff, qInt, div_eq_inv_mul]
  · rw [opE_single_succ, opF_single, ← sub_smul]
    congr 1
    exact_mod_cast lowerCoeff_succ_sub q s j

/-- The diagonal entry of the Cartan matrix of `𝔰𝔩₂` is `2`. -/
theorem slTwo_cartan : ∀ i j : Fin 1, CartanDatum.slTwo.cartan i j = 2 := fun i j => by
  obtain rfl : i = j := Subsingleton.elim _ _
  exact CartanDatum.slTwo.cartan_diag i

/-- The symmetrizer of `𝔰𝔩₂` is `1`. -/
theorem slTwo_d : ∀ i : Fin 1, CartanDatum.slTwo.d i = 1 := fun _ => rfl

/-- The generic Verma module of Jackson and Kerler: the space `V = ℕ →₀ k`, whose basis vector
`v_j` is `Finsupp.single j 1`, with `K v_j = s q^(-2j) v_j`, `E v_j = v_(j-1)`, `E v_0 = 0` and
`F v_j = [j+1]_q (s q^(-j) - s⁻¹ q^j) / (q - q⁻¹) v_(j+1)`, as a homomorphism of algebras from
`U`, the quantum group of type `A₁` over `k` at `q` with torus the root lattice, to the
endomorphisms of `V`.  The divided powers `(q - q⁻¹)^n / [n]_q! F^n` then have coefficients in
the ring generated by `q^{±1}` and `s^{±1}`.

See more: jackson-kerler-lkb-representations-braid p.6
See more: jackson-kerler-lkb-representations-braid p.7
Convention: `q`, `s` are units of a field `k`, for `e^ħ`, `e^(ħλ)` (generic: algebraically independent), `K` is `e^(ħH)`, and the algebra is `U_q(sl₂)` over `k`, which the divided powers generate when `q` is no root of unity; for `q² = 1`, outside the domain, division by zero gives `F = 0`. -/
def rep : Uq k q (RootDatum.rootLattice CartanDatum.slTwo) →ₐ[k] Module.End k (ℕ →₀ k) :=
  Uq.liftRootLattice (fun _ => opE) (fun _ => opF q s) (fun _ => opK q s) (fun _ _ => rfl)
    (fun i j => by
      rw [slTwo_cartan i j, slTwo_d, pow_one]
      exact opK_opE q s)
    (fun i j => by
      rw [slTwo_cartan i j, slTwo_d, pow_one]
      exact opK_opF q s)
    (fun i => by
      rw [slTwo_d, pow_one]
      exact opE_opF q s)
    (fun i j h => absurd (Subsingleton.elim i j) h)
    (fun i j h => absurd (Subsingleton.elim i j) h)
    (fun i j h => absurd (Subsingleton.elim i j) h)

/-- The module structure of `U_q(sl₂)` on the tensor power `V^{⊗n}` of the generic Verma
module: the tensor power of `rep q s`, so that an element acts through the iterated coproduct,
`K` by `K ⊗ ⋯ ⊗ K`, `E` by the sum over `i` of `1 ⊗ ⋯ ⊗ 1 ⊗ E ⊗ K ⊗ ⋯ ⊗ K` with `E` at the place
`i`, and `F` by the sum of `K⁻¹ ⊗ ⋯ ⊗ K⁻¹ ⊗ F ⊗ 1 ⊗ ⋯ ⊗ 1`.

See more: jackson-kerler-lkb-representations-braid p.8
See more: jackson-kerler-lkb-representations-braid p.7
Convention: the coproduct is that of `Uq.hopfAlgebra`, `Δ E = E ⊗ K + 1 ⊗ E`, `Δ F = F ⊗ 1 + K⁻¹ ⊗ F`, as in the source; for `n = 0` the action is the counit; tensor factors are numbered from 0, from the left. -/
def powRep (n : ℕ) :
    Uq k q (RootDatum.rootLattice CartanDatum.slTwo) →ₐ[k] Module.End k (⨂[k]^n (ℕ →₀ k)) :=
  Hopf.tensorPowerRep (rep q s) n

/-- The sum `∑_{m ≤ a} q^(m(m-1)/2) (q - q⁻¹)^m / [m]_q! E^m v_a ⊗ F^m v_b`, extended linearly
from the pairs of basis vectors.  As `E^m v_a = 0` for `m > a`, it is the value of the series
`∑_m q^(m(m-1)/2) (q - q⁻¹)^m / [m]_q! E^m ⊗ F^m` on `v_a ⊗ v_b`. -/
def quasiR : Module.End k ((ℕ →₀ k) ⊗[k] (ℕ →₀ k)) :=
  (Finsupp.basisSingleOne.tensorProduct Finsupp.basisSingleOne).constr k fun p =>
    ∑ m ∈ Finset.range (p.1 + 1),
      ((q : k) ^ (m * (m - 1) / 2) * ((q : k) - ((q⁻¹ : kˣ) : k)) ^ m / qFactorial q m) •
        ((rep q s (Uq.E k q _ 0) ^ m) (Finsupp.single p.1 1) ⊗ₜ[k]
          (rep q s (Uq.F k q _ 0) ^ m) (Finsupp.single p.2 1))

/-- The factor `q^(H ⊗ H / 2)` of the R-matrix divided by its value at `v_0 ⊗ v_0`: with
`H v_a = (λ - 2a) v_a` and `s = q^λ` it multiplies `v_a ⊗ v_b` by `s^(-(a+b)) q^(2ab)`. -/
def cartanFactor : Module.End k ((ℕ →₀ k) ⊗[k] (ℕ →₀ k)) :=
  (Finsupp.basisSingleOne.tensorProduct Finsupp.basisSingleOne).constr k fun p =>
    ((s ^ (-((p.1 : ℤ) + p.2)) * q ^ (2 * (p.1 : ℤ) * p.2) : kˣ) : k) •
      (Finsupp.single p.1 1 ⊗ₜ[k] Finsupp.single p.2 1)

/-- The normalised braiding `Ř = c (P ∘ R)` of the Verma module with itself: the universal
R-matrix `R = q^(H ⊗ H / 2) ∑_m q^(m(m-1)/2) (q - q⁻¹)^m / [m]_q! E^m ⊗ F^m` acts on `V ⊗ V`
first, then the flip `P (y ⊗ z) = z ⊗ y`, and the scalar `c` is the one for which `v_0 ⊗ v_0` is
fixed.  The series is a finite sum on every vector, as `E` is locally nilpotent, and
`c q^(H ⊗ H / 2)` multiplies `v_a ⊗ v_b` by `s^(-(a+b)) q^(2ab)`, since `H v_a = (λ - 2a) v_a`
with `s = q^λ` and `c = q^(-λ²/2)`.

See more: jackson-kerler-lkb-representations-braid p.6
See more: jackson-kerler-lkb-representations-braid p.5
Convention: `q^(λ²/2)` never appears, as it is cancelled by `c`; `q` is meant not to be a root of unity; where `[m]_q!` vanishes, outside the source, division by zero drops the term. -/
def braiding : Module.End k ((ℕ →₀ k) ⊗[k] (ℕ →₀ k)) :=
  (TensorProduct.comm k (ℕ →₀ k) (ℕ →₀ k)).toLinearMap ∘ₗ cartanFactor q s ∘ₗ quasiR q s

/-- The action of the generator `K` of `U` on `V^{⊗n}`, the operator `K ⊗ ⋯ ⊗ K`, which
multiplies `v_(j_1) ⊗ ⋯ ⊗ v_(j_n)` by `s^n q^(-2 (j_1 + ⋯ + j_n))`.

See more: jackson-kerler-lkb-representations-braid p.8 -/
def weightOperator (n : ℕ) : Module.End k (⨂[k]^n (ℕ →₀ k)) :=
  powRep q s n (Uq.K k q _ (Finsupp.single 0 1))

/-- The endomorphisms of the `U`-module `V^{⊗n}`: the linear maps that commute with the action of
every element of `U`, a subalgebra.

See more: standard textbooks -/
def commutant (n : ℕ) : Subalgebra k (Module.End k (⨂[k]^n (ℕ →₀ k))) :=
  Subalgebra.centralizer k (Set.range (powRep q s n))

variable (k) in
/-- The space of the vectors `l` steps below the top of `V^{⊗n}`: the span of the
`v_(j_1) ⊗ ⋯ ⊗ v_(j_n)` with `j_1 + ⋯ + j_n = l`, all of which `K` multiplies by `s^n q^(-2l)`.

See more: jackson-kerler-lkb-representations-braid p.10
Convention: given as the span, which for the generic `q` and `s` of the source is the eigenspace of `K` for `s^n q^(-2l)`; over any field. -/
def level (n l : ℕ) : Submodule k (⨂[k]^n (ℕ →₀ k)) :=
  Submodule.span k ((fun j : Fin n → ℕ =>
    PiTensorProduct.tprod k fun i => Finsupp.single (j i) (1 : k)) '' {j | ∑ i, j i = l})

/-- The ring `ℤ[q^{±1}, s^{±1}]` of Laurent polynomials, the group ring of `ℤ × ℤ`: `q` is the
group element `(1, 0)` and `s` the group element `(0, 1)`. -/
abbrev Laurent : Type :=
  MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))

/-- The operator `E` on the tensor power over `ℤ[q^{±1}, s^{±1}]` of the free module with basis
`v_0, v_1, …`: the sum over `i` of `1 ⊗ ⋯ ⊗ 1 ⊗ E ⊗ K ⊗ ⋯ ⊗ K` with `E` at the place `i`, where
`E v_j = v_(j-1)`, `E v_0 = 0` and `K v_j = s q^(-2j) v_j`. -/
def laurentE (n : ℕ) : Module.End Laurent (⨂[Laurent]^n (ℕ →₀ Laurent)) :=
  ∑ i : Fin n, PiTensorProduct.map fun m =>
    if m < i then LinearMap.id
    else if m = i then
      Finsupp.linearCombination Laurent fun j => if j = 0 then 0 else Finsupp.single (j - 1) 1
    else
      Finsupp.linearCombination Laurent fun j : ℕ =>
        Finsupp.single j (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (-2 * (j : ℤ), 1)))

/-- The highest weight space `W_{n,l}`, a module over `ℤ[q^{±1}, s^{±1}]`.  In the tensor power
`V^{⊗n}` over this ring of the free module `V` with basis `v_0, v_1, …`, it consists of the vectors
that `E` kills in the weight space of `s^n q^(-2l)`, the span of the `v_(j_1) ⊗ ⋯ ⊗ v_(j_n)` with
`j_1 + ⋯ + j_n = l`.

See more: jackson-kerler-lkb-representations-braid p.10
See more: jackson-kerler-lkb-representations-braid p.8 -/
def highest (n l : ℕ) : Submodule Laurent (⨂[Laurent]^n (ℕ →₀ Laurent)) :=
  Submodule.span Laurent ((fun j : Fin n → ℕ =>
    PiTensorProduct.tprod Laurent fun i => Finsupp.single (j i) (1 : Laurent)) ''
      {j | ∑ i, j i = l}) ⊓ LinearMap.ker (laurentE n)

/-- The map from the tensor power over `ℤ[q^{±1}, s^{±1}]` to the tensor power over `k` that
evaluates the coefficients of the `v_(j_1) ⊗ ⋯ ⊗ v_(j_n)` at the units `q` and `s` of `k`. -/
def evalPower (n : ℕ) :
    (⨂[Laurent]^n (ℕ →₀ Laurent)) →ₛₗ[LawrenceKrammer.laurentEval q s] (⨂[k]^n (ℕ →₀ k)) :=
  (Basis.piTensorProduct fun _ : Fin n => Finsupp.basisSingleOne).repr.symm.toLinearMap.comp
    ((Finsupp.mapRange.linearMap (LawrenceKrammer.laurentEval q s).toSemilinearMap).comp
      (Basis.piTensorProduct fun _ : Fin n => Finsupp.basisSingleOne).repr.toLinearMap)

/-- The extension of scalars of the highest weight space `W_{n,l}` from `ℤ[q^{±1}, s^{±1}]` to a
field `k` with given units `q` and `s`, as a subspace of `V^{⊗n}` over `k`: the span of the images
of the vectors of `W_{n,l}`.

See more: jackson-kerler-lkb-representations-braid p.15
See more: jackson-kerler-lkb-representations-braid p.10
Convention: `k` is any field and `q`, `s` are any units of it; in the source `k = ℚ(q, s)`. -/
def highestBaseChange (n l : ℕ) : Submodule k (⨂[k]^n (ℕ →₀ k)) :=
  Submodule.span k (evalPower q s n '' highest n l)

end

end GenericVerma

end QuantumGroup
