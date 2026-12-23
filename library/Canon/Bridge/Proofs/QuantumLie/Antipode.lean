/-
The quantum group of a Cartan datum, read in the other part of the library through the antipode.
-/
import Canon.Bridge.Proofs.QuantumLie.Datum
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.QuantumGroup.Basic
import Canon.Other.Proofs.QuantumGroup.Hopf
import Mathlib.RingTheory.HopfAlgebra.Convolution

/-!
# The quantum group in the two parts of the library

The generators of the quantum group of the root lattice satisfy the same relations in the two
parts of the library, so there is a map `QuantumGroup.Uq.toOther` that matches them. The coproducts of the
two parts of the library differ by the exchange of the two factors and of `K` with its inverse; the antipode
after this map, `QuantumGroup.Uq.antiOther`, is the antihomomorphism through which modules are
passed from one library to the other as transposes.

## Main definitions

* `QuantumGroup.Uq.toOther`, `QuantumGroup.Uq.antiOther`.
-/

noncomputable section

namespace QuantumGroup

variable {I : Type*} (C : CartanDatum I) {k : Type*} [Field k] (q : kˣ)

/-- The Gaussian binomial coefficients of the two parts of the library agree. -/
theorem qBinom_eq_qBinomial {R : Type*} [CommRing R] (v : Rˣ) (n m : ℕ) :
    Canon.qBinom v n m = qBinomial v n m := by
  rw [← qBinomial_inv]
  induction n generalizing m with
  | zero => cases m <;> simp [Canon.qBinom, qBinomial]
  | succ n ih =>
    cases m with
    | zero => simp [Canon.qBinom, qBinomial]
    | succ m =>
      simp only [Canon.qBinom, qBinomial, ih, inv_zpow', neg_neg, neg_sub]

/-- The pairing of the root lattice with a simple root in the two parts of the library. -/
theorem pairing_rootLattice_eq (i : I) (μ : I →₀ ℤ) :
    (RootDatum.rootLattice C).pairing i μ =
      (C.toOther.d i : ℤ) * C.toOther.rootLattice.coroot i μ := by
  induction μ using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb, mul_add]
  | single j n =>
    simp [RootDatum.rootLattice, Canon.CartanDatum.rootLattice,
      Finsupp.linearCombination_single, mul_left_comm _ n, C.symm j i]

/-- The quantum Serre elements of the two parts of the library agree. -/
theorem qSerre_eq_quantumSerre {A : Type*} [Ring A] [Algebra k A] (x : I → A) (i j : I) :
    qSerre k (q ^ C.d i) (C.serreExp i j) (x i) (x j) = C.toOther.quantumSerre q x i j := by
  simp [qSerre, Canon.CartanDatum.quantumSerre, CartanDatum.serreExp, qBinom_eq_qBinomial]

namespace Uq

/-- The map of the free algebra that sends the generators to those of the other part of the library. -/
private def toOtherFree :
    FreeAlgebra k (I ⊕ I ⊕ (I →₀ ℤ)) →ₐ[k] Canon.QuantumGroup C.toOther.rootLattice q :=
  FreeAlgebra.lift k
    (Sum.elim Canon.QuantumGroup.E (Sum.elim Canon.QuantumGroup.F Canon.QuantumGroup.K))

/-- The value of `toOtherFree` on a generator of the first kind. -/
private theorem toOtherFree_in₀ (i : I) :
    toOtherFree C q (FreeAlgebra.ι k (Sum3.in₀ i)) = Canon.QuantumGroup.E i := by
  simp [toOtherFree, Sum3.in₀]

/-- The value of `toOtherFree` on a generator of the second kind. -/
private theorem toOtherFree_in₁ (i : I) :
    toOtherFree C q (FreeAlgebra.ι k (Sum3.in₁ i)) = Canon.QuantumGroup.F i := by
  simp [toOtherFree, Sum3.in₁]

/-- The value of `toOtherFree` on a generator of the third kind. -/
private theorem toOtherFree_in₂ (μ : I →₀ ℤ) :
    toOtherFree C q (FreeAlgebra.ι k (Sum3.in₂ μ)) = Canon.QuantumGroup.K μ := by
  simp [toOtherFree, Sum3.in₂]

/-- The defining relations hold in the other part of the library. -/
private theorem toOtherFree_rel {x y : FreeAlgebra k (I ⊕ I ⊕ (I →₀ ℤ))}
    (h : Rel k q (RootDatum.rootLattice C) x y) : toOtherFree C q x = toOtherFree C q y := by
  have hser : ∀ (f : I → FreeAlgebra k (I ⊕ I ⊕ (I →₀ ℤ))) (i j : I),
      toOtherFree C q (qSerre k (q ^ C.d i) (C.serreExp i j) (f i) (f j)) =
        C.toOther.quantumSerre q (fun l => toOtherFree C q (f l)) i j := fun f i j => by
    rw [qSerre_eq_quantumSerre, Canon.CartanDatum.map_quantumSerre]
  rcases h with ⟨rfl, rfl⟩ | ⟨μ, ν, rfl, rfl⟩ | ⟨μ, i, rfl, rfl⟩ | ⟨μ, i, rfl, rfl⟩ |
    ⟨i, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩
  · rw [toOtherFree_in₂, Canon.QuantumGroup.K_zero, map_one]
  · simp only [map_mul, toOtherFree_in₂, Canon.QuantumGroup.K_mul_K]
  · simp only [map_mul, map_smul, toOtherFree_in₀, toOtherFree_in₂, pairing_rootLattice_eq,
      Canon.QuantumGroup.K_mul_E]
  · simp only [map_mul, map_smul, toOtherFree_in₁, toOtherFree_in₂, pairing_rootLattice_eq,
      Canon.QuantumGroup.K_mul_F]
  · simp only [map_mul, map_sub, map_smul, toOtherFree_in₀, toOtherFree_in₁, toOtherFree_in₂,
      Canon.QuantumGroup.E_mul_F_self, Canon.QuantumGroup.Ki_eq]
    simp [RootDatum.rootLattice, Canon.CartanDatum.rootLattice]
  · simp only [map_mul, map_sub, map_zero, toOtherFree_in₀, toOtherFree_in₁,
      Canon.QuantumGroup.E_mul_F_of_ne hij, sub_self]
  · rw [hser fun l => FreeAlgebra.ι k (Sum3.in₀ l), map_zero]
    simpa only [toOtherFree_in₀] using Canon.QuantumGroup.quantumSerre_E hij
  · rw [hser fun l => FreeAlgebra.ι k (Sum3.in₁ l), map_zero]
    simpa only [toOtherFree_in₁] using Canon.QuantumGroup.quantumSerre_F hij

/-- The map to the quantum group of the other part of the library that matches the generators. -/
def toOther :
    Uq k q (RootDatum.rootLattice C) →ₐ[k] Canon.QuantumGroup C.toOther.rootLattice q :=
  RingQuot.liftAlgHom k ⟨toOtherFree C q, fun _ _ => toOtherFree_rel C q⟩

/-- The image of `E_i`. -/
@[simp]
theorem toOther_E (i : I) :
    toOther C q (E k q (RootDatum.rootLattice C) i) = Canon.QuantumGroup.E i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (toOtherFree_in₀ C q i)

/-- The image of `F_i`. -/
@[simp]
theorem toOther_F (i : I) :
    toOther C q (F k q (RootDatum.rootLattice C) i) = Canon.QuantumGroup.F i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (toOtherFree_in₁ C q i)

/-- The image of `K_μ`. -/
@[simp]
theorem toOther_K (μ : I →₀ ℤ) :
    toOther C q (K k q (RootDatum.rootLattice C) μ) = Canon.QuantumGroup.K μ :=
  (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (toOtherFree_in₂ C q μ)

/-- The antipode of the other part of the library after the map that matches the generators. -/
def antiOther :
    Uq k q (RootDatum.rootLattice C) →ₗ[k] Canon.QuantumGroup C.toOther.rootLattice q :=
  (HopfAlgebra.antipode k).comp (toOther C q).toLinearMap

/-- The map `antiOther` reverses products. -/
theorem antiOther_mul (x y : Uq k q (RootDatum.rootLattice C)) :
    antiOther C q (x * y) = antiOther C q y * antiOther C q x := by
  simp [antiOther, HopfAlgebra.antipode_mul_antidistrib]

/-- The map `antiOther` keeps the unit. -/
@[simp]
theorem antiOther_one : antiOther C q (1 : Uq k q (RootDatum.rootLattice C)) = 1 := by
  simp [antiOther]

/-- The image of `E_i` under `antiOther`. -/
@[simp]
theorem antiOther_E (i : I) :
    antiOther C q (E k q (RootDatum.rootLattice C) i) =
      -(Canon.QuantumGroup.E i * Canon.QuantumGroup.K (-Finsupp.single i 1)) := by
  rw [antiOther, LinearMap.comp_apply, AlgHom.toLinearMap_apply, toOther_E,
    Canon.QuantumGroup.antipode_E]
  rfl

/-- The image of `F_i` under `antiOther`. -/
@[simp]
theorem antiOther_F (i : I) :
    antiOther C q (F k q (RootDatum.rootLattice C) i) =
      -(Canon.QuantumGroup.K (Finsupp.single i 1) * Canon.QuantumGroup.F i) := by
  rw [antiOther, LinearMap.comp_apply, AlgHom.toLinearMap_apply, toOther_F,
    Canon.QuantumGroup.antipode_F]
  rfl

/-- The image of `K_μ` under `antiOther`. -/
@[simp]
theorem antiOther_K (μ : I →₀ ℤ) :
    antiOther C q (K k q (RootDatum.rootLattice C) μ) = Canon.QuantumGroup.K (-μ) := by
  simp [antiOther]

/-- The map `antiOther` is surjective: its image contains the generators and is closed under
products. -/
theorem antiOther_surjective : Function.Surjective (antiOther C q) := by
  intro y
  have hy : y ∈ Algebra.adjoin k
      (Set.range (Canon.QuantumGroup.E (R := C.toOther.rootLattice) (q := q)) ∪
        Set.range Canon.QuantumGroup.F ∪ Set.range Canon.QuantumGroup.K) := by
    rw [Canon.QuantumGroup.adjoin_generators]; trivial
  induction hy using Algebra.adjoin_induction with
  | mem a ha =>
    rcases ha with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨γ, rfl⟩
    · refine ⟨-(K k q (RootDatum.rootLattice C) (-Finsupp.single i 1) *
        E k q (RootDatum.rootLattice C) i), ?_⟩
      simp [antiOther_mul, mul_assoc, Canon.QuantumGroup.K_mul_K]
    · refine ⟨-(F k q (RootDatum.rootLattice C) i *
        K k q (RootDatum.rootLattice C) (Finsupp.single i 1)), ?_⟩
      simp [antiOther_mul, ← mul_assoc, Canon.QuantumGroup.K_mul_K]
    · exact ⟨K k q (RootDatum.rootLattice C) (-γ), by simp⟩
  | algebraMap c => exact ⟨c • 1, by simp [Algebra.algebraMap_eq_smul_one]⟩
  | add a b _ _ ha hb =>
    obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, rfl⟩ := hb
    exact ⟨a + b, map_add _ a b⟩
  | mul a b _ _ ha hb =>
    obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, rfl⟩ := hb
    exact ⟨b * a, antiOther_mul C q b a⟩

end Uq

end QuantumGroup
