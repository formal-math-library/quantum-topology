/-
The universal pairing along a surface by the formula on linear combinations.
-/
import Canon.Lemmas.UniversalPairing.WellDefined

/-!
# The formula of the universal pairing

The universal pairing along `S` is introduced by its formula on linear combinations of manifolds:
the combinations with coefficients `a i` and `b j` pair to the combination of the glued manifolds
with coefficients `a i * conj (b j)`.  The library has sesquilinear forms with prescribed values on
single manifolds.  The two agree, and the formula defines exactly one pairing.

## Main results

* `Checks.PairingFormula.isUniversalPairing_iff`
* `Checks.PairingFormula.existsUnique_hasFormula`
-/

open BordismB
open scoped ComplexConjugate

namespace Checks.PairingFormula

variable {m : ℕ} {S : ClosedOrientedManifold m}

/-- The map `g` of pairs of linear combinations of manifolds bounded by `S` is given by the formula:
`∑ a i • A i` and `∑ b j • B j` go to the sum of the manifolds `X i j`, which are `A i` glued to the
reverse of `B j` along `S`, with the coefficients `a i * conj (b j)`. -/
def HasFormula (S : ClosedOrientedManifold m)
    (g : (SigmaManifold.Class S →₀ ℂ) → (SigmaManifold.Class S →₀ ℂ) → (DiffeoClass (m + 1) →₀ ℂ)) :
    Prop :=
  ∀ (k l : ℕ) (a : Fin k → ℂ) (b : Fin l → ℂ) (A : Fin k → SigmaManifold S)
    (B : Fin l → SigmaManifold S) (X : Fin k → Fin l → ClosedOrientedManifold (m + 1)),
    (∀ i j, (A i).IsUnion (B j) (X i j)) →
      g (∑ i, Finsupp.single (SigmaManifold.Class.mk (A i)) (a i))
          (∑ j, Finsupp.single (SigmaManifold.Class.mk (B j)) (b j)) =
        ∑ i, ∑ j, Finsupp.single (DiffeoClass.mk (X i j)) (a i * conj (b j))

/-- A sesquilinear form is the universal pairing along `S` exactly when it is given by the
formula. -/
theorem isUniversalPairing_iff {f : (SigmaManifold.Class S →₀ ℂ) →ₗ[ℂ]
    (SigmaManifold.Class S →₀ ℂ) →ₛₗ[starRingEnd ℂ] (DiffeoClass (m + 1) →₀ ℂ)} :
    IsUniversalPairing S f ↔ HasFormula S fun x y => f x y := by
  constructor
  · intro hf k l a b A B X hX
    have h (i : Fin k) (j : Fin l) : f (Finsupp.single (SigmaManifold.Class.mk (A i)) (a i))
        (Finsupp.single (SigmaManifold.Class.mk (B j)) (b j)) =
          Finsupp.single (DiffeoClass.mk (X i j)) (a i * conj (b j)) := by
      rw [← Finsupp.smul_single_one, ← Finsupp.smul_single_one (SigmaManifold.Class.mk (B j))]
      simp only [map_smul, map_smulₛₗ, LinearMap.smul_apply, hf _ _ _ (hX i j)]
      rw [smul_smul, Finsupp.smul_single_one, mul_comm]
    simp only [map_sum, LinearMap.sum_apply, h]
    exact Finset.sum_comm
  · intro hf A B X hX
    simpa using hf 1 1 1 1 (fun _ => A) (fun _ => B) (fun _ _ => X) fun _ _ => hX

/-- Every linear combination of classes is a finite sum of multiples of manifolds. -/
theorem exists_eq_sum (x : SigmaManifold.Class S →₀ ℂ) :
    ∃ (k : ℕ) (a : Fin k → ℂ) (A : Fin k → SigmaManifold S),
      x = ∑ i, Finsupp.single (SigmaManifold.Class.mk (A i)) (a i) := by
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, rfl⟩
  | add x y hx hy =>
    obtain ⟨k, a, A, rfl⟩ := hx
    obtain ⟨l, b, B, rfl⟩ := hy
    exact ⟨k + l, Fin.append a b, Fin.append A B, by simp [Fin.sum_univ_add]⟩
  | single c a =>
    obtain ⟨A, rfl⟩ : ∃ A, SigmaManifold.Class.mk A = c := Quotient.exists_rep c
    exact ⟨1, fun _ => a, fun _ => A, by simp⟩

/-- **The formula defines exactly one pairing.** -/
theorem existsUnique_hasFormula (S : ClosedOrientedManifold m) : ∃! g, HasFormula S g := by
  obtain ⟨f, hf, -⟩ := existsUnique_isUniversalPairing S
  refine ⟨fun x y => f x y, isUniversalPairing_iff.1 hf, fun g hg => ?_⟩
  funext x y
  obtain ⟨k, a, A, rfl⟩ := exists_eq_sum x
  obtain ⟨l, b, B, rfl⟩ := exists_eq_sum y
  choose X hX using fun i j => SigmaManifold.exists_isUnion (A i) (B j)
  exact (hg k l a b A B X hX).trans (isUniversalPairing_iff.1 hf k l a b A B X hX).symm

end Checks.PairingFormula
