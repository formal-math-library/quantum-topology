/-
The twisted restriction of a p-DG module as a tensor product with a bimodule.
-/
import Canon.Algebra.PDG.Restrict

/-!
# The twisted restriction is a tensor product

For a twist `c` along `φ : B → A` the functor `PDG.twistedBimoduleTensor` is the tensor product over
`A` with the bimodule `A` on which `B` acts through `φ` and whose differential is `x ↦ ∂ x + c x`:
the map `(a, m) ↦ a • m` has the laws of `(a, m) ↦ a ⊗ m`, the Leibniz rule included, and is the
universal balanced map.
-/

namespace Checks.TwistedRestrictionTensor

universe u

variable {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ}
  {A B : PDG.Alg k p δ} (φ : PDG.AlgHom B A) {c : A.carrier} (hc : PDG.IsTwist φ c) (M : PDG.Mod A)

/-- The tensor `a ⊗ m` in the twisted restriction. -/
def tmul (a : A.carrier) (m : M.carrier) :
    ((PDG.twistedBimoduleTensor φ hc).obj M).carrier :=
  (a • m : M.carrier)

/-- The laws of a tensor product of p-DG modules: it is additive in both factors and balanced over
`A`, `B` acts on the first factor, degrees add up and the differential obeys the Leibniz rule, with
the differential `∂ a + c a` on the bimodule. -/
theorem tmul_laws :
    (∀ a b m, tmul φ hc M (a + b) m = tmul φ hc M a m + tmul φ hc M b m) ∧
    (∀ a m n, tmul φ hc M a (m + n) = tmul φ hc M a m + tmul φ hc M a n) ∧
    (∀ a b m, tmul φ hc M (a * b) m = tmul φ hc M a (b • m)) ∧
    (∀ (b : B.carrier) a m, tmul φ hc M (φ.toNonUnitalAlgHom b * a) m = b • tmul φ hc M a m) ∧
    (∀ i j, ∀ a ∈ A.grading i, ∀ m ∈ M.grading j,
      tmul φ hc M a m ∈ ((PDG.twistedBimoduleTensor φ hc).obj M).grading (i + j)) ∧
    ∀ a m, ((PDG.twistedBimoduleTensor φ hc).obj M).d (tmul φ hc M a m) =
      tmul φ hc M (A.d a + c * a) m + tmul φ hc M a (M.d m) := by
  refine ⟨fun a b m => add_smul a b m, fun a m n => smul_add a m n, fun a b m => mul_smul a b m,
    fun b a m => mul_smul _ a m, fun i j a ha m hm => M.smul_mem ha hm, fun a m => ?_⟩
  show M.twistD c (a • m) = (A.d a + c * a) • m + a • M.d m
  rw [PDG.Mod.twistD_apply, M.leibniz, add_smul, mul_smul]
  abel

/-- **The twisted restriction is the tensor product with the twisted bimodule**: a balanced map of
`A` and `M` factors through it in exactly one way. -/
theorem existsUnique_of_balanced {N : Type*} [AddCommGroup N] (γ : A.carrier →+ M.carrier →+ N)
    (hγ : ∀ a b m, γ (a * b) m = γ a (b • m)) :
    ∃! g : ((PDG.twistedBimoduleTensor φ hc).obj M).carrier →+ N,
      ∀ a m, g (tmul φ hc M a m) = γ a m := by
  refine ⟨γ 1, fun a m => (hγ 1 a m).symm.trans (by rw [one_mul]), fun g hg =>
    AddMonoidHom.ext fun (m : M.carrier) => ?_⟩
  exact (congrArg g (one_smul A.carrier m).symm).trans (hg 1 m)

end Checks.TwistedRestrictionTensor
