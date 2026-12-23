/-
The form of the braiding of a semisimple group is given by its values on the simple roots.
-/
import Canon.QuantumGroup.LusztigRepBraiding

/-!
# The form of the braiding of a semisimple group

The data of the braiding of `Rep_q(G)` contain a symmetric form `B` on the weight lattice of which
the values `B(x, α_i)` are prescribed for all weights `x`.  For a semisimple group it is enough to
prescribe `B(α_i, α_j) = α_i · α_j` on the pairs of simple roots.

## Main definitions

* `Checks.RibbonForm.ofSimpleRoots`: the data given by a form with these values.

## Main results

* `Checks.RibbonForm.apply_root_of_apply_root_root`: the values on the other weights follow.
-/

open QuantumGroup

namespace Checks.RibbonForm

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ}
  (hG : ∀ x : Λ, ∃ n : ℤ, n ≠ 0 ∧ n • x ∈ AddSubgroup.closure (Set.range G.root))
  {d : ℤ} (B : Λ →+ Λ →+ ℤ)
  (hB : ∀ i j, B (G.root i) (G.root j) = d * G.cartan.pairing i j)

include hG hB

/-- For a semisimple group, whose simple roots span a subgroup of finite index of the weight
lattice, the values of the form on the pairs of simple roots decide those on the pairs of a weight
and a simple root. -/
theorem apply_root_of_apply_root_root (x : Λ) (i : I) :
    B x (G.root i) = d * G.rootPairing i x := by
  obtain ⟨n, hn, hx⟩ := hG x
  have key : ∀ y ∈ AddSubgroup.closure (Set.range G.root),
      B y (G.root i) = d * G.rootPairing i y := fun y hy => by
    induction hy using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      rw [hB, G.rootPairing_root, CartanDatum.pairing, G.cartan.symm]
    | zero => rw [map_zero, map_zero, mul_zero, AddMonoidHom.zero_apply]
    | add y z _ _ hy hz => rw [map_add, map_add, mul_add, AddMonoidHom.add_apply, hy, hz]
    | neg y _ hy => rw [map_neg, map_neg, mul_neg, AddMonoidHom.neg_apply, hy]
  refine mul_left_cancel₀ hn ?_
  have h := key _ hx
  rwa [map_zsmul, map_zsmul, AddMonoidHom.smul_apply, smul_eq_mul, smul_eq_mul,
    mul_left_comm] at h

/-- The data of the braiding and of the ribbon structure of a semisimple group, from a symmetric
form `B` with `B(α_i, α_j) = α_i · α_j`, carried by its multiple `d B`. -/
def ofSimpleRoots {k : Type*} [CommRing k] (hd : d ≠ 0) (hsymm : ∀ x y, B x y = B y x) (s : kˣ)
    (φ : Λ →+ ZMod 2) (hφ : ∀ i, φ (G.root i) = 0) : RibbonDatum G k (s ^ d) where
  denom := d
  denom_ne_zero := hd
  form := B
  form_symm := hsymm
  form_root := apply_root_of_apply_root_root hG B hB
  qRoot := s
  qRoot_zpow := rfl
  parity := φ
  parity_root := hφ

end Checks.RibbonForm
