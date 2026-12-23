import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# The topological product of two complementary subgroups

Let `H` be a commutative locally compact group with a `σ`-compact subgroup `S` and a compact
subgroup `C` such that every element of `H` is uniquely a product `sc`. Then `H` is the topological
product of `S` and `C`.

## Main definitions

* `ComplementaryLemmas.productEquiv`: the identification of `S × C` with `H`.
-/

noncomputable section

namespace ComplementaryLemmas

variable {H : Type*} [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
  [LocallyCompactSpace H] {S C : Subgroup H} [SigmaCompactSpace S] [CompactSpace C]

/-- A commutative locally compact group is the topological product of two complementary subgroups,
one of them `σ`-compact and the other compact. -/
def productEquiv (h : IsCompl S C) : S × C ≃ₜ* H :=
  let f : S × C →* H := S.subtype.coprod C.subtype
  have hf : Continuous f := (continuous_subtype_val.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)
  have hs : Function.Surjective f := fun x => by
    obtain ⟨s, hs, c, hc, rfl⟩ := Subgroup.mem_sup.1 (h.sup_eq_top ▸ Subgroup.mem_top x)
    exact ⟨(⟨s, hs⟩, ⟨c, hc⟩), rfl⟩
  have hi : Function.Injective f := (injective_iff_map_eq_one f).2 fun p hp => by
    have h1 : (p.1 : H) = (p.2 : H)⁻¹ := eq_inv_of_mul_eq_one_left hp
    have h2 : (p.1 : H) ∈ S ⊓ C := ⟨p.1.2, h1 ▸ C.inv_mem p.2.2⟩
    rw [h.inf_eq_bot, Subgroup.mem_bot] at h2
    exact Prod.ext (Subtype.ext h2) (Subtype.ext (inv_eq_one.1 (h1.symm.trans h2)))
  { MulEquiv.ofBijective f ⟨hi, hs⟩ with
    continuous_toFun := hf
    continuous_invFun := ((Equiv.ofBijective f ⟨hi, hs⟩).toHomeomorphOfContinuousOpen hf
      (f.isOpenMap_of_sigmaCompact hs hf)).continuous_symm }

end ComplementaryLemmas
