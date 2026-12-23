/-
Varieties whose semisimple groups are matched by a bijection: when they are isomorphic.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Power
import Canon.Lemmas.Hamiltonian.SemisimpleMoment

/-!
# Isomorphisms along a bijection of the groups

For semisimple groups the moment maps are determined by the actions, so an isomorphism along a
bijection of the groups is an isomorphism of symplectic varieties that commutes with the actions of
corresponding groups and with the action of `ℂ^×`.

## Main results

* `HamiltonianAlgebra.isIsomorphicAlong_iff_symplectic`: the isomorphisms for semisimple groups.
-/

noncomputable section

namespace HamiltonianAlgebra

variable {α β : Type} {K : β → ComplexAlgebraicGroup} {e : α ≃ β}

/-- **The identification of Moore and Tachikawa along a bijection of the groups.** Two symplectic
varieties with actions of `ℂ^×` and of the same semisimple groups, the group `a` of the one being
the group `e a` of the other, are isomorphic along `e` when an isomorphism respects the symplectic
forms, commutes with the actions of corresponding groups and commutes with `ℂ^×`. -/
theorem isIsomorphicAlong_iff_symplectic [∀ b, LieAlgebra.IsSemisimple ℂ (K b).LieAlg]
    {X : HamiltonianAlgebra (fun a ↦ K (e a)) True} {Y : HamiltonianAlgebra K True} :
    X.IsIsomorphicAlong Y e ↔ ∃ f : X.carrier ≃ₐ[ℂ] Y.carrier,
      (∀ x y, f (X.poisson.bracket x y) = Y.poisson.bracket (f x) (f y)) ∧
      (∀ a g x, f ((X.action a).act g x) = (Y.action (e a)).act g (f x)) ∧
      ∀ t x, f ((X.scaling ⟨⟩).act t x) = (Y.scaling ⟨⟩).act t (f x) := by
  refine exists_congr fun f ↦ and_congr_right fun hb ↦ and_congr_right fun ha ↦
    ⟨fun h ↦ h.2 ⟨⟩, fun hs ↦ ⟨fun a ξ ↦ ?_, fun _ ↦ hs⟩⟩
  exact (HamiltonianAction.map_comoment_eq_smul (G := K (e a)) (L := f.toLinearMap) f.surjective
    one_ne_zero (fun x y ↦ (one_smul ℂ _).trans (hb x y)) (ha a) ξ).trans (one_smul ℂ _)

end HamiltonianAlgebra

end
