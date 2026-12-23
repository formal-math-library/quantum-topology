import Canon.AlgebraicGeometry.CharacterVariety.Rigid

/-!
# Morphisms from a group scheme to a constant functor

A group functor `G` on `k`-algebras with one point over the zero algebra, such as an affine group
scheme, has only the trivial morphism to a constant functor `A ↦ H`.  So with a constant functor in
place of the constant group scheme there are no twisted local systems on a non-orientable surface.

## Main results

* `ComplementaryLemmas.ConstantFunctorTarget.app_eq_one`: the morphism is trivial.
* `ComplementaryLemmas.ConstantFunctorTarget.eq_one_of_twisted`: a twisted local system forces `w = 1`.
-/

universe u

open CategoryTheory AlgebraicGeometry.Space

namespace ComplementaryLemmas.ConstantFunctorTarget

variable {k : CommRingCat.{u}} {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} {H : GrpCat.{u}}

/-- **A group functor with one point over the zero algebra has only the trivial morphism to a
constant functor.** -/
theorem app_eq_one (h0 : ∀ x : G.obj (CommAlgCat.of k PUnit.{u + 1}), x = 1)
    (π : G ⟶ (Functor.const _).obj H) (A : CommAlgCat.{u} k) (g : G.obj A) : π.app A g = 1 := by
  let f : A ⟶ CommAlgCat.of k PUnit.{u + 1} := CommAlgCat.ofHom
    { toFun := fun _ => PUnit.unit
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have h := NatTrans.naturality_apply π f g
  rw [h0 (G.map f g), map_one] at h
  exact h.symm

/-- **Over a constant functor a twisted local system forces the twist `w` to be trivial.** -/
theorem eq_one_of_twisted {Γ : Type u} [Group Γ]
    (h0 : ∀ x : G.obj (CommAlgCat.of k PUnit.{u + 1}), x = 1) {π : G ⟶ (Functor.const _).obj H}
    {w : Γ →* H} (ρ : TwistedCharacterStack Γ π w) : w = 1 := by
  ext γ
  let z : H := ρ.iso
  have h : z⁻¹ * w γ * z = 1 := (ρ.iso_spec γ).trans (app_eq_one h0 π _ _)
  rw [mul_assoc, inv_mul_eq_one] at h
  simpa using h

end ComplementaryLemmas.ConstantFunctorTarget
