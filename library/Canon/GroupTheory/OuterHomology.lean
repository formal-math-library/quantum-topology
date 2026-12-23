/-
Outer automorphisms that act trivially on second homology.
-/
import Canon.Geometry.Manifold.GeometricStructure.Basic
import Canon.Lemmas.GroupHomology.Conjugation

/-!
# The subgroup of outer classes trivial on second homology

An automorphism of a group `Γ` acts on the integral homology `H₂(Γ; ℤ)`, and an inner automorphism
acts as the identity, so `Out Γ` acts.  This file names the kernel of the action; for the group of
a closed orientable surface it is the subgroup `Out⁺`.

## Main definition

* `OuterMulAut.secondHomologyFixing Γ`: the outer classes acting as the identity on `H₂(Γ; ℤ)`.
-/

open CategoryTheory groupHomology

namespace MulAut

/-- The automorphisms of `Γ` that induce the identity on `H₂(Γ; ℤ)`: those that carry every
two-cycle to a homologous one. -/
def secondHomologyFixing (Γ : Type) [Group Γ] : Subgroup (MulAut Γ) where
  carrier := {φ | mapCycles₂ (φ : Γ ≃* Γ).toMonoidHom (trivialResHom _) ≫ H2π _ =
    H2π (Rep.trivial ℤ Γ ℤ)}
  one_mem' := (mapCycles₂_comp_H2π_eq_iff _).2 (map_trivialResHom_id _)
  mul_mem' {φ ψ} hφ hψ := by
    refine (mapCycles₂_comp_H2π_eq_iff _).2 ?_
    refine (map_trivialResHom_comp (ψ : Γ ≃* Γ).toMonoidHom (φ : Γ ≃* Γ).toMonoidHom _).trans ?_
    rw [(mapCycles₂_comp_H2π_eq_iff _).1 hφ, (mapCycles₂_comp_H2π_eq_iff _).1 hψ,
      Category.comp_id]
  inv_mem' {φ} hφ := by
    refine (mapCycles₂_comp_H2π_eq_iff _).2 ?_
    refine Eq.trans ?_ (map_trivialResHom_id _)
    rw [← show (φ : Γ ≃* Γ).toMonoidHom.comp (φ⁻¹ : MulAut Γ).toMonoidHom = MonoidHom.id Γ from
      MonoidHom.ext fun x => (φ : Γ ≃* Γ).apply_symm_apply x, map_trivialResHom_comp,
      (mapCycles₂_comp_H2π_eq_iff _).1 hφ, Category.comp_id]

end MulAut

namespace OuterMulAut

/-- The outer classes of automorphisms of `Γ` that induce the identity on `H₂(Γ; ℤ)`: the kernel
of the action of `Out Γ` on second homology with trivial integer coefficients.  Inner
automorphisms act as the identity (`groupHomology.map_conj_eq_id`), so all representatives of a
class act alike.

See more: hain-looijenga-mapping-class-groups p.5
Convention: stated for any group in the lowest universe. -/
def secondHomologyFixing (Γ : Type) [Group Γ] : Subgroup (OuterMulAut Γ) :=
  (MulAut.secondHomologyFixing Γ).map (QuotientGroup.mk' (MulAut.conj : Γ →* MulAut Γ).range)

end OuterMulAut
