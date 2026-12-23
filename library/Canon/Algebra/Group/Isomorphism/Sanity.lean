import Canon.Algebra.Group.Isomorphism
import Mathlib.Data.Fintype.Basic
import Canon.Aliases.CategoryH

namespace IsomorphismSanity

open Equiv

/-- The identity homomorphism of a group is bijective, and
it underlies a group isomorphism of the group with itself, so every group is isomorphic to itself.
Catalogue: nt-def-group-isomorphism. -/
theorem id_isGroupIsomorphism (G : Type*) [Group G] :
    Function.Bijective (MonoidHom.id G) ∧ ∃ e : G ≃* G, (e : G → G) = id :=
  ⟨Function.bijective_id, MulEquiv.refl G, rfl⟩

/-- The identity element of the automorphism group is the
identity map, so the identity map is a group automorphism.
Catalogue: nt-def-group-automorphism. -/
theorem one_mulAut_eq_id (G : Type*) [Group G] :
    ((1 : MulAut G) : G → G) = id ∧ (1 : MulAut G) = MulEquiv.refl G :=
  ⟨funext (MulAut.one_apply (M := G)), MulAut.one_def G⟩

/-- The adjoint action of the class of `g` acts as the inner automorphism `x ↦ g x g⁻¹`.
Catalogue: nt-def-conjugation-action. -/
theorem conjQuotientCenter_mk_apply {G : Type*} [Group G] (g x : G) :
    MulAut.conjQuotientCenter G (g : G ⧸ Subgroup.center G) x = g * x * g⁻¹ :=
  rfl

/-- In the symmetric group `S₃`, the class of the transposition `(0 1)` modulo the centre moves
the transposition `(1 2)` to `(0 2)`; in particular the action is not trivial.
Catalogue: nt-def-conjugation-action. -/
theorem conjQuotientCenter_swap :
    MulAut.conjQuotientCenter (Perm (Fin 3))
        ((swap 0 1 : Perm (Fin 3)) : Perm (Fin 3) ⧸ Subgroup.center (Perm (Fin 3))) (swap 1 2) =
      swap 0 2 :=
  (by decide : swap (0 : Fin 3) 1 * swap 1 2 * (swap 0 1)⁻¹ = swap 0 2)

/-- The adjoint group `G ⧸ Z(G)` acts faithfully on `G`: a class acting trivially is trivial.
Catalogue: nt-def-conjugation-action. -/
theorem conjQuotientCenter_injective (G : Type*) [Group G] :
    Function.Injective (MulAut.conjQuotientCenter G) := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro q hq
  induction q using QuotientGroup.induction_on with
  | H g =>
    rw [Subgroup.mem_bot, QuotientGroup.eq_one_iff, Subgroup.mem_center_iff]
    intro h
    have hgh := DFunLike.congr_fun (MonoidHom.mem_ker.mp hq) h
    change g * h * g⁻¹ = h at hgh
    exact (mul_inv_eq_iff_eq_mul.mp hgh).symm

/-- The degenerate case: for an abelian group `G` the adjoint action is trivial, every class
acting as the identity automorphism.
Catalogue: nt-def-conjugation-action. -/
theorem conjQuotientCenter_eq_one_of_comm (G : Type*) [CommGroup G] :
    MulAut.conjQuotientCenter G = 1 := by
  ext g x
  exact mul_inv_cancel_comm g x

end IsomorphismSanity

namespace AliasAgreement.CategoryH
universe u
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite Simplicial

/-- Agreement with Mathlib, restated from `Canon/Aliases`.
Node: nt-not-invariants-of-a-group-action. -/
theorem invariants_agreement {k G W : Type*} [CommRing k] [Group G] [AddCommGroup W]
    [Module k W] [DistribMulAction G W] [SMulCommClass G k W] (w : W) :
    w ∈ (Representation.ofDistribMulAction k G W).invariants ↔ ∀ g : G, g • w = w := by
  first
  | exact Aliases.CategoryH.invariants_agreement
      (w := w)
  | exact Aliases.CategoryH.invariants_agreement
      (w := w) ..
  | (apply Aliases.CategoryH.invariants_agreement <;> assumption)

end AliasAgreement.CategoryH
