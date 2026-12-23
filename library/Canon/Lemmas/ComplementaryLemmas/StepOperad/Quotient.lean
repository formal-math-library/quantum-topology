import Canon.AlgebraicTopology.Operad.Augmentation
import Canon.Lemmas.Covering.Equivariant
import Mathlib.Topology.Homotopy.Lifting

/-!
# The quotients of an `E∞` operad

If `C` is an `E∞` operad, then `C(n) → C(n)/Σₙ` is a covering map with group `Σₙ`
(`ComplementaryLemmas.isQuotientCoveringMap_orbits`) and contractible total space, so `C(n)/Σₙ` is a
classifying space; its fundamental group is `Σₙ` (`ComplementaryLemmas.fundamentalGroupOrbitsEquiv`).
-/

universe u

open Topology

namespace ComplementaryLemmas

variable {C : Operad.{u}}

/-- The orbits of the `n`-ary operations under the symmetric group. -/
abbrev Orbits (C : Operad.{u}) (n : ℕ) : Type u :=
  MulAction.orbitRel.Quotient (⊤ : Subgroup (Equiv.Perm (Fin n)))ᵐᵒᵖ (C.ops n)

/-- The spaces of an `E∞` operad are contractible. -/
lemma contractibleSpace_ops (hC : C.IsEInfinity) (n : ℕ) : ContractibleSpace (C.ops n) := by
  obtain ⟨g, h, h'⟩ := hC.isLocalEquiv n
  exact ⟨⟨⟨_, g, h, h'⟩⟩⟩

/-- For an `E∞` operad the quotient of the `n`-ary operations by the symmetric group is a covering
map with this group. -/
theorem isQuotientCoveringMap_orbits (hC : C.IsEInfinity) (n : ℕ) :
    IsQuotientCoveringMap (Quotient.mk _ : C.ops n → Orbits C n)
      (⊤ : Subgroup (Equiv.Perm (Fin n)))ᵐᵒᵖ :=
  have := hC.t2Space n
  have : Finite (⊤ : Subgroup (Equiv.Perm (Fin n)))ᵐᵒᵖ := .of_equiv _ MulOpposite.opEquiv
  have : ContinuousConstSMul (⊤ : Subgroup (Equiv.Perm (Fin n)))ᵐᵒᵖ (C.ops n) :=
    ⟨fun _ => C.continuous_relabel _⟩
  .of_free_finite isQuotientMap_quotient_mk' Quotient.eq'' fun _ e h =>
    MulOpposite.unop_injective (Subtype.ext (inv_eq_one.1 (hC.isSigmaFree n _ e h)))

/-- For an `E∞` operad the space of orbits of the `n`-ary operations has the symmetric group as
fundamental group. -/
noncomputable def fundamentalGroupOrbitsEquiv (hC : C.IsEInfinity) (n : ℕ) (c : C.ops n) :
    FundamentalGroup (Orbits C n) (Quotient.mk _ c) ≃* Equiv.Perm (Fin n) :=
  have := contractibleSpace_ops hC n
  ((isQuotientCoveringMap_orbits hC n).fundamentalGroupEquiv ⟨c, rfl⟩).trans
    ((MulEquiv.opOp _).symm.trans Subgroup.topEquiv)

end ComplementaryLemmas
