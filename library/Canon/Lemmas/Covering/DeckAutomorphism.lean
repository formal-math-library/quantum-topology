/-
A lift of a map to a covering and the automorphism it induces on the deck group.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Mathlib.Topology.Homotopy.Lifting

/-!
# The deck group and the map on the fundamental group

Let `p` be the quotient of `E` by `G`, and let the map `Φ` of `E` lie over the map `φ` of the base
and be equivariant along `α : G → G`.  Reading the images of loops by `φ` at the base point along
the projection of a path from `Φ e` to `e`, the map induced by `φ` on the fundamental group
becomes `α` on the deck group.

* `IsQuotientCoveringMap.fundamentalGroupToMulOpposite_conj_map`.
-/

open MulOpposite

namespace IsQuotientCoveringMap

variable {E X G : Type*} [TopologicalSpace E] [TopologicalSpace X] [Group G] [MulAction G E]
  {p : E → X}

/-- The map induced by `φ` on the fundamental group, read at the base point, is the automorphism
of the deck group along which a lift of `φ` is equivariant. -/
theorem fundamentalGroupToMulOpposite_conj_map (hp : IsQuotientCoveringMap p G) {φ : C(X, X)}
    {Φ : C(E, E)} (hΦ : ∀ a, p (Φ a) = φ (p a)) {α : G → G}
    (hα : ∀ (g : G) (a : E), Φ (g • a) = α g • Φ a) {x₀ : X} (e : p ⁻¹' {x₀})
    (γ : Path (Φ e.1) e.1) (δ : Path (φ x₀) x₀) (hδ : ∀ t, δ t = p (γ t))
    (c : FundamentalGroup X x₀) :
    unop (hp.fundamentalGroupToMulOpposite e (FundamentalGroup.fundamentalGroupMulEquivOfPath δ
      (FundamentalGroup.map φ x₀ c))) = α (unop (hp.fundamentalGroupToMulOpposite e c)) := by
  have hcov := hp.isCoveringMap
  have hx : p e.1 = x₀ := e.2
  have hΦe : p (Φ e.1) = φ x₀ := by rw [hΦ, hx]
  suffices h : hp.fundamentalGroupToMulOpposite e (FundamentalGroup.fundamentalGroupMulEquivOfPath δ
      (FundamentalGroup.map φ x₀ c)) = op (α (unop (hp.fundamentalGroupToMulOpposite e c))) by
    rw [h, unop_op]
  refine hp.fundamentalGroupToMulOpposite_apply_eq_Iff.2 ?_
  set g := unop (hp.fundamentalGroupToMulOpposite e c) with hg
  have hge : g • e.1 = (hcov.monodromy c e).1 :=
    hp.unop_fundamentalGroupToMulOpposite_smul
  induction c using Quotient.inductionOn with
  | h u =>
    have h0 : u.toContinuousMap 0 = p e.1 := u.source.trans hx.symm
    set L := hcov.liftPath u.toContinuousMap e.1 h0
    have hL0 : L 0 = e.1 := hcov.liftPath_zero _ _ h0
    have hL : ∀ t, p (L t) = u t := fun t => congrFun (hcov.liftPath_lifts _ _ h0) t
    have hL1 : L 1 = g • e.1 := hge.symm
    have hfix : p (Φ (g • e.1)) = φ x₀ := by rw [hα, hp.map_smul, hΦe]
    -- back along `δ`
    have h1 : hcov.monodromy (Path.Homotopic.Quotient.mk δ.symm) e = ⟨Φ e.1, hΦe⟩ :=
      hcov.monodromy_eq_of_map_eq (Path.Homotopic.Quotient.mk γ.symm)
        (congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t =>
          (hδ (unitInterval.symm t)).symm)))
    -- along the image of the loop
    have h2 : hcov.monodromy (Path.Homotopic.Quotient.mk (u.map φ.continuous)) ⟨Φ e.1, hΦe⟩ =
        ⟨Φ (g • e.1), hfix⟩ :=
      hcov.monodromy_eq_of_map_eq (Path.Homotopic.Quotient.mk
        (⟨Φ.comp L, congrArg Φ hL0, congrArg Φ hL1⟩ : Path (Φ e.1) (Φ (g • e.1))))
        (congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t =>
          (hΦ (L t)).trans (congrArg φ (hL t)))))
    -- along `δ`
    have hend : p (α g • e.1) = x₀ := by rw [hp.map_smul, hx]
    have h3 : hcov.monodromy (Path.Homotopic.Quotient.mk δ) ⟨Φ (g • e.1), hfix⟩ =
        ⟨α g • e.1, hend⟩ :=
      hcov.monodromy_eq_of_map_eq (Path.Homotopic.Quotient.mk
        ((γ.map (hp.toContinuousConstSMul.continuous_const_smul (α g))).cast (hα g e.1) rfl))
        (congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t =>
          (hp.map_smul (α g)).trans (hδ t).symm)))
    rw [unop_op, FundamentalGroup.fundamentalGroupMulEquivOfPath_apply]
    refine (congrArg Subtype.val (Eq.trans ?_ h3)).symm
    rw [← h2, ← h1]
    exact (hcov.monodromy_trans_apply _ _ _).trans (hcov.monodromy_trans_apply _ _ _)

end IsQuotientCoveringMap
