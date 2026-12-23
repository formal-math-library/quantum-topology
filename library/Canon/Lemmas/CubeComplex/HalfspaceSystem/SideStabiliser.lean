/-
The subgroup keeping the sides of a hyperplane.
-/
import Canon.Lemmas.CubeComplex.HalfspaceSystem.Equivariant
import Canon.Lemmas.CubeComplex.HalfspaceSystem.Stabiliser
import Canon.Lemmas.GroupTheory.Quasiconvex.Separable

/-!
# Subgroups keeping sides

An element fixing a hyperplane keeps or exchanges its sides, so the subgroup keeping them has
finite index in the stabiliser. In a word-hyperbolic group acting properly and cofinitely it is
therefore quasiconvex, and separable when all quasiconvex subgroups are.

## Main results

* `CubeComplex.HalfspaceSystem.relIndex_side_ne_zero`
* `CubeComplex.HalfspaceSystem.isSeparable_side`
-/

open MulAction

namespace CubeComplex.HalfspaceSystem

variable {G V P : Type*} [Group G] [MulAction G V] [MulAction G P] {X : HalfspaceSystem V P}

/-- The subgroup keeping both sides of a hyperplane has finite index in its stabiliser. -/
theorem relIndex_side_ne_zero
    (hstep : ∀ (g : G) {v p w}, X.Step v p w → X.Step (g • v) (g • p) (g • w)) {p : P}
    {A : Subgroup G} (hA : ∀ g, g ∈ A ↔ g • p = p ∧ ∀ v, X.side p (g • v) = X.side p v) :
    A.relIndex (stabilizer G p) ≠ 0 := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨o⟩⟩
  · have : A.subgroupOf (stabilizer G p) = ⊤ :=
      eq_top_iff.2 fun g _ => (hA g).2 ⟨g.2, fun v => isEmptyElim v⟩
    rw [Subgroup.relIndex, this, Subgroup.index_top]
    exact one_ne_zero
  -- an element of the stabiliser is determined modulo `A` by the side to which it carries `o`
  have : Finite (stabilizer G p ⧸ A.subgroupOf (stabilizer G p)) := by
    refine Finite.of_injective
      (fun c : stabilizer G p ⧸ A.subgroupOf (stabilizer G p) =>
        X.side p ((c.out : G) • o)) fun c d hcd => ?_
    rw [← QuotientGroup.out_eq' c, ← QuotientGroup.out_eq' d, QuotientGroup.eq,
      Subgroup.mem_subgroupOf, hA]
    have hg : ((c.out⁻¹ * d.out : stabilizer G p) : G) • p = p := (c.out⁻¹ * d.out).2
    refine ⟨hg, fun v => ?_⟩
    have hsm := HalfspaceSystem.side_smul_eq_iff hstep
      ((c.out⁻¹ * d.out : stabilizer G p) : G) p v o
    have ho := HalfspaceSystem.side_smul_eq_iff hstep
      ((c.out⁻¹ : stabilizer G p) : G) p ((c.out : G) • o) ((d.out : G) • o)
    rw [hg] at hsm
    rw [mem_stabilizer_iff.1 (c.out⁻¹).2, Subgroup.coe_inv, inv_smul_smul, smul_smul] at ho
    have ho' := ho.2 hcd
    change X.side p (((c.out⁻¹ * d.out : stabilizer G p) : G) • v) = _
    revert hsm
    rw [Subgroup.coe_mul, Subgroup.coe_inv, ← ho']
    cases X.side p ((((c.out : stabilizer G p) : G)⁻¹ * (d.out : G)) • v) <;>
      cases X.side p v <;> cases X.side p o <;> simp
  exact Subgroup.index_ne_zero_of_finite

/-- When quasiconvex subgroups are separable, so are the subgroups keeping sides. -/
theorem isSeparable_side [Finite (orbitRel.Quotient G V)] (hG : Group.IsWordHyperbolic G)
    (hqc : Group.HasSeparableQuasiconvexSubgroups G)
    (hstep : ∀ (g : G) {v p w}, X.Step v p w → X.Step (g • v) (g • p) (g • w))
    (hnext : ∀ v, {p | ∃ w, X.Step v p w}.Finite)
    (hstab : ∀ v : V, (stabilizer G v : Set G).Finite) {p : P} (hp : ∃ v w, X.Step v p w)
    {A : Subgroup G} (hA : ∀ g, g ∈ A ↔ g • p = p ∧ ∀ v, X.side p (g • v) = X.side p v) :
    A.IsSeparable := by
  obtain ⟨S, hS, hSg, -⟩ := id hG
  obtain ⟨k, hk⟩ := Subgroup.exists_isCentredHyperbolic_mulCayley hG hS hSg
  exact hqc S hS hSg _ ((isQuasiconvex_stabilizer hG hstep hnext hstab hp hS hSg).of_relIndex_ne_zero
    hSg hk (fun g hg => ((hA g).1 hg).1) (relIndex_side_ne_zero hstep hA))

end CubeComplex.HalfspaceSystem
