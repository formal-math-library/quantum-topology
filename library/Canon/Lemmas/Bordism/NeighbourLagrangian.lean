/-
Chains of Lagrangian subgroups of a surface which meet in corank one.
-/
import Canon.Lemmas.Bordism.SplitLagrangian
import Canon.Lemmas.LinearAlgebra.LagrangianExchange
import Canon.Lemmas.Manifold.CompactCohomologyFinite

/-!
# Neighbouring Lagrangian subgroups

Two Lagrangian subgroups of the first integral cohomology of a closed oriented surface are
neighbours when their intersection has corank one in them.  Any two Lagrangian subgroups are joined
by a chain of neighbours.

## Main results

* `BordismB.ClosedOrientedManifold.IsCupLagrangian.exists_neighbour`: a neighbour which contains a
  given class of one component.
* `BordismB.ClosedOrientedManifold.IsCupLagrangian.neighbour_induction`: induction along chains.
-/

open AlgebraicTopology
open scoped Manifold

namespace BordismB.ClosedOrientedManifold

variable {S : ClosedOrientedManifold 2} {A B : Submodule ℤ (singularCohomologyB ℤ S.carrier ℤ 1)}

/-- The pairing of a part of a class with a class of one component is zero or that of the whole
class. -/
theorem IsCupPairing.apply_part {β : LinearMap.BilinForm ℤ (singularCohomologyB ℤ S.carrier ℤ 1)}
    (hβ : S.IsCupPairing (p := 1) (q := 1) ℤ β) [Fintype (ConnectedComponents S.carrier)]
    {v : ConnectedComponents S.carrier → singularCohomologyB ℤ S.carrier ℤ 1}
    (hv : ∀ c, v c ∈ S.componentClasses (Quotient.out c)) (c : ConnectedComponents S.carrier)
    {p : S.carrier} {z : singularCohomologyB ℤ S.carrier ℤ 1} (hz : z ∈ S.componentClasses p) :
    β (v c) z = 0 ∨ β (v c) z = β (∑ d, v d) z := by
  by_cases h : connectedComponent (Quotient.out c) = connectedComponent p
  · refine Or.inr ?_
    rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single c]
    · intro d _ hd
      refine hβ.apply_eq_zero_of_connectedComponent_ne (fun h' => hd ?_)
        (LinearMap.mem_ker.1 (hv d)) (LinearMap.mem_ker.1 hz)
      exact (Quotient.out_eq d).symm.trans
        ((ConnectedComponents.coe_eq_coe.2 (h'.trans h.symm)).trans (Quotient.out_eq c))
    · exact fun h' => (h' (Finset.mem_univ _)).elim
  · exact Or.inl (hβ.apply_eq_zero_of_connectedComponent_ne h (LinearMap.mem_ker.1 (hv c))
      (LinearMap.mem_ker.1 hz))

/-- **A neighbour through a given class**: for a class `b` of one component outside a Lagrangian
subgroup `A` there is a Lagrangian subgroup which contains `b` and the classes of `A` orthogonal
to `b`, and meets `A` in corank one. -/
theorem IsCupLagrangian.exists_neighbour (hA : S.IsCupLagrangian A)
    {β : LinearMap.BilinForm ℤ (singularCohomologyB ℤ S.carrier ℤ 1)}
    (hβ : S.IsCupPairing (p := 1) (q := 1) ℤ β) {p : S.carrier}
    {b : singularCohomologyB ℤ S.carrier ℤ 1} (hp : b ∈ S.componentClasses p) (hb : b ∉ A) :
    ∃ A' : Submodule ℤ (singularCohomologyB ℤ S.carrier ℤ 1), S.IsCupLagrangian A' ∧ b ∈ A' ∧
      (∀ x ∈ A, β x b = 0 → x ∈ A') ∧ Module.finrank ℤ ↥(A ⊓ A') + 1 = Module.finrank ℤ A := by
  have halt : β.IsAlt := IsCupPairing.isAlt (S := S) hβ
  have hAβ := ((isCupLagrangian_iff_isLagrangianB hβ A).1 hA).1
  obtain ⟨A', hA', hmem⟩ := hAβ.exists_exchange halt hb
  have hbA' : b ∈ A' := (hmem b).2 ⟨halt.self_eq_zero b, fun y _ hy => by
    rw [← halt.neg_eq, hy, neg_zero]⟩
  have hinf : ∀ x ∈ A, x ∈ A' ↔ β.flip b x = 0 := fun x hx =>
    ⟨fun h => ((hmem x).1 h).1, fun h => (hmem x).2 ⟨h, fun y hy _ => hAβ.1 x hx y hy⟩⟩
  have := finite_singularCohomologyB_one_of_compactSpace (𝓡 2) S.carrier
  refine ⟨A', (isCupLagrangian_iff_isLagrangianB hβ A').2 ⟨hA', le_antisymm ?_
    (iSup_le fun _ => inf_le_left)⟩, hbA', fun x hx h => (hinf x hx).2 h,
    Submodule.finrank_inf_add_one (f := β.flip b) ?_ hinf⟩
  · intro x hx
    have := S.finite_connectedComponents
    have := Fintype.ofFinite (ConnectedComponents S.carrier)
    obtain ⟨v, hv, rfl⟩ := S.exists_sum_eq_of_componentClasses Quotient.out Quotient.out_eq x
    refine Submodule.sum_mem _ fun c _ => Submodule.mem_iSup_of_mem (Quotient.out c) ⟨?_, hv c⟩
    refine (hmem _).2 ⟨?_, fun y hy hyb => ?_⟩
    · rcases hβ.apply_part hv c hp with h | h
      · exact h
      · rw [h, ((hmem _).1 hx).1]
    · obtain ⟨w, hw, rfl⟩ := S.exists_sum_eq_of_componentClasses Quotient.out Quotient.out_eq y
      -- the part of `y` in the component of `c` is in `A` and orthogonal to `b`
      have hwA : w c ∈ A := by
        refine hA.mem_of_forall_apply_eq_zero hβ fun l hl => ?_
        rw [((isCupLagrangian_iff_isLagrangianB hβ A).1 hA).2] at hl
        refine Submodule.iSup_induction _ (motive := fun l => β (w c) l = 0) hl (fun q l hl => ?_)
          (map_zero _) fun _ _ h₁ h₂ => by rw [map_add, h₁, h₂, add_zero]
        rcases hβ.apply_part hw c hl.2 with h | h
        · exact h
        · rw [h, hAβ.1 _ hy _ hl.1]
      have hwb : β (w c) b = 0 := by
        rcases hβ.apply_part hw c hp with h | h
        · exact h
        · rw [h, hyb]
      have h0 := ((hmem _).1 hx).2 _ hwA hwb
      have h1 : β (v c) (∑ d, w d) = β (v c) (w c) := by
        rw [map_sum, Finset.sum_eq_single c (fun d _ hd => ?_) fun h =>
          (h (Finset.mem_univ _)).elim]
        refine hβ.apply_eq_zero_of_connectedComponent_ne (fun h => hd ?_)
          (LinearMap.mem_ker.1 (hv c)) (LinearMap.mem_ker.1 (hw d))
        exact (Quotient.out_eq d).symm.trans
          ((ConnectedComponents.coe_eq_coe.2 h.symm).trans (Quotient.out_eq c))
      rw [h1]
      rcases hβ.apply_part hv c (hw c) with h | h
      · exact h
      · rw [h, h0]
  · by_contra! h
    exact hb (hAβ.mem_of_forall_apply_eq_zero halt fun y hy => by
      rw [← halt.neg_eq, show β y b = 0 from h y hy, neg_zero])

/-- **Induction along chains of neighbours**: a property of Lagrangian subgroups which passes from
each of them to its neighbours holds for all of them, if it holds for one. -/
theorem IsCupLagrangian.neighbour_induction
    {P : Submodule ℤ (singularCohomologyB ℤ S.carrier ℤ 1) → Prop} (hA : S.IsCupLagrangian A)
    (hPA : P A) (hP : ∀ D E, S.IsCupLagrangian D → S.IsCupLagrangian E →
      Module.finrank ℤ ↥(D ⊓ E) + 1 = Module.finrank ℤ D → P D → P E)
    (hB : S.IsCupLagrangian B) : P B := by
  obtain ⟨β, hβ, -⟩ := id hA
  have := finite_singularCohomologyB_one_of_compactSpace (𝓡 2) S.carrier
  obtain ⟨M, ⟨D, hD, hPD, rfl⟩, hmax⟩ := WellFounded.has_min
    (wellFounded_gt (α := Submodule ℤ (singularCohomologyB ℤ S.carrier ℤ 1)))
    {M | ∃ D, S.IsCupLagrangian D ∧ P D ∧ D ⊓ B = M} ⟨_, A, hA, hPA, rfl⟩
  by_cases h : B ≤ D
  · rwa [le_antisymm h (((isCupLagrangian_iff_isLagrangianB hβ B).1 hB).1.2 D h
      (hD.apply_eq_zero hβ))]
  · -- a class of `B` outside `D` gives a neighbour which meets `B` in more
    obtain ⟨p, b, hb, hbD⟩ : ∃ p, ∃ b ∈ B ⊓ S.componentClasses p, b ∉ D := by
      by_contra! h'
      exact h (((isCupLagrangian_iff_isLagrangianB hβ B).1 hB).2.le.trans (iSup_le h'))
    obtain ⟨E, hE, hbE, hDE, hr⟩ := hD.exists_neighbour hβ hb.2 hbD
    refine absurd ?_ (hmax _ ⟨E, hE, hP D E hD hE hr hPD, rfl⟩)
    refine lt_of_le_of_ne (fun x hx => ⟨hDE x hx.1 (hB.apply_eq_zero hβ _ hx.2 _ hb.1), hx.2⟩)
      fun h' => hbD ?_
    exact (h'.ge ⟨hbE, hb.1⟩ : b ∈ D ⊓ B).1

end BordismB.ClosedOrientedManifold
