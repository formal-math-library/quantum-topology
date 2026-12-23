import Canon.Geometry.Manifold.FlatConnection.Moduli
import Mathlib.Data.Rat.Encodable
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Instances.Rat


namespace FlatConnection.ModuliAnyGroup

theorem infinite_moduliSpace_one_rat :
    Infinite (PrescribedHolonomyModuli 1 (Multiplicative ℚ) (ConjClasses.mk 1)) := by
  have e : surfaceWord 1 = [((0, 0), true), ((0, 1), true), ((0, 0), false), ((0, 1), false)] :=
    rfl
  have hflat : ∀ ρ : Fin 1 × Fin 2 → Multiplicative ℚ,
      ρ ∈ wordVariety (FreeGroup.mk (surfaceWord 1)) (ConjClasses.mk 1) := by
    intro ρ
    show ConjClasses.mk _ = _
    rw [FreeGroup.lift_mk, e]
    refine congrArg ConjClasses.mk ?_
    simp only [List.map_cons, List.map_nil, cond_true, cond_false, List.prod_cons,
      List.prod_nil, mul_one]
    rw [mul_left_comm (ρ (0, 1)), mul_inv_cancel_left, mul_inv_cancel]
  let f : ℚ → PrescribedHolonomyModuli 1 (Multiplicative ℚ) (ConjClasses.mk 1) := fun q =>
    Quotient.mk _ ⟨fun x => if x.2 = 0 then Multiplicative.ofAdd q else 1, hflat _⟩
  refine Infinite.of_injective f fun m n hmn => ?_
  obtain ⟨k, hk⟩ := Quotient.exact hmn
  have h0 := congrFun (congrArg Subtype.val hk) (0, 0)
  simp only [SubMulAction.val_smul, Pi.smul_apply, ConjAct.smul_def, mul_inv_cancel_comm] at h0
  exact Multiplicative.ofAdd.injective h0.symm

theorem not_compact_not_finite_not_locallyCompact_rat :
    ¬ CompactSpace (Multiplicative ℚ) ∧ ¬ Finite (Multiplicative ℚ) ∧
      ¬ LocallyCompactSpace (Multiplicative ℚ) := by
  have : Infinite (Multiplicative ℚ) :=
    Infinite.of_injective Multiplicative.ofAdd Multiplicative.ofAdd.injective
  refine ⟨not_compactSpace_iff.2 inferInstance, not_finite_iff_infinite.2 inferInstance, ?_⟩
  intro (_ : LocallyCompactSpace ℚ)
  obtain ⟨q, hq⟩ := nonempty_interior_of_iUnion_of_closed (f := fun q : ℚ => ({q} : Set ℚ))
    (fun _ => isClosed_singleton) (Set.iUnion_singleton_eq_range id ▸ Set.range_id)
  rw [interior_singleton] at hq
  exact Set.not_nonempty_empty hq

end FlatConnection.ModuliAnyGroup
