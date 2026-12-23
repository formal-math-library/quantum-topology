import Canon.CobordismSingularities.Proofs.Excision.Comparison.Model

/-!
# Smoothing of configurations without labels

When a shape has no label at all, the members of a family of configurations are empty, so a
family with smooth end points already comes from a tuple of bordisms and the constant deformation
smooths it.

## Main results

* `CobordismSingularities.Excision.hasConfigSmoothing_of_isEmpty`
-/

open Set Filter Canon.Bordism HigherBord CobordismLow
open scoped Topology unitInterval

noncomputable section

namespace CobordismSingularities.Excision

variable {n k : ℕ} {X : SingularityShape n k}

/-- Without labels families of configurations with smooth end points are smooth. -/
theorem hasConfigSmoothing_of_isEmpty [IsEmpty (Σ j, X.Label j)] (m : ℕ) (K : Fin n → ℕ) :
    HasConfigSmoothing X m K := by
  intro l F v hv hr _ hI
  obtain ⟨G, hG⟩ := hv.fieldFamily.isMemberFamily
  have hempty : ∀ β, G.part β = ∅ := fun β ↦ eq_empty_of_forall_notMem fun ⟨e, s⟩ he ↦ by
    have hu : e ∈ (v s).base.union := by
      rw [← congrFun hG s]
      exact mem_iUnion.2 ⟨β, he⟩
    obtain ⟨w, -, -⟩ := hv.fieldFamily.exists_value
    exact isEmptyElim (w ⟨(e, s), hu⟩).1.ofTopology
  obtain ⟨p, hp⟩ : G.IsSmooth := by
    refine G.isSmooth_of_isSmoothFamilyOn (N := 0) (fun i j ↦ ?_) (fun i j ↦ ?_)
      (fun β q hq ↦ by simp [hempty] at hq) fun x hx ↦ by simp [ParamFamily.total, hempty] at hx
    · convert (hI i j).1 using 1
      exact funext fun s ↦ by rw [← congrFun hG s]; rfl
    · convert (hI i j).2 using 1
      exact funext fun s ↦ by rw [← congrFun hG s]; rfl
  exact ⟨fun q ↦ v q.1, hv.comp ⟨Prod.fst, continuous_fst⟩, fun _ ↦ rfl,
    ⟨p, by rw [hp, hG]⟩, hr, fun S s _ h ↦ h s, fun _ _ _ _ _ ↦ rfl⟩

end CobordismSingularities.Excision
