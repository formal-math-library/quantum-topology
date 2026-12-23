import Canon.AlgebraicTopology.Quasicategory.CocartesianFibration

universe u

namespace SSet.CocartesianFibrationRegime

open CategoryTheory Simplicial

/-- For the identity of a simplicial set every edge is coCartesian: a lifting square against the
identity is filled by its bottom map. -/
theorem isCocartesianEdge_id {X : SSet.{u}} (e : X _⦋1⦌) : IsCocartesianEdge (𝟙 X) e :=
  fun _ _ τ _ sq => ⟨⟨⟨τ, by simpa only [Category.comp_id] using sq.w.symm, Category.comp_id τ⟩⟩⟩

/-- The identity of any simplicial set is a coCartesian fibration in the sense of
`SSet.IsCocartesianFibration`: it is an inner fibration, and each edge of the base is its own
lift, coCartesian by `isCocartesianEdge_id`. -/
theorem isCocartesianFibration_id (X : SSet.{u}) : IsCocartesianFibration (𝟙 X) :=
  ⟨innerFibrations.id_mem X, fun _ g h => ⟨g, h, rfl, isCocartesianEdge_id g⟩⟩

/-- The inner horn `Λ[2, 1]` is not a quasicategory: the identity `Λ[2, 1] → Λ[2, 1]` has no
filler `Δ[2] → Λ[2, 1]`, since a filler would send the nondegenerate `2`-simplex to a simplex
meeting all three vertices, which the horn does not contain. -/
theorem not_quasicategory_horn : ¬ (Λ[2, 1] : SSet.{u}).Quasicategory := by
  intro h
  obtain ⟨σ, hσ⟩ := h.hornFilling' (n := 0) (i := 1) (𝟙 _) (by decide) (by decide)
  let id₂ : Δ[2] _⦋2⦌ := stdSimplex.objEquiv.symm (𝟙 _)
  have hv (k : Fin 3) : ((σ.app _ id₂).1 : Δ[2] _⦋2⦌) k = k := by
    let f := (SimplexCategory.const ⦋0⦌ ⦋2⦌ k).op
    have hm : Δ[2].map f id₂ ∈ (Λ[2, 1] : Δ[2].Subcomplex).obj _ := by
      rw [horn_obj_zero]; trivial
    have h1 : σ.app _ (Δ[2].map f id₂) = ⟨_, hm⟩ :=
      (congr_arg (fun t => t.app _ (⟨_, hm⟩ : (Λ[2, 1] : SSet.{u}) _⦋0⦌)) hσ).symm
    exact congr_arg (fun t : (Λ[2, 1] : SSet.{u}) _⦋0⦌ => (t.1 : Δ[2] _⦋0⦌) 0)
      ((NatTrans.naturality_apply σ f id₂).symm.trans h1)
  refine (σ.app _ id₂).2 (Set.eq_univ_of_forall fun j => Or.inl ⟨j, ?_⟩)
  exact hv j

/-- The witness: the identity of the inner horn `Λ[2, 1]` satisfies
`SSet.IsCocartesianFibration`, and its base `Λ[2, 1]` (which is also its total space) is not a
quasicategory, so the map is no coCartesian fibration of ∞-categories. The instance is
degenerate: the map is an identity. -/
theorem isCocartesianFibration_id_horn_and_not_quasicategory :
    IsCocartesianFibration (𝟙 (Λ[2, 1] : SSet.{u})) ∧ ¬ (Λ[2, 1] : SSet.{u}).Quasicategory :=
  ⟨isCocartesianFibration_id _, not_quasicategory_horn⟩

end SSet.CocartesianFibrationRegime
