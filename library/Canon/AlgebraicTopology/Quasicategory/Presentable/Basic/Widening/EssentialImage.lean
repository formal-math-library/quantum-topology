import Canon.AlgebraicTopology.Quasicategory.Presentable.Basic

universe u

namespace SSet.EssentialImageWidening

open CategoryTheory Simplicial

/-- The instance: the essential image of the inclusion `Λ[2, 1] ⟶ Δ[2]` of the inner horn is
all of `Δ[2]` (every vertex of `Δ[2]` is a vertex of the horn). -/
theorem essImage_horn_two_one_ι :
    essImage (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).ι = ⊤ :=
  le_antisymm le_top fun _ _ _ _ =>
    ⟨hoObj (⟨_, by rw [horn_obj_zero]; trivial⟩ : (Λ[2, 1] : SSet.{u}) _⦋0⦌), ⟨Iso.refl _⟩⟩

/-- The dropped hypothesis fails at that instance: the domain `Λ[2, 1]` is not a quasi-category.
The identity of `Λ[2, 1]` would extend to `Δ[2]`, and the image of the top simplex would have
all three vertices, which no simplex of the horn has. -/
theorem not_quasicategory_horn_two_one : ¬ (Λ[2, 1] : SSet.{u}).Quasicategory := by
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

/-- For a map `F` of any simplicial sets (no quasi-category is assumed),
every vertex `F c` lies in the essential image of `F`. -/
theorem app_mem_essImage {C D : SSet.{u}} (F : C ⟶ D) (c : C _⦋0⦌) :
    F.app _ c ∈ (essImage F).obj (Opposite.op ⦋0⦌) := by
  have h : ∀ f : ⦋0⦌ ⟶ ⦋0⦌, D.map f.op (F.app _ c) = F.app _ c := fun f => by
    rw [SimplexCategory.isTerminalZero.hom_ext f (𝟙 _)]
    simp only [op_id, CategoryTheory.Functor.map_id, id_apply]
  show ∀ f : ⦋0⦌ ⟶ ⦋0⦌, _
  intro f
  rw [h f]
  exact ⟨hoObj c, ⟨Iso.refl _⟩⟩

end SSet.EssentialImageWidening
