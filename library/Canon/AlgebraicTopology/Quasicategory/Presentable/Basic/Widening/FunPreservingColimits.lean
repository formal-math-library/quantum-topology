import Canon.AlgebraicTopology.Quasicategory.Presentable.Basic

universe w u

namespace SSet.FunPreservingColimitsWidening

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial

/-- The instance: the identity of the inner horn `Λ[2, 1]` lies in `Fun^L(Λ[2, 1], Λ[2, 1])`,
the functors that preserve `w`-small colimits. -/
theorem id_mem_funPreservingColimits_horn :
    diagramVertex (𝟙 (Λ[2, 1] : SSet.{u})) ∈
      (funPreservingColimits.{w} (Λ[2, 1] : SSet.{u}) Λ[2, 1]).obj (Opposite.op ⦋0⦌) := by
  have hF : homOfVertex (diagramVertex (𝟙 (Λ[2, 1] : SSet.{u}))) = 𝟙 _ := by
    simp only [homOfVertex, diagramVertex, Equiv.symm_apply_apply, uncurry_curry,
      lift_fst_assoc, Category.id_comp]
  have hP : PreservesSmallColimits.{w} (𝟙 (Λ[2, 1] : SSet.{u})) := by
    intro K hK p c hc
    rw [MapsToColimit, Category.comp_id]
    exact ⟨c, by simp only [NatTrans.id_app, id_apply], rfl, hc⟩
  have hmem : ∀ {X : SSet.{u}} {S : X _⦋0⦌ → Prop} {x : X _⦋0⦌}, S x →
      x ∈ (fullSubcomplex X S).obj (Opposite.op ⦋0⦌) := fun {X S x} hx => by
    have h : ∀ f : ⦋0⦌ ⟶ ⦋0⦌, X.map f.op x = x := fun f => by
      rw [SimplexCategory.isTerminalZero.hom_ext f (𝟙 _)]
      simp only [op_id, CategoryTheory.Functor.map_id, id_apply]
    show ∀ f : ⦋0⦌ ⟶ ⦋0⦌, S (X.map f.op x)
    intro f
    rwa [h]
  exact hmem (by rw [hF]; exact hP)

/-- The dropped hypothesis fails at that instance: `Λ[2, 1]` is not a quasi-category. The
identity of `Λ[2, 1]` would extend to `Δ[2]`, and the image of the top simplex would have all
three vertices, which no simplex of the horn has. -/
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

end SSet.FunPreservingColimitsWidening
