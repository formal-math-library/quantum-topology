import Canon.AlgebraicTopology.Quasicategory.InnerFibration
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

universe u

open CategoryTheory Limits Simplicial

namespace SSet.IsofibrationWidening

/-- The inner horn `Λ[2, 1]` is not a quasi-category: the identity of `Λ[2, 1]`, a horn in
`Λ[2, 1]`, has no filler, since a filler `Δ[2] ⟶ Λ[2, 1]` would send the top simplex of `Δ[2]`
to a simplex of the horn which meets every vertex, hence is not in the horn.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 1.1.17.
See more: Riehl, Complicial sets, an overture, arXiv:1610.06801, Definition 1.1.1; Riehl–Verity,
Infinity category theory from scratch, 1.2.2; Riehl–Verity, ∞-Cosmoi for Lean (blueprint),
Definition 1.2.34.
Catalogue: ht-def-isofibration-of-categories. -/
theorem not_quasicategory_horn₂₁ : ¬ (Λ[2, 1] : SSet.{u}).Quasicategory := by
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

/-- Degenerate witness: the identity of the inner horn `Λ[2, 1]` is in `SSet.isofibrations`,
although its domain and codomain are not quasi-categories (`not_quasicategory_horn₂₁`), so that
Riehl–Verity's definition does not apply to it.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 1.1.17.
See more: Riehl, Complicial sets, an overture, arXiv:1610.06801, Definition 1.1.1; Riehl–Verity,
Infinity category theory from scratch, 1.2.2; Riehl–Verity, ∞-Cosmoi for Lean (blueprint),
Definition 1.2.34.
Catalogue: ht-def-isofibration-of-categories. -/
theorem isofibrations_id_horn₂₁ :
    isofibrations (𝟙 (Λ[2, 1] : SSet.{u})) ∧ ¬ (Λ[2, 1] : SSet.{u}).Quasicategory :=
  ⟨⟨innerFibrations.id_mem _, inferInstance⟩, not_quasicategory_horn₂₁⟩

/-- Witness: the projection `N(Fin 2) × Λ[2, 1] ⟶ Λ[2, 1]` is in `SSet.isofibrations`, and its
codomain `Λ[2, 1]` is not a quasi-category, so that Riehl–Verity's definition, stated for maps
between quasi-categories, does not apply to it. It is the base change of the isofibration
`N(Fin 2) ⟶ Δ[0]` along `Λ[2, 1] ⟶ Δ[0]`; inner fibrations and maps with the right lifting
property against the vertex `Δ[0] ⟶ J` are stable under base change.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 1.1.17.
See more: Riehl, Complicial sets, an overture, arXiv:1610.06801, Definition 1.1.1; Riehl–Verity,
Infinity category theory from scratch, 1.2.2; Riehl–Verity, ∞-Cosmoi for Lean (blueprint),
Definition 1.2.34.
Catalogue: ht-def-isofibration-of-categories. -/
theorem isofibrations_prod_snd_horn₂₁ :
    isofibrations (prod.snd : nerve (Fin 2) ⨯ (Λ[2, 1] : SSet.{0}) ⟶ Λ[2, 1]) ∧
      ¬ (Λ[2, 1] : SSet.{0}).Quasicategory := by
  have sq : IsPullback (prod.fst : nerve (Fin 2) ⨯ (Λ[2, 1] : SSet.{0}) ⟶ _) prod.snd
      (stdSimplex.isTerminalObj₀.from (nerve (Fin 2)))
      (stdSimplex.isTerminalObj₀.from Λ[2, 1]) :=
    IsPullback.of_is_product' (prodIsProd _ _) _
  have hin : innerFibrations (stdSimplex.isTerminalObj₀.from (nerve (Fin 2))) :=
    ((quasicategory_iff_of_isTerminal _ stdSimplex.isTerminalObj₀).mp inferInstance).mem
  have hlift : HasLiftingProperty (const coherentIso.x₀ : Δ[0] ⟶ coherentIso.{0})
      (stdSimplex.isTerminalObj₀.from (nerve (Fin 2))) :=
    ⟨fun {f _} _ ↦ ⟨⟨{
      l := stdSimplex.isTerminalObj₀.from _ ≫ f
      fac_left := by
        rw [← Category.assoc,
          stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (𝟙 _), Category.id_comp]
      fac_right := stdSimplex.isTerminalObj₀.hom_ext _ _ }⟩⟩⟩
  exact ⟨⟨MorphismProperty.IsStableUnderBaseChange.of_isPullback sq hin,
    sq.hasLiftingProperty _⟩, not_quasicategory_horn₂₁⟩

/-- A standard case: the map `N(Fin 2) ⟶ Δ[0]` from the nerve of the free-living arrow to the point
is in `SSet.isofibrations`, and both its domain and its codomain are quasi-categories.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 1.1.17.
See more: Riehl, Complicial sets, an overture, arXiv:1610.06801, Definition 1.1.1; Riehl–Verity,
Infinity category theory from scratch, 1.2.2; Riehl–Verity, ∞-Cosmoi for Lean (blueprint),
Definition 1.2.34.
Catalogue: ht-def-isofibration-of-categories. -/
theorem isofibrations_nerve_fin2_to_point :
    isofibrations (stdSimplex.isTerminalObj₀.from (nerve (Fin 2))) ∧
      (nerve (Fin 2)).Quasicategory ∧ (Δ[0] : SSet.{0}).Quasicategory := by
  have hq : (Δ[0] : SSet.{0}).Quasicategory :=
    ⟨fun _ _ _ _ _ ↦ ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩
  refine ⟨⟨((quasicategory_iff_of_isTerminal _ stdSimplex.isTerminalObj₀).mp
    inferInstance).mem, ⟨fun {f _} _ ↦ ⟨⟨{
      l := stdSimplex.isTerminalObj₀.from _ ≫ f
      fac_left := ?_
      fac_right := stdSimplex.isTerminalObj₀.hom_ext _ _ }⟩⟩⟩⟩, inferInstance, hq⟩
  rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (𝟙 _), Category.id_comp]

end SSet.IsofibrationWidening
