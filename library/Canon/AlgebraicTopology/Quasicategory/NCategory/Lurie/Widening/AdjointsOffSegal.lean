import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal
import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal.Looping
import Canon.AlgebraicTopology.SimplicialCategory.FreeAdjunction


open CategoryTheory Opposite Simplicial SimplexCategory unitInterval

namespace CategoryTheory.NFoldSimplicialObject.HasAdjoints.WideningProbe

abbrev simplexTwoFold : NFoldSimplicialObject 2 DeltaGenerated.{0} :=
  Pi.eval (fun _ : Fin 2 => SimplexCategoryᵒᵖ) 1 ⋙ Δ[1] ⋙ TopCat.discrete ⋙
    TopCat.toDeltaGenerated

theorem not_isSegalSpace_simplexTwoFold : ¬ IsSegalSpace simplexTwoFold := by
  intro h
  have hI : PathConnectedSpace I :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)
  have hdisc : ∀ (a b : TopCat.toDeltaGenerated.obj (TopCat.discrete.obj (Δ[1] _⦋1⦌))),
      Joined a b → a = b := by
    rintro a b ⟨γ⟩
    have := PreconnectedSpace.constant (Y := TopCat.discrete.obj (Δ[1] _⦋1⦌)) (α := I)
      inferInstance ((DeltaGenerated.coreflectorAdjunction.counit.app
        (TopCat.discrete.obj (Δ[1] _⦋1⦌))).hom.comp γ.toContinuousMap).continuous
      (x := 0) (y := 1)
    simp only [ContinuousMap.comp_apply, Path.coe_toContinuousMap, γ.source, γ.target] at this
    exact this
  have hc := h.2 0 (fun _ => op ⦋0⦌) (fun _ => op ⦋1⦌)
  obtain ⟨c, hc'⟩ := hc.1.2 (.mk (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))
  induction c with | mk x => ?_
  have hx := hdisc _ _ (Quotient.exact hc')
  have h0 := congrArg (fun s : Δ[1] _⦋1⦌ => s 0) hx
  have h1 := congrArg (fun s : Δ[1] _⦋1⦌ => s 1) hx
  exact absurd (h0.symm.trans h1) (by decide)

end CategoryTheory.NFoldSimplicialObject.HasAdjoints.WideningProbe
