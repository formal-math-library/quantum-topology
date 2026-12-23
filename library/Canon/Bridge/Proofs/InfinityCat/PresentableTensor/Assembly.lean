import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.Exponential
import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.InducedFunctor
import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.SpacesObject
import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.SymmetricMonoidal
import Canon.InfinityFoundations.AdjointFunctor.Proofs
import Canon.InfinityCat.PresentableTensor.Statements

/-!
# The tensor product of presentable infinity-categories, from its inputs

The inputs are the universal functor into the functors with left adjoints, together with its
family of arrows, and the presentability of colimit preserving functors.

See more: Lurie, *Higher algebra*, Propositions 4.8.1.15 to 4.8.1.17.

## Main definitions and results

* `InfinityCat.HasUniversalEvaluation`: the first input; it gives universal bilinear maps.
* `InfinityCat.presentableCategories_tensorProduct_of_inputs`: the theorem.
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed SimplicialCategory
  Simplicial Opposite SSet

noncomputable section

namespace InfinityCat

/-- Presentable `C` and `D` have a universal map of two variables to `RFun(Cᵒᵖ, D)` whose value
at `(c, d)` has a universal arrow from `d` to its value at `c`. -/
def HasUniversalEvaluation : Prop :=
  ∀ (C D : SSet.{w + 1}) [C.Quasicategory] [D.Quasicategory],
    IsPresentable.{w} C → IsPresentable.{w} D →
      ∃ (_ : SSet.Quasicategory (rightAdjointFunctors C.op D : SSet.{w + 1}))
        (_ : IsPresentable.{w} (rightAdjointFunctors C.op D : SSet.{w + 1}))
        (P : C ⊗ D ⟶ (rightAdjointFunctors C.op D : SSet.{w + 1}))
        (φ : edgewiseSubdivision.obj (C ⊗ D) ⟶ edgewiseSubdivision.obj D),
        IsArrowFamily (snd C D) (evalPair (uncurry (rightAdjointFunctors C.op D).ι)) P φ ∧
        IsUniversalFamily (snd C D) (evalPair (uncurry (rightAdjointFunctors C.op D).ι)) P φ ∧
        diagramVertex P ∈ separatelyCocontinuousMaps.{w} C D
          (rightAdjointFunctors C.op D : SSet.{w + 1}) ∧
        ∀ (E : SSet.{w + 1}) [Quasicategory E],
          (∀ (K : SSet.{w + 1}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E) →
            RestrictsToEquivalence P
              (cocontinuousMaps.{w} (rightAdjointFunctors C.op D : SSet.{w + 1}) E)
              (separatelyCocontinuousMaps.{w} C D E)

/-- A universal evaluation gives universal bilinear maps. -/
theorem HasUniversalEvaluation.hasUniversalBilinearMaps (h : HasUniversalEvaluation.{w}) :
    HasUniversalBilinearMaps.{w, w + 1} := fun C D => by
  obtain ⟨_, hR, P, -, -, -, -, hU⟩ := h C.carrier D.carrier C.isPresentable D.isPresentable
  exact ⟨⟨_, inferInstance, hR⟩, P, hU⟩

/-- **The tensor product of presentable infinity-categories, from its inputs.** -/
theorem presentableCategories_tensorProduct_of_inputs
    (hE : HasUniversalEvaluation.{w})
    (hL : ∀ (C D : SSet.{w + 1}) [C.Quasicategory] [D.Quasicategory],
      IsPresentable.{w} C → IsPresentable.{w} D →
        IsPresentable.{w}
          (fullSubcomplex ((ihom C).obj D) (cocontinuousMaps.{w} C D) : SSet.{w + 1})) :
    IsSymmetricMonoidal PrLTensor.proj.{w, w + 1} ∧
    (∃ (_ : SSet.Quasicategory SSet.infinityCategoryOfSpaces.{w})
      (hS : IsPresentable.{w} SSet.infinityCategoryOfSpaces.{w}),
      IsCoCartesianEdge PrLTensor.proj.{w, w + 1}
        (PrLTensor.objectEdge hS SSet.kanComplexNerve.point.{w})) ∧
    (∃ P : ∀ (C D : SSet.{w + 1}) [C.Quasicategory] [D.Quasicategory],
        IsPresentable.{w} C → IsPresentable.{w} D →
          (C ⊗ D ⟶ (rightAdjointFunctors C.op D : SSet.{w + 1})),
      (∀ (C D : SSet.{w + 1}) [C.Quasicategory] [D.Quasicategory]
          (hC : IsPresentable.{w} C) (hD : IsPresentable.{w} D),
        ∃ (_ : SSet.Quasicategory (rightAdjointFunctors C.op D : SSet.{w + 1}))
          (hR : IsPresentable.{w} (rightAdjointFunctors C.op D : SSet.{w + 1}))
          (hP : homEquiv' (C ⊗ D) (rightAdjointFunctors C.op D : SSet.{w + 1}) (P C D hC hD) ∈
            (biCocontinuousFunctors.{w} C D
              (rightAdjointFunctors C.op D : SSet.{w + 1})).obj (op ⦋0⦌)),
          IsCoCartesianEdge PrLTensor.proj
            (PrLTensor.bilinearEdge hC hD hR (P C D hC hD) hP)) ∧
      ∀ (C D C' D' : SSet.{w + 1}) [C.Quasicategory] [D.Quasicategory] [C'.Quasicategory]
          [D'.Quasicategory] (hC : IsPresentable.{w} C) (hD : IsPresentable.{w} D)
          (hC' : IsPresentable.{w} C') (hD' : IsPresentable.{w} D') (F : C ⟶ C') (G : D ⟶ D'),
        SSet.PreservesSmallColimits.{w} F → SSet.PreservesSmallColimits.{w} G →
          (∃ GR : D' ⟶ D, IsLeftAdjoint G GR) ∧
          (∃ T : (rightAdjointFunctors C.op D : SSet.{w + 1}) ⟶
              (rightAdjointFunctors C'.op D' : SSet.{w + 1}),
            SSet.PreservesSmallColimits.{w} T ∧
              SSet.NatEquiv ((F ⊗ₘ G) ≫ P C' D' hC' hD') (P C D hC hD ≫ T)) ∧
          ∀ T : (rightAdjointFunctors C.op D : SSet.{w + 1}) ⟶
              (rightAdjointFunctors C'.op D' : SSet.{w + 1}),
            SSet.PreservesSmallColimits.{w} T →
            SSet.NatEquiv ((F ⊗ₘ G) ≫ P C' D' hC' hD') (P C D hC hD ≫ T) →
            ∀ GR : D' ⟶ D, IsLeftAdjoint G GR →
              ∃ R : (rightAdjointFunctors C'.op D' : SSet.{w + 1}) ⟶
                  (rightAdjointFunctors C.op D : SSet.{w + 1}),
                R ≫ (rightAdjointFunctors C.op D).ι =
                    (rightAdjointFunctors C'.op D').ι ≫ (ihom C'.op).map GR ≫
                      (MonoidalClosed.pre (SSet.opFunctor.map F)).app D ∧
                  IsLeftAdjoint T R) ∧
    ∀ (C D : SSet.{w + 1}) [C.Quasicategory] [D.Quasicategory],
      IsPresentable.{w} C → IsPresentable.{w} D →
        (∃ _ : SSet.Quasicategory (cocontinuousFunctors.{w} C D : SSet.{w + 1}),
          IsPresentable.{w} (cocontinuousFunctors.{w} C D : SSet.{w + 1})) ∧
        ∀ (A : SSet.{w + 1}) [A.Quasicategory], IsPresentable.{w} A →
          ∃ Φ : ((core ((ihom A).obj (cocontinuousFunctors.{w} C D : SSet.{w + 1})) ⊓
                cocontinuousFunctors.{w} A (cocontinuousFunctors.{w} C D : SSet.{w + 1}) :
                  Subcomplex _) : SSet.{w + 1}) ⟶
              ((core ((ihom (C ⊗ A)).obj D) ⊓ biCocontinuousFunctors.{w} C A D :
                Subcomplex _) : SSet.{w + 1}),
            Φ ≫ Subcomplex.ι _ =
                Subcomplex.ι _ ≫ (ihom A).map (cocontinuousFunctors.{w} C D).ι ≫
                  MonoidalClosed.curry ((α_ C A _).hom ≫ (C ◁ (ihom.ev A).app _) ≫
                    (ihom.ev C).app D) ∧
              InfinityFoundations.IsHomotopyEquivalence Φ := by
  refine ⟨PrLTensor.isSymmetricMonoidal_proj hE.hasUniversalBilinearMaps hasUniversalObject,
    exists_isCoCartesianEdge_objectEdge_point, ?_, fun C D _ _ hC hD => ⟨⟨?_, ?_⟩, fun A _ _ => ?_⟩⟩
  · choose q hR P φ hφ hu hP hU using hE
    refine ⟨fun C D _ _ hC hD => P C D hC hD, fun C D _ _ hC hD => ?_, ?_⟩
    · refine ⟨q C D hC hD, hR C D hC hD, ?_, ?_⟩
      · have := q C D hC hD
        rw [biCocontinuousFunctors_eq]
        exact (vertex_mem_fullSubcomplex_iff _).2 (hP C D hC hD)
      · have := q C D hC hD
        exact PrLTensor.isCoCartesianEdge_bilinearEdge hC hD _ _ _ (hU C D hC hD)
    · intro C D C' D' _ _ _ _ hC hD hC' hD' F G hF hG
      have := q C D hC hD
      have := q C' D' hC' hD'
      have hE' : ∀ (K : SSet.{w + 1}) (_ : ∀ n, Small.{w} (K.obj n)),
          HasColimitsOfShape K (rightAdjointFunctors C'.op D' : SSet.{w + 1}) :=
        fun K hK => (hR C' D' hC' hD').hasColimitsOfShape hK
      refine ⟨((InfinityFoundations.adjointFunctorTheorem_proved.1 D D' hD hD' G).1).2 hG, ?_,
        fun T hT e GR hGR => ?_⟩
      · have hV : diagramVertex ((F ⊗ₘ G) ≫ P C' D' hC' hD') ∈
            separatelyCocontinuousMaps.{w} C D
              (rightAdjointFunctors C'.op D' : SSet.{w + 1}) := by
          have h := hP C' D' hC' hD'
          change _ ∧ _ at h ⊢
          rw [homOfVertex_diagramVertex_eq] at h ⊢
          exact preservesColimitsInEachVariable_tensorHom_comp hF hG h
        obtain ⟨T, hT, e⟩ := (hU C D hC hD _ hE').exists_induced _ hV
        refine ⟨T, ?_, e⟩
        rwa [cocontinuousMaps, Set.mem_ofPred_eq, homOfVertex_diagramVertex_eq] at hT
      · obtain ⟨FR, hFR⟩ :=
          ((InfinityFoundations.adjointFunctorTheorem_proved.1 C C' hC hC' F).1).2 hF
        obtain ⟨U, hTU⟩ := ((InfinityFoundations.adjointFunctorTheorem_proved.1 _ _
          (hR C D hC hD) (hR C' D' hC' hD') T).1).2 hT
        obtain ⟨R, hR'⟩ := exists_rightAdjointFunctors_map hFR hGR
        exact ⟨R, hR', isLeftAdjoint_induced hGR (hu C D hC hD) (hφ C D hC hD)
          (hu C' D' hC' hD') (hφ C' D' hC' hD') hTU e hR'⟩
  · rw [cocontinuousFunctors_eq]
    infer_instance
  · exact hL C D hC hD
  · exact exists_isHomotopyEquivalence_exponential fun K hK => hD.hasColimitsOfShape hK

end InfinityCat
