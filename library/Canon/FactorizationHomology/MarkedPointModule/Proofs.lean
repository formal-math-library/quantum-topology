/-
Endomorphisms of distinguished objects as Hamiltonian reductions: the proof.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Existence.CoefficientReadings
import Canon.Bridge.Proofs.FactorizationHomology.Existence.Marked
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.Assembly
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.ClosedValue
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedPointReadingProof
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.PunctureReadingOf
import Canon.FactorizationHomology.MarkedPointModule.Statements
import Canon.Lemmas.FactorizationHomology.SurfaceSmall
import Canon.Lemmas.Manifold.SmallCompact

/-!
# The endomorphisms of the distinguished object: proof

The proof of `FactorizationHomology.nonempty_end_linearEquiv_reduction`, from the existence of the
two factorization homologies and the readings at the puncture, at the closed surface and at the
marked point.
-/

universe w

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalRightAction PrTensor
  InfinityCat

namespace FactorizationHomology

-- the morphisms of simplicial sets as in the statement, whatever the imports
attribute [local instance 10000] CategoryStruct.toQuiver

/-- **The endomorphisms of the distinguished object and of an inserted object are quantum
Hamiltonian reductions** (Ben-Zvi, Brochier and Jordan, Theorem 5.4).

Route: for Proposition 4.2 (the maps into the algebras of endomorphisms),
`Canon.LoopedAction.momentMap` at the puncture and `Canon.InternalEnd.exists_momentMap` at the
point.  For Proposition 5.5 (morphisms between pure tensors),
`Canon.exists_linearEquiv_end_loopTensor` in the category of modules with a loop over the coend
algebra, to which `FactorizationHomology.Bridge.nonempty_algEquiv_end_loopTensor` transports.  That
the endomorphisms are those of the induced module, for every `N`, is the universal property of the
inserted object in that category (`FactorizationHomology.Bridge.existsUnique_hom_insertedGenerator`,
`FactorizationHomology.Bridge.isInducedEnd_of_algEquiv`).
Departures: in place of the decomposition (5.1) by excision, universal shifts at the puncture
(`FactorizationHomology.Bridge.exists_isUniversal_punctureShift`) and, for the closed surface,
`Canon.LoopedAction.exists_isFactorizationHomology_end`; in place of (5.2), the relative tensor
product over the annulus as a universal shift for discs with their loops
(`Supplements.isAnnulusTensorProduct` and
`Supplements.exists_isUniversal_of_isAnnulusTensorProduct`), along the equivalence
`Supplements.exists_loopedEquivalence` of the module categories of the punctured surface.  The
existence clauses are not argued in the source: for the two factorization homologies,
`FactorizationHomology.Bridge.PlanesPseudo.exists_punctureModule` and
`FactorizationHomology.Bridge.exists_isMarkedFactorizationHomologyOf`; for the relative tensor
product, `Supplements.isUniversal_loopTensorShift`.  The statement is first reduced to readings at
the puncture, the closed surface and the marked point
(`FactorizationHomology.Bridge.nonempty_end_linearEquiv_reduction_of_readings`), which are
`FactorizationHomology.Bridge.Puncture.punctureReading_of_isPunctureMonodromyOf`,
`FactorizationHomology.Bridge.closedReading_of_isDistinguishedObject` and
`FactorizationHomology.Bridge.markedPointReading`. -/
theorem nonempty_end_linearEquiv_reduction_proved {k : Type w} [Field k] (A : Pr.{w, w, w+1} k)
    [IsLocallyFinitelyPresentable.{w} A.carrier] [MonoidalCategory A.carrier]
    [BraidedCategory A.carrier] [Pr.IsTensorCategory k A] [HasCoequalizers A.carrier]
    [∀ X : A.carrier, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : A.carrier, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
    [LFPCat.IsTensorCategory (⟨⟨A.carrier⟩⟩ : LFPCat.{w, w, w+1} k)]
    (habelian : Nonempty (Abelian A.carrier))
    (hrigid : LFPCat.IsRigid (⟨⟨A.carrier⟩⟩ : LFPCat.{w, w, w+1} k))
    (θ : 𝟭 A.carrier ≅ 𝟭 A.carrier) (hθ : TensorCat.IsTwist θ)
    (S : Surface.{w + 1} false) [CompactSpace S] [ConnectedSpace S]
    [BoundarylessManifold S.corners S] (e : Surface.plane.{w + 1} false ⟶ S)
    (S' : Surface.{w + 1} false) (j : S' ⟶ S) (c : Surface.plane.{w + 1} false ⟶ S')
    (hc : Surface.IsPlaneBesidePuncture e j c) :
    (∃ (𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k) (M : Pr.{w, w, w+1} k)
        (_ : MonoidalRightAction A.carrier M.carrier) (O : M.carrier)
        (Γ : ∀ (m : M.carrier) (a : A.carrier), m ⊙ᵣ a ≅ m ⊙ᵣ a) (D : Pr.{w, w, w+1} k)
        (OS : D.carrier),
        IsIntervalModuleOf 𝔽 c A θ M ∧ IsDistinguishedObject 𝔽 S' M O ∧
          IsPunctureMonodromyOf 𝔽 e j c A M Γ ∧ IsDistinguishedObject 𝔽 S D OS) ∧
      Nonempty (BraidedCategory.CoendAlgebra A.carrier) ∧
      ∀ (F : BraidedCategory.CoendAlgebra A.carrier)
        (𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k) (M : Pr.{w, w, w+1} k)
        [MonoidalRightAction A.carrier M.carrier] (O : M.carrier)
        (Γ : ∀ (m : M.carrier) (a : A.carrier), m ⊙ᵣ a ≅ m ⊙ᵣ a),
        IsIntervalModuleOf 𝔽 c A θ M → IsDistinguishedObject 𝔽 S' M O →
        IsPunctureMonodromyOf 𝔽 e j c A M Γ →
        ∃ (_ : (actionLeft A.carrier O).IsLeftAdjoint) (momentMap : F.toMon ⟶ internalEnd O),
          (∀ momentMap' : F.toMon ⟶ internalEnd O,
              (∃ G : ∀ (m : M.carrier) (a : A.carrier), m ⊙ᵣ a ≅ m ⊙ᵣ a,
                IsConjugateAt O Γ G ∧ IsMomentMap F O G momentMap'.hom) ↔ momentMap' = momentMap) ∧
          (∀ (D : Pr.{w, w, w+1} k) (OS : D.carrier), IsDistinguishedObject 𝔽 S D OS →
            ∃ ε : F.toMon ⟶ Mon.trivial A.carrier,
              (∀ ε' : F.toMon ⟶ Mon.trivial A.carrier, F.IsCounit ε' ↔ ε' = ε) ∧
                Bimod.IsHamiltonianReduction k (End OS)ᵐᵒᵖ momentMap ε) ∧
          ∀ (𝕄 : Pr.{w, w, w+1} k) [MonoidalRightAction A.carrier 𝕄.carrier]
            [Pr.IsRightModuleCategory k A 𝕄]
            (E : TensorCat.BraidedModuleCategory A.carrier 𝕄.carrier),
            (∃ (D : Pr.{w, w, w+1} k) (T : M.carrier ⥤ 𝕄.carrier ⥤ D.carrier),
              Supplements.IsAnnulusTensorProduct k Γ E T) ∧
            (∀ φ, E.IsBalancedBy θ φ → ∃ (𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k)
              (D : Pr.{w, w, w+1} k) (i : 𝕄.carrier ⥤ D.carrier),
              IsMarkedFactorizationHomologyOf 𝔾 A θ 𝕄 E φ ∧ IsPointPushforward 𝔾 e 𝕄 D i) ∧
            (∀ φ (𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k) (D : Pr.{w, w, w+1} k)
              (i : 𝕄.carrier ⥤ D.carrier), IsMarkedFactorizationHomologyOf 𝔾 A θ 𝕄 E φ →
              IsPointPushforward 𝔾 e 𝕄 D i → ∃ T : M.carrier ⥤ 𝕄.carrier ⥤ D.carrier,
                Supplements.IsAnnulusTensorProduct k Γ E T ∧ Nonempty (T.obj O ≅ i)) ∧
            ∀ N : 𝕄.carrier, ∃ (_ : (actionLeft A.carrier N).IsLeftAdjoint)
              (ρ : F.toMon ⟶ Mon.braidedOpposite (internalEnd N)),
              (∀ ρ' : F.toMon ⟶ Mon.braidedOpposite (internalEnd N),
                  IsMomentMap F N E.aut ρ'.hom ↔ ρ' = ρ) ∧
                ∀ (D : Pr.{w, w, w+1} k) (T : M.carrier ⥤ 𝕄.carrier ⥤ D.carrier)
                  (i : 𝕄.carrier ⥤ D.carrier), Supplements.IsAnnulusTensorProduct k Γ E T →
                  Nonempty (T.obj O ≅ i) →
                  IsInducedEnd k (End (i.obj N))ᵐᵒᵖ momentMap ρ ∧
                    (PreservesColimitsOfSize.{w, w} (actionLeft A.carrier N).rightAdjoint →
                      Bimod.IsHamiltonianReduction k (End (i.obj N))ᵐᵒᵖ momentMap ρ) := by
  have hA : LFPCat.IsTensorCategory (⟨⟨A.carrier⟩⟩ : LFPCat.{w, w, w+1} k) := inferInstance
  have hab : ∃ h : Abelian A.carrier, h.toPreadditive = A.preadditive := by
    obtain ⟨h⟩ := habelian
    have := subsingleton_preadditive_of_hasBinaryBiproducts (C := A.carrier)
    exact ⟨h, Subsingleton.elim _ _⟩
  refine Bridge.nonempty_end_linearEquiv_reduction_of_readings A hA hab
    (fun x hx => (hrigid x hx).imp (fun ⟨Y, ⟨p⟩⟩ => ⟨{ rightDual := Y, exact := p }⟩)
      fun ⟨Z, ⟨p⟩⟩ => ⟨{ leftDual := Z, exact := p }⟩)
    θ hθ S e S' j c hc ?_ ?_ ?_ ?_ ?_
  · obtain ⟨_, ⟨D⟩⟩ := Bridge.exists_standardReadings_coefficientPlanes hA hθ
    have := Manifold.small_of_compactSpace_chartedSpace S.model S
    have : Small.{w} S := small_lift.{w + 1, w, 0} S
    have : Small.{w} S' := Surface.small_of_hom j
    obtain ⟨𝔽, M, _, O, Γ, DS, OS, -, h⟩ := Bridge.PlanesPseudo.exists_punctureModule _
      (Bridge.hasSelections_coefficientPlanes hA hθ) D hθ hc
    exact ⟨𝔽, M, _, O, Γ, DS, OS, h⟩
  · exact fun 𝕄 _ _ => Bridge.exists_isMarkedFactorizationHomologyOf A hθ e 𝕄
  · intro _ M₀ _ _ h hp 𝔽 M _ O Γ hM hO hΓ
    exact Bridge.Puncture.punctureReading_of_isPunctureMonodromyOf hθ h hc hp hM hO hΓ
  · intro M₀ _ _ h 𝔽 M _ hM D OS hOS
    exact Bridge.closedReading_of_isDistinguishedObject hθ h hM.1.1 hOS
  · intro M₀ _ _ h E₀ σ₀ hσ₀ B L hL G adj _ _ 𝕄 _ _ EM φ 𝔾 D i hGG hi
    have : BoundarylessManifold S'.corners S' := ⟨fun x =>
      (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint x).2 fun hx =>
        (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
          BoundarylessManifold.isInteriorPoint ((Surface.Hom.isBoundaryPoint_iff j x).2 hx)⟩
    exact Bridge.markedPointReading hθ hc (Surface.isProperAtEnd_of_comp_eq hc.1 hc.2) h hGG hi
      E₀ σ₀ hσ₀ B L hL G adj

end FactorizationHomology
