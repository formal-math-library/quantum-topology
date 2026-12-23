import Canon.HigherFusion.Ribbon.FixedPoint.Proofs.CalculusValues
import Canon.HigherFusion.Ribbon.FixedPoint.Proofs.CoherentMaps
import Canon.HigherFusion.Ribbon.FixedPoint.Proofs.HornExtension
import Canon.HigherFusion.Ribbon.Proofs.BoxIndex
import Canon.Lemmas.FurtherNotions.MappingSpace.Ends
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.UliftFibration

/-!
# The functors between two rigid braided categories

The (∞,1)-category of rigid braided monoidal (∞,1)-categories consists of families of graphical
calculi and their maps.  Its mapping spaces are the right ones: the functors between two rigid
braided monoidal (∞,1)-categories are the coherent transformations between them.

## Main definition

* `Supplements.functorsOfMaps`: the families of maps between two calculi, as functors.

## Main results

* `Supplements.isPullback_functorsOfMaps`: they are all the functors between the two calculi.
* `Supplements.exists_isWeakEquivalence_coherentNat_braidedSpace`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherBord
  HigherCat HigherFusion HomotopicalAlgebra Limits
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace Supplements

/-- A solid framing over a simplex is one over a point with an operator to the simplex. -/
def solidFramings.toOperators (p : SimplexCategory) :
    solidFramings p ⟶ operatorsOver (solidFramings ⦋0⦌) p where
  app _ := ↾fun x => ((x.1, OrderHom.const _ 0), x.2)

instance (p : SimplexCategory) :
    (CategoryOfElements.map (solidFramings.toOperators p)).IsEquivalence where
  faithful := ⟨fun h => Subtype.ext (congrArg (fun f => f.1) h)⟩
  full := ⟨fun {_ y} f => ⟨⟨f.1, Prod.ext
    (congrArg (fun z : (operatorsOver (solidFramings ⦋0⦌) p).obj y.1 => z.1.1) f.2)
    (congrArg (fun z : (operatorsOver (solidFramings ⦋0⦌) p).obj y.1 => z.2) f.2)⟩, rfl⟩⟩
  essSurj := ⟨fun x => ⟨⟨x.1, (x.2.1.1, x.2.2)⟩, ⟨eqToIso (congrArg (Sigma.mk x.1)
    (Prod.ext (Prod.ext rfl (OrderHom.ext _ _ (funext fun _ => Subsingleton.elim (α := Fin 1) _ _)))
      rfl))⟩⟩⟩

variable {F F' : (solidFramings ⦋0⦌).Elements ⥤ SSet.{0}}

/-- The constant family of a calculus. -/
abbrev constantCalculus (hF : IsCalculusFamily F) (p : SimplexCategory) : CalculusFunctors p :=
  (CalculusFunctors.restrict _ (keepsVertices_map (p.const ⦋0⦌ 0))).obj ⟨F, hF⟩

/-- The families of maps between two calculi are families of functors. -/
def functorsOfMaps (hF : IsCalculusFamily F) (hF' : IsCalculusFamily F') :
    CobordismLurie.liftSSet.{1} (familyMaps F F') ⟶ braidedSpace _⦋1⦌ where
  app p := ↾fun φ => ComposableArrows.mk₁ (ObjectProperty.homMk
    (Functor.whiskerLeft (CategoryOfElements.map (solidFramings.toOperators p.unop)) φ.down) :
      constantCalculus hF p.unop ⟶ constantCalculus hF' p.unop)
  naturality p q θ := by
    apply ConcreteCategory.hom_ext
    intro φ
    exact functorDiagram_injective (p := q.unop) rfl

/-- They are all the functors between the two calculi. -/
theorem isPullback_functorsOfMaps (hF : IsCalculusFamily F) (hF' : IsCalculusFamily F') :
    IsPullback (functorsOfMaps hF hF') (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))
      (ends braidedSpace) (lift (SSet.const (brdStrings.hom.app _ ⟨F, hF⟩))
        (SSet.const (brdStrings.hom.app _ ⟨F', hF'⟩)) :
          Δ[0] ⟶ braidedSpace _⦋0⦌ ⊗ braidedSpace _⦋0⦌) := by
  refine IsPullback.of_forall_isPullback_app fun p => (Types.isPullback_iff _ _ _ _).2
    ⟨?_, fun φ ψ h => ?_, fun s t h => ?_⟩
  · apply ConcreteCategory.hom_ext
    intro φ
    exact Prod.ext (ComposableArrows.ext₀ (C := CalculusFunctors p.unop) rfl)
      (ComposableArrows.ext₀ (C := CalculusFunctors p.unop) rfl)
  · refine ULift.down_injective (((Functor.whiskeringLeft _ _ SSet.{0}).obj
      (CategoryOfElements.map (solidFramings.toOperators p.unop))).map_injective
        (X := overOperators F p.unop) (Y := overOperators F' p.unop)
          (NatTrans.ext (funext fun x => Arrow.mk_injective _ _ ?_)))
    exact congrArg (fun s => (functorDiagram (p := p.unop) s).obj x) h.1
  · obtain ⟨A, B, f, rfl⟩ := ComposableArrows.mk₁_surjective s
    have hA : A = constantCalculus hF p.unop :=
      congrArg (fun z => ComposableArrows.left (C := CalculusFunctors p.unop) z.1) h
    have hB : B = constantCalculus hF' p.unop :=
      congrArg (fun z => ComposableArrows.left (C := CalculusFunctors p.unop) z.2) h
    subst hA hB
    obtain ⟨φ, hφ⟩ := ((Functor.whiskeringLeft _ _ SSet.{0}).obj
      (CategoryOfElements.map (solidFramings.toOperators p.unop))).map_surjective
        (X := overOperators F p.unop) (Y := overOperators F' p.unop) f.hom
    exact ⟨ULift.up φ, congrArg ComposableArrows.mk₁ (ObjectProperty.hom_ext _ hφ),
      SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)⟩

/-- Equivalent diagrams have the same coherent transformations. -/
theorem AreEquivalent.exists_isWeakEquivalence_coherentNat {D : Type} [SmallCategory D]
    {A A' B B' : D ⥤ SSet.{0}} (h : AreEquivalent A A') (h' : AreEquivalent B B')
    (hB : ∀ d, SSet.KanComplex (B.obj d)) (hB' : ∀ d, SSet.KanComplex (B'.obj d)) :
    ∃ f : coherentNat A B ⟶ coherentNat A' B', IsWeakEquivalence f := by
  obtain ⟨M, a, a', -, ha, ha'⟩ := h
  obtain ⟨N, b, b', hN, hb, hb'⟩ := h'
  have k {A B : D ⥤ SSet.{0}} (hB : ∀ d, SSet.KanComplex (B.obj d)) :
      SSet.KanComplex (coherentNat A B) := coherentNat.kanComplex_of_kanComplex hB
  have := k (A := A) hN
  have := k (A := A) hB'
  have := k (A := M) hB'
  obtain ⟨f, hf⟩ :=
    (coherentNat.isWeakEquivalence_postcomp A b' hb' hB' hN).exists_isWeakEquivalence_symm
  obtain ⟨g, hg⟩ := (coherentNat.isWeakEquivalence_precomp a ha hB').exists_isWeakEquivalence_symm
  exact ⟨_, (((coherentNat.isWeakEquivalence_postcomp A b hb hB hN).comp hf).comp hg).comp
    (coherentNat.isWeakEquivalence_precomp a' ha' hB')⟩

variable {Y Y' : NUpleSimplicialSpace.{0} 3} {Γ : FramedPictureKanExtension Y}
  {Γ' : FramedPictureKanExtension Y'}

/-- The coherent transformations between two categories are those between their calculi. -/
theorem exists_isWeakEquivalence_coherentNat_calculus (kY : ∀ k, SSet.KanComplex (Y.obj k))
    (kY' : ∀ k, SSet.KanComplex (Y'.obj k)) (hF' : IsCalculusFamily F')
    (e : Γ.G ≅ solidFramings.atVertex 0 1 ⋙ F) (e' : Γ'.G ≅ solidFramings.atVertex 0 1 ⋙ F') :
    ∃ f : coherentNat Y Y' ⟶ coherentNat F F', IsWeakEquivalence f := by
  have key {Y : NUpleSimplicialSpace.{0} 3} (kY : ∀ k, SSet.KanComplex (Y.obj k))
      {F : (solidFramings ⦋0⦌).Elements ⥤ SSet.{0}} {Γ : FramedPictureKanExtension Y}
      (e : Γ.G ≅ solidFramings.atVertex 0 1 ⋙ F) :
      AreEquivalent (BoxCell.toIndex.op ⋙ Y) (cells ⋙ F) :=
    (((AreEquivalent.of_iso Γ.kanComplex e.symm).restrict BoxCell.toFramed.op).trans
      (areEquivalent_values kY Γ)).symm
  have := coherentNat.kanComplex_of_kanComplex (F := F) fun x => hF'.kanComplex x
  have := coherentNat.kanComplex_of_kanComplex (F := cells ⋙ F) (G := cells ⋙ F')
    fun x => hF'.kanComplex _
  obtain ⟨f, hf⟩ := (key kY e).exists_isWeakEquivalence_coherentNat (key kY' e') (fun _ => kY' _)
    fun _ => hF'.kanComplex _
  obtain ⟨g, hg⟩ := (hF'.isWeakEquivalence_reindex F).exists_isWeakEquivalence_symm
  exact ⟨_, ((isWeakEquivalence_reindex_toIndex kY' Y).comp hf).comp hg⟩

/-- **The functors between two rigid braided categories.**  In the (∞,1)-category of rigid braided
monoidal (∞,1)-categories the mapping space between the graphical calculi of two categories is the
space of coherent transformations between the categories. -/
theorem exists_isWeakEquivalence_coherentNat_braidedSpace (kY : ∀ k, SSet.KanComplex (Y.obj k))
    (kY' : ∀ k, SSet.KanComplex (Y'.obj k)) {x x' : Brd _⦋0⦌}
    (e : Γ.G ≅ solidFramings.atVertex 0 1 ⋙ x.1) (e' : Γ'.G ≅ solidFramings.atVertex 0 1 ⋙ x'.1) :
    ∃ f : CobordismLurie.liftSSet.{1} (coherentNat Y Y') ⟶
      mapSpace braidedSpace (brdStrings.hom.app _ x) (brdStrings.hom.app _ x'),
        IsWeakEquivalence f := by
  have := fibration_ends_braidedSpace
  obtain ⟨f, hf⟩ := exists_isWeakEquivalence_coherentNat_calculus kY kY' x'.2 e e'
  obtain ⟨g, hg, -⟩ := exists_isWeakEquivalence_familyMaps (A := x.1) x'.2.1 x'.2.2.1
  exact ⟨_, (SatakeTheory.AnimatedEquivalence.isWeakEquivalence_uliftFunctor_map (hf.comp hg)).comp
    (isWeakEquivalence_hoPullback_lift_of_fibration_fst (isPullback_functorsOfMaps x.2 x'.2))⟩

end Supplements
