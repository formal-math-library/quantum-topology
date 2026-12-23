import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.Trace
import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.SpaceInvariance

/-!
# Trace forms do not depend on choices

Let `q` be a Beck–Chevalley fibration over a quasicategory.  The trace form of a weakly ambidextrous
morphism is compatible with base change.  So the canonical isomorphisms between two choices of
adjunctions carry the trace form of one choice to that of the other, whatever the kernel pairs are.
The same holds for the trace at a basepoint and for the Euler characteristic of a Kan complex.

## Main results

* `ComplementaryLemmas.corresponds_traceForm`: base change of the trace form.
* `ComplementaryLemmas.choice_traceForm`, `ComplementaryLemmas.choice_traceAt`, `ComplementaryLemmas.choice_eulerChar`:
  independence of choices.
-/

universe u

open CategoryTheory Bicategory Simplicial SSet

namespace ComplementaryLemmas

/-- The 2-morphisms of the homotopy 2-category of quasicategories. -/
local instance homCategoryQCatTraceInvariance (a b : QCat.{u}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

variable {C X : SSet.{u}} {q : C ⟶ X} [InnerFibration q] [Quasicategory X]

section Pullback

variable {D D' : BaseChangeData q} {x' y' x y : X _⦋0⦌} {f' : SSet.Edge x' y'} {f : SSet.Edge x y}
  {u : SSet.Edge x' x} {v : SSet.Edge y' y} (S : EdgeSquare f' f u v)
  (hS : IsPullbackSquare S.lower S.upper)

/-- **Base change of the trace form.** -/
theorem corresponds_traceForm (hf : D.IsWeaklyAmbidextrous f) (hf' : D'.IsWeaklyAmbidextrous f') :
    Corresponds (pasteIso (pasteIso (S.iso D.adj (D'.adj f') (D.adj f))
      (EdgeSquare.pushIso D.adj D.isBeckChevalley hS (D'.adj f') (D.adj f)))
        (pasteIso (S.iso D.adj (D'.adj f') (D.adj f))
          (EdgeSquare.pushIso D.adj D.isBeckChevalley hS (D'.adj f') (D.adj f))))
      (idSquare (D.adj v).pull) (D.traceForm f hf) (D'.traceForm f' hf') :=
  (Corresponds.associator _ _ _).comp ((((Corresponds.associator _ _ _).inv.comp
    (((corresponds_nu S hS hf hf').whiskerRight _).comp (Corresponds.leftUnitor _))).whiskerLeft
      _).comp (Corresponds.counit (EdgeSquare.mateEquiv_pushIso D.adj D.isBeckChevalley hS _ _)))

end Pullback

section Choices

/-- **The trace form does not depend on choices**: the canonical isomorphism between two choices of
`f_! f^*` carries one trace form to the other. -/
theorem choice_traceForm (D D' : BaseChangeData q) {x y : X _⦋0⦌} {f : SSet.Edge x y}
    (hf : D.IsWeaklyAmbidextrous f) (hf' : D'.IsWeaklyAmbidextrous f) :
    (choiceTensor D D' f).hom ▷ _ ≫ _ ◁ (choiceTensor D D' f).hom ≫ D'.traceForm f hf' =
      D.traceForm f hf :=
  (corresponds_traceForm _ (EdgeSquare.isPullbackSquare_const f) hf hf').flatIso_comp_pairing
    (D.pullId y) (D.pullId x)

/-- **The trace form does not depend on the kernel pairs.** -/
theorem traceForm_withKernelPair (D : BaseChangeData q)
    (κ : ∀ ⦃x y : X _⦋0⦌⦄ (f : SSet.Edge x y), KernelPair f) {x y : X _⦋0⦌} {f : SSet.Edge x y}
    (hf : D.IsWeaklyAmbidextrous f) (hf' : (withKernelPair D κ).IsWeaklyAmbidextrous f) :
    (withKernelPair D κ).traceForm f hf' = D.traceForm f hf :=
  congrArg (adjunctionPairing (D.adj f).adj) (nu_withKernelPair D κ hf hf')

/-- The comparisons `h_! h^* ≅ f_! (g_! g^*) f^*` correspond. -/
theorem corresponds_relTensorCompIso (D D' : BaseChangeData q) {z x y : X _⦋0⦌} {g : SSet.Edge z x}
    {f : SSet.Edge x y} {h : SSet.Edge z y} (τ : SSet.Edge.CompStruct g f h) :
    Corresponds (pasteIso ((EdgeSquare.const h).iso D.adj (D'.adj h) (D.adj h))
      (choiceSquare D D' h)) (pasteIso ((EdgeSquare.const f).iso D.adj (D'.adj f) (D.adj f))
        (pasteIso (pasteIso ((EdgeSquare.const g).iso D.adj (D'.adj g) (D.adj g))
          (choiceSquare D D' g)) (choiceSquare D D' f)))
      (D.relTensorCompIso τ).hom (D'.relTensorCompIso τ).hom :=
  (((IsEdgePrism.const τ).corresponds_of D.adj (D.isPullbackComparison_comp τ)
    (D'.isPullbackComparison_comp τ)).whiskerRight _).comp
      (((corresponds_pushComp D D' τ).inv.whiskerLeft _).comp ((Corresponds.associator _ _ _).comp
        ((Corresponds.associator _ _ _).inv.whiskerLeft _)))

/-- The comparisons `id_! id^* ≅ id` correspond. -/
theorem corresponds_relTensorIdIso (D D' : BaseChangeData q) (y : X _⦋0⦌) :
    Corresponds (pasteIso ((EdgeSquare.const (.id y)).iso D.adj (D'.adj (.id y)) (D.adj (.id y)))
      (choiceSquare D D' (.id y))) (idSquare (D.adj (.id y)).pull) (D.relTensorIdIso y).hom
        (D'.relTensorIdIso y).hom :=
  ((corresponds_pullId D D' y).whiskerRight _).comp ((Corresponds.leftUnitor _).comp
    (Corresponds.conjugateEquiv_symm (Corresponds.mateEquiv_idSquare _)
      (EdgeSquare.mateEquiv_pushIso D.adj D.isBeckChevalley (EdgeSquare.isPullbackSquare_const _)
        _ _) (corresponds_pullId D D' y).inv))

/-- **The trace at a basepoint does not depend on choices.** -/
theorem choice_traceAt (D D' : BaseChange q) {x y : X _⦋0⦌} {e : SSet.Edge y x} {f : SSet.Edge x y}
    (τ : SSet.Edge.CompStruct e f (.id y)) (he : D.IsAmbidextrous e) (he' : D'.IsAmbidextrous e) :
    (choiceTensor D.toBaseChangeData D'.toBaseChangeData f).hom ≫ D'.traceAt τ he' =
      D.traceAt τ he := by
  refine Eq.trans (Category.assoc _ _ _) (Corresponds.flatIso_comp_counit (D.pullId y) (D.pullId x)
    (e := (EdgeSquare.const f).iso D.adj (D'.adj f) (D.adj f))
    (d := choiceSquare D.toBaseChangeData D'.toBaseChangeData f) ?_)
  exact (((Corresponds.leftUnitor _).inv.comp ((corresponds_mu _
    (EdgeSquare.isPullbackSquare_const e) he he').whiskerRight _)).whiskerLeft _).comp
      ((Corresponds.inv (corresponds_relTensorCompIso D.toBaseChangeData D'.toBaseChangeData
        τ)).comp (corresponds_relTensorIdIso D.toBaseChangeData D'.toBaseChangeData y))

end Choices

section Space

variable {LS : SSet.{u + 1}} {q : LS ⟶ kanComplexNerve.{u}} [InnerFibration q] (D D' : BaseChange q)
  {X : SSet.{u}} {t : kanComplexNerve.{u} _⦋0⦌}

/-- **The Euler characteristic does not depend on choices.** -/
theorem choice_eulerChar (p : SpaceProjection X t) (hX : IsAmbidextrousSpace D X)
    (hX' : IsAmbidextrousSpace D' X) :
    p.eulerChar D hX = p.eulerChar D' hX' := by
  have := D.quasicategory
  refine Corresponds.eq_of_idSquare (D.pullId t) ((Corresponds.unit (Corresponds.mateEquiv_paste
    (Corresponds.mateEquiv_of_counit ?_) (EdgeSquare.mateEquiv_pushIso D.adj D.isBeckChevalley
      (EdgeSquare.isPullbackSquare_const p.edge) _ _))).comp (corresponds_traceForm _
        (EdgeSquare.isPullbackSquare_const p.edge) _ _))
  rw [(hX.choose_spec ⟨p.iso⟩ ⟨p.isTerminal⟩ p.edge).choose_spec,
    (hX'.choose_spec ⟨p.iso⟩ ⟨p.isTerminal⟩ p.edge).choose_spec]
  exact corresponds_nu _ (EdgeSquare.isPullbackSquare_const p.edge) _ _

end Space

end ComplementaryLemmas
