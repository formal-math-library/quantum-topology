import Canon.TangleGeneral.Free.Proofs.Completion.Inner

/-!
# Localisation of diagrams of simplicial sets at a small family of maps

The small object argument for the boxes of horns with the inclusions of the empty diagram into
the corepresented ones and of boundaries with the given maps replaces a diagram by one with Kan
levels along whose given maps restriction is a trivial fibration, in a universal way.

## Main results

* `StatementNotions.RibbonCompletion.exists_localisation`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen
open Canon (mapSpace)

noncomputable section

namespace StatementNotions.RibbonCompletion

variable {K : Type} [SmallCategory K] {τ : Type} (s : τ → Arrow (Kᵒᵖ ⥤ SSet.{0}))

/-- The cells of a localisation: horns at the levels and boundaries along the given maps. -/
def localisationCell : Kᵒᵖ × (Σ m : ℕ, Fin (m + 2)) ⊕ τ × ℕ → Arrow (Kᵒᵖ ⥤ SSet.{0}) :=
  Sum.elim
    (fun x => Arrow.mk (mapSpace.box (initial.to (mapSpace.uliftCorep.{0} x.1))
      Λ[x.2.1 + 1, x.2.2].ι))
    fun x => Arrow.mk (mapSpace.box (s x.1).hom ∂Δ[x.2].ι)

/-- **Localisations exist.** -/
theorem exists_localisation (X : Kᵒᵖ ⥤ SSet.{0}) :
    ∃ (Z : Kᵒᵖ ⥤ SSet.{0}) (η : X ⟶ Z), (∀ j, SSet.KanComplex (Z.obj j)) ∧
      (∀ t, (MorphismProperty.monomorphisms SSet.{0}).rlp (mapSpace.precomp (s t).hom Z)) ∧
      ∀ W : Kᵒᵖ ⥤ SSet.{0}, (∀ j, SSet.KanComplex (W.obj j)) →
        (∀ t, (MorphismProperty.monomorphisms SSet.{0}).rlp (mapSpace.precomp (s t).hom W)) →
          (MorphismProperty.monomorphisms SSet.{0}).rlp (mapSpace.precomp η W) := by
  have : IsLocallyPresentable.{0} (Kᵒᵖ ⥤ SSet.{0}) :=
    inferInstanceAs (IsLocallyPresentable.{0} (Kᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ Type))
  let c := localisationCell s
  let I : MorphismProperty (Kᵒᵖ ⥤ SSet.{0}) := MorphismProperty.ofHoms fun x => (c x).hom
  have : MorphismProperty.HasSmallObjectArgument.{0} I := Canon.hasSmallObjectArgument_ofHoms _
  let d := MorphismProperty.factorizationData I.rlp.llp I.rlp (terminal.from X)
  have ext : ∀ x (u : (c x).left ⟶ d.Z), ∃ v, (c x).hom ≫ v = u := fun x u => by
    have := d.hp (c x).hom ⟨x⟩
    have sq : CommSq u (c x).hom d.p (terminal.from (c x).right) := ⟨terminal.hom_ext _ _⟩
    obtain ⟨⟨⟨l, hl, -⟩⟩⟩ := this.sq_hasLift sq
    exact ⟨l, hl⟩
  refine ⟨d.Z, d.i, fun j => mapSpace.kanComplex_of_box j fun m k u => ext (.inl (j, ⟨m, k⟩)) u,
    fun t => mapSpace.rlp_precomp_of_box fun m u => ext (.inr (t, m)) u, fun W hW hs => ?_⟩
  refine Canon.mapSpace.rlp_precomp_of_llp_rlp ?_ d.hi
  rintro _ _ _ ⟨⟨j, m, k⟩ | ⟨t, m⟩⟩
  · have := hW j
    have : Fibration (mapSpace.precomp (initial.to (mapSpace.uliftCorep.{0} j)) W) := by
      have : IsIso (mapSpace.evalUliftCorep j W).hom := inferInstance
      have : SSet.KanComplex (mapSpace (mapSpace.uliftCorep.{0} j) W) :=
        isFibrant_of_fibration (mapSpace.evalUliftCorep j W).hom
      rw [show mapSpace.precomp (initial.to (mapSpace.uliftCorep.{0} j)) W =
        terminal.from _ ≫ (terminalIsTerminal.uniqueUpToIso (mapSpace.isTerminalInitial W)).hom
          from (mapSpace.isTerminalInitial W).hom_ext _ _]
      have : Fibration (terminal.from (mapSpace (mapSpace.uliftCorep.{0} j) W)) :=
        (isFibrant_iff _).1 inferInstance
      infer_instance
    exact mapSpace.rlp_precomp_box_horn m k
  · exact mapSpace.rlp_precomp_box_boundary (hs t) m

end StatementNotions.RibbonCompletion

end
