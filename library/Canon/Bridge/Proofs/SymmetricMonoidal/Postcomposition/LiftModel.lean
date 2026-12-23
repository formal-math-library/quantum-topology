/-
Models lifted along an equivalence of targets.
-/
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Biequivalence
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EvaluationPrecomposition
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Generators.TransportModel

/-!
# Models lifted along an equivalence of targets

Let `W : M → N` be a homomorphism whose pseudofunctor is an equivalence of bicategories. For a
homomorphism `H` from `P.Free` to `N`, choose objects of `M` over the values of `H` at the
generating objects and 1-morphisms of `M` over its conjugated values at the generating
1-morphisms. The values at the generating 2-morphisms then lift uniquely and satisfy the
relations, so `H` is equivalent to the restriction of `W` along a model in `M`.

## Main results

* `Canon.SymmetricMonoidalPresentation.Free.exists_model_areEquivalentObjects_restrict`.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂ u

noncomputable section

namespace Canon.SymmetricMonoidalPresentation.Free

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData
  SymmetricMonoidalHomomorphism SymmetricMonoidalComputad

variable {P : SymmetricMonoidalPresentation.{u}} {M : Type u₁} [Bicategory.{w₁, v₁} M]
  [SymmetricMonoidalBicategory M] {N : Type u₂} [Bicategory.{w₂, v₂} N]
  [SymmetricMonoidalBicategory N] (H : SymmetricMonoidalHomomorphism P.Free N)
  (W : SymmetricMonoidalHomomorphism M N) {o : P.Obj → M}
  {app₀ : ∀ x, H.obj (Free.mk (.of x)) ⟶ W.obj (o x)}
  (e : ∀ x, Σ g : W.obj (o x) ⟶ H.obj (Free.mk (.of x)), WeakInverse (app₀ x) g)

variable (app₀) in
/-- The comparison at a word of the value of `H` with the image of the product of the lifts. -/
@[reducible]
def targetLiftComparison : ∀ w : Word P.Obj, H.obj (Free.mk w) ⟶ W.obj (w.eval o)
  | .unit => H.unitComparison.inv ≫ W.unitComparison.hom
  | .of x => app₀ x
  | .tensor a b => (H.tensorComparison (Free.mk a) (Free.mk b)).inv ≫
      tensorHom (targetLiftComparison a) (targetLiftComparison b) ≫
        (W.tensorComparison (a.eval o) (b.eval o)).hom

/-- The comparisons have weak inverses. -/
def targetLiftComparisonInverse :
    ∀ w : Word P.Obj, Σ g : W.obj (w.eval o) ⟶ H.obj (Free.mk w),
      WeakInverse (targetLiftComparison H W app₀ w) g
  | .unit => ⟨_, (WeakInverse.ofEquivalence H.unitComparison).symm.comp
      (WeakInverse.ofEquivalence W.unitComparison)⟩
  | .of x => e x
  | .tensor a b => ⟨_, (WeakInverse.ofEquivalence (H.tensorComparison _ _)).symm.comp
      (((targetLiftComparisonInverse a).2.tensor (targetLiftComparisonInverse b).2).comp
        (WeakInverse.ofEquivalence (W.tensorComparison _ _)))⟩

variable [hW : ∀ a b : M, (W.toPseudofunctor.mapFunctor a b).IsEquivalence]

/-- The lifts at the generating objects and 1-morphisms, as a model without 2-morphisms. -/
abbrev targetLiftBase : (coherencePresentation P).Model M where
  obj := o
  hom {x y} f := (W.toPseudofunctor.mapFunctor _ _).objPreimage
    ((targetLiftComparisonInverse (P := P) H W e x).1 ≫ H.map (ofHom (P := P) f) ≫
      targetLiftComparison (P := P) H W app₀ y)
  hom₂ η := η.2.elim
  rel h := h.elim

/-- The comparisons as components between `H` on the coherence cells and the restriction. -/
abbrev targetLiftComponents :
    Components (includeHomomorphism H).toSymmetricMonoidalHomomorphismData
      (restrict (targetLiftBase H W e) W).toSymmetricMonoidalHomomorphismData where
  app a := targetLiftComparison H W app₀ a.word
  tensorCell a b := (λ_ _).symm ≪≫
    whiskerRightIso (H.tensorComparison (includeObj a) (includeObj b)).unit
      (tensorHom (targetLiftComparison H W app₀ a.word) (targetLiftComparison H W app₀ b.word) ≫
        (W.tensorComparison (a.word.eval o) (b.word.eval o)).hom) ≪≫
    α_ _ _ _
  unitCell := (α_ _ _ _).symm ≪≫ whiskerRightIso H.unitComparison.unit.symm _ ≪≫ λ_ _

/-- The square of the comparisons at a generating 1-morphism. -/
abbrev targetLiftSquare {x y : Word P.Obj} (f : P.Hom x y) :
    (targetLiftComponents H W e).SquareAt (ofHom (P := coherencePresentation P) f) :=
  whiskerLeftIso _ ((W.toPseudofunctor.mapFunctor _ _).objObjPreimageIso _) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (targetLiftComparisonInverse H W e x).2.unit.symm
      (H.map (ofHom f) ≫ targetLiftComparison H W app₀ y) ≪≫ λ_ _

/-- The square of the comparisons at a sentence. -/
abbrev targetLiftSentenceSquare {x y : Word P.Obj} (g : Sentence P.Hom x y) :
    (targetLiftComponents H W e).SquareAt
      (show (Free.mk x : (coherencePresentation P).Free) ⟶ Free.mk y from g) :=
  (targetLiftComponents H W e).sentenceSquare (fun f => targetLiftSquare H W e f) g

/-- The image of a generating 2-morphism lifts. -/
theorem exists_targetLiftHom₂ {x y : Word P.Obj} {f g : Sentence P.Hom x y} (η : P.Hom₂ f g) :
    ∃ k : f.eval o (targetLiftBase H W e).hom ⟶ g.eval o (targetLiftBase H W e).hom,
      (targetLiftComponents H W e).app (Free.mk x) ◁ W.map₂ k ≫
          (targetLiftSentenceSquare H W e g).hom =
        (targetLiftSentenceSquare H W e f).hom ≫
          H.map₂ (ofHom₂ (a := Free.mk x) (b := Free.mk y) η) ▷
            (targetLiftComponents H W e).app (Free.mk y) := by
  obtain ⟨k, hk⟩ := (targetLiftComparisonInverse H W e x).2.exists_whiskerLeft_eq
    ((targetLiftSentenceSquare H W e f).hom ≫
      H.map₂ (ofHom₂ (a := Free.mk x) (b := Free.mk y) η) ▷
        (targetLiftComponents H W e).app (Free.mk y) ≫ (targetLiftSentenceSquare H W e g).inv)
  refine ⟨preimage₂ W.toPseudofunctor k, ?_⟩
  rw [map₂_preimage₂]
  erw [hk]
  simp

/-- The lifted values at all generators. -/
abbrev targetLiftInterpretation : P.toSymmetricMonoidalComputad.Interpretation M where
  obj := o
  hom := (targetLiftBase H W e).hom
  hom₂ η := (exists_targetLiftHom₂ H W e η).choose

/-- `H` and the restriction, as one homomorphism into pairs. -/
abbrev targetLiftPair :
    SymmetricMonoidalHomomorphismData (coherencePresentation P).Free (ArrowPair N) :=
  (targetLiftComponents H W e).pairData fun f => targetLiftSquare H W e f

/-- The image of a paragraph with the image of its lifted value. -/
abbrev targetLiftCell {x y : Word P.Obj} {f g : Sentence P.Hom x y}
    (θ : P.toSymmetricMonoidalComputad.Paragraph f g) :
    (targetLiftPair H W e).map
        (show (Free.mk x : (coherencePresentation P).Free) ⟶ Free.mk y from f) ⟶
      (targetLiftPair H W e).map
        (show (Free.mk x : (coherencePresentation P).Free) ⟶ Free.mk y from g) :=
  ArrowPair.Hom₂.mk (H.map₂ (cellMk (a := Free.mk x) (b := Free.mk y) θ))
    (W.map₂ ((targetLiftInterpretation H W e).eval₂ θ))

/-- The lifted values give a coherence cell its value without the 2-morphisms. -/
theorem evalCoherence_targetLiftInterpretation {x y : Word (coherencePresentation P).Obj}
    {f g : Sentence (coherencePresentation P).Hom x y}
    (c₀ : (coherencePresentation P).toSymmetricMonoidalComputad.Coherence f g) :
    (targetLiftInterpretation H W e).evalCoherence (includeCoherence c₀) =
      (targetLiftBase H W e).toInterpretation.evalCoherence c₀ := by
  cases c₀ <;> rfl

/-- A coherence cell gives a compatible pair with the image of its value. -/
theorem targetLiftCell_coh {x y : Word P.Obj} {f g : Sentence P.Hom x y}
    (c : P.toSymmetricMonoidalComputad.Coherence f g) :
    ArrowPair.IsCompatiblePair (targetLiftCell H W e (.coh c)) ∧
      ArrowPair.IsCompatiblePair (targetLiftCell H W e (.cohInv c)) := by
  obtain ⟨c₀, rfl⟩ := exists_includeCoherence c
  have hc := evalCoherence_targetLiftInterpretation H W e c₀
  have h := Components.IsSquareCompatible.coherence (D := targetLiftComponents H W e)
    (σ := fun f => targetLiftSquare H W e f) c₀
  have h' := Components.IsSquareCompatible.inv
    (cohIso (P := coherencePresentation P) (a := ⟨x⟩) (b := ⟨y⟩) c₀) (he := h)
  constructor
  · refine (congrArg ArrowPair.IsCompatiblePair ?_).mp h.isCompatiblePair
    exact ArrowPair.Hom₂.ext rfl (congrArg (fun i : _ ≅ _ => W.map₂ i.hom) hc).symm
  · refine (congrArg ArrowPair.IsCompatiblePair ?_).mp h'.isCompatiblePair
    exact ArrowPair.Hom₂.ext rfl (congrArg (fun i : _ ≅ _ => W.map₂ i.inv) hc).symm

/-- Every paragraph gives a compatible pair with the image of its lifted value. -/
theorem isCompatiblePair_targetLiftCell {x y : Word P.Obj} {f g : Sentence P.Hom x y}
    (θ : P.toSymmetricMonoidalComputad.Paragraph f g) :
    ArrowPair.IsCompatiblePair (targetLiftCell H W e θ) := by
  induction θ with
  | @of a b f g η => exact ⟨(exists_targetLiftHom₂ H W e η).choose_spec⟩
  | @id a b f =>
    rw [show targetLiftCell H W e (Paragraph.id f) = 𝟙 _ from
      ArrowPair.Hom₂.ext (H.map₂_id _) (W.map₂_id _)]
    infer_instance
  | coh c => exact (targetLiftCell_coh H W e c).1
  | cohInv c => exact (targetLiftCell_coh H W e c).2
  | @comp a b f g h η θ ihη ihθ =>
    rw [show targetLiftCell H W e (η.comp θ) = targetLiftCell H W e η ≫ targetLiftCell H W e θ from
      ArrowPair.Hom₂.ext (H.map₂_comp (cellMk η) (cellMk θ)) (W.map₂_comp _ _)]
    infer_instance
  | @whiskerLeft a b c k g h η ih =>
    let k' : (Free.mk a : (coherencePresentation P).Free) ⟶ Free.mk b := k
    let g' : (Free.mk b : (coherencePresentation P).Free) ⟶ Free.mk c := g
    let h' : (Free.mk b : (coherencePresentation P).Free) ⟶ Free.mk c := h
    have e' : targetLiftCell H W e (Paragraph.whiskerLeft k η) =
        ((targetLiftPair H W e).mapComp k' g').hom ≫ (targetLiftPair H W e).map k' ◁
          targetLiftCell H W e η ≫ ((targetLiftPair H W e).mapComp k' h').inv :=
      ArrowPair.Hom₂.ext (H.map₂_whisker_left _ (cellMk η)) (W.map₂_whisker_left _ _)
    rw [e']
    infer_instance
  | @whiskerRight a b c f g η k ih =>
    let f' : (Free.mk a : (coherencePresentation P).Free) ⟶ Free.mk b := f
    let g' : (Free.mk a : (coherencePresentation P).Free) ⟶ Free.mk b := g
    let k' : (Free.mk b : (coherencePresentation P).Free) ⟶ Free.mk c := k
    have e' : targetLiftCell H W e (Paragraph.whiskerRight η k) =
        ((targetLiftPair H W e).mapComp f' k').hom ≫ targetLiftCell H W e η ▷
          (targetLiftPair H W e).map k' ≫ ((targetLiftPair H W e).mapComp g' k').inv :=
      ArrowPair.Hom₂.ext (H.map₂_whisker_right (cellMk η) _) (W.map₂_whisker_right _ _)
    rw [e']
    infer_instance
  | @tensor a a' b b' f f₁ g g₁ η θ ihη ihθ =>
    let F := targetLiftPair H W e
    let a₀ : (coherencePresentation P).Free := Free.mk a
    let b₀ : (coherencePresentation P).Free := Free.mk b
    let f' : a₀ ⟶ Free.mk a' := f
    let f₁' : a₀ ⟶ Free.mk a' := f₁
    let g' : b₀ ⟶ Free.mk b' := g
    let g₁' : b₀ ⟶ Free.mk b' := g₁
    have e' : tensorHom₂ (targetLiftCell H W e η) (targetLiftCell H W e θ) ▷
          (F.tensorComparison (Free.mk a') (Free.mk b')).hom ≫
          (F.tensorComparisonNat f₁' g₁').hom =
        (F.tensorComparisonNat f' g').hom ≫
          (F.tensorComparison a₀ b₀).hom ◁ targetLiftCell H W e (Paragraph.tensor η θ) :=
      ArrowPair.Hom₂.ext (H.tensorComparisonNat_natural (cellMk η) (cellMk θ))
        (W.tensorComparisonNat_natural ((targetLiftInterpretation H W e).eval₂ η)
          ((targetLiftInterpretation H W e).eval₂ θ))
    have h := (congrArg ArrowPair.IsCompatiblePair e').mp inferInstance
    replace h := (ArrowPair.IsCompatiblePair.comp_left_iff _ _).1 h
    exact h.of_whiskerLeft (F.tensorComparison a₀ b₀).counit

/-- The lifted values satisfy the relations. -/
theorem targetLiftInterpretation_rel {x y : Word P.Obj} {f g : Sentence P.Hom x y}
    {η θ : P.toSymmetricMonoidalComputad.Paragraph f g} (h : P.Rel η θ) :
    (targetLiftInterpretation H W e).eval₂ η = (targetLiftInterpretation H W e).eval₂ θ := by
  have hη := (isCompatiblePair_targetLiftCell H W e η).commutes
  have hθ := (isCompatiblePair_targetLiftCell H W e θ).commutes
  have e' : cellMk (P := P) (a := Free.mk x) (b := Free.mk y) η = cellMk θ :=
    cellMk_eq_of_rel (a := Free.mk x) (b := Free.mk y) h
  dsimp only [targetLiftCell] at hη hθ
  rw [e'] at hη
  exact (W.toPseudofunctor.mapFunctor _ _).map_injective
    (whiskerLeft_injective_of_iso (targetLiftComparisonInverse H W e x).2.counit
      ((cancel_mono (targetLiftSentenceSquare H W e g).hom).1 (hη.trans hθ.symm)))

/-- The lifted model. -/
def targetLiftModel : P.Model M where
  toInterpretation := targetLiftInterpretation H W e
  rel h := targetLiftInterpretation_rel H W e h

set_option maxHeartbeats 1000000 in
-- The transformation on the coherence cells is read at every 1-morphism and object.
/-- The comparisons form a transformation from `H` to the restriction along the lifted model. -/
def targetLiftTransformation :
    SymmetricMonoidalTransformation H (restrict (targetLiftModel H W e) W) :=
  let θ := (targetLiftComponents H W e).transformation (fun f => targetLiftSquare H W e f)
    (fun η ↦ η.2.elim)
  { app := fun a ↦ targetLiftComparison H W app₀ a.word
    naturality := fun f ↦ (targetLiftSentenceSquare H W e f).symm
    naturality_naturality := fun {a b f g} η ↦ by
      induction η using Quotient.inductionOn with | _ η => ?_
      have e' : targetLiftComparison H W app₀ a.word ◁
          W.map₂ ((targetLiftInterpretation H W e).eval₂ η) ≫
          (targetLiftSentenceSquare H W e g).hom = (targetLiftSentenceSquare H W e f).hom ≫
            H.map₂ (cellMk η) ▷ targetLiftComparison H W app₀ b.word :=
        (isCompatiblePair_targetLiftCell H W e η).commutes
      change H.map₂ (cellMk η) ▷ targetLiftComparison H W app₀ b.word ≫
          (targetLiftSentenceSquare H W e g).inv = (targetLiftSentenceSquare H W e f).inv ≫
            targetLiftComparison H W app₀ a.word ◁ W.map₂ ((targetLiftInterpretation H W e).eval₂ η)
      rw [Iso.eq_inv_comp, ← reassoc_of% e', Iso.hom_inv_id, Category.comp_id]
    naturality_id := fun a ↦ θ.naturality_id (Free.mk a.word)
    naturality_comp := fun {a b c} f g ↦ θ.naturality_comp
      (a := Free.mk a.word) (b := Free.mk b.word) (c := Free.mk c.word) f g
    tensorCell := fun a b ↦ θ.tensorCell (Free.mk a.word) (Free.mk b.word)
    unitCell := θ.unitCell
    tensorCell_natural := fun {a a' b b'} f g ↦ θ.tensorCell_natural
      (a := Free.mk a.word) (a' := Free.mk a'.word) (b := Free.mk b.word)
      (b' := Free.mk b'.word) f g
    mbta1 := fun a b c ↦ θ.mbta1 (Free.mk a.word) (Free.mk b.word) (Free.mk c.word)
    mbta2 := fun a ↦ θ.mbta2 (Free.mk a.word)
    mbta3 := fun a ↦ θ.mbta3 (Free.mk a.word)
    bta1 := fun a b ↦ θ.bta1 (Free.mk a.word) (Free.mk b.word) }

omit hW in
/-- A homomorphism into the target of an equivalence is equivalent to a restriction of it. -/
theorem exists_model_areEquivalentObjects_restrict (hW : IsBiequivalence W.toPseudofunctor) :
    ∃ I : P.Model M, AreEquivalentObjects H (restrict I W) := by
  choose o f g η ε using fun x : P.Obj => hW.essSurj (H.obj (Free.mk (.of x)))
  have := hW.isEquivalence_mapFunctor
  let e : ∀ x, Σ k : W.obj (o x) ⟶ H.obj (Free.mk (.of x)), WeakInverse (g x) k := fun x =>
    ⟨f x, (WeakInverse.mk (η x).some (ε x).some).symm⟩
  exact ⟨targetLiftModel H W e, targetLiftTransformation H W e,
    SymmetricMonoidalTransformation.isInternalEquivalence_of_components _ fun a =>
      ⟨(targetLiftComparisonInverse H W e a.word).1,
        ⟨(targetLiftComparisonInverse H W e a.word).2.unit⟩,
        ⟨(targetLiftComparisonInverse H W e a.word).2.counit⟩⟩⟩

end Canon.SymmetricMonoidalPresentation.Free
