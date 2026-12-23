import Canon.HigherFusion.Condensation.Proofs.Fibration.InnerLines
import Canon.HigherFusion.Condensation.Proofs.Fibration.InnerPowers
import Canon.HigherFusion.Condensation.Proofs.Fibration.MapsOver
import Canon.HigherFusion.Condensation.Proofs.Fibration.RelativeExponential
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Classes

/-!
# Pushout-products and fibres for relative restriction

Relative restriction along a pushout-product of a map with an inclusion of spaces is trivial when
it is trivial along the map. Maps over the base out of a diagram over a constant section are maps
into the fibre, so restriction of them along a map inverted by the fibre is trivial.

## Main results

* `HigherFusion.Condensation.RestrictsTrivially.box`
* `HigherFusion.Condensation.rlp_restrictOver_of_fibre`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe u

namespace HigherFusion.Condensation

open Canon

section Box

variable {J : Type} [SmallCategory J] {E B X X' : J ⥤ SSet.{u}} {p : E ⟶ B}

/-- The tensor correspondence commutes with composition after. -/
theorem tensorEquiv_postcomp {K C : SSet.{u}} (ψ : C ⟶ mapSpace (X ⋙ tensorRight K) E) :
    mapSpace.tensorEquiv X B K C (ψ ≫ mapSpace.postcomp (X ⋙ tensorRight K) p) =
      mapSpace.tensorEquiv X E K C ψ ≫ mapSpace.postcomp X p := by
  refine mapSpace.homEquiv.injective (NatTrans.ext (funext fun j => ?_))
  rw [mapSpace.homEquiv_tensorEquiv]
  change (α_ (X.obj j) K C).inv ≫ (mapSpace.homEquiv ψ).app j ≫ p.app j =
    (mapSpace.homEquiv (mapSpace.tensorEquiv X E K C ψ)).app j ≫ p.app j
  rw [mapSpace.homEquiv_tensorEquiv, Category.assoc]

/-- The tensor correspondence is natural in the parameters. -/
theorem tensorEquiv_comp_left {K C C' : SSet.{u}} (i : C ⟶ C')
    (ψ : C' ⟶ mapSpace (X ⋙ tensorRight K) E) :
    mapSpace.tensorEquiv X E K C (i ≫ ψ) = K ◁ i ≫ mapSpace.tensorEquiv X E K C' ψ := by
  refine mapSpace.homEquiv.injective (NatTrans.ext (funext fun j => ?_))
  rw [mapSpace.homEquiv_tensorEquiv]
  change (α_ (X.obj j) K C).inv ≫ (X.obj j ⊗ K) ◁ i ≫ (mapSpace.homEquiv ψ).app j =
    X.obj j ◁ K ◁ i ≫ (mapSpace.homEquiv (mapSpace.tensorEquiv X E K C' ψ)).app j
  rw [mapSpace.homEquiv_tensorEquiv, associator_inv_naturality_right_assoc]

/-- Relative restriction stays trivial after multiplying by a space. -/
theorem RestrictsTrivially.tensor {f : X ⟶ X'} (hf : RestrictsTrivially p f) (K : SSet.{u}) :
    RestrictsTrivially p (Functor.whiskerRight f (tensorRight K)) := fun C C' i hi => by
  have : Mono i := hi
  refine ⟨fun {a b} sq => ?_⟩
  have h₁ : a ≫ mapSpace.postcomp _ p = i ≫ b ≫ pullback.fst _ _ := by
    rw [← relativeRestriction_fst p (Functor.whiskerRight f (tensorRight K)), ← Category.assoc,
      sq.w, Category.assoc]
  have h₂ : a ≫ mapSpace.precomp (Functor.whiskerRight f (tensorRight K)) E =
      i ≫ b ≫ pullback.snd _ _ := by
    rw [← relativeRestriction_snd p (Functor.whiskerRight f (tensorRight K)), ← Category.assoc,
      sq.w, Category.assoc]
  have : Mono (K ◁ i) := ⟨fun g g' w => CartesianMonoidalCategory.hom_ext _ _
    (by simpa using w =≫ CartesianMonoidalCategory.fst _ _)
    ((cancel_mono i).1 (by simpa using w =≫ CartesianMonoidalCategory.snd _ _))⟩
  have sq' : CommSq (mapSpace.tensorEquiv X' E K C a) (K ◁ i) (relativeRestriction p f)
      (pullback.lift (mapSpace.tensorEquiv X' B K C' (b ≫ pullback.fst _ _))
        (mapSpace.tensorEquiv X E K C' (b ≫ pullback.snd _ _)) (by
          rw [← mapSpace.tensorEquiv_precomp, ← tensorEquiv_postcomp, Category.assoc,
            Category.assoc, pullback.condition])) := ⟨by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, relativeRestriction_fst, pullback.lift_fst,
        ← tensorEquiv_postcomp, ← tensorEquiv_comp_left, h₁]
    · rw [Category.assoc, Category.assoc, relativeRestriction_snd, pullback.lift_snd,
        ← mapSpace.tensorEquiv_precomp, ← tensorEquiv_comp_left, h₂]⟩
  have := hf (K ◁ i) (MorphismProperty.monomorphisms.infer_property _)
  refine CommSq.HasLift.mk' ⟨(mapSpace.tensorEquiv X' E K C').symm sq'.lift, ?_,
    pullback.hom_ext ?_ ?_⟩
  · refine (mapSpace.tensorEquiv X' E K C).injective ?_
    rw [tensorEquiv_comp_left, Equiv.apply_symm_apply, sq'.fac_left]
  · refine (mapSpace.tensorEquiv X' B K C').injective ?_
    rw [Category.assoc, relativeRestriction_fst, tensorEquiv_postcomp, Equiv.apply_symm_apply,
      ← relativeRestriction_fst p f, sq'.fac_right_assoc, pullback.lift_fst]
  · refine (mapSpace.tensorEquiv X E K C').injective ?_
    rw [Category.assoc, relativeRestriction_snd, mapSpace.tensorEquiv_precomp,
      Equiv.apply_symm_apply, ← relativeRestriction_snd p f, sq'.fac_right_assoc,
      pullback.lift_snd]

/-- Relative restriction along a pushout-product with an inclusion of spaces is trivial when it is
trivial along the map. -/
theorem RestrictsTrivially.box (hp : IsInjectiveFibration p) (hB : IsInjectivelyFibrant B)
    {f : X ⟶ X'} [Mono f] (hf : RestrictsTrivially p f) {K L : SSet.{u}} (i : K ⟶ L) [Mono i] :
    RestrictsTrivially p (mapSpace.box f i) := by
  have : Mono (mapSpace.box f i) := mapSpace.mono_box f i
  refine RestrictsTrivially.of_comp hp hB (f := pushout.inl _ _)
    (RestrictsTrivially.of_isPushout (IsPushout.of_hasPushout _ _) (hf.tensor K)) ?_
  rw [mapSpace.box, pushout.inl_desc]
  exact hf.tensor L

end Box

section Fibre

variable {n : ℕ} {E B X X' : MultiSimplicialSpace.{u} n} (p : E ⟶ B)

/-- Over the point every space of maps into the base is a point. -/
theorem isIso_precomp_pointDiagram (f : X ⟶ X') :
    IsIso (mapSpace.precomp f (pointDiagram.{u} n)) := by
  have : ∀ l, IsIso ((mapSpace.precomp f (pointDiagram.{u} n)).app l) := fun l =>
    (isIso_iff_bijective _).2 ⟨fun _ _ _ => (isTerminalPointDiagram n).hom_ext _ _,
      fun _ => ⟨(isTerminalPointDiagram n).from _, (isTerminalPointDiagram n).hom_ext _ _⟩⟩
  exact NatIso.isIso_of_isIso_app _

/-- A monomorphism inverted by an injectively fibrant diagram restricts trivially over the
point. -/
theorem restrictsTrivially_toPoint {P : MultiSimplicialSpace.{u} n} {π : P ⟶ pointDiagram n}
    (hπ : IsInjectiveFibration π) {f : X ⟶ X'} [Mono f]
    (h : IsWeakEquivalence (mapSpace.precomp f P)) : RestrictsTrivially π f := by
  refine .of_isWeakEquivalence hπ isInjectivelyFibrant_pointDiagram ?_
  have := isIso_precomp_pointDiagram f
  refine (IsWeakEquivalence.comp_iff_left
    (g := pullback.snd (mapSpace.precomp f (pointDiagram n)) (mapSpace.postcomp X π))
    (.of_isIso _)).1 ?_
  rwa [relativeRestriction_snd]

/-- Maps over a constant section are maps into the fibre. -/
theorem isPullback_fibre (t : pointDiagram.{u} n ⟶ B) (c : X ⟶ pointDiagram.{u} n) :
    IsPullback (mapsOver.forget (pullback.snd p t) c ≫ mapSpace.postcomp X (pullback.fst p t))
      (mapsOver.toPoint (pullback.snd p t) c) (mapSpace.postcomp X p) (mapPoint (c ≫ t)) := by
  have h := (mapsOver.isPullback (pullback.snd p t) c).paste_horiz
    (mapSpace.isPullback_postcomp (IsPullback.of_hasPullback p t) X)
  rwa [mapPoint, SSet.yonedaEquiv_symm_comp, mapSpace.postcomp_ofHom] at h

/-- Restriction of maps over a constant section is trivial when relative restriction of the fibre
is. -/
theorem rlp_restrictOver_of_fibre (t : pointDiagram.{u} n ⟶ B) {c : X' ⟶ pointDiagram.{u} n}
    {f : X ⟶ X'} (hf : RestrictsTrivially (pullback.snd p t) f) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (restrictOver p f rfl :
      mapsOver p (c ≫ t) ⟶ mapsOver p (f ≫ c ≫ t)) := by
  let e' := (isPullback_fibre p t c).isoIsPullback _ _ (mapsOver.isPullback p (c ≫ t))
  have hsq : IsPullback (mapsOver.forget (pullback.snd p t) (f ≫ c) ≫
      mapSpace.postcomp X (pullback.fst p t)) (mapsOver.toPoint (pullback.snd p t) (f ≫ c))
      (mapSpace.postcomp X p) (mapPoint (f ≫ c ≫ t)) := by
    have := isPullback_fibre p t (f ≫ c)
    rwa [Category.assoc] at this
  let e := hsq.isoIsPullback _ _ (mapsOver.isPullback p (f ≫ c ≫ t))
  refine ((MorphismProperty.monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff
    (Arrow.isoMk e' e ?_)).1 (hf.rlp_restrictOver (b' := c) rfl)
  refine mapsOver.hom_ext p ?_
  change (e'.hom ≫ restrictOver p f rfl) ≫ mapsOver.forget p (f ≫ c ≫ t) =
    (restrictOver (pullback.snd p t) f rfl ≫ e.hom) ≫ mapsOver.forget p (f ≫ c ≫ t)
  rw [Category.assoc, Category.assoc, restrictOver_forget,
    show e.hom ≫ mapsOver.forget p (f ≫ c ≫ t) = _ from
      IsPullback.isoIsPullback_hom_fst _ _ _ _, ← Category.assoc (g := mapsOver.forget p (c ≫ t)),
    show e'.hom ≫ mapsOver.forget p (c ≫ t) = _ from IsPullback.isoIsPullback_hom_fst _ _ _ _,
    Category.assoc, postcomp_precomp, restrictOver_forget_assoc]

end Fibre

end HigherFusion.Condensation
