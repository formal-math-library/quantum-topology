import Canon.HigherFusion.Condensation.Proofs.Fibration.RelativeMapping
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Exponential
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Postcomp

/-!
# Relative restriction along products with diagrams

Restriction of exponentials along a map `c`, compared over the base, is composition with a map of
injectively fibrant diagrams, and maps into it form the relative restriction along the product of
`c` with a diagram. So this relative restriction is a trivial fibration for every diagram as soon
as it is one for the corepresentable diagrams.

## Main results

* `HigherFusion.Condensation.RestrictsTrivially.whiskerRight`: the criterion.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen
open CartesianMonoidalCategory (fst snd)

universe u

namespace HigherFusion.Condensation

open Canon

attribute [local instance] Functor.functorCategoryMonoidalClosed

variable {J : Type} [SmallCategory J] {E B V V' : J ⥤ SSet.{u}} (p : E ⟶ B) (c : V ⟶ V')

/-- The correspondence of mapping spaces into exponentials respects composition. -/
theorem diagramExpIso_map {Z Z' : J ⥤ SSet.{u}} (g : Z ⟶ Z') (X W : J ⥤ SSet.{u}) :
    mapSpace.postcomp W ((ihom X).map g) ≫ (mapSpace.diagramExpIso X W Z').hom =
      (mapSpace.diagramExpIso X W Z).hom ≫ mapSpace.postcomp (X ⊗ W) g := by
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun φ => ?_
  refine (congrArg (fun t => (mapSpace.tensorAssocIso X W (SSet.stdSimplex.obj l.unop)).hom ≫ t)
    (uncurry_natural_right φ g)).trans (Category.assoc _ _ _).symm

/-- Composition with `p` preserves injective fibrations of exponentials. -/
theorem isInjectiveFibration_ihom_map (hp : IsInjectiveFibration p) (W : J ⥤ SSet.{u}) :
    IsInjectiveFibration ((ihom W).map p) := by
  intro A A' i hi hw
  have : ∀ j, Mono ((W ◁ i).app j) := fun j => by
    change Mono (W.obj j ◁ i.app j)
    exact ⟨fun g h w => CartesianMonoidalCategory.hom_ext _ _
      (by simpa using w =≫ fst _ _) ((cancel_mono (i.app j)).1 (by simpa using w =≫ snd _ _))⟩
  exact ((ihom.adjunction W).hasLiftingProperty_iff i p).1
    (hp (W ◁ i) (NatTrans.mono_of_mono_app _) fun j => (hw j).whiskerLeft _)

/-- Restriction of exponentials along `c`, compared over the base. -/
noncomputable def exponentialComparison :
    diagramExp V' E ⟶ pullback ((MonoidalClosed.pre c).app B) ((ihom V).map p) :=
  pullback.lift ((ihom V').map p) ((MonoidalClosed.pre c).app E)
    ((MonoidalClosed.pre c).naturality p)

/-- Composition with the comparison of exponentials is the relative restriction along the
product. -/
theorem isWeakEquivalence_postcomp_exponentialComparison_iff (W : J ⥤ SSet.{u}) :
    IsWeakEquivalence (mapSpace.postcomp W (exponentialComparison p c)) ↔
      IsWeakEquivalence (relativeRestriction p (c ▷ W)) := by
  have sq₀ := mapSpace.isPullback_postcomp
    (IsPullback.of_hasPullback ((MonoidalClosed.pre c).app B) ((ihom V).map p)) W
  have sq := sq₀.of_iso (Iso.refl _) (mapSpace.diagramExpIso V' W B)
    (mapSpace.diagramExpIso V W E) (mapSpace.diagramExpIso V W B)
    (fst' := mapSpace.postcomp W (pullback.fst _ _) ≫ (mapSpace.diagramExpIso V' W B).hom)
    (snd' := mapSpace.postcomp W (pullback.snd _ _) ≫ (mapSpace.diagramExpIso V W E).hom)
    (f' := mapSpace.precomp (c ▷ W) B) (g' := mapSpace.postcomp (V ⊗ W) p)
    (Category.id_comp _).symm (Category.id_comp _).symm (mapSpace.diagramExpIso_postcomp c W B)
    (diagramExpIso_map p V W)
  have e : mapSpace.postcomp W (exponentialComparison p c) ≫ sq.isoPullback.hom =
      (mapSpace.diagramExpIso V' W E).hom ≫ relativeRestriction p (c ▷ W) := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, IsPullback.isoPullback_hom_fst,
        relativeRestriction_fst, ← diagramExpIso_map p V' W, ← Category.assoc,
        ← mapSpace.postcomp_comp, exponentialComparison, pullback.lift_fst]
    · rw [Category.assoc, Category.assoc, IsPullback.isoPullback_hom_snd,
        relativeRestriction_snd, ← mapSpace.diagramExpIso_postcomp c W E, ← Category.assoc,
        ← mapSpace.postcomp_comp, exponentialComparison, pullback.lift_snd]
  rw [← IsWeakEquivalence.comp_iff_left (IsWeakEquivalence.of_isIso sq.isoPullback.hom), e,
    IsWeakEquivalence.comp_iff_right (IsWeakEquivalence.of_isIso _)]

/-- Relative restriction along the product of a monomorphism with a diagram is trivial as soon as
it is so for the corepresentable diagrams. -/
theorem RestrictsTrivially.whiskerRight (hp : IsInjectiveFibration p)
    (hB : IsInjectivelyFibrant B) {c : V ⟶ V'} [Mono c]
    (h : ∀ j, RestrictsTrivially p (c ▷ mapSpace.uliftCorep j)) (W : J ⥤ SSet.{u}) :
    RestrictsTrivially p (c ▷ W) := by
  have : ∀ j, Mono ((c ▷ W).app j) := fun j => by
    change Mono (c.app j ▷ W.obj j)
    exact ⟨fun g g' w => CartesianMonoidalCategory.hom_ext _ _
      ((cancel_mono (c.app j)).1 (by simpa using w =≫ fst _ _))
      (by simpa using w =≫ snd _ _)⟩
  have : Mono (c ▷ W) := NatTrans.mono_of_mono_app _
  refine .of_isWeakEquivalence hp hB
    ((isWeakEquivalence_postcomp_exponentialComparison_iff p c W).1 ?_)
  have hP : IsInjectivelyFibrant
      (pullback ((MonoidalClosed.pre c).app B) ((ihom V).map p)) :=
    (IsInjectiveFibration.of_isPullback
      (IsPullback.of_hasPullback ((MonoidalClosed.pre c).app B) ((ihom V).map p)).flip
      (isInjectiveFibration_ihom_map p hp V)).isInjectivelyFibrant
        (isInjectivelyFibrant_diagramExp V' hB)
  refine mapSpace.isWeakEquivalence_postcomp_of_levelwise (fun j => ?_)
    (isInjectivelyFibrant_diagramExp V' (hp.isInjectivelyFibrant hB)) hP W
  have hj := (isWeakEquivalence_postcomp_exponentialComparison_iff p c _).2
    (IsWeakEquivalence.of_rlp (h j))
  rwa [← IsWeakEquivalence.comp_iff_right
      (IsWeakEquivalence.of_isIso (mapSpace.evalUliftCorep j (diagramExp V' E)).hom),
    ← mapSpace.postcomp_evalUliftCorep, IsWeakEquivalence.comp_iff_left
      (IsWeakEquivalence.of_isIso _)]

end HigherFusion.Condensation
