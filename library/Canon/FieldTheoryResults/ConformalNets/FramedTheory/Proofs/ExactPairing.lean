import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.FusionFieldTheory.LaxCoslice.GammaDiagramMap
import Canon.Lemmas.StatementNotions.ConformalNets.ReflectPairing

/-!
# Exact pairings along monoidal functors

A monoidal functor sends an exact pairing to one whose coevaluation and evaluation are the images
of the given ones up to isomorphisms. A full and faithful one reflects exact pairings, with the
classes of the two maps, also when the source is the value at `⟨1⟩` of a diagram over `Γ` and the
pairing is wanted in a second diagram.

## Main results

* `FieldTheoryResults.exists_exactPairing_obj`: the image of an exact pairing.
* `FieldTheoryResults.exists_exactPairing_preimage`: an exact pairing of images.
* `FieldTheoryResults.exists_exactPairing_levelFunctor`: the same, through a second diagram.
-/

universe v u

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open HigherCat HigherCat.SegalDiagram StatementNotions

namespace FieldTheoryResults

/-- A monoidal functor sends an exact pairing to one with isomorphic maps. -/
theorem exists_exactPairing_obj {A B : Type*} [Category A] [MonoidalCategory A] [Category B]
    [MonoidalCategory B] (F : A ⥤ B) [F.Monoidal] {X Y : A} (p : ExactPairing X Y) :
    ∃ q : ExactPairing (F.obj X) (F.obj Y),
      Nonempty (Arrow.mk q.coevaluation' ≅ Arrow.mk (F.map p.coevaluation')) ∧
        Nonempty (Arrow.mk q.evaluation' ≅ Arrow.mk (F.map p.evaluation')) := by
  let := p
  refine ⟨Functor.Monoidal.mapExactPairing F X Y,
    ⟨Arrow.isoMk (Functor.Monoidal.εIso F) (Functor.Monoidal.μIso F X Y) ?_⟩,
    ⟨Arrow.isoMk (Functor.Monoidal.μIso F Y X) (Functor.Monoidal.εIso F) ?_⟩⟩
  · show ε F ≫ F.map p.coevaluation' = (ε F ≫ F.map p.coevaluation' ≫ δ F X Y) ≫ μ F X Y
    simp
  · show μ F Y X ≫ F.map p.evaluation' = (μ F Y X ≫ F.map p.evaluation' ≫ η F) ≫ ε F
    simp

section Preimage

variable {C D : Type*} [Category C] [MonoidalCategory C] [Category D] [MonoidalCategory D]
  (F : C ⥤ D) [F.Monoidal] {T : Type*} (cls : ∀ {p q : D}, (p ⟶ q) → T)
  (hl : ∀ {p q r : D} (i : p ⟶ q) [IsIso i] (φ : q ⟶ r), cls (i ≫ φ) = cls φ)
  (hr : ∀ {p q r : D} (φ : p ⟶ q) (j : q ⟶ r) [IsIso j], cls (φ ≫ j) = cls φ)

include hl hr in
/-- A pairing of images comes from one with the same classes. -/
theorem exists_exactPairing_preimage [F.Full] [F.Faithful] {X Y : C} {X' Y' : D}
    (i : F.obj X ≅ X') (j : F.obj Y ≅ Y') (p : ExactPairing X' Y') :
    ∃ q : ExactPairing X Y, cls (F.map q.coevaluation') = cls p.coevaluation' ∧
      cls (F.map q.evaluation') = cls p.evaluation' := by
  let := p
  let := exactPairingCongr i j
  refine ⟨ExactPairing.ofFullyFaithful F X Y, ?_, ?_⟩
  · refine (congrArg cls (Functor.map_preimage F _)).trans ((hl (η F) _).trans
      ((hr _ (μ F X Y)).trans ?_))
    exact (hr _ (i.inv ▷ F.obj Y)).trans (hr _ (X' ◁ j.inv))
  · refine (congrArg cls (Functor.map_preimage F _)).trans ((hl (δ F Y X) _).trans
      ((hr _ (ε F)).trans ?_))
    exact (hl (F.obj Y ◁ i.hom) _).trans (hl (j.hom ▷ X') _)

end Preimage

/-- A pairing of images, through a second diagram. -/
theorem exists_exactPairing_levelFunctor {N : Type*} [Category N] [MonoidalCategory N]
    {P P' : SegalGamma ⥤ Cat.{v, u}} (η : P ⟶ P')
    (hP : SegalDiagram P) (hP' : SegalDiagram P') (F : gammaLevel P 1 ⥤ N) [F.Full] [F.Faithful]
    (hF : letI := hP.monoidalCategory; Nonempty F.Monoidal) {a b : N} (p : ExactPairing a b)
    {x y : gammaLevel P 1} (i : F.obj x ≅ a) (j : F.obj y ≅ b) :
    letI := hP'.monoidalCategory
    ∃ q : ExactPairing ((levelFunctor η 1).obj x) ((levelFunctor η 1).obj y),
      (∃ (u v : gammaLevel P 1) (φ : u ⟶ v) (k : _ ≅ (levelFunctor η 1).obj u)
        (l : (levelFunctor η 1).obj v ≅ _),
        Nonempty (Arrow.mk (F.map φ) ≅ Arrow.mk p.coevaluation') ∧
          q.coevaluation' = k.hom ≫ (levelFunctor η 1).map φ ≫ l.hom) ∧
      ∃ (u v : gammaLevel P 1) (φ : u ⟶ v) (k : _ ≅ (levelFunctor η 1).obj u)
        (l : (levelFunctor η 1).obj v ≅ _),
        Nonempty (Arrow.mk (F.map φ) ≅ Arrow.mk p.evaluation') ∧
          q.evaluation' = k.hom ≫ (levelFunctor η 1).map φ ≫ l.hom := by
  let := hP'.monoidalCategory
  let := hP'.symmetricCategory
  let := hP.monoidalCategory
  let := hP.symmetricCategory
  obtain ⟨_⟩ := hF
  obtain ⟨q, hq, hq'⟩ := exists_exactPairing_of_map F p i j
  obtain ⟨b⟩ := SegalDiagram.nonempty_braided_map η hP hP'
  let := b.toMonoidal
  exact ⟨Functor.Monoidal.mapExactPairing (levelFunctor η 1) x y,
    ⟨_, _, q.coevaluation', Functor.Monoidal.εIso _, (Functor.Monoidal.μIso _ x y).symm, hq, rfl⟩,
    ⟨_, _, q.evaluation', Functor.Monoidal.μIso _ y x, (Functor.Monoidal.εIso _).symm, hq', rfl⟩⟩

end FieldTheoryResults
