import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.EquivalentDiagrams
import Canon.Lemmas.HigherCat.CoherentReindexEval
import Canon.Lemmas.Supplements.HigherCat.EquivalenceCategory
import Canon.Lemmas.FurtherTheorems.TangleHypothesis.KanExtension

/-!
# Restriction to a shape without loss

Let `p` be a functor of shapes such that coherent transformations out of corepresented diagrams
restrict along `p` without loss.  Then a diagram is recovered from its restriction along `p`, by the
coherent right Kan extension, and the restriction is a weak equivalence of the nerves of the
categories of equivalences.

## Main result

* `Supplements.EquivalenceCategory.isWeakEquivalence_nerveMap_restrict`
-/

open CategoryTheory Simplicial Opposite HigherCat FurtherTheorems.TangleHypothesis

noncomputable section

namespace Supplements

variable {C D : Type} [SmallCategory C] [SmallCategory D] (p : D ⥤ C)

/-- The cobar resolution of a diagram restricts to the coherent right Kan extension of its
restriction. -/
def cobarRestrict : cobarFunctor ⟶ (Functor.whiskeringLeft D C SSet.{0}).obj p ⋙ ranFunctor p where
  app Y :=
    { app := fun c => coherentNat.reindex p (corepresented.{0} c ⋙ discrete) Y
      naturality := fun _ _ _ => coherentNat.precomp_reindex p _ Y }
  naturality _ _ _ := rfl

variable {p}

/-- The coherent right Kan extension respects levelwise weak equivalences of diagrams of Kan
complexes. -/
theorem isWeakEquivalence_ranFunctor_map {H H' : D ⥤ SSet.{0}} (β : H ⟶ H')
    (hβ : ∀ d, IsWeakEquivalence (β.app d)) (hH : ∀ d, SSet.KanComplex (H.obj d))
    (hH' : ∀ d, SSet.KanComplex (H'.obj d)) (c : C) :
    IsWeakEquivalence (((ranFunctor p).map β).app c) :=
  coherentNat.isWeakEquivalence_postcomp _ β hβ hH hH'

/-- If the coherent transformations to a diagram restrict without loss, the restriction of the
coherent right Kan extension is the diagram, for every diagram equivalent to its restriction. -/
theorem isWeakEquivalence_ranRestrict {Y : C ⥤ SSet.{0}} (hY : ∀ c, SSet.KanComplex (Y.obj c))
    (h : ∀ c, IsWeakEquivalence (coherentNat.reindex p (corepresented.{0} c ⋙ discrete) Y))
    {M : D ⥤ SSet.{0}} (hM : ∀ d, SSet.KanComplex (M.obj d)) (e : AreEquivalent M (p ⋙ Y)) (d : D) :
    IsWeakEquivalence (((ranRestrict p).app M).app d) := by
  have h₀ : IsWeakEquivalence (((ranRestrict p).app (p ⋙ Y)).app d) :=
    (cobar.isWeakEquivalence_eval (p ⋙ Y) d).of_comp_right
      ((congrArg IsWeakEquivalence (ranRestrict_eval p (p ⋙ Y) d)).mpr ((h (p.obj d)).of_comp_left
        ((congrArg IsWeakEquivalence (coherentNat.reindex_evalAt p
          (corepresented.{0} (p.obj d) ⋙ discrete) Y d (ULift.up (𝟙 _)))).mpr
            (cobar.isWeakEquivalence_eval Y (p.obj d)))))
  obtain ⟨N, a, b, hN, ha, hb⟩ := e
  have sq {H : D ⥤ SSet.{0}} (β : H ⟶ N) := congrArg (IsWeakEquivalence <| ·.app d)
    ((ranRestrict p).naturality β)
  have hN' : IsWeakEquivalence (((ranRestrict p).app N).app d) :=
    (isWeakEquivalence_ranFunctor_map b hb (fun _ => hY _) hN (p.obj d)).of_comp_left
      ((sq b).mpr (h₀.comp (coherentNat.isWeakEquivalence_postcomp _ b hb (fun _ => hY _) hN)))
  exact (coherentNat.isWeakEquivalence_postcomp (corepresented.{0} d ⋙ discrete) a ha hM
    hN).of_comp_right ((sq a).mp ((isWeakEquivalence_ranFunctor_map a ha hM hN _).comp hN'))

namespace EquivalenceCategory

variable {P : ObjectProperty (C ⥤ SSet.{0})} {Q : ObjectProperty (D ⥤ SSet.{0})}

/-- **Restriction without loss.**  Let coherent transformations to the diagrams with `P` restrict
along `p` without loss, and let the diagrams with `Q` be diagrams of Kan complexes equivalent to the
restrictions of diagrams with `P`, which their coherent right Kan extensions are.  Then restriction
along `p` is a weak equivalence of the nerves of the categories of equivalences. -/
theorem isWeakEquivalence_nerveMap_restrict (hPQ : ∀ Y, P Y → Q (p ⋙ Y))
    (kP : ∀ Y, P Y → ∀ c, SSet.KanComplex (Y.obj c))
    (kQ : ∀ M, Q M → ∀ d, SSet.KanComplex (M.obj d))
    (h : ∀ Y, P Y → ∀ c,
      IsWeakEquivalence (coherentNat.reindex p (corepresented.{0} c ⋙ discrete) Y))
    (he : ∀ M, Q M → ∃ Y, P Y ∧ AreEquivalent M (p ⋙ Y)) (hQ : ∀ M, Q M → Q (cobar M))
    (hQP : ∀ M, Q M → P (coherentRan p M)) : IsWeakEquivalence (nerveMap (restrict p hPQ)) := by
  let R : EquivalenceCategory Q ⥤ EquivalenceCategory P :=
    lift (forget Q ⋙ ranFunctor p) (fun M => hQP _ M.property) fun {M M'} f _ =>
      isWeakEquivalence_ranFunctor_map f.1 f.2 (kQ _ M.property) (kQ _ M'.property) _
  let B : EquivalenceCategory Q ⥤ EquivalenceCategory Q :=
    lift (forget Q ⋙ cobarFunctor) (fun M => hQ _ M.property) fun {M M'} f _ =>
      coherentNat.isWeakEquivalence_postcomp _ f.1 f.2 (kQ _ M.property) (kQ _ M'.property)
  let u : 𝟭 _ ⟶ restrict p hPQ ⋙ R := liftHom (Functor.whiskerLeft (forget P)
    (toCobar ≫ cobarRestrict p)) fun Y c =>
      (cobar.isWeakEquivalence_unit_app Y.diagram c).comp (h _ Y.property c)
  let v : R ⋙ restrict p hPQ ⟶ B := liftHom (Functor.whiskerLeft (forget Q) (ranRestrict p))
    fun M d => by
      obtain ⟨Y, hY, e⟩ := he _ M.property
      exact isWeakEquivalence_ranRestrict (kP _ hY) (h _ hY) (kQ _ M.property) e d
  let w : 𝟭 _ ⟶ B := liftHom (Functor.whiskerLeft (forget Q) toCobar) fun M d =>
    cobar.isWeakEquivalence_unit_app M.diagram d
  refine isWeakEquivalence_of_homotopyInverse _ (nerveMap R) ?_ ?_
  · rw [← nerveMap_comp, ← nerveMap_id]
    exact (homotopyClass_nerveMap_eq u).symm
  · rw [← nerveMap_comp, ← nerveMap_id]
    exact (homotopyClass_nerveMap_eq v).trans (homotopyClass_nerveMap_eq w).symm

end EquivalenceCategory

end Supplements

end
