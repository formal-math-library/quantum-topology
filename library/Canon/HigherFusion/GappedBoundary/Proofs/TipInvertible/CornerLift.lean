/-
Functors into the endomorphisms of a corner.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.SplitClasses

/-!
# Lifting through a split corner

Let `a` split an endomorphism `p ≫ i` of `b` which is the class of a retract of its identity.
Conjugation by the splitting is fully faithful on the endomorphisms of `a`, so a fully faithful
functor into those of `b` whose classes are cut by the idempotent lifts to a fully faithful one
into those of `a`.

* `HigherFusion.exists_cornerLift`
-/

universe v v₁ u₁

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading

noncomputable section

namespace HigherFusion

variable {n : ℕ} {Y : NUpleSimplicialSpace.{v} (n + 2)} (hY : IsCompleteNFoldSegal Y)
  {a b : Y.Obj}

/-- **The lift to a corner.** -/
theorem exists_cornerLift (i : hoCat (Y.homSpace a b)) (p : hoCat (Y.homSpace b a))
    (hip : hoCat.homMk i.as ≫ hoCat.homMk p.as = 𝟙 _)
    (hpi : IsIdRetractClass (hoCat.homMk p.as ≫ hoCat.homMk i.as))
    (hba : ∀ (w : hoCat (Y.homSpace b a)) (s t : w ⟶ w), s ≫ t = 𝟙 w → t ≫ s = 𝟙 w)
    (hab : ∀ (w : hoCat (Y.homSpace a b)) (s t : w ⟶ w), s ≫ t = 𝟙 w → t ≫ s = 𝟙 w)
    {𝒞 : Type u₁} [Category.{v₁} 𝒞] (F : 𝒞 ⥤ hoCat (Y.homSpace b b)) [F.Full] [F.Faithful]
    (h : ∀ x, (hoCat.homMk p.as ≫ hoCat.homMk i.as) ≫ hoCat.homMk (F.obj x).as ≫
      (hoCat.homMk p.as ≫ hoCat.homMk i.as) = hoCat.homMk (F.obj x).as) :
    ∃ G : 𝒞 ⥤ hoCat (Y.homSpace a a), G.Full ∧ G.Faithful ∧
      (∀ x, hoCat.homMk (G.obj x).as =
        hoCat.homMk i.as ≫ hoCat.homMk (F.obj x).as ≫ hoCat.homMk p.as) ∧
      Nonempty (G ⋙ compLeft hY a p ⋙ compRight hY b i ≅ F) := by
  obtain ⟨_, _⟩ :=
    full_faithful_compLeft_of_classes hY (a := a) p (l := hoCat.homMk i.as) hip hpi hba
  obtain ⟨_, _⟩ :=
    full_faithful_compRight_of_classes hY (a := b) i (l := hoCat.homMk p.as) hip hpi hab
  let J := compLeft hY a p ⋙ compRight hY b i
  have hJ : ∀ y, hoCat.homMk (J.obj y).as =
      hoCat.homMk p.as ≫ hoCat.homMk y.as ≫ hoCat.homMk i.as := fun y =>
    (homMk_compFunctor_obj hY _ i).trans ((congrArg (· ≫ hoCat.homMk i.as)
      (homMk_compFunctor_obj hY p y)).trans (Category.assoc _ _ _))
  have hF : ∀ x, J.essImage (F.obj x) := fun x => by
    obtain ⟨q, hq⟩ := hoCat.exists_homMk_eq hY.1.isSegalSpace_zeroSlice
      (hoCat.homMk i.as ≫ hoCat.homMk (F.obj x).as ≫ hoCat.homMk p.as)
    obtain ⟨e⟩ := nonempty_iso_of_homMk_eq hY (a := (J.obj (hoCat.mk q)).as)
      (a' := (F.obj x).as) ((hJ (hoCat.mk q)).trans
        ((congrArg (fun c => hoCat.homMk p.as ≫ c ≫ hoCat.homMk i.as) hq).trans
          (by simpa using h x)))
    exact ⟨hoCat.mk q, ⟨e⟩⟩
  have : J.toEssImage.IsEquivalence := { }
  let G := J.essImage.lift F hF ⋙ J.toEssImage.inv
  let e : G ⋙ J ≅ F := Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft J.toEssImage.inv J.toEssImageCompι.symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight J.toEssImage.asEquivalence.counitIso J.essImage.ι ≪≫
          Functor.leftUnitor _) ≪≫ J.essImage.liftCompιIso F hF
  refine ⟨G, inferInstance, inferInstance, fun x => ?_, ⟨e⟩⟩
  rw [← homMk_eq_of_iso hY (e.app x)]
  exact (by rw [hJ]; simp [reassoc_of% hip, hip] :
    hoCat.homMk (G.obj x).as =
      hoCat.homMk i.as ≫ hoCat.homMk (J.obj (G.obj x)).as ≫ hoCat.homMk p.as)

end HigherFusion

end
