/-
Endomorphism categories with the same image under whiskering.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.WhiskerReading
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.RetractReadings

/-!
# Endomorphisms with the same image

If the endomorphisms of `f` embed in those of `W` multiplicatively on classes, and those of `r`
embed by a functor reading whiskering with the same classes, then the two endomorphism categories
are equivalent, keeping identities and composites up to isomorphism.

* `HigherFusion.exists_equivalence_of_same_classes`
-/

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading
open scoped Bicategory

noncomputable section

namespace HigherFusion

/-- Fully faithful functors with the same image differ by an equivalence of their sources. -/
theorem exists_equivalence_comp_iso {A B D : Type*} [Category A] [Category B] [Category D]
    (G : A ⥤ D) (H : B ⥤ D) [G.Full] [G.Faithful] [H.Full] [H.Faithful]
    (h : ∀ a, ∃ b, Nonempty (H.obj b ≅ G.obj a)) (h' : ∀ b, ∃ a, Nonempty (H.obj b ≅ G.obj a)) :
    ∃ (K : A ⥤ B) (_ : K.IsEquivalence), Nonempty (K ⋙ H ≅ G) := by
  have := (inferInstance : H.toEssImage.IsEquivalence)
  let G' : A ⥤ H.EssImageSubcategory := ObjectProperty.lift _ G h
  have : G'.EssSurj := ⟨fun d => by
    obtain ⟨b, ⟨i⟩⟩ := d.2
    obtain ⟨a, ⟨j⟩⟩ := h' b
    exact ⟨a, ⟨(ObjectProperty.fullyFaithfulι _).preimageIso (j.symm ≪≫ i)⟩⟩⟩
  have : G'.Faithful := Functor.Faithful.of_comp_iso (G := ObjectProperty.ι _)
    (ObjectProperty.liftCompιIso _ G h)
  have : G'.Full := Functor.Full.of_comp_faithful_iso (G := ObjectProperty.ι _)
    (ObjectProperty.liftCompιIso _ G h)
  have : G'.IsEquivalence := { }
  exact ⟨G' ⋙ H.toEssImage.inv, inferInstance,
    ⟨Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft G' ((Functor.isoWhiskerLeft _ H.toEssImageCompι.symm) ≪≫
        (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight H.toEssImage.asEquivalence.counitIso _ ≪≫
            Functor.leftUnitor _)⟩⟩

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 3)} (hX : IsCompleteNFoldSegal X)
  {u x p s : X.Obj}

/-- **The same classes give equivalent endomorphisms.** -/
theorem exists_equivalence_of_same_classes {f : (X.homSpace u x).Obj} {r : (X.homSpace u p).Obj}
    {π : (X.homSpace p s).Obj} {W : (X.homSpace u s).Obj}
    (φ : (arrowHom hX u p).obj (hoCat.mk r) ≫ (arrowHom hX p s).obj (hoCat.mk π) ≅
      (arrowHom hX u s).obj (hoCat.mk W))
    (G : hoCat ((X.homSpace u x).homSpace f f) ⥤ hoCat ((X.homSpace u s).homSpace W W))
    [G.Full] [G.Faithful]
    (hmul : ∀ t t', hoCat.homMk (G.obj ((compFunctor (isCompleteNFoldSegal_homSpace hX u x) f f
      f).obj (t, t'))).as = hoCat.homMk (G.obj t).as ≫ hoCat.homMk (G.obj t').as)
    (hone : hoCat.homMk (G.obj (hoCat.mk ((X.homSpace u x).idHom f))).as = 𝟙 _)
    (H : hoCat ((X.homSpace u p).homSpace r r) ⥤ hoCat ((X.homSpace u s).homSpace W W))
    [H.Full] [H.Faithful] (hH : ReadsWhiskering hX φ H)
    (himg : ∀ t, ∃ y, hoCat.homMk (H.obj y).as = hoCat.homMk (G.obj t).as)
    (himg' : ∀ y, ∃ t, hoCat.homMk (H.obj y).as = hoCat.homMk (G.obj t).as) :
    ∃ (K : hoCat ((X.homSpace u x).homSpace f f) ⥤ hoCat ((X.homSpace u p).homSpace r r))
      (_ : K.IsEquivalence),
      (∀ t t', Nonempty (K.obj ((compFunctor (isCompleteNFoldSegal_homSpace hX u x) f f f).obj
          (t, t')) ≅ (compFunctor (isCompleteNFoldSegal_homSpace hX u p) r r r).obj
            (K.obj t, K.obj t'))) ∧
      Nonempty (K.obj (hoCat.mk ((X.homSpace u x).idHom f)) ≅
        hoCat.mk ((X.homSpace u p).idHom r)) := by
  have hS := isCompleteNFoldSegal_homSpace hX u s
  have hY := isCompleteNFoldSegal_homSpace hX u p
  obtain ⟨K, hK, ⟨i⟩⟩ := exists_equivalence_comp_iso G H
    (fun t => (himg t).imp fun _ h => nonempty_iso_of_homMk_eq hS h)
    fun y => (himg' y).imp fun _ h => nonempty_iso_of_homMk_eq hS h
  have hKG : ∀ t, hoCat.homMk (H.obj (K.obj t)).as = hoCat.homMk (G.obj t).as := fun t =>
    homMk_eq_of_iso hS (i.app t)
  have lift : ∀ y y', hoCat.homMk (H.obj y).as = hoCat.homMk (H.obj y').as →
      Nonempty (y ≅ y') := fun y y' h =>
    (nonempty_iso_of_homMk_eq hS h).map fun e => H.preimageIso e
  refine ⟨K, hK, fun t t' => lift _ _ ?_, lift _ _ ?_⟩
  · rw [hKG, hmul, ← hKG, ← hKG]
    refine (arrowHom hX u s).map_injective ?_
    rw [Functor.map_comp, hH, hH, hH, homMk_compFunctor_obj, Functor.map_comp]
    simp
  · rw [hKG, hone]
    refine (arrowHom hX u s).map_injective ?_
    have hid : hoCat.homMk (hoCat.mk ((X.homSpace u p).idHom r)).as = 𝟙 (hoCat.mk r) :=
      hoCat.homMk_idHom r
    rw [hH, hid]
    simp

end HigherFusion

end
