import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.Bridge.Proofs.InfinityCat.ChainColimit.Chains
import Canon.Lemmas.HigherCat.NerveEquivalence

/-!
# Equivalences on chains

An equivalence of categories that preserves and reflects a class of arrows is an equivalence on
chains of every length, with the natural transformations that are in the class at each vertex.

## Main results

* `Canon.ChainLevel.isEquivalence_map`
* `Canon.isWeakEquivalence_nerveMap_of_square`
-/

open CategoryTheory

namespace Canon

/-- In a square of functors with two equivalences, if the third is a weak equivalence on nerves then
so is the fourth. -/
theorem isWeakEquivalence_nerveMap_of_square {A B C D : Type} [Category.{0} A]
    [Category.{0} B] [Category.{0} C] [Category.{0} D] {F : A ⥤ B} {G : B ⥤ D} {F' : A ⥤ C}
    {G' : C ⥤ D} [G.IsEquivalence] [F'.IsEquivalence] (e : F ⋙ G = F' ⋙ G')
    (h : IsWeakEquivalence (nerveMap G')) : IsWeakEquivalence (nerveMap F) := by
  have e' : nerveMap F ≫ nerveMap G = nerveMap F' ≫ nerveMap G' :=
    (rfl : _ = nerveMap (F ⋙ G)).trans ((congrArg nerveMap e).trans rfl)
  rw [HigherCat.Bridge.isWeakEquivalence_iff] at h ⊢
  refine .of_comp_right (HigherCat.isWeakEquivalence_nerveMap_of_isEquivalence G) ?_
  rw [e']
  exact (HigherCat.isWeakEquivalence_nerveMap_of_isEquivalence F').comp h

namespace ChainLevel

variable {K K' : Type} [SmallCategory K] [SmallCategory K'] {W : MorphismProperty K}
  [W.IsMultiplicative] {W' : MorphismProperty K'} [W'.IsMultiplicative]

/-- An equivalence of categories that preserves and reflects a class is one on chains of every
length. -/
theorem isEquivalence_map (j : K ⥤ K') [j.IsEquivalence]
    (hj : ∀ ⦃a b : K⦄ (f : a ⟶ b), W f ↔ W' (j.map f)) (hiso : ∀ ⦃a b : K'⦄ (e : a ≅ b), W' e.hom)
    (k : ℕ) : (ChainLevel.map j (fun _ _ f => (hj f).1) k).IsEquivalence where
  faithful := ⟨fun h => WideSubcategory.hom_ext _ (NatTrans.ext (funext fun i => j.map_injective
    (congrArg (fun f => f.hom.app i) h)))⟩
  full := ⟨fun {c d} f => by
    have hf (i) : j.map (j.preimage (f.hom.app i)) = f.hom.app i := j.map_preimage _
    refine ⟨⟨{ app := fun i => j.preimage (f.hom.app i)
               naturality := fun i i' g => j.map_injective ?_ }, fun i => (hj _).2 ?_⟩,
      WideSubcategory.hom_ext _ (NatTrans.ext (funext hf))⟩
    · rw [j.map_comp, j.map_comp, hf, hf]
      exact f.hom.naturality g
    · exact (congrArg (W' ·) (hf i)).mpr (f.property i)⟩
  essSurj := ⟨fun c => by
    let e : c.obj ⋙ j.inv ⋙ j ≅ c.obj := Functor.isoWhiskerLeft c.obj j.asEquivalence.counitIso
    exact ⟨⟨c.obj ⋙ j.inv⟩, ⟨{ hom := ⟨e.hom, fun i => hiso (e.app i)⟩
                               inv := ⟨e.inv, fun i => hiso (e.app i).symm⟩
                               hom_inv_id := WideSubcategory.hom_ext _ e.hom_inv_id
                               inv_hom_id := WideSubcategory.hom_ext _ e.inv_hom_id }⟩⟩⟩

end ChainLevel

end Canon
