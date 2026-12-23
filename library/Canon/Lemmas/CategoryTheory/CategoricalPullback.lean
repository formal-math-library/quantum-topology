import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic

/-!
# A criterion for categorical pullbacks

A square of functors is a categorical pullback, if two opposite sides are fully faithful and an
object comes from the first corner as soon as its image comes from the other side. An equivalence
of one of the categories gives an equivalence of the categorical pullbacks.

## Main definition

* `CategoryTheory.Limits.CategoricalPullback.mapRight`

## Main result

* `CategoryTheory.Limits.CategoricalPullback.isEquivalence_of_fullyFaithful`
-/

open CategoryTheory

namespace CategoryTheory.Limits.CategoricalPullback

variable {X A B C : Type*} [Category* X] [Category* A] [Category* B] [Category* C] {F : A ⥤ B}
  {G : C ⥤ B} (S : CatCommSqOver F G X) [F.Full] [F.Faithful] [S.snd.Full] [S.snd.Faithful]

/-- A square of functors is a categorical pullback, if two opposite sides are fully faithful and an
object comes from the first corner as soon as its image comes from the other side. -/
theorem isEquivalence_of_fullyFaithful
    (h : ∀ (a : A) (c : C), (F.obj a ≅ G.obj c) → S.snd.essImage c) :
    ((CatCommSqOver.toFunctorToCategoricalPullback F G X).obj S).IsEquivalence where
  full := ⟨fun {x y} f ↦ by
    let g : S.snd.obj x ⟶ S.snd.obj y := f.snd
    have hg : S.snd.map (S.snd.preimage g) = g := S.snd.map_preimage g
    have hf : F.map f.fst ≫ S.iso.hom.app y = S.iso.hom.app x ≫ G.map g := f.w
    refine ⟨S.snd.preimage g, hom_ext (F.map_injective ((cancel_mono (S.iso.hom.app y)).1 ?_)) hg⟩
    refine (S.iso.hom.naturality _).trans (Eq.trans ?_ hf.symm)
    exact congrArg (S.iso.hom.app x ≫ G.map ·) hg⟩
  faithful := ⟨fun h ↦ S.snd.map_injective congr(($h).snd)⟩
  essSurj := ⟨fun y ↦ by
    obtain ⟨x, ⟨e⟩⟩ := h y.fst y.snd y.iso
    refine ⟨x, ⟨mkIso (F.preimageIso (S.iso.app x ≪≫ G.mapIso e ≪≫ y.iso.symm)) e ?_⟩⟩
    rw [F.preimageIso_hom, F.map_preimage]
    change (S.iso.hom.app x ≫ G.map e.hom ≫ y.iso.inv) ≫ y.iso.hom = S.iso.hom.app x ≫ G.map e.hom
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]⟩

variable {D : Type*} [Category* D] (F : A ⥤ B) (G : C ⥤ B) (E : D ⥤ C)

/-- The functor of categorical pullbacks that a functor to one of the categories gives. -/
def mapRight : CategoricalPullback F (E ⋙ G) ⥤ CategoricalPullback F G where
  obj x := ⟨x.fst, E.obj x.snd, x.iso⟩
  map f := ⟨f.fst, E.map f.snd, f.w⟩

instance [E.IsEquivalence] : (mapRight F G E).IsEquivalence where
  full := ⟨fun {x y} f ↦
    have h : E.map (E.preimage f.snd) = f.snd := E.map_preimage (Y := y.snd) f.snd
    ⟨⟨f.fst, E.preimage f.snd, f.w.trans congr(x.iso.hom ≫ G.map $h.symm)⟩, hom_ext rfl h⟩⟩
  faithful := ⟨fun h ↦ hom_ext congr(($h).fst) (E.map_injective congr(($h).snd))⟩
  essSurj := ⟨fun y ↦
    let e : E.obj (E.objPreimage y.snd) ≅ y.snd := E.objObjPreimageIso y.snd
    ⟨⟨y.fst, E.objPreimage y.snd, y.iso ≪≫ G.mapIso e.symm⟩, ⟨mkIso (.refl _) e (by
      change F.map (𝟙 _) ≫ _ = (y.iso.hom ≫ G.map e.inv) ≫ G.map e.hom
      simp)⟩⟩⟩

end CategoryTheory.Limits.CategoricalPullback
