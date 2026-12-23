import Canon.Bridge.Proofs.InfinityCat.PrLTensor.DiagramLift
import Canon.Bridge.Proofs.InfinityCat.Rigid.MonoidalSection.Operations
import Canon.InfinityCat.LaxSymmetricMonoidalFunctor
import Canon.Lemmas.InfinityCat.SpanDiagram.TupleOperations

/-!
# Pure projections of tuples give universal morphisms of families

Let a functor on tuples have equivalences from its values at one entry to presentable
infinity-categories.  Read through the inert maps to the entries, the image of a map of tuples
that is inert on positions and invertible on entries is the operator of equivalences between
these, hence a universal morphism of families.

## Main results

* `InfinityCat.PointedTuple.exists_isUniversalHom_of_inert`
-/

universe v t w u

open CategoryTheory Simplicial Opposite SSet

noncomputable section

namespace InfinityCat.PointedTuple

variable {C : Type t} [Category.{v} C] (F : PointedTuple C ⥤ SSet.{u})
  (V : C → PresentableObj.{w, u})
  (ev : ∀ Y : C, F.obj ((constant 1).obj (op Y)) ⟶ (V Y).carrier)

/-- **A pure projection of tuples acts by a universal morphism of families.** -/
theorem exists_isUniversalHom_of_inert (hev : ∀ Y, IsEquivalence (ev Y)) {X Y : PointedTuple C}
    (f : X ⟶ Y) (hf : FinPtd.IsInert (toFinPtd.map f))
    (hm : ∀ i j (h : f.index i = some j), IsIso (f.map i j h)) :
    ∃ o : (show PresentableFamily.subcategory.{w, u}.Obj from
          ⟨X.index.card, fun i => V (X.obj i)⟩) ⟶
        (show PresentableFamily.subcategory.{w, u}.Obj from
          ⟨Y.index.card, fun j => V (Y.obj j)⟩),
      PresentableFamily.IsUniversalHom o ∧ CatFamily.index o.1 = f.index ∧
        AreNaturallyEquivalent
          (F.map f ≫ piSSetLift fun j => F.map (Y.inert j) ≫ ev (Y.obj j))
          ((piSSetLift fun i => F.map (X.inert i) ≫ ev (X.obj i)) ≫
            CatFamily.productHom o.1) := by
  have hf' : ∀ j : Fin Y.index.card, ∃! i : Fin X.index.card, f.index i = some j := hf
  choose i hi hu using hf'
  have hinv : ∀ j, ∃ G, AreNaturallyEquivalent (ev (X.obj (i j)) ≫ G) (𝟙 _) ∧ IsEquivalence G :=
    fun j => by
      obtain ⟨h₁, h₂, G, hG₁, hG₂⟩ := id (hev (X.obj (i j)))
      exact ⟨G, hG₁.symm, h₂, h₁, ev _, hG₂.symm, hG₁.symm⟩
  choose G hG hGe using hinv
  let b := fun j => (constant (C := C) 1).map (f.map (i j) j (hi j)).op
  have hb : ∀ j, IsEquivalence (F.map (b j)) := fun j => by
    have := hm (i j) j (hi j)
    have := (hev (X.obj (i j))).1
    exact isEquivalence_of_isIso (F.map (b j))
  obtain ⟨o, ho, hoi, hop⟩ := PresentableFamily.exists_isUniversalHom_of_bijective
    (fun i => V (X.obj i)) (fun j => V (Y.obj j)) f.index i hi hu
    (fun j => G j ≫ F.map (b j) ≫ ev (Y.obj j))
    fun j => (hGe j).comp ((hb j).comp (hev _))
  refine ⟨o, ho, hoi, ?_⟩
  rw [hop]
  have hl : (F.map f ≫ piSSetLift fun j => F.map (Y.inert j) ≫ ev (Y.obj j)) =
      piSSetLift fun j => F.map (X.inert (i j)) ≫ F.map (b j) ≫ ev (Y.obj j) :=
    piSSet_hom_ext fun j => by
      have h := (F.map_comp f (Y.inert j)).symm.trans
        ((congrArg F.map (inert_natural f (hi j) (hu j)).symm).trans
          (F.map_comp (X.inert (i j)) (b j)))
      rw [Category.assoc, piSSetLift_proj, piSSetLift_proj, reassoc_of% h]
  have hr : ((piSSetLift fun i => F.map (X.inert i) ≫ ev (X.obj i)) ≫
      piSSetLift fun j => piSSetProj (X := fun q => (V (X.obj q)).carrier) (i j) ≫
        G j ≫ F.map (b j) ≫ ev (Y.obj j)) = piSSetLift fun j =>
      F.map (X.inert (i j)) ≫ (ev (X.obj (i j)) ≫ G j) ≫ F.map (b j) ≫ ev (Y.obj j) :=
    piSSet_hom_ext fun j => by
      rw [Category.assoc, piSSetLift_proj, piSSetLift_proj, ← Category.assoc, piSSetLift_proj]
      simp only [Category.assoc]
  refine hl ▸ hr ▸ AreNaturallyEquivalent.piSSet_lift fun j => ?_
  have := (hev (X.obj (i j))).1
  have := (hev (Y.obj j)).2.1
  have h := ((hG j).symm.comp_right (F.map (b j) ≫ ev (Y.obj j))).comp_left (F.map (X.inert (i j)))
  rwa [Category.id_comp] at h

end InfinityCat.PointedTuple

end
