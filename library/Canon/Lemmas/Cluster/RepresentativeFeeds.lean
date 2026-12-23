import Canon.Cluster.SaturatedCoordinateGroupoid
import Mathlib.CategoryTheory.HomCongr
import Mathlib.CategoryTheory.NatIso

/-!
# Representatives of the classes of feeds

The saturated coordinate groupoid is defined with one representative feed in each class.  Any
other choice of representatives gives an isomorphic groupoid, the identity on the classes.

## Main results

* `Cluster.SaturatedModularGroupoid.nonempty_iso`: isomorphic feeds are isomorphic objects.
* `Cluster.SaturatedCoordinateGroupoid.exists_isEquivalence`: the choice of representatives does
  not matter.
-/

universe v u u'

open CategoryTheory

/-- Categories induced along two maps with isomorphic values are isomorphic. -/
theorem CategoryTheory.InducedCategory.exists_isEquivalence {C : Type u} {D : Type u'}
    [Category.{v} D] {F G : C → D} (e : ∀ c, F c ≅ G c) :
    ∃ E : InducedCategory D F ⥤ InducedCategory D G, E.IsEquivalence ∧ ∀ c, E.obj c = c := by
  let E : InducedCategory D F ⥤ InducedCategory D G :=
    { obj := id
      map := fun f => homMk (((inducedFunctor F).copyObj G e).map f)
      map_id := fun c => hom_ext (((inducedFunctor F).copyObj G e).map_id c)
      map_comp := fun f g => hom_ext (((inducedFunctor F).copyObj G e).map_comp f g) }
  have hb (c c') : Function.Bijective (E.map : (c ⟶ c') → _) :=
    homEquiv.symm.bijective.comp (((e c).homCongr (e c')).bijective.comp homEquiv.bijective)
  have : E.Full := ⟨fun {c c'} => (hb c c').2⟩
  have : E.Faithful := ⟨fun {c c'} => (hb c c').1⟩
  have : E.EssSurj := ⟨fun c => ⟨c, ⟨Iso.refl _⟩⟩⟩
  exact ⟨E, {}, fun _ => rfl⟩

namespace Cluster

/-- Isomorphic feeds are isomorphic objects of the saturated cluster modular groupoid. -/
theorem SaturatedModularGroupoid.nonempty_iso {f g : IndexedFeed.{u}} {σ : f.1 ≃ g.1}
    (h : f.2.IsIsomorphism g.2 σ) :
    Nonempty (SaturatedModularGroupoid.of f ≅ SaturatedModularGroupoid.of g) := by
  have h' : g.2.IsIsomorphism f.2 σ.symm :=
    ⟨fun a b => by simpa using (h.1 (σ.symm a) (σ.symm b)).symm,
      fun a => by simpa using (h.2 (σ.symm a)).symm⟩
  have key {f g : IndexedFeed.{u}} {σ : f.1 ≃ g.1} (h : f.2.IsIsomorphism g.2 σ)
      (h' : g.2.IsIsomorphism f.2 σ.symm) :
      (Quotient.functor SaturatedRel.{u}).map (isoPath σ h ≫ isoPath σ.symm h') = 𝟙 _ := by
    have h1 : f.2.IsIsomorphism f.2 (Equiv.refl f.1) := ⟨fun _ _ => rfl, fun _ => rfl⟩
    have h2 : σ.trans σ.symm = Equiv.refl f.1 := σ.self_trans_symm
    refine (CategoryTheory.Quotient.sound _ (Or.inl ⟨g, σ, σ.symm, h, h', h2 ▸ h1, rfl, rfl⟩)).trans ?_
    refine Eq.trans ?_ (CategoryTheory.Quotient.sound _ (Or.inr (Or.inl ⟨rfl, h1, rfl, rfl⟩)))
    simp only [eqToHom_refl, Category.comp_id]
    congr 2
  exact ⟨⟨(Quotient.functor _).map (isoPath σ h), (Quotient.functor _).map (isoPath σ.symm h'),
    ((Quotient.functor _).map_comp _ _).symm.trans (key h h'),
    ((Quotient.functor _).map_comp _ _).symm.trans (key (σ := σ.symm) h' h)⟩⟩

namespace SaturatedCoordinateGroupoid

/-- **The saturated coordinate groupoid does not depend on the representatives.**  For any choice
of a feed `r c` in every class `c` it is isomorphic to the groupoid with the same objects whose
morphisms are those of the saturated cluster modular groupoid between the feeds `r c`. -/
theorem exists_isEquivalence {i : IndexedFeed.{u}}
    (r : Quotient (isomorphic i) → {f : IndexedFeed.{u} // IsEquivalent i f})
    (hr : ∀ c, Quotient.mk _ (r c) = c) :
    ∃ F : SaturatedCoordinateGroupoid i ⥤ InducedCategory SaturatedModularGroupoid.{u}
        fun c => SaturatedModularGroupoid.of (r c).1,
      F.IsEquivalence ∧ ∀ c, F.obj c = c := by
  have e (c : Quotient (isomorphic i)) : Nonempty (SaturatedModularGroupoid.of (representative c) ≅
      SaturatedModularGroupoid.of (r c).1) := by
    obtain ⟨σ, h⟩ := Quotient.exact ((Quotient.out_eq c).trans (hr c).symm)
    exact SaturatedModularGroupoid.nonempty_iso h
  exact InducedCategory.exists_isEquivalence fun c => (e c).some

end SaturatedCoordinateGroupoid

end Cluster
