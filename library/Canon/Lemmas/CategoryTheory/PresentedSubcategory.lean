/-
Generators and relations on a part of the objects present a full subcategory.
-/
import Mathlib.CategoryTheory.Category.Quiv
import Mathlib.Combinatorics.Quiver.Covering

/-!
# Presented categories and parts of their objects

A category presented by generators and relations has, on a set of objects that no generator leaves,
the same morphisms as the category presented by the generators and relations between these objects.

## Main results

* `CategoryTheory.Quotient.exists_full_faithful`: relations on a full subcategory that no morphism
  leaves.
* `CategoryTheory.Quotient.exists_full_faithful_paths`: generators and relations.
-/

universe u v u' v'

namespace CategoryTheory.Quotient

/-- A relation on a category restricts to a full subcategory that no morphism leaves: the quotient
of the subcategory is a full subcategory of the quotient. -/
theorem exists_full_faithful {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    (F : C ⥤ D) [F.Full] [F.Faithful] (hF : ∀ x d, (F.obj x ⟶ d) → ∃ y, F.obj y = d)
    {r : HomRel C} {s : HomRel D} (h : ∀ x y (f g : x ⟶ y), r f g ↔ s (F.map f) (F.map g)) :
    ∃ G : Quotient r ⥤ Quotient s, G.Full ∧ G.Faithful ∧ functor r ⋙ G = F ⋙ functor s := by
  have hs (x y : C) (f g : x ⟶ y) (hfg : r f g) : (F ⋙ functor s).map f = (F ⋙ functor s).map g :=
    Quotient.sound s ((h x y f g).1 hfg)
  refine ⟨lift r (F ⋙ functor s) hs, ⟨?_⟩, ⟨?_⟩, rfl⟩
  · rintro ⟨x⟩ ⟨y⟩ ⟨f⟩
    exact ⟨(functor r).map (F.preimage f), congrArg (functor s).map (F.map_preimage f)⟩
  · rintro ⟨x⟩ ⟨y⟩ ⟨f⟩ ⟨g⟩ hfg
    have key {p q : F.obj x ⟶ F.obj y}
        (hpq : Relation.EqvGen (@HomRel.CompClosure D _ s (F.obj x) (F.obj y)) p q) :
        (functor r).map (F.preimage p) = (functor r).map (F.preimage q) := by
      induction hpq with
      | rel p q hpq =>
        obtain ⟨a, b, p, m, n, q, hmn⟩ := hpq
        obtain ⟨a, rfl⟩ := hF x a p
        obtain ⟨b, rfl⟩ := hF a b m
        have := Quotient.sound r ((h a b (F.preimage m) (F.preimage n)).2 (by simpa using hmn))
        have e (m : F.obj a ⟶ F.obj b) :
            F.preimage (p ≫ m ≫ q) = F.preimage p ≫ F.preimage m ≫ F.preimage q :=
          F.map_injective (by simp)
        rw [e, e, Functor.map_comp, Functor.map_comp, this, ← Functor.map_comp, ← Functor.map_comp]
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    have := key ((functor_homRel_eq_compClosure_eqvGen s _ _).1 hfg)
    rwa [F.preimage_map, F.preimage_map] at this

/-- A map of quivers that is injective on vertices and bijective on the arrows from each vertex
makes the category presented by its source, with the relations that hold in its target, a full
subcategory of the category presented by its target. -/
theorem exists_full_faithful_paths {V : Type u} [Quiver.{v} V] {W : Type u'} [Quiver.{v'} W]
    (φ : V ⥤q W) (h₁ : Function.Injective φ.obj) (h₂ : ∀ x, Function.Bijective (φ.star x))
    {r : HomRel (Paths V)} {s : HomRel (Paths W)}
    (h : ∀ x y (p q : x ⟶ y), r p q ↔ s ((Cat.freeMap φ).map p) ((Cat.freeMap φ).map q)) :
    ∃ G : Quotient r ⥤ Quotient s,
      G.Full ∧ G.Faithful ∧ functor r ⋙ G = Cat.freeMap φ ⋙ functor s := by
  have hb (x y : V) : Function.Bijective (φ.mapPath : Quiver.Path x y → _) := by
    refine ⟨fun p q hpq => ?_, fun p => ?_⟩
    · have := (φ.pathStar_bijective h₂ x).1 (a₁ := ⟨y, p⟩) (a₂ := ⟨y, q⟩)
        (Sigma.ext rfl (heq_of_eq hpq))
      exact eq_of_heq (Sigma.mk.inj this).2
    · obtain ⟨⟨z, q⟩, hq⟩ := (φ.pathStar_bijective h₂ x).2 ⟨_, p⟩
      obtain rfl : z = y := h₁ (congrArg Sigma.fst hq)
      exact ⟨q, eq_of_heq (Sigma.mk.inj hq).2⟩
  have hp (x : V) (z : W) (p : Quiver.Path (φ.obj x) z) : ∃ y, φ.obj y = z :=
    let ⟨⟨y, _⟩, h⟩ := (φ.pathStar_bijective h₂ x).2 ⟨z, p⟩
    ⟨y, congrArg Sigma.fst h⟩
  have : (Cat.freeMap φ).Full := ⟨fun {x y} => (hb x y).2⟩
  have : (Cat.freeMap φ).Faithful := ⟨fun {x y} => @(hb x y).1⟩
  exact exists_full_faithful (Cat.freeMap φ) hp h

end CategoryTheory.Quotient
