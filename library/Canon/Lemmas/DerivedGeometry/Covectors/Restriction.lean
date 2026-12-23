import Canon.Lemmas.DerivedGeometry.Covectors.Pullback

/-!
# Covectors with values in a smaller algebra

A covector at a point over a larger algebra comes from one over a smaller algebra if its values on
the tangent vectors of the smaller one are there.

## Main result

* `DerivedGeometry.ClassicalPrestack.Covector.exists_isExtension_of_injective`
-/

noncomputable section

universe u

open CategoryTheory

namespace DerivedGeometry.ClassicalPrestack.Covector

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {x y : X.obj} {m : x ⟶ y}

/-- **Covectors with values in a smaller algebra.** -/
theorem exists_isExtension_of_injective (hm : Function.Injective (X.p.map m).hom) (ζ : Covector y)
    (h : ∀ ⦃w : X.obj⦄ (g : w ⟶ x) (D : tangentVectors (X.p.map g).hom)
      (E : tangentVectors (X.p.map (g ≫ m)).hom), (∀ a, E.1 a = (X.p.map m).hom (D.1 a)) →
        ζ.toFun (g ≫ m) E ∈ Set.range (X.p.map m).hom) :
    ∃ ξ : Covector x, ξ.IsExtension m ζ := by
  let E {w : X.obj} (g : w ⟶ x) (D : tangentVectors (X.p.map g).hom) :
      tangentVectors (X.p.map (g ≫ m)).hom :=
    ⟨(X.p.map m).hom.toLinearMap ∘ₗ D.1, fun a b => by simp [D.2 a b]⟩
  choose f hf using fun {w : X.obj} (g : w ⟶ x) D => h g D (E g D) fun _ => rfl
  have hadd {w : X.obj} (g : w ⟶ x) (D D' : tangentVectors (X.p.map g).hom) :
      f g (D + D') = f g D + f g D' := hm (by
    have h1 : E g (D + D') = E g D + E g D' := Subtype.ext (LinearMap.ext fun a => by simp [E])
    rw [map_add, hf, hf, hf, h1, map_add])
  have hsmul {w : X.obj} (g : w ⟶ x) (c : X.p.obj x) (D : tangentVectors (X.p.map g).hom) :
      f g (c • D) = c * f g D := hm (by
    have h1 : E g (c • D) = (X.p.map m).hom c • E g D :=
      Subtype.ext (LinearMap.ext fun a => by simp [E])
    rw [map_mul, hf, hf, h1]
    exact (ζ.toFun (g ≫ m)).map_smul _ _)
  have hcomp {w w' : X.obj} (n : w ⟶ w') (g : w' ⟶ x) (D : tangentVectors (X.p.map g).hom) :
      f (n ≫ g) ⟨_, comp_mem_tangentVectors n g D.2⟩ = f g D := hm (by
    rw [hf, hf, ← ζ.map_comp n (g ≫ m) (E g D)]
    exact toFun_congr ζ (Category.assoc n g m) (LinearMap.ext fun _ => rfl))
  exact ⟨⟨fun w g => ⟨⟨f g, hadd g⟩, hsmul g⟩, fun _ _ => hcomp⟩, fun w g D E' hE =>
    (toFun_congr ζ rfl (LinearMap.ext hE)).trans (hf g D).symm⟩

end DerivedGeometry.ClassicalPrestack.Covector

end
