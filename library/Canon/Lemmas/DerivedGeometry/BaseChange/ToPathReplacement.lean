import Canon.Lemmas.InfinityCat.PathFibreProductMapFirst

/-!
# The map of a fibre product to a path replacement

The map of the fibre product by paths of `f` and `g` to the path replacement of `g` is determined by
what it keeps: the point of the source of `g` and the path.

## Main results

* `InfinityCat.pathFibreProduct.eq_mapFirst_iff`,
  `DerivedGeometry.Prestack.fibreProduct.eq_toPathReplacement_iff`.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial SSet

namespace InfinityCat.pathFibreProduct

variable {B : SSet.{u}} {X U V : Over B} {f : X ⟶ V} {g : U ⟶ V}

/-- **The map to the path replacement** is the one that keeps the point of the source of `g` and the
path. -/
theorem eq_mapFirst_iff {φ : pathFibreProduct f g ⟶ pathFibreProduct (𝟙 V) g} :
    φ = mapFirst f g ↔ φ ≫ snd (𝟙 V) g = snd f g ∧
      φ.left ▷ Δ[1] ≫ homotopy (𝟙 V) g = homotopy f g := by
  refine ⟨?_, fun ⟨h₁, h₂⟩ => Over.OverMorphism.ext (hom_ext ?_ ?_ ?_)⟩
  · rintro rfl
    exact ⟨mapFirst_snd f g, mapFirst_homotopy f g⟩
  · have h := congrArg (ι₀ ≫ ·) (h₂.trans (mapFirst_homotopy f g).symm)
    simpa [ι₀_homotopy] using h
  · exact congrArg Over.Hom.left (h₁.trans (mapFirst_snd f g).symm)
  · exact h₂.trans (mapFirst_homotopy f g).symm

end InfinityCat.pathFibreProduct

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {X U V : Prestack k} {f : X ⟶ V} {g : U ⟶ V}

/-- **The map to the path replacement** is the one that keeps the point of the source of `g` and the
path. -/
theorem fibreProduct.eq_toPathReplacement_iff {φ : fibreProduct f g ⟶ pathReplacement g} :
    φ = fibreProduct.toPathReplacement f g ↔ φ ≫ fibreProduct.snd (𝟙 V) g = fibreProduct.snd f g ∧
      Hom.points φ ▷ Δ[1] ≫ InfinityCat.pathFibreProduct.homotopy (𝟙 V.obj) g.hom =
        InfinityCat.pathFibreProduct.homotopy f.hom g.hom := by
  have h := InfinityCat.pathFibreProduct.eq_mapFirst_iff (f := f.hom) (g := g.hom) (φ := φ.hom)
  exact ⟨fun e => (h.1 (congrArg _ e)).imp_left (ObjectProperty.hom_ext _),
    fun ⟨h₁, h₂⟩ => ObjectProperty.hom_ext _ (h.2 ⟨congrArg (·.hom) h₁, h₂⟩)⟩

end DerivedGeometry.Prestack
