import Canon.DerivedGeometry.PrestackFibreProduct
import Canon.Lemmas.InfinityCat.PathFibreProduct.OfPath

/-!
# Maps to a fibre product of prestacks

A map to the fibre product of `f` and `g` is a pair of maps with a path between their images over
constant paths of algebras.

## Main results

* `DerivedGeometry.Prestack.fibreProduct.existsUnique_hom`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory SSet

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {X U V T : Prestack k} (f : X ⟶ V) (g : U ⟶ V)

/-- **The universal property of the fibre product**: two maps and a path between their images over
constant paths of algebras come from exactly one map to the fibre product. -/
theorem fibreProduct.existsUnique_hom (a : T ⟶ X) (b : T ⟶ U) (G : T.points ⊗ Δ[1] ⟶ V.points)
    (hG : G ≫ V.proj = CartesianMonoidalCategory.fst _ _ ≫ T.proj)
    (h₀ : ι₀ ≫ G = Hom.points (a ≫ f)) (h₁ : ι₁ ≫ G = Hom.points (b ≫ g)) :
    ∃! φ : T ⟶ fibreProduct f g, φ ≫ fibreProduct.fst f g = a ∧ φ ≫ fibreProduct.snd f g = b ∧
      Hom.points φ ▷ Δ[1] ≫ InfinityCat.pathFibreProduct.homotopy f.hom g.hom = G := by
  refine ⟨ObjectProperty.homMk (InfinityCat.pathFibreProduct.ofPath a.hom b.hom G hG h₀ h₁),
    ⟨ObjectProperty.hom_ext _ (InfinityCat.pathFibreProduct.ofPath_fst a.hom b.hom G hG h₀ h₁),
      ObjectProperty.hom_ext _ (InfinityCat.pathFibreProduct.ofPath_snd a.hom b.hom G hG h₀ h₁),
      InfinityCat.pathFibreProduct.ofPath_homotopy a.hom b.hom G hG h₀ h₁⟩, ?_⟩
  rintro φ ⟨ha, hb, hh⟩
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext
    (InfinityCat.pathFibreProduct.hom_ext ?_ ?_ ?_))
  · exact (congrArg Hom.points ha).trans (congrArg Over.Hom.left
      (InfinityCat.pathFibreProduct.ofPath_fst a.hom b.hom G hG h₀ h₁)).symm
  · exact (congrArg Hom.points hb).trans (congrArg Over.Hom.left
      (InfinityCat.pathFibreProduct.ofPath_snd a.hom b.hom G hG h₀ h₁)).symm
  · exact hh.trans (InfinityCat.pathFibreProduct.ofPath_homotopy a.hom b.hom G hG h₀ h₁).symm

end DerivedGeometry.Prestack
