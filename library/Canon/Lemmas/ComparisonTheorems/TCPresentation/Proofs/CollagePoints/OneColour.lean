import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.CellFunctor
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.TupleHom

/-!
# Morphisms of level diagrams on one point

The morphisms between two level diagrams on one point, and their icons, are those between the
collages at the point.

## Main definitions and results

* `ComparisonTheorems.TCPresentation.atPoint`: the morphism of collages at the point.
* `ComparisonTheorems.TCPresentation.isEquivalence_atPoint`: it determines the morphism of level diagrams.
-/

universe w

open CategoryTheory Canon

noncomputable section

namespace ComparisonTheorems.TCPresentation

variable {k : Type w} [Field k] {P : Type} [Preorder P]

/-- The morphism of collages at the point of a morphism of level diagrams on one point. -/
@[simps]
def atPoint (L L' : LevelData k 1 P) :
    LevelHom L L' ⥤ CollageHom (L.collage (fullColour 1)) (L'.collage (fullColour 1)) where
  obj F := F.hom (fullColour 1)
  map η := η.app (fullColour 1)

/-- The one point is the only single colour. -/
theorem isSingleColour_fullColour : IsSingleColour fun _ : Fin 1 => fullColour 1 :=
  fun _ _ => ⟨fun _ => Subsingleton.elim _ _, fun _ => rfl⟩

/-- Morphisms of level diagrams on one point are morphisms of the collages at the point. -/
theorem isEquivalence_atPoint {L L' : LevelData k 1 P} (hL : L.IsMoritaLevel)
    (h : L.HasCanonicalUnits) (h' : L'.HasCanonicalUnits) : (atPoint L L').IsEquivalence where
  faithful := ⟨fun {F G} θ θ' e => LevelHom.icon_ext_single isSingleColour_fullColour hL fun _ => e⟩
  full := ⟨fun {F G} η => by
    obtain ⟨θ, hθ⟩ := LevelHom.exists_icon_single isSingleColour_fullColour hL
      (F := F) (G := G) fun _ => η
    exact ⟨θ, hθ 0⟩⟩
  essSurj := ⟨fun F => by
    obtain ⟨B, rfl⟩ : ∃ B, L = LevelData.ofCollage B := ⟨_, h (ColourMap.id 1)⟩
    obtain ⟨B', rfl⟩ : ∃ B', L' = LevelData.ofCollage B' := ⟨_, h' (ColourMap.id 1)⟩
    exact ⟨LevelHom.ofCollageHom F, ⟨Iso.refl F⟩⟩⟩

end ComparisonTheorems.TCPresentation
