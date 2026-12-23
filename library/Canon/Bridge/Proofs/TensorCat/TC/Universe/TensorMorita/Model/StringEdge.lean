import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.MoritaCondition
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.StringCells
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.StringColumn
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.UnitEquivalence

/-!
# Strings of length one are morphisms of collages

Taking the edge at the point is, on strings of length `1` between diagrams of the Morita
3-category on one point, an equivalence with the morphisms of their collages, compatible with
restriction on the nose.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2; Lack,
*Icons*.
-/

universe w

noncomputable section

open CategoryTheory

namespace Canon

variable {k : Type w} [Field k] {P Q : Type} [Preorder P] [Preorder Q]

namespace moritaCondition

/-- The collage at the point of a diagram on one point. -/
abbrev collage (x : (moritaCondition k).Obj 1 P) : Collage k P :=
  x.1.collage (fullColour 1)

/-- The collage at the point is a diagram of the Morita 3-category. -/
theorem isMoritaDiagram_collage (x : (moritaCondition k).Obj 1 P) : (collage x).IsMoritaDiagram :=
  x.2.1.isMoritaDiagram _

variable (V : Fin 2 → (moritaCondition k).Obj 1 P)

/-- The edge at the point of a string of length `1`. -/
def edgeFunctor : (moritaCondition k).StringsWith V ⥤
    CollageHom (collage (V 0)) (collage (V 1)) where
  obj x := (x.map (Fin.zero_le (1 : Fin 2))).hom (fullColour 1)
  map η := (η.app (Fin.zero_le (1 : Fin 2))).app (fullColour 1)

theorem exists_eq_ofCollage :
    ∃ (B : Fin 2 → Collage k P) (hB : ∀ β, (B β).IsMoritaDiagram),
      V = fun β ↦ ofCollage (B β) (hB β) :=
  ⟨_, _, funext fun β ↦ eq_ofCollage (V β)⟩

instance : (edgeFunctor V).Faithful where
  map_injective {x y} η θ e := by
    obtain ⟨B, hB, rfl⟩ := exists_eq_ofCollage V
    exact LevelString.hom_ext_edge ((LevelHom.atPoint (B 0) (B 1)).map_injective e)

instance : (edgeFunctor V).Full where
  map_surjective {x y} f := by
    obtain ⟨B, hB, rfl⟩ := exists_eq_ofCollage V
    have i₁ : (LevelHom.atPoint (B 0) (B 1)).Full := inferInstance
    obtain ⟨v, hv⟩ := i₁.map_surjective
      (X := x.map (Fin.zero_le (1 : Fin 2))) (Y := y.map (Fin.zero_le (1 : Fin 2))) f
    obtain ⟨η, hη⟩ := LevelString.exists_hom_edge v
    exact ⟨η, (congrArg (LevelHom.atPoint (B 0) (B 1)).map hη).trans hv⟩

instance : (edgeFunctor V).EssSurj where
  mem_essImage F := by
    obtain ⟨B, hB, rfl⟩ := exists_eq_ofCollage V
    exact ⟨LevelString.ofHom
      (W := fun β ↦ LevelData.ofCollage (B β)) (LevelHom.ofCollageHom F), ⟨Iso.refl _⟩⟩

end moritaCondition

end Canon

end
