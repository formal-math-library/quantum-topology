import Canon.Lemmas.CobordismProgram.TwoObjectsLevels
import Canon.Lemmas.HigherCat.PathArrow
import Canon.Lemmas.HigherCat.SegalComposition

/-!
# The mapping spaces of the full sub-(∞,2)-category on two objects

Over a pair of labels `(i, j)` the level `(1, b)` of the full sub-(∞,2)-category on two objects
is the level `b` of the space of arrows of the ambient space from the object labelled `i` to the
one labelled `j`.

## Main definitions and results

* `CobordismProgram.twoObjectsHom X x i j b`: the inclusion of the space of arrows.
* `CobordismProgram.isPullback_twoObjectsHom`: it is the fibre over the pair of labels.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
open HigherCat

namespace CobordismProgram

/-- A map of cospans that changes the base by an isomorphism and keeps the first corner gives a
pullback square over the second corners. -/
theorem isPullback_hoPullback_map_of_isIso {U Y Y' Z Z' : SSet.{0}} {f₀ : U ⟶ Z} {g₀ : Y' ⟶ Z}
    {f : U ⟶ Z'} {g : Y ⟶ Z'} (b : Y' ⟶ Y) (γ : Z ⟶ Z') [IsIso γ] (hf : f₀ ≫ γ = 𝟙 U ≫ f)
    (hg : g₀ ≫ γ = b ≫ g) :
    IsPullback (hoPullback.map (𝟙 U) b γ hf hg) (hoPullback.snd f₀ g₀) (hoPullback.snd f g) b := by
  let m := hoPullback.map (f := f₀) (g := g₀) (f' := f) (g' := b ≫ g) (𝟙 U) (𝟙 Y') γ hf
    (by rw [Category.id_comp]; exact hg)
  have : IsIso m := hoPullback.isIso_map _ _ _ _ _
  have left : IsPullback m (hoPullback.snd f₀ g₀) (hoPullback.snd f (b ≫ g)) (𝟙 Y') :=
    IsPullback.of_horiz_isIso ⟨hoPullback.map_snd _ _ _ _ _⟩
  have h := left.paste_horiz (isPullback_hoPullback_map_snd b f g)
  simpa [m, hoPullback.map_comp] using h

variable (X : NUpleSimplicialSpace.{0} 2) (x : Fin 2 → X.Obj)

/-- A pair of simplices as a simplex of the power by the two vertices of an arrow. -/
def pairPowerIso (A : SSet.{0}) : A ⊗ A ≅ (vertexPower.obj (op ⦋1⦌)).obj A where
  hom := vertexPower.lift (op ⦋1⦌) (Fin.cons (fst _ _) fun _ => snd _ _)
  inv := lift (vertexPower.π (op ⦋1⦌) A (0 : Fin 2)) (vertexPower.π (op ⦋1⦌) A (1 : Fin 2))
  hom_inv_id := CartesianMonoidalCategory.hom_ext _ _ rfl rfl
  inv_hom_id := vertexPower.hom_ext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)

/-- Two maps to the power by the vertices of an arrow agree when their two entries agree. -/
theorem pairPower_hom_ext {W A : SSet.{0}} {φ ψ : W ⟶ (vertexPower.obj (op ⦋1⦌)).obj A}
    (h₀ : φ ≫ vertexPower.π (op ⦋1⦌) A (0 : Fin 2) = ψ ≫ vertexPower.π (op ⦋1⦌) A (0 : Fin 2))
    (h₁ : φ ≫ vertexPower.π (op ⦋1⦌) A (1 : Fin 2) = ψ ≫ vertexPower.π (op ⦋1⦌) A (1 : Fin 2)) :
    φ = ψ :=
  vertexPower.hom_ext (Fin.forall_fin_two.2 ⟨h₀, h₁⟩)

/-- The labels of the vertices of the levels `(1, b)`. -/
noncomputable abbrev twoObjectsLabels (b : SimplexCategory) :
    (((twoObjects X x) _⦋1⦌).obj (op b)) ⟶
      (vertexPower.obj (op ⦋1⦌)).obj ((SimplicialObject.const Type).obj (Fin 2)) :=
  hoPullback.snd
    ((((vertexMaps 1).app ((splitFirst 1).obj X)).app (op ⦋1⦌)).app (op fun _ : Fin 1 => b))
    ((((vertexPowers 1).map (labelPoints X x)).app (op ⦋1⦌)).app (op fun _ : Fin 1 => b))

/-- The pair of labels of an arrow. -/
def labelPair (i j : Fin 2) : (Δ[0] : SSet.{0}) ⟶
    (vertexPower.obj (op ⦋1⦌)).obj ((SimplicialObject.const Type).obj (Fin 2)) where
  app _ := ↾fun _ => ![i, j]
  naturality _ _ _ := rfl

/-- The arrows of `X` from the object labelled `i` to the one labelled `j`, as 1-morphisms with
these labels. -/
noncomputable def twoObjectsHom (i j : Fin 2) (b : SimplexCategory) :
    (X.homSpace (x i) (x j)).obj (op fun _ : Fin 1 => b) ⟶ (((twoObjects X x) _⦋1⦌).obj (op b)) :=
  hoPullback.map
    (f' := (((vertexMaps 1).app ((splitFirst 1).obj X)).app (op ⦋1⦌)).app
      (op fun _ : Fin 1 => b))
    (g' := (((vertexPowers 1).map (labelPoints X x)).app (op ⦋1⦌)).app (op fun _ : Fin 1 => b))
    (𝟙 _) (labelPair i j) (pairPowerIso _).hom
    (pairPower_hom_ext rfl rfl)
    (pairPower_hom_ext (SSet.yonedaEquiv.injective rfl) (SSet.yonedaEquiv.injective rfl))

/-- **The mapping spaces of the full sub-(∞,2)-category on two objects are those of the ambient
space between the labelled objects.** -/
theorem isPullback_twoObjectsHom (i j : Fin 2) (b : SimplexCategory) :
    IsPullback (twoObjectsHom X x i j b) (hoPullback.snd _ _) (twoObjectsLabels X x b)
      (labelPair i j) := by
  exact isPullback_hoPullback_map_of_isIso (labelPair i j) (pairPowerIso _).hom _ _

/-- The inclusion of the spaces of arrows is natural in the index of the 2-morphisms. -/
theorem twoObjectsHom_naturality (i j : Fin 2) {b b' : SimplexCategory} (θ : b' ⟶ b) :
    twoObjectsHom X x i j b ≫ ((twoObjects X x) _⦋1⦌).map θ.op =
      (X.homSpace (x i) (x j)).map (Quiver.Hom.op fun _ : Fin 1 => θ) ≫
        twoObjectsHom X x i j b' := by
  let ψ : (op ⦋1⦌, op fun _ : Fin 1 => b) ⟶ (op ⦋1⦌, op fun _ : Fin 1 => b') :=
    (𝟙 _, Quiver.Hom.op fun _ => θ)
  let φ : (op fun _ : Fin 1 => b : (Fin 1 → SimplexCategory)ᵒᵖ) ⟶ op fun _ : Fin 1 => b' :=
    Quiver.Hom.op fun _ => θ
  let V := Functor.uncurry.map ((vertexMaps 1).app ((splitFirst 1).obj X))
  let L := Functor.uncurry.map ((vertexPowers 1).map (labelPoints X x))
  let S := lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
  let P := lift (X.objPoint (x i)) (X.objPoint (x j))
  refine Eq.trans (b := twoObjectsHom X x i j b ≫ hoPullback.map _ _ _ (V.naturality ψ).symm
    (L.naturality ψ).symm) rfl (Eq.trans (Eq.trans (hoPullback.map_comp ..) (Eq.trans ?_
      (hoPullback.map_comp (α := _) (β := _) (γ := _) (hf := (S.naturality φ).symm)
        (hg := (P.naturality φ).symm) ..).symm)) rfl)
  congr 1
  · exact (Category.id_comp _).trans
      ((congrArg (· ≫ _) (congrArg (fun t => t.app _) (((splitFirst 1).obj X).map_id _))).trans
        ((Category.id_comp _).trans (Category.comp_id _).symm))
  · exact pairPower_hom_ext rfl rfl

end CobordismProgram
