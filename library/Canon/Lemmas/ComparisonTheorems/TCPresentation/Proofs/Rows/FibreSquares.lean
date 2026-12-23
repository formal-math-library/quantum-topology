/-
Homotopy pullback squares of rows over the pointed finite sets.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.SegalRows
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Rows.Squares

/-!
# Squares of rows over the pointed finite sets

A square of symmetric monoidal rows which is a homotopy pullback square of cores of maps is one over
every pointed finite set.

## Main results

* `ComparisonTheorems.TCPresentation.isHomotopyPullback_coreMap_fibreOverMap`: squares over the nerve of a
  category.
* `ComparisonTheorems.TCPresentation.isHomotopyPullback_imageRow_fibre`: squares of rows.
-/

open CategoryTheory Limits Simplicial SSet Opposite MonoidalCategory HomotopicalAlgebra InfinityCat
open SSet.modelCategoryQuillen HigherCat HigherCat.Bridge

universe w v u

namespace ComparisonTheorems.TCPresentation

section Fibres

variable {D : Type u} [Category.{0} D] {W X Y Z : SSet.{u}} {pW : W ⟶ nerve D}
  {pX : X ⟶ nerve D} {pY : Y ⟶ nerve D} {pZ : Z ⟶ nerve D} (hW : IsCoCartesianFibration pW)
  (hX : IsCoCartesianFibration pX) (hY : IsCoCartesianFibration pY)
  (hZ : IsCoCartesianFibration pZ) {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
  (ha : a ≫ pX = pW) (hb : b ≫ pY = pW) (hf : f ≫ pZ = pX) (hg : g ≫ pZ = pY)

include hW hX hY hZ

/-- A homotopy pullback square of cores of maps out of `J` over the base gives one of the fibres. -/
theorem isHomotopyPullback_coreMap_fibreOverMap {J : SSet.{u}}
    (h : IsHomotopyPullback (InfinityCat.coreMap ((ihom J).map a))
      (InfinityCat.coreMap ((ihom J).map b)) (InfinityCat.coreMap ((ihom J).map f))
      (InfinityCat.coreMap ((ihom J).map g))) (s : (nerve D) _⦋0⦌) :
    IsHomotopyPullback (InfinityCat.coreMap ((ihom J).map (fibreOverMap a ha s)))
      (InfinityCat.coreMap ((ihom J).map (fibreOverMap b hb s)))
      (InfinityCat.coreMap ((ihom J).map (fibreOverMap f hf s)))
      (InfinityCat.coreMap ((ihom J).map (fibreOverMap g hg s))) := by
  have := hW.1
  have := hX.1
  have := hY.1
  have := hZ.1
  have := quasicategory_of_innerFibration pW
  have := quasicategory_of_innerFibration pX
  have := quasicategory_of_innerFibration pY
  have := quasicategory_of_innerFibration pZ
  have := fun Q : SSet.{u} => fun [Quasicategory Q] => InfinityCat.kanComplex_core ((ihom J).obj Q)
  have := InfinityCat.fibration_coreMap_ihom_map pW hW.exists_lift_equivalence J
  have := InfinityCat.fibration_coreMap_ihom_map pX hX.exists_lift_equivalence J
  have := InfinityCat.fibration_coreMap_ihom_map pY hY.exists_lift_equivalence J
  have := InfinityCat.fibration_coreMap_ihom_map pZ hZ.exists_lift_equivalence J
  have pb : ∀ {V : SSet.{u}} [Quasicategory V] (p : V ⟶ nerve D) [InnerFibration p]
      [Fibration (InfinityCat.coreMap ((ihom J).map p))],
      IsPullback (InfinityCat.coreMap ((ihom J).map (fibre p s).ι))
        (InfinityCat.coreMap ((ihom J).map (toNervePoint _)))
        (InfinityCat.coreMap ((ihom J).map p))
        (InfinityCat.coreMap ((ihom J).map (SSet.const s))) := fun p =>
    (InfinityCat.isPullback_coreMap ((isPullback_fibre_toPoint _ s).flip.map (ihom J))).flip
  refine isHomotopyPullback_of_isPullback_over (pb pW) (pb pX) (pb pY) (pb pZ)
    ?_ ?_ h ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp only [← InfinityCat.coreMap_comp, ← Functor.map_comp, hb, hf]
  all_goals rfl

end Fibres

section Rows

variable {m n : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}} (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l))
  (hdeg : ∀ (l : Fin m → SimplexCategory) (e : (𝒱.obj (op (zeroIndex m))) _⦋1⦌),
    IsCoCartesianEdge (π.app (op (zeroIndex m))) e →
      IsCoCartesianEdge (π.app (op l)) ((𝒱.map (toZero l).op).app _ e))
  (himg : ∀ l, IsIso ((imageRowIncl 𝒱).app l))

include hπ hdeg himg

/-- A homotopy pullback square of rows gives one of the fibres of the images. -/
theorem isHomotopyPullback_imageRow_fibre {lW lX lY lZ : Fin m → SimplexCategory} {w₁ : lX ⟶ lW}
    {w₂ : lY ⟶ lW} {v₁ : lZ ⟶ lX} {v₂ : lZ ⟶ lY} (hw : v₁ ≫ w₁ = v₂ ≫ w₂) (K : SSet.{u})
    (h : IsHomotopyPullback (InfinityCat.coreMap ((ihom K).map (𝒱.map w₁.op)))
      (InfinityCat.coreMap ((ihom K).map (𝒱.map w₂.op)))
      (InfinityCat.coreMap ((ihom K).map (𝒱.map v₁.op)))
      (InfinityCat.coreMap ((ihom K).map (𝒱.map v₂.op)))) (c : NFin.{u} _⦋0⦌) :
    IsHomotopyPullback
      (InfinityCat.coreMap ((ihom K).map
        (fibreOverMap ((imageRow 𝒱).map w₁.op) (imageRow_map_proj π w₁) c)))
      (InfinityCat.coreMap ((ihom K).map
        (fibreOverMap ((imageRow 𝒱).map w₂.op) (imageRow_map_proj π w₂) c)))
      (InfinityCat.coreMap ((ihom K).map
        (fibreOverMap ((imageRow 𝒱).map v₁.op) (imageRow_map_proj π v₁) c)))
      (InfinityCat.coreMap ((ihom K).map
        (fibreOverMap ((imageRow 𝒱).map v₂.op) (imageRow_map_proj π v₂) c))) := by
  have hc : ∀ l, IsCoCartesianFibration
      ((imageRowProj π).app (op l) : (imageRow 𝒱).obj (op l) ⟶ NFin.{u}) := fun l =>
    isCoCartesianFibration_imageRowProj (fun l => (hπ l).1) hdeg (op l)
  refine isHomotopyPullback_coreMap_fibreOverMap (D := FinPtd.{u}) (hc _) (hc _) (hc _) (hc _)
    (imageRow_map_proj π w₁) (imageRow_map_proj π w₂) (imageRow_map_proj π v₁)
    (imageRow_map_proj π v₂) ?_ c
  exact (isHomotopyPullback_map_iff_of_natTrans
    (Functor.whiskerRight (imageRowIncl 𝒱) (coreMaps K)) (fun l =>
      have := himg l
      have : IsIso ((Functor.whiskerRight (imageRowIncl 𝒱) (coreMaps K)).app l) :=
        inferInstanceAs (IsIso ((coreMaps K).map ((imageRowIncl 𝒱).app l)))
      HigherCat.isWeakEquivalence_of_isIso _)
    (a := w₁.op) (b := w₂.op) (f := v₁.op) (g := v₂.op) (by rw [← op_comp, hw, op_comp])).2 h

end Rows

end ComparisonTheorems.TCPresentation
