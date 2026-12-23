/-
Morphisms over the circle are detected at the base point.
-/
import Canon.FusionFieldTheory.Proofs.Powers.CircleReverse
import Canon.FusionFieldTheory.Proofs.Powers.ParallelPaths
import Canon.TensorCat.TC.Presentation

/-!
# Morphisms over the circle at the base point

In a complete 3-fold Segal space with homotopy discrete spaces of 3-morphisms the value at the
base point is faithful on the 3-morphisms of the circle power.

* `FusionFieldTheory.faithful_baseValue`: faithfulness.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionOne (evalPower)
open TensorCat (IsHomotopyDiscrete)

noncomputable section

namespace FusionFieldTheory

/-- Maps equalised by a fibred equaliser into spaces with homotopy discrete arrows are detected
in the middle. -/
theorem faithful_map_of_fibredEqualizer {P L X : NUpleSimplicialSpace.{0} 1} {r : P ⟶ L}
    {E₀ E₁ : L ⟶ X} {B : P ⟶ X} (h₀ : r ≫ E₀ = B) (h₁ : r ≫ E₁ = B)
    (h : ∀ j, IsFibredEqualizer (r.app j) (E₀.app j) (E₁.app j))
    (hP : IsSegalSpace P.zeroSlice) (hL : IsSegalSpace L.zeroSlice)
    (kL : ∀ M, SSet.KanComplex (L.obj M)) (kX : ∀ M, SSet.KanComplex (X.obj M))
    (w₀ : (hoCat.map E₀).IsEquivalence)
    (hdisc : ∀ c d : X.Obj, IsHomotopyDiscrete (X.homSpace c d).core) :
    (hoCat.map B).Faithful := by
  refine ⟨fun {p q} ψ ψ' e ↦ ?_⟩
  obtain ⟨a, rfl⟩ : ∃ a, p = hoCat.mk a := ⟨p.as, rfl⟩
  obtain ⟨b, rfl⟩ : ∃ b, q = hoCat.mk b := ⟨q.as, rfl⟩
  have o₁ : ∀ c, objMap E₁ (objMap r c) = objMap E₀ (objMap r c) := fun c ↦
    congrArg (fun k ↦ objMap k c) (h₁.trans h₀.symm)
  subst h₀
  rw [Functor.congr_hom (hoCat.map_comp r E₀) ψ, Functor.congr_hom (hoCat.map_comp r E₀) ψ',
    cancel_epi, cancel_mono] at e
  refine eq_of_map_eq_of_fibredEqualizer h rfl rfl rfl rfl (o₁ a) (o₁ b) hP hL kL ?_
    ((hoCat.map E₀).map_injective e)
  have : SSet.KanComplex (X.homSpace (objMap E₀ (objMap r a)) (objMap E₀ (objMap r b))).core :=
    kanComplex_homSpace_obj kX _ _ _
  obtain ⟨S, φ, hφ⟩ := hdisc (objMap E₀ (objMap r a)) (objMap E₀ (objMap r b))
  exact exists_parallel_filler φ hφ

variable {Y : NUpleSimplicialSpace.{0} 3}
  {x y : NUpleSimplicialSpace.Obj (Y ⋙ ihom circle)} {x₀ y₀ : Y.Obj}
  (hx : objMap (evalPower Y circleBase) x = x₀) (hy : objMap (evalPower Y circleBase) y = y₀)
  {f g : (homSpace (Y ⋙ ihom circle) x y).Obj} {f₀ g₀ : (Y.homSpace x₀ y₀).Obj}
  (hf : objMap (homSpaceMapOfEq (evalPower Y circleBase) hx hy) f = f₀)
  (hg : objMap (homSpaceMapOfEq (evalPower Y circleBase) hx hy) g = g₀)

/-- **Faithfulness.** 3-morphisms over the circle are detected at the base point. -/
theorem faithful_baseValue (hY : IsCompleteNFoldSegal Y)
    (hYc : IsCompleteNFoldSegal (Y ⋙ ihom circle : NUpleSimplicialSpace.{0} 3))
    (hdisc : ∀ c d, IsHomotopyDiscrete (((Y.homSpace x₀ y₀).homSpace f₀ g₀).homSpace c d).core) :
    (baseValue hx hy hf hg).Faithful := by
  obtain ⟨L, r, E₀, E₁, h₀, h₁, h, hL, kL, w₀, -⟩ := exists_circle_fork hx hy hf hg hY
  exact faithful_map_of_fibredEqualizer h₀ h₁ h
    (isCompleteSegalSpace_zeroSlice
      (isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace hYc x y) f g)).1 hL kL
    (fun M ↦ (isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace hY x₀ y₀) f₀ g₀).2.1
      M.unop) w₀ hdisc

end FusionFieldTheory
