/-
Loops at an object as endomorphisms of an evaluation, products with endomorphisms of the unit kept.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.CircleClause.LoopModel
import Canon.HigherFusion.GappedBoundary.Proofs.Duality.WhiskerScalars

/-!
# Loops as endomorphisms of an evaluation, products kept

Double loops move along a path of objects, and whiskering with a universal arrow takes those at
the second part to the endomorphisms of the arrow. Both steps carry products with endomorphisms
of the unit to products.

* `HigherFusion.exists_loops_multiples_equivalence`: along equivalences of objects.
* `HigherFusion.exists_loops_arrowEnd_multiples`: onto the endomorphisms of a universal arrow.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open HigherFusion.LevelTheory HigherFusion.PairingSpan
open CobordismLow (IsDualizable)
open CobordismLow.DimensionOne (IsUniversalArrow)

noncomputable section

namespace HigherFusion

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hD : IsSymmetricMonoidalComplete D)

include hD

/-- Equivalent objects have equivalent double loops, products with endomorphisms of the unit
kept. -/
theorem exists_loops_multiples_equivalence {x y : (D.obj (1 : ℕ)).Obj}
    (h : IsEquivalentObj (D.obj (1 : ℕ)) x y) :
    ∃ G : hoCat (((D.obj (1 : ℕ)).homSpace x x).homSpace ((D.obj (1 : ℕ)).idHom x)
          ((D.obj (1 : ℕ)).idHom x)) ⥤
        hoCat (((D.obj (1 : ℕ)).homSpace y y).homSpace ((D.obj (1 : ℕ)).idHom y)
          ((D.obj (1 : ℕ)).idHom y)),
      G.IsEquivalence ∧
        ∀ {b : hoCat (closedTwo (D.map (SegalGamma.unitHom (1 : ℕ))))} (φ : b ⟶ b) {g g'}
          (η θ : g ⟶ g'), IsUnitMultiple φ η θ → IsUnitMultiple φ (G.map η) (G.map θ) := by
  obtain ⟨(γ : ((pathGamma D).obj (1 : ℕ)).Obj), h₀, h₁⟩ :=
    FusionFieldTheory.Core.exists_pathUple_obj (hD.2 (1 : ℕ)) h
  replace h₀ : objMap ((pathGamma.ev D 0).app (1 : ℕ)) γ = x := h₀
  replace h₁ : objMap ((pathGamma.ev D 1).app (1 : ℕ)) γ = y := h₁
  have e₀ := objMap_homSpaceMapOfEq_idHom ((pathGamma.ev D 0).app (1 : ℕ)) h₀
  have e₁ := objMap_homSpaceMapOfEq_idHom ((pathGamma.ev D 1).app (1 : ℕ)) h₁
  have i₀ : (hoCat.map (HigherFusion.twoHomMap ((pathGamma.ev D 0).app (1 : ℕ)) h₀ h₀ e₀
      e₀)).IsEquivalence := by
    rw [twoHomMap_idHom_eq_loopMap]; exact isEquivalence_loopMap_ev hD 0 h₀
  have i₁ : (hoCat.map (HigherFusion.twoHomMap ((pathGamma.ev D 1).app (1 : ℕ)) h₁ h₁ e₁
      e₁)).IsEquivalence := by
    rw [twoHomMap_idHom_eq_loopMap]; exact isEquivalence_loopMap_ev hD 1 h₁
  exact ⟨(hoCat.map (HigherFusion.twoHomMap _ h₀ h₀ e₀ e₀)).inv ⋙
      hoCat.map (HigherFusion.twoHomMap _ h₁ h₁ e₁ e₁), inferInstance,
    fun {_} φ {_ _} η θ H => IsUnitMultiple.loopEnds hD h₀ h₁ e₀ e₁ H⟩

/-- **Loops at an object are the endomorphisms of a universal arrow, products kept.** -/
theorem exists_loops_arrowEnd_multiples {T : (D.obj (2 : ℕ)).Obj} {O : (D.obj (0 : ℕ)).Obj}
    (a : ((D.obj (1 : ℕ)).homSpace (foldObj T) (unitObj O)).Obj)
    (hf : IsUniversalArrow (baseTheory D) (baseHom T O a))
    (hd : IsDualizable (isSymmetricMonoidalComplete_baseTheory D hD).1
      ((hoCat.map ((baseTheory D).map (SegalGamma.segalMorphism 2 0))).obj
        (hoCat.mk (baseObj (D.obj (2 : ℕ)) T))).as)
    {x : (D.obj (1 : ℕ)).Obj} (hx : IsEquivalentObj (D.obj (1 : ℕ)) x (secondPart T)) :
    ∃ G : hoCat (((D.obj (1 : ℕ)).homSpace x x).homSpace ((D.obj (1 : ℕ)).idHom x)
          ((D.obj (1 : ℕ)).idHom x)) ⥤
        hoCat (((D.obj (1 : ℕ)).homSpace (foldObj T) (unitObj O)).homSpace a a),
      G.IsEquivalence ∧
        ∀ {b : hoCat (closedTwo (D.map (SegalGamma.unitHom (1 : ℕ))))} (φ : b ⟶ b) {g g'}
          (η θ : g ⟶ g'), IsUnitMultiple φ η θ → IsUnitMultiple φ (G.map η) (G.map θ) := by
  obtain ⟨F, hF, hF'⟩ := exists_loops_multiples_equivalence hD hx
  obtain ⟨G, hG, hG'⟩ := exists_whisker_equivalence a hD hf hd
  exact ⟨F ⋙ G, inferInstance, fun {_} φ {_ _} η θ H => hG' φ (F.map η) (F.map θ) (hF' φ η θ H)⟩

end HigherFusion

end
