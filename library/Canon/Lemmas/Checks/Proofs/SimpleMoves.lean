/-
Simple `C_k`-moves and Vassiliev equivalence of knots in the 3-sphere.
-/
import Canon.Clasper.GoussarovHabiro.Proofs

/-!
# Simple moves generate `C_k`-equivalence, for knots in the 3-sphere

A simple `C_k`-move is surgery on a strict tree clasper whose disk-leaves cross the link once.  For
knots in the 3-sphere the theorem of Goussarov and Habiro shows that these moves lose nothing:
simple `C_{k+1}`-equivalence, `C_{k+1}`-equivalence and `V_k`-equivalence are one relation, and two
knots that it relates are joined by a chain of simple moves in one direction.

## Main statements

* `Checks.SimpleMoves.simpleCEquivalent_iff_vEquivalent`,
  `Checks.SimpleMoves.cEquivalent_iff_simpleCEquivalent`: the three relations agree.
* `Checks.SimpleMoves.reflTransGen_of_isCMove`: a `C_{k+1}`-move is a chain of simple ones.
-/

open Metric Clasper
open scoped Manifold ContDiff

namespace Checks.SimpleMoves

variable {P : Fin 0 × Bool → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {γ γ' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) P 1} {k : ℕ}

/-- Simple `C_k`-equivalent links are `C_k`-equivalent. -/
theorem cEquivalent_of_simple (h : γ.SimpleCEquivalent (Manifold.sphereOrientation 3) k γ') :
    γ.CEquivalent (Manifold.sphereOrientation 3) k γ' :=
  Relation.EqvGen.mono (fun _ _ h => h.imp
    (fun ⟨T, γ₁, ht, hs, _, hd, h⟩ => ⟨T, γ₁, ht, hs, hd, h⟩) id) _ _ h

/-- `C_{k+1}`-equivalent knots of the 3-sphere are `V_k`-equivalent. -/
theorem vEquivalent_of_cEquivalent
    (h : γ.CEquivalent (Manifold.sphereOrientation 3) (k + 1) γ') :
    γ.VEquivalent (Manifold.sphereOrientation 3) k γ' :=
  Link.CEquivalent.vEquivalent_proved (I := 𝓡 3)
    { orientation := Manifold.sphereOrientation 3
      finrank_eq_three := finrank_euclideanSpace_fin
      t2Space := inferInstance
      secondCountableTopology := inferInstance } k h

/-- A `C_{k+1}`-move between knots of the 3-sphere is achieved by simple `C_{k+1}`-moves and ambient
isotopies, one after the other. -/
theorem reflTransGen_of_isCMove (h : γ.IsCMove (Manifold.sphereOrientation 3) (k + 1) γ') :
    Relation.ReflTransGen (fun γ₁ γ₂ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) P 1 =>
      γ₁.IsSimpleCMove (Manifold.sphereOrientation 3) (k + 1) γ₂ ∨ γ₁.Equivalent γ₂) γ γ' :=
  ((Link.vEquivalent_tfae_proved k γ γ').out 0 2).1
    (vEquivalent_of_cEquivalent (.rel _ _ (Or.inl h)))

/-- Two knots of the 3-sphere are equivalent under simple `C_{k+1}`-moves exactly when they are
`V_k`-equivalent. -/
theorem simpleCEquivalent_iff_vEquivalent :
    γ.SimpleCEquivalent (Manifold.sphereOrientation 3) (k + 1) γ' ↔
      γ.VEquivalent (Manifold.sphereOrientation 3) k γ' :=
  ⟨fun h => vEquivalent_of_cEquivalent (cEquivalent_of_simple h), fun h =>
    Relation.EqvGen.reflTransGen_le_eqvGen _ _ _
      (((Link.vEquivalent_tfae_proved k γ γ').out 0 2).1 h)⟩

/-- For knots of the 3-sphere the simple moves generate the same relation as all moves of that
degree. -/
theorem cEquivalent_iff_simpleCEquivalent :
    γ.CEquivalent (Manifold.sphereOrientation 3) (k + 1) γ' ↔
      γ.SimpleCEquivalent (Manifold.sphereOrientation 3) (k + 1) γ' :=
  ⟨fun h => simpleCEquivalent_iff_vEquivalent.2 (vEquivalent_of_cEquivalent h),
    cEquivalent_of_simple⟩

end Checks.SimpleMoves
