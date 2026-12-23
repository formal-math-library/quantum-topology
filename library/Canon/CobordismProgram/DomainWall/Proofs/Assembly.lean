import Canon.CobordismGeneral.Assembly.Proofs.Steps
import Canon.CobordismProgram.DomainWall.Proofs.Transfer

/-!
# Evaluation at the crossing from a filtration

A filtration indexed by the critical points of the last time on the wall, with a map from its
top to the continuous families with the side condition of the wall that has a right inverse up
to local maps: its bottom has a regular wall, the first step attaches a cap, every later one a
family of pairs.  If evaluation at the crossing is a weak equivalence on the pairs of a map out
of the bottom and a chosen cap, it is one on the field theories with a domain wall.

## Main results

* `CobordismProgram.Wall.isWeakEquivalence_evalCrossing_of_filtration`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat CobordismLow
  CobordismLow.Local
open Canon (mapSpace componentsSubcomplex)
open CobordismProgram.Excision (sideSub)

noncomputable section

namespace CobordismProgram.Wall

variable {n : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)}
  {D : Local.Diagram (n + 1)} {F : ℕ → Sub D}

/-- **Evaluation at the crossing from a filtration of length `n + 1`.** The hypotheses are the
locality of the comparison of the top with the bordisms with a wall, the cap, the description of
the pairs of a map out of the bottom and a chosen cap, the values on the first family and the
steps of higher index. -/
theorem isWeakEquivalence_evalCrossing_of_filtration (hn : 1 ≤ n)
    (hC : IsSymmetricMonoidalComplete C) (hF : Monotone F)
    (φ : (F (n + 1)).toDiagram ⟶ (sideSub (wallSide n)).toDiagram)
    {Y : Local.Diagram (n + 1)} (ψ : Y ⟶ (F (n + 1)).toDiagram) (hlocal : IsLocal (ψ ≫ φ))
    (x : ((F 0).toDiagram.obj (crossingIndex n)) _⦋0⦌) (y : (Y.obj (crossingIndex n)) _⦋0⦌)
    (hx : SSet.π₀.mk ((ψ.app (crossingIndex n)).app (op ⦋0⦌) y) =
      SSet.π₀.mk (((Sub.homOfLE (hF (Nat.zero_le (n + 1)))).app (crossingIndex n)).app (op ⦋0⦌) x))
    (hy : SSet.π₀.mk (((ψ ≫ φ).app (crossingIndex n)).app (op ⦋0⦌) y) =
      SSet.π₀.mk (sideCrossing n))
    {O B : Local.Diagram (n + 1)} {v : O ⟶ (F 0).toDiagram} {i : O ⟶ B} [Mono i]
    {cap : B ⟶ (F 1).toDiagram}
    (hattach : ∃ (P : Local.Diagram (n + 1)) (a : (F 0).toDiagram ⟶ P) (c : B ⟶ P)
      (e : P ⟶ (F 1).toDiagram), IsPushout v i a c ∧ IsLocal e ∧
        a ≫ e = Sub.homOfLE (hF (Nat.zero_le 1)) ∧ c ≫ e = cap)
    (U : Set (SSet.π₀ (mapSpace B (model C))))
    (hbase : Canon.IsWeakEquivalence
      ((componentsSubcomplex (pullback (mapSpace.precomp v (model C))
        (mapSpace.precomp i (model C))) (SSet.mapπ₀ (pullback.snd _ _) ⁻¹' U)).ι ≫
        pullback.fst _ _ ≫ mapSpace.precomp (Slices.elementMap x) (model C)))
    (hone : ExtendsOver C (classesOver cap U) (Sub.homOfLE (hF (Nat.le_succ 1))))
    (hforced : ∀ y : (mapSpace (F 2).toDiagram (model C)) _⦋0⦌,
      SSet.π₀.mk y ∈ classesOver (cap ≫ Sub.homOfLE (hF (Nat.le_succ 1))) U)
    (hstep : ∀ k, 2 ≤ k → k ≤ n →
      Canon.IsWeakEquivalence (mapSpace.precomp (Sub.homOfLE (hF k.le_succ)) (model C))) :
    IsWeakEquivalence (PBordFrWallGamma.evalCrossing n C) := by
  refine isWeakEquivalence_evalCrossing_of_isLocal_comp n hC hlocal y hy
    (IsWeakEquivalence.of_homotopyClass_eq ?_
      (DimensionOne.evalAt_eq_of_π₀_mk_eq (crossingIndex n) hx).symm)
  exact CobordismGeneral.Assembly.isWeakEquivalence_evalAt_of_filtration
    (isTarget_of_isSymmetricMonoidalComplete hC) hF (Nat.succ_le_succ hn) hattach U x hbase hone
    hforced fun k hk hkn ↦ hstep k hk (Nat.lt_succ_iff.1 hkn)

end CobordismProgram.Wall
