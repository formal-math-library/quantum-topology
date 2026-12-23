import Canon.CobordismGeneral.Assembly.Proofs.Steps
import Canon.CobordismProgram.DomainWall.Proofs.Assembly

/-!
# Evaluation at the crossing from a cap and families of pairs

Let a filtration by the index of the critical points on the wall start by a cap and go on by
families of one configuration of pairs.  If maps extend along the configuration over chosen
components of its old data, the first family sees the chosen caps and every map is forced into
these components on each family, evaluation at the crossing is a weak equivalence as soon as it is
one on the pairs of a map without critical points on the wall and a chosen cap.

## Main results

* `CobordismProgram.Wall.isWeakEquivalence_evalCrossing_of_generators`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat CobordismLow
  CobordismLow.Local
open Canon (mapSpace componentsSubcomplex)
open CobordismProgram.Excision (sideSub)

noncomputable section

namespace CobordismProgram.Wall

variable {n : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)}
  {D : Local.Diagram (n + 1)} {F : ℕ → Sub D}

/-- **Evaluation at the crossing from the generators.** Let the top of the filtration map to the
bordisms with a wall with a right inverse up to local maps, let a cap attach the first step and
the family `w k` of one configuration the step above index `k`, for `k` less than `n`; let maps
extend along the configuration over `T₀`, the first family see the chosen caps and every map be
forced into `T₀` on each family. If evaluation at the crossing is a weak equivalence on the pairs
of a map out of the bottom and a chosen cap, it is one on the field theories with a wall. -/
theorem isWeakEquivalence_evalCrossing_of_generators (hn : 1 ≤ n)
    (hC : IsSymmetricMonoidalComplete C) (hF : Monotone F)
    (φ : (F (n + 1)).toDiagram ⟶ (sideSub (wallSide n)).toDiagram)
    {Y : Local.Diagram (n + 1)} (ψ : Y ⟶ (F (n + 1)).toDiagram) (hlocal : IsLocal (ψ ≫ φ))
    (x : ((F 0).toDiagram.obj (crossingIndex n)) _⦋0⦌) (y : (Y.obj (crossingIndex n)) _⦋0⦌)
    (hx : SSet.π₀.mk ((ψ.app (crossingIndex n)).app (op ⦋0⦌) y) =
      SSet.π₀.mk (((Sub.homOfLE (hF (Nat.zero_le (n + 1)))).app (crossingIndex n)).app (op ⦋0⦌) x))
    (hy : SSet.π₀.mk (((ψ ≫ φ).app (crossingIndex n)).app (op ⦋0⦌) y) =
      SSet.π₀.mk (sideCrossing n))
    {O B O₀ L₀ B₀ : Local.Diagram (n + 1)} {v : O ⟶ (F 0).toDiagram} {i : O ⟶ B} [Mono i]
    {cap : B ⟶ (F 1).toDiagram}
    (hcap : ∃ (P : Local.Diagram (n + 1)) (a : (F 0).toDiagram ⟶ P) (c : B ⟶ P)
      (e : P ⟶ (F 1).toDiagram), IsPushout v i a c ∧ IsLocal e ∧
        a ≫ e = Sub.homOfLE (hF (Nat.zero_le 1)) ∧ c ≫ e = cap)
    {l : O₀ ⟶ L₀} {b : L₀ ⟶ B₀} [Mono b] {S : ℕ → SSet.{0}}
    {w : ∀ k, O₀ ⋙ tensorRight (S k) ⟶ (F (k + 1)).toDiagram}
    (hpairs : ∀ k < n, IsPairAttached (w k) (Functor.whiskerRight l (tensorRight (S k)))
      (Functor.whiskerRight b (tensorRight (S k))) (Sub.homOfLE (hF (k + 1).le_succ)))
    (U : Set (SSet.π₀ (mapSpace B (model C)))) {T₀ : Set (SSet.π₀ (mapSpace O₀ (model C)))}
    (hbase : Canon.IsWeakEquivalence
      ((componentsSubcomplex (pullback (mapSpace.precomp v (model C))
        (mapSpace.precomp i (model C))) (SSet.mapπ₀ (pullback.snd _ _) ⁻¹' U)).ι ≫
        pullback.fst _ _ ≫ mapSpace.precomp (Slices.elementMap x) (model C)))
    (hext : ExtendsOver C (classesOver l T₀) b)
    (hclasses : classesOver (w 0) (pointClasses T₀ (S 0)) = classesOver cap U)
    (hforced : ∀ z : (mapSpace (F 2).toDiagram (model C)) _⦋0⦌,
      SSet.π₀.mk z ∈ classesOver (w 0 ≫ Sub.homOfLE (hF (Nat.le_succ 1)))
        (pointClasses T₀ (S 0)))
    (hexchange : ∀ k, 1 ≤ k → k < n → ∀ z : (mapSpace (F (k + 1)).toDiagram (model C)) _⦋0⦌,
      SSet.π₀.mk z ∈ classesOver (w k) (pointClasses T₀ (S k))) :
    IsWeakEquivalence (PBordFrWallGamma.evalCrossing n C) := by
  have hT := isTarget_of_isSymmetricMonoidalComplete hC
  refine isWeakEquivalence_evalCrossing_of_filtration hn hC hF φ ψ hlocal x y hx hy hcap U hbase
    ?_ (fun z ↦ ?_) fun k hk hkn ↦ ?_
  · have := mono_whiskerRight b (S 0)
    exact (hpairs 0 hn).extendsOver_family hT hext hclasses.ge
      (inc := Sub.homOfLE (hF (Nat.le_succ 1)))
  · rw [classesOver_comp, ← hclasses, ← classesOver_comp]
    exact hforced z
  · obtain ⟨k, rfl⟩ : ∃ p, k = p + 1 := ⟨k - 1, by omega⟩
    exact CobordismGeneral.Assembly.isWeakEquivalence_precomp_of_pairs hT (hpairs k (by omega))
      hext (hexchange k (by omega) (by omega))

end CobordismProgram.Wall
