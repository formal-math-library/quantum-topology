import Canon.CobordismGeneral.Assembly.Proofs.FieldModel
import Canon.CobordismGeneral.Assembly.Proofs.Steps
import Canon.CobordismGeneral.Generation.Proofs.Classes.Basic
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CapPoints

/-!
# The composition of the proof in one dimension

In dimension `n + 1`: the bordisms with a framed function as last time are generated from those
without critical points by a cap and, for each index, a family of cancelling pairs of one
configuration; maps extend along the configuration over chosen components of its old data; on the
first family these are the chosen caps, every map is forced into them on each family; evaluation
at the point is known on the pairs of a map out of the bordisms without critical points and a
chosen cap.  Then evaluation at the point is a weak equivalence on the maps out of the framed
functions.

## Main results

* `CobordismGeneral.Assembly.isWeakEquivalence_precomp_of_generators`: evaluation on the framed
  functions from the attachments and the values on them.
* `CobordismGeneral.Assembly.framesIso_two`, `CobordismGeneral.Assembly.framesPoint_two`: in
  dimension two the bordisms with a frame as field and their point are those of the proof there.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat HigherBord
  HomotopicalAlgebra CobordismLow CobordismLow.Local
open Canon (mapSpace componentsSubcomplex)
open CobordismGeneral.Generation (filtration monotone_filtration framedSub)

namespace CobordismGeneral.Assembly

/-- In dimension two the framed bordisms as bordisms with a frame are those of dimension two. -/
theorem framesIso_two : framesIso 2 = CobordismLow.Slices.framesIso :=
  rfl

/-- In dimension two the point with its frame is that of dimension two. -/
theorem framesPoint_two : framesPoint 2 = CobordismLow.DimensionTwo.Framed.framesPoint :=
  rfl

variable {n : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)}
  {O B O₀ L₀ B₀ : Diagram (n + 1)} {v : O ⟶ (filtration n 0).toDiagram} {i : O ⟶ B}
  {cap : B ⟶ (filtration n 1).toDiagram} {l : O₀ ⟶ L₀} {b : L₀ ⟶ B₀}
  {S : ℕ → SSet.{0}} {w : ∀ k, O₀ ⋙ tensorRight (S k) ⟶ (filtration n (k + 1)).toDiagram}

/-- **Evaluation on the framed functions from the generators.** Let the minima be a cap attached
to the bordisms without critical points and the step above index `k` attach the family `w k` of
one configuration, for `k` at most `n`; let maps extend along the configuration over `T₀`, the
first family see the chosen caps and every map be forced into `T₀` on each family. If evaluation
at `x` is a weak equivalence on the pairs of a map without critical points and a chosen cap, it is
one on the maps out of the bordisms with a framed function as last time. -/
theorem isWeakEquivalence_precomp_of_generators (hC : IsTarget C) [Mono i] [Mono b]
    (hcap : ∃ (P : Diagram (n + 1)) (a : (filtration n 0).toDiagram ⟶ P) (c : B ⟶ P)
      (e : P ⟶ (filtration n 1).toDiagram), IsPushout v i a c ∧ IsLocal e ∧
        a ≫ e = Sub.homOfLE (monotone_filtration (Nat.zero_le 1)) ∧ c ≫ e = cap)
    (hpairs : ∀ k ≤ n, IsPairAttached (w k) (Functor.whiskerRight l (tensorRight (S k)))
      (Functor.whiskerRight b (tensorRight (S k)))
      (Sub.homOfLE (monotone_filtration (k + 1).le_succ)))
    (U : Set (SSet.π₀ (mapSpace B (model C)))) {T₀ : Set (SSet.π₀ (mapSpace O₀ (model C)))}
    {x : ((filtration n 0).toDiagram.obj (objectIndex (n + 1))) _⦋0⦌}
    (hbase : Canon.IsWeakEquivalence
      ((componentsSubcomplex (pullback (mapSpace.precomp v (model C))
        (mapSpace.precomp i (model C))) (SSet.mapπ₀ (pullback.snd _ _) ⁻¹' U)).ι ≫
        pullback.fst _ _ ≫ mapSpace.precomp (Slices.elementMap x) (model C)))
    (hext : ExtendsOver C (classesOver l T₀) b)
    (hclasses : classesOver (w 0) (pointClasses T₀ (S 0)) = classesOver cap U)
    (hforced : ∀ y : (mapSpace (filtration n 2).toDiagram (model C)) _⦋0⦌,
      SSet.π₀.mk y ∈ classesOver (w 0 ≫ Sub.homOfLE (monotone_filtration (Nat.le_succ 1)))
        (pointClasses T₀ (S 0)))
    (hexchange : ∀ k, 1 ≤ k → k ≤ n →
      ∀ y : (mapSpace (filtration n (k + 1)).toDiagram (model C)) _⦋0⦌,
        SSet.π₀.mk y ∈ classesOver (w k) (pointClasses T₀ (S k))) :
    IsWeakEquivalence (coherentNat.evalAt (F := (framedSub n).toDiagram)
      (G := Functor.uncurry.obj C) (objectIndex (n + 1))
      (((Sub.homOfLE (monotone_filtration (Nat.zero_le (n + 2)))).app _).app (op ⦋0⦌) x)) := by
  refine isWeakEquivalence_evalAt_of_filtration hC monotone_filtration (Nat.le_add_left 2 n) hcap
    U x hbase ?_ (fun y ↦ ?_) fun k hk hkn ↦ ?_
  · have := mono_whiskerRight b (S 0)
    exact (hpairs 0 (Nat.zero_le n)).extendsOver_family hC hext hclasses.ge
      (inc := Sub.homOfLE (monotone_filtration (Nat.le_succ 1)))
  · rw [classesOver_comp, ← hclasses, ← classesOver_comp]
    exact hforced y
  · obtain ⟨k, rfl⟩ : ∃ p, k = p + 1 := ⟨k - 1, by omega⟩
    exact isWeakEquivalence_precomp_of_pairs hC (hpairs k (by omega)) hext
      (hexchange k (by omega) (by omega))

end CobordismGeneral.Assembly
