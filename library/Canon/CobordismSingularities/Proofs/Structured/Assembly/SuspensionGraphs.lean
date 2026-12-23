import Canon.CobordismSingularities.Collar.Proofs.Front
import Canon.CobordismSingularities.Structured.Proofs.Looping.PointDatum
import Canon.CobordismSingularities.Structured.Proofs.Looping.SuspensionProduct

/-!
# The graphs of the suspended bordisms in the directions of the tower

A simplex of the iterated suspension of the bordisms of the end of the half-interval is a morphism
to the cell of the looped directions and a bordism in the other directions.  The map of the tower
puts the bordism at the time `1/2` of the looped directions, cut to the box, with the intervals
`[0, 1/4] ≤ [3/4, 1]` selected along the morphism there.

## Main results

* `CobordismSingularities.Looping.sourceTower_graphs`: the graphs.
* `CobordismSingularities.Looping.sourceTower_intervals`: the intervals.
-/

open CategoryTheory Simplicial Opposite Bundle HigherCat HigherBord CobordismLow
  CobordismLow.Local
open CobordismSingularities.Collar (frontGraph)
open CobordismSingularities.Test (unlabel)

noncomputable section

namespace CobordismSingularities.Looping

variable {m : ℕ}

/-- The bordism of a simplex of the product with the cell of the tower. -/
abbrev towerValue {i : ℕ} {X : Index (m + 1 + i)} {L : SimplexCategoryᵒᵖ}
    (p : (((iterSusp i).obj (Functor.uncurry.obj (halfEndDatum m).bord)).obj X).obj L) :
    ((Functor.uncurry.obj (halfEndDatum m).bord).obj
      ((restrictIndex (shiftPlace (m + 1) i)).obj X)).obj L :=
  (((iterSuspProductIso (Functor.uncurry.obj (halfEndDatum m).bord) i).hom.app X).app L p).1.2

/-- The morphism of a simplex of the product with the cell of the tower. -/
abbrev towerMorphism {i : ℕ} {X : Index (m + 1 + i)} {L : SimplexCategoryᵒᵖ}
    (p : (((iterSusp i).obj (Functor.uncurry.obj (halfEndDatum m).bord)).obj X).obj L) :
    X.2.unop ⟶ towerIndex (morphismIndex (m + 1) 0) i :=
  (((iterSuspProductIso (Functor.uncurry.obj (halfEndDatum m).bord) i).hom.app X).app L p).1.1

/-- **The intervals**: those of the bordism in the last directions, and in the new ones
`[0, 1/4] ≤ [3/4, 1]` selected along the morphism. -/
theorem sourceTower_intervals (i : ℕ) (X : Index (m + 1 + i)) (L : SimplexCategoryᵒᵖ)
    (p : (((iterSusp i).obj (Functor.uncurry.obj (halfEndDatum m).bord)).obj X).obj L) :
    (∀ j, (((sourceTower m i).app X).app L p).1.1.1.1 (shiftPlace (m + 1) i j) =
        (towerValue p).1.1 j) ∧
      ∀ e : Fin (m + 1 + i), (e : ℕ) < i → ∀ x s,
        ((((sourceTower m i).app X).app L p).1.1.1.1 e).a x s =
            (if ((towerMorphism p e).toOrderHom x : ℕ) = 0 then 0 else 3 / 4) ∧
          ((((sourceTower m i).app X).app L p).1.1.1.1 e).b x s =
            (if ((towerMorphism p e).toOrderHom x : ℕ) = 0 then 1 / 4 else 1) := by
  induction i with
  | zero => exact ⟨fun _ => rfl, fun e he => absurd he (Nat.not_lt_zero _)⟩
  | succ i ih =>
    let p₀ : HeadPair ((iterSusp i).obj (Functor.uncurry.obj (halfEndDatum m).bord)) X L := p
    obtain ⟨h₁, h₂⟩ := ih ((tailIndex (m + 1 + i)).obj X) p₀.1.2
    refine ⟨fun j => ?_, fun e he x s => ?_⟩
    · exact (headIntervals_succ (k := fun t => (X.2.unop t).len) p₀.1.1.toOrderHom _
        (shiftPlace (m + 1) i j)).trans (h₁ j)
    · induction e using Fin.cases with
      | zero => exact ⟨rfl, rfl⟩
      | succ e => exact h₂ e (by simpa using he) x s

/-- **The graphs**: the bordism at the time `1/2` of the new directions, cut to the box. -/
theorem sourceTower_graphs (i : ℕ) (X : Index (m + 1 + i)) (L : SimplexCategoryᵒᵖ)
    (p : (((iterSusp i).obj (Functor.uncurry.obj (halfEndDatum m).bord)).obj X).obj L) (β) :
    (((sourceTower m i).app X).app L p).1.1.1.2 β =
      frontGraph (Nat.add_comm i (m + 1)) '' (unlabel '' (towerValue p).1.2 0 β) ∩
        {z | z.1.1.2 ∈ boxFamily (((sourceTower m i).app X).app L p).1.1.1.1} := by
  induction i with
  | zero =>
    rw [Collar.frontGraph_zero, Set.image_id]
    exact (Set.inter_eq_left.2 fun z hz =>
      StableBdryTuple.subset_box (((sourceTower m 0).app X).app L p).1.1 β hz).symm
  | succ i ih =>
    let p₀ : HeadPair ((iterSusp i).obj (Functor.uncurry.obj (halfEndDatum m).bord)) X L := p
    let I := (((sourceTower m i).app _).app L p₀.1.2).1.1.1.1
    let φ : Fin ((X.2.unop 0).len + 1) →o Fin 2 := p₀.1.1.toOrderHom
    refine ((congrArg (headGraph (k := fun t => (X.2.unop t).len) φ I)
      (ih ((tailIndex (m + 1 + i)).obj X) p₀.1.2 β)).trans ?_ :)
    rw [Collar.frontGraph_succ (Nat.add_comm i (m + 1)), Set.image_comp]
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨w, ⟨hw, -⟩, rfl⟩, hb⟩
      exact ⟨⟨w, hw, rfl⟩, hb⟩
    · rintro _ ⟨⟨w, hw, rfl⟩, hb⟩
      refine ⟨⟨w, ⟨hw, ?_⟩, rfl⟩, hb⟩
      have := tail_mem_boxFamily (k := fun t => (X.2.unop t).len) (φ := φ) (I := I) hb
      exact this

end CobordismSingularities.Looping
