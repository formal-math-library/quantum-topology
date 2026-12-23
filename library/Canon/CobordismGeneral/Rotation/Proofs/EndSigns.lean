import Canon.CobordismGeneral.Rotation.Proofs.BandSigns
import Canon.Lemmas.CobordismGeneral.Rotation.KinkArcs
import Canon.Lemmas.CobordismGeneral.Rotation.Straighten

/-!
# The signs of the kink and of its two ends

The strands at the two ends of the kink are straight, and between its outer intervals the kink is
isotopic to a straight arc with these ends.  So all three have the sums of the numbers of their
straight ends as signs.

## Main definitions

* `CobordismGeneral.Rotation.lowBox n`, `highBox n`: the boxes at the two ends.

## Main results

* `CobordismGeneral.Rotation.cellSign_lowerHalf_low`, `cellSign_upperHalf_high`: the strands.
* `CobordismGeneral.Rotation.cellSign_kink_outer`: the whole kink.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat

noncomputable section

namespace CobordismGeneral.Rotation

variable {n : ℕ}

/-- The box at the lower end of the kink. -/
abbrev lowBox (n : ℕ) : VertexBox n (op (zeroIndex (n + 2))) :=
  fun d => (lowerIntervals n 0 d).reindex (endFace n 0 d)

/-- The box at the upper end of the kink. -/
abbrev highBox (n : ℕ) : VertexBox n (op (zeroIndex (n + 2))) :=
  fun d => (upperIntervals n 0 d).reindex (endFace n 1 d)

/-- The lowest strand is the straight arc over the intervals of the lower half. -/
theorem tuple_lowArc_eq_straightCell (n : ℕ) :
    ArcFamily.tuple (fun _ : Fin 1 => lowArc n 0) (ArcFamily.areDisjoint_of_subsingleton _) =
      straightCell (K := arrowLevel n) (fun _ : Fin 1 => lowStraight)
        fun _ => lowerIntervals n 0 :=
  (ArcFamily.tuple_congr _ (ArcFamily.areDisjoint_of_subsingleton _) fun _ =>
    lowArc_graph_eq_straight n 0).trans
      (tuple_straightFamily_congr (l := 0) _
        (funext fun d => (mixIntervals_zero fun _ => lowerIntervals n 0 d).symm) _ _)

/-- The highest strand is the straight arc over the intervals of the upper half. -/
theorem tuple_highArc_eq_straightCell (n : ℕ) :
    ArcFamily.tuple (fun _ : Fin 1 => highArc n 0) (ArcFamily.areDisjoint_of_subsingleton _) =
      straightCell (K := arrowLevel n) (fun _ : Fin 1 => highStraight)
        fun _ => upperIntervals n 0 :=
  (ArcFamily.tuple_congr _ (ArcFamily.areDisjoint_of_subsingleton _) fun _ =>
    highArc_graph_eq_straight n 0).trans
      (tuple_straightFamily_congr (l := 0) _
        (funext fun d => (mixIntervals_zero fun _ => upperIntervals n 0 d).symm) _ _)

/-- A member of a pair of arcs is that arc. -/
theorem tuple_segalMorphism {k : Fin (n + 2) → ℕ} {r : ℕ} {I : ∀ i, IntSimplex (k i) 0}
    (A : Fin 2 → ArcFamily I r) (h : ArcFamily.AreDisjoint A) (β : Fin 2) :
    (ArcFamily.tuple A h).gamma (SegalGamma.segalMorphism 2 β).hom.toFun =
      ArcFamily.tuple (fun _ : Fin 1 => A β) (ArcFamily.areDisjoint_of_subsingleton _) :=
  ArcFamily.gamma_tuple _ _ _ fun j => by
    obtain rfl := Fin.fin_one_eq_zero j
    ext z
    fin_cases β <;> simp [SegalGamma.segalMorphism, Fin.exists_fin_two]

variable (R : SignReading (PBordFrGamma (n + 2) (n + 2)))

/-- The sign of the lowest strand. -/
theorem cellSign_lowerHalf_low (w : FoldWeight 0) :
    R.cellSign (sourceHom n) (targetHom n)
      ((((PBordFrGamma (n + 2) (n + 2)).map (SegalGamma.segalMorphism 2 0)).app (arrowLevel n)).app
        (op ⦋0⦌) (lowerHalf n w :
          (((PBordFrGamma (n + 2) (n + 2)).obj (2 : ℕ)).obj (arrowLevel n)) _⦋0⦌))
      0 = straightSign R lowStraight (lowBox n) + straightSign R lowStraight (bandBox n) := by
  have h : (((PBordFrGamma (n + 2) (n + 2)).map (SegalGamma.segalMorphism 2 0)).app
      (arrowLevel n)).app _
        (lowerHalf n w :
          (((PBordFrGamma (n + 2) (n + 2)).obj (2 : ℕ)).obj (arrowLevel n)) _⦋0⦌) =
      straightCell (K := arrowLevel n) (fun _ : Fin 1 => lowStraight)
        fun _ => lowerIntervals n 0 :=
    (tuple_segalMorphism _ _ 0).trans (tuple_lowArc_eq_straightCell n)
  rw [h]
  exact (cellSign_straightArrow R lowStraight (lowerIntervals n 0)).trans
    (congrArg (fun J => straightSign R lowStraight (lowBox n) + straightSign R lowStraight J)
      (lowerIntervals_end n 0))

/-- The sign of the highest strand. -/
theorem cellSign_upperHalf_high (w : FoldWeight 0) :
    R.cellSign (sourceHom n) (targetHom n)
      ((((PBordFrGamma (n + 2) (n + 2)).map (SegalGamma.segalMorphism 2 1)).app (arrowLevel n)).app
        (op ⦋0⦌) (upperHalf n w :
          (((PBordFrGamma (n + 2) (n + 2)).obj (2 : ℕ)).obj (arrowLevel n)) _⦋0⦌))
      0 = straightSign R highStraight (bandBox n) + straightSign R highStraight (highBox n) := by
  have h : (((PBordFrGamma (n + 2) (n + 2)).map (SegalGamma.segalMorphism 2 1)).app
      (arrowLevel n)).app _
        (upperHalf n w :
          (((PBordFrGamma (n + 2) (n + 2)).obj (2 : ℕ)).obj (arrowLevel n)) _⦋0⦌) =
      straightCell (K := arrowLevel n) (fun _ : Fin 1 => highStraight)
        fun _ => upperIntervals n 0 :=
    (tuple_segalMorphism _ _ 1).trans (tuple_highArc_eq_straightCell n)
  rw [h]
  exact cellSign_straightArrow R highStraight (upperIntervals n 0)

/-- The lower end of the outer intervals is that of the lower half. -/
theorem circleIntervals_endFace_zero (n : ℕ) :
    (fun d => (circleIntervals n d).reindex (endFace n 0 d)) = lowBox n := by
  rw [← cutIntervals_outerFace n]
  funext d
  refine Fin.cases ?_ (fun e => ?_) d <;> refine IntSimplex.ext ?_ ?_ <;> funext j s <;> rfl

/-- The upper end of the outer intervals is that of the upper half. -/
theorem circleIntervals_endFace_one (n : ℕ) :
    (fun d => (circleIntervals n d).reindex (endFace n 1 d)) = highBox n := by
  rw [← cutIntervals_outerFace n]
  funext d
  refine Fin.cases ?_ (fun e => ?_) d <;> refine IntSimplex.ext ?_ ?_ <;> funext j s <;> rfl

/-- Between the outer intervals the isotopy starts at the kink. -/
theorem straightenTuple_spatial_zero (n : ℕ) :
    (straightenTuple n).spatial (Fin.succAbove (1 : Fin 2)) =
      (kink n 0).reindex (pairFace n 1) := by
  have key : ∀ {I : ∀ i, IntSimplex (circleLevel n i) 0} (_ : I = circleIntervals n)
      (A : ArcFamily I 2) (hA : ArcFamily.AreDisjoint fun _ : Fin 1 => A),
      A.window = Set.univ → (∀ a s, A.pos (a, (s : ExtSimplex 0).1) = arcPos 0 a) →
      (∀ a s, A.height (a, (s : ExtSimplex 0).1) = kinkHeight a) →
      (∀ a s, A.angle (a, s) = kinkAngle a) →
      (straightenTuple n).spatial (Fin.succAbove (1 : Fin 2)) =
        ArcFamily.tuple (fun _ : Fin 1 => A) hA := by
    rintro I rfl A hA hw hp hh hθ
    exact straightenTuple_start A hw hp hh hθ
  refine Eq.trans ?_ (ArcFamily.reindex_tuple _ (pairFace n 1)).symm
  refine (key ((pairFace_one n).symm ▸ cutIntervals_outerFace n)
    ((kinkArc n 0).reindex (pairFace n 1)) (ArcFamily.areDisjoint_of_subsingleton _) rfl
    (fun a s => ?_) (fun a s => rfl) fun a s => ?_).trans
      (ArcFamily.tuple_congr _ _ fun j => by rw [Fin.fin_one_eq_zero j]; rfl)
  · rfl
  · simp [ArcFamily.reindex, kinkArc, foldPiece, foldAngle, arcAngle, FoldWeight.zero,
      FoldWeight.const]

/-- The sign of the kink between its outer intervals. -/
theorem cellSign_kink_outer :
    R.cellSign (sourceHom n) (targetHom n)
      ((((PBordFrGamma (n + 2) (n + 2)).obj (1 : ℕ)).map (outerHom n)).app (op ⦋0⦌)
        (kink n 0 :
          (((PBordFrGamma (n + 2) (n + 2)).obj (1 : ℕ)).obj (pairLevel n)) _⦋0⦌)) 0 =
      straightSign R lowStraight (lowBox n) + straightSign R highStraight (highBox n) := by
  have hang : ∀ a, arcAngle 0 a = kinkAngle a := fun a => by simp [arcAngle]
  let e : (((PBordFrGamma (n + 2) (n + 2)).obj (1 : ℕ)).obj (arrowLevel n)) _⦋1⦌ :=
    straightenTuple n
  have h₁ : (((PBordFrGamma (n + 2) (n + 2)).obj (1 : ℕ)).obj (arrowLevel n)).δ 1 e =
      (((PBordFrGamma (n + 2) (n + 2)).obj (1 : ℕ)).map (outerHom n)).app (op ⦋0⦌)
        (kink n 0 : (((PBordFrGamma (n + 2) (n + 2)).obj (1 : ℕ)).obj (pairLevel n)) _⦋0⦌) :=
    straightenTuple_spatial_zero n
  have h₀ : (((PBordFrGamma (n + 2) (n + 2)).obj (1 : ℕ)).obj (arrowLevel n)).δ 0 e =
      straightCell (K := arrowLevel n) (fun _ : Fin 1 => straightStrand)
        fun _ => circleIntervals n :=
    straightenTuple_end n
  have hs : (((PBordFrGamma (n + 2) (n + 2)).obj (1 : ℕ)).map (sourceHom n)).app _ e =
      straightCell (K := objectLevel n) ![lowStraight, straightStrand] ![lowBox n, lowBox n] := by
    refine (straightenTuple_low n lowStraight (fun _ => rfl) hang fun _ => rfl).trans ?_
    rw [circleIntervals_endFace_zero]
    exact congrArg (straightTuple _) (funext fun j => by fin_cases j <;> rfl)
  have ht : (((PBordFrGamma (n + 2) (n + 2)).obj (1 : ℕ)).map (targetHom n)).app _ e =
      straightCell (K := objectLevel n) ![highStraight, straightStrand]
        ![highBox n, highBox n] := by
    refine (straightenTuple_high n highStraight (fun _ => rfl) hang fun _ => rfl).trans ?_
    rw [circleIntervals_endFace_one]
    exact congrArg (straightTuple _) (funext fun j => by fin_cases j <;> rfl)
  have h := congrFun (R.cellSign_edge (sourceHom n) (targetHom n) e) 0
  have hlast : R.cellSign (sourceHom n) (targetHom n) (straightCell (K := arrowLevel n)
      (fun _ : Fin 1 => straightStrand) fun _ => circleIntervals n) 0 =
      straightSign R straightStrand (lowBox n) + straightSign R straightStrand (highBox n) :=
    (cellSign_straightArrow R straightStrand (circleIntervals n)).trans
      (congrArg₂ (fun J J' => straightSign R straightStrand J + straightSign R straightStrand J')
        (circleIntervals_endFace_zero n) (circleIntervals_endFace_one n))
  rw [h₀, h₁, hs, ht, Pi.add_apply, Pi.add_apply, hlast] at h
  have h' := h.trans (congrArg₂ (· + ·)
    (val_straightCell R lowStraight straightStrand (lowBox n) (lowBox n))
    (val_straightCell R highStraight straightStrand (highBox n) (highBox n)))
  grind

end CobordismGeneral.Rotation

end
