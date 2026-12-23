import Canon.Lemmas.BordismPresentation.StringNet.Closed.SlideAlgebra
import Canon.Lemmas.BordismPresentation.StringNet.Marked.Basic
import Canon.Lemmas.BordismPresentation.StringNet.Marked.CrossWord

/-!
# Two crossings resolved

Two strands that cross the edge from a marked point are the sum, over the simple colours of one
strand that crosses it and over dual bases, of the two strands joined into this one before the
crossing and separated after it.

## Main definitions and results

* `BordismPresentation.StringNets.joinedCrossing`, `doubleCrossing`: the two sides.
* `BordismPresentation.StringNets.joinedCrossing_eq`, `doubleCrossing_eq`: both are the edge that
  crosses the legs of a value.
* `BordismPresentation.StringNets.sum_crossing_eq`: the resolution.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous TensorCat TensorNetwork StateSum
open _root_.BordismPresentation.StringNet

universe w v u

section Word

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The edge from a marked point with the colour `y` crosses the first legs of a value. -/
noncomputable abbrev edgeCrossing (y : Center C) (R L : List (C × Bool))
    (a : 𝟙_ C ⟶ lineObj (R ++ L)) : 𝟙_ C ⟶ lineObj ((y.1, false) :: (R ++ ((y.1, true) :: L))) :=
  crossLegs (o := lineLetter) (l := (y.1, true)) y.2 (turnOn (y.1, false)) R L a

/-- The vertex of a crossing. -/
theorem letterCrossing_eq (y : Center C) (a : C × Bool) :
    letterCrossing y a = edgeCrossing y [a] [opposite a] (turnOn a) := by
  unfold letterCrossing edgeCrossing crossLegs
  rw [insertLine_eq, inWord_crossWord_singleton (o := lineLetter) (l := (y.1, true)) y.2
    (y.1, false) a [opposite a] (by simp) (by simp) (by simp) (by simp)]
  simp only [castIso_refl, Iso.refl_hom, Category.id_comp, Category.comp_id]
  rfl

/-- Two legs turned one after the other. -/
theorem rotateLine_rotateLine (a b : C × Bool) (L : List (C × Bool))
    (f : 𝟙_ C ⟶ lineObj (a :: b :: L)) (h : a :: b :: L = [a, b] ++ L)
    (h' : (L ++ [a]) ++ [b] = L ++ [a, b]) :
    rotateLine b (L ++ [a]) (rotateLine a (b :: L) f) = linePairing.turn [a, b] L h h' f := by
  rw [rotateLine_eq a _ f rfl rfl, rotateLine_eq b _ _ rfl rfl]
  exact linePairing.turn_append (U := [a]) (V := [b]) (W := L) rfl rfl rfl rfl rfl (by simp) f

/-- A value joined to the second leg of another one. -/
theorem rotateLine_glueLines_second {p q r s a b : C × Bool} (f : 𝟙_ C ⟶ lineObj [p, q, r, s])
    (v : 𝟙_ C ⟶ lineObj [opposite q, a, b]) :
    rotateLine s [p, a, b, r] (rotateLine r [s, p, a, b] (glueLines [r, s, p] [q] [a, b]
        (rotateLine q [r, s, p] (rotateLine p [q, r, s] f)) v)) =
      f ≫ inWord (o := lineLetter) (X := [q]) (Y := [a, b]) (L := [p, q, r, s]) [p] [r, s] rfl rfl
        (linePairing.bend [q] rfl v) := by
  have e₁ := rotateLine_rotateLine p q [r, s] f rfl rfl
  have e₂ := rotateLine_rotateLine r s [p, a, b] (glueLines [r, s, p] [q] [a, b]
        (rotateLine q [r, s, p] (rotateLine p [q, r, s] f)) v) rfl rfl
  refine (e₂.trans (congrArg (linePairing.turn [r, s] [p, a, b] rfl rfl)
    ((glueLines_eq [r, s, p] [q] [a, b] _ v rfl rfl rfl).trans (congrArg (· ≫ _) e₁)))).trans ?_
  exact LetterPairing.glue_middle linePairing_isCyclic (A := [p, q]) (A' := [p, a, b])
    (J := [r, s]) (X := [q]) (Y := [a, b]) (S := [p]) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    f _

/-- A value joined to the third leg of another one. -/
theorem rotateLine_glueLines_third {p q r s a b c : C × Bool} (f : 𝟙_ C ⟶ lineObj [p, q, r, s])
    (v : 𝟙_ C ⟶ lineObj [opposite r, a, b, c]) :
    rotateLine s [p, q, a, b, c] (glueLines [s, p, q] [r] [a, b, c]
        (rotateLine r [s, p, q] (rotateLine q [r, s, p] (rotateLine p [q, r, s] f))) v) =
      f ≫ inWord (o := lineLetter) (X := [r]) (Y := [a, b, c]) (L := [p, q, r, s]) [p, q] [s]
        rfl rfl (linePairing.bend [r] rfl v) := by
  have e₁ : rotateLine r [s, p, q] (rotateLine q [r, s, p] (rotateLine p [q, r, s] f)) =
      linePairing.turn [p, q, r] [s] rfl rfl f := by
    refine (congrArg (rotateLine r [s, p, q]) (rotateLine_rotateLine p q [r, s] f rfl rfl)).trans ?_
    refine (rotateLine_eq _ _ _ rfl rfl).trans ?_
    exact linePairing.turn_append (U := [p, q]) (V := [r]) (W := [s]) rfl rfl rfl rfl rfl rfl f
  refine ((rotateLine_eq _ _ _ rfl rfl).trans (congrArg
    (linePairing.turn [s] [p, q, a, b, c] rfl rfl)
    ((glueLines_eq [s, p, q] [r] [a, b, c] _ v rfl rfl rfl).trans (congrArg (· ≫ _) e₁)))).trans ?_
  exact LetterPairing.glue_middle linePairing_isCyclic (A := [p, q, r]) (A' := [p, q, a, b, c])
    (J := [s]) (X := [r]) (Y := [a, b, c]) (S := [p, q]) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl f _

/-- The crossing of a strand coloured `i` with the edge from a marked point, with the vertex `u`
joined to it on the right and then the vertex `w` on the left. The legs are the edge from the marked
point, the two legs of `u`, the edge going on and the two legs of `w`. -/
noncomputable def joinedCrossing (y : Center C) (i : C) {a b c d : C × Bool}
    (u : 𝟙_ C ⟶ lineObj [a, b, (i, true)]) (w : 𝟙_ C ⟶ lineObj [(i, false), c, d]) :
    𝟙_ C ⟶ lineObj [(y.1, false), a, b, (y.1, true), c, d] :=
  glueLines [(y.1, false), a, b, (y.1, true)] [(i, true)] [c, d]
    (rotateLine (i, true) [(y.1, false), a, b, (y.1, true)]
      (rotateLine (y.1, true) [(i, true), (y.1, false), a, b]
        (glueLines [(y.1, true), (i, true), (y.1, false)] [(i, false)] [a, b]
          (rotateLine (i, false) [(y.1, true), (i, true), (y.1, false)]
            (rotateLine (y.1, false) [(i, false), (y.1, true), (i, true)]
              (letterCrossing y (i, false))))
          (rotateLine b [(i, true), a] (rotateLine a [b, (i, true)] u))))) w

/-- Two crossings with the edge from a marked point, joined along it. -/
noncomputable def doubleCrossing (y : Center C) (a b : C × Bool) :
    𝟙_ C ⟶ lineObj [(y.1, false), a, b, (y.1, true), opposite b, opposite a] :=
  rotateLine (opposite a) [(y.1, false), a, b, (y.1, true), opposite b]
    (glueLines [opposite a, (y.1, false), a] [(y.1, true)] [b, (y.1, true), opposite b]
      (rotateLine (y.1, true) [opposite a, (y.1, false), a]
        (rotateLine a [(y.1, true), opposite a, (y.1, false)]
          (rotateLine (y.1, false) [a, (y.1, true), opposite a] (letterCrossing y a))))
      (letterCrossing y b))

/-- A coevaluation is parallel strands. -/
theorem turnOn_false_eq_cup (i : C) : turnOn (i, false) = linePairing.cup [(i, true)] :=
  (Category.comp_id _).symm.trans ((turnOn_opposite (i, true) rfl).trans (cup_singleton _).symm)

/-- **The joined crossing** is the edge crossing the two vertices joined. -/
theorem joinedCrossing_eq (y : Center C) (i : C) {a b c d : C × Bool}
    (u : 𝟙_ C ⟶ lineObj [a, b, (i, true)]) (w : 𝟙_ C ⟶ lineObj [(i, false), c, d]) :
    joinedCrossing y i u w =
      edgeCrossing y [a, b] [c, d] (glueLines [a, b] [(i, true)] [c, d] u w) := by
  have e₁ := rotateLine_rotateLine a b [(i, true)] u rfl rfl
  have hu : turnOn (i, false) ≫ inWord (o := lineLetter) (L' := [a, b, (i, true)]) [] [(i, true)]
      rfl rfl (linePairing.bend [(i, false)] rfl
        (rotateLine b [(i, true), a] (rotateLine a [b, (i, true)] u))) = u := by
    refine Eq.trans ?_ (linePairing_isCyclic [a, b] [(i, true)] rfl rfl u)
    exact (congrArg (· ≫ _) (turnOn_false_eq_cup i)).trans
      (congrArg (linePairing.turn [(i, true)] [a, b] rfl rfl) e₁)
  refine (glueLines_eq [(y.1, false), a, b, (y.1, true)] [(i, true)] [c, d] _ w rfl rfl
    rfl).trans ?_
  refine (congrArg (· ≫ _) (rotateLine_glueLines_second (letterCrossing y (i, false)) _)).trans ?_
  refine Eq.trans ?_ (congrArg (edgeCrossing y [a, b] [c, d])
    (glueLines_eq [a, b] [(i, true)] [c, d] u w rfl rfl rfl).symm)
  refine Eq.trans ?_ (crossLegs_comp_right (o := lineLetter) (l := (y.1, true)) y.2
      (turnOn (y.1, false)) (R := [a, b]) (L := [(i, true)]) (L' := [c, d]) u
      (linePairing.bend [(i, true)] rfl w) rfl rfl rfl rfl).symm
  refine congrArg (· ≫ _) ?_
  refine Eq.trans ?_ (congrArg (edgeCrossing y [a, b] [(i, true)]) hu)
  refine (congrArg (· ≫ _) (letterCrossing_eq y (i, false))).trans ?_
  exact (crossLegs_comp_left (o := lineLetter) (l := (y.1, true)) y.2 (turnOn (y.1, false))
    (R := [(i, false)]) (R' := [a, b]) (L := [(i, true)]) (turnOn (i, false))
    (linePairing.bend [(i, false)] rfl
      (rotateLine b [(i, true), a] (rotateLine a [b, (i, true)] u))) rfl rfl rfl rfl).symm

/-- A crossing bent at the edge that comes from the marked point. -/
theorem bend_letterCrossing (y : Center C) (b : C × Bool)
    (h : [(y.1, false), b, (y.1, true), opposite b] =
      revFlip opposite [(y.1, true)] ++ [b, (y.1, true), opposite b]) :
    linePairing.bend [(y.1, true)] h (letterCrossing y b) =
      inWord (o := lineLetter) (X := []) (L' := [(y.1, true), b, opposite b]) [(y.1, true)] []
          rfl rfl (turnOn b) ≫
        inWord (o := lineLetter) (L' := [b, (y.1, true), opposite b]) [] [opposite b] rfl rfl
          (crossWord (l := (y.1, true)) y.2 [b]) := by
  refine Eq.trans (congrArg (linePairing.bend [(y.1, true)] h) ((letterCrossing_eq y b).trans
    ((crossLegs_eq (o := lineLetter) (l := (y.1, true)) y.2 (turnOn (y.1, false))
      (R := [b]) (L := [opposite b]) (turnOn b) rfl rfl rfl rfl rfl rfl).trans
        (congrArg (· ≫ _) (turnOn_false_eq_cup y.1))))) ?_
  exact linePairing.bend_unbend (X := [(y.1, true)]) (V := [b, (y.1, true), opposite b]) rfl _

/-- **Two crossings** are the edge crossing two nested strands. -/
theorem doubleCrossing_eq (y : Center C) (a b : C × Bool) :
    doubleCrossing y a b = edgeCrossing y ([a] ++ [b]) ([opposite b] ++ [opposite a])
        (turnOn a ≫ inWord (o := lineLetter) (X := []) (L := [a, opposite a]) [a] [opposite a]
          rfl rfl (turnOn b)) := by
  refine (rotateLine_glueLines_third (letterCrossing y a) (letterCrossing y b)).trans ?_
  refine Eq.trans ?_ (crossLegs_append (o := lineLetter) (l := (y.1, true)) y.2
    (turnOn (y.1, false)) (R := [a]) (R' := [b]) (L := [opposite a]) (L' := [opposite b])
    (turnOn a) (turnOn b) rfl rfl rfl rfl rfl rfl rfl rfl).symm
  refine (congrArg (· ≫ _) (letterCrossing_eq y a)).trans (congrArg (_ ≫ ·) ?_)
  exact congrArg _ (bend_letterCrossing y b rfl)

end Word

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C]

/-- **Two nested strands resolved**, by the vertices of the other pair of neighbouring strands. -/
theorem sum_glueLines_unbend_eq [hF : IsFusion k C] [Fintype (SimpleClass C)]
    (a : C × Bool) (r : C) {ι : SimpleClass C → Type*} [∀ i, Fintype (ι i)]
    (f : ∀ i, ι i → (lineObj [a, (i.out, true)] ⟶ lineObj [(r, true)]))
    (g : ∀ i, ι i → (lineObj [(r, true)] ⟶ lineObj [a, (i.out, true)]))
    (hfg : ∀ i, IsDualPair (tracePairing (scalarTraceForm k) (lineObj [(r, true)])
      (lineObj [a, (i.out, true)])) (g i) (f i)) :
    ∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out • ∑ t,
        glueLines [(r, false), a] [(i.out, true)] [opposite a, (r, true)]
          (linePairing.unbend (g i t)) (linePairing.unbend (f i t) ≫
            castLine (L' := [(i.out, false), opposite a, (r, true)])
              (by simp [revFlip, opposite])) =
      turnOn (r, false) ≫ inWord (o := lineLetter) (X := []) (L := [(r, false), (r, true)])
        [(r, false)] [(r, true)] rfl rfl (turnOn a) := by
  let F (i : SimpleClass C) : (𝟙_ C ⟶ lineObj [(r, false), a, (i.out, true)]) →ₗ[k]
      (𝟙_ C ⟶ lineObj [(i.out, false), opposite a, (r, true)]) →ₗ[k]
        (𝟙_ C ⟶ lineObj [(r, false), a, opposite a, (r, true)]) :=
    LinearMap.mk₂ k
      (fun u w => glueLines [(r, false), a] [(i.out, true)] [opposite a, (r, true)] u w)
      (fun u u' w => glueLines_add_left _ _ _ _ _ _)
      (fun x u w => glueLines_smul_left _ _ _ _ _ _)
      (fun u w w' => glueLines_add_right _ _ _ _ _ _)
      (fun x u w => glueLines_smul_right _ _ _ _ _ _)
  choose g' f' hfg' using fun i : SimpleClass C => exists_isDualPair_scalarTraceForm k hF
    (lineObj [(i.out, true)]) (lineObj [opposite a, (r, true)])
  refine (Finset.sum_congr rfl fun i _ => congrArg _ (sum_resolution_eq k hF a i.out r (F i) (f i)
    (g i) (hfg i) (f' i) (g' i) (hfg' i))).trans ?_
  have key := sum_glueLines_eq_nestedTurnOn k hF true [opposite a, (r, true)] f' g' hfg'
  have hc := turnOn_false_eq_cup r
  obtain ⟨A, _ | _⟩ := a <;>
  · refine (Finset.sum_congr rfl fun i _ => congrArg _ (Finset.sum_congr rfl fun t _ =>
      congrArg (fun z => F i z _) (Category.comp_id _))).trans (key.trans ?_)
    refine (nestedTurnOn_eq _).trans ((congrArg (· ≫ _) hc.symm).trans (congrArg (_ ≫ ·) ?_))
    exact congrArg (inWord (o := lineLetter) (X := []) [(r, false)] [(r, true)] rfl rfl)
      (Category.comp_id _)

/-- **Two crossings resolved.** -/
theorem sum_crossing_eq [hF : IsFusion k C] [Fintype (SimpleClass C)] (y : Center C)
    (a : C × Bool) (r : C) {ι : SimpleClass C → Type*} [∀ i, Fintype (ι i)]
    (f : ∀ i, ι i → (lineObj [a, (i.out, true)] ⟶ lineObj [(r, true)]))
    (g : ∀ i, ι i → (lineObj [(r, true)] ⟶ lineObj [a, (i.out, true)]))
    (hfg : ∀ i, IsDualPair (tracePairing (scalarTraceForm k) (lineObj [(r, true)])
      (lineObj [a, (i.out, true)])) (g i) (f i)) :
    ∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out • ∑ t,
        joinedCrossing y i.out (a := (r, false)) (b := a) (c := opposite a) (d := (r, true))
          (linePairing.unbend (g i t))
          (linePairing.unbend (f i t) ≫ castLine (by simp [revFlip, opposite])) =
      doubleCrossing y (r, false) a := by
  refine (Finset.sum_congr rfl fun i _ => congrArg _ (Finset.sum_congr rfl fun t _ =>
    joinedCrossing_eq y i.out _ _)).trans ?_
  refine (crossLegs_sum_smul (o := lineLetter) (l := (y.1, true)) y.2 (turnOn (y.1, false))
    [(r, false), a] [opposite a, (r, true)] _ _).symm.trans ?_
  exact (congrArg (edgeCrossing y [(r, false), a] [opposite a, (r, true)])
    (sum_glueLines_unbend_eq k a r f g hfg)).trans (doubleCrossing_eq y (r, false) a).symm

end BordismPresentation.StringNets
