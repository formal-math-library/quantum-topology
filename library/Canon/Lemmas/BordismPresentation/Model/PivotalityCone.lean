/-
The square cut by the cone into a collar of three of its edges and a smaller square.
-/
import Canon.Lemmas.BordismPresentation.Model.Fold.CalculusProduct

/-!
# The nested squares

The cone from the middle of the top edge of a square over the other three edges, run half way,
is a collar of these three edges.  What is left is the square of half the size on the middle of
the top edge, which meets the collar in its own three edges.

## Main definitions

* `BordismPresentation.Model.collarPart s t`: the point of the collar.
* `BordismPresentation.Model.innerPart a b`: the point of the smaller square.

## Main results

* `BordismPresentation.Model.collarPart_eq_innerPart_iff`, `exists_collarPart_or_innerPart`: the
  two parts meet in the three edges of the smaller square and cover the square.
-/

open Set Function
open BordismPresentation.Fold

noncomputable section

namespace BordismPresentation.Model

/-- Half of a parameter. -/
private def halved (t : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  ⟨(t : ℝ) / 2, by constructor <;> linarith [t.2.1, t.2.2]⟩

/-- The collar of the three edges, in the coordinates abscissa and height: the first half of the
cone. -/
def collarPart (p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 :=
  (⟨coneWidth p.1 (halved p.2), (cone_mem _ _).1⟩,
    ⟨coneHeight p.1 (halved p.2), (cone_mem _ _).2⟩)

/-- The square of half the size on the middle of the top edge. -/
def innerPart (p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 :=
  (⟨1 / 4 + (p.1 : ℝ) / 2, by constructor <;> linarith [p.1.2.1, p.1.2.2]⟩,
    ⟨1 / 2 + (p.2 : ℝ) / 2, by constructor <;> linarith [p.2.2.1, p.2.2.2]⟩)

/-- The collar is continuous. -/
theorem continuous_collarPart : Continuous collarPart := by
  unfold collarPart halved coneWidth coneHeight coneEdgeWidth coneEdgeHeight
  fun_prop

/-- The smaller square is mapped continuously. -/
theorem continuous_innerPart : Continuous innerPart := by
  unfold innerPart
  fun_prop

/-- The collar starts at the three edges. -/
theorem collarPart_zero (s : Icc (0 : ℝ) 1) :
    ((collarPart (s, 0)).1 : ℝ) = coneEdgeWidth s ∧
      ((collarPart (s, 0)).2 : ℝ) = coneEdgeHeight s := by
  simp [collarPart, halved, coneWidth, coneHeight]

/-- Over the two ends of the parameter the collar lies in the top edge of the square. -/
theorem collarPart_height (s : Icc (0 : ℝ) 1) (hs : (s : ℝ) = 0 ∨ (s : ℝ) = 1)
    (t : Icc (0 : ℝ) 1) : ((collarPart (s, t)).2 : ℝ) = 1 := by
  rcases hs with hs | hs <;> simp [collarPart, coneHeight, coneEdgeHeight, hs] <;> norm_num

/-- The cone runs up the first edge, along the second and down the third as the arms do. -/
theorem coneEdge_arms (u : Icc (0 : ℝ) 1) :
    (coneEdgeWidth (downArm u) = 0 ∧ coneEdgeHeight (downArm u) = u) ∧
      (coneEdgeWidth (bottomArm u) = u ∧ coneEdgeHeight (bottomArm u) = 0) ∧
      coneEdgeWidth (upArm u) = 1 ∧ coneEdgeHeight (upArm u) = u := by
  obtain ⟨h0, h1⟩ := u.2
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact max_eq_left ((min_le_right _ _).trans
      (by show 2 * ((1 - (u : ℝ)) / 4) - 1 / 2 ≤ 0; linarith))
  · show max 0 (max (1 - 4 * ((1 - (u : ℝ)) / 4)) (4 * ((1 - (u : ℝ)) / 4) - 3)) = u
    rw [max_eq_left (by linarith : 4 * ((1 - (u : ℝ)) / 4) - 3 ≤ 1 - 4 * ((1 - (u : ℝ)) / 4)),
      max_eq_right (by linarith)]
    ring
  · show max 0 (min 1 (2 * (1 / 4 + (u : ℝ) / 2) - 1 / 2)) = u
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]; ring
  · exact max_eq_left (max_le (by show 1 - 4 * (1 / 4 + (u : ℝ) / 2) ≤ 0; linarith)
      (by show 4 * (1 / 4 + (u : ℝ) / 2) - 3 ≤ 0; linarith))
  · show max 0 (min 1 (2 * ((3 + (u : ℝ)) / 4) - 1 / 2)) = 1
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  · show max 0 (max (1 - 4 * ((3 + (u : ℝ)) / 4)) (4 * ((3 + (u : ℝ)) / 4) - 3)) = u
    rw [max_eq_right (by linarith : 1 - 4 * ((3 + (u : ℝ)) / 4) ≤ _), max_eq_right (by linarith)]
    ring

/-- The collar is embedded. -/
theorem injective_collarPart : Injective collarPart := by
  rintro ⟨s, t⟩ ⟨s', t'⟩ h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  obtain ⟨hs, ht⟩ := cone_eq_iff.1 ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
  have ht' : t = t' := Subtype.ext (by
    have : (t : ℝ) / 2 = (t' : ℝ) / 2 := congrArg Subtype.val ht
    linarith)
  refine Prod.ext (hs.resolve_right fun hk => ?_) ht'
  have h1 : (t : ℝ) / 2 = 1 := hk
  linarith [t.2.2]

/-- The smaller square is embedded. -/
theorem injective_innerPart : Injective innerPart := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · have : (1 / 4 + (a : ℝ) / 2) = 1 / 4 + (a' : ℝ) / 2 := congrArg Subtype.val h1
    linarith
  · have : (1 / 2 + (b : ℝ) / 2) = 1 / 2 + (b' : ℝ) / 2 := congrArg Subtype.val h2
    linarith

/-- The collar and the smaller square meet in the three lower edges of the smaller square, the end
of the collar. -/
theorem collarPart_eq_innerPart_iff {p q : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1} :
    collarPart p = innerPart q ↔ (p.2 : ℝ) = 1 ∧ (q.1 : ℝ) = coneEdgeWidth p.1 ∧
      (q.2 : ℝ) = coneEdgeHeight p.1 := by
  obtain ⟨s, t⟩ := p
  obtain ⟨a, b⟩ := q
  constructor
  · intro h
    have hw : coneWidth s (halved t) = 1 / 4 + (a : ℝ) / 2 :=
      congrArg (fun x => ((x.1 : Icc (0 : ℝ) 1) : ℝ)) h
    have hh : coneHeight s (halved t) = 1 / 2 + (b : ℝ) / 2 :=
      congrArg (fun x => ((x.2 : Icc (0 : ℝ) 1) : ℝ)) h
    have e := one_sub_eq_max s (halved t)
    rw [hw, hh] at e
    have hle : 1 - (t : ℝ) / 2 ≤ 1 / 2 := by
      refine le_of_eq_of_le (e : 1 - (t : ℝ) / 2 = _) (max_le ?_ (by linarith [b.2.1]))
      have := abs_le.2 ⟨(by linarith [a.2.1] : -(1 / 4 : ℝ) ≤ 1 / 4 + (a : ℝ) / 2 - 1 / 2),
        (by linarith [a.2.2] : 1 / 4 + (a : ℝ) / 2 - 1 / 2 ≤ (1 / 4 : ℝ))⟩
      linarith
    have ht : (t : ℝ) = 1 := le_antisymm t.2.2 (by linarith)
    simp only [coneWidth, coneHeight, halved, ht] at hw hh
    exact ⟨ht, by linarith, by linarith⟩
  · rintro ⟨(ht : (t : ℝ) = 1), (ha : (a : ℝ) = coneEdgeWidth s), (hb : (b : ℝ) = coneEdgeHeight s)⟩
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · show coneWidth s (halved t) = 1 / 4 + (a : ℝ) / 2
      simp only [coneWidth, halved, ht, ha]
      ring
    · show coneHeight s (halved t) = 1 / 2 + (b : ℝ) / 2
      simp only [coneHeight, halved, ht, hb]
      ring

/-- The collar and the smaller square cover the square. -/
theorem exists_collarPart_or_innerPart (z : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
    z ∈ range collarPart ∪ range innerPart := by
  obtain ⟨x, y⟩ := z
  obtain ⟨s, t, hw, hh⟩ := exists_cone_eq x y
  rcases le_total (t : ℝ) (1 / 2) with ht | ht
  · refine Or.inl ⟨(s, ⟨2 * t, by linarith [t.2.1], by linarith⟩),
      Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · show coneWidth s (halved _) = x
      rw [← hw]
      simp [halved]
    · show coneHeight s (halved _) = y
      rw [← hh]
      simp [halved]
  · have e := one_sub_eq_max s t
    rw [hw, hh] at e
    have h1 : 2 * |(x : ℝ) - 1 / 2| ≤ 1 - (t : ℝ) := (le_max_left _ _).trans_eq e.symm
    have h2 : 1 - (y : ℝ) ≤ 1 - (t : ℝ) := (le_max_right _ _).trans_eq e.symm
    obtain ⟨h3, h4⟩ := abs_le.1 (show |(x : ℝ) - 1 / 2| ≤ 1 / 4 by linarith)
    refine Or.inr ⟨(⟨2 * (x : ℝ) - 1 / 2, by linarith, by linarith⟩,
      ⟨2 * (y : ℝ) - 1, by linarith, by linarith [y.2.2]⟩),
      Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · show 1 / 4 + (2 * (x : ℝ) - 1 / 2) / 2 = x
      ring
    · show 1 / 2 + (2 * (y : ℝ) - 1) / 2 = y
      ring

end BordismPresentation.Model
