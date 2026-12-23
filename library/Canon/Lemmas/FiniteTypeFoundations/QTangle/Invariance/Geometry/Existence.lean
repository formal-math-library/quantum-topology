import Canon.FiniteTypeFoundations.BottomTopTangle.Surgery
import Canon.FiniteTypeFoundations.LMOFunctor.Invariant
import Canon.Lemmas.FiniteTypeFoundations.Cobordism.SumBoundary
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Geometry.CutComponents
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Geometry.NormalForm
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Geometry.WordCut
import Canon.Lemmas.Kontsevich.Combinatorial.OfShapes

/-!
# Every framed tangle has a diagram with given boundary words

Every framed tangle is presented by a diagram whose boundary words are any bracketings of the
signs of its end points. A surgery presentation of a bottom-top tangle has the signs `(+-)` at
every pair, so it has a diagram with the bracketings of any two words.

## Main definitions and results

* `FiniteTypeFoundations.HasStandardEnds`: the end points are those of the pairs.
* `FiniteTypeFoundations.QTangleDecomposition.exists_presents`: diagrams of framed tangles.
* `FiniteTypeFoundations.QTangleDecomposition.exists_presents_boundary`: of surgery presentations.
-/

noncomputable section

namespace FiniteTypeFoundations

open Set TangleB

/-- **Every framed tangle has a diagram** with any bracketings of its signs as boundary words,
for every naming of its components. -/
theorem QTangleDecomposition.exists_presents {X : Type} {a c : ℕ} (e : X ≃ Fin a ⊕ Fin c)
    (S : FramedTangleB a c) (t b : NonAssocWord Bool) (ht : boundarySigns t = S.topWord)
    (hb : boundarySigns b = S.botWord) :
    ∃ D : QTangleDecomposition X, D.Presents e S ∧ D.top = t ∧ D.bottom = b := by
  obtain ⟨T, W, hT, hW, htop, hbot, hF⟩ := exists_numbered_isMorseWord S
  obtain ⟨ls, z, hC⟩ :=
    DrawnTangle.exists_isCut hW t b (ht.trans htop.symm) (hb.trans hbot.symm)
  obtain ⟨D, -, hDt, hDb, hD⟩ := hC.exists_draws e
  obtain ⟨T₁, hR, hF⟩ := hF
  exact ⟨D, ⟨T, T₁, hT, hD, hR, hF⟩, hDt, hDb⟩

/-- The signs of a word of pairs are `(+-)` for each of its letters. -/
theorem boundarySigns_bulletWord (w : NonAssocWord Unit) :
    boundarySigns (bulletWord w) = (List.replicate w.length [true, false]).flatten := by
  have hs : ∀ u v : NonAssocWord Bool,
      boundarySigns (u * v) = boundarySigns u ++ boundarySigns v := fun u v => by
    simp only [boundarySigns, Kontsevich.Level.signList_mul, List.map_append]
  induction w using WithOne.recOneCoe with
  | one => rfl
  | coe x =>
    induction x with
    | ih1 u => rfl
    | ih2 x y hx hy =>
      rw [show ((x * y : FreeMagma Unit) : NonAssocWord Unit) = (x : NonAssocWord Unit) * y from rfl,
        map_mul, hs, hx, hy, ← List.flatten_append, List.replicate_append_replicate]
      rfl

variable {g f k : ℕ}

/-- The two coordinates of a standard end point that place it on the boundary lines. -/
theorem coe_endPoint_zero (a : ArcIndex g f) (b : Bool) :
    (endPoint a b 0 : Space) 0 = ArcIndex.endX a b ∧
      (endPoint a b 0 : Space) 2 = if a.isTop then 1 else -1 := by
  have hx : ∀ (n : ℕ) (i : Fin n) (r : Bool), pairPoint n i r ∈ Icc (-1 : ℝ) 1 := fun n i r => by
    have h1 : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.2
    have h2 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    have h3 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    constructor
    · rw [pairPoint, le_sub_iff_add_le, le_div_iff₀ h3]
      cases r <;> simp <;> nlinarith
    · rw [pairPoint, sub_le_iff_le_add, div_le_iff₀ h3]
      cases r <;> simp <;> nlinarith
  have he : ArcIndex.endX a b ∈ Icc (-1 : ℝ) 1 := by
    rcases a with j | j <;> exact hx _ _ _
  rcases a with j | j <;>
    simp [endPoint, facePoint, ArcIndex.isTop, coe_modelTop, coe_modelBottom, squarePoint,
      projIcc_of_mem _ he]

/-- The signs on a boundary line with pairs in order, each `+` on the left and `-` on the
right. -/
theorem faceWord_of_pairs {a c n : ℕ} (T : TangleB a c) (top : Bool) (p : Fin n → Bool → Fin a × Bool)
    (hmem : ∀ e, (T.IsTopEnd e ↔ top = true) ↔ ∃ j r, p j r = e)
    (hsign : ∀ j r, T.endSign (p j r) = !r)
    (hlt : ∀ j, (T.endPoint (p j false)).1 < (T.endPoint (p j true)).1)
    (hord : ∀ i j, i < j → (T.endPoint (p i true)).1 < (T.endPoint (p j false)).1) :
    T.faceWord top = (List.replicate n [true, false]).flatten := by
  classical
  let key : Fin a × Bool → Lex (ℝ × Bool) := fun e => toLex ((T.endPoint e).1, T.endSign e)
  let L : List (Lex (ℝ × Bool)) :=
    (List.finRange n).flatMap fun j => [key (p j false), key (p j true)]
  have hkey : ∀ e e', (T.endPoint e).1 < (T.endPoint e').1 → key e < key e' := fun e e' h =>
    Prod.Lex.toLex_lt_toLex.2 (Or.inl h)
  have hL : L.Pairwise (· < ·) := by
    refine List.pairwise_flatMap.2 ⟨fun j _ => by simp [hkey _ _ (hlt j)],
      (List.pairwise_lt_finRange n).imp fun {i j} h x hx y hy => ?_⟩
    have h1 := hkey _ _ (hlt i)
    have h2 := hkey _ _ (hlt j)
    have h3 := hkey _ _ (hord i j h)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact h1.trans h3
    · exact h1.trans (h3.trans h2)
    · exact h3
    · exact h3.trans h2
  have hset : ((Finset.univ.filter fun e => T.IsTopEnd e ↔ top = true).image key) = L.toFinset := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
      L, List.mem_flatMap, List.mem_finRange, List.mem_cons, List.not_mem_nil, or_false, hmem]
    constructor
    · rintro ⟨_, ⟨j, r, rfl⟩, rfl⟩
      cases r
      · exact ⟨j, Or.inl rfl⟩
      · exact ⟨j, Or.inr rfl⟩
    · rintro ⟨j, rfl | rfl⟩ <;> exact ⟨_, ⟨j, _, rfl⟩, rfl⟩
  have hsort : L.toFinset.sort (· ≤ ·) = L :=
    (List.toFinset_sort (· ≤ ·) (hL.imp fun h => h.ne)).2 (hL.imp fun h => h.le)
  unfold faceWord
  rw [hset, hsort]
  simp only [L, List.map_flatMap, List.map_cons, List.map_nil, key, ofLex_toLex, hsign,
    Bool.not_false, Bool.not_true]
  rw [List.flatMap_def, List.map_const', List.length_finRange]

/-- The ends of the arcs of `T` are, seen in the cube, the points of the standard pairs. -/
def HasStandardEnds (T : FramedTangleB (g + f) k) : Prop :=
  ∀ (a : ArcIndex g f) (b : Bool),
    boxToCube T.toTangleB (T.endPoint (finSumFinEquiv a, b)) = (endPoint a b 0 : Space)

/-- A surgery presentation has standard end points. -/
theorem IsSurgeryOn.hasStandardEnds {S : FramedTangleB (g + f) k}
    {B : BottomTopTangle g f} (h : IsSurgeryOn S B) : HasStandardEnds S := by
  obtain ⟨K, J, ⟨harc, -, hend, -⟩, -⟩ := h
  intro a b
  cases b
  · exact (((harc a).2 0 (left_mem_Icc.2 zero_le_one)).1.symm).trans (hend a 0 (by simp)).1
  · exact (((harc a).2 1 (right_mem_Icc.2 zero_le_one)).1.symm).trans (hend a 0 (by simp)).2

namespace HasStandardEnds

variable {T : FramedTangleB (g + f) k} (h : HasStandardEnds T)

include h

/-- The horizontal coordinate of an end point. -/
theorem endPoint_fst (a : ArcIndex g f) (b : Bool) :
    (T.endPoint (finSumFinEquiv a, b)).1 = T.width * (ArcIndex.endX a b + 1) / 2 := by
  have h := congrArg (fun q : Space => q 0) (h a b)
  simp only [(coe_endPoint_zero a b).1] at h
  simp only [boxToCube, PiLp.toLp_apply, Matrix.cons_val_zero] at h
  have := T.width_pos
  field_simp at h ⊢
  linarith

/-- The ends of the top components are on the top line. -/
theorem isTopEnd_iff (a : ArcIndex g f) (b : Bool) :
    T.IsTopEnd (finSumFinEquiv a, b) ↔ a.isTop = true := by
  have h := congrArg (fun q : Space => q 2) (h a b)
  simp only [(coe_endPoint_zero a b).2] at h
  simp only [boxToCube, PiLp.toLp_apply, Matrix.cons_val] at h
  have := T.height_pos
  unfold IsTopEnd
  cases hx : a.isTop <;> rw [hx] at h <;>
    simp only [if_true, if_false, Bool.false_eq_true] at h <;> field_simp at h
  · simp only [Bool.false_eq_true, iff_false]
    intro e
    nlinarith
  · simp only [iff_true]
    nlinarith

end HasStandardEnds

/-- **The signs of a surgery presentation** are `(+-)` at every pair of both lines. -/
theorem boundary_signs_of_isSurgeryPresentation {S : FramedTangleB (g + f) k}
    {B : BottomTopTangle g f} (h : IsSurgeryOn S B) :
    S.topWord = (List.replicate g [true, false]).flatten ∧
      S.botWord = (List.replicate f [true, false]).flatten := by
  have hX := h.hasStandardEnds.endPoint_fst
  have hT := h.hasStandardEnds.isTopEnd_iff
  have hs : ∀ (n : ℕ) (i j : Fin n) (r r' : Bool), i < j ∨ i = j ∧ r = false ∧ r' = true →
      pairPoint n i r < pairPoint n j r' := by
    intro n i j r r' hij
    have hd : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    refine sub_lt_sub_right ((div_lt_div_iff_of_pos_right hd).2 ?_) _
    rcases hij with hij | ⟨rfl, rfl, rfl⟩
    · have : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hij
      cases r <;> cases r' <;> simp only [Bool.false_eq_true, if_false, if_true] <;> linarith
    · simp only [Bool.false_eq_true, if_false, if_true]
      linarith
  have hw := S.width_pos
  constructor
  · refine faceWord_of_pairs _ true (fun j r => (finSumFinEquiv (Sum.inl j), r)) (fun e => ?_)
      (fun j r => by simp [endSign, (hT (.inl j) r).2 rfl, -finSumFinEquiv_apply_left]) (fun j => ?_) fun i j hij => ?_
    · obtain ⟨e, b⟩ := e
      obtain ⟨x, rfl⟩ := (finSumFinEquiv (m := g) (n := f)).surjective e
      rw [hT]
      rcases x with i | i <;> simp [ArcIndex.isTop, -finSumFinEquiv_apply_left,
        -finSumFinEquiv_apply_right]
    · rw [hX, hX]
      have := hs g j j false true (Or.inr ⟨rfl, rfl, rfl⟩)
      simp only [ArcIndex.endX, ArcIndex.rightEnd]
      gcongr
    · rw [hX, hX]
      have := hs g i j true false (Or.inl hij)
      simp only [ArcIndex.endX, ArcIndex.rightEnd]
      gcongr
  · refine faceWord_of_pairs _ false (fun j r => (finSumFinEquiv (Sum.inr j), !r)) (fun e => ?_)
      (fun j r => by simp [endSign, hT, ArcIndex.isTop, -finSumFinEquiv_apply_right]) (fun j => ?_) fun i j hij => ?_
    · obtain ⟨e, b⟩ := e
      obtain ⟨x, rfl⟩ := (finSumFinEquiv (m := g) (n := f)).surjective e
      rw [hT]
      rcases x with i | i <;> simp [ArcIndex.isTop, -finSumFinEquiv_apply_left,
        -finSumFinEquiv_apply_right]
    · rw [hX, hX]
      have := hs f j j false true (Or.inr ⟨rfl, rfl, rfl⟩)
      simp only [ArcIndex.endX, ArcIndex.rightEnd, Bool.not_true, Bool.not_false]
      gcongr
    · rw [hX, hX]
      have := hs f i j true false (Or.inl hij)
      simp only [ArcIndex.endX, ArcIndex.rightEnd, Bool.not_true, Bool.not_false]
      gcongr

/-- **Every surgery presentation has a diagram** between the bracketings given by two words. -/
theorem QTangleDecomposition.exists_presents_boundary {B : BottomTopTangle g f}
    {S : FramedTangleB (g + f) k} (hS : IsSurgeryOn S B) (w v : NonAssocWord Unit)
    (hw : w.length = g) (hv : v.length = f) :
    ∃ D : QTangleDecomposition (ArcIndex g f ⊕ Fin k),
      D.Presents (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin k))) S ∧
        D.top = bulletWord w ∧ D.bottom = bulletWord v :=
  exists_presents _ S _ _
    (by rw [boundarySigns_bulletWord, hw, (boundary_signs_of_isSurgeryPresentation hS).1])
    (by rw [boundarySigns_bulletWord, hv, (boundary_signs_of_isSurgeryPresentation hS).2])

end FiniteTypeFoundations

end
