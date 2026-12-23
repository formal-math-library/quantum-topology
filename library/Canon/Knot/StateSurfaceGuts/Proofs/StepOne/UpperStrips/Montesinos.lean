/-
The strips of the upper ball of an admissible Montesinos diagram are joined.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.StepOne.UpperStrips.Alternating
import Canon.Knot.StateSurfaceGuts.Proofs.StepOne.UpperStrips.Row.Assembly
import Canon.Lemmas.Diagram.Montesinos.Alternation
import Canon.Lemmas.Diagram.Montesinos.Prime
import Mathlib.Data.List.OfFn

/-!
# Strips of the upper ball of a Montesinos diagram

An admissible Montesinos diagram with three tangles of positive slope has either all slopes
positive, and is then prime and alternating, or all of absolute value below one.  In that case it
is a closed row of tangles with certificates, and their pieces give the labels of the whole code.

Route: Futer–Kalfagianni–Purcell, chapter 8.

## Main results

* `SkeinStructure.Guts.StateMap.hasJoinedStrips_of_montesinos`
* `SkeinStructure.Guts.StateMap.hasJoinedStrips_of_hypotheses`: for both classes of the theorem.
-/

namespace SkeinStructure.Guts

open Diagram FurtherTheory Sum Diagram.Montesinos UpperTangle

variable {n : ℕ} {X : Fin (n + 1) → TangleB.PD 2 2}

namespace UpperTangle

/-- The tangles of an admissible row have the kinds of their certificates. -/
def HasKind (T : TangleB.PD 2 2) (pos par : Bool) : Prop :=
  if pos then ∃ s : Shape, IsCertified T (ends true) s.beside ∧
      (s.beside = .parallel ↔ par = true)
  else ∃ (T' : TangleB.PD 2 2) (s : Shape), IsCertified T' (ends false) s ∧
      T = vTwist false T' ∧ (s = .parallel ↔ par = true)

/-- A tangle of an admissible diagram with slope of absolute value below one has a kind. -/
theorem exists_hasKind {q : ℚ} {l : List (ℕ × ℕ)} (h : IsConstantSignBands q l) (hq : q.den ≠ 1)
    (habs : |q| < 1) (hp : IsPlaced (decide (0 < q)) true l) :
    ∃ par, HasKind (bandDrawing (decide (0 < q)) true l) (decide (0 < q)) par := by
  classical
  by_cases hpos : 0 < q
  · obtain ⟨s, hs⟩ := exists_isCertified_pos h hq hpos habs hp
    exact ⟨decide (s.beside = .parallel), by rw [HasKind, if_pos (decide_eq_true hpos)]; exact
      ⟨s, hs, decide_eq_true_iff.symm⟩⟩
  · obtain ⟨T', s, hs, he⟩ := exists_isCertified_neg h hq hpos habs hp
    exact ⟨decide (s = .parallel), by
      rw [HasKind, if_neg (by simpa using hpos)]
      exact ⟨T', s, hs, he, decide_eq_true_iff.symm⟩⟩

/-- Tangles of the kinds of a row have pieces for its labels. -/
theorem exists_isPieces (K : RowKinds n) (h : ∀ k, HasKind (X k) (K.pos k) (K.par k)) :
    ∃ A f Fr, IsPieces (X := X) K A f Fr := by
  let A := Finset.range (2 * n + 5)
  have hA : ∀ k, ∀ v ∈ [K.above k, K.below k, K.mid k, RowKinds.face k, (K.lead k : ℕ), 0, 1],
      v ∈ A := by
    intro k v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    have h₁ := (back K.sep k).isLt
    have h₂ := (back K.sep (K.lead k - 1)).isLt
    have h₃ := k.isLt
    have h₄ := (K.lead k).isLt
    have h₅ := (next K.pos k).isLt
    simp only [A, Finset.mem_range]
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (try simp only [RowKinds.above, RowKinds.mid, RowKinds.face, RowKinds.below,
        RowKinds.second]) <;> (try split) <;> omega
  suffices hk : ∀ k, ∃ f Fr, IsPiece (ends (K.pos k)) A (K.boundary k) (K.middle k)
      (rowCircle (K.pos k) (X k)) f Fr by
    choose f Fr hf using hk
    exact ⟨A, f, Fr, hA, hf⟩
  intro k
  have hmem : ∀ v ∈ [(K.boundary k).first, (K.boundary k).third, (K.boundary k).firstIn,
      (K.boundary k).thirdIn, (K.boundary k).secondOut, (K.boundary k).fourthOut,
      (K.boundary k).faceN, (K.boundary k).faceW, (K.boundary k).faceS, (K.boundary k).faceE,
      (K.boundary k).circleL, (K.boundary k).circleR], v ∈ A := by
    intro v hv
    have a := hA k v
    have b := hA (k - 1) v
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv a b
    cases hp : K.pos k <;> simp only [RowKinds.boundary, hp, if_true, if_false,
      Bool.false_eq_true] at hv <;>
      rcases hv with e | e | e | e | e | e | e | e | e | e | e | e <;>
        subst e <;>
        first
          | (apply a; simp; done)
          | (apply b; simp)
  have hk := h k
  have hlead : K.lead (K.lead k - 1) ≠ K.lead k := (K.lead_ne k).1
  obtain ⟨hb₁, hb₂, hb₃⟩ := K.below_ne k
  cases hp : K.pos k
  · rw [hp, HasKind, if_neg Bool.false_ne_true] at hk
    obtain ⟨T', s, hs, he, hpar⟩ := hk
    obtain ⟨Y⟩ := exists_extension_vTwist_false T'
    have hsep : ∀ j, K.lead j = K.lead k → K.mid j ≠ K.above k := fun j hj e =>
      hlead ((hj.symm.trans (K.lead_eq_of_mid_eq e)).symm)
    have hr := K.lead_of_not_pos (k := k) (by simp [hp])
    have hne : k - 1 ≠ k := fun e => by
      have := K.three.trans (Finset.card_le_univ _)
      rw [Fintype.card_fin] at this
      have h1 := Fin.one_eq_zero_iff.1 (sub_eq_self.1 e)
      omega
    have hres := hs.exists_isPiece_behind (ends_bijective false) Y (A := A) (B := K.boundary k)
      hmem ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [RowKinds.middle, rowCircle, hp, if_false, Bool.false_eq_true] at hres ⊢
      simp only [RowKinds.boundary, hp, if_false, Bool.false_eq_true] at hres ⊢
      rw [he]
      exact hres
    all_goals simp only [RowKinds.boundary, hp, if_false, Bool.false_eq_true]
    · simp only [RowKinds.face, ne_eq, add_left_inj, Fin.val_inj]
      exact hne
    · constructor
      · intro e
        exact K.mid_of_not_sep (by simp [RowKinds.sep, hp, hpar.1 e])
      · intro e
        by_contra hs'
        refine K.mid_sub_one_ne (k := k) (by simp [hp]) ?_ e.symm
        simp [RowKinds.sep, mt hpar.2 hs']
    · exact hb₂
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨⟨(hb₁ k rfl).symm, (hb₁ (k - 1) hr.symm).symm⟩, hsep k rfl, hsep (k - 1) hr.symm⟩
  · rw [hp, HasKind, if_pos rfl] at hk
    obtain ⟨s, hs, hpar⟩ := hk
    have hr : K.lead k = k := K.lead_of_pos hp
    have hab : K.above k = K.mid (k - 1) := by rw [RowKinds.above, hr]
    have hbel := K.below_sub_one hp
    have hk1 : K.lead (k - 1) ≠ k := by rw [hr] at hlead; exact hlead
    obtain ⟨hc₁, hc₂, -⟩ := K.below_ne (k - 1)
    have hne3 : K.lead (K.lead (k - 1) - 1) ≠ k := by
      have := (K.lead_ne k).2.2.2
      rwa [hr] at this
    have hres := hs.exists_isPiece (A := A) (B := K.boundary k) hmem ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [RowKinds.middle, rowCircle, hp, if_true] at hres ⊢
      simp only [RowKinds.boundary, hp, if_true] at hres ⊢
      exact hres
    all_goals simp only [RowKinds.boundary, hp, if_true]
    · exact hab
    · intro e
      rw [hbel, RowKinds.second, if_pos (hpar.1 e), K.mid_of_sep (by simp [RowKinds.sep, hp])]
    · intro e
      rw [hbel, RowKinds.second, if_neg (mt hpar.2 e), K.mid_of_sep (by simp [RowKinds.sep, hp])]
      omega
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true, not_false_eq_true]
      refine ⟨⟨fun e => hk1 ((K.lead_eq_of_mid_eq e).trans hr), fun e => (K.lead_ne (k - 1)).1 ?_⟩,
        fun e => hne3 ?_⟩
      · exact (K.lead_eq_of_mid_eq e).symm
      · exact (K.lead_eq_of_mid_eq e).symm.trans hr
    · exact ⟨hc₁ (k - 1) rfl, hc₂⟩
    · refine ⟨?_, hb₁ k rfl, fun e => hk1 ?_⟩
      · simpa [hr] using hb₃
      · exact (K.lead_eq_of_below_eq e).symm.trans hr
    · exact zero_ne_one
    · exact fun e => hk1 (Fin.ext (e.trans (congrArg Fin.val hr)))

end UpperTangle

namespace StateMap

/-- The count of a kind in a list is that in its places. -/
theorem countP_ofFn {α : Type*} (p : α → Bool) : ∀ {m : ℕ} (g : Fin m → α),
    (List.ofFn g).countP p = (Finset.univ.filter fun k => p (g k)).card
  | 0, g => by simp
  | m + 1, g => by
    rw [List.ofFn_succ, List.countP_cons, countP_ofFn, Finset.card_filter, Finset.card_filter,
      Fin.sum_univ_succ, add_comm]

/-- **The strips of an admissible Montesinos diagram with three positive tangles and slopes of
absolute value below one are joined.** -/
theorem hasJoinedStrips_of_abs_lt_one {P : PD} (o : P.Orientation) {r : List ℚ}
    (h : IsAdmissibleMontesinos P r) (hp : 3 ≤ r.countP (fun q => 0 < q))
    (habs : ∀ q ∈ r, |q| < 1) :
    HasJoinedStrips (P.toLinkDiagram o).toUnorientedDiagram := by
  have hlen := h.three_le_length
  have hden := h.den_ne_one
  obtain ⟨bs, hbs, hiso⟩ := h.exists_bands
  have hl := hbs.length_eq
  obtain ⟨n, hn⟩ : ∃ n, r.length = n + 1 := ⟨r.length - 1, by omega⟩
  let q : Fin (n + 1) → ℚ := fun k => r[(k : ℕ)]'(by omega)
  let l : Fin (n + 1) → List (ℕ × ℕ) := fun k => bs[(k : ℕ)]'(by omega)
  let X : Fin (n + 1) → TangleB.PD 2 2 := fun k => bandDrawing (decide (0 < q k)) true (l k)
  have hrow : List.zipWith (fun q l => bandDrawing (decide (0 < q)) true l) r bs = List.ofFn X :=
    List.ext_getElem (by simp [hn, ← hl]) fun i h₁ h₂ => by
      rw [List.getElem_zipWith, List.getElem_ofFn]
  have hq : r = List.ofFn q := List.ext_getElem (by simp [hn]) fun i h₁ h₂ => by
    rw [List.getElem_ofFn]
  have hmem : ∀ k, q k ∈ r := fun k => List.getElem_mem _
  have hband : ∀ k, IsConstantSignBands (q k) (l k) ∧
      (|q k| < 1 → IsPlaced (decide (0 < q k)) true (l k)) := fun k =>
    (List.forall₂_iff_get.1 hbs).2 k (by omega) (by omega)
  have hX : ∀ k, IsLinked (X k) := fun k => isLinked_bandDrawing (hband k).1 (hden _ (hmem k)) _
  choose par hpar using fun k => exists_hasKind (hband k).1 (hden _ (hmem k)) (habs _ (hmem k))
    ((hband k).2 (habs _ (hmem k)))
  let K : RowKinds n :=
    ⟨fun k => decide (0 < q k), par, by rw [hq, countP_ofFn] at hp; simpa using hp⟩
  obtain ⟨A, f, Fr, hf⟩ := exists_isPieces (X := X) K hpar
  obtain ⟨W⟩ := nonempty_rowCode X hX o (by rw [← hrow]; exact hiso)
  exact hasJoinedStrips_of_pieces hf W hX

/-- **The strips of an admissible Montesinos diagram with three positive tangles are joined**,
when the two-edge loops lie in twist regions if it alternates. -/
theorem hasJoinedStrips_of_montesinos {P : PD} (o : P.Orientation) {r : List ℚ}
    (h : IsAdmissibleMontesinos P r) (hp : 3 ≤ r.countP (fun q => 0 < q))
    (ht : P.IsAlternating → P.TwoEdgeLoopsInTwistRegions) :
    HasJoinedStrips (P.toLinkDiagram o).toUnorientedDiagram := by
  rcases h.slopes with hs | hs | hs
  · have ha := h.isAlternating_iff.2 (.inl hs)
    exact hasJoinedStrips_of_isAlternating o ha (h.isPrime hs) (ht ha)
  · obtain ⟨q, hq, hpos⟩ := List.countP_pos_iff.1 (show 0 < r.countP (fun q => 0 < q) by omega)
    exact absurd (of_decide_eq_true hpos) (not_lt.2 (hs q hq).le)
  · exact hasJoinedStrips_of_abs_lt_one o h hp hs

/-- **The strips of the upper ball are joined** for the diagrams of the theorem. -/
theorem hasJoinedStrips_of_hypotheses {P : PD} (o : P.Orientation)
    (hP : (P.IsConnected ∧ P.IsPrime ∧ P.IsReduced ∧ P.IsAlternating) ∨
      ∃ r : List ℚ, IsAdmissibleMontesinos P r ∧ 3 ≤ r.countP (fun q => 0 < q))
    (ht : P.IsAlternating → P.TwoEdgeLoopsInTwistRegions) :
    HasJoinedStrips (P.toLinkDiagram o).toUnorientedDiagram := by
  rcases hP with ⟨-, hp, -, ha⟩ | ⟨r, h, hp⟩
  · exact hasJoinedStrips_of_isAlternating o ha hp (ht ha)
  · exact hasJoinedStrips_of_montesinos o h hp ht

end StateMap

end SkeinStructure.Guts
