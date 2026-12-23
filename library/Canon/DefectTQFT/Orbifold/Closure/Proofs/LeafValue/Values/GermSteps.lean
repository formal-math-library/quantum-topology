/-
The steps with a germ as morphisms of pieces.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Values.GermAbsorb
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Values.Picture

/-!
# Steps with one event

A crossing step, a birth step and a death step are the crossing, the coevaluation and the twisted
evaluation between the other letters in every piece over them, also at the ends of the piece.

## Main results

* `FurtherProofs.Orbifold.IsCrossingStep.hasPieceMorphism`,
  `IsBirthStep.hasPieceMorphism`, `IsDeathStep.hasPieceMorphism`: the three values.
-/

open CategoryTheory MonoidalCategory Set Autonomous RibbonGraphB RibbonGraphB.Diagram
open DefectTQFT FieldTheoryResults.Orbifold
open TangleB.RibbonCat (signedObj)

universe v u

noncomputable section

namespace FurtherProofs.Orbifold

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  [BraidedCategory V] [Preadditive V] [MonoidalPreadditive V] {θ : 𝟭 V ≅ 𝟭 V}
  (hθ : TensorCat.IsRibbon θ) {A B : Boundary V} {E : Diagram A B} {a b p q : ℝ}
  {W : Finset (ℝ × ℝ)} {L : Set ℝ} {Lc Rc : List (V × Bool)} {y t : V × Bool} {T : V} {f : Bool}

/-- **A crossing step is its crossing.** -/
theorem IsCrossingStep.hasPieceMorphism (h : IsCrossingStep E p q f Lc y t Rc) (hp : a ≤ p)
    (hpq : p < q) (hq : q ≤ b) :
    HasPieceMorphism hθ E a b W L p q (Lc ++ ([y, t] ++ Rc)) (Lc ++ ([t, y] ++ Rc))
      (blockOp signedObj Lc (pairOp signedObj (crossMap f (signedObj y) (signedObj t))) Rc) := by
  obtain ⟨ι, G, l, r, i, j, hP, hQ, hX, hmeet, eL, eR, hi, hj⟩ := h
  obtain ⟨hL', hR'⟩ := map_letter_absorbRow (G := G) (p := p) (q := q) le_rfl le_rfl l r
  have hP' := absorbRow_isRow (G := G) le_rfl le_rfl (left_mem_Icc.2 hpq.le) hP
  have hQ' := absorbRow_isRow (G := G) le_rfl le_rfl (right_mem_Icc.2 hpq.le) hQ
  exact hasPieceMorphism_crossing (G := absorbGerm G le_rfl le_rfl)
    (l := absorbLeft G ++ l.map Sum.inl) (r := r.map Sum.inl ++ absorbRight G)
    (hp.trans_lt (hpq.trans_le hq)) hp hpq hq
    (absorb_meet le_rfl hpq le_rfl hp hq
      fun k => ⟨(hmeet k).1.trans_le hq, hp.trans_lt (hmeet k).2⟩)
    (Or.inl rfl) (by simpa [absorbRow] using hP') (by simpa [absorbRow] using hQ')
    (absorb_crossOnce hX) hi hj
    ((List.nil_append _).trans (hL'.trans eL))
    ((List.append_nil _).trans (hR'.trans eR))

/-- **A birth step is the coevaluation.** -/
theorem IsBirthStep.hasPieceMorphism (h : IsBirthStep E W p q T Lc Rc) (hp : a ≤ p)
    (hpq : p < q) (hq : q ≤ b) :
    HasPieceMorphism hθ E a b W L p q (Lc ++ ([] ++ Rc)) (Lc ++ ([(T, true), (T, false)] ++ Rc))
      (blockOp signedObj Lc (cupOp signedObj (t := (T, true)) (t' := (T, false))
        (η_ T (Tᘁ : V))) Rc) := by
  obtain ⟨ι, G, l, r, i, j, c, hP, hQ, hJ, hturn, hmeet, hW, hc, eL, eR, hi, hj⟩ := h
  obtain ⟨hL', hR'⟩ := map_letter_absorbRow (G := G) (p := p) (q := q) le_rfl le_rfl l r
  have hP' := absorbRow_isRow (G := G) le_rfl le_rfl (left_mem_Icc.2 hpq.le) hP
  have hQ' := absorbRow_isRow (G := G) le_rfl le_rfl (right_mem_Icc.2 hpq.le) hQ
  exact hasPieceMorphism_cup (G := absorbGerm G le_rfl le_rfl)
    (l := absorbLeft G ++ l.map Sum.inl) (r := r.map Sum.inl ++ absorbRight G)
    (hp.trans_lt (hpq.trans_le hq)) hp hpq hq
    (absorb_meet le_rfl hpq le_rfl hp hq
      fun k => ⟨(hmeet k).1.trans_le hq, hp.trans_lt (hmeet k).2⟩)
    (Or.inl rfl) (by simpa [absorbRow] using hP') (by simpa [absorbRow] using hQ') hW hc
    (absorb_joins hJ) hturn hi hj ((List.nil_append _).trans (hL'.trans eL))
    ((List.append_nil _).trans (hR'.trans eR))

/-- **A death step is the twisted evaluation.** -/
theorem IsDeathStep.hasPieceMorphism (h : IsDeathStep E W p q T Lc Rc) (hp : a ≤ p)
    (hpq : p < q) (hq : q ≤ b) :
    HasPieceMorphism hθ E a b W L p q (Lc ++ ([(T, true), (T, false)] ++ Rc)) (Lc ++ ([] ++ Rc))
      (blockOp signedObj Lc (capOp signedObj (t := (T, true)) (t' := (T, false))
        (DefectTQFT.evaluationTwisted θ T)) Rc) := by
  obtain ⟨ι, G, l, r, i, j, c, hP, hQ, hJ, hturn, hmeet, hW, hc, eL, eR, hi, hj⟩ := h
  obtain ⟨hL', hR'⟩ := map_letter_absorbRow (G := G) (p := p) (q := q) le_rfl le_rfl l r
  have hP' := absorbRow_isRow (G := G) le_rfl le_rfl (left_mem_Icc.2 hpq.le) hP
  have hQ' := absorbRow_isRow (G := G) le_rfl le_rfl (right_mem_Icc.2 hpq.le) hQ
  exact hasPieceMorphism_cap (G := absorbGerm G le_rfl le_rfl)
    (l := absorbLeft G ++ l.map Sum.inl) (r := r.map Sum.inl ++ absorbRight G)
    (hp.trans_lt (hpq.trans_le hq)) hp hpq hq
    (absorb_meet le_rfl hpq le_rfl hp hq
      fun k => ⟨(hmeet k).1.trans_le hq, hp.trans_lt (hmeet k).2⟩)
    (Or.inl rfl) (by simpa [absorbRow] using hP') (by simpa [absorbRow] using hQ') hW hc
    (absorb_joins hJ) hturn hi hj ((List.nil_append _).trans (hL'.trans eL))
    ((List.append_nil _).trans (hR'.trans eR))

end FurtherProofs.Orbifold

end
