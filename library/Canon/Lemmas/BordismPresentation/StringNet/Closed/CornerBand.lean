import Canon.Lemmas.BordismPresentation.StringNet.Closed.WindowStrand
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Reading
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Square

/-!
# Parallel strands across a band

Strands from the bottom to the top of a square, each in a column of its own, have as value the
parallel strands of their line.

## Main definitions and results

* `BordismPresentation.StringNets.IsParallel`: the square holds parallel strands of a line.
* `BordismPresentation.StringNets.IsParallel.of_turnOn`: one strand.
* `BordismPresentation.StringNets.IsParallel.hcomp`: two squares side by side.
* `BordismPresentation.StringNets.IsParallel.isBandValue`: the reading of a band.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Autonomous
open _root_.BordismPresentation.StringNet
open scoped Manifold ComplexConjugate

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s}

/-- The square read by `h` has the line `T` on its bottom, its opposite on its top, and the value
of parallel strands. -/
def IsParallel (G : GraphData C S) (h : ℂ → S) (T : List (C × Bool)) : Prop :=
  IsSquareValue G h T [] (oppositeLine T) []
    (linePairing.cup (oppositeLine T) ≫
      castLine (by simp [revFlip, Function.comp_def, opposite_opposite]))

/-- A coevaluation across the square is a parallel strand: `x` and `x'` are the abscissae of its
ends on the bottom and on the top, and `a` is its colour on the bottom, outgoing. -/
theorem IsParallel.of_turnOn {G : GraphData C S} {h : ℂ → S} {x x' : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hx' : x' ∈ Ioo (0 : ℝ) 1) {a : C × Bool}
    (hv : HasValue G h unitSquare [⟨cond a.2 ⟨x, 0⟩ ⟨x', 1⟩, (a.1, true)⟩,
      ⟨cond a.2 ⟨x', 1⟩ ⟨x, 0⟩, (a.1, false)⟩] (turnOn (a.1, true))) :
    IsParallel G h [a] := by
  refine ⟨[⟨⟨x, 0⟩, a⟩], [], [⟨⟨x', 1⟩, opposite a⟩], [],
    ⟨List.pairwise_singleton _ _, List.Pairwise.nil, List.pairwise_singleton _ _,
      List.Pairwise.nil, by simpa using hx, by simp, by simpa using hx', by simp⟩,
    rfl, rfl, rfl, rfl, ?_⟩
  obtain ⟨A, b⟩ := a
  have hcup := turnOn_eq_cup A
  cases b
  · have h2 := hasValue_turn (G := G) (h := h) (Q := unitSquare)
      (U := [⟨⟨x', 1⟩, (A, true)⟩]) (V := [⟨⟨x, 0⟩, (A, false)⟩])
      (a := [(A, true)]) (b := [(A, false)]) rfl rfl (x := linePairing.cup [(A, false)]) (by
        erw [Category.comp_id]
        exact hcup ▸ hv)
    refine hasValue_congr h2 (by simp [opposite]) _ (by simp [opposite]) ?_
    refine (comp_castLine_heq _ _).trans ?_
    refine HEq.trans ?_ (comp_castLine_heq _ _).symm
    have key := linePairing.idv_flip (A, false) (L := [(A, false)] ++ [(A, true)]) rfl rfl rfl
    refine (heq_of_eq key).trans ?_
    exact comp_castLine_heq (linePairing.cup [opposite ((A, false) : C × Bool)]) rfl
  · exact hasValue_congr hv (by simp [opposite]) _ (by simp [opposite])
      ((heq_of_eq hcup).trans (comp_castLine_heq _ _).symm)

omit [PivotalCategoryB C] in
/-- A value placed in a word does not see equalities of the lists. -/
theorem inWord_value_heq {P P' W W' Y Y' L L' M M' : List (C × Bool)} (eP : P = P') (eW : W = W')
    (eY : Y = Y') (eL : L = L') (eM : M = M') (k : L = P ++ ([] ++ W)) (h : M = P ++ (Y ++ W))
    (k' : L' = P' ++ ([] ++ W')) (h' : M' = P' ++ (Y' ++ W'))
    {c : 𝟙_ C ⟶ lineObj L} {c' : 𝟙_ C ⟶ lineObj L'} (hc : HEq c c')
    {d : 𝟙_ C ⟶ lineObj Y} {d' : 𝟙_ C ⟶ lineObj Y'} (hd : HEq d d') :
    HEq (c ≫ inWord (o := lineLetter) P W k h d)
      (c' ≫ inWord (o := lineLetter) P' W' k' h' d') := by
  subst eP eW eY eL eM
  obtain rfl := eq_of_heq hc
  obtain rfl := eq_of_heq hd
  rfl

/-- Turning no legs from the end does not change a value. -/
theorem turn_nil_right {U L : List (C × Bool)} (h : L = U ++ []) (a : 𝟙_ C ⟶ lineObj L) :
    HEq (linePairing.turn U [] h rfl a) a := by
  have key := linePairing_isCyclic U [] h rfl a
  rw [LetterPairing.turn_nil] at key
  exact (comp_castLine_heq _ (show [] ++ U = L by simp [h])).symm.trans (heq_of_eq key)

/-- Bending no legs does not change a value. -/
theorem bend_nil_heq {V L : List (C × Bool)} (h : L = revFlip opposite [] ++ V)
    (a : 𝟙_ C ⟶ lineObj L) : HEq (linePairing.bend [] h a) a := by
  rw [LetterPairing.bend_nil]
  exact comp_castLine_heq a h

/-- Parallel strands of a line glued beside those of another are those of the two lines. -/
theorem parallel_glue (T₁ T₂ : List (C × Bool)) {X' M : List (C × Bool)} (eX : X' = [])
    (e₁ : revFlip opposite (oppositeLine T₁) ++ oppositeLine T₁ =
      T₁ ++ ([] ++ (oppositeLine T₁ ++ [])))
    (e₂ : revFlip opposite (oppositeLine T₂) ++ oppositeLine T₂ =
      T₂ ++ ([] ++ (oppositeLine T₂ ++ X')))
    (k : T₁ ++ ([] ++ (oppositeLine T₁ ++ [])) = T₁ ++ ([] ++ (oppositeLine T₁ ++ [])))
    (h : M = T₁ ++ ((T₂ ++ ([] ++ oppositeLine T₂)) ++ (oppositeLine T₁ ++ [])))
    (hb : X' ++ (T₂ ++ ([] ++ oppositeLine T₂)) =
      revFlip opposite [] ++ (T₂ ++ ([] ++ oppositeLine T₂)))
    (ht : T₂ ++ ([] ++ (oppositeLine T₂ ++ X')) = (T₂ ++ ([] ++ oppositeLine T₂)) ++ X') :
    HEq ((linePairing.cup (oppositeLine T₁) ≫ castLine e₁) ≫
        inWord (o := lineLetter) T₁ (oppositeLine T₁ ++ []) k h
          (linePairing.bend [] hb (linePairing.turn (T₂ ++ ([] ++ oppositeLine T₂)) X' ht rfl
            (linePairing.cup (oppositeLine T₂) ≫ castLine e₂))))
      (linePairing.cup (oppositeLine (T₁ ++ T₂))) := by
  subst eX
  have eT : revFlip opposite (oppositeLine T₁) = T₁ := linePairing.revFlip_revFlip' T₁
  have eo : oppositeLine (T₁ ++ T₂) = oppositeLine T₂ ++ oppositeLine T₁ := by simp
  rw [eo, linePairing.cup_append (oppositeLine T₂) (oppositeLine T₁) rfl
    (by simp [revFlip, List.append_assoc])]
  refine inWord_value_heq eT.symm (by simp)
    (by simp [revFlip, Function.comp_def, opposite_opposite])
    (by simp [eT]) (by simp [h, revFlip, Function.comp_def, opposite_opposite]) _ _ _ _
    (comp_castLine_heq _ _) ?_
  exact (bend_nil_heq _ _).trans ((turn_nil_right _ _).trans (comp_castLine_heq _ _))

/-- Parallel strands are read as the band value of their line. -/
theorem IsParallel.isBandValue {G : GraphData C S} {g : ℂ → S} {T : List (C × Bool)}
    (H : IsParallel G g T) :
    IsBandValue G g (oppositeLine T) T (linePairing.cup (oppositeLine T)) := by
  obtain ⟨Lb, Lr, Lt, Ll, hS, eb, er, et, el, hv⟩ := H
  obtain rfl : Lr = [] := List.map_eq_nil_iff.1 er
  obtain rfl : Ll = [] := List.map_eq_nil_iff.1 el
  refine ⟨Lb, Lt, by simpa using hS.isRimList, fun x hx => (hS.bottom x hx).1,
    fun x hx => (hS.top x hx).1, eb.trans (linePairing.revFlip_revFlip' T).symm, et, ?_⟩
  exact hasValue_congr hv (by simp) _ _ ((comp_castLine_heq _ _).trans (comp_castLine_heq _ _))

variable [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U U' : Set S} {h : ℂ → S}

/-- **Parallel strands side by side.** -/
theorem IsParallel.hcomp (G : ColouredGraph C σ U') (hd : IsEmbeddedDisc σ U h) {x₀ : ℝ}
    (h0 : 0 < x₀) (h1 : x₀ < 1) {T₁ T₂ : List (C × Bool)}
    (H₁ : IsParallel G.toGraphData (h ∘ stretchRe x₀ 0) T₁)
    (H₂ : IsParallel G.toGraphData (h ∘ stretchRe (1 - x₀) x₀) T₂) :
    IsParallel G.toGraphData h (T₁ ++ T₂) := by
  obtain ⟨eX, H⟩ := IsSquareValue.hcomp G hd h0 h1 H₁ H₂
  obtain ⟨Lb, Lr, Lt, Ll, hS, eb, er, et, el, hv⟩ := H
  have eo : oppositeLine (T₁ ++ T₂) = oppositeLine T₂ ++ oppositeLine T₁ := by simp
  refine ⟨Lb, Lr, Lt, Ll, hS, eb, er, et.trans eo.symm, el, ?_⟩
  refine hasValue_congr hv rfl _ _ ((comp_castLine_heq _ _).trans ?_)
  refine HEq.trans ?_ (comp_castLine_heq _ _).symm
  exact parallel_glue T₁ T₂ eX _ _ _ _ _ _

end BordismPresentation.StringNets
