import Canon.Kontsevich.LogTreePart.Logarithm
import Canon.Lemmas.ComparisonTheorems.StringLinkLog.SlidEnd
import Canon.Lemmas.FiniteTypeFoundations.QTangle.PresentedLinking
import Canon.Lemmas.Kontsevich.Bracketed.Logarithm
import Canon.Lemmas.Kontsevich.Bracketed.Places
import Canon.Lemmas.Kontsevich.Bracketed.Rebracket
import Canon.Lemmas.Kontsevich.Bracketed.StringLinkIntegralLog
import Canon.Lemmas.Kontsevich.Bracketed.StringLinkLogValues

/-!
# Tests for `Kontsevich.stringLinkIntegralLog`

For a group-like associator `Φ` over a field of characteristic zero:

* Every framed string link can have any parentheses on its ends. The logarithm is that of the
  integral of any of its diagrams with these parentheses, and the only series of connected diagrams
  whose exponential is the integral.
* The logarithm begins with the chords, with the linking numbers and half the framing numbers as
  coefficients.
* Deformations keep the logarithm, also when the ends slide along their lines without passing each
  other, and for strands in any position. The logarithm of the integral over the chords does not
  have this property: two strings that turn once around each other and a third one beside them are
  an example.
* The exponential of the logarithm takes products of string links to products.
* Vertical strands have the logarithm `0`, over any points and with any parentheses, as long as
  these are the same at the top and at the bottom. With other parentheses at the bottom, three
  vertical strands have a logarithm that begins with a tripod in degree `2`.
* The full twist of two strands has the chord between them with the sign of its crossings, also when
  the strands pause while they turn, so that their height is constant for a while.
* Modulo the diagrams with a cycle, the first term that is not zero is the value of the Milnor map
  on the longitudes, and the terms up to a degree determine the Milnor invariants up to a length and
  are determined by them.
* For string links in Morse position the terms of the logarithm, modulo the diagrams with a cycle,
  carry the same information as those of the logarithm of the integral over the chords,
  `Kontsevich.stringLinkIntegral`.
-/

namespace Kontsevich.StringLinkIntegralLogSanity

open ComparisonTheorems.StringLinkLog FiniteTypeFoundations Jacobi StrandChord TangleB
open FurtherNotions.BracketedIntegral

section Associator

variable {K : Type*} [Field K] [Algebra ℚ K] {Φ : CompletedChordAlgebra K (Fin 3)}
  (hΦ : IsAssociator K Φ) (hG : IsGroupLike Φ) {m : ℕ} {T T' : FramedParenthesizedTangleB m 0}
  {p p' : Fin m → ℝ} {D : QTangleDecomposition (Fin m)}

/-- **The logarithm, from any diagram.** -/
theorem stringLinkIntegralLog_eq_log (hD : IsDiagramOf D T) (hc : D.closed = fun _ => false) :
    stringLinkIntegralLog hΦ hG T = GradedCompletion.log (strandIntegral Φ D hc) := by
  rw [strandIntegral_eq, stringLinkIntegralLog_eq hΦ hG hD]

/-- **Every framed string link has a logarithm** for any parentheses on its ends, and a diagram with
these parentheses from which it is computed. -/
theorem exists_exp_stringLinkIntegralLog {L : FramedTangleB m 0} (hL : L.toTangleB.IsStringLink p)
    {u v : NonAssocWord Bool} (hu : Level.signList u = List.replicate m true)
    (hv : Level.signList v = List.replicate m true) :
    ∃ T : FramedParenthesizedTangleB m 0, T.toFramedTangleB = L ∧ T.topParen = u ∧ T.botParen = v ∧
      ∃ D hc, IsDiagramOf D T ∧
        GradedCompletion.exp (stringLinkIntegralLog hΦ hG T) = strandIntegral Φ D hc := by
  obtain ⟨T, hT, ht, hb⟩ := exists_toFramedTangleB_eq hL hu hv
  obtain ⟨D, hD⟩ := exists_isDiagramOf T
  have hc : D.closed = fun _ => false := funext (let ⟨_, _, _, hT, _⟩ := hD.1; hT.1)
  exact ⟨T, hT, ht, hb, D, hc, hD, by rw [((eq_stringLinkIntegralLog_iff hΦ hG).1 rfl).2,
    parenthesizedIntegral_eq hΦ hG hD, strandIntegral_eq]⟩

/-- **The logarithm is the only series of connected diagrams** whose exponential is the integral. -/
theorem eq_stringLinkIntegralLog_iff_exp
    (C : GradedCompletion (TangleSpace.degreePart K (fun _ : Fin m => SiteKind.interval))) :
    C = stringLinkIntegralLog hΦ hG T ↔
      (∀ n, GradedCompletion.component _ n C ∈ FurtherTheory.connectedPart K _) ∧
        GradedCompletion.exp C = parenthesizedIntegral hΦ hG T :=
  eq_stringLinkIntegralLog_iff hΦ hG

/-- **The first term** of the logarithm. The coefficient of the chord between two strands is half
the sum of the signs of their crossings in any diagram; the coefficient of the chord with both ends
on one strand is half the framing number of the strand. -/
theorem component_one_stringLinkIntegralLog (hD : IsDiagramOf D T) :
    GradedCompletion.component _ 1 (stringLinkIntegralLog hΦ hG T) =
      ∑ q : Fin m × Fin m with q.1 ≤ q.2, algebraMap ℚ K ((D.writhe q.1 q.2 : ℚ) / 2) •
        TangleSpace.of K _ (SmallDiagram.strandChord q.1 q.2) ∧
      ∀ i, T.framingNumber i = D.writhe i i := by
  rw [stringLinkIntegralLog_eq hΦ hG hD]
  refine ⟨?_, hD.1.framingNumber_eq_writhe⟩
  obtain ⟨⟨_, _, _, hT, _⟩, -⟩ := hD
  exact component_one_log_diagramIntegral hΦ hG hT.1

/-- **The logarithm is an invariant of deformations**, also of those in which the ends slide along
their lines without passing each other: only the order of the ends matters, not their places. -/
theorem stringLinkIntegralLog_eq_of_freeEndIsotopic (hT : T.toTangleB.IsStringLink p)
    (hT' : T'.toTangleB.IsStringLink p') (hp : ∀ i j, p i < p j ↔ p' i < p' j)
    (h : T.toFramedTangleB.FreeEndIsotopic T'.toFramedTangleB) (ht : T.topParen = T'.topParen)
    (hb : T.botParen = T'.botParen) :
    stringLinkIntegralLog hΦ hG T = stringLinkIntegralLog hΦ hG T' := by
  obtain ⟨D, hD⟩ := exists_isDiagramOf T
  rw [stringLinkIntegralLog_eq hΦ hG hD, stringLinkIntegralLog_eq hΦ hG
    (isDiagramOf_of_freeEndIsotopic hT hT' (fun i j => (hp i j).1) h ht hb hD)]

/-- **The places of the ends.** There are two framed string links in Morse position, with the
framing numbers zero and the same parentheses, of which one becomes the other when the ends of one
strand slide. They have the same logarithm, while the logarithms of their integrals over the chords
differ in degree `2`. -/
theorem exists_stringLinkIntegralLog_eq_and_log_stringLinkIntegral_ne :
    ∃ T T' : FramedParenthesizedTangleB 3 0, T.toFramedTangleB.FreeEndIsotopic T'.toFramedTangleB ∧
      T.topParen = T'.topParen ∧ T.botParen = T'.botParen ∧
      (T.toTangleB.IsStringLink ![1 / 8, 3 / 8, 1 / 2] ∧ T.toTangleB.IsMorse ∧
        ∀ i, T.framingNumber i = 0) ∧
      (T'.toTangleB.IsStringLink ![1 / 8, 3 / 8, 3 / 4] ∧ T'.toTangleB.IsMorse ∧
        ∀ i, T'.framingNumber i = 0) ∧
      stringLinkIntegralLog hΦ hG T = stringLinkIntegralLog hΦ hG T' ∧
      GradedCompletion.component _ 2 (GradedCompletion.log (stringLinkIntegral T.toTangleB 0)) ≠
        GradedCompletion.component _ 2
          (GradedCompletion.log (stringLinkIntegral T'.toTangleB 0)) := by
  have h {s : ℝ} (hs : s ∈ Set.Ioo (3 / 8 : ℝ) 1) := exists_toTangleB_eq_of_falls
    (falls_twistBeside hs) (isStringLink_twistBeside hs) (u := .of true * .of true * .of true)
    (v := .of true * .of true * .of true) rfl rfl
  have h1 : (1 / 2 : ℝ) ∈ Set.Ioo (3 / 8 : ℝ) 1 := by norm_num
  have h2 : (3 / 4 : ℝ) ∈ Set.Ioo (3 / 8 : ℝ) 1 := by norm_num
  obtain ⟨T, hT, hf, ht, hb⟩ := h h1
  obtain ⟨T', hT', hf', ht', hb'⟩ := h h2
  have hs := hT ▸ isStringLink_twistBeside h1
  have hs' := hT' ▸ isStringLink_twistBeside h2
  have hF := freeEndIsotopic_twistBeside h1 h2 hT hT' hf hf'
  rw [← ht'] at ht
  rw [← hb'] at hb
  refine ⟨T, T', hF, ht, hb, ⟨hs, hT ▸ isMorse_twistBeside h1, hf⟩,
    ⟨hs', hT' ▸ isMorse_twistBeside h2, hf'⟩,
    stringLinkIntegralLog_eq_of_freeEndIsotopic hΦ hG hs hs' (fun i j => ?_) hF ht hb, ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num
  · rw [hT, hT']
    exact component_two_log_stringLinkIntegral_twistBeside_ne h1 h2 (by norm_num)

/-- **Products.** The integral of a product of string links, `T₁` above `T₂`, is the product of the
integrals, if the parentheses between the two agree. -/
theorem exp_stringLinkIntegralLog_of_isProduct {T₁ T₂ : FramedParenthesizedTangleB m 0}
    (h : T₁.toFramedTangleB.IsProduct T₂.toFramedTangleB T.toFramedTangleB)
    (hT : T.toTangleB.IsStringLink p) (h₁ : T₁.toTangleB.IsStringLink p)
    (h₂ : T₂.toTangleB.IsStringLink p) (ht : T.topParen = T₁.topParen)
    (hm : T₁.botParen = T₂.topParen) (hb : T.botParen = T₂.botParen) :
    GradedCompletion.exp (stringLinkIntegralLog hΦ hG T) =
      GradedCompletion.exp (stringLinkIntegralLog hΦ hG T₁) *
        GradedCompletion.exp (stringLinkIntegralLog hΦ hG T₂) := by
  have e := fun T : FramedParenthesizedTangleB m 0 =>
    ((eq_stringLinkIntegralLog_iff (T := T) hΦ hG).1 rfl).2
  rw [e, e, e, parenthesizedIntegral_eq_mul hΦ hG h hT h₁ h₂ ht hm hb]

/-- **Vertical strands** with the zero framing have the logarithm `0`, over any points and with any
parentheses, the same at the top as at the bottom. -/
theorem stringLinkIntegralLog_verticalStrands {w h : ℝ} (hw : 0 < w) (hh : 0 < h)
    (hp : StrictMono p) (hpw : ∀ i, p i ∈ Set.Ioo (0 : ℝ) w)
    (hT : T.toTangleB = verticalStrands w h hw hh p hp.injective hpw)
    (hf : ∀ i, T.framingNumber i = 0) (hb : T.topParen = T.botParen) :
    stringLinkIntegralLog hΦ hG T = 0 :=
  stringLinkIntegralLog_of_verticalStrands hΦ hG hw hh hp hpw hT hf hb

/-- **The full twist** of two strands with the zero framing: its logarithm is the chord between the
strands, with the sign of the crossings. -/
theorem stringLinkIntegralLog_twoHelix {T : FramedParenthesizedTangleB 2 0} {h a : ℝ} (hh : 0 < h)
    (ha : Real.sin a = 0) {q : Bool} (hq : a = if q then -(2 * Real.pi) else 2 * Real.pi)
    (hT : T.toTangleB = twoHelix h hh a ha) (hf : ∀ i, T.framingNumber i = 0) :
    stringLinkIntegralLog hΦ hG T = (if q then 1 else -1 : ℤ) • chordSeries K :=
  stringLinkIntegralLog_of_presents_fullTwist hΦ hG
    (IsStringLinkDiagram.presents (by simpa using hf) (hT ▸ isStringLinkDiagram_twoHelix hh ha hq))

/-- **Level stretches.** A full twist whose strands keep their height for a while, so that the link
is not in Morse position, has the same logarithm. -/
theorem exists_stringLinkIntegralLog_pausedTwist :
    ∃ T : FramedParenthesizedTangleB 2 0, T.toTangleB.IsStringLink ![1 / 4, 3 / 4] ∧
      ¬ T.toTangleB.IsMorse ∧ (∀ i, T.framingNumber i = 0) ∧
        stringLinkIntegralLog hΦ hG T = -chordSeries K := by
  obtain ⟨L, hL, hf⟩ := exists_framed_pausedTwist
  have hs : L.toTangleB.IsStringLink ![1 / 4, 3 / 4] := hL ▸ isStringLink_twistAlong _
  obtain ⟨T, rfl, -⟩ := exists_exp_stringLinkIntegralLog hΦ hG hs (u := .of true * .of true)
    (v := .of true * .of true) rfl rfl
  refine ⟨T, hs, hL ▸ not_isMorse_pausedTwist, hf,
    (stringLinkIntegralLog_of_presents_fullTwist hΦ hG (q := false) ?_).trans (neg_one_zsmul _)⟩
  exact IsStringLinkDiagram.presents (by simpa using hf) (hL ▸ isStringLinkDiagram_pausedTwist)

end Associator

section Drinfeld

variable {K : Type*} [Field K] [CharZero K]
  {φ : GradedCompletion (FreeAlgebra.gradedPart K (Fin 2))}
  (hΦ : IsAssociator K (associatorOfSeries K φ)) (hG : IsGroupLike (associatorOfSeries K φ))
  {m : ℕ} {T T' : FramedParenthesizedTangleB m 0} {p p' : Fin m → ℝ}

/-- The word `+ (+ +)`, or `(+ +) +`. -/
def threeStrands (right : Bool) : NonAssocWord Bool :=
  if right then .of true * (.of true * .of true) else .of true * .of true * .of true

/-- The tripod on three strands. -/
noncomputable def tripod (K : Type*) [Field K] : TangleSpace K fun _ : Fin 3 => SiteKind.interval :=
  TangleSpace.of K _ (SmallDiagram.strandTripod (1 : Fin 3) 2 0)

/-- **Parentheses matter.** Three vertical strands with the zero framing and with the parentheses
`+ (+ +)` at the top and `(+ +) +` at the bottom have the logarithm of the associator, which begins
with a tripod in degree `2`. With the parentheses exchanged they have the opposite logarithm. -/
theorem component_two_stringLinkIntegralLog_verticalStrands
    (hφ : Associator.IsDrinfeldAssociator (1 : K) φ) {T : FramedParenthesizedTangleB 3 0}
    {p : Fin 3 → ℝ} {w h : ℝ} (hw : 0 < w) (hh : 0 < h) (hp : StrictMono p)
    (hpw : ∀ i, p i ∈ Set.Ioo (0 : ℝ) w)
    (hT : T.toTangleB = verticalStrands w h hw hh p hp.injective hpw)
    (hf : ∀ i, T.framingNumber i = 0) {right : Bool} (ht : T.topParen = threeStrands right)
    (hb : T.botParen = threeStrands !right) :
    GradedCompletion.component _ 2 (stringLinkIntegralLog hΦ hG T) =
      (if right then 24⁻¹ else -24⁻¹ : K) • tripod K ∧ tripod K ≠ 0 := by
  refine ⟨?_, fun h => smul_strandTripod_ne_zero K ((congrArg _ h).trans (smul_zero _))⟩
  have hD := presents_moveBrackets (!right) hf hw hh hp hpw hT
  cases right
  · exact (congrArg _ (stringLinkIntegralLog_eq hΦ hG ⟨hD, by rw [ht]; rfl, by rw [hb]; rfl⟩)).trans
      ((component_two_log_diagramIntegral_moveBrackets_true hφ).trans (neg_smul _ _).symm)
  · exact (congrArg _ (stringLinkIntegralLog_eq hΦ hG ⟨hD, by rw [ht]; rfl, by rw [hb]; rfl⟩)).trans
      (component_two_log_diagramIntegral_rebracket hφ)

/-- **The first Milnor invariants.** Let the longitudes of a string link with the framing numbers
zero have words `w j` of level `k` in the `k`-th term of the lower central series. Then the terms of
the logarithm below the degree `k` are combinations of diagrams with a cycle, and the tree map takes
the term of degree `k` to the value of the Milnor map on the words. -/
theorem treeMap_eq_milnorMap (hφ : Associator.IsDrinfeldAssociator (1 : K) φ)
    (hT : T.toTangleB.IsStringLink p) (hf : ∀ i, T.framingNumber i = 0)
    (hb : T.topParen = T.botParen) {k : ℕ} (hk : 1 ≤ k) {w : Fin m → FreeGroup (Fin m)}
    (hw : ∀ j, hT.IsZeroFramedLongitudeWord k j (w j))
    (hwk : ∀ j, w j ∈ (⊤ : Subgroup (FreeGroup (Fin m))).lowerCentralSeries (k - 1)) :
    (∀ n < k, GradedCompletion.component _ n (stringLinkIntegralLog hΦ hG T) ∈
        TangleSpace.cyclePart K _) ∧
      ∀ b : TangleSpace K fun _ : Fin m => SiteKind.asterisk,
        symmetrization K (List.finRange m) _ _ (List.nodup_finRange m) (fun _ _ => ⟨rfl, rfl⟩)
            (fun t ht => absurd (List.mem_finRange t) ht) b =
          GradedCompletion.component _ k (stringLinkIntegralLog hΦ hG T) →
        treeMap K m b = FreeGroup.milnorMap K k w := by
  obtain ⟨h1, h2⟩ := treeMap_component_stringLinkIntegralLog hΦ hG hφ hT hf hb hk hw hwk
  refine ⟨h1, fun b hb => ?_⟩
  rw [← h2, ← hb]
  exact congrArg _ ((Forest.strandSymm K m).symm_apply_apply b).symm

/-- **All Milnor invariants.** For two string links with the framing numbers zero and the same
parentheses on all ends the logarithms agree up to the degree `k`, modulo the diagrams with a cycle,
exactly when the Milnor invariants of length at most `k + 1` do. -/
theorem forall_sub_mem_cyclePart_iff (hφ : Associator.IsDrinfeldAssociator (1 : K) φ)
    (hT : T.toTangleB.IsStringLink p) (hT' : T'.toTangleB.IsStringLink p)
    (hf : ∀ i, T.framingNumber i = 0) (hf' : ∀ i, T'.framingNumber i = 0)
    (hb : T.topParen = T.botParen) (hb' : T'.topParen = T'.botParen) (h : T.topParen = T'.topParen)
    {k : ℕ} :
    (∀ n ≤ k, GradedCompletion.component _ n (stringLinkIntegralLog hΦ hG T) -
        GradedCompletion.component _ n (stringLinkIntegralLog hΦ hG T') ∈
          TangleSpace.cyclePart K _) ↔
      ∀ (I : List (Fin m)) (j : Fin m), I ≠ [] → I.length ≤ k →
        ∀ μ : ℤ, hT.IsMilnorInvariant I j μ ↔ hT'.IsMilnorInvariant I j μ :=
  forall_component_stringLinkIntegralLog_sub_mem_cyclePart_iff hΦ hG hφ hT hT' hf hf' hb hb' h

end Drinfeld

/-- **The integral over the chords.** For two string links in Morse position with the framing
numbers zero and the same parentheses on all ends the logarithms agree up to the degree `k`, modulo
the diagrams with a cycle, exactly when the logarithms of the integrals over the chords do. -/
theorem forall_sub_mem_cyclePart_iff_stringLinkIntegral
    {φ : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))}
    (hΦ : IsAssociator ℂ (associatorOfSeries ℂ φ)) (hG : IsGroupLike (associatorOfSeries ℂ φ))
    (hφ : Associator.IsDrinfeldAssociator (1 : ℂ) φ) {m : ℕ}
    {T T' : FramedParenthesizedTangleB m 0} {p : Fin m → ℝ} (hT : T.toTangleB.IsStringLink p)
    (hM : T.toTangleB.IsMorse) (hT' : T'.toTangleB.IsStringLink p) (hM' : T'.toTangleB.IsMorse)
    (hf : ∀ i, T.framingNumber i = 0) (hf' : ∀ i, T'.framingNumber i = 0)
    (hb : T.topParen = T.botParen) (hb' : T'.topParen = T'.botParen) (h : T.topParen = T'.topParen)
    {k : ℕ} :
    (∀ n ≤ k, GradedCompletion.component _ n (stringLinkIntegralLog hΦ hG T) -
        GradedCompletion.component _ n (stringLinkIntegralLog hΦ hG T') ∈
          TangleSpace.cyclePart ℂ _) ↔
      ∀ n ≤ k,
        GradedCompletion.component _ n (GradedCompletion.log (stringLinkIntegral T.toTangleB 0)) -
          GradedCompletion.component _ n
            (GradedCompletion.log (stringLinkIntegral T'.toTangleB 0)) ∈
          TangleSpace.cyclePart ℂ _ :=
  forall_component_stringLinkIntegralLog_sub_mem_iff_stringLinkIntegral hΦ hG hφ hT hM hT' hM'
    hf hf' hb hb' h

end Kontsevich.StringLinkIntegralLogSanity
