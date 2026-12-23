import Canon.Kontsevich.LogTreePart
import Canon.Kontsevich.LogTreePart.Logarithm.Sanity
import Canon.Lemmas.FurtherTheory.LogTreeDegreeOne
import Canon.Lemmas.FurtherTheory.LogTreeStableRange
import Canon.Lemmas.RefinedNotions.LogTreePart
import Canon.FurtherNotions.TreeReduction.Sanity

/-!
# Tests for `Kontsevich.IsLogTreePart`

For a framed string link `T` with parentheses on its ends and a group-like associator `Φ`:

* For exactly one series `C` of connected diagrams with coloured legs `Z(T) = exp C`. The tree parts
  are the terms of this series, up to diagrams with a cycle.
* For exactly one series `C` of connected diagrams with coloured legs `Z(T)` is the symmetrization
  of `exp C`, where the product is disjoint union. Its first tree parts are those of `log Z(T)`.
* An element with free legs represents the tree part when its symmetrization is the term of
  `log Z(T)`, up to diagrams with a cycle. In every degree a combination of trees represents it.
* The tree part vanishes in degree `0`. In degree `1` it consists of the chords, with half the sum
  of the signs of the crossings as coefficients. With the framing numbers zero these are the Milnor
  invariants of length two.
* Deformations keep the tree parts, also when the ends slide along their lines without passing each
  other. Two strings that turn once around each other and a third one beside them have tree parts
  that do not depend on the place of the third one, unlike the logarithm of the integral over the
  chords.
* Vertical strands have no tree parts if the parentheses at the top and at the bottom are the same.
  With other parentheses at the bottom, three vertical strands have a tripod in degree `2`.
* The full twist of two strands has the chord between them in degree `1`, with the sign of its
  crossings, and no other tree parts. The product of a string link with itself has twice its tree
  parts.
* The first tree part that does not vanish is the value of the Milnor map on the longitudes, and the
  tree parts up to a degree are determined by the Milnor invariants up to a length and determine
  them.
* The logarithm for disjoint union of `χ⁻¹ Z(T)` represents the same tree parts below twice the
  first degree in which `Z(T)` has trees, but not in all degrees: that of the full twist has a tree
  in degree `3`. The two logarithms determine each other.
-/

noncomputable section

namespace Kontsevich.LogTreePartSanity

open FiniteTypeFoundations Jacobi FurtherNotions StrandChord
open GradedCompletion (component)
open TangleB (twoHelix verticalStrands)
open FurtherNotions.BracketedIntegral (chordSeries)
open StringLinkIntegralLogSanity

section Associator

variable {K : Type*} [Field K] [CharZero K] {Φ : CompletedChordAlgebra K (Fin 3)}
  (hΦ : IsAssociator K Φ) (hG : IsGroupLike Φ) {m n : ℕ} {T T' : FramedParenthesizedTangleB m 0}
  {p p' : Fin m → ℝ} {b : TangleSpace K (fun _ : Fin m => SiteKind.asterisk)}

/-- **The tree parts are the terms of `C` for `Z(T) = exp C`.** The integral `Z(T)` lies in the
algebra of diagrams on the strands, whose product is stacking, and `C` is a series of connected
diagrams with coloured legs, which the symmetrization map carries to a series in this algebra. There
is exactly one such `C`. -/
theorem exists_exp_eq_and_isLogTreePart_iff (T : FramedParenthesizedTangleB m 0) :
    ∃ C : GradedCompletion (TangleSpace.degreePart K (fun _ : Fin m => SiteKind.asterisk)),
      (∀ C', (∀ n, component _ n C' ∈ FurtherTheory.connectedPart K _) ∧
        GradedCompletion.exp (RefinedNotions.LogTreePart.symmetrizeSeries K m C') =
          parenthesizedIntegral hΦ hG T ↔ C' = C) ∧
      ∀ n b, IsLogTreePart hΦ hG T n b ↔ b - component _ n C ∈ TangleSpace.cyclePart K _ := by
  obtain ⟨C, hC, h⟩ := RefinedNotions.LogTreePart.existsUnique_exp_eq hΦ hG T
  exact ⟨C, fun C' => ⟨h C', fun h' => h' ▸ hC⟩,
    fun n b => RefinedNotions.LogTreePart.isLogTreePart_iff hΦ hG hC.1 hC.2⟩

/-- **The exponential for disjoint union.** If the exponential is taken in the algebra of diagrams
with coloured legs, whose product is disjoint union, there is exactly one series `C` of connected
diagrams, too, for which `Z(T)` is the symmetrization of `exp C`. The tree parts of `C` vanish below
a degree `k` exactly when those of `log Z(T)` do, and then they are the same below `2 k`. -/
theorem exists_symmetrizeSeries_exp_eq_and_isLogTreePart (T : FramedParenthesizedTangleB m 0) :
    ∃ C : GradedCompletion (TangleSpace.degreePart K (fun _ : Fin m => SiteKind.asterisk)),
      (∀ C', (∀ n, component _ n C' ∈ FurtherTheory.connectedPart K _) ∧
        RefinedNotions.LogTreePart.symmetrizeSeries K m (GradedCompletion.exp C') =
          parenthesizedIntegral hΦ hG T ↔ C' = C) ∧
      ∀ k, ((∀ n < k, IsLogTreePart hΦ hG T n 0) ↔
          ∀ n < k, component _ n C ∈ TangleSpace.cyclePart K _) ∧
        ((∀ n < k, IsLogTreePart hΦ hG T n 0) →
          ∀ n < 2 * k, IsLogTreePart hΦ hG T n (component _ n C)) := by
  obtain ⟨C, hC, h⟩ := RefinedNotions.LogTreePart.existsUnique_symmetrizeSeries_exp_eq hΦ hG T
  exact ⟨C, fun C' => ⟨h C', fun h' => h' ▸ hC⟩,
    RefinedNotions.LogTreePart.isLogTreePart_of_symmetrizeSeries_exp_eq hΦ hG hC.1 hC.2⟩

/-- **Representatives.** An element represents the tree part when its symmetrization is the term of
`log Z(T)`, up to diagrams with a cycle. -/
theorem isLogTreePart_iff_symmetrization : IsLogTreePart hΦ hG T n b ↔
    symmetrization K (List.finRange m) _ _ (List.nodup_finRange m) (fun _ _ => ⟨rfl, rfl⟩)
        (fun t ht => absurd (List.mem_finRange t) ht) b -
      component _ n (stringLinkIntegralLog hΦ hG T) ∈ TangleSpace.cyclePart K _ :=
  TreeReductionSanity.mkQ_eq_treeReduction_iff b

/-- **Trees.** In every degree a combination of trees represents the tree part. -/
theorem exists_isTree_isLogTreePart (T : FramedParenthesizedTangleB m 0) (n : ℕ) :
    ∃ b ∈ Submodule.span K {x | ∃ D : TangleDiagram (Fin m), D.IsTree ∧ x = .of K _ D},
      IsLogTreePart hΦ hG T n b := by
  have hle : FurtherTheory.connectedPart K _ ≤ Submodule.span K {x | ∃ D : TangleDiagram (Fin m),
      D.IsTree ∧ x = .of K _ D} ⊔ TangleSpace.cyclePart K (fun _ => SiteKind.asterisk) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨D, hD, rfl⟩
    by_cases hc : D.graph.HasCycle
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨D, hc, rfl⟩)
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨D, ⟨hD, hc⟩, rfl⟩)
  obtain ⟨b, hb, c, hc, h⟩ := Submodule.mem_sup.1 <| hle <| strandSymm_symm_mem_connectedPart <|
    ((eq_stringLinkIntegralLog_iff_exp hΦ hG (T := T) _).1 rfl).1 n
  refine ⟨b, hb, ?_⟩
  rw [IsLogTreePart, treeReduction_eq_mkQ, ← h, Submodule.mkQ_apply, Submodule.Quotient.eq]
  simpa using hc

/-- The symmetrization of a chord is the chord on the strands, up to diagrams with a cycle. -/
private theorem symmetrization_strandChord_sub_mem (i j : Fin m) :
    symmetrization K (List.finRange m) _ _ (List.nodup_finRange m) (fun _ _ => ⟨rfl, rfl⟩)
        (fun t ht => absurd (List.mem_finRange t) ht)
        (.of K (fun _ => SiteKind.asterisk) (SmallDiagram.strandChord i j)) -
      .of K (fun _ => SiteKind.interval) (SmallDiagram.strandChord i j) ∈
        TangleSpace.cyclePart K _ := by
  have hd : (SmallDiagram.strandChord i j).degree = 1 := by
    change (Fintype.card Empty + Fintype.card (Fin 2)) / 2 = 1
    simp
  have hz := GradedCompletion.component_ofHomogeneous_self (𝒜 := TangleSpace.degreePart K
    (fun _ : Fin m => SiteKind.interval)) 1 ⟨.of K _ (SmallDiagram.strandChord i j),
      Submodule.subset_span ⟨_, hd, rfl⟩⟩
  have h := (TreeReductionSanity.mkQ_eq_treeReduction_iff _).1
    (TreeReductionSanity.treeReduction_of_connected (SmallDiagram.strandChord_isTree i j).1 hz).symm
  rwa [hz] at h

/-- **Degree zero.** -/
theorem isLogTreePart_zero_iff : IsLogTreePart hΦ hG T 0 b ↔ b ∈ TangleSpace.cyclePart K _ := by
  rw [IsLogTreePart, treeReduction_eq_zero_iff.2, Submodule.Quotient.mk_eq_zero]
  rw [stringLinkIntegralLog, GradedCompletion.component_zero_log]
  exact zero_mem _

/-- **Degree one.** The chord between two strands has half the sum of the signs of their crossings
in any diagram as its coefficient, and the chord with both ends on one strand half the framing
number. -/
theorem isLogTreePart_one {D : QTangleDecomposition (Fin m)} (hD : IsDiagramOf D T) :
    IsLogTreePart hΦ hG T 1 (∑ q : Fin m × Fin m with q.1 ≤ q.2,
        algebraMap ℚ K ((D.writhe q.1 q.2 : ℚ) / 2) •
          .of K _ (SmallDiagram.strandChord q.1 q.2)) ∧ ∀ i, T.framingNumber i = D.writhe i i := by
  obtain ⟨h, hf⟩ := component_one_stringLinkIntegralLog hΦ hG hD
  refine ⟨(isLogTreePart_iff_symmetrization hΦ hG).2 ?_, hf⟩
  rw [h, map_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun q _ => ?_
  rw [map_smul, ← smul_sub]
  exact Submodule.smul_mem _ _ (symmetrization_strandChord_sub_mem q.1 q.2)

/-- **Deformations** keep the tree parts, also when the ends slide along their lines without passing
each other. -/
theorem isLogTreePart_iff_of_freeEndIsotopic (hT : T.toTangleB.IsStringLink p)
    (hT' : T'.toTangleB.IsStringLink p') (hp : ∀ i j, p i < p j ↔ p' i < p' j)
    (h : T.toFramedTangleB.FreeEndIsotopic T'.toFramedTangleB) (ht : T.topParen = T'.topParen)
    (hb : T.botParen = T'.botParen) : IsLogTreePart hΦ hG T n b ↔ IsLogTreePart hΦ hG T' n b := by
  rw [IsLogTreePart, stringLinkIntegralLog_eq_of_freeEndIsotopic hΦ hG hT hT' hp h ht hb]
  rfl

/-- **The places of the ends.** Two strings turn once around each other, and a third one runs beside
them. All tree parts stay the same when the third string moves away from the others, while the
logarithm of the integral over the chords changes in degree `2`. -/
theorem exists_isLogTreePart_iff_and_log_stringLinkIntegral_ne :
    ∃ T T' : FramedParenthesizedTangleB 3 0, T.toFramedTangleB.FreeEndIsotopic T'.toFramedTangleB ∧
      (T.toTangleB.IsStringLink ![1 / 8, 3 / 8, 1 / 2] ∧ T.toTangleB.IsMorse) ∧
      (T'.toTangleB.IsStringLink ![1 / 8, 3 / 8, 3 / 4] ∧ T'.toTangleB.IsMorse) ∧
      (∀ n b, IsLogTreePart hΦ hG T n b ↔ IsLogTreePart hΦ hG T' n b) ∧
      component _ 2 (GradedCompletion.log (stringLinkIntegral T.toTangleB 0)) ≠
        component _ 2 (GradedCompletion.log (stringLinkIntegral T'.toTangleB 0)) := by
  obtain ⟨T, T', hF, -, -, ⟨h, hM, -⟩, ⟨h', hM', -⟩, he, hne⟩ :=
    exists_stringLinkIntegralLog_eq_and_log_stringLinkIntegral_ne hΦ hG
  exact ⟨T, T', hF, ⟨h, hM⟩, ⟨h', hM'⟩, fun n b => by rw [IsLogTreePart, he]; rfl, hne⟩

/-- **Vertical strands** with the framing numbers zero and the same parentheses on all ends have no
tree parts. -/
theorem isLogTreePart_verticalStrands {w h : ℝ} (hw : 0 < w) (hh : 0 < h) (hp : StrictMono p)
    (hpw : ∀ i, p i ∈ Set.Ioo (0 : ℝ) w)
    (hT : T.toTangleB = verticalStrands w h hw hh p hp.injective hpw)
    (hf : ∀ i, T.framingNumber i = 0) (hb : T.topParen = T.botParen) :
    IsLogTreePart hΦ hG T n 0 := by
  rw [IsLogTreePart, stringLinkIntegralLog_verticalStrands hΦ hG hw hh hp hpw hT hf hb,
    treeReduction_eq_zero_iff.2 (by simp), Submodule.Quotient.mk_zero]

/-- **The full twist** of two strands has the chord between them in degree `1`, with the sign of the
crossings, and no other tree parts. -/
theorem isLogTreePart_twoHelix {T : FramedParenthesizedTangleB 2 0} {h a : ℝ} (hh : 0 < h)
    (ha : Real.sin a = 0) {q : Bool} (hq : a = if q then -(2 * Real.pi) else 2 * Real.pi)
    (hT : T.toTangleB = twoHelix h hh a ha) (hf : ∀ i, T.framingNumber i = 0) (n : ℕ) :
    IsLogTreePart hΦ hG T n
        (if n = 1 then (if q then 1 else -1 : ℤ) • .of K _ (SmallDiagram.strandChord 0 1) else 0) ∧
      ¬ IsLogTreePart hΦ hG T 1 0 := by
  have hc : component _ 1 (chordSeries K) = .of K _ (SmallDiagram.strandChord 0 1) :=
    GradedCompletion.component_ofHomogeneous_self 1 _
  have hlog := stringLinkIntegralLog_twoHelix hΦ hG hh ha hq hT hf
  refine ⟨(isLogTreePart_iff_symmetrization hΦ hG).2 ?_, fun h => ?_⟩
  · rw [hlog, map_zsmul]
    by_cases hn : n = 1
    · subst hn
      rw [if_pos rfl, hc, map_zsmul, ← smul_sub]
      exact zsmul_mem (symmetrization_strandChord_sub_mem 0 1) _
    · rw [if_neg hn, chordSeries, GradedCompletion.component_ofHomogeneous, if_neg hn]
      simp
  · rw [isLogTreePart_iff_symmetrization, map_zero, zero_sub, neg_mem_iff, hlog, map_zsmul, hc] at h
    have h1 := TangleSpace.legCount_eq_zero_of_mem_cyclePart K _ (fun _ => 1) h
    have h2 : TangleSpace.legCount K (fun _ : Fin 2 => SiteKind.interval) (fun _ => 1)
        (.of K _ (SmallDiagram.strandChord 0 1)) = 1 := by
      rw [TangleSpace.legCount_of, if_pos (by rfl)]
    rw [map_zsmul, h2] at h1
    cases q <;> simp at h1

/-- **The product of a string link with itself** has twice its tree parts. -/
theorem isLogTreePart_two_smul
    (h : T.toFramedTangleB.IsProduct T.toFramedTangleB T'.toFramedTangleB)
    (hT : T.toTangleB.IsStringLink p) (hT' : T'.toTangleB.IsStringLink p)
    (ht : T'.topParen = T.topParen) (hm : T.botParen = T.topParen) (hb : T'.botParen = T.botParen)
    (hx : IsLogTreePart hΦ hG T n b) : IsLogTreePart hΦ hG T' n ((2 : K) • b) := by
  have h0 : component _ 0 (parenthesizedIntegral hΦ hG T) = 1 := by
    rw [← ((eq_stringLinkIntegralLog_iff_exp hΦ hG (T := T) _).1 rfl).2,
      GradedCompletion.component_zero_exp]
  have h2 : stringLinkIntegralLog hΦ hG T' =
      stringLinkIntegralLog hΦ hG T + stringLinkIntegralLog hΦ hG T := by
    rw [stringLinkIntegralLog, FurtherNotions.BracketedIntegral.parenthesizedIntegral_eq_mul hΦ hG h hT'
      hT hT ht hm hb, GradedCompletion.log_mul h0 h0 (Commute.refl _)]
    rfl
  rw [isLogTreePart_iff_symmetrization] at hx ⊢
  rw [h2, map_add, ← two_smul K (component _ n _), map_smul, ← smul_sub]
  exact Submodule.smul_mem _ _ hx

end Associator

section Drinfeld

variable {K : Type*} [Field K] [CharZero K]
  {φ : GradedCompletion (FreeAlgebra.gradedPart K (Fin 2))}
  (hΦ : IsAssociator K (associatorOfSeries K φ)) (hG : IsGroupLike (associatorOfSeries K φ))
  {m : ℕ} {T T' : FramedParenthesizedTangleB m 0} {p : Fin m → ℝ}

/-- **Parentheses matter.** Three vertical strands with the zero framing and with the parentheses
`+ (+ +)` at the top and `(+ +) +` at the bottom have the tree part of the associator, a tripod in
degree `2`. -/
theorem isLogTreePart_two_verticalStrands (hφ : Associator.IsDrinfeldAssociator (1 : K) φ)
    {T : FramedParenthesizedTangleB 3 0} {p : Fin 3 → ℝ} {w h : ℝ} (hw : 0 < w) (hh : 0 < h)
    (hp : StrictMono p) (hpw : ∀ i, p i ∈ Set.Ioo (0 : ℝ) w)
    (hT : T.toTangleB = verticalStrands w h hw hh p hp.injective hpw)
    (hf : ∀ i, T.framingNumber i = 0) (ht : T.topParen = .of true * (.of true * .of true))
    (hb : T.botParen = .of true * .of true * .of true) :
    IsLogTreePart hΦ hG T 2
        ((24⁻¹ : K) • .of K _ (SmallDiagram.strandTripod (1 : Fin 3) 2 0)) ∧
      ¬ IsLogTreePart hΦ hG T 2 0 := by
  have h := (component_two_stringLinkIntegralLog_verticalStrands hΦ hG hφ hw hh hp hpw hT hf
    (right := true) ht hb).1
  rw [if_pos rfl] at h
  refine ⟨(isLogTreePart_iff_symmetrization hΦ hG).2 ?_, fun h0 => ?_⟩
  · rw [h, map_smul, ← smul_sub, tripod, symmetrization_of_of_numLegs_le_one _ _ _ _ _ _ _ _
      (by decide), sub_self, smul_zero]
    exact zero_mem _
  · rw [isLogTreePart_iff_symmetrization, map_zero, zero_sub, neg_mem_iff, h] at h0
    exact Published3.of_strandTripod_notMem_cyclePart (by decide) (by decide) (by decide)
      ((Submodule.smul_mem_iff _ (by norm_num)).1 h0)

/-- **The first Milnor invariants.** Let the longitudes of a string link with the framing numbers
zero have words `w j` of level `k` in the `k`-th term of the lower central series. Then there are no
tree parts below the degree `k`, and the tree map takes the tree part of degree `k` to the value of
the Milnor map on the words. -/
theorem treeMap_eq_milnorMap (hφ : Associator.IsDrinfeldAssociator (1 : K) φ)
    (hT : T.toTangleB.IsStringLink p) (hf : ∀ i, T.framingNumber i = 0)
    (hb : T.topParen = T.botParen) {k : ℕ} (hk : 1 ≤ k) {w : Fin m → FreeGroup (Fin m)}
    (hw : ∀ j, hT.IsZeroFramedLongitudeWord k j (w j))
    (hwk : ∀ j, w j ∈ (⊤ : Subgroup (FreeGroup (Fin m))).lowerCentralSeries (k - 1)) :
    (∀ n < k, IsLogTreePart hΦ hG T n 0) ∧
      ∀ b, IsLogTreePart hΦ hG T k b → treeMap K m b = FreeGroup.milnorMap K k w := by
  obtain ⟨h1, h2⟩ := BracketedIntegral.treeMap_component_stringLinkIntegralLog hΦ hG hφ hT hf hb hk
    hw hwk
  refine ⟨fun n hn => ?_, fun b hb => ?_⟩
  · rw [isLogTreePart_iff_symmetrization, map_zero, zero_sub, neg_mem_iff]
    exact h1 n hn
  · rw [IsLogTreePart, treeReduction_eq_mkQ, Submodule.mkQ_apply, Submodule.Quotient.eq] at hb
    rw [← h2]
    exact treeMap_eq_of_sub_mem_cyclePart K m hb

/-- **The linking matrix.** Let a string link have the framing numbers zero and the same parentheses
on all ends. Half the sum of the chords between two strands, with the Milnor invariants of length
two as coefficients, represents its tree part of degree `1`. -/
theorem isLogTreePart_one_of_isMilnorInvariant
    (hφ : Associator.IsDrinfeldAssociator (1 : K) φ) (hT : T.toTangleB.IsStringLink p)
    (hM : T.toTangleB.IsMorse) (hf : ∀ i, T.framingNumber i = 0) (hb : T.topParen = T.botParen)
    {l : Fin m → Fin m → ℤ} (hl : ∀ i j, hT.IsMilnorInvariant [i] j (l i j)) :
    IsLogTreePart hΦ hG T 1
      ((1 / 2 : K) • ∑ i, ∑ j, (l i j : K) • .of K _ (SmallDiagram.strandChord i j)) := by
  choose w hw using hT.exists_isZeroFramedLongitudeWord 1
  have hl' : ∀ i j, (l i j : K) = FreeLieAlgebra.genCoeff K i (FreeGroup.lieClass K 1 (w j)) :=
    fun i j => by
      rw [(hl i j).eq_wordCoeff hM le_rfl hw, FreeGroup.intCast_wordCoeffL_singleton_magnus]
  have h := treeReduction_eq_mkQ (n := 1) (z := stringLinkIntegralLog hΦ hG T)
  have h1 := FurtherTheory.LogTree.sub_half_sum_strandChord_mem_cyclePart
    (BracketedIntegral.strandSymm_symm_mem_degreePart
      (GradedCompletion.component_mem 1 (stringLinkIntegralLog hΦ hG T)))
    ((treeMap_eq_milnorMap hΦ hG hφ hT hf hb le_rfl hw fun _ => Subgroup.mem_top _).2 _ h.symm)
  simp only [← hl'] at h1
  rw [IsLogTreePart, h, Submodule.mkQ_apply, eq_comm, Submodule.Quotient.eq]
  exact h1

/-- **All Milnor invariants.** Two string links with the framing numbers zero and the same
parentheses on all ends have the same tree parts up to the degree `k` exactly when they have the
same Milnor invariants of length at most `k + 1`. -/
theorem forall_isLogTreePart_iff_isMilnorInvariant (hφ : Associator.IsDrinfeldAssociator (1 : K) φ)
    (hT : T.toTangleB.IsStringLink p) (hT' : T'.toTangleB.IsStringLink p)
    (hf : ∀ i, T.framingNumber i = 0) (hf' : ∀ i, T'.framingNumber i = 0)
    (hb : T.topParen = T.botParen) (hb' : T'.topParen = T'.botParen) (h : T.topParen = T'.topParen)
    {k : ℕ} :
    (∀ n ≤ k, ∀ b, IsLogTreePart hΦ hG T n b ↔ IsLogTreePart hΦ hG T' n b) ↔
      ∀ (I : List (Fin m)) (j : Fin m), I ≠ [] → I.length ≤ k →
        ∀ μ : ℤ, hT.IsMilnorInvariant I j μ ↔ hT'.IsMilnorInvariant I j μ := by
  rw [← forall_sub_mem_cyclePart_iff hΦ hG hφ hT hT' hf hf' hb hb' h]
  refine forall₂_congr fun n _ => ?_
  rw [← treeReduction_eq_treeReduction_iff]
  refine ⟨fun H => ?_, fun H b => ?_⟩
  · obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _
      (treeReduction (stringLinkIntegralLog hΦ hG T) n)
    exact hb.symm.trans ((H b).1 hb)
  · rw [IsLogTreePart, H]
    rfl

end Drinfeld

section DisjointUnion

variable {Φ : CompletedChordAlgebra ℂ (Fin 3)} (hΦ : IsAssociator ℂ Φ) (hG : IsGroupLike Φ)

/-- The integral begins with the empty diagram. -/
private theorem component_zero_parenthesizedIntegral {m : ℕ} (T : FramedParenthesizedTangleB m 0) :
    component _ 0 (parenthesizedIntegral hΦ hG T) = 1 := by
  rw [← ((eq_stringLinkIntegralLog_iff_exp hΦ hG (T := T) _).1 rfl).2,
    GradedCompletion.component_zero_exp]

/-- **The logarithm for disjoint union.** Let the series `z` of diagrams with free legs represent
`χ⁻¹ Z(T)` modulo diagrams with a cycle, and let `Z(T)` have no trees in the degrees from `1` to
`k - 1`. Then the logarithm of `z` for disjoint union represents the tree parts of `log Z(T)` in the
degrees from `1` to `2k - 1`. -/
theorem isLogTreePart_component_log_of_lt_two_mul {m : ℕ} {T : FramedParenthesizedTangleB m 0}
    {z : GradedCompletion (TangleSpace.degreePart ℂ (fun _ : Fin m => SiteKind.asterisk))}
    (hz0 : component _ 0 z = 1) (hz : ∀ n, Submodule.Quotient.mk (component _ n z) =
      treeReduction (parenthesizedIntegral hΦ hG T) n) {k : ℕ}
    (hk : ∀ n, 0 < n → n < k → treeReduction (parenthesizedIntegral hΦ hG T) n = 0) {d : ℕ}
    (hd0 : 0 < d) (hd : d < 2 * k) :
    IsLogTreePart hΦ hG T d (component _ d (GradedCompletion.log z)) :=
  (isLogTreePart_iff_symmetrization hΦ hG).2 <|
    FurtherTheory.LogTree.symmEquiv_component_log_sub_mem_of_lt_two_mul
      (component_zero_parenthesizedIntegral hΦ hG T)
      (fun n h0 h => treeReduction_eq_zero_iff.1 (hk n h0 h)) hz0
      (fun n => (TreeReductionSanity.mkQ_eq_treeReduction_iff _).1 (hz n)) hd0 hd

open FurtherTheory.LogTree in
/-- **The two logarithms determine each other.** One bijection of the series of diagrams with free
legs, the same for all string links, carries the tree parts of `log Z(T)` to the logarithm for
disjoint union of `χ⁻¹ Z(T)`. In every degree it adds an expression in the terms of lower degree. -/
theorem exists_bijOn_forall_isLogTreePart_iff (m : ℕ) :
    ∃ F : GradedCompletion (TangleSpace.degreePart ℂ (fun _ : Fin m => SiteKind.asterisk)) →
        GradedCompletion (TangleSpace.degreePart ℂ (fun _ : Fin m => SiteKind.asterisk)),
      Set.BijOn F {x | component _ 0 x = 0} {x | component _ 0 x = 0} ∧
      (∀ x y, component _ 0 x = 0 → component _ 0 y = 0 → ∀ d,
        (∀ n < d, component _ n x - component _ n y ∈ TangleSpace.cyclePart ℂ _) →
          component _ d (F x) - component _ d x - (component _ d (F y) - component _ d y) ∈
            TangleSpace.cyclePart ℂ _) ∧
      ∀ (T : FramedParenthesizedTangleB m 0)
        (x z : GradedCompletion (TangleSpace.degreePart ℂ (fun _ : Fin m => SiteKind.asterisk))),
        component _ 0 x = 0 → component _ 0 z = 1 →
        (∀ n, Submodule.Quotient.mk (component _ n z) =
          treeReduction (parenthesizedIntegral hΦ hG T) n) →
        ∀ k, (∀ n ≤ k, IsLogTreePart hΦ hG T n (component _ n x)) ↔
          ∀ n ≤ k, component _ n (F x) - component _ n (GradedCompletion.log z) ∈
            TangleSpace.cyclePart ℂ _ := by
  refine ⟨changeLog m, bijOn_changeLog,
    fun x y hx hy d h => component_changeLog_sub_sub_mem hx hy h, fun T x z hx hz0 hz k => ?_⟩
  rw [← forall_symmEquiv_sub_mem_iff_changeLog (component_zero_parenthesizedIntegral hΦ hG T) hx hz0
    fun n => (TreeReductionSanity.mkQ_eq_treeReduction_iff _).1 (hz n)]
  exact forall₂_congr fun n _ => isLogTreePart_iff_symmetrization hΦ hG

/-- **The two logarithms differ.** For the full twist of two strands the logarithm for disjoint
union has a tree in degree `3`, and `log Z(T)` has none. -/
theorem not_isLogTreePart_component_three_log {T : FramedParenthesizedTangleB 2 0} {h a : ℝ}
    (hh : 0 < h) (ha : Real.sin a = 0) {q : Bool}
    (hq : a = if q then -(2 * Real.pi) else 2 * Real.pi) (hT : T.toTangleB = twoHelix h hh a ha)
    (hf : ∀ i, T.framingNumber i = 0)
    {z : GradedCompletion (TangleSpace.degreePart ℂ (fun _ : Fin 2 => SiteKind.asterisk))}
    (hz0 : component _ 0 z = 1) (hz : ∀ n, Submodule.Quotient.mk (component _ n z) =
      treeReduction (parenthesizedIntegral hΦ hG T) n) :
    ¬ IsLogTreePart hΦ hG T 3 (component _ 3 (GradedCompletion.log z)) := by
  have hlog := stringLinkIntegralLog_twoHelix hΦ hG hh ha hq hT hf
  intro h
  -- the logarithm for stacking has no term of degree three
  rw [IsLogTreePart, treeReduction_eq_zero_iff.2, Submodule.Quotient.mk_eq_zero] at h
  · have h0 := treeMap_eq_of_sub_mem_cyclePart ℂ 2 (y := 0) (by rwa [sub_zero])
    rw [map_zero, FurtherTheory.treeMap_component_log hz0 (by norm_num)] at h0
    -- the integral is the exponential of the chord
    have h3 : component _ 3 (parenthesizedIntegral hΦ hG T) =
        ((if q then 1 else -1 : ℂ) / 6) • .of ℂ _ (SmallDiagram.strandChord 0 1) ^ 3 := by
      rw [← ((eq_stringLinkIntegralLog_iff_exp hΦ hG (T := T) _).1 rfl).2, hlog, chordSeries,
        ← map_zsmul, GradedCompletion.component_exp_ofHomogeneous_one]
      cases q
      · simp [Nat.factorial, neg_div, Odd.neg_pow (n := 3) (by decide)]
      · simp [Nat.factorial]
    have h4 := hz 3
    rw [treeReduction_eq_mkQ, Submodule.mkQ_apply, Submodule.Quotient.eq] at h4
    rw [treeMap_eq_of_sub_mem_cyclePart ℂ 2 h4,
      FurtherTheory.ThreeChords.treeMap_of_symmetrization_eq_chord_pow_three
        (((Forest.strandSymm ℂ 2).apply_symm_apply _).trans h3)] at h0
    refine smul_ne_zero ?_ FurtherTheory.ThreeChords.treeMap_mixedHTree_ne_zero h0
    cases q <;> norm_num
  · rw [hlog, map_zsmul, chordSeries, GradedCompletion.component_ofHomogeneous]
    simp

end DisjointUnion

end Kontsevich.LogTreePartSanity

end
