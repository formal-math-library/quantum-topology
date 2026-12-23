/-
Changing the almost complex structure of a diagram through finitely many walls.
-/
import Canon.Lemmas.BorderedFloer.CountModule.Convolution
import Canon.Lemmas.BorderedFloer.CountModule.Triangular
import Canon.Lemmas.BorderedFloer.Boundedness.ProvincialOrder

/-!
# Invariance under a change of the almost complex structure

Along a generic path of structures the counts of any finitely many sequences of sets of chords
change only at finitely many moments, the walls, where a curve of index zero appears.  It goes from
one generator to another one by a provincial step when it has no chords, so one plus the count of
these curves satisfies the identity of a morphism at the given sequences and is triangular.  The
convolutions along the path keep both properties, and as every value of a boundary involves only
finitely many values of the family, a limit over the finite sets of sequences gives one triangular
family that is a morphism at all sequences.

## Main results

* `BorderedFloer.isProvincialStep_of_ne`: curves between two generators give provincial steps.
* `BorderedFloer.isHomotopyEquivalent_of_walls`: the equivalence.
-/

open scoped Manifold
open Set Filter

noncomputable section

namespace BorderedFloer

open AnalyticBorderedDiagram FloerAnalysis IndexAdditivity MatchedAlgebra

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- A positive domain between different generators that vanishes near the puncture is a provincial
step. -/
theorem isProvincialStep_of_ne {x y : H.Generator} (hxy : x ≠ y) {n : H.Surface → ℤ}
    (hn : Boundedness.IsPositiveDomain H x y n)
    (hprov : ∀ a ∈ H.endChart.source \ H.alphaSet, n a = 0) :
    Boundedness.IsProvincialStep H x y := by
  classical
  refine ⟨n, hn, hprov, ?_⟩
  by_contra! h0
  refine hxy ?_
  have key : ∀ p ∈ H.alphaSet ∩ H.betaSet, p ∈ x.1 ↔ p ∈ y.1 := fun p hp => by
    obtain ⟨Ψ, hΨ, hax, he⟩ := hn.corners p hp
    have hc := CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax
    have hq : ∀ j, n (quadrantPoint (CornerChart.onUniv Ψ) j) = 0 := fun j =>
      h0 _ (hc.cornerSet_subset j ⟨_, CornerChart.middle_mem_sector j, rfl⟩).2
    simp only [CornerChart.alternatingSum, hq, sub_zero, add_zero] at he
    by_cases h₁ : p ∈ x.1 <;> by_cases h₂ : p ∈ y.1 <;> simp [h₁, h₂] at he ⊢
  have hsub : ∀ z : H.Generator, ∀ p ∈ z.1, p ∈ H.alphaSet ∩ H.betaSet :=
    fun z p hp => ⟨(z.2.1 hp).1.1, (z.2.1 hp).2⟩
  exact Subtype.ext (Set.ext fun p =>
    ⟨fun h => (key p (hsub x p h)).1 h, fun h => (key p (hsub y p h)).2 h⟩)

/-- The pairs along a chain let both of its parts be chains. -/
theorem IsChordChain.of_append : ∀ {a b : List (Finset (Fin (4 * k) × Fin (4 * k)))}
    {s : Finset (Fin (2 * k))}, IsChordChain Z s (a ++ b) →
    IsChordChain Z s a ∧ IsChordChain Z (occupiedAfter Z s a) b
  | [], _, _, h => ⟨trivial, h⟩
  | _ :: _, _, _, h => ⟨⟨h.1, h.2.of_append.1⟩, h.2.of_append.2⟩

variable [Fintype H.Generator]

variable (H) in
/-- At the sequences in `S` the counts change as across one wall: the change is the boundary of a
family of counts that has provincial steps at the empty sequence. -/
def IsWallStep (S : Set (List (Finset (Fin (4 * k) × Fin (4 * k)))))
    (J J' : H.StructureFamily) : Prop :=
  ∃ h : H.Generator → H.Generator → List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2,
    RespectsPairs Z H.occupied H.occupied h ∧
    (∀ x y, h x y [] ≠ 0 → Boundedness.IsProvincialStep H x y) ∧
    ∀ x z, ∀ ρs ∈ S, (∀ ρ ∈ ρs, ρ.Nonempty) → IsChordChain Z (H.occupied x) ρs →
      countBoundary J J' h x z ρs = H.curveCount J' x z ρs + H.curveCount J x z ρs

variable (H) in
/-- At the sequences in `S` a family of counts that is triangular for the provincial steps
satisfies the identity of a morphism. -/
def HasTriangularCount (S : Set (List (Finset (Fin (4 * k) × Fin (4 * k)))))
    (J J' : H.StructureFamily) : Prop :=
  ∃ F : H.Generator → H.Generator → List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2,
    RespectsPairs Z H.occupied H.occupied F ∧ (∀ x, F x x [] = 1) ∧
    (∀ x y, F x y [] ≠ 0 → x = y ∨ Boundedness.IsProvincialStep H x y) ∧
    ∀ x z, ∀ ρs ∈ S, (∀ ρ ∈ ρs, ρ.Nonempty) → IsChordChain Z (H.occupied x) ρs →
      countBoundary J J' F x z ρs = 0

omit [Fintype H.Generator] in
/-- The constant curves respect the pairs. -/
theorem respectsPairs_constantCurves :
    RespectsPairs Z H.occupied H.occupied (constantCurves (H := H)) := by
  intro x y ρs h
  obtain ⟨rfl, rfl⟩ : x = y ∧ ρs = [] := by
    by_contra hne
    exact h (if_neg hne)
  rfl

/-- Walls in a row have one triangular family. -/
theorem hasTriangularCount_of_reflTransGen (hadm : H.IsProvinciallyAdmissible)
    {S : Set (List (Finset (Fin (4 * k) × Fin (4 * k))))}
    (hS : ∀ ρs ∈ S, ∀ j, ρs.take j ∈ S ∧ ρs.drop j ∈ S) {J J' : H.StructureFamily}
    (h : Relation.ReflTransGen (IsWallStep H S) J J') : HasTriangularCount H S J J' := by
  classical
  induction h with
  | refl =>
    refine ⟨constantCurves, respectsPairs_constantCurves, fun x => by simp [constantCurves],
      fun x y hne => .inl (by_contra fun e => hne (by simp [constantCurves, e])),
      fun x z ρs _ _ _ => ?_⟩
    rw [countBoundary_constantCurves, CharTwo.add_self_eq_zero]
  | @tail K J' _ hstep ih =>
    obtain ⟨F, hF, hdiag, htri, hid⟩ := ih
    obtain ⟨h, hh, hhs, hhid⟩ := hstep
    let G : H.Generator → H.Generator → List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2 :=
      fun a b r => constantCurves a b r + h a b r
    have hG : RespectsPairs Z H.occupied H.occupied G := fun x y r hne => by
      by_cases hc : constantCurves x y r = 0
      · exact hh x y r fun e => hne (by simp [G, hc, e])
      · exact respectsPairs_constantCurves x y r hc
    have hGdiag : ∀ x, G x x [] = 1 := fun x => by
      have : h x x [] = 0 := by_contra fun e =>
        Boundedness.not_isProvincialStep_self hadm x (hhs x x e)
      simp [G, constantCurves, this]
    have hGtri : ∀ x y, G x y [] ≠ 0 → x = y ∨ Boundedness.IsProvincialStep H x y := fun x y hne =>
      or_iff_not_imp_left.2 fun e => hhs x y fun e' => hne (by simp [G, constantCurves, e, e'])
    refine ⟨chordConvolution F G, respectsPairs_chordConvolution hF hG, fun x => ?_,
      fun x z hne => ?_, fun x z ρs hρ hn hc => ?_⟩
    · simp only [chordConvolution, List.length_nil, zero_add, Finset.range_one,
        Finset.sum_singleton, List.take_nil, List.drop_nil]
      rw [Finset.sum_eq_single x (fun y _ hy => by_contra fun e =>
        Boundedness.not_isProvincialStep_self hadm x
          (((htri x y (left_ne_zero_of_mul e)).resolve_left (Ne.symm hy)).trans
            ((hGtri y x (right_ne_zero_of_mul e)).resolve_left hy))) (by simp), hdiag, hGdiag,
        one_mul]
    · simp only [chordConvolution, List.length_nil, zero_add, Finset.range_one,
        Finset.sum_singleton, List.take_nil, List.drop_nil] at hne
      obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      rcases htri x y (left_ne_zero_of_mul hy) with rfl | h₁
      · exact hGtri x z (right_ne_zero_of_mul hy)
      · rcases hGtri y z (right_ne_zero_of_mul hy) with rfl | h₂
        · exact .inr h₁
        · exact .inr (h₁.trans h₂)
    · rw [countBoundary_chordConvolution (K := K) hF]
      have hsplit : ∀ j, IsChordChain Z (H.occupied x) (ρs.take j) ∧
          IsChordChain Z (occupiedAfter Z (H.occupied x) (ρs.take j)) (ρs.drop j) := fun j =>
        IsChordChain.of_append (by rwa [List.take_append_drop])
      have h₁ : chordConvolution (countBoundary _ K F) G x z ρs = 0 :=
        Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun j _ => by
          rw [hid x y _ (hS ρs hρ j).1 (fun ρ hρ' => hn ρ (List.mem_of_mem_take hρ'))
            (hsplit j).1, zero_mul]
      have h₂ : chordConvolution F (countBoundary K J' G) x z ρs = 0 :=
        Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun j _ => by
          by_cases hFy : F x y (ρs.take j) = 0
          · rw [hFy, zero_mul]
          · rw [countBoundary_add, countBoundary_constantCurves,
              hhid y z _ (hS ρs hρ j).2 (fun ρ hρ' => hn ρ (List.mem_of_mem_drop hρ'))
                (hF x y _ hFy ▸ (hsplit j).2), CharTwo.add_self_eq_zero, mul_zero]
      rw [h₁, h₂, add_zero]

/-- The differentiated and multiplied levels see only finitely many values. -/
theorem eventually_chordTerms_eq {ι : Type*} {l : Filter ι} :
    ∀ (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) (s : Finset (Fin (2 * k)))
      (G : ι → List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2)
      (G₀ : List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2),
      (∀ t, ∀ᶠ i in l, G i t = G₀ t) →
      ∀ᶠ i in l, chordDiffTerms Z s ρs (G i) = chordDiffTerms Z s ρs G₀ ∧
        chordMergeTerms Z s ρs (G i) = chordMergeTerms Z s ρs G₀
  | [], s, G, G₀, _ => by simp [chordDiffTerms, chordMergeTerms]
  | ρ :: ρs, s, G, G₀, h => by
    have h1 := eventually_chordTerms_eq ρs (pairsAfter Z s ρ) (fun i t => G i (ρ :: t))
      (fun t => G₀ (ρ :: t)) fun t => h (ρ :: t)
    have h2 := eventually_all.2 fun ρ' : Finset (Fin (4 * k) × Fin (4 * k)) =>
      (h (ρ' :: ρs)).and (h (ρ' :: ρs.tail))
    filter_upwards [h1, h2] with i hi hi'
    refine ⟨by simp only [chordDiffTerms, hi.1, fun ρ' => (hi' ρ').1], ?_⟩
    rcases ρs with _ | ⟨σ, ρs⟩
    · simp [chordMergeTerms]
    · simp only [List.tail_cons] at hi'
      simp only [chordMergeTerms, hi.2, fun ρ' => (hi' ρ').2]

/-- **Invariance through walls.** If for each finite set of sequences the two structures are
joined by walls, then their type A modules are homotopy equivalent. -/
theorem isHomotopyEquivalent_of_walls (hadm : H.IsProvinciallyAdmissible)
    {J J' : H.StructureFamily}
    (h : ∀ S : Set (List (Finset (Fin (4 * k) × Fin (4 * k)))), S.Finite →
      Relation.ReflTransGen (IsWallStep H S) J J')
    {M M' : AInfinityModule (borderedDGA Z)} (hM : H.IsTypeAModule J M)
    (hM' : H.IsTypeAModule J' M') : M.IsHomotopyEquivalent M' := by
  classical
  let L := List (Finset (Fin (4 * k) × Fin (4 * k)))
  let infixes : Finset L → Finset L :=
    fun T => T.biUnion fun l => (l.inits.flatMap List.tails).toFinset
  have hmem : ∀ (T : Finset L) r, r ∈ infixes T ↔ ∃ l ∈ T, r <:+: l := fun T r => by
    simp only [infixes, Finset.mem_biUnion, List.mem_toFinset, List.mem_flatMap, List.mem_inits,
      List.infix_iff_suffix_prefix]
    exact exists_congr fun l => and_congr_right fun _ => exists_congr fun t =>
      (and_congr_right' (List.mem_tails (s := r) (t := t))).trans and_comm
  choose F hF hdiag htri hid using fun T : Finset L =>
    hasTriangularCount_of_reflTransGen hadm (S := (infixes T : Set L))
      (fun r hr j => by
        obtain ⟨l, hl, hrl⟩ := (hmem T r).1 (Finset.mem_coe.1 hr)
        exact ⟨Finset.mem_coe.2 ((hmem T _).2 ⟨l, hl, (r.take_prefix j).isInfix.trans hrl⟩),
          Finset.mem_coe.2 ((hmem T _).2 ⟨l, hl, (r.drop_suffix j).isInfix.trans hrl⟩)⟩)
      (h _ (infixes T).finite_toSet)
  let U : Ultrafilter (Finset L) := Ultrafilter.of atTop
  let F₀ : H.Generator → H.Generator → L → ZMod 2 := fun x y r =>
    if ∀ᶠ T in (U : Filter (Finset L)), F T x y r = 1 then 1 else 0
  have hlim : ∀ x y r, ∀ᶠ T in (U : Filter (Finset L)), F T x y r = F₀ x y r := fun x y r => by
    by_cases hp : ∀ᶠ T in (U : Filter (Finset L)), F T x y r = 1
    · simpa [F₀, if_pos hp] using hp
    · filter_upwards [Ultrafilter.eventually_not.2 hp] with T hT
      simp only [F₀, if_neg hp]
      generalize F T x y r = a at hT
      revert hT
      revert a
      decide
  obtain ⟨r₀, hr₀⟩ := Boundedness.exists_height hadm
  have hF₀ : RespectsPairs Z H.occupied H.occupied F₀ := fun x y r hne => by
    obtain ⟨T, hT⟩ := (hlim x y r).exists
    exact hF T x y r (hT ▸ hne)
  refine isHomotopyEquivalent_of_triangularCount hF₀ (Equiv.refl _) r₀ (fun x => ?_)
    (fun x y hxy hne => ?_) (fun x z ρs hn hc => ?_) hM hM'
  · obtain ⟨T, hT⟩ := (hlim x x []).exists
    exact hT ▸ hdiag T x
  · obtain ⟨T, hT⟩ := (hlim x y []).exists
    exact hr₀ x y ((htri T x y (hT ▸ hxy)).resolve_left hne)
  · have h₁ : ∀ᶠ T in (U : Filter (Finset L)), ρs ∈ infixes T :=
      Ultrafilter.of_le _ ((eventually_ge_atTop {ρs}).mono fun T hT =>
        (hmem T ρs).2 ⟨ρs, hT (Finset.mem_singleton_self _), List.infix_rfl⟩)
    have h₂ : ∀ᶠ T in (U : Filter (Finset L)), ∀ (j : Fin (ρs.length + 1)) (a b : H.Generator),
        F T a b (ρs.take j) = F₀ a b (ρs.take j) ∧ F T a b (ρs.drop j) = F₀ a b (ρs.drop j) :=
      eventually_all.2 fun j => eventually_all.2 fun a => eventually_all.2 fun b =>
        (hlim a b _).and (hlim a b _)
    have h₃ := eventually_chordTerms_eq (Z := Z) ρs (H.occupied x) (fun T => F T x z) (F₀ x z)
      (hlim x z)
    obtain ⟨T, hT₁, hT₂, hT₃, hT₄⟩ := (h₁.and (h₂.and h₃)).exists
    rw [← hid T x z ρs (Finset.mem_coe.2 hT₁) hn hc, countBoundary, countBoundary, hT₃, hT₄]
    congr 2
    congr 1 <;> simp only [chordConvolution] <;>
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun j hj => ?_ <;>
      simp [fun a b => (hT₂ ⟨j, Finset.mem_range.1 hj⟩ a b).1,
        fun a b => (hT₂ ⟨j, Finset.mem_range.1 hj⟩ a b).2]

end BorderedFloer
