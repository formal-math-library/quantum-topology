/-
The chords of the levels at the limits of the heights.
-/
import Canon.Lemmas.BorderedFloer.Strips.Compactness.EdgeRadius
import Canon.Lemmas.BorderedFloer.Strips.Compactness.Heights
import Canon.Lemmas.BorderedFloer.Strips.Compactness.LimitCurve
import Canon.Lemmas.BorderedFloer.Strips.East.UnbranchedHeights
import Canon.Lemmas.BorderedFloer.Strips.Generic.Translate

/-!
# The chords of the levels

A simple curve has a list of its chords without empty sets, and then its heights are where its
tautological map meets the puncture.  Where late translated curves are unbranched near a point of
the edge, a limit carries there the chords of the one set whose height tends to it, or the join of
the two.

## Main results

* `BorderedFloer.Strips.IsSimpleCurve.exists_chordList`, `exists_height_data`.
* `BorderedFloer.Strips.exists_near_height`: the heights near a limit of heights.
* `BorderedFloer.Strips.mem_chords_iff_of_full`, `joinChordSets_eq_of_full`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer FloerAnalysis
open BorderedFloer.Strips.East (eastPoint eastPoint_re)

noncomputable section

namespace BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {J : H.StructureFamily} {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X}
  {u : X → H.Surface} {v : X → ℂ}
  {wW : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}

namespace IsSimpleCurve

/-- **The chords without empty sets.** -/
theorem exists_chordList (h : IsSimpleCurve H J x y ρs Pm Pp E u v) :
    ∃ ρs', IsSimpleCurve H J x y ρs' Pm Pp E u v ∧ ∀ ρ ∈ ρs', ρ.Nonempty := by
  classical
  obtain ⟨t₀, -, hcov, hiff, -⟩ := h.exists_chords_iff
  have hE : E.Finite := h.punctures.1.subset subset_union_right
  set T : Finset ℝ := hE.toFinset.image fun q => (v q).im
  set t : Fin T.card ↪o ℝ := T.orderEmbOfFin rfl
  set ρs' : List (Finset (Fin (4 * k) × Fin (4 * k))) := List.ofFn fun i : Fin T.card =>
    Finset.univ.filter fun d => ∃ q ∈ E, v q = 1 + t i * Complex.I ∧ H.HasChord u q d
  have hlen : ρs'.length = T.card := List.length_ofFn
  have hcover : ∀ q ∈ E, ∃ i, v q = 1 + t i * Complex.I := fun q hq => by
    obtain ⟨i, hi⟩ : (v q).im ∈ range t := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_image_of_mem _ (hE.mem_toFinset.2 hq)
    obtain ⟨l, hl⟩ := hcov q hq
    exact ⟨i, by rw [hi, hl]; simp⟩
  refine ⟨ρs', h.withChords (t := fun l => t (l.cast hlen))
    (fun a b hab => t.strictMono ((Fin.cast_lt_cast hlen).2 hab))
    (fun q hq => (hcover q hq).elim fun i hi => ⟨i.cast hlen.symm, hi⟩) fun l c => ?_,
    fun ρ hρ => ?_⟩
  · simp only [ρs', List.getElem_ofFn, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hρ
    have hmem : t i ∈ T := Finset.orderEmbOfFin_mem T rfl i
    simp only [T, Finset.mem_image, Finite.mem_toFinset] at hmem
    obtain ⟨q, hq, hqi⟩ := hmem
    obtain ⟨l, hl⟩ := hcov q hq
    have hvq : v q = 1 + t i * Complex.I := by rw [← hqi, hl]; simp
    obtain ⟨t', lab, -, -, hlab⟩ := h.chords
    exact ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, q, hq, hvq, (hlab ⟨q, hq⟩).2⟩⟩

/-- **The heights of a curve with nonempty sets of chords** are where its tautological map meets
the puncture. -/
theorem exists_height_data (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
    (hne : ∀ ρ ∈ ρs, ρ.Nonempty) (hw : IsTautological H Pm Pp u v wW) :
    ∃ t : Fin ρs.length → ℝ, StrictMono t ∧ (∀ q ∈ E, ∃ l, v q = 1 + t l * Complex.I) ∧
      (∀ (l : Fin ρs.length) c, c ∈ ρs[(l : ℕ)] ↔
        ∃ q ∈ E, v q = 1 + t l * Complex.I ∧ H.HasChord u q c) ∧
      ∀ s : ℝ, H.puncture ∈ SymmetricProductSpace.points (stripForm wW (1, s)) ↔ ∃ l, t l = s := by
  obtain ⟨t, ht, hcov, hiff, -⟩ := h.exists_chords_iff
  obtain ⟨w', hw', hpts, -⟩ := h.exists_isTautological
  obtain rfl := hw.unique hw'
  refine ⟨t, ht, hcov, hiff, fun s => ?_⟩
  rw [hpts (1, s) (by simp)]
  constructor
  · rintro ⟨q, -, hqv, hqu⟩
    obtain ⟨l, hl⟩ := hcov q ((h.eq_puncture_iff q).1 hqu)
    exact ⟨l, by simpa using congrArg Complex.im (hl.symm.trans hqv)⟩
  · rintro ⟨l, rfl⟩
    obtain ⟨c, hcl⟩ := hne _ (List.getElem_mem l.2)
    obtain ⟨q, hq, hqv, -⟩ := (hiff l c).1 hcl
    exact ⟨q, fun hP => disjoint_left.1 h.punctures.2.2.2 hP hq, by simp [hqv],
      (h.eq_puncture_iff q).2 hq⟩

end IsSimpleCurve

/-- **The heights near a point of a level.**  Late heights near a moved point of a level tend to
it. -/
theorem exists_near_height {L m : ℕ} {t : ℕ → Fin L → ℝ} {c : ℕ → Fin m → ℝ} {blk : Fin L → Fin m}
    {τ : Fin L → ℝ} (hgap : ∀ i i', i < i' → Tendsto (fun j => c j i' - c j i) atTop atTop)
    (hτ : ∀ l, Tendsto (fun j => t j l - c j (blk l)) atTop (𝓝 (τ l))) (i : Fin m) (T : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ j in atTop, ∀ l, |t j l - c j i - T| < R → blk l = i ∧ τ l = T := by
  have key : ∀ l, ∀ᶠ R in 𝓝[>] (0 : ℝ), ∀ᶠ j in atTop,
      |t j l - c j i - T| < R → blk l = i ∧ τ l = T := fun l => by
    by_cases hb : blk l = i
    · by_cases ht : τ l = T
      · exact .of_forall fun R => .of_forall fun j _ => ⟨hb, ht⟩
      · subst hb
        refine (eventually_nhdsWithin_of_eventually_nhds
          (eventually_lt_nhds (abs_pos.2 (sub_ne_zero.2 ht)))).mono fun R hR => ?_
        exact ((((hτ l).sub_const T).abs).eventually (eventually_gt_nhds hR)).mono
          fun j hj h => absurd h hj.not_gt
    · refine .of_forall fun R => ?_
      have h1 : Tendsto (fun j => |t j l - c j i - T|) atTop atTop := by
        rcases lt_or_gt_of_ne hb with hlt | hlt
        · refine tendsto_abs_atBot_atTop.comp ?_
          exact (((hτ l).sub_const T).add_atBot (tendsto_neg_atTop_atBot.comp (hgap _ _ hlt))).congr
            fun j => by simp only [Function.comp_apply]; ring
        · refine tendsto_abs_atTop_atTop.comp ?_
          exact (((hτ l).sub_const T).add_atTop (hgap _ _ hlt)).congr fun j => by ring
      exact (h1.eventually (eventually_gt_atTop R)).mono fun j hj h => absurd h hj.not_gt
  obtain ⟨R, hR0, hR⟩ := (eventually_mem_nhdsWithin.and (eventually_all.2 key)).exists
  exact ⟨R, hR0, eventually_all.2 hR⟩

variable {Xs : ℕ → Type} [∀ j, TopologicalSpace (Xs j)]
  [∀ j, ChartedSpace (EuclideanHalfSpace 2) (Xs j)] {x' y' : H.Generator}
  {ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pms Pps Es : ∀ j, Set (Xs j)}
  {us : ∀ j, Xs j → H.Surface} {vs : ∀ j, Xs j → ℂ} {t : ℕ → Fin ρs'.length → ℝ} {M : ℕ}
  {w : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)} {c : ℕ → ℝ}
  {W : ℝ × ℝ → SymmetricProductSpace H.Surface H.genus} {B : Set ℂ} {V : Set H.Surface}

/-- The data of late translated curves at a point of the edge where they are unbranched. -/
theorem exists_translated_data
    (hc : ∀ j, IsSimpleCurve H J x' y' ρs' (Pms j) (Pps j) (Es j) (us j) (vs j))
    (hT : ∀ j, IsTautological H (Pms j) (Pps j) (us j) (vs j) (w j))
    (hcov : ∀ j, ∀ q ∈ Es j, ∃ l, vs j q = 1 + t j l * Complex.I) {T R : ℝ}
    (hfull : ∀ᶠ j in atTop, ∀ ζ : ℂ, ‖ζ‖ < R → 0 < ζ.im →
      {q | q ∉ Pms j ∪ Pps j ∧ vs j q = eastPoint (T + c j) ζ}.ncard = H.genus)
    {P : Fin ρs'.length → Prop}
    (hnear : ∀ᶠ j in atTop, ∀ l, |t j l - c j - T| < R → P l) :
    ∃ N₀, (∀ j, N₀ ≤ j → IsSimpleCurve H J x' y' ρs' (Pms j) (Pps j) (Es j) (us j)
        (fun q => vs j q + (-c j : ℝ) * Complex.I) ∧
      IsTautological H (Pms j) (Pps j) (us j) (fun q => vs j q + (-c j : ℝ) * Complex.I)
        (translate (c j) (w j))) ∧
      (∀ j, N₀ ≤ j → ∀ ζ ∈ ball (0 : ℂ) (min R 1) ∩ {ζ : ℂ | 0 ≤ ζ.im},
        {q | q ∉ Pms j ∪ Pps j ∧ vs j q + (-c j : ℝ) * Complex.I = eastPoint T ζ}.ncard =
          H.genus) ∧
      ∀ j, N₀ ≤ j → ∀ q ∈ Es j,
        |(vs j q + (-c j : ℝ) * Complex.I).im - T| < min R 1 →
          ∃ l, P l ∧ (vs j q + (-c j : ℝ) * Complex.I).im = t j l - c j := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hfull.and hnear)
  refine ⟨N₀, fun j _ => ⟨(hc j).translate _, (hT j).translate _⟩, fun j hj ζ hζ => ?_,
    fun j hj q hq hqT => ?_⟩
  · obtain ⟨hζ1, hζ2⟩ := hζ
    rw [mem_ball_zero_iff] at hζ1
    have he : ∀ q, vs j q + (-c j : ℝ) * Complex.I = eastPoint T ζ ↔
        vs j q = eastPoint (T + c j) ζ := fun q => by
      simp only [East.eastPoint]
      push_cast
      constructor <;> intro e <;> linear_combination e
    simp only [he]
    rcases (show 0 ≤ ζ.im from hζ2).lt_or_eq with hi | hi
    · exact (hN₀ j hj).1 ζ (hζ1.trans_le (min_le_left _ _)) hi
    · exact (hc j).fibre_bounds.2.1 _ (.inr (by simp [← hi]))
  · obtain ⟨l, hl⟩ := hcov j q hq
    have him : (vs j q + (-c j : ℝ) * Complex.I).im = t j l - c j := by simp [hl, sub_eq_add_neg]
    rw [him] at hqT
    exact ⟨l, (hN₀ j hj).2 l (hqT.trans_le (min_le_left _ _)), him⟩

/-- **One set.**  Where late translated curves are unbranched near a point of the edge and one
height tends to it, the limit carries the chords of that set. -/
theorem mem_chords_iff_of_full (h : IsLimitMap H J M (fun j => translate (c j) (w j)) W B)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) (hV : IsOpen V)
    (hpV : H.puncture ∈ V)
    (hc : ∀ j, IsSimpleCurve H J x' y' ρs' (Pms j) (Pps j) (Es j) (us j) (vs j))
    (hT : ∀ j, IsTautological H (Pms j) (Pps j) (us j) (vs j) (w j))
    (hcov : ∀ j, ∀ q ∈ Es j, ∃ l, vs j q = 1 + t j l * Complex.I)
    (hiff : ∀ j (l : Fin ρs'.length) d, d ∈ ρs'[(l : ℕ)] ↔
      ∃ q ∈ Es j, vs j q = 1 + t j l * Complex.I ∧ H.HasChord (us j) q d)
    (h₀ : IsSimpleCurve H J x y ρs Pm Pp E u v) (hwW : IsTautological H Pm Pp u v wW)
    (hW : ∀ p ∈ closedStrip, stripForm wW p = W p) {T R : ℝ} (hR : 0 < R)
    (hfull : ∀ᶠ j in atTop, ∀ ζ : ℂ, ‖ζ‖ < R → 0 < ζ.im →
      {q | q ∉ Pms j ∪ Pps j ∧ vs j q = eastPoint (T + c j) ζ}.ncard = H.genus)
    {l : Fin ρs'.length} (hl : Tendsto (fun j => t j l - c j) atTop (𝓝 T))
    (hnear : ∀ᶠ j in atTop, ∀ l', |t j l' - c j - T| < R → l' = l)
    (d : Fin (4 * k) × Fin (4 * k)) :
    d ∈ ρs'[(l : ℕ)] ↔ ∃ q ∈ E, v q = 1 + T * Complex.I ∧ H.HasChord u q d := by
  classical
  obtain ⟨N₀, hcT, hfull', hnear'⟩ := exists_translated_data hc hT hcov hfull hnear
  have hψ : StrictMono fun j => N₀ + j := fun _ _ h => Nat.add_lt_add_left h _
  have key := East.chords_eq_of_single (h.comp hψ) hJ hV hpV
    (fun j => (hcT _ (Nat.le_add_right _ _)).1) (fun j => (hcT _ (Nat.le_add_right _ _)).2)
    h₀ hwW hW (lt_min hR one_pos) (min_le_right _ _) (fun j => hfull' _ (Nat.le_add_right _ _))
    (hl.comp hψ.tendsto_atTop)
    (fun j q hq hqT => by
      obtain ⟨l', rfl, e⟩ := hnear' _ (Nat.le_add_right _ _) q hq hqT
      exact e)
    (D := ρs'[(l : ℕ)]) (D₀ := Finset.univ.filter fun d => ∃ q ∈ E,
      v q = 1 + T * Complex.I ∧ H.HasChord u q d)
    (fun j d => (hiff (N₀ + j) l d).trans (exists_congr fun q => and_congr_right fun _ =>
      and_congr_left fun _ => by
        simp only [Function.comp_apply]
        push_cast
        constructor <;> intro e <;> linear_combination e))
    (fun d => by simp)
  rw [← key]
  simp

/-- **Two sets.**  Where late translated curves are unbranched near a point of the edge and two
heights tend to it, the limit carries the join of the two sets and no chord is lost. -/
theorem joinChordSets_eq_of_full (h : IsLimitMap H J M (fun j => translate (c j) (w j)) W B)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) (hV : IsOpen V)
    (hpV : H.puncture ∈ V)
    (hc : ∀ j, IsSimpleCurve H J x' y' ρs' (Pms j) (Pps j) (Es j) (us j) (vs j))
    (hT : ∀ j, IsTautological H (Pms j) (Pps j) (us j) (vs j) (w j))
    (hmono : ∀ j, StrictMono (t j))
    (hcov : ∀ j, ∀ q ∈ Es j, ∃ l, vs j q = 1 + t j l * Complex.I)
    (hiff : ∀ j (l : Fin ρs'.length) d, d ∈ ρs'[(l : ℕ)] ↔
      ∃ q ∈ Es j, vs j q = 1 + t j l * Complex.I ∧ H.HasChord (us j) q d)
    (h₀ : IsSimpleCurve H J x y ρs Pm Pp E u v) (hwW : IsTautological H Pm Pp u v wW)
    (hW : ∀ p ∈ closedStrip, stripForm wW p = W p) {T R : ℝ} (hR : 0 < R)
    (hfull : ∀ᶠ j in atTop, ∀ ζ : ℂ, ‖ζ‖ < R → 0 < ζ.im →
      {q | q ∉ Pms j ∪ Pps j ∧ vs j q = eastPoint (T + c j) ζ}.ncard = H.genus)
    {l l' : Fin ρs'.length} (hll : l < l') (hl : Tendsto (fun j => t j l - c j) atTop (𝓝 T))
    (hl' : Tendsto (fun j => t j l' - c j) atTop (𝓝 T))
    (hnear : ∀ᶠ j in atTop, ∀ l'', |t j l'' - c j - T| < R → l'' = l ∨ l'' = l') :
    (∀ d, d ∈ joinChordSets ρs'[(l : ℕ)] ρs'[(l' : ℕ)] ↔
      ∃ q ∈ E, v q = 1 + T * Complex.I ∧ H.HasChord u q d) ∧
      (joinChordSets ρs'[(l : ℕ)] ρs'[(l' : ℕ)]).card +
        (composablePairs ρs'[(l : ℕ)] ρs'[(l' : ℕ)]).card =
          ρs'[(l : ℕ)].card + ρs'[(l' : ℕ)].card := by
  classical
  obtain ⟨N₀, hcT, hfull', hnear'⟩ := exists_translated_data hc hT hcov hfull hnear
  have hψ : StrictMono fun j => N₀ + j := fun _ _ h => Nat.add_lt_add_left h _
  have hD : ∀ (j : ℕ) (l₁ : Fin ρs'.length) d, d ∈ ρs'[(l₁ : ℕ)] ↔ ∃ q ∈ Es (N₀ + j),
      vs (N₀ + j) q + (-c (N₀ + j) : ℝ) * Complex.I =
        1 + (t (N₀ + j) l₁ - c (N₀ + j) : ℝ) * Complex.I ∧ H.HasChord (us (N₀ + j)) q d :=
    fun j l₁ d => (hiff (N₀ + j) l₁ d).trans (exists_congr fun q => and_congr_right fun _ =>
      and_congr_left fun _ => by
        push_cast
        constructor <;> intro e <;> linear_combination e)
  obtain ⟨key, hcard⟩ := East.chords_eq_join_of_pair (h.comp hψ) hJ hV hpV
    (fun j => (hcT _ (Nat.le_add_right _ _)).1) (fun j => (hcT _ (Nat.le_add_right _ _)).2)
    h₀ hwW hW (lt_min hR one_pos) (min_le_right _ _) (fun j => hfull' _ (Nat.le_add_right _ _))
    (s := fun j => t (N₀ + j) l - c (N₀ + j)) (s' := fun j => t (N₀ + j) l' - c (N₀ + j))
    (fun j => sub_lt_sub_right (hmono _ hll) _)
    (hl.comp hψ.tendsto_atTop) (hl'.comp hψ.tendsto_atTop)
    (fun j q hq hqT => by
      obtain ⟨l'', rfl | rfl, e⟩ := hnear' _ (Nat.le_add_right _ _) q hq hqT
      exacts [.inl e, .inr e])
    (D := ρs'[(l : ℕ)]) (D' := ρs'[(l' : ℕ)]) (D₀ := Finset.univ.filter fun d => ∃ q ∈ E,
      v q = 1 + T * Complex.I ∧ H.HasChord u q d)
    (fun j => hD j l) (fun j => hD j l') (fun d => by simp)
  exact ⟨fun d => by rw [← key]; simp, hcard⟩

end BorderedFloer.Strips

end
