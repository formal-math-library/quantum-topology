/-
The chords of a bad placed pattern cut at finitely many points.
-/
import Canon.Bridge.Proofs.EquivariantSphere.Compression
import Canon.Bridge.Proofs.EquivariantSphere.Straighten
import Canon.Bridge.Proofs.EquivariantSphere.TraceArcs
import Canon.Bridge.Proofs.EquivariantSphere.Chords
import Canon.Bridge.Proofs.SmithConjecture.Engine.Corner
import Mathlib.Analysis.Convex.Between

/-!
# Atoms of chords

Two chords of a bad pattern meet only at common ends.  So finitely many points inside the chords
cut the trace of chords into segments, meeting only at ends, whose lengths add up to those of the
chords.

## Main definitions

* `EquivariantSphere.IsChordCut`: the segments.
* `EquivariantSphere.placeBarrier`: the barrier of a place.

## Main results

* `EquivariantSphere.exists_isChordCut`: the cut.
-/

open Set

noncomputable section

namespace EquivariantSphere

open Canon Canon.TetraComplex SmithConjecture.Engine

/-- An interval is cut at finitely many inner points into intervals, and differences telescope. -/
private theorem exists_intervals (M : Finset ℝ) : ∀ a b : ℝ, a < b → (↑M : Set ℝ) ⊆ Ioo a b →
    ∃ I : Finset (ℝ × ℝ),
      (∀ i ∈ I, a ≤ i.1 ∧ i.1 < i.2 ∧ i.2 ≤ b ∧ (i.1 = a ∨ i.1 ∈ M) ∧ (i.2 = b ∨ i.2 ∈ M) ∧
        ∀ m ∈ M, m ∉ Ioo i.1 i.2) ∧
      (∀ t ∈ Icc a b, ∃ i ∈ I, t ∈ Icc i.1 i.2) ∧
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → i.2 ≤ j.1 ∨ j.2 ≤ i.1) ∧
      (∀ m ∈ M, (∃ i ∈ I, i.2 = m) ∧ ∃ i ∈ I, i.1 = m) ∧
      ∀ g : ℝ → ℝ, ∑ i ∈ I, (g i.2 - g i.1) = g b - g a := by
  induction M using Finset.induction_on_max with
  | empty =>
    intro a b hab _
    exact ⟨{(a, b)}, by simp [hab], fun t ht => ⟨(a, b), by simp, ht⟩, by simp, by simp,
      by simp⟩
  | insert m M hm ih =>
    intro a b hab hMab
    have hmab : m ∈ Ioo a b := hMab (Finset.mem_insert_self m M)
    obtain ⟨I, hI, hcov, hsep, hends, hsum⟩ := ih a m hmab.1
      fun x hx => ⟨(hMab (Finset.mem_insert_of_mem hx)).1, hm x hx⟩
    have hnew : (m, b) ∉ I := fun h => ((hI _ h).2.1.trans_le (hI _ h).2.2.1).false
    refine ⟨insert (m, b) I, ?_, fun t ht => ?_, ?_, ?_, fun g => ?_⟩
    · intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi
      · refine ⟨hmab.1.le, hmab.2, le_rfl, Or.inr (Finset.mem_insert_self _ _), Or.inl rfl,
          fun x hx hx' => ?_⟩
        rcases Finset.mem_insert.1 hx with rfl | hx
        exacts [hx'.1.false, (hm x hx).not_gt hx'.1]
      obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hI i hi
      refine ⟨h₁, h₂, h₃.trans hmab.2.le, h₄.imp_right Finset.mem_insert_of_mem,
        Or.inr (h₅.elim (fun e => e ▸ Finset.mem_insert_self _ _) Finset.mem_insert_of_mem),
        fun x hx hx' => ?_⟩
      rcases Finset.mem_insert.1 hx with rfl | hx
      exacts [hx'.2.not_ge h₃, h₆ x hx hx']
    · rcases le_total t m with h | h
      · obtain ⟨i, hi, hti⟩ := hcov t ⟨ht.1, h⟩
        exact ⟨i, Finset.mem_insert_of_mem hi, hti⟩
      · exact ⟨_, Finset.mem_insert_self _ _, h, ht.2⟩
    · intro i hi j hj hij
      rcases Finset.mem_insert.1 hi with rfl | hi <;> rcases Finset.mem_insert.1 hj with rfl | hj
      exacts [absurd rfl hij, Or.inr (hI j hj).2.2.1, Or.inl (hI i hi).2.2.1, hsep i hi j hj hij]
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · obtain ⟨i, hi, -, h₂⟩ := hcov x (right_mem_Icc.2 hmab.1.le)
        exact ⟨⟨i, Finset.mem_insert_of_mem hi, (hI i hi).2.2.1.antisymm h₂⟩,
          (x, b), Finset.mem_insert_self _ _, rfl⟩
      · obtain ⟨⟨i, hi, h⟩, j, hj, h'⟩ := hends x hx
        exact ⟨⟨i, Finset.mem_insert_of_mem hi, h⟩, j, Finset.mem_insert_of_mem hj, h'⟩
    · rw [Finset.sum_insert hnew, hsum]
      ring

variable {V : Type*}

/-- A point strictly inside a segment is the same combination of its ends. -/
private theorem mem_openSegment_lineMap {a b : V → ℝ} {r s t : ℝ} (hrs : r < s)
    (ht : t ∈ Ioo r s) : AffineMap.lineMap a b t ∈
      openSegment ℝ (AffineMap.lineMap a b r) (AffineMap.lineMap a b s : V → ℝ) := by
  rw [← image_openSegment, openSegment_eq_Ioo hrs]
  exact mem_image_of_mem _ ht

variable [LinearOrder V] {T : Set (Finset V)} {K : TetraComplex V} {P : K.Pattern}
  {u : Finset V × ℤ → ℝ} {F G : Finset V} {x z : Finset V × ℤ} {X : Set (V → ℝ)}

/-- A segment with its triangle: an index of a piece of a chord. -/
abbrev Atom (V : Type*) := Finset V × (V → ℝ) × (V → ℝ)

/-- The cut of the chords of a placed pattern at the points of `X`. -/
structure IsChordCut (T : Set (Finset V)) (P : K.Pattern) (u : Finset V × ℤ → ℝ)
    (X : Set (V → ℝ)) (I : Finset (Atom V)) : Prop where
  ne : ∀ i ∈ I, i.2.1 ≠ i.2.2
  exists_chord : ∀ i ∈ I, ∃ x, P.IsIncidence i.1 x ∧
    segment ℝ i.2.1 i.2.2 ⊆ segment ℝ (place u x) (place u (P.partner i.1 x)) ∧
    (i.2.1 = place u x ∨ i.2.1 = place u (P.partner i.1 x) ∨ i.2.1 ∈ X) ∧
    (i.2.2 = place u x ∨ i.2.2 = place u (P.partner i.1 x) ∨ i.2.2 ∈ X)
  inner : ∀ i ∈ I, ∀ p ∈ openSegment ℝ i.2.1 i.2.2, p ∉ X ∧ p ∉ skeleton T 2
  cover : chordSet P u = ⋃ i ∈ I, segment ℝ i.2.1 i.2.2
  meet : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ p ∈ segment ℝ i.2.1 i.2.2 ∩ segment ℝ j.2.1 j.2.2,
    p = i.2.1 ∨ p = i.2.2
  edge_unique : ∀ F x, P.IsIncidence F x →
    ∃! i, i ∈ I ∧ i.1 = F ∧ (place u x = i.2.1 ∨ place u x = i.2.2)
  cut_two : ∀ p ∈ chordSet P u ∩ X, ∃ i ∈ I, ∃ j ∈ I, i.1 = j.1 ∧ i.2.2 = p ∧ j.2.1 = p ∧
    p ∈ openSegment ℝ i.2.1 j.2.2 ∧ ∀ k ∈ I, p = k.2.1 ∨ p = k.2.2 → k = i ∨ k = j
  length_sum : ∑ i ∈ I, chordLength i.1 i.2.1 i.2.2 =
    (∑ q ∈ P.incidences, chordAt u q.1 q.2 (P.partner q.1 q.2)) / 2

/-- The barrier of a place, read off its coordinates. -/
def placeBarrier (p : V → ℝ) : ℝ :=
  ∑ᶠ v, (p v)⁻¹

/-- The barrier of a place. -/
theorem placeBarrier_place (hu : IsPlacing P u) (hx : x ∈ P.pts) :
    placeBarrier (place u x) = barrier (u x) := by
  obtain ⟨a, b, hab, he⟩ := exists_lt_of_card_two (P.card_fst hx)
  rw [placeBarrier, finsum_eq_sum_of_support_subset (s := x.1) _ fun v hv => by_contra fun h =>
    hv (by simp [(place_eq_zero_iff hu hx).2 h]), he, Finset.sum_pair hab.ne, place, he,
    location_lower hab, location_upper hab, barrier, one_div, one_div, add_comm]

omit [LinearOrder V] in
/-- Places are not negative, so neither are their barriers. -/
theorem placeBarrier_nonneg {p : V → ℝ} (hp : ∀ v, 0 ≤ p v) : 0 ≤ placeBarrier p :=
  finsum_nonneg fun v => inv_nonneg.2 (hp v)

/-- The ends of a chord are distinct places. -/
theorem place_partner_ne (hu : IsPlacing P u) (hx : P.IsIncidence F x) :
    place u x ≠ place u (P.partner F x) := fun h =>
  hx.partner_ne (injOn_place hu hx.partner.2.1 hx.2.1 h.symm)

/-- **Chords of a bad pattern which share an inner point are equal.** -/
theorem IsBadPattern.chord_eq_of_mem (hT : IsManifoldComplex T) (hP : IsBadPattern T K P)
    (hnP : HasNoReturn P) (hu : IsPlacing P u) (hx : P.IsIncidence F x)
    (hz : P.IsIncidence G z) {p : V → ℝ}
    (hp : p ∈ segment ℝ (place u x) (place u (P.partner F x)))
    (hp' : p ∈ segment ℝ (place u z) (place u (P.partner G z)))
    (hne : ∀ y ∈ P.pts, p ≠ place u y) : F = G ∧ (z = x ∨ z = P.partner F x) := by
  obtain ⟨hτ, -, hb⟩ := hP.hasBadFill_chordSet hT hnP hu
  obtain ⟨hsupp, -⟩ := (mem_chord_cases hu hnP hx hp).resolve_left fun h =>
    h.elim (hne x hx.2.1) (hne _ hx.partner.2.1)
  obtain ⟨hsupp', -⟩ := (mem_chord_cases hu hnP hz hp').resolve_left fun h =>
    h.elim (hne z hz.2.1) (hne _ hz.partner.2.1)
  obtain rfl : F = G := Finset.ext fun v => (hsupp v).symm.trans (hsupp' v)
  refine ⟨rfl, ?_⟩
  obtain ⟨s, hs, hFs, hF⟩ := K.mem_triangles.1 hx.1
  have hends : ∀ {y}, P.IsIncidence F y →
      segment ℝ (place u y) (place u (P.partner F y)) ⊆ chordSet P u ∩ cell F := fun {y} hy q hq =>
    ⟨mem_iUnion₂.2 ⟨(F, y), Pattern.mem_incidences.2 hy, hq⟩,
      (convex_cell F).segment_subset (cell_mono hy.2.2 (place_mem_cell hu hy.2.1))
        (cell_mono hy.partner.2.2 (place_mem_cell hu hy.partner.2.1)) hq⟩
  set A := connectedComponentIn (chordSet P u ∩ cell F) p
  have hA : ∀ {y}, P.IsIncidence F y → p ∈ segment ℝ (place u y) (place u (P.partner F y)) →
      place u y ∈ A ∧ place u (P.partner F y) ∈ A := fun {y} hy hpy => by
    have h := (convex_segment (𝕜 := ℝ) (place u y)
      (place u (P.partner F y))).isPreconnected.subset_connectedComponentIn hpy (hends hy)
    exact ⟨h (left_mem_segment ℝ _ _), h (right_mem_segment ℝ _ _)⟩
  obtain ⟨γ, -, -, hγA, -, hγr⟩ := hτ.isArcPiece_component hT hb
    hF ⟨s, hP.1.subset s hs, hFs⟩ (hends hx hp)
  have hend : ∀ {y}, y ∈ P.pts → y.1 ⊆ F → place u y ∈ A → place u y = γ 0 ∨ place u y = γ 1 := by
    intro y hy hyF hm
    obtain ⟨t, ht, hte⟩ := hγA.ge hm
    rcases (hγr t ht).1 (hte ▸ place_mem_rim hu hy hyF (by omega)) with rfl | rfl
    exacts [Or.inl hte.symm, Or.inr hte.symm]
  obtain ⟨a₀, a₁⟩ := hA hx hp
  obtain ⟨b₀, -⟩ := hA hz hp'
  rcases hend hz.2.1 hz.2.2 b₀ with hb | hb <;> rcases hend hx.2.1 hx.2.2 a₀ with ha | ha <;>
    rcases hend hx.partner.2.1 hx.partner.2.2 a₁ with ha' | ha'
  all_goals first
    | exact Or.inl (injOn_place hu hz.2.1 hx.2.1 (hb.trans ha.symm))
    | exact Or.inr (injOn_place hu hz.2.1 hx.partner.2.1 (hb.trans ha'.symm))
    | exact absurd (ha.trans ha'.symm) (place_partner_ne hu hx)

omit [LinearOrder V] in
/-- A length along a chord is the share of it. -/
private theorem chordLength_lineMap (F : Finset V) (a b : V → ℝ) {r s : ℝ} (h : r ≤ s) :
    chordLength F (AffineMap.lineMap a b r) (AffineMap.lineMap a b s) =
      (s - r) * chordLength F a b := by
  rw [chordLength_comm, chordLength_comm F a b,
    chordLength_of_eq_mul (a := (AffineMap.lineMap a b s : V → ℝ))
      (b := AffineMap.lineMap a b r) (p := b) (q := a) (c := s - r) fun v _ => ?_,
    abs_of_nonneg (sub_nonneg.2 h)]
  simp [AffineMap.lineMap_apply_module]
  ring

/-- **The cut** at finitely many points inside the chords. -/
theorem exists_isChordCut (hT : IsManifoldComplex T) (hP : IsBadPattern T K P)
    (hnP : HasNoReturn P) (hu : IsPlacing P u) (hfin : (chordSet P u ∩ X).Finite)
    (hin : Disjoint (chordSet P u ∩ X) (skeleton T 2)) :
    ∃ I, IsChordCut T P u X I := by
  classical
  obtain ⟨hτ, hR, -⟩ := hP.hasBadFill_chordSet hT hnP hu
  -- one of the two orientations of each chord
  obtain ⟨R, hR₁, hR₂⟩ : ∃ R ⊆ P.incidences, ∀ F x, P.IsIncidence F x →
      ((F, x) ∈ R ↔ (F, P.partner F x) ∉ R) := by
    refine ⟨P.incidences.filter fun i => WellOrderingRel i.2 (P.partner i.1 i.2),
      Finset.filter_subset _ _, fun F x hx => ?_⟩
    simp only [Finset.mem_filter, Pattern.mem_incidences, hx, hx.partner, hx.partner_partner,
      true_and]
    refine ⟨fun h h' => asymm h h', fun h => ?_⟩
    rcases trichotomous_of WellOrderingRel x (P.partner F x) with h' | h' | h'
    exacts [h', absurd h'.symm hx.partner_ne, absurd h' h]
  have hRi : ∀ {i}, i ∈ R → P.IsIncidence i.1 i.2 := fun hi => Pattern.mem_incidences.1 (hR₁ hi)
  let L : Finset V × (Finset V × ℤ) → ℝ →ᵃ[ℝ] (V → ℝ) := fun i =>
    AffineMap.lineMap (place u i.2) (place u (P.partner i.1 i.2))
  have hLinj : ∀ {i}, i ∈ R → Function.Injective (L i) := fun hi =>
    AffineMap.lineMap_injective ℝ (place_partner_ne hu (hRi hi))
  have hseg : ∀ (i : Finset V × (Finset V × ℤ)) {r s : ℝ}, r ≤ s →
      segment ℝ (L i r) (L i s) = L i '' Icc r s := fun i r s h => by
    rw [← image_segment, segment_eq_Icc h]
  have hLc : ∀ {i}, i ∈ R → ∀ {r}, r ∈ Icc (0 : ℝ) 1 →
      L i r ∈ segment ℝ (place u i.2) (place u (P.partner i.1 i.2)) := fun {i} hi {r} hr => by
    rw [segment_eq_image_lineMap]
    exact mem_image_of_mem _ hr
  have hchord : ∀ {i}, i ∈ R → ∀ {r}, r ∈ Icc (0 : ℝ) 1 → L i r ∈ chordSet P u :=
    fun {i} hi {r} hr => mem_iUnion₂.2 ⟨(i.1, i.2), hR₁ hi, hLc hi hr⟩
  have hno2 : ∀ {i}, i ∈ R → ∀ {r}, r ∈ Ioo (0 : ℝ) 1 → L i r ∉ skeleton T 2 := by
    intro i hi r hr h
    obtain ⟨y, hy, he⟩ := hR.edge_points.subset ⟨hchord hi (Ioo_subset_Icc_self hr), h⟩
    rcases mem_chord_cases hu hnP (hRi hi) (hLc hi (Ioo_subset_Icc_self hr)) with h | ⟨hsupp, -⟩
    · rcases h with h | h
      · exact hr.1.ne' (hLinj hi (h.trans (AffineMap.lineMap_apply_zero _ _).symm))
      · exact hr.2.ne (hLinj hi (h.trans (AffineMap.lineMap_apply_one _ _).symm))
    · obtain ⟨v, hv, hv'⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (show y.1.card < i.1.card by
          rw [P.card_fst hy, card_of_mem_triangles (hRi hi).1]; norm_num)
      exact (hsupp v).2 hv (by rw [← he]; exact (place_eq_zero_iff hu hy).2 hv')
  have huniq : ∀ {i j}, i ∈ R → j ∈ R → ∀ {r s}, r ∈ Ioo (0 : ℝ) 1 → s ∈ Icc (0 : ℝ) 1 →
      L i r = L j s → i = j ∧ r = s := by
    intro i j hi hj r s hr hs he
    obtain ⟨hF, hz⟩ := hP.chord_eq_of_mem hT hnP hu (hRi hi) (hRi hj)
      (hLc hi (Ioo_subset_Icc_self hr)) (he ▸ hLc hj hs) fun y hy h => hno2 hi hr
        (h ▸ (hR.edge_points.ge (mem_image_of_mem _ hy)).2)
    obtain rfl : i = j := by
      refine Prod.ext hF (hz.resolve_right fun h => (hR₂ _ _ (hRi hi)).1 hi ?_).symm
      rwa [← h, hF]
    exact ⟨rfl, hLinj hi he⟩
  -- the cuts on each chord
  have hM : ∀ i, ∃ M : Finset ℝ, i ∈ R → ∀ r, r ∈ M ↔ r ∈ Ioo (0 : ℝ) 1 ∧ L i r ∈ X := fun i => by
    by_cases hi : i ∈ R
    · refine ⟨((hfin.preimage (hLinj hi).injOn).subset (fun r hr =>
        (⟨hchord hi (Ioo_subset_Icc_self hr.1), hr.2⟩ : L i r ∈ chordSet P u ∩ X))).toFinset,
        fun _ r => Set.Finite.mem_toFinset _⟩
    · exact ⟨∅, fun h => absurd h hi⟩
  choose M hM using hM
  have hJ : ∀ i, ∃ J : Finset (ℝ × ℝ), i ∈ R →
      (∀ j ∈ J, (0 : ℝ) ≤ j.1 ∧ j.1 < j.2 ∧ j.2 ≤ 1 ∧ (j.1 = 0 ∨ j.1 ∈ M i) ∧
        (j.2 = 1 ∨ j.2 ∈ M i) ∧ ∀ m ∈ M i, m ∉ Ioo j.1 j.2) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∃ j ∈ J, t ∈ Icc j.1 j.2) ∧
      (∀ j ∈ J, ∀ k ∈ J, j ≠ k → j.2 ≤ k.1 ∨ k.2 ≤ j.1) ∧
      (∀ m ∈ M i, (∃ j ∈ J, j.2 = m) ∧ ∃ j ∈ J, j.1 = m) ∧
      ∀ g : ℝ → ℝ, ∑ j ∈ J, (g j.2 - g j.1) = g 1 - g 0 := fun i => by
    by_cases hi : i ∈ R
    · obtain ⟨J, hJ⟩ := exists_intervals (M i) 0 1 zero_lt_one fun r hr => ((hM i hi r).1 hr).1
      exact ⟨J, fun _ => hJ⟩
    · exact ⟨∅, fun h => absurd h hi⟩
  choose J hJ using hJ
  let S : Finset (Σ _ : Finset V × (Finset V × ℤ), ℝ × ℝ) := R.sigma J
  let f : (Σ _ : Finset V × (Finset V × ℤ), ℝ × ℝ) → Atom V := fun a =>
    (a.1.1, L a.1 a.2.1, L a.1 a.2.2)
  have hS : ∀ {a}, a ∈ S → a.1 ∈ R ∧ a.2 ∈ J a.1 := fun h => Finset.mem_sigma.1 h
  have hbd : ∀ {a}, a ∈ S → a.2.1 < a.2.2 ∧ a.2.1 ∈ Icc (0 : ℝ) 1 ∧ a.2.2 ∈ Icc (0 : ℝ) 1 :=
    fun {a} ha => by
    obtain ⟨h₁, h₂, h₃, -⟩ := (hJ _ (hS ha).1).1 _ (hS ha).2
    exact ⟨h₂, ⟨h₁, h₂.le.trans h₃⟩, h₁.trans h₂.le, h₃⟩
  -- a common point of two segments is an end of the first
  have hmeet : ∀ {a b}, a ∈ S → b ∈ S → a ≠ b → ∀ {r s}, r ∈ Icc a.2.1 a.2.2 →
      s ∈ Icc b.2.1 b.2.2 → L a.1 r = L b.1 s → r = a.2.1 ∨ r = a.2.2 := by
    intro a b ha hb hne r s hr hs he
    obtain ⟨hlt, ha₁, ha₂⟩ := hbd ha
    rcases hr.1.lt_or_eq with h₁ | h₁
    swap
    · exact Or.inl h₁.symm
    rcases hr.2.lt_or_eq with h₂ | h₂
    swap
    · exact Or.inr h₂
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨(hbd hb).2.1.1.trans hs.1, hs.2.trans (hbd hb).2.2.2⟩
    obtain ⟨he₁, rfl⟩ := huniq (hS ha).1 (hS hb).1
      ⟨ha₁.1.trans_lt h₁, h₂.trans_le ha₂.2⟩ hs' he
    rcases (hJ _ (hS ha).1).2.2.1 _ (hS ha).2 _ (he₁ ▸ (hS hb).2)
      (fun h => hne (Sigma.ext he₁ (heq_of_eq h))) with h | h
    · exact absurd (h₂.trans_le (h.trans hs.1)) (lt_irrefl r)
    · exact absurd ((hs.2.trans h).trans_lt h₁) (lt_irrefl r)
  have hfinj : InjOn f S := by
    intro a ha b hb he
    by_contra hne
    obtain ⟨hlt, -⟩ := hbd ha
    have hmid : (a.2.1 + a.2.2) / 2 ∈ Icc a.2.1 a.2.2 := ⟨by linarith, by linarith⟩
    have hs : L a.1 ((a.2.1 + a.2.2) / 2) ∈ segment ℝ (L b.1 b.2.1) (L b.1 b.2.2) := by
      have h := mem_image_of_mem (L a.1) hmid
      rw [← hseg _ hlt.le] at h
      simp only [f, Prod.mk.injEq] at he
      rwa [he.2.1, he.2.2] at h
    rw [hseg _ (hbd hb).1.le] at hs
    obtain ⟨s, hs, hse⟩ := hs
    rcases hmeet ha hb hne hmid hs hse.symm with h | h <;> linarith
  have hmemI : ∀ {i}, i ∈ S.image f ↔ ∃ a ∈ S, f a = i := Finset.mem_image
  refine ⟨S.image f, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp only [Finset.forall_mem_image, f]
    exact fun a ha h => (hbd ha).1.ne (hLinj (hS ha).1 h)
  · simp only [Finset.forall_mem_image, f]
    intro a ha
    obtain ⟨hlt, ha₁, ha₂⟩ := hbd ha
    obtain ⟨-, -, -, h₄, h₅, -⟩ := (hJ _ (hS ha).1).1 _ (hS ha).2
    refine ⟨a.1.2, hRi (hS ha).1, ?_, ?_, ?_⟩
    · exact (convex_segment _ _).segment_subset (hLc (hS ha).1 ha₁) (hLc (hS ha).1 ha₂)
    · rcases h₄ with h | h
      · exact Or.inl (by rw [h]; exact AffineMap.lineMap_apply_zero _ _)
      · exact Or.inr (Or.inr ((hM _ (hS ha).1 _).1 h).2)
    · rcases h₅ with h | h
      · exact Or.inr (Or.inl (by rw [h]; exact AffineMap.lineMap_apply_one _ _))
      · exact Or.inr (Or.inr ((hM _ (hS ha).1 _).1 h).2)
  · simp only [Finset.forall_mem_image, f]
    intro a ha p hp
    obtain ⟨hlt, ha₁, ha₂⟩ := hbd ha
    rw [← image_openSegment, openSegment_eq_Ioo hlt] at hp
    obtain ⟨r, hr, rfl⟩ := hp
    have hr' : r ∈ Ioo (0 : ℝ) 1 := ⟨ha₁.1.trans_lt hr.1, hr.2.trans_le ha₂.2⟩
    exact ⟨fun hX => ((hJ _ (hS ha).1).1 _ (hS ha).2).2.2.2.2.2 r
      ((hM _ (hS ha).1 r).2 ⟨hr', hX⟩) hr, hno2 (hS ha).1 hr'⟩
  · refine Subset.antisymm (fun p hp => ?_) (iUnion₂_subset ?_)
    · obtain ⟨⟨F, x⟩, hi, hp⟩ := mem_iUnion₂.1 hp
      have hx := Pattern.mem_incidences.1 hi
      obtain ⟨i, hiR, hpi⟩ : ∃ i ∈ R, p ∈ segment ℝ (place u i.2) (place u (P.partner i.1 i.2)) := by
        by_cases h : (F, x) ∈ R
        · exact ⟨_, h, hp⟩
        · refine ⟨(F, P.partner F x), by_contra fun h' => h ((hR₂ F x hx).2 h'), ?_⟩
          rwa [hx.partner_partner, segment_symm]
      rw [segment_eq_image_lineMap] at hpi
      obtain ⟨r, hr, rfl⟩ := hpi
      obtain ⟨j, hj, hrj⟩ := (hJ i hiR).2.1 r hr
      refine mem_iUnion₂.2 ⟨f ⟨i, j⟩, hmemI.2 ⟨⟨i, j⟩, Finset.mem_sigma.2 ⟨hiR, hj⟩, rfl⟩, ?_⟩
      rw [hseg i (((hJ i hiR).1 j hj).2.1.le)]
      exact mem_image_of_mem _ hrj
    · simp only [Finset.forall_mem_image, f]
      intro a ha
      rw [hseg _ (hbd ha).1.le]
      rintro _ ⟨r, hr, rfl⟩
      exact hchord (hS ha).1 ⟨(hbd ha).2.1.1.trans hr.1, hr.2.trans (hbd ha).2.2.2⟩
  · simp only [Finset.forall_mem_image, f]
    intro a ha b hb hne p hp
    rw [hseg _ (hbd ha).1.le, hseg _ (hbd hb).1.le] at hp
    obtain ⟨⟨r, hr, rfl⟩, s, hs, he⟩ := hp
    exact (hmeet ha hb (fun h => hne (by rw [h])) hr hs he.symm).imp (congrArg _) (congrArg _)
  · intro F x hx
    -- the chord at the point, oriented
    obtain ⟨i, hiR, hiF, e, he, hi2⟩ : ∃ i ∈ R, i.1 = F ∧
        ∃ e : ℝ, (e = 0 ∨ e = 1) ∧ L i e = place u x := by
      by_cases h : (F, x) ∈ R
      · exact ⟨_, h, rfl, 0, Or.inl rfl, AffineMap.lineMap_apply_zero _ _⟩
      · refine ⟨(F, P.partner F x), by_contra fun h' => h ((hR₂ F x hx).2 h'), rfl, 1, Or.inr rfl,
          ?_⟩
        simp [L, hx.partner_partner]
    obtain ⟨j, hj, hej⟩ := (hJ i hiR).2.1 e (by rcases he with rfl | rfl <;> simp)
    have hej' : e = j.1 ∨ e = j.2 := by
      obtain ⟨h₁, -, h₃, -⟩ := (hJ i hiR).1 j hj
      rcases he with rfl | rfl
      exacts [Or.inl (h₁.antisymm hej.1), Or.inr (hej.2.antisymm h₃)]
    have haS : (⟨i, j⟩ : Σ _ : Finset V × (Finset V × ℤ), ℝ × ℝ) ∈ S :=
      Finset.mem_sigma.2 ⟨hiR, hj⟩
    refine ⟨f ⟨i, j⟩, ⟨hmemI.2 ⟨_, haS, rfl⟩, hiF, by rw [← hi2]; exact hej'.imp (congrArg _) (congrArg _)⟩, ?_⟩
    rintro _ ⟨hk, hkF, hkx⟩
    obtain ⟨b, hb, rfl⟩ := hmemI.1 hk
    obtain ⟨hb1, hb2⟩ := hS hb
    obtain ⟨s, hs, hs'⟩ : ∃ s ∈ Icc (0 : ℝ) 1, (s = b.2.1 ∨ s = b.2.2) ∧ L b.1 s = place u x :=
      hkx.elim (fun h => ⟨_, (hbd hb).2.1, Or.inl rfl, h.symm⟩)
        fun h => ⟨_, (hbd hb).2.2, Or.inr rfl, h.symm⟩
    -- a place of an end
    obtain ⟨hse, hsx⟩ : (s = 0 ∨ s = 1) ∧ (b.1.2 = x ∨ P.partner b.1.1 b.1.2 = x) := by
      have h01 : ¬ (0 < s ∧ s < 1) := fun h => hno2 hb1 h
        (hs'.2 ▸ (hR.edge_points.ge (mem_image_of_mem _ hx.2.1)).2)
      obtain rfl | rfl : s = 0 ∨ s = 1 := by
        rcases hs.1.lt_or_eq with h | h
        exacts [Or.inr (hs.2.antisymm (not_lt.1 fun h' => h01 ⟨h, h'⟩)), Or.inl h.symm]
      · exact ⟨Or.inl rfl, Or.inl (injOn_place hu (hRi hb1).2.1 hx.2.1
          ((AffineMap.lineMap_apply_zero _ _).symm.trans hs'.2))⟩
      · exact ⟨Or.inr rfl, Or.inr (injOn_place hu (hRi hb1).partner.2.1 hx.2.1
          ((AffineMap.lineMap_apply_one _ _).symm.trans hs'.2))⟩
    have hbi : b.1 = i := by
      have hbF : b.1.1 = F := hkF
      have hbR : (F, b.1.2) ∈ R := by rw [← hbF]; exact hb1
      have hb12 : b.1.2 = x ∨ b.1.2 = P.partner F x := hsx.imp_right fun h => by
        rw [← h, hbF, (hbF ▸ hRi hb1 : P.IsIncidence F b.1.2).partner_partner]
      have hi12 : i.2 = x ∨ i.2 = P.partner F x := by
        have := hRi hiR
        rcases he with rfl | rfl
        · exact Or.inl (injOn_place hu this.2.1 hx.2.1
            ((AffineMap.lineMap_apply_zero _ _).symm.trans hi2))
        · refine Or.inr ?_
          rw [← injOn_place hu this.partner.2.1 hx.2.1
            ((AffineMap.lineMap_apply_one _ _).symm.trans hi2), hiF,
            (hiF ▸ this : P.IsIncidence F i.2).partner_partner]
      have hiR' : (F, i.2) ∈ R := by rw [← hiF]; exact hiR
      refine Prod.ext (hbF.trans hiF.symm) ?_
      rcases hb12 with h | h <;> rcases hi12 with h' | h' <;> rw [h, h'] <;> rw [h] at hbR <;>
        rw [h'] at hiR'
      exacts [absurd hiR' ((hR₂ F x hx).1 hbR), absurd hbR ((hR₂ F x hx).1 hiR')]
    obtain ⟨hs1, hs2⟩ := hs'
    rw [hbi] at hs2 hb2
    obtain rfl : s = e := hLinj hiR (hs2.trans hi2.symm)
    by_contra hne
    have hne' : b.2 ≠ j := fun h => hne (congrArg f (Sigma.ext hbi (heq_of_eq h)))
    obtain ⟨hc₁, hc₂, hc₃, -⟩ := (hJ i hiR).1 _ hb2
    obtain ⟨hd₁, hd₂, hd₃, -⟩ := (hJ i hiR).1 j hj
    rcases (hJ i hiR).2.2.1 _ hb2 j hj hne' with h | h <;> rcases hs1 with e₁ | e₁ <;>
      rcases hej' with e₂ | e₂ <;> rcases hse with e₃ | e₃ <;> linarith
  · rintro p ⟨hp, hpX⟩
    obtain ⟨⟨F, x⟩, hi, hps⟩ := mem_iUnion₂.1 hp
    have hx := Pattern.mem_incidences.1 hi
    have hp2 : p ∉ skeleton T 2 := disjoint_left.1 hin ⟨hp, hpX⟩
    obtain ⟨i, hiR, hpi⟩ : ∃ i ∈ R, p ∈ segment ℝ (place u i.2) (place u (P.partner i.1 i.2)) := by
      by_cases h : (F, x) ∈ R
      · exact ⟨_, h, hps⟩
      · refine ⟨(F, P.partner F x), by_contra fun h' => h ((hR₂ F x hx).2 h'), ?_⟩
        rwa [hx.partner_partner, segment_symm]
    rw [segment_eq_image_lineMap] at hpi
    obtain ⟨r, hr, rfl⟩ := hpi
    have hpl : ∀ {y}, y ∈ P.pts → L i r ≠ place u y := fun hy h =>
      hp2 (h ▸ (hR.edge_points.ge (mem_image_of_mem _ hy)).2)
    have hr' : r ∈ Ioo (0 : ℝ) 1 := ⟨hr.1.lt_of_ne fun h => hpl (hRi hiR).2.1
        (by rw [← h]; exact AffineMap.lineMap_apply_zero _ _),
      hr.2.lt_of_ne fun h => hpl (hRi hiR).partner.2.1
        (by rw [h]; exact AffineMap.lineMap_apply_one _ _)⟩
    have hrM : r ∈ M i := (hM i hiR r).2 ⟨hr', hpX⟩
    obtain ⟨⟨j, hj, hjr⟩, k, hk, hkr⟩ := (hJ i hiR).2.2.2.1 r hrM
    refine ⟨f ⟨i, j⟩, hmemI.2 ⟨⟨i, j⟩, Finset.mem_sigma.2 ⟨hiR, hj⟩, rfl⟩,
      f ⟨i, k⟩, hmemI.2 ⟨⟨i, k⟩, Finset.mem_sigma.2 ⟨hiR, hk⟩, rfl⟩, rfl, congrArg (L i) hjr,
      congrArg (L i) hkr, ?_, ?_⟩
    · have h₁ := ((hJ i hiR).1 j hj).2.1
      have h₂ := ((hJ i hiR).1 k hk).2.1
      exact mem_openSegment_lineMap (by linarith) ⟨by linarith, by linarith⟩
    rintro _ hk' hend
    obtain ⟨b, hb, rfl⟩ := hmemI.1 hk'
    obtain ⟨s, hsb, hs⟩ : ∃ s, (s = b.2.1 ∨ s = b.2.2) ∧ L i r = L b.1 s :=
      hend.elim (fun h => ⟨_, Or.inl rfl, h⟩) fun h => ⟨_, Or.inr rfl, h⟩
    obtain ⟨hbi, rfl⟩ := huniq hiR (hS hb).1 hr'
      (by rcases hsb with rfl | rfl; exacts [(hbd hb).2.1, (hbd hb).2.2]) hs
    have hb2 : b.2 ∈ J i := hbi ▸ (hS hb).2
    obtain ⟨hb₁, hb₂, hb₃, -⟩ := (hJ i hiR).1 _ hb2
    obtain ⟨hj₁, hj₂, hj₃, -⟩ := (hJ i hiR).1 _ hj
    obtain ⟨hk₁, hk₂, hk₃, -⟩ := (hJ i hiR).1 _ hk
    rcases hsb with hsb | hsb
    · refine Or.inr (congrArg f (Sigma.ext hbi.symm (heq_of_eq ?_)))
      by_contra hne
      rcases (hJ i hiR).2.2.1 _ hb2 k hk hne with h | h <;> linarith
    · refine Or.inl (congrArg f (Sigma.ext hbi.symm (heq_of_eq ?_)))
      by_contra hne
      rcases (hJ i hiR).2.2.1 _ hb2 j hj hne with h | h <;> linarith
  · rw [Finset.sum_image hfinj, Finset.sum_sigma]
    have h : ∀ i ∈ R, ∑ j ∈ J i, chordLength (f ⟨i, j⟩).1 (f ⟨i, j⟩).2.1 (f ⟨i, j⟩).2.2 =
        chordAt u i.1 i.2 (P.partner i.1 i.2) := fun i hi => by
      rw [Finset.sum_congr rfl fun j hj => chordLength_lineMap i.1 _ _ ((hJ i hi).1 j hj).2.1.le]
      dsimp only
      rw [← Finset.sum_mul, show ∑ j ∈ J i, (j.2 - j.1) = (1 : ℝ) from
        ((hJ i hi).2.2.2.2 id).trans (sub_zero 1), one_mul]
      rfl
    rw [Finset.sum_congr rfl h, ← Finset.sum_sdiff hR₁]
    have e : ∑ q ∈ P.incidences \ R, chordAt u q.1 q.2 (P.partner q.1 q.2) =
        ∑ q ∈ R, chordAt u q.1 q.2 (P.partner q.1 q.2) := by
      refine Finset.sum_nbij' (fun q => (q.1, P.partner q.1 q.2))
        (fun q => (q.1, P.partner q.1 q.2)) (fun q hq => ?_) (fun q hq => ?_) (fun q hq => ?_)
        (fun q hq => ?_) fun q hq => ?_
      · obtain ⟨hq, hq'⟩ := Finset.mem_sdiff.1 hq
        exact by_contra fun h => hq' ((hR₂ _ _ (Pattern.mem_incidences.1 hq)).2 h)
      · exact Finset.mem_sdiff.2 ⟨Pattern.mem_incidences.2 (hRi hq).partner,
          (hR₂ _ _ (hRi hq)).1 hq⟩
      · exact Prod.ext rfl (Pattern.mem_incidences.1 (Finset.mem_sdiff.1 hq).1).partner_partner
      · exact Prod.ext rfl (hRi hq).partner_partner
      · rw [(Pattern.mem_incidences.1 (Finset.mem_sdiff.1 hq).1).partner_partner, chordAt_comm]
    rw [e]
    ring

end EquivariantSphere

end
