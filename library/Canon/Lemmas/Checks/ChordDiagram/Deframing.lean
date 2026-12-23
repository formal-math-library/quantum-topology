/-
The deframing of a drawn chord diagram.
-/
import Canon.Lemmas.ChordDiagram.Deframing
import Canon.Lemmas.ChordDiagram.DegreeSmall
import Canon.Lemmas.Checks.ChordDiagram.GaussCode

/-!
# Deframing a drawn chord diagram

The deframing of a chord diagram `D` on a circle is the sum of `(-Θ) ^ (n - |J|) · D_J` over the
sets `J` of chords of `D`, where `n` is the number of chords of `D`, the diagram `D_J` has only the
chords in `J`, and `Θ` is the diagram with one chord. The library computes it from a Gauss code, by
making chords isolated. Here the formula is proved for chords drawn on a round circle.

## Main definitions

* `Checks.Chords.keep`: some chords of a drawing.

## Main results

* `Checks.Chords.unframedSection_diagram`: the section `ChordDiagram.unframedSection` of the
  projection onto unframed chord diagrams, in a drawing.
-/

open ChordDiagram

namespace Checks.Chords

/-- The chords of `S` that belong to `J`. -/
def keep {X : Type*} (S : Chords X) (J : Set (Sym2 X)) : Chords X :=
  S.restrict (s := S.pairs ∩ J) Set.inter_subset_left

/-- Different entries of a reading have different places. -/
theorem IsReadAlong.eq_of_place_eq {S : Chords (Fin 1 × Circle)} {l : Fin 1 → List (ℝ × ℕ)}
    (h : S.IsReadAlong l) {p q : ℝ × ℕ} (hp : p ∈ l 0) (hq : q ∈ l 0)
    (hpq : place ((0 : Fin 1), p.1) = place (0, q.1)) : p = q :=
  List.inj_on_of_nodup_map ((h.isTurn 0).1.imp ne_of_lt) hp hq
    ((h.isTurn 0).eq_of_exp_eq (List.mem_map_of_mem hp) (List.mem_map_of_mem hq)
      (congrArg Prod.snd hpq))

/-- In a reading of a drawing on one circle every letter names a chord: the one whose ends are the
places with this letter. -/
theorem IsReadAlong.exists_chord {S : Chords (Fin 1 × Circle)} {l : Fin 1 → List (ℝ × ℕ)}
    (h : S.IsReadAlong l) : ∃ φ : ℕ → Sym2 (Fin 1 × Circle), ∀ p ∈ l 0, φ p.2 ∈ S.pairs ∧
      ∀ q ∈ l 0, place (0, q.1) ∈ φ p.2 ↔ q.2 = p.2 := by
  have key : ∀ a, ∃ x, ∀ p ∈ l 0, p.2 = a → x ∈ S.pairs ∧
      ∀ q ∈ l 0, place (0, q.1) ∈ x ↔ q.2 = a := fun a => by
    by_cases ha : ∃ p ∈ l 0, p.2 = a
    · obtain ⟨p, hp, rfl⟩ := ha
      obtain ⟨x, hx, hpx⟩ := h.mem_feet (place (0, p.1), p.2) ⟨p, hp, rfl, rfl⟩
      refine ⟨x, fun _ _ _ => ⟨hx, fun q hq => ?_⟩⟩
      obtain ⟨c, r, hr, c', r', hr', hne, hrr, rfl⟩ := h.mem_pairs_iff.1 hx
      obtain rfl : c = 0 := Subsingleton.elim _ _
      obtain rfl : c' = 0 := Subsingleton.elim _ _
      have hmem : ∀ q ∈ l 0, place (0, q.1) ∈ s(place ((0 : Fin 1), r.1), place (0, r'.1)) ↔
          q = r ∨ q = r' := fun q hq => by
        rw [Sym2.mem_iff]
        exact or_congr ⟨h.eq_of_place_eq hq hr, fun h => h ▸ rfl⟩
          ⟨h.eq_of_place_eq hq hr', fun h => h ▸ rfl⟩
      have hpr : p.2 = r.2 := by
        rcases (hmem p hp).1 hpx with rfl | rfl
        exacts [rfl, hrr.symm]
      rw [hmem q hq, hpr]
      refine ⟨?_, fun h1 => ?_⟩
      · rintro (rfl | rfl)
        exacts [rfl, hrr.symm]
      · exact (h.eq_or_eq hr hr' hq hne hrr h1.symm).imp (congrArg Prod.snd) (congrArg Prod.snd)
    · exact ⟨s((0, 1), (0, 1)), fun p hp h => absurd ⟨p, hp, h⟩ ha⟩
  choose φ hφ using key
  exact ⟨φ, fun p hp => hφ p.2 p hp rfl⟩

/-- Leaving out chords of a drawing leaves out their letters in the readings. -/
theorem IsReadAlong.keep {S : Chords (Fin 1 × Circle)} {l : Fin 1 → List (ℝ × ℕ)}
    (h : S.IsReadAlong l) {φ : ℕ → Sym2 (Fin 1 × Circle)}
    (hφ : ∀ p ∈ l 0, φ p.2 ∈ S.pairs ∧ ∀ q ∈ l 0, place (0, q.1) ∈ φ p.2 ↔ q.2 = p.2)
    {J : Finset ℕ} (hJ : ∀ a ∈ J, ∃ p ∈ l 0, p.2 = a) :
    (S.keep (φ '' J)).IsReadAlong fun c => (l c).filter fun p => p.2 ∈ J := by
  have hends : ∀ P, P ∈ ends (fun c => (l c).filter fun p => p.2 ∈ J) ↔ P ∈ ends l ∧ P.2 ∈ J := by
    intro P
    simp only [ends, Set.mem_ofPred_eq, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨p, ⟨hp, hpJ⟩, h1, h2⟩
      exact ⟨⟨p, hp, h1, h2⟩, h2 ▸ hpJ⟩
    · rintro ⟨⟨p, hp, h1, h2⟩, hPJ⟩
      exact ⟨p, ⟨hp, h2 ▸ hPJ⟩, h1, h2⟩
  -- an end belongs to the chord that its letter names
  have hmem : ∀ P ∈ ends l, φ P.2 ∈ S.pairs ∧ ∀ a ∈ J, P.1 ∈ φ a ↔ P.2 = a := by
    rintro ⟨⟨c, z⟩, b⟩ ⟨p, hp, h1, h2⟩
    obtain rfl : c = 0 := Subsingleton.elim _ _
    dsimp only at hp h1 h2 ⊢
    subst h1 h2
    refine ⟨(hφ p hp).1, fun a ha => ?_⟩
    obtain ⟨q, hq, rfl⟩ := hJ a ha
    exact (hφ q hq).2 p hp
  refine ⟨fun c => (h.isTurn c).sublist (List.filter_sublist.map _), fun P hP => ?_, ?_⟩
  · obtain ⟨hP, hPJ⟩ := (hends P).1 hP
    exact ⟨φ P.2, ⟨(hmem P hP).1, P.2, hPJ, rfl⟩, ((hmem P hP).2 _ hPJ).2 rfl⟩
  · ext x
    constructor
    · rintro ⟨hx, a, ha, rfl⟩
      obtain ⟨P, hP, Q, hQ, h1, h2, h3⟩ := h.pairs_eq ▸ hx
      have hPa : P.2 = a := ((hmem P hP).2 a ha).1 (h3 ▸ Sym2.mem_mk_left _ _)
      exact ⟨P, (hends P).2 ⟨hP, hPa ▸ ha⟩, Q, (hends Q).2 ⟨hQ, h2 ▸ hPa ▸ ha⟩, h1, h2, h3⟩
    · rintro ⟨P, hP, Q, hQ, h1, h2, rfl⟩
      obtain ⟨hP, hPJ⟩ := (hends P).1 hP
      have hx : s(P.1, Q.1) ∈ S.pairs :=
        h.pairs_eq ▸ ⟨P, hP, Q, ((hends Q).1 hQ).1, h1, h2, rfl⟩
      exact ⟨hx, P.2, hPJ, S.eq_of_mem _ (hmem P hP).1 _ hx P.1 (((hmem P hP).2 _ hPJ).2 rfl)
        (Sym2.mem_mk_left _ _)⟩

/-- **The section of the projection onto unframed chord diagrams.** It sends the class of a drawn
diagram `D` with `n` chords to the sum of `(-Θ) ^ (n - |J|) · D_J` over the sets `J` of chords,
where the diagram `D_J` has only the chords in `J` and `Θ` is the diagram with one chord. -/
theorem unframedSection_diagram (R : Type*) [CommRing R] (S T : Chords (Fin 1 × Circle))
    (hT : T.pairs.ncard = 1) :
    unframedSection R 1 (ReducedSpace.of R S.diagram) =
      ∑ J ∈ S.finite.toFinset.powerset, (-Space.of R T.diagram) ^ (S.pairs.ncard - J.card) *
        Space.of R (S.keep J).diagram := by
  classical
  obtain ⟨w, hw, hD⟩ := S.diagram.exists_mk
  obtain ⟨l, hlw, hl⟩ := (diagram_eq_mk_iff hw).1 hD
  obtain ⟨φ, hφ⟩ := hl.exists_chord
  have hJ : ∀ a ∈ (w 0).toFinset, ∃ p ∈ l 0, p.2 = a := fun a ha => by
    rw [List.mem_toFinset, ← hlw] at ha
    exact List.mem_map.1 ha
  have hinj : Set.InjOn φ (w 0).toFinset := fun a ha b hb hab => by
    obtain ⟨p, hp, rfl⟩ := hJ a ha
    obtain ⟨q, hq, rfl⟩ := hJ b hb
    exact ((hφ q hq).2 p hp).1 (hab ▸ ((hφ p hp).2 p hp).2 rfl)
  have himage : S.finite.toFinset = (w 0).toFinset.image φ := by
    ext x
    rw [Set.Finite.mem_toFinset, Finset.mem_image]
    constructor
    · intro hx
      obtain ⟨c, p, hp, c', q, hq, -, -, rfl⟩ := hl.mem_pairs_iff.1 hx
      obtain rfl : c = 0 := Subsingleton.elim _ _
      exact ⟨p.2, List.mem_toFinset.2 (hlw 0 ▸ List.mem_map_of_mem hp),
        S.eq_of_mem _ (hφ p hp).1 _ hx _ (((hφ p hp).2 p hp).2 rfl) (Sym2.mem_mk_left _ _)⟩
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨p, hp, rfl⟩ := hJ a ha
      exact (hφ p hp).1
  have hcard : S.pairs.ncard = (w 0).toFinset.card := by
    rw [Set.ncard_eq_toFinset_card _ S.finite, himage, Finset.card_image_of_injOn hinj]
  have hT' : T.diagram = OnCircles.mk ![[0, 0]] (by decide) :=
    (OnCircles.order_eq_one_iff _).1 ((order_diagram T).trans hT)
  rw [himage, Finset.powerset_image,
    Finset.sum_image (Finset.image_injOn_powerset_of_injOn hinj), hD, hT', hcard,
    unframedSection_of, ← deframe_of, deframe_of_mk_eq_sum_pow_mul]
  refine Finset.sum_congr rfl fun J hJw => ?_
  have hJw' := Finset.mem_powerset.1 hJw
  rw [Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.2 hJw')),
    Space.ofWords_of_isCode R (hw.filter _), Finset.coe_image]
  congr 2
  refine ((diagram_eq_mk_iff (hw.filter _)).2 ⟨_, fun c => ?_,
    hl.keep hφ fun a ha => hJ a (hJw' ha)⟩).symm
  obtain rfl : c = 0 := Subsingleton.elim _ _
  rw [← hlw, List.filter_map]
  rfl

end Checks.Chords
