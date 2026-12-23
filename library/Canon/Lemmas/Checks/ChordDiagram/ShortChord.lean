/-
Chords between neighbouring points of a drawing, and isolated chords modulo four-term relations.
-/
import Canon.Lemmas.Checks.ChordDiagram.FourTerm

/-!
# Short chords

The framing independence relation is stated in two ways: with the diagrams that have an isolated
chord, and with those in which a chord joins two neighbouring points. A chord of the second kind is
isolated. Conversely, modulo the four-term relations a diagram with an isolated chord is equal to a
diagram in which this chord joins two neighbouring points.

## Main results

* `Checks.Chords.hasShortChord_iff`: short chords in terms of Gauss codes.
* `Checks.Chords.exists_short_of_isolated`: isolated chords can be made short.
-/

open ChordDiagram

namespace Checks.Chords

variable {k : ℕ} {S : Chords (Fin k × Circle)} {l : Fin k → List (ℝ × ℕ)}

/-- A drawing has a chord between two neighbouring points of a circle. -/
def HasShortChord (S : Chords (Fin k × Circle)) : Prop :=
  ∃ p q, s(p, q) ∈ S.pairs ∧ IsNext S.feet p q

/-- The ends of the chords are the places of the entries of a reading. -/
theorem IsReadAlong.mem_feet_iff (h : S.IsReadAlong l) {x : Fin k × Circle} :
    x ∈ S.feet ↔ ∃ p ∈ l x.1, x = place (x.1, p.1) := by
  constructor
  · rintro ⟨y, hy, hx⟩
    obtain ⟨c, p, hp, c', q, hq, -, -, rfl⟩ := h.mem_pairs_iff.1 hy
    rcases Sym2.mem_iff.1 hx with rfl | rfl
    · exact ⟨p, hp, rfl⟩
    · exact ⟨q, hq, rfl⟩
  · rintro ⟨p, hp, hx⟩
    exact h.mem_feet (x, p.2) ⟨p, hp, congrArg Prod.snd hx, rfl⟩

/-- A chord that is read with two letters in a row is short. -/
theorem IsReadAlong.hasShortChord (h : S.IsReadAlong l) {c : Fin k} {p q : ℝ × ℕ}
    {v : List (ℝ × ℕ)} (hc : l c = p :: q :: v) (hpq : p.2 = q.2) : HasShortChord S := by
  have hT := h.isTurn c
  rw [hc, List.map_cons, List.map_cons] at hT
  have h1 := List.pairwise_cons.1 hT.1
  have h2 := List.pairwise_cons.1 h1.2
  have hpq' : p.1 < q.1 := h1.1 _ List.mem_cons_self
  have hlt : ∀ x ∈ p.1 :: q.1 :: v.map Prod.fst, x < p.1 + 2 * Real.pi := fun x hx =>
    hT.2 x hx _ List.mem_cons_self
  refine ⟨place (c, p.1), place (c, q.1), h.mem_pairs_iff.2 ⟨c, p, by simp [hc], c, q,
    by simp [hc], fun h3 => hpq'.ne (congrArg (fun z => z.2.1) h3), hpq, rfl⟩, c, p.1, q.1, hpq',
    hlt _ (by simp), rfl, rfl, fun u hu hf => ?_⟩
  obtain ⟨r, hr, hur⟩ := h.mem_feet_iff.1 hf
  have hr' : r.1 ∈ p.1 :: q.1 :: v.map Prod.fst := by
    have := List.mem_map_of_mem (f := Prod.fst) hr
    rwa [show l (place (c, u)).1 = _ from hc] at this
  have hpr : p.1 ≤ r.1 := by
    rcases List.mem_cons.1 hr' with h3 | h3
    · exact h3.ge
    · exact (h1.1 _ h3).le
  have h3 := eq_of_exp_eq_of_mem_Ico (a := p.1) ⟨hu.1.le, hu.2.trans (hlt _ (by simp))⟩
    ⟨hpr, hlt _ hr'⟩ (congrArg Prod.snd hur)
  rw [← h3] at hr'
  rcases List.mem_cons.1 hr' with h4 | h4
  · exact hu.1.ne' h4
  rcases List.mem_cons.1 h4 with h5 | h5
  · exact hu.2.ne h5
  · exact hu.2.not_gt (h2.1 _ h5)

/-- A drawing may be read from any end of a chord on. -/
theorem IsReadAlong.exists_cons (h : S.IsReadAlong l) {x : Fin k × Circle} (hx : x ∈ S.feet) :
    ∃ (l' : Fin k → List (ℝ × ℕ)) (p : ℝ × ℕ) (v : List (ℝ × ℕ)), S.IsReadAlong l' ∧
      l' x.1 = p :: v ∧ x = place (x.1, p.1) ∧
      ∀ c, (l c).map Prod.snd ~r (l' c).map Prod.snd := by
  obtain ⟨p, hp, hxp⟩ := h.mem_feet_iff.1 hx
  obtain ⟨A, B, hAB⟩ := List.append_of_mem hp
  obtain ⟨l', hl', he⟩ := h.exists_rotate fun _ => (A.map (Prod.map Circle.exp id)).length
  have h1 := he x.1
  rw [hAB, List.map_append, List.rotate_append_length_eq, List.map_cons, List.cons_append] at h1
  obtain ⟨q, v, hc, hq, -⟩ := List.map_eq_cons_iff.1 h1
  refine ⟨l', q, v, hl', hc, hxp.trans (Prod.ext rfl (congrArg Prod.fst hq).symm), fun c =>
    ⟨(A.map (Prod.map Circle.exp id)).length, ?_⟩⟩
  simpa [List.map_rotate, Function.comp_def] using (congrArg (List.map Prod.snd) (he c)).symm

/-- A drawing has a short chord exactly when some Gauss code of its diagram has a word that begins
with the same letter twice. -/
theorem hasShortChord_iff : HasShortChord S ↔ ∃ (w : Fin k → List ℕ) (hw : IsCode w) (c : Fin k)
    (a : ℕ) (v : List ℕ), S.diagram = OnCircles.mk w hw ∧ w c = a :: a :: v := by
  constructor
  · rintro ⟨⟨c, z⟩, y, hxy, hnext⟩
    obtain ⟨w, hw, hD⟩ := S.diagram.exists_mk
    obtain ⟨l₀, hlw, hl₀⟩ := (diagram_eq_mk_iff hw).1 hD
    obtain ⟨l, p, v, hl, hc, hx, hrot⟩ := hl₀.exists_cons ⟨_, hxy, Sym2.mem_mk_left _ _⟩
    dsimp only at hc hx
    rw [hx] at hxy hnext
    obtain ⟨u, rfl, hu, hu', hno⟩ := hnext.exists_after
    have hT := hl.isTurn c
    rw [hc, List.map_cons] at hT
    have h1 := List.pairwise_cons.1 hT.1
    obtain ⟨q, hq, hqu⟩ := hl.mem_feet_iff.1 ⟨_, hxy, Sym2.mem_mk_right _ _⟩
    dsimp only [place] at hq
    rw [hc] at hq
    have hq1 : q.1 = u := by
      have h2 : q.1 ∈ p.1 :: v.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) hq
      refine (eq_of_exp_eq_of_mem_Ico ⟨hu.le, hu'⟩ ⟨?_, hT.2 _ h2 _ List.mem_cons_self⟩
        (congrArg Prod.snd hqu)).symm
      rcases List.mem_cons.1 h2 with h3 | h3
      · exact h3.ge
      · exact (h1.1 _ h3).le
    subst hq1
    have hqv : q ∈ v := (List.mem_cons.1 hq).resolve_left fun h2 =>
      hu.ne (congrArg Prod.fst h2).symm
    obtain _ | ⟨r, v⟩ := v
    · simp at hqv
    have hr : r = q := by
      by_contra h2
      have h3 : r.1 < q.1 := (List.pairwise_cons.1 h1.2).1 _
        (List.mem_map_of_mem ((List.mem_cons.1 hqv).resolve_left fun h4 => h2 h4.symm))
      exact hno r.1 ⟨h1.1 _ (by simp), h3⟩ (hl.mem_feet_iff.2 ⟨r, by simp [place, hc], rfl⟩)
    subst hr
    have hpr : p.2 = r.2 := by
      obtain ⟨c₁, p₁, hp₁, c₂, p₂, hp₂, -, h3, h4⟩ := hl.mem_pairs_iff.1 hxy
      have key : ∀ {d : Fin k} {a b : ℝ × ℕ}, a ∈ l c → b ∈ l d → place (c, a.1) = place (d, b.1) →
          a.2 = b.2 := fun {d a b} ha hb h5 => (Prod.ext_iff.1 (eq_of_mem_ends hl.isTurn
        (P := (place (c, a.1), a.2)) (Q := (place (d, b.1), b.2)) ⟨_, ha, rfl, rfl⟩
        ⟨_, hb, rfl, rfl⟩ h5)).2
      rcases Sym2.eq_iff.1 h4 with h5 | h5
      · exact (key (by simp [hc]) hp₁ h5.1).trans (h3.trans (key (by simp [hc]) hp₂ h5.2).symm)
      · exact (key (by simp [hc]) hp₂ h5.1).trans (h3.symm.trans (key (by simp [hc]) hp₁ h5.2).symm)
    have hw' : IsCode fun c => (l c).map Prod.snd := hw.of_isRotated fun c => hlw c ▸ hrot c
    exact ⟨_, hw', c, p.2, v.map Prod.snd, (diagram_eq_mk_iff hw').2 ⟨l, fun _ => rfl, hl⟩, by
      simp [hc, hpr]⟩
  · rintro ⟨w, hw, c, a, v, hD, hwc⟩
    obtain ⟨l, hlw, hl⟩ := (diagram_eq_mk_iff hw).1 hD
    have h1 := hlw c
    rw [hwc] at h1
    obtain ⟨p, t, hc, rfl, h2⟩ := List.map_eq_cons_iff.1 h1
    obtain ⟨q, t', rfl, h3, -⟩ := List.map_eq_cons_iff.1 h2
    exact hl.hasShortChord hc h3.symm

/-- **Isolated chords can be made short.** Modulo the four-term relations, a chord diagram with an
isolated chord is equal to one of the same order in which a chord joins two neighbouring points. -/
theorem exists_short_of_isolated (R : Type*) [CommRing R] {D : OnCircles k}
    (h : D.HasIsolatedChord) : ∃ S : Chords (Fin k × Circle), HasShortChord S ∧
      S.diagram.order = D.order ∧ Space.of R S.diagram = Space.of R D := by
  obtain ⟨w, hwD, c, a, u, v, hwc, hu⟩ := OnCircles.hasIsolatedChord_iff_exists.1 h
  obtain ⟨hw, rfl⟩ := OnCircles.exists_mk_of_mem hwD
  set W := Function.update w c (a :: (u ++ v)) with hW
  have hWc : W c = (a :: u) ++ v := Function.update_self ..
  have e1 : Function.update W c ((a :: u) ++ a :: v) = w := by
    rw [hW, Function.update_idem, List.cons_append, ← hwc, Function.update_eq_self]
  have e2 : insertAt W c (a :: u).length a = w := by
    rw [← e1]
    unfold insertAt
    rw [hWc, insertIdx_append_length]
  have hmiss : IsCodeMissing W a := IsCodeMissing.of_isCode_insertAt (c := c)
    (p := (a :: u).length) (by rw [hWc]; simp) (by rwa [e2])
  have e3 : insertAt W c 0 a = Function.update W c (a :: a :: (u ++ v)) := by
    unfold insertAt
    rw [hWc]
    rfl
  have hw' : IsCode (Function.update W c (a :: a :: (u ++ v))) :=
    e3 ▸ hmiss.isCode_insertAt c (Nat.zero_le _)
  have key := Space.ofWords_update_slide R hmiss c (a :: u) v hWc fun z hz hza => by
    rw [List.count_cons_of_ne hza.symm]
    exact hu z ((List.mem_cons.1 hz).resolve_left hza)
  rw [e1, Space.ofWords_of_isCode R hw] at key
  obtain ⟨S, hS⟩ := exists_diagram_eq (OnCircles.mk _ hw')
  refine ⟨S, hasShortChord_iff.2 ⟨_, hw', c, a, u ++ v, hS, Function.update_self ..⟩, ?_, ?_⟩
  · rw [hS, OnCircles.order_mk, OnCircles.order_mk]
    congr 1
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hd : d = c
    · subst hd
      rw [Function.update_self, hwc]
      simp
      omega
    · rw [Function.update_of_ne hd, hW, Function.update_of_ne hd]
  · rw [hS, key]
    exact (Space.ofWords_of_isCode R hw').symm

end Checks.Chords
