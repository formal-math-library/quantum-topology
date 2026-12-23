/-
The Gauss codes of a chord diagram, read along the circles of a drawing.
-/
import Canon.Lemmas.Checks.ChordDiagram.Picture

/-!
# Reading a Gauss code from a drawing

Walk once round each circle, counterclockwise, and write down the names of the chords whose ends
are met. The words that arise are the Gauss codes of the chord diagram that is drawn.

## Main definitions

* `Checks.Chords.IsReadAlong`: the ends of the chords are met at given angles with given names.

## Main results

* `Checks.Chords.diagram_eq_mk_iff`: the words read from a drawing are exactly the Gauss codes of
  its chord diagram.
-/

open ChordDiagram
open scoped ContDiff Manifold

namespace Checks.Chords

variable {k m : ℕ}

/-- The places, with their names, of a family of lists of angles with names. -/
def ends (l : Fin k → List (ℝ × ℕ)) : Set ((Fin k × Circle) × ℕ) :=
  {P | ∃ p ∈ l P.1.1, P.1.2 = Circle.exp p.1 ∧ P.2 = p.2}

/-- The pairs of different places with equal names. -/
def joined {X : Type*} (E : Set (X × ℕ)) : Set (Sym2 X) :=
  {x | ∃ P ∈ E, ∃ Q ∈ E, P.1 ≠ Q.1 ∧ P.2 = Q.2 ∧ x = s(P.1, Q.1)}

/-- On one trip round each circle the ends of the chords of `S` are met at the angles of `l` in
this order, and the two ends of a chord, and no other ends, have the same name. -/
structure IsReadAlong (S : Chords (Fin k × Circle)) (l : Fin k → List (ℝ × ℕ)) : Prop where
  isTurn : ∀ c, IsTurn ((l c).map Prod.fst)
  mem_feet : ∀ P ∈ ends l, P.1 ∈ S.feet
  pairs_eq : S.pairs = joined (ends l)

/-- The named places are known from the named points of each circle. -/
theorem mem_ends_iff {l : Fin k → List (ℝ × ℕ)} {P : (Fin k × Circle) × ℕ} :
    P ∈ ends l ↔ (P.1.2, P.2) ∈ (l P.1.1).map (Prod.map Circle.exp id) := by
  simp only [ends, Set.mem_ofPred_eq, List.mem_map, Prod.ext_iff, Prod.map, id]
  exact ⟨fun ⟨p, hp, h1, h2⟩ => ⟨p, hp, h1.symm, h2.symm⟩,
    fun ⟨p, hp, h1, h2⟩ => ⟨p, hp, h1.symm, h2.symm⟩⟩

/-- Angles within one turn give different points of the circle. -/
theorem IsTurn.eq_of_exp_eq {l : List ℝ} (h : IsTurn l) {s t : ℝ} (hs : s ∈ l) (ht : t ∈ l)
    (he : Circle.exp s = Circle.exp t) : s = t := by
  rcases le_total s t with hst | hst
  · exact eq_of_exp_eq_of_mem_Ico ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hst, h.2 t ht s hs⟩ he
  · exact eq_of_exp_eq_of_mem_Ico ⟨hst, h.2 s hs t ht⟩ ⟨le_rfl, by linarith [Real.pi_pos]⟩ he

/-- The chords join the ends with equal names. -/
theorem IsReadAlong.mem_pairs_iff {S : Chords (Fin k × Circle)} {l : Fin k → List (ℝ × ℕ)}
    (h : S.IsReadAlong l) {x : Sym2 (Fin k × Circle)} :
    x ∈ S.pairs ↔ ∃ c, ∃ p ∈ l c, ∃ c', ∃ q ∈ l c', (c, p) ≠ (c', q) ∧ p.2 = q.2 ∧
      x = s(place (c, p.1), place (c', q.1)) := by
  rw [h.pairs_eq]
  constructor
  · rintro ⟨⟨⟨c, z⟩, a⟩, ⟨p, hp, h1, h2⟩, ⟨⟨c', z'⟩, a'⟩, ⟨q, hq, h3, h4⟩, hne, ha, rfl⟩
    dsimp only at hp h1 h2 hq h3 h4 hne ha ⊢
    subst h1 h2 h3 h4
    exact ⟨c, p, hp, c', q, hq, fun h5 => hne (congrArg (fun y => (y.1, Circle.exp y.2.1)) h5), ha,
      rfl⟩
  · rintro ⟨c, p, hp, c', q, hq, hne, ha, rfl⟩
    refine ⟨(place (c, p.1), p.2), ⟨p, hp, rfl, rfl⟩, (place (c', q.1), q.2), ⟨q, hq, rfl, rfl⟩,
      fun h5 => hne ?_, ha, rfl⟩
    obtain rfl : c = c' := congrArg Prod.fst h5
    have h6 := (h.isTurn c).eq_of_exp_eq (List.mem_map_of_mem hp) (List.mem_map_of_mem hq)
      (congrArg Prod.snd h5)
    exact Prod.ext rfl (Prod.ext h6 ha)

/-- Only the two ends of a chord have its name. -/
theorem IsReadAlong.eq_or_eq {S : Chords (Fin k × Circle)} {l : Fin k → List (ℝ × ℕ)}
    (h : S.IsReadAlong l) {c c' d : Fin k} {p q r : ℝ × ℕ} (hp : p ∈ l c) (hq : q ∈ l c')
    (hr : r ∈ l d) (hne : (c, p) ≠ (c', q)) (hpq : p.2 = q.2) (hpr : p.2 = r.2) :
    (d, r) = (c, p) ∨ (d, r) = (c', q) := by
  by_contra! h1
  have h2 : s(place (c, p.1), place (c', q.1)) ∈ S.pairs :=
    h.mem_pairs_iff.2 ⟨c, p, hp, c', q, hq, hne, hpq, rfl⟩
  have h3 : s(place (c, p.1), place (d, r.1)) ∈ S.pairs :=
    h.mem_pairs_iff.2 ⟨c, p, hp, d, r, hr, h1.1.symm, hpr, rfl⟩
  have h4 := S.eq_of_mem _ h2 _ h3 _ (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
  have h5 : place (c', q.1) = place (d, r.1) := Sym2.congr_right.1 h4
  obtain rfl : c' = d := congrArg Prod.fst h5
  have h6 := (h.isTurn c').eq_of_exp_eq (List.mem_map_of_mem hq) (List.mem_map_of_mem hr)
    (congrArg Prod.snd h5)
  exact h1.2 (Prod.ext rfl (Prod.ext h6.symm (hpr.symm.trans hpq)))

/-- A drawing may be read from any of the ends on each circle. -/
theorem IsReadAlong.exists_rotate {S : Chords (Fin k × Circle)} {l : Fin k → List (ℝ × ℕ)}
    (h : S.IsReadAlong l) (r : Fin k → ℕ) :
    ∃ l', S.IsReadAlong l' ∧ ∀ c, (l' c).map (Prod.map Circle.exp id) =
      ((l c).map (Prod.map Circle.exp id)).rotate (r c) := by
  choose l' hl' he using fun c => (h.isTurn c).exists_rotate (r c)
  have hends : ends l' = ends l := by
    ext P
    rw [mem_ends_iff, mem_ends_iff, he, List.mem_rotate]
  exact ⟨l', ⟨hl', hends ▸ h.mem_feet, hends ▸ h.pairs_eq⟩, he⟩

/-- The chords of a drawing may be renamed. -/
theorem IsReadAlong.rename {S : Chords (Fin k × Circle)} {l : Fin k → List (ℝ × ℕ)}
    (h : S.IsReadAlong l) {f : ℕ → ℕ}
    (hf : ∀ c, ∀ a ∈ (l c).map Prod.snd, ∀ c', ∀ b ∈ (l c').map Prod.snd, f a = f b → a = b) :
    S.IsReadAlong fun c => (l c).map (Prod.map id f) := by
  have hends : ends (fun c => (l c).map (Prod.map id f)) = Prod.map id f '' ends l := by
    ext P
    simp only [ends, Set.mem_ofPred_eq, List.mem_map, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, h1, h2⟩
      exact ⟨(P.1, p.2), ⟨p, hp, h1, rfl⟩, Prod.ext rfl h2.symm⟩
    · rintro ⟨Q, ⟨p, hp, h1, h2⟩, rfl⟩
      exact ⟨_, ⟨p, hp, rfl⟩, h1, congrArg f h2⟩
  have hname : ∀ P ∈ ends l, P.2 ∈ (l P.1.1).map Prod.snd := fun P ⟨p, hp, _, h2⟩ =>
    h2 ▸ List.mem_map_of_mem hp
  refine ⟨fun c => ?_, ?_, ?_⟩
  · rw [List.map_map]
    exact h.isTurn c
  · rw [hends]
    rintro _ ⟨P, hP, rfl⟩
    exact h.mem_feet P hP
  · rw [h.pairs_eq, hends]
    ext x
    constructor
    · rintro ⟨P, hP, Q, hQ, h1, h2, rfl⟩
      exact ⟨_, ⟨P, hP, rfl⟩, _, ⟨Q, hQ, rfl⟩, h1, congrArg f h2, rfl⟩
    · rintro ⟨_, ⟨P, hP, rfl⟩, _, ⟨Q, hQ, rfl⟩, h1, h2, rfl⟩
      exact ⟨P, hP, Q, hQ, h1, hf _ _ (hname P hP) _ _ (hname Q hQ) h2, rfl⟩

/-- A listing of the chords is read in the order of the angles. -/
theorem IsListedBy.exists_isReadAlong {S : Chords (Fin k × Circle)} {e : Fin m → Bool → Fin k × ℝ}
    (he : S.IsListedBy e) {s : Fin k → ℝ} (hI : InTurn s e) :
    ∃ l, S.IsReadAlong l ∧ (∀ c, ∀ p ∈ l c, p.1 ∈ Set.Ico (s c) (s c + 2 * Real.pi)) ∧
      ∀ c, (l c).map Prod.snd = endpointWords e c := by
  choose L hL hLs hLw using exists_sorted e fun j b j' b' h1 =>
    he.injective _ _ _ _ (congrArg place h1)
  have hends : ends (fun c => (L c).map fun x => ((e x.1 x.2).2, (x.1 : ℕ))) =
      Set.range fun x : Fin m × Bool => (place (e x.1 x.2), (x.1 : ℕ)) := by
    ext P
    simp only [ends, Set.mem_ofPred_eq, List.mem_map, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, h1, h2⟩
      exact ⟨x, Prod.ext (Prod.ext ((hL _ x).1 hx) h1.symm) h2.symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨_, ⟨x, (hL _ x).2 rfl, rfl⟩, rfl, rfl⟩
  refine ⟨fun c => (L c).map fun x => ((e x.1 x.2).2, (x.1 : ℕ)), ⟨fun c => ?_, ?_, ?_⟩,
    fun c p hp => ?_, fun c => ?_⟩
  · rw [List.map_map]
    exact isTurn_of_inTurn hI (fun x => (hL c x).1) (hLs c)
  · rw [hends]
    rintro _ ⟨⟨j, b⟩, rfl⟩
    refine ⟨s(place (e j false), place (e j true)), he.pairs_eq ▸ ⟨j, rfl⟩, ?_⟩
    cases b <;> simp
  · rw [hends, he.pairs_eq]
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨_, ⟨(j, false), rfl⟩, _, ⟨(j, true), rfl⟩,
        fun h => Bool.false_ne_true (he.injective _ _ _ _ h).2, rfl, rfl⟩
    · rintro ⟨_, ⟨⟨i, b⟩, rfl⟩, _, ⟨⟨j, b'⟩, rfl⟩, h1, h2, rfl⟩
      obtain rfl : i = j := Fin.ext h2
      refine ⟨i, ?_⟩
      cases b <;> cases b'
      · exact absurd rfl h1
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl h1
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
    exact (hL c x).1 hx ▸ hI x.1 x.2
  · rw [List.map_map, hLw]
    rfl

/-- Every Gauss code is read from a drawing of its chord diagram. -/
theorem exists_isReadAlong_of_diagram_eq {S : Chords (Fin k × Circle)} {w : Fin k → List ℕ}
    (hw : IsCode w) (h : S.diagram = OnCircles.mk w hw) :
    ∃ l, (∀ c, (l c).map Prod.snd = w c) ∧ S.IsReadAlong l := by
  obtain ⟨m, e, he, hI⟩ := S.exists_isListedBy 0
  obtain ⟨l, hl, -, hlw⟩ := he.exists_isReadAlong hI
  rw [diagram_eq_ofEndpoints he hI] at h
  obtain ⟨r, f, hf, hwf⟩ := (OnCircles.mk_eq_mk_iff (isCode_endpointWords e) hw).1 h.symm
  obtain ⟨l', hl', hlr⟩ := hl.exists_rotate r
  replace hlr : ∀ c, (l' c).map Prod.snd = ((l c).map Prod.snd).rotate (r c) := fun c => by
    simpa [List.map_rotate, Function.comp_def] using congrArg (List.map Prod.snd) (hlr c)
  have hmem : ∀ c, ∀ a ∈ (l' c).map Prod.snd, a ∈ flat (endpointWords e) := fun c a ha => by
    rw [hlr, List.mem_rotate, hlw] at ha
    exact mem_flat.2 ⟨c, ha⟩
  refine ⟨_, fun c => ?_, hl'.rename fun c a ha c' b hb => hf a (hmem c a ha) b (hmem c' b hb)⟩
  rw [hwf, ← hlw, ← hlr, List.map_map, List.map_map]
  rfl

/-- The letters of a Gauss code may be placed at any angles in the right order on each circle: the
chords between equal letters draw its chord diagram. -/
theorem exists_isReadAlong {w : Fin k → List ℕ} (hw : IsCode w) {l : Fin k → List (ℝ × ℕ)}
    (hlw : ∀ c, (l c).map Prod.snd = w c) (hl : ∀ c, IsTurn ((l c).map Prod.fst)) :
    ∃ S : Chords (Fin k × Circle), S.IsReadAlong l ∧ S.diagram = OnCircles.mk w hw := by
  obtain ⟨T, hT⟩ := exists_diagram_eq (OnCircles.mk w hw)
  obtain ⟨l', hlw', hl'⟩ := exists_isReadAlong_of_diagram_eq hw hT
  -- move the letters of another drawing to the given angles
  have hφ : ∀ c, ∃ φ : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle,
      Surface.circleOrientation.Preserves Surface.circleOrientation φ ∧
      ((l' c).map fun p => (φ (Circle.exp p.1), p.2)) = (l c).map (Prod.map Circle.exp id) := by
    intro c
    obtain ⟨φ, hφ, he⟩ := (hl'.isTurn c).exists_diffeomorph (hl c) (by
      have h1 := congrArg List.length ((hlw' c).trans (hlw c).symm)
      simpa using h1)
    refine ⟨φ, hφ, ?_⟩
    rw [← List.zip_map', hlw', ← hlw]
    rw [List.map_map, List.map_map, List.map_map] at he
    refine (congrArg (fun t => List.zip t _) he).trans ?_
    rw [List.zip_map']
    rfl
  choose φ hφ hφe using hφ
  set mv : Fin k × Circle → Fin k × Circle := fun p => (p.1, φ p.1 p.2) with hmv
  have hmvi : mv.Injective := injective_move fun c => (φ c).injective
  have hends : ends l = Prod.map mv id '' ends l' := by
    ext P
    rw [mem_ends_iff, ← hφe]
    simp only [ends, Set.mem_ofPred_eq, List.mem_map, Set.mem_image]
    constructor
    · rintro ⟨p, hp, h1⟩
      exact ⟨((P.1.1, Circle.exp p.1), p.2), ⟨p, hp, rfl, rfl⟩,
        Prod.ext (Prod.ext rfl (Prod.ext_iff.1 h1).1) (Prod.ext_iff.1 h1).2⟩
    · rintro ⟨Q, ⟨p, hp, h1, h2⟩, rfl⟩
      exact ⟨p, hp, Prod.ext (congrArg (φ Q.1.1) h1.symm) h2.symm⟩
  have hD : T.diagram = (T.map hmvi).diagram := diagram_eq_iff_diffeomorph.2 ⟨φ, hφ, rfl⟩
  refine ⟨T.map hmvi, ⟨hl, ?_, ?_⟩, hD.symm.trans hT⟩
  · rw [hends]
    rintro _ ⟨P, hP, rfl⟩
    obtain ⟨x, hx, hPx⟩ := hl'.mem_feet P hP
    exact ⟨_, ⟨x, hx, rfl⟩, Sym2.mem_map.2 ⟨_, hPx, rfl⟩⟩
  show Sym2.map mv '' T.pairs = _
  rw [hl'.pairs_eq, hends]
  ext x
  constructor
  · rintro ⟨_, ⟨P, hP, Q, hQ, h1, h2, rfl⟩, rfl⟩
    exact ⟨_, ⟨P, hP, rfl⟩, _, ⟨Q, hQ, rfl⟩, fun h => h1 (hmvi h), h2, rfl⟩
  · rintro ⟨_, ⟨P, hP, rfl⟩, _, ⟨Q, hQ, rfl⟩, h1, h2, rfl⟩
    exact ⟨_, ⟨P, hP, Q, hQ, fun h => h1 (congrArg mv h), h2, rfl⟩, rfl⟩

/-- **The Gauss codes of a chord diagram** are the words read from a drawing of it, on one
counterclockwise trip round each circle. -/
theorem diagram_eq_mk_iff {S : Chords (Fin k × Circle)} {w : Fin k → List ℕ} (hw : IsCode w) :
    S.diagram = OnCircles.mk w hw ↔
      ∃ l, (∀ c, (l c).map Prod.snd = w c) ∧ S.IsReadAlong l := by
  refine ⟨exists_isReadAlong_of_diagram_eq hw, fun ⟨l, hlw, hl⟩ => ?_⟩
  obtain ⟨T, hT, hTD⟩ := exists_isReadAlong hw hlw hl.isTurn
  rw [Chords.ext (hl.pairs_eq.trans hT.pairs_eq.symm), hTD]

end Checks.Chords
