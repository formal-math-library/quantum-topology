/-
The four-term relation for chord diagrams drawn on round circles.
-/
import Canon.Lemmas.Checks.ChordDiagram.GaussCode
import Canon.Lemmas.ChordDiagram.Splice

/-!
# The four-term relation in a drawing

In a four-term relation one chord is fixed and another one moves: one end of the moving chord
stays, while the other end stops at the four places next to the ends of the fixed chord, just
before and just after each of them. The four diagrams are added with alternating signs. Here the
relation is stated for chords drawn on round circles, and it is shown that the submodule
`ChordDiagram.fourTerm` is spanned by exactly these combinations.

## Main definitions

* `Checks.Chords.IsNext`: two places with nothing between them.
* `Checks.Chords.IsFourTerm`: the four drawings of a four-term relation.
* `Checks.Chords.Drawing k n`: the drawings of `n` chords on `k` circles.

## Main results

* `Checks.Chords.fourTerm_eq_span`: the four-term relations in drawings.
-/

open ChordDiagram

namespace Checks.Chords

variable {k : ℕ}

/-- Going counterclockwise on one circle from `x` to `y`, one meets no point of `F` between. -/
def IsNext (F : Set (Fin k × Circle)) (x y : Fin k × Circle) : Prop :=
  ∃ (c : Fin k) (s t : ℝ), s < t ∧ t < s + 2 * Real.pi ∧ x = place (c, s) ∧ y = place (c, t) ∧
    ∀ u ∈ Set.Ioo s t, place (c, u) ∉ F

/-- The four drawings of a four-term relation. They have the chords of `S` in common, one of which
is the fixed chord with the ends `p` and `p'`, and one more chord each, the moving chord, which
starts at `q` and ends just before `p`, just after `p`, just before `p'` and just after `p'`. -/
def IsFourTerm (S₁ S₂ S₃ S₄ : Chords (Fin k × Circle)) : Prop :=
  ∃ (S : Chords (Fin k × Circle)) (p p' q x₁ x₂ x₃ x₄ : Fin k × Circle),
    s(p, p') ∈ S.pairs ∧ q ∉ S.feet ∧
    S₁.pairs = insert s(q, x₁) S.pairs ∧ S₂.pairs = insert s(q, x₂) S.pairs ∧
    S₃.pairs = insert s(q, x₃) S.pairs ∧ S₄.pairs = insert s(q, x₄) S.pairs ∧
    IsNext (insert q S.feet) x₁ p ∧ IsNext (insert q S.feet) p x₂ ∧
    IsNext (insert q S.feet) x₃ p' ∧ IsNext (insert q S.feet) p' x₄

/-- The four drawings of a four-term relation have the same number of chords. -/
theorem IsFourTerm.ncard_eq {S₁ S₂ S₃ S₄ : Chords (Fin k × Circle)} (h : IsFourTerm S₁ S₂ S₃ S₄) :
    S₂.pairs.ncard = S₁.pairs.ncard ∧ S₃.pairs.ncard = S₁.pairs.ncard ∧
      S₄.pairs.ncard = S₁.pairs.ncard := by
  obtain ⟨S, p, p', q, x₁, x₂, x₃, x₄, -, hq, h₁, h₂, h₃, h₄, -⟩ := h
  have key : ∀ x, (insert s(q, x) S.pairs).ncard = S.pairs.ncard + 1 := fun x =>
    Set.ncard_insert_of_notMem (fun h => hq ⟨_, h, Sym2.mem_mk_left _ _⟩) S.finite
  simp only [h₁, h₂, h₃, h₄, key, and_self]

/-- The drawings of `n` chords on `k` round circles. -/
abbrev Drawing (k n : ℕ) : Type :=
  {S : Chords (Fin k × Circle) // S.pairs.ncard = n}

/-- The chord diagram of order `n` that is drawn. -/
noncomputable def Drawing.toDiagram {n : ℕ} (S : Drawing k n) : {D : OnCircles k // D.order = n} :=
  ⟨S.1.diagram, (order_diagram S.1).trans S.2⟩

/-- The place just before an entry of a reading has an angle that fits in there. -/
theorem IsNext.exists_before {F : Set (Fin k × Circle)} {x : Fin k × Circle} {c : Fin k} {t : ℝ}
    (h : IsNext F x (place (c, t))) :
    ∃ u, x = place (c, u) ∧ u < t ∧ t < u + 2 * Real.pi ∧ ∀ v ∈ Set.Ioo u t, place (c, v) ∉ F := by
  obtain ⟨c', s, t', h1, h2, rfl, h3, h4⟩ := h
  obtain rfl : c = c' := congrArg Prod.fst h3
  obtain ⟨z, hz⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd h3)
  have hp : ∀ v, place (c, v + z * (2 * Real.pi)) = place (c, v) := fun v =>
    Prod.ext rfl (Circle.exp_eq_exp.2 ⟨z, rfl⟩)
  refine ⟨s + z * (2 * Real.pi), (hp s).symm, by linarith, by linarith, fun v hv => ?_⟩
  have h5 := h4 (v - z * (2 * Real.pi)) ⟨by linarith [hv.1], by linarith [hv.2]⟩
  rwa [← hp, sub_add_cancel] at h5

/-- The place just after an entry of a reading has an angle that fits in there. -/
theorem IsNext.exists_after {F : Set (Fin k × Circle)} {x : Fin k × Circle} {c : Fin k} {t : ℝ}
    (h : IsNext F (place (c, t)) x) :
    ∃ u, x = place (c, u) ∧ t < u ∧ u < t + 2 * Real.pi ∧ ∀ v ∈ Set.Ioo t u, place (c, v) ∉ F := by
  obtain ⟨c', s, t', h1, h2, h3, rfl, h4⟩ := h
  obtain rfl : c = c' := congrArg Prod.fst h3
  obtain ⟨z, hz⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd h3)
  have hp : ∀ v, place (c, v + z * (2 * Real.pi)) = place (c, v) := fun v =>
    Prod.ext rfl (Circle.exp_eq_exp.2 ⟨z, rfl⟩)
  refine ⟨t' + z * (2 * Real.pi), (hp t').symm, by linarith, by linarith, fun v hv => ?_⟩
  have h5 := h4 (v - z * (2 * Real.pi)) ⟨by linarith [hv.1], by linarith [hv.2]⟩
  rwa [← hp, sub_add_cancel] at h5

/-! ### Readings with the free end of the moving chord left out -/

/-- A reading with one more entry on a circle shows one more named place. -/
theorem ends_update (l : Fin k → List (ℝ × ℕ)) {c : Fin k} {A B : List (ℝ × ℕ)} (hc : l c = A ++ B)
    (p : ℝ × ℕ) :
    ends (Function.update l c (A ++ p :: B)) = insert (place (c, p.1), p.2) (ends l) := by
  ext ⟨⟨d, z⟩, a⟩
  simp only [ends, Set.mem_ofPred_eq, Set.mem_insert_iff, Prod.mk.injEq, place]
  by_cases hd : d = c
  · subst hd
    rw [Function.update_self, hc]
    simp only [List.mem_append, List.mem_cons, true_and]
    constructor
    · rintro ⟨q, hq | rfl | hq, h⟩
      · exact .inr ⟨q, .inl hq, h⟩
      · exact .inl h
      · exact .inr ⟨q, .inr hq, h⟩
    · rintro (h | ⟨q, hq | hq, h⟩)
      · exact ⟨p, .inr (.inl rfl), h⟩
      · exact ⟨q, .inl hq, h⟩
      · exact ⟨q, .inr (.inr hq), h⟩
  · rw [Function.update_of_ne hd]
    simp [hd]

/-- One more named place joins the place with the same name. -/
theorem joined_insert {X : Type*} {E : Set (X × ℕ)} {q x : X} {b : ℕ} (hq : (q, b) ∈ E)
    (hb : ∀ P ∈ E, P.2 = b → P.1 = q) (hx : x ≠ q) :
    joined (insert (x, b) E) = insert s(q, x) (joined E) := by
  ext y
  constructor
  · rintro ⟨P, rfl | hP, Q, rfl | hQ, h1, h2, rfl⟩
    · exact absurd rfl h1
    · rw [hb Q hQ h2.symm]
      exact .inl Sym2.eq_swap
    · rw [hb P hP h2]
      exact .inl rfl
    · exact .inr ⟨P, hP, Q, hQ, h1, h2, rfl⟩
  · rintro (rfl | ⟨P, hP, Q, hQ, h1, h2, rfl⟩)
    · exact ⟨_, .inr hq, _, .inl rfl, hx.symm, rfl, rfl⟩
    · exact ⟨P, .inr hP, Q, .inr hQ, h1, h2, rfl⟩

/-- In a reading a place has one name. -/
theorem eq_of_mem_ends {l : Fin k → List (ℝ × ℕ)} (hl : ∀ c, IsTurn ((l c).map Prod.fst))
    {P Q : (Fin k × Circle) × ℕ} (hP : P ∈ ends l) (hQ : Q ∈ ends l) (h : P.1 = Q.1) : P = Q := by
  obtain ⟨⟨c, z⟩, a⟩ := P
  obtain ⟨⟨d, z'⟩, a'⟩ := Q
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
  obtain ⟨p, hp, h1, h2⟩ := hP
  obtain ⟨q, hq, h3, h4⟩ := hQ
  dsimp only at hp hq h1 h2 h3 h4
  have h5 := (hl c).eq_of_exp_eq (List.mem_map_of_mem hp) (List.mem_map_of_mem hq)
    (h1.symm.trans h3)
  have h6 := List.inj_on_of_nodup_map ((hl c).1.imp ne_of_lt) hp hq h5
  rw [h2, h4, h6]

/-- The chords of `S`, and the one more end `q` of the moving chord `b`, are read along `l`. -/
structure IsReadWith (S : Chords (Fin k × Circle)) (q : Fin k × Circle) (b : ℕ)
    (l : Fin k → List (ℝ × ℕ)) : Prop where
  isTurn : ∀ c, IsTurn ((l c).map Prod.fst)
  mem_ends : (q, b) ∈ ends l
  eq_of_name : ∀ P ∈ ends l, P.2 = b → P.1 = q
  mem_feet : ∀ P ∈ ends l, P.1 ∈ insert q S.feet
  notMem_feet : q ∉ S.feet
  pairs_eq : S.pairs = joined (ends l)

/-- With the free end of the moving chord put in, all chords are read. -/
theorem IsReadWith.isReadAlong {S S' : Chords (Fin k × Circle)} {q : Fin k × Circle} {b : ℕ}
    {l : Fin k → List (ℝ × ℕ)} (h : S.IsReadWith q b l) {c : Fin k} {u : ℝ}
    {A B : List (ℝ × ℕ)} (hc : l c = A ++ B) (hT : IsTurn ((A ++ (u, b) :: B).map Prod.fst))
    (hu : place (c, u) ≠ q) (hS' : S'.pairs = insert s(q, place (c, u)) S.pairs) :
    S'.IsReadAlong (Function.update l c (A ++ (u, b) :: B)) := by
  have hnew : s(q, place (c, u)) ∈ S'.pairs := hS' ▸ Set.mem_insert _ _
  have hold : ∀ y ∈ S.pairs, y ∈ S'.pairs := fun y hy => hS' ▸ Set.mem_insert_of_mem _ hy
  refine ⟨fun d => ?_, ?_, ?_⟩
  · by_cases hd : d = c
    · subst hd
      rwa [Function.update_self]
    · rw [Function.update_of_ne hd]
      exact h.isTurn d
  · rw [ends_update l hc]
    rintro P (rfl | hP)
    · exact ⟨_, hnew, Sym2.mem_mk_right _ _⟩
    · rcases h.mem_feet P hP with h1 | ⟨y, hy, h1⟩
      · exact ⟨_, hnew, h1 ▸ Sym2.mem_mk_left _ _⟩
      · exact ⟨y, hold y hy, h1⟩
  · rw [ends_update l hc, joined_insert h.mem_ends h.eq_of_name hu, hS', h.pairs_eq]

/-- Leaving out one end of a chord from a reading. -/
theorem IsReadAlong.exists_isReadWith {S' : Chords (Fin k × Circle)} {l : Fin k → List (ℝ × ℕ)}
    {c : Fin k} {A B : List (ℝ × ℕ)} (hc : l c = A ++ B) {u : ℝ} {b : ℕ}
    (h : S'.IsReadAlong (Function.update l c (A ++ (u, b) :: B))) :
    ∃ (S : Chords (Fin k × Circle)) (q : Fin k × Circle), S.IsReadWith q b l ∧
      place (c, u) ≠ q ∧ S'.pairs = insert s(q, place (c, u)) S.pairs := by
  have hends := ends_update l hc (u, b)
  have hx : (place (c, u), b) ∈ ends (Function.update l c (A ++ (u, b) :: B)) :=
    hends ▸ Set.mem_insert _ _
  have hsub : ∀ P ∈ ends l, P ∈ ends (Function.update l c (A ++ (u, b) :: B)) := fun P hP =>
    hends ▸ Set.mem_insert_of_mem _ hP
  -- the place left out is not read any more
  have hT : IsTurn ((A ++ (u, b) :: B).map Prod.fst) := by simpa using h.isTurn c
  have hnot : ∀ P ∈ ends l, P.1 ≠ place (c, u) := by
    rintro ⟨⟨d, z⟩, a⟩ ⟨r, hr, h2, -⟩ h1
    obtain ⟨rfl, h3⟩ := Prod.ext_iff.1 h1
    dsimp only [place] at hr h2 h3
    rw [hc] at hr
    have h4 : r.1 = u := hT.eq_of_exp_eq (List.mem_map_of_mem (by
      rcases List.mem_append.1 hr with h | h <;> simp [h])) (by simp) (h2.symm.trans h3)
    have h5 := List.pairwise_append.1 (List.pairwise_map.1 hT.1)
    rcases List.mem_append.1 hr with h6 | h6
    · exact (h5.2.2 r h6 _ List.mem_cons_self).ne h4
    · exact ((List.pairwise_cons.1 h5.2.1).1 r h6).ne' h4
  obtain ⟨y, hy, hxy⟩ := h.mem_feet _ hx
  obtain ⟨q, hq, hqx, hyq⟩ : ∃ q, (q, b) ∈ ends l ∧ place (c, u) ≠ q ∧ y = s(q, place (c, u)) := by
    have key : ∀ P ∈ ends (Function.update l c (A ++ (u, b) :: B)),
        ∀ Q ∈ ends (Function.update l c (A ++ (u, b) :: B)), P.1 ≠ Q.1 → P.2 = Q.2 →
        place (c, u) = P.1 → (Q.1, b) ∈ ends l := fun P hP Q hQ h1 h2 h3 => by
      obtain rfl := eq_of_mem_ends h.isTurn hx hP h3
      obtain rfl | h4 := hends ▸ hQ
      · exact absurd rfl h1
      · rwa [show (Q.1, b) = Q from Prod.ext rfl h2]
    obtain ⟨P, hP, Q, hQ, h1, h2, rfl⟩ := h.pairs_eq ▸ hy
    rcases Sym2.mem_iff.1 hxy with h3 | h3
    · exact ⟨Q.1, key P hP Q hQ h1 h2 h3, h3.trans_ne h1, h3 ▸ Sym2.eq_swap⟩
    · exact ⟨P.1, key Q hQ P hP h1.symm h2.symm h3, h3.trans_ne h1.symm, h3 ▸ rfl⟩
  subst hyq
  have hname : ∀ P ∈ ends l, P.2 = b → P.1 = q := fun P hP h1 => by
    by_contra h2
    have h3 : s(q, P.1) ∈ S'.pairs := h.pairs_eq ▸ ⟨_, hsub _ hq, P, hsub P hP, Ne.symm h2,
      h1.symm, rfl⟩
    have h4 := S'.eq_of_mem _ hy _ h3 q (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
    exact hnot P hP (Sym2.congr_right.1 h4).symm
  have hpairs : S'.pairs = insert s(q, place (c, u)) (joined (ends l)) := by
    rw [h.pairs_eq, hends, joined_insert hq hname hqx]
  have hnew : s(q, place (c, u)) ∉ joined (ends l) := by
    rintro ⟨P, hP, Q, hQ, -, -, h1⟩
    rcases Sym2.eq_iff.1 h1 with h2 | h2
    · exact hnot Q hQ h2.2.symm
    · exact hnot P hP h2.2.symm
  have hsub' : joined (ends l) ⊆ S'.pairs := hpairs ▸ Set.subset_insert _ _
  have hqS : ∀ z ∈ joined (ends l), q ∉ z := fun z hz h1 => by
    have h2 := S'.eq_of_mem _ hy _ (hsub' hz) q (Sym2.mem_mk_left _ _) h1
    exact hnew (h2 ▸ hz)
  refine ⟨S'.restrict hsub', q, ⟨fun d => ?_, hq, hname, fun P hP => ?_, ?_, rfl⟩, hqx, hpairs⟩
  · by_cases hd : d = c
    · subst hd
      rw [hc]
      exact hT.sublist (((List.Sublist.refl A).append (List.sublist_cons_self _ B)).map _)
    · simpa [Function.update_of_ne hd] using h.isTurn d
  · obtain ⟨z, hz, h1⟩ := h.mem_feet P (hsub P hP)
    rw [hpairs] at hz
    rcases hz with rfl | hz
    · rcases Sym2.mem_iff.1 h1 with h2 | h2
      · exact .inl h2
      · exact absurd h2 (hnot P hP)
    · exact .inr ⟨z, hz, h1⟩
  · rintro ⟨z, hz, h1⟩
    exact hqS z hz h1

/-! ### The four diagrams -/

/-- One more angle fits between the others. -/
theorem IsTurn.insert {A B : List ℝ} (h : IsTurn (A ++ B)) {u : ℝ} (hA : ∀ x ∈ A, x < u)
    (hB : ∀ x ∈ B, u < x) (hu : ∀ x ∈ A ++ B, u < x + 2 * Real.pi ∧ x < u + 2 * Real.pi) :
    IsTurn (A ++ u :: B) := by
  have h1 := List.pairwise_append.1 h.1
  have hpi := Real.pi_pos
  have hmem : ∀ x, x ∈ A ++ u :: B → x = u ∨ x ∈ A ++ B := fun x hx => by
    simp only [List.mem_append, List.mem_cons] at hx ⊢
    tauto
  refine ⟨List.pairwise_append.2 ⟨h1.1, List.pairwise_cons.2 ⟨hB, h1.2.1⟩, fun x hx y hy => ?_⟩,
    fun x hx y hy => ?_⟩
  · rcases List.mem_cons.1 hy with rfl | hy
    · exact hA x hx
    · exact h1.2.2 x hx y hy
  · rcases hmem x hx with rfl | h2 <;> rcases hmem y hy with rfl | h3
    · linarith
    · exact (hu y h3).1
    · exact (hu x h2).2
    · exact h.2 x h2 y h3

/-- The free end of the moving chord is not an end of another chord. -/
theorem notMem_insert_feet {S S' : Chords (Fin k × Circle)} {q x : Fin k × Circle}
    (hq : q ∉ S.feet) (h : S'.pairs = insert s(q, x) S.pairs) : x ∉ insert q S.feet := by
  have hnew : s(q, x) ∈ S'.pairs := h ▸ Set.mem_insert _ _
  rintro (rfl | ⟨z, hz, hx⟩)
  · exact S'.not_isDiag _ hnew (Sym2.mk_isDiag_iff.2 rfl)
  · have h1 := S'.eq_of_mem _ hnew z (h ▸ Set.mem_insert_of_mem _ hz) x (Sym2.mem_mk_right _ _) hx
    exact hq ⟨z, hz, h1 ▸ Sym2.mem_mk_left _ _⟩

variable {S S' : Chords (Fin k × Circle)} {q x : Fin k × Circle} {b : ℕ}
  {l : Fin k → List (ℝ × ℕ)} {c : Fin k} {p : ℝ × ℕ} {A B : List (ℝ × ℕ)}

/-- The words read with one more entry have one more letter. -/
theorem map_snd_update (hc : l c = A ++ B) (p : ℝ × ℕ) (d : Fin k) :
    (Function.update l c (A ++ p :: B) d).map Prod.snd =
      insertAt (fun c => (l c).map Prod.snd) c A.length p.2 d := by
  unfold insertAt
  by_cases hd : d = c
  · subst hd
    have := insertIdx_append_length (A.map Prod.snd) (B.map Prod.snd) p.2
    simp only [Function.update_self, hc, List.map_append, List.map_cons]
    rw [← this, List.length_map]
  · rw [Function.update_of_ne hd, Function.update_of_ne hd]

/-- The diagram of the drawing with the free end at an angle that fits in. -/
theorem IsReadWith.diagram_eq (h : S.IsReadWith q b l) {u : ℝ} (hc : l c = A ++ B)
    (hT : IsTurn ((A ++ (u, b) :: B).map Prod.fst))
    (hS' : S'.pairs = insert s(q, place (c, u)) S.pairs)
    (hw : IsCode (insertAt (fun c => (l c).map Prod.snd) c A.length b)) :
    S'.diagram = OnCircles.mk _ hw := by
  have hx := notMem_insert_feet h.notMem_feet hS'
  exact (diagram_eq_mk_iff hw).2 ⟨_, map_snd_update hc (u, b),
    h.isReadAlong hc hT (fun h1 => hx (.inl h1)) hS'⟩

/-- The free end just before an end of another chord. -/
theorem IsReadWith.diagram_before (h : S.IsReadWith q b l) (hc : l c = A ++ p :: B)
    (hx : IsNext (insert q S.feet) x (place (c, p.1))) (hS' : S'.pairs = insert s(q, x) S.pairs)
    (hw : IsCode (insertAt (fun c => (l c).map Prod.snd) c A.length b)) :
    S'.diagram = OnCircles.mk _ hw := by
  obtain ⟨u, rfl, hu, hu', hfree⟩ := hx.exists_before
  have hxF := notMem_insert_feet h.notMem_feet hS'
  have hT := h.isTurn c
  -- no end is read between the free end and this end
  have hno : ∀ v, place (c, v) ∈ insert q S.feet → v ∉ Set.Ico u p.1 := fun v hv h1 => by
    rcases h1.1.eq_or_lt with rfl | h2
    · exact hxF hv
    · exact hfree v ⟨h2, h1.2⟩ hv
  have hmem : ∀ v ∈ (l c).map Prod.fst, place (c, v) ∈ insert q S.feet := fun v hv => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hv
    exact h.mem_feet (place (c, r.1), r.2) ⟨r, hr, rfl, rfl⟩
  have hmem' : ∀ v ∈ (l c).map Prod.fst, place (c, v - 2 * Real.pi) ∈ insert q S.feet :=
    fun v hv => by
      have h1 : place (c, v - 2 * Real.pi) = place (c, v) := Prod.ext rfl (by simp [place])
      exact h1 ▸ hmem v hv
  refine h.diagram_eq hc ?_ hS' hw
  rw [hc, List.map_append, List.map_cons] at hT hmem hmem'
  rw [List.map_append, List.map_cons, List.map_cons]
  have h1 := List.pairwise_append.1 hT.1
  have h2 := List.pairwise_cons.1 h1.2.1
  refine hT.insert (fun v hv => ?_) (fun v hv => ?_) fun v hv => ⟨?_, ?_⟩
  · have h3 := hno v (hmem v (List.mem_append_left _ hv))
    have h4 := h1.2.2 v hv _ List.mem_cons_self
    by_contra! h5
    exact h3 ⟨h5, h4⟩
  · rcases List.mem_cons.1 hv with rfl | hv
    · exact hu
    · exact hu.trans (h2.1 v hv)
  · linarith [hT.2 p.1 (by simp) v hv]
  · have h3 := hno _ (hmem' v hv)
    have h4 := hT.2 v hv p.1 (by simp)
    by_contra! h5
    exact h3 ⟨by linarith, by linarith⟩

/-- The free end just after an end of another chord. -/
theorem IsReadWith.diagram_after (h : S.IsReadWith q b l) (hc : l c = A ++ p :: B)
    (hx : IsNext (insert q S.feet) (place (c, p.1)) x) (hS' : S'.pairs = insert s(q, x) S.pairs)
    (hw : IsCode (insertAfter (fun c => (l c).map Prod.snd) c A.length b)) :
    S'.diagram = OnCircles.mk _ hw := by
  obtain ⟨u, rfl, hu, hu', hfree⟩ := hx.exists_after
  have hxF := notMem_insert_feet h.notMem_feet hS'
  have hT := h.isTurn c
  -- no end is read between this end and the free end
  have hno : ∀ v, place (c, v) ∈ insert q S.feet → v ∉ Set.Ioc p.1 u := fun v hv h1 => by
    rcases h1.2.eq_or_lt with rfl | h2
    · exact hxF hv
    · exact hfree v ⟨h1.1, h2⟩ hv
  have hmem : ∀ v ∈ (l c).map Prod.fst, place (c, v) ∈ insert q S.feet := fun v hv => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hv
    exact h.mem_feet (place (c, r.1), r.2) ⟨r, hr, rfl, rfl⟩
  have hmem' : ∀ v ∈ (l c).map Prod.fst, place (c, v + 2 * Real.pi) ∈ insert q S.feet :=
    fun v hv => by
      have h1 : place (c, v + 2 * Real.pi) = place (c, v) :=
        Prod.ext rfl (by simp [place, Circle.exp_add])
      exact h1 ▸ hmem v hv
  have hc' : l c = (A ++ [p]) ++ B := by simp [hc]
  have hlen : (A ++ [p]).length = A.length + 1 := by simp
  have hw' := hw
  unfold insertAfter at hw'
  rw [← hlen] at hw'
  refine (h.diagram_eq hc' ?_ hS' hw').trans (by simp only [hlen])
  rw [hc', List.map_append] at hT hmem hmem'
  rw [List.map_append, List.map_cons]
  have h1 := List.pairwise_append.1 hT.1
  have hp : p.1 ∈ (A ++ [p]).map Prod.fst ++ B.map Prod.fst := by simp
  have h2 : ∀ v ∈ (A ++ [p]).map Prod.fst, v ≤ p.1 := fun v hv => by
    have h3 := List.pairwise_append.1 (List.map_append ▸ h1.1)
    rw [List.map_append] at hv
    rcases List.mem_append.1 hv with hv | hv
    · exact (h3.2.2 v hv _ (by simp)).le
    · exact (List.mem_singleton.1 hv).le
  refine hT.insert (fun v hv => (h2 v hv).trans_lt hu) (fun v hv => ?_) fun v hv => ⟨?_, ?_⟩
  · have h3 := hno v (hmem v (List.mem_append_right _ hv))
    have h4 := h1.2.2 p.1 (by simp) v hv
    by_contra! h5
    exact h3 ⟨h4, h5⟩
  · have h3 := hno _ (hmem' v hv)
    have h4 := hT.2 p.1 hp v hv
    by_contra! h5
    exact h3 ⟨by linarith, by linarith⟩
  · linarith [hT.2 v hv p.1 hp]

/-! ### The relation -/

/-- One more chord, between points that are not ends of chords. -/
def insertChord {X : Type*} (S : Chords X) {q x : X} (hq : q ∉ S.feet) (hx : x ∉ insert q S.feet) :
    Chords X where
  pairs := insert s(q, x) S.pairs
  finite := S.finite.insert _
  not_isDiag := by
    rintro y (rfl | hy) h
    · exact hx (.inl (Sym2.mk_isDiag_iff.1 h).symm)
    · exact S.not_isDiag y hy h
  eq_of_mem := by
    have key : ∀ p ∈ s(q, x), p ∉ S.feet := fun p hp => by
      rcases Sym2.mem_iff.1 hp with rfl | rfl
      · exact hq
      · exact fun h => hx (.inr h)
    rintro y (rfl | hy) z (rfl | hz) p h1 h2
    · rfl
    · exact absurd ⟨z, hz, h2⟩ (key p h1)
    · exact absurd ⟨y, hy, h1⟩ (key p h2)
    · exact S.eq_of_mem y hy z hz p h1 h2

/-- The chords have finitely many ends. -/
theorem finite_feet {X : Type*} (S : Chords X) : S.feet.Finite := by
  have h : S.feet = ⋃ x ∈ S.pairs, {p | p ∈ x} := by
    ext p
    simp [feet]
  rw [h]
  refine S.finite.biUnion fun x _ => ?_
  induction x with
  | h p q => exact (Set.toFinite {p, q}).subset fun r hr => Sym2.mem_iff.1 hr

/-- Within one turn there are finitely many angles of points of a finite set. -/
theorem finite_angles {F : Set (Fin k × Circle)} (hF : F.Finite) (c : Fin k) (a : ℝ) :
    {v | v ∈ Set.Ico a (a + 2 * Real.pi) ∧ place (c, v) ∈ F}.Finite := by
  refine Set.Finite.of_finite_image (f := fun v => place (c, v)) (hF.subset ?_) fun s hs t ht h =>
    eq_of_exp_eq_of_mem_Ico hs.1 ht.1 (congrArg Prod.snd h)
  rintro _ ⟨v, hv, rfl⟩
  exact hv.2

/-- There is room just before a place. -/
theorem exists_isNext_left {F : Set (Fin k × Circle)} (hF : F.Finite) (p : Fin k × Circle) :
    ∃ x ∉ F, IsNext F x p := by
  obtain ⟨t, ht⟩ := Circle.exp_surjective p.2
  have hpi := Real.pi_pos
  obtain ⟨m, hm, hmax⟩ := Set.exists_max_image
    (insert (t - 2 * Real.pi) ({v | v ∈ Set.Ico (t - 2 * Real.pi) (t - 2 * Real.pi + 2 * Real.pi) ∧
      place (p.1, v) ∈ F})) id ((finite_angles hF p.1 _).insert _) (Set.insert_nonempty _ _)
  simp only [sub_add_cancel, id] at hm hmax
  have hmt : t - 2 * Real.pi ≤ m ∧ m < t := by
    rcases hm with rfl | hm
    · exact ⟨le_rfl, by linarith⟩
    · exact hm.1
  have hfree : ∀ v ∈ Set.Ioo m t, place (p.1, v) ∉ F := fun v hv h =>
    (hmax v (.inr ⟨⟨hmt.1.trans hv.1.le, hv.2⟩, h⟩)).not_gt hv.1
  refine ⟨place (p.1, (m + t) / 2), hfree _ ⟨by linarith, by linarith⟩, p.1, (m + t) / 2, t,
    by linarith, by linarith, rfl, Prod.ext rfl ht.symm, fun v hv => hfree v ⟨?_, hv.2⟩⟩
  linarith [hv.1]

/-- There is room just after a place. -/
theorem exists_isNext_right {F : Set (Fin k × Circle)} (hF : F.Finite) (p : Fin k × Circle) :
    ∃ x ∉ F, IsNext F p x := by
  obtain ⟨t, ht⟩ := Circle.exp_surjective p.2
  have hpi := Real.pi_pos
  obtain ⟨m, hm, hmin⟩ := Set.exists_min_image
    (insert (t + 2 * Real.pi) ({v | v ∈ Set.Ico t (t + 2 * Real.pi) ∧ place (p.1, v) ∈ F} \ {t}))
    id (((finite_angles hF p.1 _).subset Set.sdiff_subset).insert _) (Set.insert_nonempty _ _)
  simp only [id] at hm hmin
  have hmt : t < m ∧ m ≤ t + 2 * Real.pi := by
    rcases hm with rfl | hm
    · exact ⟨by linarith, le_rfl⟩
    · exact ⟨lt_of_le_of_ne hm.1.1.1 (Ne.symm hm.2), hm.1.1.2.le⟩
  have hfree : ∀ v ∈ Set.Ioo t m, place (p.1, v) ∉ F := fun v hv h =>
    (hmin v (.inr ⟨⟨⟨hv.1.le, hv.2.trans_le hmt.2⟩, h⟩, hv.1.ne'⟩)).not_gt hv.2
  refine ⟨place (p.1, (t + m) / 2), hfree _ ⟨by linarith, by linarith⟩, p.1, t, (t + m) / 2,
    by linarith, by linarith, Prod.ext rfl ht.symm, rfl, fun v hv => hfree v ⟨hv.1, ?_⟩⟩
  linarith [hv.2]

/-- An entry of a reading with a given place and name in its word. -/
theorem exists_split {L : List (ℝ × ℕ)} {i a : ℕ} (h : (L.map Prod.snd)[i]? = some a) :
    ∃ (A : List (ℝ × ℕ)) (r : ℝ × ℕ) (B : List (ℝ × ℕ)), L = A ++ r :: B ∧ A.length = i ∧
      r.2 = a := by
  obtain ⟨hi, ha⟩ := List.getElem?_eq_some_iff.1 h
  rw [List.length_map] at hi
  refine ⟨L.take i, L[i], L.drop (i + 1), ?_, List.length_take_of_le hi.le, by simpa using ha⟩
  rw [List.cons_getElem_drop_succ, List.take_append_drop]

/-- Entries at different positions of a reading have different places. -/
theorem place_ne {l : Fin k → List (ℝ × ℕ)} (hl : ∀ c, IsTurn ((l c).map Prod.fst)) {c₁ c₂ : Fin k}
    {A₁ B₁ A₂ B₂ : List (ℝ × ℕ)} {r₁ r₂ : ℝ × ℕ} (h₁ : l c₁ = A₁ ++ r₁ :: B₁)
    (h₂ : l c₂ = A₂ ++ r₂ :: B₂) (hne : (c₁, A₁.length) ≠ (c₂, A₂.length)) :
    place (c₁, r₁.1) ≠ place (c₂, r₂.1) := fun h => by
  obtain rfl : c₁ = c₂ := congrArg Prod.fst h
  have h3 := (hl c₁).eq_of_exp_eq (List.mem_map_of_mem (by simp [h₁]))
    (List.mem_map_of_mem (by simp [h₂])) (congrArg Prod.snd h)
  have hnd : ((l c₁).map Prod.fst).Nodup := (hl c₁).1.imp ne_of_lt
  refine hne (Prod.ext rfl ?_)
  have e₁ : ((l c₁).map Prod.fst)[A₁.length]? = some r₁.1 := by simp [h₁]
  have e₂ : ((l c₁).map Prod.fst)[A₂.length]? = some r₂.1 := by simp [h₂]
  obtain ⟨i₁, e₁⟩ := List.getElem?_eq_some_iff.1 e₁
  obtain ⟨i₂, e₂⟩ := List.getElem?_eq_some_iff.1 e₂
  exact hnd.getElem_inj_iff.1 (e₁.trans (h3.trans e₂.symm))

/-- **The four-term relations** are the alternating sums of the four diagrams that arise when one
end of a chord stops next to the two ends of another chord, just before and just after each. -/
theorem fourTerm_eq_span (R : Type*) [CommRing R] (k : ℕ) :
    fourTerm R k = Submodule.span R {v | ∃ S₁ S₂ S₃ S₄ : Chords (Fin k × Circle),
      IsFourTerm S₁ S₂ S₃ S₄ ∧ v = Finsupp.single S₁.diagram 1 - Finsupp.single S₂.diagram 1 +
        Finsupp.single S₃.diagram 1 - Finsupp.single S₄.diagram 1} := by
  refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_mono ?_)
  · rintro _ ⟨w, a, b, c₁, c₂, i₁, i₂, h₁, h₂, h₃, h₄, hi₁, hi₂, hne, rfl⟩
    have hlen := (List.getElem?_eq_some_iff.1 hi₁).1
    -- draw the first diagram and leave out the free end of the moving chord
    obtain ⟨T, hT⟩ := exists_diagram_eq (OnCircles.mk _ h₁)
    obtain ⟨l₁, hlw, hl₁⟩ := (diagram_eq_mk_iff h₁).1 hT
    obtain ⟨A, u, B, hAB, hw⟩ : ∃ (A : List (ℝ × ℕ)) (u : ℝ) (B : List (ℝ × ℕ)),
        l₁ c₁ = A ++ (u, b) :: B ∧ (A ++ B).map Prod.snd = w c₁ := by
      have h5 := hlw c₁
      unfold insertAt at h5
      rw [Function.update_self] at h5
      obtain ⟨A, r, B, h6, h7, hr⟩ := exists_split (L := l₁ c₁) (i := i₁) (a := b)
        (by rw [h5, List.getElem?_insertIdx_self, if_pos hlen.le])
      refine ⟨A, r.1, B, hr ▸ h6, List.insertIdx_injective i₁ b ?_⟩
      have h8 := insertIdx_append_length (A.map Prod.snd) (B.map Prod.snd) b
      rw [List.length_map, h7, ← List.map_append] at h8
      have h9 : A.map Prod.snd ++ b :: B.map Prod.snd = (w c₁).insertIdx i₁ b := by
        rw [← h5, h6, List.map_append, List.map_cons, hr]
      exact h8.trans h9
    obtain ⟨l, rfl, hl, rfl⟩ : ∃ l : Fin k → List (ℝ × ℕ), (fun c => (l c).map Prod.snd) = w ∧
        l c₁ = A ++ B ∧ l₁ = Function.update l c₁ (A ++ (u, b) :: B) := by
      refine ⟨Function.update l₁ c₁ (A ++ B), funext fun c => ?_, Function.update_self .., ?_⟩
      · by_cases hc : c = c₁
        · subst hc
          rw [Function.update_self, hw]
        · have h5 := hlw c
          unfold insertAt at h5
          rw [Function.update_of_ne hc] at h5
          rw [Function.update_of_ne hc, h5]
      · rw [Function.update_idem, ← hAB, Function.update_eq_self]
    obtain ⟨S, q, hS, -, -⟩ := hl₁.exists_isReadWith hl
    obtain ⟨A₁, r₁, B₁, e₁, rfl, ha₁⟩ := exists_split hi₁
    obtain ⟨A₂, r₂, B₂, e₂, rfl, ha₂⟩ := exists_split hi₂
    have hF : (insert q S.feet).Finite := S.finite_feet.insert q
    obtain ⟨x₁, hx₁, n₁⟩ := exists_isNext_left hF (place (c₁, r₁.1))
    obtain ⟨x₂, hx₂, n₂⟩ := exists_isNext_right hF (place (c₁, r₁.1))
    obtain ⟨x₃, hx₃, n₃⟩ := exists_isNext_left hF (place (c₂, r₂.1))
    obtain ⟨x₄, hx₄, n₄⟩ := exists_isNext_right hF (place (c₂, r₂.1))
    have hpp : s(place (c₁, r₁.1), place (c₂, r₂.1)) ∈ S.pairs := hS.pairs_eq ▸
      ⟨(place (c₁, r₁.1), r₁.2), ⟨r₁, by simp [place, e₁], rfl, rfl⟩, (place (c₂, r₂.1), r₂.2),
        ⟨r₂, by simp [place, e₂], rfl, rfl⟩, place_ne hS.isTurn e₁ e₂ hne, ha₁.trans ha₂.symm, rfl⟩
    refine ⟨S.insertChord hS.notMem_feet hx₁, S.insertChord hS.notMem_feet hx₂,
      S.insertChord hS.notMem_feet hx₃, S.insertChord hS.notMem_feet hx₄,
      ⟨S, _, _, q, x₁, x₂, x₃, x₄, hpp, hS.notMem_feet, rfl, rfl, rfl, rfl, n₁, n₂, n₃, n₄⟩, ?_⟩
    rw [hS.diagram_before e₁ n₁ rfl h₁, hS.diagram_after e₁ n₂ rfl h₂,
      hS.diagram_before e₂ n₃ rfl h₃, hS.diagram_after e₂ n₄ rfl h₄]
  · rintro _ ⟨S₁, S₂, S₃, S₄, ⟨S, p, p', q, x₁, x₂, x₃, x₄, hpp, hq, h₁, h₂, h₃, h₄, n₁, n₂, n₃,
      n₄⟩, rfl⟩
    have hnew : s(q, x₁) ∈ S₁.pairs := h₁ ▸ Set.mem_insert _ _
    have hx₁ : s(q, x₁) ∉ S.pairs := fun h => hq ⟨_, h, Sym2.mem_mk_left _ _⟩
    -- read the first drawing and leave out the free end of the moving chord
    obtain ⟨w₁, hw₁, hD⟩ := S₁.diagram.exists_mk
    obtain ⟨l₁, hlw, hl₁⟩ := (diagram_eq_mk_iff hw₁).1 hD
    obtain ⟨c, r, hr, hrx⟩ : ∃ c, ∃ r ∈ l₁ c, place (c, r.1) = x₁ := by
      obtain ⟨c, r, hr, c', r', hr', -, -, h5⟩ := hl₁.mem_pairs_iff.1 hnew
      rcases Sym2.eq_iff.1 h5 with h6 | h6
      · exact ⟨c', r', hr', h6.2.symm⟩
      · exact ⟨c, r, hr, h6.2.symm⟩
    subst hrx
    obtain ⟨u, b⟩ := r
    obtain ⟨A, B, hAB⟩ := List.append_of_mem hr
    obtain ⟨l, hl, rfl⟩ : ∃ l : Fin k → List (ℝ × ℕ), l c = A ++ B ∧
        l₁ = Function.update l c (A ++ (u, b) :: B) :=
      ⟨Function.update l₁ c (A ++ B), Function.update_self ..,
        by rw [Function.update_idem, ← hAB, Function.update_eq_self]⟩
    obtain ⟨S', q', hS', hq', hpairs⟩ := hl₁.exists_isReadWith hl
    obtain rfl : q' = q := by
      have h5 := S₁.eq_of_mem _ hnew s(q', place (c, u)) (hpairs ▸ Set.mem_insert _ _) _
        (Sym2.mem_mk_right _ _) (Sym2.mem_mk_right _ _)
      exact (Sym2.congr_left.1 h5).symm
    obtain rfl : S' = S := Chords.ext <| by
      have h5 : s(q', place (c, u)) ∉ S'.pairs := fun h =>
        hS'.notMem_feet ⟨_, h, Sym2.mem_mk_left _ _⟩
      rw [← Set.insert_sdiff_self_of_notMem h5, ← hpairs, h₁, Set.insert_sdiff_self_of_notMem hx₁]
    have hM : IsCodeMissing (fun c => (l c).map Prod.snd) b := by
      refine .of_isCode_insertAt (c := c) (p := A.length) (by simp [hl]) ?_
      rwa [← funext (map_snd_update hl (u, b)), funext hlw]
    -- the ends of the fixed chord
    obtain ⟨c₁, r₁, c₂, r₂, hr₁, hr₂, ha, rfl, rfl⟩ : ∃ c₁ r₁ c₂ r₂, r₁ ∈ l c₁ ∧ r₂ ∈ l c₂ ∧
        r₁.2 = r₂.2 ∧ p = place (c₁, r₁.1) ∧ p' = place (c₂, r₂.1) := by
      obtain ⟨⟨⟨c₁, z₁⟩, a₁⟩, ⟨r₁, hr₁, h5, h6⟩, ⟨⟨c₂, z₂⟩, a₂⟩, ⟨r₂, hr₂, h7, h8⟩, -, ha, h9⟩ :=
        hS'.pairs_eq ▸ hpp
      dsimp only at hr₁ h5 h6 hr₂ h7 h8 ha h9
      subst h5 h6 h7 h8
      rcases Sym2.eq_iff.1 h9 with h | h
      · exact ⟨c₁, r₁, c₂, r₂, hr₁, hr₂, ha, h.1, h.2⟩
      · exact ⟨c₂, r₂, c₁, r₁, hr₂, hr₁, ha.symm, h.1, h.2⟩
    obtain ⟨A₁, B₁, e₁⟩ := List.append_of_mem hr₁
    obtain ⟨A₂, B₂, e₂⟩ := List.append_of_mem hr₂
    have i₁ : A₁.length < ((l c₁).map Prod.snd).length := by simp [e₁]
    have i₂ : A₂.length < ((l c₂).map Prod.snd).length := by simp [e₂]
    refine ⟨fun c => (l c).map Prod.snd, r₁.2, b, c₁, c₂, A₁.length, A₂.length,
      hM.isCode_insertAt c₁ i₁.le, hM.isCode_insertAt c₁ i₁, hM.isCode_insertAt c₂ i₂.le,
      hM.isCode_insertAt c₂ i₂, by simp [e₁], by simp [e₂, ha], fun h => ?_, ?_⟩
    · obtain rfl : c₁ = c₂ := congrArg Prod.fst h
      obtain ⟨-, h5⟩ := List.append_inj (e₁.symm.trans e₂) (congrArg Prod.snd h)
      rw [(List.cons.inj h5).1] at hpp
      exact S'.not_isDiag _ hpp (Sym2.mk_isDiag_iff.2 rfl)
    · rw [hS'.diagram_before e₁ n₁ h₁, hS'.diagram_after e₁ n₂ h₂, hS'.diagram_before e₂ n₃ h₃,
        hS'.diagram_after e₂ n₄ h₄]

end Checks.Chords
