/-
Connected sums of chord diagrams by cutting and gluing drawings.
-/
import Canon.Lemmas.Checks.ChordDiagram.GaussCode
import Canon.Lemmas.ChordDiagram.Product

/-!
# Connected sums of drawings

The product of two chord diagrams, and the action of the chord diagrams on a circle on those on
several circles, are defined by cutting two circles away from the chords and gluing the two arcs
into one circle. Here this is done with drawings, and the result is compared with
`ChordDiagram.Space.connectedSum` and `ChordDiagram.ReducedSpace.connectedSum`. In particular the
places where the circles are cut do not matter.

## Main definitions

* `Checks.Chords.IsConnectedSum`: a drawing obtained by cutting and gluing.

## Main results

* `Checks.Chords.exists_isConnectedSum`: two drawings can be cut anywhere and glued.
* `Checks.Chords.space_connectedSum`, `Checks.Chords.reduced_connectedSum`: the connected sum of
  the classes of two drawings is the class of every drawing obtained in this way.
-/

open ChordDiagram

namespace Checks.Chords

variable {k : ℕ}

/-- `f` lays the `c`-th circle, cut open at the angle `a`, onto the arc of the `i`-th circle from
the angle `r` to the angle `s`, in the direction of the circles. -/
def IsLaidAlong {j : ℕ} (f : Fin j × Circle → Fin k × Circle) (c : Fin j) (a : ℝ) (i : Fin k)
    (r s : ℝ) : Prop :=
  ∃ F : ℝ → ℝ, StrictMonoOn F (Set.Ioo a (a + 2 * Real.pi)) ∧
    ∀ t ∈ Set.Ioo a (a + 2 * Real.pi), F t ∈ Set.Ioo r s ∧ f (place (c, t)) = place (i, F t)

/-- Different points of the circle are laid on different points of the arc. -/
theorem IsLaidAlong.eq_of_eq {j : ℕ} {f : Fin j × Circle → Fin k × Circle} {c : Fin j} {a : ℝ}
    {i : Fin k} {r s : ℝ} (hf : IsLaidAlong f c a i r s) (hrs : s ≤ r + 2 * Real.pi) {t t' : ℝ}
    (ht : t ∈ Set.Ioo a (a + 2 * Real.pi)) (ht' : t' ∈ Set.Ioo a (a + 2 * Real.pi))
    (h : f (place (c, t)) = f (place (c, t'))) : t = t' := by
  obtain ⟨F, hF, hfF⟩ := hf
  rw [(hfF t ht).2, (hfF t' ht').2] at h
  have h1 := (hfF t ht).1
  have h2 := (hfF t' ht').1
  exact hF.injOn ht ht' (eq_of_exp_eq_of_mem_Ico (a := r) ⟨h1.1.le, h1.2.trans_le hrs⟩
    ⟨h2.1.le, h2.2.trans_le hrs⟩ (congrArg Prod.snd h))

/-- The drawing `U` on `k` circles is a connected sum of the drawing `S` on one circle and the
drawing `T` on `k` circles along the `i`-th circle: the circle of `S` is cut at the angle `a` and
the `i`-th circle of `T` at the angle `b`, away from the chords, and the two arcs with their chords
are laid along the two halves of the `i`-th circle of `U`. -/
def IsConnectedSum (i : Fin k) (a b : ℝ) (S : Chords (Fin 1 × Circle))
    (T U : Chords (Fin k × Circle)) : Prop :=
  ∃ (f : Fin 1 × Circle → Fin k × Circle) (g : Fin k × Circle → Fin k × Circle),
    place (0, a) ∉ S.feet ∧ IsLaidAlong f 0 a i 0 Real.pi ∧
    place (i, b) ∉ T.feet ∧ IsLaidAlong g i b i Real.pi (2 * Real.pi) ∧
    (∀ c ≠ i, ∀ z, g (c, z) = (c, z)) ∧ U.pairs = Sym2.map f '' S.pairs ∪ Sym2.map g '' T.pairs

/-- A drawing can be read from any places on. -/
theorem exists_isReadAlong_from (S : Chords (Fin k × Circle)) (s : Fin k → ℝ) :
    ∃ l, S.IsReadAlong l ∧ (IsCode fun c => (l c).map Prod.snd) ∧
      ∀ c, ∀ p ∈ l c, p.1 ∈ Set.Ico (s c) (s c + 2 * Real.pi) := by
  obtain ⟨m, e, he, hI⟩ := S.exists_isListedBy s
  obtain ⟨l, hl, hs, hlw⟩ := he.exists_isReadAlong hI
  exact ⟨l, hl, (funext hlw : (fun c => (l c).map Prod.snd) = _) ▸ isCode_endpointWords e, hs⟩

/-- Named places in two families with different names are joined separately. -/
theorem joined_union {X : Type*} {E E' : Set (X × ℕ)} (h : ∀ P ∈ E, ∀ Q ∈ E', P.2 ≠ Q.2) :
    joined (E ∪ E') = joined E ∪ joined E' := by
  ext x
  constructor
  · rintro ⟨P, hP | hP, Q, hQ | hQ, h1, h2, rfl⟩
    · exact .inl ⟨P, hP, Q, hQ, h1, h2, rfl⟩
    · exact absurd h2 (h P hP Q hQ)
    · exact absurd h2.symm (h Q hQ P hP)
    · exact .inr ⟨P, hP, Q, hQ, h1, h2, rfl⟩
  · rintro (⟨P, hP, Q, hQ, h1, h2, rfl⟩ | ⟨P, hP, Q, hQ, h1, h2, rfl⟩)
    · exact ⟨P, .inl hP, Q, .inl hQ, h1, h2, rfl⟩
    · exact ⟨P, .inr hP, Q, .inr hQ, h1, h2, rfl⟩

/-- Named places are joined in the same way after they are moved and renamed. -/
theorem joined_image {X Y : Type*} {E : Set (X × ℕ)} {f : X → Y} {r : ℕ → ℕ}
    (hf : ∀ P ∈ E, ∀ Q ∈ E, f P.1 = f Q.1 → P.1 = Q.1) (hr : r.Injective) :
    joined (Prod.map f r '' E) = Sym2.map f '' joined E := by
  ext x
  constructor
  · rintro ⟨_, ⟨P, hP, rfl⟩, _, ⟨Q, hQ, rfl⟩, h1, h2, rfl⟩
    exact ⟨_, ⟨P, hP, Q, hQ, fun h => h1 (congrArg f h), hr h2, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨P, hP, Q, hQ, h1, h2, rfl⟩, rfl⟩
    exact ⟨_, ⟨P, hP, rfl⟩, _, ⟨Q, hQ, rfl⟩, fun h => h1 (hf P hP Q hQ h), congrArg r h2, rfl⟩

/-- The named places of a reading, circle by circle. -/
theorem mem_ends_iff_exists {l : Fin k → List (ℝ × ℕ)} {P : (Fin k × Circle) × ℕ} :
    P ∈ ends l ↔ ∃ c, ∃ p ∈ l c, (place (c, p.1), p.2) = P := by
  constructor
  · rintro ⟨p, hp, h1, h2⟩
    exact ⟨_, p, hp, Prod.ext (Prod.ext rfl h1.symm) h2.symm⟩
  · rintro ⟨c, p, hp, rfl⟩
    exact ⟨p, hp, rfl, rfl⟩

variable (R : Type*) [CommRing R]

/-- Two drawings that are cut away from the chords can be glued, and the result has the connected
sum of their classes. -/
theorem exists_glued {i : Fin k} {S : Chords (Fin 1 × Circle)} {T : Chords (Fin k × Circle)}
    {a b : ℝ} {f : Fin 1 × Circle → Fin k × Circle} {g : Fin k × Circle → Fin k × Circle}
    (ha : place (0, a) ∉ S.feet) (hf : IsLaidAlong f 0 a i 0 Real.pi) (hb : place (i, b) ∉ T.feet)
    (hg : IsLaidAlong g i b i Real.pi (2 * Real.pi)) (hg' : ∀ c ≠ i, ∀ z, g (c, z) = (c, z)) :
    ∃ U : Chords (Fin k × Circle), U.pairs = Sym2.map f '' S.pairs ∪ Sym2.map g '' T.pairs ∧
      U.diagram.order = S.diagram.order + T.diagram.order ∧
      Space.connectedSum i (Space.of R S.diagram) (Space.of R T.diagram) =
        Space.of R U.diagram := by
  obtain ⟨lS, hS, hu, hSa⟩ := S.exists_isReadAlong_from fun _ => a
  obtain ⟨lT, hT, hw, hTb⟩ := T.exists_isReadAlong_from (Function.update 0 i b)
  have hfinj := fun {t t'} => hf.eq_of_eq (by linarith [Real.pi_pos]) (t := t) (t' := t')
  have hginj := fun {t t'} => hg.eq_of_eq (by linarith [Real.pi_pos]) (t := t) (t' := t')
  obtain ⟨F, hF, hfF⟩ := hf
  obtain ⟨G, hG, hgG⟩ := hg
  have hpS : ∀ p ∈ lS 0, p.1 ∈ Set.Ioo a (a + 2 * Real.pi) := fun p hp =>
    ⟨lt_of_le_of_ne (hSa 0 p hp).1 fun h => ha (h ▸ hS.mem_feet (place (0, p.1), p.2)
      ⟨p, hp, rfl, rfl⟩), (hSa 0 p hp).2⟩
  have hpT : ∀ p ∈ lT i, p.1 ∈ Set.Ioo b (b + 2 * Real.pi) := fun p hp => by
    have h1 := hTb i p hp
    rw [Function.update_self] at h1
    exact ⟨lt_of_le_of_ne h1.1 fun h => hb (h ▸ hT.mem_feet (place (i, p.1), p.2)
      ⟨p, hp, rfl, rfl⟩), h1.2⟩
  set l : Fin k → List (ℝ × ℕ) := Function.update (fun c => (lT c).map fun p => (p.1, 2 * p.2)) i
    ((lS 0).map (fun p => (F p.1, 2 * p.2 + 1)) ++ (lT i).map fun p => (G p.1, 2 * p.2)) with hl
  have hlw : ∀ c, (l c).map Prod.snd = sumWords i (fun c => (lS c).map Prod.snd)
      (fun c => (lT c).map Prod.snd) c := fun c => by
    unfold sumWords spliceWords
    by_cases hc : c = i
    · subst hc
      simp [hl, prependAt_self, Function.comp_def]
    · simp [hl, prependAt_of_ne _ hc, Function.update_of_ne hc, Function.comp_def]
  have hlT : ∀ c, IsTurn ((l c).map Prod.fst) := fun c => by
    by_cases hc : c = i
    · have e1 : (l c).map Prod.fst = ((lS 0).map fun p => F p.1) ++ (lT i).map fun p => G p.1 := by
        subst hc
        simp [hl, Function.comp_def]
      have hA : ∀ x ∈ (lS 0).map fun p => F p.1, x ∈ Set.Ioo 0 Real.pi := fun x hx => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
        exact (hfF _ (hpS p hp)).1
      have hB : ∀ x ∈ (lT i).map fun p => G p.1, x ∈ Set.Ioo Real.pi (2 * Real.pi) := fun x hx => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
        exact (hgG _ (hpT p hp)).1
      have hAB : ∀ x ∈ (l c).map Prod.fst, x ∈ Set.Ioo 0 (2 * Real.pi) := fun x hx => by
        rcases List.mem_append.1 (e1 ▸ hx) with h | h
        · exact ⟨(hA x h).1, by linarith [(hA x h).2, Real.pi_pos]⟩
        · exact ⟨by linarith [(hB x h).1, Real.pi_pos], (hB x h).2⟩
      refine ⟨?_, fun x hx y hy => by linarith [(hAB x hx).2, (hAB y hy).1]⟩
      rw [e1]
      exact List.pairwise_append.2 ⟨List.pairwise_map.2 ((List.pairwise_map.1
        (hS.isTurn 0).1).imp_of_mem fun hp hq h => hF (hpS _ hp) (hpS _ hq) h),
        List.pairwise_map.2 ((List.pairwise_map.1 (hT.isTurn i).1).imp_of_mem
        fun hp hq h => hG (hpT _ hp) (hpT _ hq) h), fun x hx y hy => (hA x hx).2.trans (hB y hy).1⟩
    · have h1 := hT.isTurn c
      simpa [hl, Function.update_of_ne hc, Function.comp_def] using h1
  have hends : ends l = Prod.map f (fun n => 2 * n + 1) '' ends lS ∪
      Prod.map g (fun n => 2 * n) '' ends lT := by
    ext P
    simp only [Set.mem_union, Set.mem_image, mem_ends_iff_exists]
    constructor
    · rintro ⟨c, p, hp, rfl⟩
      by_cases hc : c = i
      · rw [hc, hl, Function.update_self] at hp
        rcases List.mem_append.1 hp with h | h
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h
          exact .inl ⟨_, ⟨0, q, hq, rfl⟩, Prod.ext (hc ▸ (hfF _ (hpS q hq)).2) rfl⟩
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h
          exact .inr ⟨_, ⟨i, q, hq, rfl⟩, Prod.ext (hc ▸ (hgG _ (hpT q hq)).2) rfl⟩
      · rw [hl, Function.update_of_ne hc] at hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
        exact .inr ⟨_, ⟨c, q, hq, rfl⟩, Prod.ext (hg' c hc _) rfl⟩
    · rintro (⟨_, ⟨c, p, hp, rfl⟩, rfl⟩ | ⟨_, ⟨c, p, hp, rfl⟩, rfl⟩)
      · obtain rfl := Fin.fin_one_eq_zero c
        refine ⟨i, (F p.1, 2 * p.2 + 1), ?_, Prod.ext (hfF _ (hpS p hp)).2.symm rfl⟩
        rw [hl, Function.update_self]
        exact List.mem_append_left _ (List.mem_map.2 ⟨p, hp, rfl⟩)
      · by_cases hc : c = i
        · subst hc
          refine ⟨c, (G p.1, 2 * p.2), ?_, Prod.ext (hgG _ (hpT p hp)).2.symm rfl⟩
          rw [hl, Function.update_self]
          exact List.mem_append_right _ (List.mem_map.2 ⟨p, hp, rfl⟩)
        · refine ⟨c, (p.1, 2 * p.2), ?_, Prod.ext (hg' c hc _).symm rfl⟩
          rw [hl, Function.update_of_ne hc]
          exact List.mem_map.2 ⟨p, hp, rfl⟩
  obtain ⟨U, hU, hUD⟩ := exists_isReadAlong (hu.sumWords i hw) hlw hlT
  have hSD := (diagram_eq_mk_iff hu).2 ⟨lS, fun _ => rfl, hS⟩
  have hTD := (diagram_eq_mk_iff hw).2 ⟨lT, fun _ => rfl, hT⟩
  refine ⟨U, ?_, ?_, ?_⟩
  · rw [hU.pairs_eq, hends, joined_union, joined_image, joined_image, ← hS.pairs_eq, ← hT.pairs_eq]
    · intro P hP Q hQ h
      obtain ⟨c, p, hp, rfl⟩ := mem_ends_iff_exists.1 hP
      obtain ⟨d, q, hq, rfl⟩ := mem_ends_iff_exists.1 hQ
      by_cases hc : c = i <;> by_cases hd : d = i
      · subst hc hd
        exact congrArg (fun t => place (d, t)) (hginj (hpT p hp) (hpT q hq) h)
      · subst hc
        rw [(hgG _ (hpT p hp)).2, show g (place (d, q.1)) = _ from hg' d hd _] at h
        exact absurd (congrArg Prod.fst h).symm hd
      · subst hd
        rw [(hgG _ (hpT q hq)).2, show g (place (c, p.1)) = _ from hg' c hc _] at h
        exact absurd (congrArg Prod.fst h) hc
      · rwa [show g (place (c, p.1)) = _ from hg' c hc _,
          show g (place (d, q.1)) = _ from hg' d hd _] at h
    · exact injective_two_mul
    · intro P hP Q hQ h
      obtain ⟨c, p, hp, rfl⟩ := mem_ends_iff_exists.1 hP
      obtain ⟨d, q, hq, rfl⟩ := mem_ends_iff_exists.1 hQ
      obtain rfl := Fin.fin_one_eq_zero c
      obtain rfl := Fin.fin_one_eq_zero d
      exact congrArg (fun t => place ((0 : Fin 1), t)) (hfinj (hpS p hp) (hpS q hq) h)
    · exact injective_two_mul_add_one
    · rintro _ ⟨P, -, rfl⟩ _ ⟨Q, -, rfl⟩
      exact two_mul_add_one_ne_two_mul P.2 Q.2
  · rw [hSD, hTD, hUD]
    exact OnCircles.order_mk_spliceWords i hu hw _
  · rw [hSD, hTD, Space.connectedSum_of_mk_eq_of, hUD]

/-- A circle can be cut open at any point and laid along any arc. -/
theorem exists_isLaidAlong {j : ℕ} (c : Fin j) (a : ℝ) (i : Fin k) {r s : ℝ} (h : r < s)
    (g : Fin j × Circle → Fin k × Circle) :
    ∃ f : Fin j × Circle → Fin k × Circle, IsLaidAlong f c a i r s ∧
      ∀ d ≠ c, ∀ z, f (d, z) = g (d, z) := by
  choose θ hθ hexp using exists_exp_eq a
  have hpi := Real.two_pi_pos
  set F : ℝ → ℝ := fun t => r + (s - r) * ((t - a) / (2 * Real.pi)) with hF
  refine ⟨fun p => if p.1 = c then place (i, F (θ p.2)) else g p, ⟨F, fun t _ t' _ htt' => ?_,
    fun t ht => ⟨?_, ?_⟩⟩, fun d hd z => if_neg hd⟩
  · have h1 : (t - a) / (2 * Real.pi) < (t' - a) / (2 * Real.pi) := by gcongr
    have h2 := mul_lt_mul_of_pos_left h1 (sub_pos.2 h)
    simp only [hF]
    linarith
  · have h1 : 0 < (t - a) / (2 * Real.pi) := div_pos (by linarith [ht.1]) hpi
    have h2 : (t - a) / (2 * Real.pi) < 1 := (div_lt_one hpi).2 (by linarith [ht.2])
    simp only [hF]
    constructor <;> nlinarith
  · have h1 : θ (Circle.exp t) = t :=
      eq_of_exp_eq_of_mem_Ico (hθ _) (Set.Ioo_subset_Ico_self ht) (hexp _)
    simp [place, h1]

/-- **Two drawings can be cut and glued** at any points away from the chords. -/
theorem exists_isConnectedSum {i : Fin k} {S : Chords (Fin 1 × Circle)}
    {T : Chords (Fin k × Circle)} {a b : ℝ} (ha : place (0, a) ∉ S.feet)
    (hb : place (i, b) ∉ T.feet) : ∃ U, IsConnectedSum i a b S T U := by
  have hpi := Real.pi_pos
  obtain ⟨f, hf, -⟩ := exists_isLaidAlong (0 : Fin 1) a i hpi fun _ => place (i, 0)
  obtain ⟨g, hg, hg'⟩ := exists_isLaidAlong i b i (by linarith : Real.pi < 2 * Real.pi) id
  obtain ⟨U, hU, -, -⟩ := exists_glued ℤ ha hf hb hg hg'
  exact ⟨U, f, g, ha, hf, hb, hg, hg', hU⟩

/-- The chords of a connected sum are the chords of the two drawings. -/
theorem IsConnectedSum.ncard_eq {i : Fin k} {a b : ℝ} {S : Chords (Fin 1 × Circle)}
    {T U : Chords (Fin k × Circle)} (h : IsConnectedSum i a b S T U) :
    U.pairs.ncard = S.pairs.ncard + T.pairs.ncard := by
  obtain ⟨f, g, ha, hf, hb, hg, hg', hU⟩ := h
  obtain ⟨V, hV, h, -⟩ := exists_glued ℤ ha hf hb hg hg'
  rwa [Chords.ext (hU.trans hV.symm), ← order_diagram, ← order_diagram, ← order_diagram]

/-- **The connected sum of chord diagrams is given by cutting and gluing**: the connected sum of
the classes of two drawings is the class of the glued drawing, wherever they are cut. -/
theorem space_connectedSum {i : Fin k} {a b : ℝ} {S : Chords (Fin 1 × Circle)}
    {T U : Chords (Fin k × Circle)} (h : IsConnectedSum i a b S T U) :
    Space.connectedSum i (Space.of R S.diagram) (Space.of R T.diagram) = Space.of R U.diagram := by
  obtain ⟨f, g, ha, hf, hb, hg, hg', hU⟩ := h
  obtain ⟨V, hV, -, h⟩ := exists_glued R ha hf hb hg hg'
  rwa [Chords.ext (hU.trans hV.symm)]

/-- The same for unframed chord diagrams. -/
theorem reduced_connectedSum {i : Fin k} {a b : ℝ} {S : Chords (Fin 1 × Circle)}
    {T U : Chords (Fin k × Circle)} (h : IsConnectedSum i a b S T U) :
    ReducedSpace.connectedSum i (ReducedSpace.of R S.diagram) (ReducedSpace.of R T.diagram) =
      ReducedSpace.of R U.diagram := by
  rw [← Space.toReduced_of, ← Space.toReduced_of, ← Space.toReduced_connectedSum,
    space_connectedSum R h, Space.toReduced_of]

end Checks.Chords
