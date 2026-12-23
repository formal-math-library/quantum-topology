/-
The local models at points and lines of the trivial theory.
-/
import Canon.DefectTQFT.TrivialRT.DefectData
import Canon.DefectTQFT.TrivialRT.StateSum
import Canon.Lemmas.DefectTQFT.Bord.Contract
import Canon.Lemmas.DefectTQFT.Bord.MapLaws
import Canon.Lemmas.DefectTQFT.Bord.SphereCone
import Canon.Lemmas.DefectTQFT.TrivialRT.Decorate.LineMarking

/-!
# The models at points and lines

A complex modelled on the trivial theory has the circle of the label as chart at a point of a
line of a surface, and the sphere of the label as link at a point.  Inside a line the link is a
suspension of the circle of the label, both poles of which have this circle as chart, and so has
the apex of the model of an end over a point of a line.

## Main results

* `DefectTQFT.equivalent_lineChart_of_isModelledAt`: the chart at a point of a line of a surface;
* `DefectTQFT.equivalent_link_linkModel`: the link of a point;
* `DefectTQFT.exists_link_suspension`: the link of a vertex inside a line;
* `DefectTQFT.lineChart_joinSphere_pole`, `DefectTQFT.lineChart_endCone`: the charts of the models.
-/

open Finset

noncomputable section

universe u

namespace DefectTQFT

open StratifiedComplex

section General

variable {n c : ℕ} {L : Fin (n + 1) → Type u}

theorem relabelSign_of_strictMono {f : ℕ → ℕ} (hf : StrictMono f) (s : Finset ℕ) :
    relabelSign f s = 1 := by
  rw [relabelSign, filter_eq_empty_iff.2 fun p _ h => absurd (hf h.1) (not_lt.2 h.2.le)]
  rfl

theorem evenPart_image_odd (s : Finset ℕ) : evenPart (s.image (2 * · + 1)) = ∅ := by
  refine eq_empty_of_forall_notMem fun m h => ?_
  obtain ⟨a, -, ha⟩ := mem_image.1 (mem_evenPart.1 h)
  omega

theorem oddPart_image_odd (s : Finset ℕ) : oddPart (s.image (2 * · + 1)) = s := by
  ext m
  simp [mem_oddPart]

theorem image_oddPart_of_evenPart {u : Finset ℕ} (h : evenPart u = ∅) :
    (oddPart u).image (2 * · + 1) = u := by
  rw [image_oddPart]
  refine filter_true_of_mem fun w hw => ?_
  by_contra hodd
  exact notMem_empty (w / 2) (h ▸ mem_evenPart.2 (show 2 * (w / 2) ∈ u by
    rwa [show 2 * (w / 2) = w by omega]))

/-- Where the plain sphere is empty a join is the sphere, negated for the positive sign. -/
theorem joinSphere_self (x : Σ i, L i) (o : ℤˣ) (S : StratifiedComplex L (x.1 + 1)) :
    joinSphere ((x.1 : ℕ) + 1) x o S = (if o = 1 then S.reverse else S).map (2 * · + 1) := by
  set T := if o = 1 then S.reverse else S with hT
  have hTl : ∀ s, T.label s = S.label s := fun s => by
    rw [hT]; split_ifs <;> rfl
  have hmono : StrictMono fun a : ℕ => 2 * a + 1 := fun a b h => by
    show 2 * a + 1 < 2 * b + 1
    omega
  have hrange : (x.1 : ℕ) + 1 - ((x.1 : ℕ) + 1) + 1 = 1 := by omega
  have hl : ∀ s : Finset ℕ, s.Nonempty →
      joinLabel ((x.1 : ℕ) + 1) x S (s.image (2 * · + 1)) = S.label s := fun s hs => by
    unfold joinLabel
    rw [if_neg, oddPart_image_odd, if_neg hs.ne_empty]
    rw [not_or, not_or, hrange, evenPart_image_odd, not_not]
    exact ⟨(hs.image _).ne_empty, empty_ssubset.2 ⟨0, by simp⟩, by omega⟩
  refine eq_map hmono.injective.injOn (fun s hs => (hl s (nonempty_of_mem_faces hs)).trans
    (hTl s).symm) (fun t ht => ?_) fun s hs => ?_
  · have ht' : (joinLabel ((x.1 : ℕ) + 1) x S t).isSome := ht
    unfold joinLabel at ht'
    rw [hrange] at ht'
    split_ifs at ht' with h h'
    · simp at ht'
    all_goals rw [not_or, not_or, not_not] at h
    all_goals have hev : evenPart t = ∅ := card_eq_zero.1 (by
      have := card_lt_card h.2.1
      rw [card_range] at this
      omega)
    · exact absurd ((image_oddPart_of_evenPart hev).symm.trans (by rw [h', image_empty])) h.1
    · exact ⟨oddPart t, mem_faces.2 (by rw [hTl]; exact ht'), image_oddPart_of_evenPart hev⟩
  · obtain ⟨y, hy, hc⟩ := id hs
    rw [hTl] at hy
    have hne := nonempty_of_mem_faces (mem_faces.2 (by rw [hy]; rfl) : s ∈ S.faces)
    rw [relabelSign_of_strictMono hmono, mul_one]
    simp only [joinSphere, topOrient]
    rw [if_pos ⟨y, (hl s hne).trans hy, by rwa [card_image_of_injective _ hmono.injective]⟩,
      evenPart_image_odd, oddPart_image_odd, if_neg hne.ne_empty, hrange]
    have hTo : T.orient s = -o * S.orient s := by
      rcases Int.units_eq_one_or o with rfl | rfl
      · rw [hT, if_pos rfl, orient_reverse ⟨y, hy, hc⟩, neg_one_mul]
      · rw [hT, if_neg (by decide), neg_neg, one_mul]
    simp [hTo, shuffleSign]

end General

section Charts

variable {L : Fin 4 → Type u}

/-- The label of a pole of a suspension. -/
theorem label_joinSphere_pole (y : L 1) (o : ℤˣ) (S : StratifiedComplex L 2) {p : ℕ}
    (hp : p < 2) :
    (joinSphere 1 (⟨1, y⟩ : Σ i, L i) o S).label {2 * p} = some ⟨1, y⟩ := by
  rw [label_joinSphere_one]
  have h1 : evenPart ({2 * p} : Finset ℕ) = {p} := by ext m; simp [mem_evenPart]
  have h2 : oddPart ({2 * p} : Finset ℕ) = ∅ := by ext m; simp [mem_oddPart]; omega
  rw [h1, h2, if_neg, if_pos rfl]
  rw [not_or, not_not]
  refine ⟨singleton_ne_empty _, Finset.ssubset_iff_subset_ne.2
    ⟨singleton_subset_iff.2 (mem_range.2 hp), fun h => ?_⟩⟩
  have := congrArg Finset.card h
  simp at this

/-- The points of lines of a suspension are its poles. -/
theorem exists_pole (y : L 1) (o : ℤˣ) (S : StratifiedComplex L 2) {s : Finset ℕ} {z : L 1}
    (h : (joinSphere 1 (⟨1, y⟩ : Σ i, L i) o S).label s = some ⟨1, z⟩) (hs : s.card = 1) :
    ∃ p < 2, s = {2 * p} := by
  rw [label_joinSphere_one] at h
  split_ifs at h with h1 h2
  · rw [not_or, not_not] at h1
    obtain ⟨b, rfl⟩ := card_eq_one.1 hs
    rcases Nat.even_or_odd' b with ⟨p, rfl | rfl⟩
    · exact ⟨p, mem_range.1 (h1.2.1 (mem_evenPart.2 (mem_singleton_self _))), rfl⟩
    · exact absurd (h2 ▸ mem_oddPart.2 (mem_singleton_self _) : p ∈ (∅ : Finset ℕ))
        (notMem_empty p)
  · have h3 : (oddPart s).card + 2 ≤ 1 + 1 := S.card_le h
    have := card_pos.2 (nonempty_iff_ne_empty.2 h2)
    omega

/-- Both poles of a suspension have the reversed sphere as chart. -/
theorem lineChart_joinSphere_pole (y : L 1) (o : ℤˣ) (S : StratifiedComplex L 2) {p : ℕ}
    (hp : p < 2) :
    (joinSphere 1 (⟨1, y⟩ : Σ i, L i) o S).lineChart (2 * p) = S.reverse.map (2 * · + 1) := by
  set J := joinSphere 1 (⟨1, y⟩ : Σ i, L i) o S
  have hmono : StrictMono fun a : ℕ => 2 * a + 1 := fun a b h => by
    show 2 * a + 1 < 2 * b + 1
    omega
  have hpE : ∀ s : Finset ℕ, evenPart (insert (2 * p) (s.image (2 * · + 1))) = {p} := fun s => by
    rw [evenPart_insert_two_mul, evenPart_image_odd]
    rfl
  have hpO : ∀ s : Finset ℕ, oddPart (insert (2 * p) (s.image (2 * · + 1))) = s := fun s => by
    rw [oddPart_insert_two_mul, oddPart_image_odd]
  have hssub : ({p} : Finset ℕ) ⊂ range 2 := by
    refine Finset.ssubset_iff_subset_ne.2
      ⟨singleton_subset_iff.2 (mem_range.2 hp), fun h => ?_⟩
    have := congrArg Finset.card h
    simp at this
  have hnot : ∀ s : Finset ℕ, 2 * p ∉ s.image (2 * · + 1) := fun s h => by
    obtain ⟨a, -, ha⟩ := mem_image.1 h
    omega
  have hl : ∀ s : Finset ℕ, s.Nonempty →
      (J.lineChart (2 * p)).label (s.image (2 * · + 1)) = S.label s := fun s hs => by
    rw [label_lineChart, if_neg (not_or.2 ⟨hnot s, (hs.image _).ne_empty⟩)]
    change (joinSphere 1 (⟨1, y⟩ : Σ i, L i) o S).label _ = _
    rw [label_joinSphere_one, hpE, hpO, if_neg, if_neg hs.ne_empty]
    rw [not_or, not_not]
    exact ⟨insert_ne_empty _ _, hssub⟩
  refine eq_map hmono.injective.injOn (fun s hs => hl s (nonempty_of_mem_faces hs))
    (fun t ht => ?_) fun s hs => ?_
  · rw [mem_faces, label_lineChart] at ht
    split_ifs at ht with h
    · simp at ht
    rw [not_or] at h
    change ((joinSphere 1 (⟨1, y⟩ : Σ i, L i) o S).label _).isSome = true at ht
    rw [label_joinSphere_one] at ht
    split_ifs at ht with h1 h2
    · simp at ht
    all_goals rw [not_or, not_not] at h1
    all_goals have hev : evenPart t = ∅ := card_eq_zero.1 (by
      have h3 := card_lt_card h1.2
      rw [evenPart_insert_two_mul, card_range,
        card_insert_of_notMem (fun h' => h.1 (mem_evenPart.1 h'))] at h3
      simp only [Fin.isValue, Fin.val_one] at h3
      omega)
    · rw [oddPart_insert_two_mul] at h2
      exact absurd ((image_oddPart_of_evenPart hev).symm.trans (by rw [h2, image_empty])) h.2
    · rw [oddPart_insert_two_mul] at ht
      exact ⟨oddPart t, ht, image_oddPart_of_evenPart hev⟩
  · obtain ⟨z, hz, hc⟩ := id hs
    replace hz : S.label s = some z := hz
    have hne := nonempty_of_mem_faces (mem_faces.2 (by rw [hz]; rfl) : s ∈ S.faces)
    have htop : (J.lineChart (2 * p)).IsTop (s.image (2 * · + 1)) :=
      ⟨z, (hl s hne).trans hz, by rwa [card_image_of_injective _ hmono.injective]⟩
    have h1 : J.label (insert (2 * p) (s.image (2 * · + 1))) = some z := by
      have := (hl s hne).trans hz
      rw [label_lineChart, if_neg (not_or.2 ⟨hnot s, (hne.image _).ne_empty⟩)] at this
      exact this
    rw [orient_lineChart J htop, relabelSign_of_strictMono hmono, mul_one,
      orient_reverse (isTop_reverse.1 hs)]
    have h2 : J.orient (insert (2 * p) (s.image (2 * · + 1))) =
        o * (-1) ^ ((range 2 \ {p}).sum id) * -S.orient s *
          shuffleSign (s.image (2 * · + 1)) {2 * p} := by
      simp only [J, joinSphere, topOrient]
      rw [if_pos ⟨z, h1, by
        rw [card_insert_of_notMem (hnot s), card_image_of_injective _ hmono.injective]
        omega⟩, hpE, hpO, if_neg hne.ne_empty, image_singleton]
      rfl
    have h3 : J.orient {2 * p} = o * (-1) ^ ((range 2 \ {p}).sum id) := by
      simp only [J, joinSphere, topOrient]
      rw [if_pos ⟨_, label_joinSphere_pole y o S hp, by simp⟩,
        show evenPart ({2 * p} : Finset ℕ) = {p} by ext m; simp [mem_evenPart],
        show oddPart ({2 * p} : Finset ℕ) = ∅ by ext m; simp [mem_oddPart]; omega]
      simp [shuffleSign]
    rw [h2, h3]
    rcases Int.units_eq_one_or o with rfl | rfl <;>
      rcases Int.units_eq_one_or (shuffleSign (s.image (2 * · + 1)) {2 * p}) with h | h <;>
        rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ ((range 2 \ {p}).sum id)) with h' | h' <;>
          rw [h, h'] <;> simp

/-- The chart at the apex of the model of an end over a point of a line is that at the point. -/
theorem lineChart_endCone (M : StratifiedComplex L 1) {v : ℕ} (κ : ℤˣ) {z : L 1}
    (hv : M.label {v} = some ⟨1, z⟩) :
    (M.endCone v κ).lineChart 0 = (M.lineChart v).map (· + 1) := by
  have hmono : StrictMono fun a : ℕ => a + 1 := fun a b h => Nat.succ_lt_succ h
  have hsub : ∀ s : Finset ℕ, ((insert 0 (s.image (· + 1))).erase 0).image (· - 1) = s := by
    intro s
    rw [erase_insert (by simp), image_image]
    exact (image_congr fun a _ => Nat.add_sub_cancel a 1).trans image_id
  have h0 : ∀ s : Finset ℕ, 0 ∉ s.image (· + 1) := fun s h => by simp at h
  have hl : ∀ s ∈ (M.lineChart v).faces,
      ((M.endCone v κ).lineChart 0).label (s.image (· + 1)) = (M.lineChart v).label s := by
    intro s hs
    rw [mem_faces, label_lineChart] at hs
    split_ifs at hs with h
    · simp at hs
    rw [label_lineChart, label_lineChart, if_neg h,
      if_neg (not_or.2 ⟨h0 s, ((nonempty_iff_ne_empty.2 (not_or.1 h).2).image _).ne_empty⟩)]
    change (if insert 0 (s.image (· + 1)) = ∅ ∨
        v ∈ ((insert 0 (s.image (· + 1))).erase 0).image (· - 1) then none
      else M.label (insert v (((insert 0 (s.image (· + 1))).erase 0).image (· - 1)))) = _
    rw [hsub, if_neg (not_or.2 ⟨insert_ne_empty _ _, (not_or.1 h).1⟩)]
  refine eq_map hmono.injective.injOn hl (fun t ht => ?_) fun s hs => ?_
  · rw [mem_faces, label_lineChart] at ht
    split_ifs at ht with h
    · simp at ht
    rw [not_or] at h
    have ht' : ((if insert 0 t = ∅ ∨ v ∈ ((insert 0 t).erase 0).image (· - 1) then none
        else M.label (insert v (((insert 0 t).erase 0).image (· - 1))))).isSome := ht
    rw [erase_insert h.1] at ht'
    split_ifs at ht' with h'
    · simp at ht'
    rw [not_or] at h'
    refine ⟨t.image (· - 1), ?_, ?_⟩
    · rw [mem_faces, label_lineChart,
        if_neg (not_or.2 ⟨h'.2, ((nonempty_iff_ne_empty.2 h.2).image _).ne_empty⟩)]
      exact ht'
    · rw [image_image]
      exact (image_congr fun a ha => Nat.succ_pred_eq_of_ne_zero
        fun h0 : a = 0 => h.1 (h0 ▸ ha)).trans image_id
  · have hsf := hs.mem_faces
    obtain ⟨y, hy, hc⟩ := id hs
    have htop : ((M.endCone v κ).lineChart 0).IsTop (s.image (· + 1)) :=
      ⟨y, (hl s hsf).trans hy, by rwa [card_image_of_injective _ hmono.injective]⟩
    have hy' : M.label (insert v s) = some y ∧ v ∉ s := by
      rw [label_lineChart] at hy
      split_ifs at hy with h
      exact ⟨hy, (not_or.1 h).1⟩
    rw [orient_lineChart _ htop, orient_lineChart _ hs, relabelSign_of_strictMono hmono, mul_one]
    have hins : (M.endCone v κ).label (insert 0 (s.image (· + 1))) = some y := by
      have := (hl s hsf).trans hy
      rw [label_lineChart, if_neg (not_or.2 ⟨h0 s,
        ((nonempty_of_mem_faces hsf).image _).ne_empty⟩)] at this
      exact this
    have h2 : (M.endCone v κ).orient (insert 0 (s.image (· + 1))) =
        κ * M.orient (insert v s) * shuffleSign s {v} * (-1) ^ s.card := by
      simp only [endCone, topOrient]
      rw [if_pos ⟨y, hins, by
        rw [card_insert_of_notMem (h0 s), card_image_of_injective _ hmono.injective]; omega⟩,
        hsub, erase_insert (h0 s), card_image_of_injective _ hmono.injective]
    have hz0 : (M.endCone v κ).label {0} = some ⟨1, z⟩ := by
      change (if ({0} : Finset ℕ) = ∅ ∨ v ∈ (({0} : Finset ℕ).erase 0).image (· - 1) then none
        else M.label (insert v ((({0} : Finset ℕ).erase 0).image (· - 1)))) = _
      simp [hv]
    have h3 : (M.endCone v κ).orient {0} = κ * M.orient {v} := by
      simp only [endCone, topOrient]
      rw [if_pos ⟨_, hz0, by simp⟩]
      simp [shuffleSign]
    have h4 : shuffleSign (s.image (· + 1)) {0} = (-1) ^ s.card := by
      rw [shuffleSign_singleton_right, filter_true_of_mem fun a ha =>
        Nat.pos_of_ne_zero fun h => h0 s (h ▸ ha), card_image_of_injective _ hmono.injective]
    rw [h2, h3, h4]
    rcases Int.units_eq_one_or κ with rfl | rfl <;>
      rcases neg_one_pow_eq_or ℤˣ s.card with h | h <;> simp [h]

end Charts

section Modelled

variable {k : Type u} [Field k]

/-- A point of a line of a surface modelled on the theory has the circle of its label as
chart. -/
theorem equivalent_lineChart_of_isModelledAt {J : StratifiedComplex (trivialRTLabel k) 1} {v : ℕ}
    (h : IsModelledAt (trivialRTLabelAdjacency k) J v) {x : LineMultimodule k}
    (hx : J.label {v} = some ⟨1, x⟩) :
    Equivalent (J.lineChart v) (LineMultimodule.lineSphere (P := PointLabel k) x) := by
  obtain ⟨σ, o, hσ, -, hcase⟩ := h
  obtain rfl : σ = ⟨1, x⟩ := Option.some_inj.1 (hσ.symm.trans hx)
  rcases hcase with ⟨h1, -⟩ | ⟨i, y, ε, S, hxy, hS, ho, hε, -, he⟩
  · exact absurd h1 (by simp [Fin.ext_iff])
  obtain rfl : i = 1 := Fin.ext (by
    have := congrArg (fun σ : Σ i, trivialRTLabel k i => (σ.1 : ℕ)) hxy
    simpa using this.symm)
  obtain rfl : x = y := eq_of_heq (Sigma.ext_iff.1 hxy).2
  obtain rfl := hε (by simp)
  rw [mul_one] at ho
  obtain rfl := ho rfl
  have hS' : Equivalent S.reverse (LineMultimodule.lineSphere (P := PointLabel k) x) := by
    obtain ⟨e⟩ : Equivalent S (LineMultimodule.lineSphere (P := PointLabel k) x).reverse :=
      class_mk_eq_mk_iff.1 (hS.trans (by
        simp only [trivialRTLabelAdjacency, trivialRTAdjacency, if_pos]))
    rw [← reverse_reverse_eq (LineMultimodule.lineSphere (P := PointLabel k) x)]
    exact ⟨e.reverse⟩
  have he' : Equivalent (J.link v)
      ((if J.orient {v} = 1 then S.reverse else S).map (2 * · + 1)) := by
    rw [← joinSphere_self (⟨1, x⟩ : Σ i, trivialRTLabel k i)]
    exact he
  obtain ⟨e'⟩ := he'
  obtain ⟨a, -⟩ := exists_iso_map (if J.orient {v} = 1 then S.reverse else S)
    (f := (2 * · + 1)) (fun a _ b _ h => by simpa using h)
  refine equivalence_equivalent.trans ?_ hS'
  unfold StratifiedComplex.lineChart
  by_cases h : J.orient {v} = 1
  · rw [if_pos h] at e' a ⊢
    exact ⟨e'.trans a.symm⟩
  · rw [if_neg h] at e' a ⊢
    exact ⟨(e'.trans a.symm).reverse⟩

/-- The link of a point of a complex modelled on the theory is the sphere of its label. -/
theorem equivalent_link_linkModel {K : StratifiedComplex (trivialRTLabel k) 0} {v : ℕ}
    (h : IsModelledAt (trivialRTLabelAdjacency k) K v) {x : PointLabel k}
    (hx : K.label {v} = some ⟨0, x⟩) :
    Equivalent (K.link v) (x.linkModel (K.orient {v})) := by
  obtain ⟨σ, o, hσ, -, hcase⟩ := h
  obtain rfl : σ = ⟨0, x⟩ := Option.some_inj.1 (hσ.symm.trans hx)
  rcases hcase with ⟨h1, -⟩ | ⟨i, y, ε, S, hxy, hS, ho, -, ho1, he⟩
  · exact absurd h1 (by simp [Fin.ext_iff])
  obtain rfl : i = 0 := Fin.ext (by
    have := congrArg (fun σ : Σ i, trivialRTLabel k i => (σ.1 : ℕ)) hxy
    simpa using this.symm)
  obtain rfl : x = y := eq_of_heq (Sigma.ext_iff.1 hxy).2
  obtain rfl := ho1 rfl
  rw [one_mul] at ho
  obtain rfl := ho rfl
  have he' : Equivalent (K.link v)
      ((if (1 : ℤˣ) = 1 then S.reverse else S).map (2 * · + 1)) := by
    rw [← joinSphere_self (⟨0, x⟩ : Σ i, trivialRTLabel k i)]
    exact he
  rw [if_pos rfl] at he'
  obtain ⟨e'⟩ := he'
  obtain ⟨a, -⟩ := exists_iso_map S.reverse (f := (2 * · + 1)) (fun a _ b _ h => by simpa using h)
  refine equivalence_equivalent.trans ⟨e'.trans a.symm⟩ ?_
  unfold PointLabel.linkModel
  by_cases hε : K.orient {v} = 1
  · rw [if_pos hε]
    obtain ⟨f⟩ := class_mk_eq_mk_iff.1 (hS.trans (if_pos hε))
    exact ⟨f.reverse⟩
  · rw [if_neg hε]
    obtain ⟨f⟩ := class_mk_eq_mk_iff.1 (hS.trans (if_neg hε))
    rw [← reverse_reverse_eq (x.sphere.mapLabel higherLabel)]
    exact ⟨f.reverse⟩

/-- The link of a vertex inside a line is the suspension of a complex that is the reversed circle of
its label. -/
theorem exists_link_suspension {K : StratifiedComplex (trivialRTLabel k) 0} {v : ℕ}
    (h : IsModelledAt (trivialRTLabelAdjacency k) K v) {x : LineMultimodule k}
    (hx : K.label {v} = some ⟨1, x⟩) :
    ∃ (o : ℤˣ) (S : StratifiedComplex (trivialRTLabel k) 2),
      Equivalent S.reverse (LineMultimodule.lineSphere (P := PointLabel k) x) ∧
      Equivalent (K.link v) (joinSphere 1 (⟨1, x⟩ : Σ i, trivialRTLabel k i) o S) := by
  obtain ⟨σ, o, hσ, -, hcase⟩ := h
  obtain rfl : σ = ⟨1, x⟩ := Option.some_inj.1 (hσ.symm.trans hx)
  rcases hcase with ⟨h1, -⟩ | ⟨i, y, ε, S, hxy, hS, -, hε, -, he⟩
  · exact absurd h1 (by simp [Fin.ext_iff])
  obtain rfl : i = 1 := Fin.ext (by
    have := congrArg (fun σ : Σ i, trivialRTLabel k i => (σ.1 : ℕ)) hxy
    simpa using this.symm)
  obtain rfl : x = y := eq_of_heq (Sigma.ext_iff.1 hxy).2
  obtain rfl := hε (by simp)
  obtain ⟨e⟩ : Equivalent S (LineMultimodule.lineSphere (P := PointLabel k) x).reverse :=
    class_mk_eq_mk_iff.1 (hS.trans (by
        simp only [trivialRTLabelAdjacency, trivialRTAdjacency, if_pos]))
  refine ⟨o, S, ?_, he⟩
  rw [← reverse_reverse_eq (LineMultimodule.lineSphere (P := PointLabel k) x)]
  exact ⟨e.reverse⟩

/-- The link of a point is modelled on the theory at each of its vertices. -/
theorem PointLabel.isModelledAt_linkModel (x : PointLabel k) (ε : ℤˣ) {v : ℕ}
    (hv : v ∈ (x.linkModel ε).vertices) :
    IsModelledAt (trivialRTLabelAdjacency k) (x.linkModel ε) v := by
  have h := x.isDefectSphere.mapLabel higherLabel (mapLabel_higherLabel_adjacency k)
  unfold PointLabel.linkModel at hv ⊢
  split_ifs at hv ⊢ with hε
  · exact h.reverse.1 v hv
  · exact h.1 v hv

end Modelled

end DefectTQFT
