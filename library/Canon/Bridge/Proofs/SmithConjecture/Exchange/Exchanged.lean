/-
The pattern of a splice.
-/
import Canon.Bridge.Proofs.SmithConjecture.Exchange.SpliceNoncrossing
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.RimPotential

/-!
# The exchanged pattern

The selected ends of a splice, numbered on each edge by their places, are the points of a
pattern whose arcs join the two ends of each path; the paths do not cross, so neither do the arcs.

## Main definitions

* `SmithConjecture.Exchange.endCode`: the numbering of the ends.
* `SmithConjecture.Exchange.Splice.exchanged`: the pattern, with its places
  `SmithConjecture.Exchange.exchangedPlace`.

## Main results

* `SmithConjecture.Exchange.Splice.exchanged_partner`: the arcs are the paths.
* `SmithConjecture.Exchange.Splice.isPlacing_exchanged`: the places fit.
-/

open Finset

noncomputable section

namespace SmithConjecture.Exchange

open Canon Canon.TetraComplex SmithConjecture.Engine

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {P Q : K.Pattern}
  {t s : Finset V × ℤ → ℝ} {γ : Finset (ArcPair V)} {a b : Finset V × ℤ → ZMod 2} {F : Finset V}
  {u w : End V} {q : Finset V × ℤ}

/-- The selected ends on an edge. -/
def endsAt (P : K.Pattern) (a : Finset V × ℤ → ZMod 2) (Q : K.Pattern)
    (b : Finset V × ℤ → ZMod 2) (e : Finset V) : Finset (End V) :=
  {u ∈ endsOf P a Q b | endEdge u = e}

/-- The name of an end: its edge and the number of the selected ends below it. -/
def endCode (P : K.Pattern) (a : Finset V × ℤ → ZMod 2) (Q : K.Pattern)
    (b : Finset V × ℤ → ZMod 2) (t s : Finset V × ℤ → ℝ) (u : End V) : Finset V × ℤ :=
  (endEdge u, (rankBelow (endsAt P a Q b (endEdge u)) (endPlace t s) (endPlace t s u) : ℤ))

open Classical in
/-- The end with a name. -/
def endOfCode (P : K.Pattern) (a : Finset V × ℤ → ZMod 2) (Q : K.Pattern)
    (b : Finset V × ℤ → ZMod 2) (t s : Finset V × ℤ → ℝ) (q : Finset V × ℤ) : End V :=
  if h : ∃ u ∈ endsOf P a Q b, endCode P a Q b t s u = q then h.choose else .inl q

/-- The places of the exchanged pattern. -/
def exchangedPlace (P : K.Pattern) (a : Finset V × ℤ → ZMod 2) (Q : K.Pattern)
    (b : Finset V × ℤ → ZMod 2) (t s : Finset V × ℤ → ℝ) (q : Finset V × ℤ) : ℝ :=
  endPlace t s (endOfCode P a Q b t s q)

/-- The edge and place of a selected end. -/
theorem Setting.end_spec (h : Setting P t Q s) (hu : u ∈ endsOf P a Q b) :
    endEdge u ∈ K.edges ∧ (endEdge u).card = 2 ∧ endPlace t s u ∈ Set.Ioo (0 : ℝ) 1 := by
  rcases u with x | x
  · have hx := (Finset.mem_filter.1 (Finset.inl_mem_disjSum.1 hu)).1
    exact ⟨P.mem_edges x hx, P.card_fst hx, h.left_placing.pos x hx, h.left_placing.lt_one x hx⟩
  · have hx := (Finset.mem_filter.1 (Finset.inr_mem_disjSum.1 hu)).1
    exact ⟨Q.mem_edges x hx, Q.card_fst hx, h.right_placing.pos x hx, h.right_placing.lt_one x hx⟩

/-- Different selected ends are at different places. -/
theorem Setting.end_ext (h : Setting P t Q s) (hu : u ∈ endsOf P a Q b) (hw : w ∈ endsOf P a Q b)
    (he : endEdge u = endEdge w) (hp : endPlace t s u = endPlace t s w) : u = w := by
  rcases u with x | x <;> rcases w with y | y
  · exact congrArg Sum.inl (h.left_placing.eq_of_eq (Finset.mem_filter.1
      (Finset.inl_mem_disjSum.1 hu)).1 (Finset.mem_filter.1 (Finset.inl_mem_disjSum.1 hw)).1 he hp)
  · exact absurd hp (h.noCommon x (Finset.mem_filter.1 (Finset.inl_mem_disjSum.1 hu)).1 y
      (Finset.mem_filter.1 (Finset.inr_mem_disjSum.1 hw)).1 he)
  · exact absurd hp.symm (h.noCommon y (Finset.mem_filter.1 (Finset.inl_mem_disjSum.1 hw)).1 x
      (Finset.mem_filter.1 (Finset.inr_mem_disjSum.1 hu)).1 he.symm)
  · exact congrArg Sum.inr (h.right_placing.eq_of_eq (Finset.mem_filter.1
      (Finset.inr_mem_disjSum.1 hu)).1 (Finset.mem_filter.1 (Finset.inr_mem_disjSum.1 hw)).1 he hp)

/-- On an edge the numbers are in the order of the places. -/
theorem endCode_lt_iff (hu : u ∈ endsOf P a Q b) (he : endEdge u = endEdge w) :
    (endCode P a Q b t s u).2 < (endCode P a Q b t s w).2 ↔
      endPlace t s u < endPlace t s w := by
  rw [lt_iff_rankBelow_lt (N := endsAt P a Q b (endEdge u)) (Finset.mem_filter.2 ⟨hu, rfl⟩),
    endCode, endCode, he]
  exact Nat.cast_lt

/-- Different ends have different names. -/
theorem Setting.endCode_inj (h : Setting P t Q s) (hu : u ∈ endsOf P a Q b)
    (hw : w ∈ endsOf P a Q b) (he : endCode P a Q b t s u = endCode P a Q b t s w) : u = w := by
  have h₁ : endEdge u = endEdge w := congrArg Prod.fst he
  refine h.end_ext hu hw h₁ (le_antisymm (not_lt.1 fun hlt => ?_) (not_lt.1 fun hlt => ?_))
  · have := (endCode_lt_iff (t := t) (s := s) hw h₁.symm).2 hlt
    rw [he] at this
    exact this.false
  · have := (endCode_lt_iff (t := t) (s := s) hu h₁).2 hlt
    rw [he] at this
    exact this.false

/-- The end with the name of an end is that end. -/
theorem Setting.endOfCode_endCode (h : Setting P t Q s) (hu : u ∈ endsOf P a Q b) :
    endOfCode P a Q b t s (endCode P a Q b t s u) = u := by
  have hex : ∃ w ∈ endsOf P a Q b, endCode P a Q b t s w = endCode P a Q b t s u := ⟨u, hu, rfl⟩
  rw [endOfCode, dif_pos hex]
  exact h.endCode_inj hex.choose_spec.1 hu hex.choose_spec.2

/-- The end of a name lies on its edge. -/
theorem endOfCode_spec (hq : q ∈ (endsOf P a Q b).image (endCode P a Q b t s)) :
    endOfCode P a Q b t s q ∈ endsOf P a Q b ∧ endCode P a Q b t s (endOfCode P a Q b t s q) = q ∧
      endEdge (endOfCode P a Q b t s q) = q.1 := by
  obtain ⟨u, hu, e⟩ := Finset.mem_image.1 hq
  have hex : ∃ w ∈ endsOf P a Q b, endCode P a Q b t s w = q := ⟨u, hu, e⟩
  rw [endOfCode, dif_pos hex]
  exact ⟨hex.choose_spec.1, hex.choose_spec.2, congrArg Prod.fst hex.choose_spec.2⟩

/-- The two ends of a path and those of another do not interleave. -/
theorem Splice.not_interleave (h : Splice P t Q s γ a b) (hF : F ∈ K.triangles)
    (hu : u ∈ endsOf P a Q b) (huF : endEdge u ⊆ F) (hw : w ∈ endsOf P a Q b)
    (hwF : endEdge w ⊆ F) (hne : w ≠ u) (hne' : w ≠ h.farEnd hF u) :
    TetraComplex.before F (endCode P a Q b t s u) (endCode P a Q b t s w) +
        TetraComplex.before F (endCode P a Q b t s (h.farEnd hF u)) (endCode P a Q b t s w) +
      TetraComplex.before F (endCode P a Q b t s u) (endCode P a Q b t s (h.farEnd hF w)) +
        TetraComplex.before F (endCode P a Q b t s (h.farEnd hF u))
          (endCode P a Q b t s (h.farEnd hF w)) = 0 := by
  classical
  have hset := h.setting
  obtain ⟨φ, hφ, hconst⟩ := h.exists_potential hF hu huF
  obtain ⟨⟨hu', hu'F⟩, -, huu⟩ := h.farEnd_spec hF hu huF
  obtain ⟨⟨hw', hw'F⟩, -, hww⟩ := h.farEnd_spec hF hw hwF
  set u' := h.farEnd hF u
  set w' := h.farEnd hF w
  have n₁ : w' ≠ u := fun e => hne' (by rw [← hww, e])
  have n₂ : w' ≠ u' := fun e => hne (by rw [← hww, e, huu])
  have hF3 := card_of_mem_triangles hF
  -- the values at the corners
  let v : V → ZMod 2 := fun p => φ (Pi.single p 1)
  have hstep : ∀ p ∈ F, ∀ r ∈ F, p < r → v r = v p +
      ((if endEdge u = {p, r} then 1 else 0) + if endEdge u' = {p, r} then 1 else 0) := by
    intro p hp r hr hpr
    have e := hφ p r hpr (by simp [Finset.insert_subset_iff, hp, hr]) 1 ⟨zero_le_one, le_rfl⟩
      fun x hx _ => (hset.end_spec (a := a) (b := b) (show x ∈ endsOf P a Q b by
        rcases hx with rfl | rfl <;> assumption)).2.2.2.ne
    have hloc : location ({p, r} : Finset V) 1 = Pi.single r 1 := funext fun x => by
      rw [location_eq_combine hpr]
      ring
    simp only [hloc, (hset.end_spec hu).2.2.2, (hset.end_spec hu').2.2.2, and_true] at e
    exact e
  have side : ∀ x ∈ endsOf P a Q b, endEdge x ⊆ F → x ≠ u → x ≠ u' →
      TetraComplex.before F (endCode P a Q b t s u) (endCode P a Q b t s x) +
        TetraComplex.before F (endCode P a Q b t s u') (endCode P a Q b t s x) =
      φ (location (endEdge x) (endPlace t s x)) + v (F.min' (Finset.card_pos.1 (by omega))) := by
    intro x hx hxF hxu hxu'
    refine before_add_before_eq hF3 huF (hset.end_spec hu).2.1 hu'F (hset.end_spec hu').2.1
      hxF (hset.end_spec hx).2.1 (fun e => hxu (hset.endCode_inj hx hu e))
      (fun e => hxu' (hset.endCode_inj hx hu' e)) v _ hstep fun p hp r hr hpr hxe => ?_
    have e := hφ p r hpr (by simp [Finset.insert_subset_iff, hp, hr]) (endPlace t s x)
      (Set.Ioo_subset_Icc_self (hset.end_spec hx).2.2) fun y hy hye hyp => by
        rcases hy with rfl | rfl
        exacts [hxu (hset.end_ext hx hu (hxe.trans hye.symm) hyp.symm),
          hxu' (hset.end_ext hx hu' (hxe.trans hye.symm) hyp.symm)]
    rw [show endEdge x = {p, r} from hxe, e]
    refine congrArg (v p + ·) (congrArg₂ (· + ·) ?_ ?_)
    · refine if_congr ⟨fun h' => ?_, fun h' => ?_⟩ rfl rfl
      · exact ⟨h'.1.trans hxe.symm, (endCode_lt_iff hu (h'.1.trans hxe.symm)).2 h'.2⟩
      · exact ⟨h'.1.trans hxe, (endCode_lt_iff hu h'.1).1 h'.2⟩
    · refine if_congr ⟨fun h' => ?_, fun h' => ?_⟩ rfl rfl
      · exact ⟨h'.1.trans hxe.symm, (endCode_lt_iff hu' (h'.1.trans hxe.symm)).2 h'.2⟩
      · exact ⟨h'.1.trans hxe, (endCode_lt_iff hu' h'.1).1 h'.2⟩
  rw [add_assoc, side w hw hwF hne hne', side w' hw' hw'F n₁ n₂, hconst w hw hwF hne hne']
  exact CharTwo.add_self_eq_zero _

open Classical in
/-- **The exchanged pattern**: the selected ends, joined along the paths. -/
def Splice.exchanged (h : Splice P t Q s γ a b) : K.Pattern where
  pts := (endsOf P a Q b).image (endCode P a Q b t s)
  partner F q := if hF : F ∈ K.triangles then
    endCode P a Q b t s (h.farEnd hF (endOfCode P a Q b t s q)) else q
  mem_edges q hq := by
    obtain ⟨hu, -, he⟩ := endOfCode_spec hq
    exact he ▸ (h.setting.end_spec hu).1
  partner_mem F hF q hq hqF := by
    obtain ⟨hu, -, he⟩ := endOfCode_spec hq
    rw [dif_pos hF]
    exact Finset.mem_image_of_mem _ (h.farEnd_spec hF hu (he ▸ hqF)).1.1
  partner_subset F hF q hq hqF := by
    obtain ⟨hu, -, he⟩ := endOfCode_spec hq
    rw [dif_pos hF]
    exact (h.farEnd_spec hF hu (he ▸ hqF)).1.2
  partner_partner F hF q hq hqF := by
    obtain ⟨hu, hc, he⟩ := endOfCode_spec hq
    obtain ⟨⟨hu', -⟩, -, hback⟩ := h.farEnd_spec hF hu (he ▸ hqF)
    rw [dif_pos hF, dif_pos hF, h.setting.endOfCode_endCode hu', hback, hc]
  partner_ne F hF q hq hqF e := by
    obtain ⟨hu, hc, he⟩ := endOfCode_spec hq
    obtain ⟨⟨hu', -⟩, hne, -⟩ := h.farEnd_spec hF hu (he ▸ hqF)
    rw [dif_pos hF] at e
    exact hne (h.setting.endCode_inj hu' hu (e.trans hc.symm))
  noncrossing F hF q hq hqF r hr hrF hne hne' := by
    obtain ⟨hu, hc, he⟩ := endOfCode_spec hq
    obtain ⟨hw, hd, hf⟩ := endOfCode_spec hr
    simp only [dif_pos hF] at hne' ⊢
    have key := h.not_interleave hF hu (he ▸ hqF) hw (hf ▸ hrF)
      (fun e => hne (by rw [← hc, ← hd, e])) (fun e => hne' (by rw [← e, hd]))
    rwa [hc, hd] at key

/-- The incidences of the exchanged pattern are those of the selected ends. -/
theorem Splice.isIncidence_exchanged (h : Splice P t Q s γ a b) :
    h.exchanged.IsIncidence F q ↔ F ∈ K.triangles ∧
      ∃ u ∈ endsOf P a Q b, endCode P a Q b t s u = q ∧ endEdge u ⊆ F := by
  constructor
  · rintro ⟨hF, hq, hqF⟩
    obtain ⟨hu, hc, he⟩ := endOfCode_spec hq
    exact ⟨hF, _, hu, hc, he ▸ hqF⟩
  · rintro ⟨hF, u, hu, rfl, huF⟩
    exact ⟨hF, Finset.mem_image_of_mem _ hu, huF⟩

/-- The arcs of the exchanged pattern are the paths. -/
theorem Splice.exchanged_partner (h : Splice P t Q s γ a b) (hF : F ∈ K.triangles)
    (hu : u ∈ endsOf P a Q b) :
    h.exchanged.partner F (endCode P a Q b t s u) = endCode P a Q b t s (h.farEnd hF u) := by
  simp only [Splice.exchanged, dif_pos hF, h.setting.endOfCode_endCode hu]

/-- The place of a named end. -/
theorem Setting.exchangedPlace_endCode (h : Setting P t Q s) (hu : u ∈ endsOf P a Q b) :
    exchangedPlace P a Q b t s (endCode P a Q b t s u) = endPlace t s u := by
  rw [exchangedPlace, h.endOfCode_endCode hu]

/-- The places fit the exchanged pattern. -/
theorem Splice.isPlacing_exchanged (h : Splice P t Q s γ a b) :
    IsPlacing h.exchanged (exchangedPlace P a Q b t s) where
  pos q hq := (h.setting.end_spec (endOfCode_spec hq).1).2.2.1
  lt_one q hq := (h.setting.end_spec (endOfCode_spec hq).1).2.2.2
  strictMono q hq r hr he hlt := by
    obtain ⟨hu, hc, he₁⟩ := endOfCode_spec hq
    obtain ⟨hw, hd, he₂⟩ := endOfCode_spec hr
    refine (endCode_lt_iff hu (he₁.trans (he.trans he₂.symm))).1 ?_
    rwa [hc, hd]

/-- The weight of the exchanged pattern. -/
theorem Splice.weight_exchanged (h : Splice P t Q s γ a b) :
    h.exchanged.weight = (endsOf P a Q b).card :=
  Finset.card_image_of_injOn fun _ hu _ hw e => h.setting.endCode_inj hu hw e

end SmithConjecture.Exchange
