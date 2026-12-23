/-
The edges of the triangulation of an assembled network.
-/
import Canon.Lemmas.DefectTQFT.FRS.Triangulation.Joins
import Canon.Lemmas.DefectTQFT.FRS.Triangulation.Lines

/-!
# The edges of the triangulation of an assembled network

An inner edge of the triangulation consists of a coupon in its middle and of two arms, each of them
a ribbon or, at the pair of a bulk insertion, two ribbons and the coupon between them; an edge on
the boundary is one ribbon.

## Main definitions

* `DefectTQFT.FRS.Network.TEdge N`: the edges.
* `DefectTQFT.FRS.Network.edgePieces N e`: the pieces of the drawing inside the edge `e`.
* `DefectTQFT.FRS.Network.IsEdgeSystem N Φ b v γ σ`: curves along the edges.

## Main results

* `DefectTQFT.FRS.Network.IsAssembled.exists_isEdgeSystem`: curves along the edges.
* `DefectTQFT.FRS.Network.IsAssembled.ncard_lines`: the valences of the vertices.
-/

open CategoryTheory MonoidalCategory Set
open RibbonGraphB (level)

noncomputable section

universe w v u

namespace DefectTQFT.FRS.Network

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {N : Network X}
  {c c' : Fin N.graph.coupons} {β : Fin N.graph.ribbons × Bool} {r r' r'' : Fin N.graph.ribbons}

theorem IsBefore.left_unique (h : N.IsBefore r r'') (h' : N.IsBefore r' r'') : r = r' := by
  obtain ⟨q, p, -, h⟩ := h
  obtain ⟨q', p', -, h'⟩ := h'
  obtain rfl : q = q' := (legs_eq_of_mem (β := (r'', false)) (top := true) (top' := true)
    (by simp [h]) (by simp [h'])).1
  simpa using congrArg List.head? (h.symm.trans h')

theorem IsBefore.right_unique (h : N.IsBefore r r') (h' : N.IsBefore r r'') : r' = r'' := by
  obtain ⟨q, p, -, h⟩ := h
  obtain ⟨q', p', -, h'⟩ := h'
  obtain rfl : q = q' := (legs_eq_of_mem (β := (r, false)) (top := true) (top' := true)
    (by simp [h]) (by simp [h'])).1
  simpa using congrArg List.getLast? (h.symm.trans h')

/-- The indices of the pieces of the drawing: the inner points of the ribbons and the coupons. -/
abbrev Piece (N : Network X) : Type :=
  Fin N.graph.ribbons × ℝ ⊕ Fin N.graph.coupons

/-- The inner points of a ribbon. -/
def linePieces (N : Network X) (r : Fin N.graph.ribbons) : Set N.Piece :=
  {a | ∃ s ∈ Ioo (0 : ℝ) 1, a = .inl (r, s)}

/-- An inner point of a ribbon lies on one ribbon. -/
theorem eq_of_mem_linePieces {a : N.Piece} (h : a ∈ N.linePieces r) (h' : a ∈ N.linePieces r') :
    r = r' := by
  obtain ⟨s, -, rfl⟩ := h
  obtain ⟨s', -, h⟩ := h'
  exact (Prod.ext_iff.1 (Sum.inl_injective h)).1

theorem inr_notMem_linePieces (c : Fin N.graph.coupons) (r : Fin N.graph.ribbons) :
    .inr c ∉ N.linePieces r := by
  rintro ⟨s, -, h⟩
  cases h

/-- The pieces between an edge and the end of the triangulation's edge to which the ribbon `r`
leads, which may pass through a pair. -/
def armPieces (N : Network X) (r : Fin N.graph.ribbons) : Set N.Piece :=
  {a | a ∈ N.linePieces r ∨ (∃ r', N.IsBefore r' r ∧ a ∈ N.linePieces r') ∨
    ∃ q p, a = .inr q ∧ N.kind q = .pair p ∧ (r, false) ∈ N.graph.legs q true}

/-- The coupon is a vertex of the triangulation. -/
def IsCorner (N : Network X) (c : Fin N.graph.coupons) : Prop :=
  N.kind c ≠ .edge ∧ ∀ p, N.kind c ≠ .pair p

/-- The base `β` of a ribbon is where the edge of the triangulation ends to which the ribbon `r`
leads. -/
def IsArmBase (N : Network X) (r : Fin N.graph.ribbons) (β : Fin N.graph.ribbons × Bool) : Prop :=
  (β = (r, false) ∧ ∀ r', ¬ N.IsBefore r' r) ∨ ∃ r', N.IsBefore r' r ∧ β = (r', true)

/-- **The arms of an edge**: from an edge a curve runs along each of its ribbons to a vertex of the
triangulation. -/
theorem IsAssembled.exists_arm (hA : N.IsAssembled) {Z : Type*} [TopologicalSpace Z]
    {Φ : N.Piece → Z} (hΦ : ∀ r, N.IsLine r → ∀ c c', (r, false) ∈ N.graph.legs c true →
      (r, true) ∈ N.graph.legs c' false →
        ∃ γ σ, IsCourse Φ (.inr c) (N.linePieces r) (.inr c') γ σ)
    (hr : N.EndsAtEdge r) (hc : (r, true) ∈ N.graph.legs c false) :
    ∃ β v top, N.IsArmBase r β ∧ β ∈ N.graph.legs v top ∧ N.IsCorner v ∧
      ∃ γ σ, IsCourse Φ (.inr v) (N.armPieces r) (.inr c) γ σ := by
  obtain ⟨v, hv⟩ := hA.exists_root hr.isLine
  have hJ := hΦ r hr.isLine v c hv hc
  by_cases hp : ∃ p, N.kind v = .pair p
  · obtain ⟨p, hp⟩ := hp
    obtain ⟨a, b, -, hl, ha, -⟩ := hA.legs_pair hp
    obtain ⟨v', hv'⟩ := hA.exists_tip a
    have hk := ha.kind_eq hv'
    obtain rfl : r = b := by
      simp only [hl, List.mem_cons, Prod.mk.injEq, and_true, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · simpa using (hr.kind_eq hv').symm.trans hk
      · rfl
    have hb : N.IsBefore a r := ⟨v, p, hp, hl⟩
    have hne : a ≠ r := fun h => by simpa [hl, h] using N.graph.legs_nodup v true
    have he : N.armPieces r = insert (.inr v) (N.linePieces a ∪ N.linePieces r) := by
      ext x
      constructor
      · rintro (h | ⟨r', h', h⟩ | ⟨q, p', rfl, -, h⟩)
        · exact .inr (.inr h)
        · exact .inr (.inl (h'.left_unique hb ▸ h))
        · exact .inl (congrArg _ (legs_eq_of_mem h hv).1)
      · rintro (rfl | h | h)
        · exact .inr (.inr ⟨v, p, rfl, hp, hv⟩)
        · exact .inr (.inl ⟨a, hb, h⟩)
        · exact .inl h
    refine ⟨(a, true), v', false, .inr ⟨a, hb, rfl⟩, hv', ⟨by simp [hk], by simp [hk]⟩, ?_⟩
    obtain ⟨γ, σ, h⟩ := hΦ a ha.isLine v v' (by simp [hl]) hv'
    obtain ⟨γ', σ', h'⟩ := hJ
    obtain ⟨δ, τ, h, -⟩ := h.symm.exists_trans h' (disjoint_left.2 fun x h h' =>
      hne (eq_of_mem_linePieces h h')) (inr_notMem_linePieces v a) (inr_notMem_linePieces v r)
    exact ⟨δ, τ, he ▸ h⟩
  · have hb : ∀ r', ¬ N.IsBefore r' r := by
      rintro r' ⟨q, p, hq, hl⟩
      exact hp ⟨p, (legs_eq_of_mem (c := q) (top := true) (by simp [hl]) hv).1 ▸ hq⟩
    refine ⟨(r, false), v, true, .inl ⟨rfl, hb⟩, hv, ⟨fun h => ?_, fun p h => hp ⟨p, h⟩⟩, ?_⟩
    · obtain ⟨-, -, -, h⟩ := hA.legs_edge h
      simp [h] at hv
    · have he : N.armPieces r = N.linePieces r := by
        refine Subset.antisymm ?_ fun x => .inl
        rintro x (h | ⟨r', h', -⟩ | ⟨q, p, rfl, hq, h⟩)
        exacts [h, absurd h' (hb r'), absurd ⟨p, (legs_eq_of_mem h hv).1 ▸ hq⟩ hp]
      exact he ▸ hJ

/-- The first ribbon of a pair ends at a bulk field. -/
theorem IsAssembled.endsAtBulk_of_isBefore (hA : N.IsAssembled) (h : N.IsBefore r r') :
    ∃ p, N.EndsAtBulk p r := by
  obtain ⟨q, p, hq, hl⟩ := h
  obtain ⟨a, b, -, hl', ha, -⟩ := hA.legs_pair hq
  obtain rfl : r = a := by simpa using congrArg List.head? (hl.symm.trans hl')
  exact ⟨p, ha⟩

/-- A ribbon which ends at the place of a pair comes from it. -/
theorem IsAssembled.exists_isBefore (hA : N.IsAssembled) {p : X.Bulk} (h : N.EndsAtBulk p r) :
    ∃ r', N.IsBefore r r' ∧ N.EndsAtEdge r' := by
  have hne : ¬ N.EndsAtEdge r := fun h' => h'.not_endsAtBulk h
  have hne' : ¬ N.EndsAsModule r := fun h' => h'.not_endsAtBulk h
  obtain ⟨c, hc⟩ := hA.exists_root h.isLine
  match hk : N.kind c with
  | .edge =>
    obtain ⟨-, -, -, h⟩ := hA.legs_edge hk
    simp [h] at hc
  | .vertex =>
    obtain ⟨a, b, d, -, h, ha, hb, hd⟩ := hA.legs_vertex hk
    simp only [h, List.mem_cons, Prod.mk.injEq, and_true, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    exacts [absurd ha hne, absurd hb hne, absurd hd hne]
  | .pair p =>
    obtain ⟨a, b, -, h, -, hb⟩ := hA.legs_pair hk
    simp only [h, List.mem_cons, Prod.mk.injEq, and_true, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    exacts [⟨b, ⟨c, p, hk, h⟩, hb⟩, absurd hb hne]
  | .bulkField p =>
    obtain ⟨-, -, -, b, -, h, -, -, -, hb⟩ := hA.legs_bulkField hk
    simp only [h, List.mem_cons, Prod.mk.injEq, and_true, List.not_mem_nil, or_false] at hc
    exact absurd (hc ▸ hb) hne
  | .boundaryVertex y =>
    obtain ⟨-, a, m, -, h, -, ha, hm⟩ := hA.legs_boundaryVertex hk
    simp only [h, List.mem_cons, Prod.mk.injEq, and_true, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    exacts [absurd ha hne, absurd hm hne']
  | .boundaryField b =>
    obtain ⟨-, -, m, -, h, -, -, hm⟩ := hA.legs_boundaryField hk
    simp only [h, List.mem_cons, Prod.mk.injEq, and_true, List.not_mem_nil, or_false] at hc
    exact absurd (hc ▸ hm) hne'

theorem IsArmBase.unique {β' : Fin N.graph.ribbons × Bool} (h : N.IsArmBase r β)
    (h' : N.IsArmBase r β') : β = β' := by
  rcases h with ⟨rfl, h⟩ | ⟨a, h, rfl⟩ <;> rcases h' with ⟨rfl, h'⟩ | ⟨a', h', rfl⟩
  exacts [rfl, absurd h' (h a'), absurd h (h' a), by rw [h.left_unique h']]

theorem IsArmBase.eq (h : N.IsArmBase r β) (h' : N.IsArmBase r' β) : r = r' := by
  rcases h with ⟨rfl, h⟩ | ⟨a, h, rfl⟩ <;> rcases h' with ⟨e, h'⟩ | ⟨a', h', e⟩ <;>
    simp only [Prod.mk.injEq, and_true, Bool.false_eq_true, reduceCtorEq, and_false] at e
  exacts [e, h.right_unique (e ▸ h')]

/-- The edges of the triangulation: the edge coupons and the ribbons of the boundary modules. -/
abbrev TEdge (N : Network X) : Type :=
  {c // N.kind c = .edge} ⊕ {r // N.EndsAsModule r}

/-- The pieces inside an edge of the triangulation. -/
def edgePieces (N : Network X) : N.TEdge → Set N.Piece
  | .inl c => {a | a = .inr c.1 ∨ ∃ r, (r, true) ∈ N.graph.legs c.1 false ∧ a ∈ N.armPieces r}
  | .inr r => N.linePieces r

/-- The end `i` of the edge `e` of the triangulation is the base `β` of a ribbon. -/
def IsEnd (N : Network X) (e : N.TEdge) (i : Bool) (β : Fin N.graph.ribbons × Bool) : Prop :=
  match e with
  | .inl c => ∃ r, (N.graph.legs c.1 false)[i.toNat]? = some (r, true) ∧ N.IsArmBase r β
  | .inr r => β = (r.1, i)

theorem IsEnd.unique {e : N.TEdge} {i : Bool} {β' : Fin N.graph.ribbons × Bool}
    (h : N.IsEnd e i β) (h' : N.IsEnd e i β') : β = β' := by
  match e with
  | .inl c =>
    obtain ⟨r, hr, h⟩ := h
    obtain ⟨r', hr', h'⟩ := h'
    obtain rfl : r = r' := by simpa using hr.symm.trans hr'
    exact h.unique h'
  | .inr r => exact h.trans h'.symm

/-- An arm of an edge does not end at a module ribbon. -/
theorem IsAssembled.not_isArmBase (hA : N.IsAssembled) (hr : N.EndsAtEdge r)
    (hr' : N.EndsAsModule r') {i : Bool} : ¬ N.IsArmBase r (r', i) := by
  rintro (⟨h, -⟩ | ⟨a, h, h'⟩)
  · obtain rfl : r' = r := (Prod.ext_iff.1 h).1
    exact hr'.not_endsAtEdge hr
  · obtain rfl : r' = a := (Prod.ext_iff.1 h').1
    obtain ⟨p, h⟩ := hA.endsAtBulk_of_isBefore h
    exact hr'.not_endsAtBulk h

/-- **The ends of the edges** of the triangulation are at different bases of ribbons. -/
theorem IsAssembled.eq_of_isEnd (hA : N.IsAssembled) {e e' : N.TEdge} {i i' : Bool}
    (h : N.IsEnd e i β) (h' : N.IsEnd e' i' β) : e = e' ∧ i = i' := by
  match e, e' with
  | .inl c, .inl c' =>
    obtain ⟨r, hr, h⟩ := h
    obtain ⟨r', hr', h'⟩ := h'
    obtain rfl := h.eq h'
    have hi := eq_of_getElem? hr hr'
    obtain rfl : c = c' :=
      Subtype.ext (legs_eq_of_mem (List.mem_of_getElem? hr) (List.mem_of_getElem? hr')).1
    exact ⟨rfl, by cases i <;> cases i' <;> simp_all⟩
  | .inl c, .inr r' =>
    obtain ⟨r, hr, h⟩ := h
    obtain rfl : β = (r'.1, i') := h'
    exact absurd h (hA.not_isArmBase ⟨c.1, c.2, List.mem_of_getElem? hr⟩ r'.2)
  | .inr r', .inl c =>
    obtain ⟨r, hr, h'⟩ := h'
    obtain rfl : β = (r'.1, i) := h
    exact absurd h' (hA.not_isArmBase ⟨c.1, c.2, List.mem_of_getElem? hr⟩ r'.2)
  | .inr r, .inr r' =>
    have h : (r.1, i) = (r'.1, i') := Eq.trans (Eq.symm h) h'
    rw [Prod.ext_iff] at h
    exact ⟨congrArg _ (Subtype.ext h.1), h.2⟩

/-- The place at which a ribbon ends at an edge. -/
theorem IsAssembled.exists_index (hA : N.IsAssembled) (hr : N.EndsAtEdge r) :
    ∃ (c : {c // N.kind c = .edge}) (i : Bool),
      (N.graph.legs c.1 false)[i.toNat]? = some (r, true) := by
  obtain ⟨c, hk, hc⟩ := hr
  obtain ⟨a, b, h, -⟩ := hA.legs_edge hk
  simp only [h, List.mem_cons, Prod.mk.injEq, and_true, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  exacts [⟨⟨c, hk⟩, false, by simp [h]⟩, ⟨⟨c, hk⟩, true, by simp [h]⟩]

/-- **Every line at a vertex** of the triangulation belongs to an edge which ends there. -/
theorem IsAssembled.exists_isEnd (hA : N.IsAssembled) (hc : N.IsCorner c) {top : Bool}
    (h : β ∈ N.graph.legs c top) (hβ : N.IsLine β.1) : ∃ e i, N.IsEnd e i β := by
  obtain ⟨r, j⟩ := β
  have hj := hA.snd_eq h
  rcases hA.line_cases hβ with hr | ⟨p, hr⟩ | hr
  · cases top
    · obtain rfl : j = true := hj
      exact absurd (hr.kind_eq h) hc.1
    · obtain rfl : j = false := hj
      obtain ⟨c', i, h'⟩ := hA.exists_index hr
      refine ⟨.inl c', i, r, h', .inl ⟨rfl, ?_⟩⟩
      rintro r' ⟨q, p, hq, hl⟩
      exact hc.2 p ((legs_eq_of_mem (c := q) (top := true) (by simp [hl]) h).1 ▸ hq)
  · obtain ⟨r', hb, hr'⟩ := hA.exists_isBefore hr
    cases top
    · obtain rfl : j = true := hj
      obtain ⟨c', i, h'⟩ := hA.exists_index hr'
      exact ⟨.inl c', i, r', h', .inr ⟨r, hb, rfl⟩⟩
    · obtain rfl : j = false := hj
      obtain ⟨q, p, hq, hl⟩ := hb
      exact absurd ((legs_eq_of_mem (c := q) (top := true) (by simp [hl]) h).1 ▸ hq) (hc.2 p)
  · exact ⟨.inr ⟨r, hr⟩, j, rfl⟩

/-- The arms of different ribbons have no common piece. -/
theorem IsAssembled.eq_of_mem_armPieces (hA : N.IsAssembled) (hr : N.EndsAtEdge r)
    (hr' : N.EndsAtEdge r') {a : N.Piece} (h : a ∈ N.armPieces r) (h' : a ∈ N.armPieces r') :
    r = r' := by
  have hne : ∀ {r r'}, N.EndsAtEdge r → ¬ N.IsBefore r r' := fun {r r'} hr h => by
    obtain ⟨p, h⟩ := hA.endsAtBulk_of_isBefore h
    exact hr.not_endsAtBulk h
  have hline := @eq_of_mem_linePieces
  rcases h with h | ⟨b, hb, h⟩ | ⟨q, p, rfl, hq, h⟩ <;>
    rcases h' with h' | ⟨b', hb', h'⟩ | ⟨q', p', e, hq', h'⟩
  · exact hline h h'
  · exact absurd (hline h h' ▸ hb') (hne hr)
  · obtain ⟨s, -, rfl⟩ := h
    cases e
  · exact absurd (hline h' h ▸ hb) (hne hr')
  · exact hb.right_unique (hline h h' ▸ hb')
  · obtain ⟨s, -, rfl⟩ := h
    cases e
  · obtain ⟨s, -, h'⟩ := h'
    cases h'
  · obtain ⟨s, -, h'⟩ := h'
    cases h'
  · obtain rfl : q = q' := Sum.inr_injective e
    obtain ⟨a, b, -, hl, ha, -⟩ := hA.legs_pair hq
    have hab : N.IsBefore a b := ⟨q, p, hq, hl⟩
    simp only [hl, List.mem_cons, Prod.mk.injEq, and_true, List.not_mem_nil, or_false] at h h'
    rcases h with rfl | rfl <;> rcases h' with rfl | rfl
    exacts [rfl, absurd hab (hne hr), absurd hab (hne hr'), rfl]

/-- A coupon inside an arm is a pair. -/
theorem exists_pair_of_mem_armPieces (h : .inr c ∈ N.armPieces r) : ∃ p, N.kind c = .pair p := by
  rcases h with ⟨s, -, h⟩ | ⟨b, -, s, -, h⟩ | ⟨q, p, e, hq, -⟩
  · cases h
  · cases h
  · exact ⟨p, Sum.inr_injective e ▸ hq⟩

/-- Ribbons of boundary modules are in no arm. -/
theorem IsAssembled.not_mem_armPieces (hA : N.IsAssembled) (hr : N.EndsAtEdge r)
    (hr' : N.EndsAsModule r') {a : N.Piece} (h : a ∈ N.linePieces r') : a ∉ N.armPieces r := by
  rintro (h' | ⟨b, hb, h'⟩ | ⟨q, p, rfl, hq, -⟩)
  · exact hr'.not_endsAtEdge (eq_of_mem_linePieces h' h ▸ hr)
  · obtain ⟨p, h''⟩ := hA.endsAtBulk_of_isBefore hb
    exact hr'.not_endsAtBulk (eq_of_mem_linePieces h' h ▸ h'')
  · exact inr_notMem_linePieces _ _ h

/-- **The edges of the triangulation** have no common inner piece. -/
theorem IsAssembled.eq_of_mem_edgePieces (hA : N.IsAssembled) {e e' : N.TEdge} {a : N.Piece}
    (h : a ∈ N.edgePieces e) (h' : a ∈ N.edgePieces e') : e = e' := by
  match e, e' with
  | .inl c, .inl c' =>
    rcases h with rfl | ⟨r, hr, h⟩ <;> rcases h' with h' | ⟨r', hr', h'⟩
    · exact congrArg _ (Subtype.ext (Sum.inr_injective h'))
    · obtain ⟨p, h⟩ := exists_pair_of_mem_armPieces h'
      simpa using c.2.symm.trans h
    · subst h'
      obtain ⟨p, h⟩ := exists_pair_of_mem_armPieces h
      simpa using c'.2.symm.trans h
    · obtain rfl := hA.eq_of_mem_armPieces ⟨c.1, c.2, hr⟩ ⟨c'.1, c'.2, hr'⟩ h h'
      exact congrArg _ (Subtype.ext (legs_eq_of_mem hr hr').1)
  | .inl c, .inr r' =>
    rcases h with rfl | ⟨r, hr, h⟩
    · obtain ⟨s, -, h⟩ := h'
      cases h
    · exact absurd h (hA.not_mem_armPieces ⟨c.1, c.2, hr⟩ r'.2 h')
  | .inr r', .inl c =>
    rcases h' with rfl | ⟨r, hr, h'⟩
    · obtain ⟨s, -, h⟩ := h
      cases h
    · exact absurd h' (hA.not_mem_armPieces ⟨c.1, c.2, hr⟩ r'.2 h)
  | .inr r, .inr r' => exact congrArg _ (Subtype.ext (eq_of_mem_linePieces h h'))

/-- The vertices of the triangulation are not inside its edges. -/
theorem IsCorner.notMem_edgePieces (hc : N.IsCorner c) (e : N.TEdge) : .inr c ∉ N.edgePieces e := by
  match e with
  | .inl c' =>
    rintro (h | ⟨r, -, h⟩)
    · exact hc.1 (Sum.inr_injective h ▸ c'.2)
    · obtain ⟨p, h⟩ := exists_pair_of_mem_armPieces h
      exact hc.2 p h
  | .inr r =>
    rintro ⟨s, -, h⟩
    cases h

/-- Every line is inside an edge of the triangulation. -/
theorem IsAssembled.exists_mem_edgePieces (hA : N.IsAssembled) (hr : N.IsLine r) :
    ∃ e, N.linePieces r ⊆ N.edgePieces e := by
  rcases hA.line_cases hr with ⟨c, hk, hc⟩ | ⟨p, hr⟩ | hr
  · exact ⟨.inl ⟨c, hk⟩, fun a ha => .inr ⟨r, hc, .inl ha⟩⟩
  · obtain ⟨r', hb, c, hk, hc⟩ := hA.exists_isBefore hr
    exact ⟨.inl ⟨c, hk⟩, fun a ha => .inr ⟨r', hc, .inr (.inl ⟨r, hb, ha⟩)⟩⟩
  · exact ⟨.inr ⟨r, hr⟩, Subset.rfl⟩

/-- Every coupon is a vertex of the triangulation or inside an edge. -/
theorem IsAssembled.exists_mem_edgePieces_of_not_isCorner (hA : N.IsAssembled)
    (hc : ¬ N.IsCorner c) : ∃ e, .inr c ∈ N.edgePieces e := by
  by_cases hk : N.kind c = .edge
  · exact ⟨.inl ⟨c, hk⟩, .inl rfl⟩
  · obtain ⟨p, hp⟩ : ∃ p, N.kind c = .pair p := by
      by_contra! h
      exact hc ⟨hk, h⟩
    obtain ⟨a, b, -, hl, -, c', hk', hc'⟩ := hA.legs_pair hp
    exact ⟨.inl ⟨c', hk'⟩, .inr ⟨b, hc', .inr (.inr ⟨c, p, rfl, hp, by simp [hl]⟩)⟩⟩

theorem IsOuter.isCorner (h : N.IsOuter c) : N.IsCorner c := by
  rcases h with ⟨y, h⟩ | ⟨b, h⟩ <;> exact ⟨by simp [h], by simp [h]⟩

/-- Curves run along the edges of the triangulation: their ends are at the bases `b` of ribbons, on
the coupons `v`, and each arm takes half of the time. -/
structure IsEdgeSystem (N : Network X) {Z : Type*} [TopologicalSpace Z] (Φ : N.Piece → Z)
    (b : N.TEdge → Bool → Fin N.graph.ribbons × Bool) (v : N.TEdge → Bool → Fin N.graph.coupons)
    (γ : N.TEdge → ℝ → Z) (σ : N.TEdge → ℝ → N.Piece) : Prop where
  isEnd : ∀ e i, N.IsEnd e i (b e i)
  mem_legs : ∀ e i, ∃ top, b e i ∈ N.graph.legs (v e i) top
  isCorner : ∀ e i, N.IsCorner (v e i)
  isCourse : ∀ e, IsCourse Φ (.inr (v e false)) (N.edgePieces e) (.inr (v e true)) (γ e) (σ e)
  arm : ∀ (c : {c // N.kind c = .edge}) (i : Bool) (r : Fin N.graph.ribbons),
    (N.graph.legs c.1 false)[i.toNat]? = some (r, true) →
      N.armPieces r ⊆ σ (.inl c) '' {t | t ∈ Ioo 0 1 ∧ |t - level i| < 1 / 2}

/-- **The graph of an assembled network.**  If curves run along the lines, curves run along the
edges of the triangulation. -/
theorem IsAssembled.exists_isEdgeSystem (hA : N.IsAssembled) {Z : Type*} [TopologicalSpace Z]
    {Φ : N.Piece → Z} (hΦ : ∀ r, N.IsLine r → ∀ c c', (r, false) ∈ N.graph.legs c true →
      (r, true) ∈ N.graph.legs c' false →
        ∃ γ σ, IsCourse Φ (.inr c) (N.linePieces r) (.inr c') γ σ) :
    ∃ b v γ σ, N.IsEdgeSystem Φ b v γ σ := by
  have h : ∀ e : N.TEdge, ∃ (b : Bool → Fin N.graph.ribbons × Bool)
      (v : Bool → Fin N.graph.coupons) (γ : ℝ → Z) (σ : ℝ → N.Piece), (∀ i, N.IsEnd e i (b i)) ∧
      (∀ i, ∃ top, b i ∈ N.graph.legs (v i) top) ∧ (∀ i, N.IsCorner (v i)) ∧
      IsCourse Φ (.inr (v false)) (N.edgePieces e) (.inr (v true)) γ σ ∧
      ∀ c, e = .inl c → ∀ (i : Bool) r, (N.graph.legs c.1 false)[i.toNat]? = some (r, true) →
        N.armPieces r ⊆ σ '' {t | t ∈ Ioo 0 1 ∧ |t - level i| < 1 / 2} := by
    rintro (⟨c, hk⟩ | ⟨r, hr⟩)
    · obtain ⟨a, b, hl, -⟩ := hA.legs_edge hk
      have ha : N.EndsAtEdge a := ⟨c, hk, by simp [hl]⟩
      have hb : N.EndsAtEdge b := ⟨c, hk, by simp [hl]⟩
      have hne : a ≠ b := fun h => by simpa [hl, h] using N.graph.legs_nodup c false
      obtain ⟨β, v, top, hβ, hv, hcv, γ, σ, hJ⟩ := hA.exists_arm (c := c) hΦ ha (by simp [hl])
      obtain ⟨β', v', top', hβ', hv', hcv', γ', σ', hJ'⟩ :=
        hA.exists_arm (c := c) hΦ hb (by simp [hl])
      have hcp : ∀ r, .inr c ∉ N.armPieces r := fun r h => by
        obtain ⟨p, h⟩ := exists_pair_of_mem_armPieces h
        simpa using hk.symm.trans h
      obtain ⟨δ, τ, h, h₁, h₂⟩ := hJ.exists_trans hJ'.symm (disjoint_left.2 fun x h h' =>
        hne (hA.eq_of_mem_armPieces ha hb h h')) (hcp a) (hcp b)
      have he : N.edgePieces (.inl ⟨c, hk⟩) =
          insert (.inr c) (N.armPieces a ∪ N.armPieces b) := by
        refine Set.ext fun x => ?_
        simp [edgePieces, hl, or_and_right, exists_or]
      refine ⟨fun i => if i then β' else β, fun i => if i then v' else v, δ, τ, ?_, ?_, ?_,
        he ▸ h, ?_⟩
      · rintro (_ | _)
        exacts [⟨a, by simp [hl], hβ⟩, ⟨b, by simp [hl], hβ'⟩]
      · rintro (_ | _)
        exacts [⟨top, hv⟩, ⟨top', hv'⟩]
      · rintro (_ | _)
        exacts [hcv, hcv']
      · rintro _ ⟨⟩ (_ | _) r hr
        · obtain rfl : a = r := by simpa [hl] using hr
          refine h₁.trans (image_mono fun t ht => ⟨⟨ht.1, by linarith [ht.2]⟩, ?_⟩)
          simpa [level, abs_of_pos ht.1] using ht.2
        · obtain rfl : b = r := by simpa [hl] using hr
          refine h₂.trans (image_mono fun t ht => ⟨⟨by linarith [ht.1], ht.2⟩, ?_⟩)
          rw [level, abs_sub_comm, abs_of_pos] <;> norm_num <;> linarith [ht.1, ht.2]
    · obtain ⟨c, hc⟩ := hA.exists_root hr.isLine
      obtain ⟨c', hc'⟩ := hA.exists_tip r
      obtain ⟨γ, σ, h⟩ := hΦ r hr.isLine c c' hc hc'
      refine ⟨fun i => (r, i), fun i => if i then c' else c, γ, σ, fun i => rfl, ?_, ?_, h,
        fun _ h => nomatch h⟩
      · rintro (_ | _)
        exacts [⟨true, hc⟩, ⟨false, hc'⟩]
      · rintro (_ | _)
        exacts [(hA.isOuter_of_root hr hc).isCorner, (hr.isOuter hc').isCorner]
  choose b v γ σ h using h
  exact ⟨b, v, γ, σ, fun e => (h e).1, fun e => (h e).2.1, fun e => (h e).2.2.1,
    fun e => (h e).2.2.2.1, fun c => (h (.inl c)).2.2.2.2 c rfl⟩

/-- The edges of the triangulation end at lines. -/
theorem IsAssembled.isLine_of_isEnd (hA : N.IsAssembled) {e : N.TEdge} {i : Bool}
    (h : N.IsEnd e i β) : N.IsLine β.1 := by
  match e with
  | .inl c =>
    obtain ⟨r, hr, ⟨rfl, -⟩ | ⟨a, ha, rfl⟩⟩ := h
    · exact EndsAtEdge.isLine ⟨c.1, c.2, List.mem_of_getElem? hr⟩
    · obtain ⟨p, h⟩ := hA.endsAtBulk_of_isBefore ha
      exact h.isLine
  | .inr r => exact Eq.symm (a := β) h ▸ r.2.isLine

variable {b : N.TEdge → Bool → Fin N.graph.ribbons × Bool}
  {v : N.TEdge → Bool → Fin N.graph.coupons}

/-- The number of ends of edges at a vertex of the triangulation is the number of lines there. -/
theorem IsAssembled.card_ends (hA : N.IsAssembled) (hb : ∀ e i, N.IsEnd e i (b e i))
    (hv : ∀ e i, ∃ top, b e i ∈ N.graph.legs (v e i) top) (hc : N.IsCorner c) :
    Nat.card {ε : N.TEdge × Bool // v ε.1 ε.2 = c} =
      {β : Fin N.graph.ribbons × Bool | N.IsLine β.1 ∧ ∃ top, β ∈ N.graph.legs c top}.ncard := by
  rw [← Nat.card_coe_set_eq]
  have hm : ∀ ε : {ε : N.TEdge × Bool // v ε.1 ε.2 = c},
      N.IsLine (b ε.1.1 ε.1.2).1 ∧ ∃ top, b ε.1.1 ε.1.2 ∈ N.graph.legs c top := by
    rintro ⟨⟨e, i⟩, rfl⟩
    exact ⟨hA.isLine_of_isEnd (hb e i), hv e i⟩
  refine Nat.card_congr (Equiv.ofBijective (fun ε => ⟨b ε.1.1 ε.1.2, hm ε⟩)
    ⟨fun ε ε' h => ?_, fun β => ?_⟩)
  · have e : b ε.1.1 ε.1.2 = b ε'.1.1 ε'.1.2 := congrArg Subtype.val h
    have h' := hA.eq_of_isEnd (hb ε.1.1 ε.1.2) (e ▸ hb ε'.1.1 ε'.1.2)
    exact Subtype.ext (Prod.ext h'.1 h'.2)
  · obtain ⟨β, hβ, top, h⟩ := β
    obtain ⟨e, i, he⟩ := hA.exists_isEnd hc h hβ
    have h' := (hb e i).unique he
    obtain ⟨top', hv⟩ := hv e i
    exact ⟨⟨(e, i), (legs_eq_of_mem (h' ▸ hv) h).1⟩, Subtype.ext h'⟩

/-- **The valences**: at insertions two lines meet, at the other vertices three. -/
theorem IsAssembled.ncard_lines (hA : N.IsAssembled) (hc : N.IsCorner c) :
    {β : Fin N.graph.ribbons × Bool | N.IsLine β.1 ∧ ∃ top, β ∈ N.graph.legs c top}.ncard =
      match N.kind c with
      | .bulkField _ => 2
      | .boundaryField _ => 2
      | _ => 3 := by
  have hmem : ∀ β, (∃ top, β ∈ N.graph.legs c top) ↔
      β ∈ N.graph.legs c false ∨ β ∈ N.graph.legs c true := fun β => by simp
  simp only [hmem]
  match hk : N.kind c with
  | .edge => exact absurd hk hc.1
  | .pair p => exact absurd hk (hc.2 p)
  | .vertex =>
    obtain ⟨a, b, d, h, h', ha, hb, hd⟩ := hA.legs_vertex hk
    have hn := N.graph.legs_nodup c true
    rw [h'] at hn
    refine Set.ncard_eq_three.2 ⟨(a, false), (b, false), (d, false), ?_, ?_, ?_, ?_⟩
    · intro e; simp [e] at hn
    · intro e; simp [e] at hn
    · intro e; simp [e] at hn
    · ext β
      simp only [h, h', List.not_mem_nil, false_or, List.mem_cons, or_false, mem_ofPred_eq,
        mem_insert_iff, mem_singleton_iff, and_iff_right_iff_imp]
      rintro (rfl | rfl | rfl)
      exacts [ha.isLine, hb.isLine, hd.isLine]
  | .bulkField p =>
    obtain ⟨u, a, v, b, h, h', hu, ha, hv, hb⟩ := hA.legs_bulkField hk
    refine Set.ncard_eq_two.2 ⟨(a, true), (b, false), by simp, ?_⟩
    ext β
    simp only [h, h', List.not_mem_nil, List.mem_cons, or_false, mem_ofPred_eq, mem_insert_iff,
      mem_singleton_iff]
    constructor
    · rintro ⟨hβ, (rfl | rfl | rfl) | rfl⟩
      exacts [absurd hu (hβ.1 _ _), .inl rfl, absurd hv (hβ.1 _ _), .inr rfl]
    · rintro (rfl | rfl)
      exacts [⟨ha.isLine, .inl (.inr (.inl rfl))⟩, ⟨hb.isLine, .inr rfl⟩]
  | .boundaryVertex y =>
    obtain ⟨m, a, m', h, h', hm, ha, hm'⟩ := hA.legs_boundaryVertex hk
    have hn := N.graph.legs_nodup c true
    rw [h'] at hn
    refine Set.ncard_eq_three.2 ⟨(m, true), (a, false), (m', false), by simp, by simp, ?_, ?_⟩
    · intro e
      simp [e] at hn
    · ext β
      simp only [h, h', List.not_mem_nil, List.mem_cons, or_false, mem_ofPred_eq, mem_insert_iff,
        mem_singleton_iff, and_iff_right_iff_imp]
      rintro (rfl | rfl | rfl)
      exacts [hm.isLine, ha.isLine, hm'.isLine]
  | .boundaryField b =>
    obtain ⟨m, u, m', h, h', hm, hu, hm'⟩ := hA.legs_boundaryField hk
    refine Set.ncard_eq_two.2 ⟨(m, true), (m', false), by simp, ?_⟩
    ext β
    simp only [h, h', List.not_mem_nil, List.mem_cons, or_false, mem_ofPred_eq, mem_insert_iff,
      mem_singleton_iff]
    constructor
    · rintro ⟨hβ, (rfl | rfl) | rfl⟩
      exacts [.inl rfl, absurd hu (hβ.2 _), .inr rfl]
    · rintro (rfl | rfl)
      exacts [⟨hm.isLine, .inl (.inl rfl)⟩, ⟨hm'.isLine, .inr rfl⟩]

end DefectTQFT.FRS.Network

end
