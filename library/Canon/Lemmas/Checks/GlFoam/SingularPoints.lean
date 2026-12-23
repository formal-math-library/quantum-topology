/-
The bindings that meet at a vertex of a foam, and the labels at a singular point.
-/
import Canon.Lemmas.Checks.GlFoam.FacetCorners

/-!
# Bindings at a vertex of a foam

At an inner point of a foam as many thick sides start as end.  If there is one of each, one binding
passes through the vertex, with the same labels on both sides.  If there are two of each, the vertex
is a singular point, and the facets around it have labels `a`, `b`, `c`, `a + b`, `b + c` and
`a + b + c` as in the local model of the source.

## Main statements

* `Checks.FoamDegree.card_starting_eq`: as many thick sides start at an inner point as end there.
* `Checks.FoamDegree.exists_through`: the two thick sides at a point of a binding.
* `Checks.FoamDegree.HasLabels`, `Checks.FoamDegree.exists_hasLabels`: the labels at a singular
  point.
-/

namespace Checks.FoamDegree

open GlFoam Triangulation Foam

variable {α : Type} [DecidableEq α] {F : Foam α}

/-- The thickness of the facet of a side. -/
def label (s : F.Side) : ℕ := F.thickness (F.facet s.1)

/-- Facets have positive thickness. -/
theorem label_pos (s : F.Side) : 0 < label s := F.thickness_pos _

/-- The two thin facets along the binding of the thick side `s` have the thicknesses `a` and `b`. -/
def HasThins (s : F.Side) (a b : ℕ) : Prop :=
  (label (F.prev s) = a ∧ label (F.prev (F.prev s)) = b) ∨
    (label (F.prev s) = b ∧ label (F.prev (F.prev s)) = a)

/-- Along the binding of a thick side there are two thin sides, and nothing else. -/
theorem exists_other_thin {p y : F.Side} (hp : IsThick F.vertex F.prev p)
    (hy : edge F.vertex y = edge F.vertex p) (hne : y ≠ p) :
    ∃ z, edge F.vertex z = edge F.vertex p ∧ z ≠ p ∧ z ≠ y ∧ label p = label y + label z ∧
      HasThins p (label y) (label z) ∧
        ∀ w, edge F.vertex w = edge F.vertex p → w = p ∨ w = y ∨ w = z := by
  obtain ⟨h1, h2, h3, h4⟩ := sidesAlong_of_binding hp.1
  have mem : ∀ w, edge F.vertex w = edge F.vertex p →
      w = p ∨ w = F.prev p ∨ w = F.prev (F.prev p) := fun w hw => by
    have := mem_sidesAlong.2 hw
    rw [h4] at this
    simpa using this
  have e1 := edge_prev hp.1
  have e2 := (edge_prev (isBinding_prev hp.1)).trans e1
  have hflow : label p = label (F.prev p) + label (F.prev (F.prev p)) := F.flow p hp
  rcases (mem y hy).resolve_left hne with rfl | rfl
  · exact ⟨_, e2, h2, h3, hflow, Or.inl ⟨rfl, rfl⟩, mem⟩
  · exact ⟨_, e1, h1, h3.symm, hflow.trans (add_comm _ _), Or.inr ⟨rfl, rfl⟩, fun w hw =>
      (mem w hw).imp_right Or.symm⟩

/-- A side along the binding of a thick side and in its direction is this side. -/
theorem eq_of_tail_eq {p y : F.Side} (hp : IsThick F.vertex F.prev p)
    (hy : edge F.vertex y = edge F.vertex p) (h : tail F.vertex y = tail F.vertex p) : y = p := by
  by_contra hne
  have hm := mem_sidesAlong.2 hy
  rw [(sidesAlong_of_binding hp.1).2.2.2] at hm
  obtain ⟨a1, -, a3, -⟩ := ends_of_thick hp
  simp only [Finset.mem_insert, Finset.mem_singleton, hne, false_or] at hm
  rcases hm with rfl | rfl
  · exact tail_ne_head p (h.symm.trans a1)
  · exact tail_ne_head p (h.symm.trans a3)

/-- The same with the ends of the sides. -/
theorem eq_of_head_eq {p y : F.Side} (hp : IsThick F.vertex F.prev p)
    (hy : edge F.vertex y = edge F.vertex p) (h : head F.vertex y = head F.vertex p) : y = p := by
  refine eq_of_tail_eq hp hy ?_
  rcases ends_of_edge_eq hy with ⟨h1, -⟩ | ⟨-, h2⟩
  · exact h1
  · exact absurd (h2.symm.trans h) (tail_ne_head p)

/-- A side along the binding of a thick side that does not start where this starts is thinner. -/
theorem label_lt {p y : F.Side} (hp : IsThick F.vertex F.prev p)
    (hy : edge F.vertex y = edge F.vertex p) (hne : y ≠ p) : label y < label p := by
  obtain ⟨z, -, -, -, h, -⟩ := exists_other_thin hp hy hne
  have := label_pos z
  omega

/-- The sides `x`, starting at `v`, and `y`, ending at `v`, lie along bindings or on the boundary
and bound one sector at `v`. -/
structure Across (v : α) (x y : F.Side) : Prop where
  start_side : ¬ Triangulation.IsRegular F.vertex x
  end_side : ¬ Triangulation.IsRegular F.vertex y
  tail_eq : tail F.vertex x = v
  head_eq : head F.vertex y = v
  point_eq : surfacePoint x = surfacePoint (after y)

namespace Across

variable {v : α} {x x' y y' : F.Side}

/-- The two sides of a sector have the same thickness. -/
theorem label_eq (h : Across v x y) : label x = label y :=
  congrArg F.thickness (facet_eq_of_surfacePoint (c' := after y) h.point_eq)

/-- The side of a sector that ends at the vertex determines the one that starts there. -/
theorem left_unique (h : Across v x y) (h' : Across v x' y) : x = x' :=
  eq_of_surfacePoint (h.point_eq.trans h'.point_eq.symm) h.start_side h'.start_side

/-- The side of a sector that starts at the vertex determines the one that ends there. -/
theorem right_unique (h : Across v x y) (h' : Across v x y') : y = y' :=
  eq_of_surfacePoint_after (h.point_eq.symm.trans h'.point_eq) h.end_side h'.end_side

/-- Two sides along bindings that start and end at one point of a facet bound a sector. -/
theorem of_isBinding (hx : IsBinding F.vertex x) (hy : IsBinding F.vertex y)
    (h₁ : tail F.vertex x = v) (h₂ : head F.vertex y = v)
    (h : surfacePoint x = surfacePoint (after y)) : Across v x y :=
  ⟨not_isRegular_of_isBinding hx, not_isRegular_of_isBinding hy, h₁, h₂, h⟩

/-- The vertex of a sector lies on its first side. -/
theorem mem_start (h : Across v x y) : v ∈ edge F.vertex x := h.tail_eq ▸ Sym2.mem_mk_left _ _

/-- The vertex of a sector lies on its last side. -/
theorem mem_end (h : Across v x y) : v ∈ edge F.vertex y := h.head_eq ▸ Sym2.mem_mk_right _ _

/-- The two sides of a sector lie along different edges: along one binding the sides that run
against each other are a thick and a thin one. -/
theorem edge_ne (h : Across v x y) : edge F.vertex x ≠ edge F.vertex y := by
  intro he
  have hxy : x ≠ y := fun e => tail_ne_head x (h.tail_eq.trans (e ▸ h.head_eq.symm))
  have hb := (binding_or_boundary h.start_side).resolve_right fun hb => hxy
    (Finset.card_le_one.1 (le_of_eq hb) x (mem_sidesAlong_self x) y (mem_sidesAlong.2 he.symm))
  obtain ⟨p, ⟨hp, hpe⟩, -⟩ := existsUnique_thick hb
  have hl := h.label_eq
  by_cases hx : x = p
  · subst hx
    exact (label_lt hp he.symm hxy.symm).ne hl.symm
  · have hy : y = p := by
      rcases Sym2.mem_iff.1 (show v ∈ edge F.vertex p by
        rw [hpe, ← h.tail_eq]; exact Sym2.mem_mk_left _ _) with e | e
      · exact absurd (eq_of_tail_eq hp hpe.symm (h.tail_eq.trans e)) hx
      · exact eq_of_head_eq hp (he.symm.trans hpe.symm) (h.head_eq.trans e)
    subst hy
    exact (label_lt hp he hxy).ne hl

end Across

/-- A side along a binding or the boundary bounds a sector at the vertex where it starts. -/
theorem exists_across {x : F.Side} (hx : ¬ Triangulation.IsRegular F.vertex x) :
    ∃ y, Across (tail F.vertex x) x y := by
  obtain ⟨y, hy, h⟩ := exists_end hx
  exact ⟨y, hx, hy, rfl, (tail_eq_of_surfacePoint h).symm, h⟩

/-- A side along a binding or the boundary bounds a sector at the vertex where it ends. -/
theorem exists_across' {y : F.Side} (hy : ¬ Triangulation.IsRegular F.vertex y) :
    ∃ x, Across (head F.vertex y) x y := by
  obtain ⟨x, hx, h⟩ := exists_start hy
  exact ⟨x, hx, hy, tail_eq_of_surfacePoint h, rfl, h⟩

open scoped Classical in
/-- **As many thick sides start at an inner point as end there.** -/
theorem card_starting_eq {v : α} (hv : IsInner F v) :
    ((F.thickAt v).filter fun s => tail F.vertex s = v).card =
      ((F.thickAt v).filter fun s => head F.vertex s = v).card := by
  let B : Finset F.Side := Finset.univ.filter fun x => IsBinding F.vertex x ∧ tail F.vertex x = v
  let E : Finset F.Side := Finset.univ.filter fun y => IsBinding F.vertex y ∧ head F.vertex y = v
  have hBE : B.card = E.card := by
    have key : ∀ x ∈ B, ∃ y ∈ E, Across v x y := fun x hx => by
      obtain ⟨hxb, rfl⟩ := (Finset.mem_filter.1 hx).2
      obtain ⟨y, hy⟩ := exists_across (not_isRegular_of_isBinding hxb)
      exact ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv.isBinding hy.mem_end hy.end_side,
        hy.head_eq⟩, hy⟩
    choose f hf hf' using key
    refine Finset.card_bij f hf (fun x hx x' hx' e => ?_) fun y hy => ?_
    · exact (hf' x hx).left_unique (e ▸ hf' x' hx')
    · obtain ⟨hyb, rfl⟩ := (Finset.mem_filter.1 hy).2
      obtain ⟨x, hx⟩ := exists_across' (not_isRegular_of_isBinding hyb)
      have hxB : x ∈ B := Finset.mem_filter.2 ⟨Finset.mem_univ _,
        hv.isBinding hx.mem_start hx.start_side, hx.tail_eq⟩
      exact ⟨x, hxB, (hf' x hxB).right_unique hx⟩
  -- count the sides at `v` by the thick sides of their bindings
  have count : ∀ (C : Finset F.Side), (∀ x ∈ C, IsBinding F.vertex x ∧ v ∈ edge F.vertex x) →
      C.card = ∑ p ∈ F.thickAt v, (C.filter fun x => edge F.vertex x = edge F.vertex p).card := by
    intro C hC
    have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := C) (t := F.thickAt v)
      fun x p => edge F.vertex x = edge F.vertex p
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at h
    rw [← h, Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun x hx => (Finset.card_eq_one.2 ?_).symm
    obtain ⟨p, ⟨hp, hpe⟩, hu⟩ := existsUnique_thick (hC x hx).1
    refine ⟨p, Finset.ext fun q => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_singleton, mem_thickAt]
    exact ⟨fun h => hu q ⟨h.1.2, h.2.symm⟩, fun h => h ▸ ⟨⟨hpe ▸ (hC x hx).2, hp⟩, hpe.symm⟩⟩
  have hB := count B fun x hx => by
    obtain ⟨h, rfl⟩ := (Finset.mem_filter.1 hx).2
    exact ⟨h, Sym2.mem_mk_left _ _⟩
  have hE := count E fun x hx => by
    obtain ⟨h, rfl⟩ := (Finset.mem_filter.1 hx).2
    exact ⟨h, Sym2.mem_mk_right _ _⟩
  -- along the binding of a thick side one side runs with it and two against it
  have two : ∀ p, IsThick F.vertex F.prev p → ∀ C : Finset F.Side,
      (∀ x, x ∈ C ↔ edge F.vertex x = edge F.vertex p ∧ x ≠ p) → C.card = 2 := fun p hp C hC => by
    obtain ⟨h1, h2, h3, h4⟩ := sidesAlong_of_binding hp.1
    have : C = {F.prev p, F.prev (F.prev p)} := by
      ext x
      rw [hC, ← mem_sidesAlong, h4]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h | h, hne⟩
        · exact absurd h hne
        · exact h
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), h1⟩
        · exact ⟨Or.inr (Or.inr rfl), h2⟩
    rw [this, Finset.card_pair h3.symm]
  have one : ∀ p, ∀ C : Finset F.Side, (∀ x, x ∈ C ↔ x = p) → C.card = 1 := fun p C hC => by
    rw [show C = {p} from Finset.ext fun x => by rw [hC, Finset.mem_singleton],
      Finset.card_singleton]
  have split : ∀ (C : Finset F.Side) (a b : ℕ),
      (∀ p ∈ F.thickAt v, tail F.vertex p = v →
        (C.filter fun x => edge F.vertex x = edge F.vertex p).card = a) →
      (∀ p ∈ F.thickAt v, head F.vertex p = v →
        (C.filter fun x => edge F.vertex x = edge F.vertex p).card = b) →
      ∑ p ∈ F.thickAt v, (C.filter fun x => edge F.vertex x = edge F.vertex p).card =
        ((F.thickAt v).filter fun s => tail F.vertex s = v).card * a +
          ((F.thickAt v).filter fun s => head F.vertex s = v).card * b := by
    intro C a b ha hb
    have hdis : (F.thickAt v).filter (fun s => head F.vertex s = v) =
        (F.thickAt v).filter fun s => ¬ tail F.vertex s = v := Finset.filter_congr fun p hp => by
      constructor
      · exact fun h h' => tail_ne_head p (h'.trans h.symm)
      · exact fun h => ((Sym2.mem_iff.1 (mem_thickAt.1 hp).1).resolve_left fun e => h e.symm).symm
    rw [← Finset.sum_filter_add_sum_filter_not (F.thickAt v) fun s => tail F.vertex s = v, ← hdis,
      Finset.sum_congr rfl fun p hp => ha p (Finset.mem_filter.1 hp).1 (Finset.mem_filter.1 hp).2,
      Finset.sum_congr rfl fun p hp => hb p (Finset.mem_filter.1 hp).1 (Finset.mem_filter.1 hp).2,
      Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
  rw [split B 1 2 (fun p hp h => one p _ fun x => ?_) fun p hp h => two p (mem_thickAt.1 hp).2 _
    fun x => ?_] at hB
  · rw [split E 2 1 (fun p hp h => two p (mem_thickAt.1 hp).2 _ fun x => ?_) fun p hp h =>
      one p _ fun x => ?_] at hE
    · omega
    · simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
      have hp' := (mem_thickAt.1 hp).2
      constructor
      · exact fun hx => ⟨hx.2, fun e => tail_ne_head p (h.trans (e ▸ hx.1.2.symm))⟩
      · refine fun hx => ⟨⟨(isBinding_congr hx.1).2 hp'.1, ?_⟩, hx.1⟩
        rcases ends_of_edge_eq hx.1 with ⟨h1, -⟩ | ⟨-, h2⟩
        · exact absurd (eq_of_tail_eq hp' hx.1 h1) hx.2
        · exact h2.trans h
    · simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
      have hp' := (mem_thickAt.1 hp).2
      exact ⟨fun hx => eq_of_head_eq hp' hx.2 (hx.1.2.trans h.symm), by
        rintro rfl; exact ⟨⟨hp'.1, h⟩, rfl⟩⟩
  · simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
    have hp' := (mem_thickAt.1 hp).2
    exact ⟨fun hx => eq_of_tail_eq hp' hx.2 (hx.1.2.trans h.symm), by
        rintro rfl; exact ⟨⟨hp'.1, h⟩, rfl⟩⟩
  · simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
    have hp' := (mem_thickAt.1 hp).2
    constructor
    · exact fun hx => ⟨hx.2, fun e => tail_ne_head p ((e ▸ hx.1.2).trans h.symm)⟩
    · refine fun hx => ⟨⟨(isBinding_congr hx.1).2 hp'.1, ?_⟩, hx.1⟩
      rcases ends_of_edge_eq hx.1 with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact absurd (eq_of_tail_eq hp' hx.1 h1) hx.2
      · exact h1.trans h

open scoped Classical in
/-- The thick sides at a vertex start or end there. -/
theorem card_thickAt_eq (v : α) :
    (F.thickAt v).card = ((F.thickAt v).filter fun s => tail F.vertex s = v).card +
      ((F.thickAt v).filter fun s => head F.vertex s = v).card := by
  have hdis : (F.thickAt v).filter (fun s => head F.vertex s = v) =
      (F.thickAt v).filter fun s => ¬ tail F.vertex s = v := Finset.filter_congr fun p hp => by
    constructor
    · exact fun h h' => tail_ne_head p (h'.trans h.symm)
    · exact fun h => ((Sym2.mem_iff.1 (mem_thickAt.1 hp).1).resolve_left fun e => h e.symm).symm
  rw [hdis, Finset.card_filter_add_card_filter_not]

/-- Thick sides along one edge are one. -/
theorem eq_of_thick {p q : F.Side} (hp : IsThick F.vertex F.prev p) (hq : IsThick F.vertex F.prev q)
    (h : edge F.vertex p = edge F.vertex q) : p = q := by
  obtain ⟨r, -, hr⟩ := existsUnique_thick hq.1
  exact (hr p ⟨hp, h⟩).trans (hr q ⟨hq, rfl⟩).symm

/-- A binding side at `v` lies along the edge of a thick side at `v`. -/
theorem exists_thick_along {v : α} {x : F.Side} (hx : IsBinding F.vertex x)
    (hv : v ∈ edge F.vertex x) : ∃ p ∈ F.thickAt v, edge F.vertex x = edge F.vertex p := by
  obtain ⟨p, ⟨hp, hpe⟩, -⟩ := existsUnique_thick hx
  exact ⟨p, mem_thickAt.2 ⟨hpe ▸ hv, hp⟩, hpe.symm⟩

/-- **An inner point with two thick sides lies inside a binding**: one thick side starts there and
the other ends there, and the three facets along them have the same thicknesses. -/
theorem exists_through {v : α} (hv : IsInner F v) (h : (F.thickAt v).card = 2) :
    ∃ p q, tail F.vertex p = v ∧ head F.vertex q = v ∧ F.thickAt v = {p, q} ∧ p ≠ q ∧
      label p = label q ∧ ∃ a b, HasThins p a b ∧ HasThins q a b := by
  classical
  have h1 := card_starting_eq hv
  have h2 := card_thickAt_eq (F := F) v
  obtain ⟨p, hp⟩ := Finset.card_eq_one.1
    (show ((F.thickAt v).filter fun s => tail F.vertex s = v).card = 1 by omega)
  obtain ⟨q, hq⟩ := Finset.card_eq_one.1
    (show ((F.thickAt v).filter fun s => head F.vertex s = v).card = 1 by omega)
  obtain ⟨hpv, hpt⟩ := Finset.mem_filter.1 (hp ▸ Finset.mem_singleton_self p)
  obtain ⟨hqv, hqh⟩ := Finset.mem_filter.1 (hq ▸ Finset.mem_singleton_self q)
  have hpT := (mem_thickAt.1 hpv).2
  have hqT := (mem_thickAt.1 hqv).2
  have hpq : p ≠ q := fun e => tail_ne_head p (hpt.trans (e ▸ hqh.symm))
  have hall : ∀ s ∈ F.thickAt v, s = p ∨ s = q := fun s hs => by
    rcases Sym2.mem_iff.1 (mem_thickAt.1 hs).1 with e | e
    · exact Or.inl (Finset.mem_singleton.1 (hp ▸ Finset.mem_filter.2 ⟨hs, e.symm⟩))
    · exact Or.inr (Finset.mem_singleton.1 (hq ▸ Finset.mem_filter.2 ⟨hs, e.symm⟩))
  have across : ∀ {x y}, Across v x y → (edge F.vertex x = edge F.vertex p →
      edge F.vertex y = edge F.vertex q) ∧ (edge F.vertex x = edge F.vertex q →
        edge F.vertex y = edge F.vertex p) := fun {x y} hxy => by
    obtain ⟨r, hr, e⟩ := exists_thick_along (v := v) (hv.isBinding hxy.mem_end hxy.end_side)
      hxy.mem_end
    have hne := hxy.edge_ne
    rcases hall r hr with rfl | rfl
    · exact ⟨fun h => absurd (h.trans e.symm) hne, fun _ => e⟩
    · exact ⟨fun _ => e, fun h => absurd (h.trans e.symm) hne⟩
  obtain ⟨y, hy⟩ := exists_across (not_isRegular_of_isBinding hpT.1)
  rw [hpt] at hy
  have hyq : y = q := eq_of_head_eq hqT ((across hy).1 rfl) (hy.head_eq.trans hqh.symm)
  have hl : label p = label q := hyq ▸ hy.label_eq
  obtain ⟨e1, -, -, -⟩ := ends_of_thick hqT
  obtain ⟨y, hy⟩ := exists_across (not_isRegular_of_isBinding (isBinding_prev hqT.1))
  rw [e1, hqh] at hy
  have hyp := (across hy).2 (edge_prev hqT.1)
  obtain ⟨z, -, -, -, hz, hth, -⟩ := exists_other_thin hpT hyp
    fun e => tail_ne_head p (hpt.trans (e ▸ hy.head_eq.symm))
  refine ⟨p, q, hpt, hqh, ?_, hpq, hl, label y, label z, hth, Or.inl ⟨hy.label_eq, ?_⟩⟩
  · ext s
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨hall s, by rintro (rfl | rfl) <;> assumption⟩
  · have h3 : label q = label (F.prev q) + label (F.prev (F.prev q)) := F.flow q hqT
    have h4 := hy.label_eq
    omega

/-- The facets around the vertex `v` have the labels of a singular point: along the four bindings
that meet there facets of thicknesses `a` and `b`, `a + b` and `c`, `b` and `c`, `a` and `b + c`
join, so that the six facets have the labels `a`, `b`, `c`, `a + b`, `b + c` and `a + b + c`. -/
def HasLabels (F : Foam α) (v : α) (a b c : ℕ) : Prop :=
  ∃ s₁ s₂ s₃ s₄, F.thickAt v = {s₁, s₂, s₃, s₄} ∧
    HasThins s₁ a b ∧ HasThins s₂ (a + b) c ∧ HasThins s₃ b c ∧ HasThins s₄ a (b + c)

/-- Two of the sectors at a singular point determine the labels. -/
theorem exists_labels_of_across {v : α} (hv : IsInner F v) {p₁ p₂ q₁ q₂ : F.Side}
    (hp₁ : IsThick F.vertex F.prev p₁) (hp₂ : IsThick F.vertex F.prev p₂)
    (hq₁ : IsThick F.vertex F.prev q₁) (hq₂ : IsThick F.vertex F.prev q₂)
    (ep₁ : tail F.vertex p₁ = v) (ep₂ : tail F.vertex p₂ = v) (eq₁ : head F.vertex q₁ = v)
    (eq₂ : head F.vertex q₂ = v) (hq : q₁ ≠ q₂)
    (hall : ∀ s ∈ F.thickAt v, s = p₁ ∨ s = p₂ ∨ s = q₁ ∨ s = q₂)
    {y₂ u₂ : F.Side} (hy₂ : Across v p₁ y₂) (ey₂ : edge F.vertex y₂ = edge F.vertex p₂)
    (hu₂ : Across v u₂ q₁) (eu₂ : edge F.vertex u₂ = edge F.vertex q₂) :
    ∃ a b c, HasThins p₁ a b ∧ HasThins p₂ (a + b) c ∧ HasThins q₁ b c ∧ HasThins q₂ a (b + c) := by
  have ne : ∀ {p q : F.Side}, tail F.vertex p = v → head F.vertex q = v → p ≠ q :=
    fun h h' e => tail_ne_head _ (h.trans (e ▸ h'.symm))
  have nE : ∀ {p q : F.Side}, IsThick F.vertex F.prev p → IsThick F.vertex F.prev q → p ≠ q →
      edge F.vertex p ≠ edge F.vertex q := fun hp hq h e => h (eq_of_thick hp hq e)
  obtain ⟨z₂, -, -, -, lp₂, tp₂, -⟩ := exists_other_thin hp₂ ey₂ (ne ep₂ hy₂.head_eq).symm
  obtain ⟨w₂, -, -, -, lq₂, tq₂, aq₂⟩ := exists_other_thin hq₂ eu₂ (ne hu₂.tail_eq eq₂)
  -- across the thick side `p₂` lies the thick side `q₂`
  obtain ⟨y, hy⟩ := exists_across (not_isRegular_of_isBinding hp₂.1)
  rw [ep₂] at hy
  have hyq : y = q₂ := by
    obtain ⟨r, hr, e⟩ := exists_thick_along (v := v) (hv.isBinding hy.mem_end hy.end_side)
      hy.mem_end
    rcases hall r hr with rfl | rfl | rfl | rfl
    · have h1 := label_lt hp₁ e (ne ep₁ hy.head_eq).symm
      have h2 := hy.label_eq
      have h3 := hy₂.label_eq
      have h4 := label_pos z₂
      omega
    · exact absurd e.symm hy.edge_ne
    · have h1 := eq_of_head_eq hq₁ e (hy.head_eq.trans eq₁.symm)
      subst h1
      have h2 := hu₂.left_unique hy
      subst h2
      exact absurd eu₂ (nE hp₂ hq₂ (ne ep₂ eq₂))
    · exact eq_of_head_eq hq₂ e (hy.head_eq.trans eq₂.symm)
  subst hyq
  -- the bindings of `p₁` and `q₂` have a sector in common
  obtain ⟨x, y₁, hx, hy₁, hxy, hc⟩ := exists_common_sector hv hp₁.1 hq₂.1
    (ep₁ ▸ Sym2.mem_mk_left _ _) (eq₂ ▸ Sym2.mem_mk_right _ _) (nE hp₁ hq₂ (ne ep₁ eq₂))
  obtain ⟨hxy, ex, ey₁⟩ : Across v x y₁ ∧ edge F.vertex x = edge F.vertex y ∧
      edge F.vertex y₁ = edge F.vertex p₁ := by
    rcases hc with ⟨e, e'⟩ | ⟨e, e'⟩
    · have hA : Across v x y₁ :=
        .of_isBinding ((isBinding_congr e).2 hp₁.1) ((isBinding_congr e').2 hq₂.1) hx hy₁ hxy
      have h1 := eq_of_tail_eq hp₁ e (hx.trans ep₁.symm)
      subst h1
      have h2 := hA.right_unique hy₂
      subst h2
      exact absurd (ey₂.symm.trans e') (nE hp₂ hq₂ (ne ep₂ eq₂))
    · exact ⟨.of_isBinding ((isBinding_congr e).2 hq₂.1) ((isBinding_congr e').2 hp₁.1) hx hy₁ hxy,
        e, e'⟩
  have hxw : x = w₂ := by
    rcases aq₂ x ex with h | h | h
    · exact absurd h (ne hx eq₂)
    · subst h
      have h2 := hxy.right_unique hu₂
      subst h2
      exact absurd ey₁.symm (nE hp₁ hq₁ (ne ep₁ eq₁))
    · exact h
  subst hxw
  obtain ⟨z₁, ez₁, hz₁, hzy, lp₁, tp₁, -⟩ := exists_other_thin hp₁ ey₁ (ne ep₁ hy₁).symm
  -- across the other thin side at `p₁` lies a thin side at `q₁`
  have hz₁v : head F.vertex z₁ = v := by
    rcases ends_of_edge_eq ez₁ with ⟨h, -⟩ | ⟨-, h⟩
    · exact absurd (eq_of_tail_eq hp₁ ez₁ h) hz₁
    · exact h.trans ep₁
  obtain ⟨x₁, hx₁⟩ := exists_across' (not_isRegular_of_isBinding ((isBinding_congr ez₁).2 hp₁.1))
  rw [hz₁v] at hx₁
  have ex₁ : edge F.vertex x₁ = edge F.vertex q₁ := by
    obtain ⟨r, hr, e⟩ := exists_thick_along (v := v) (hv.isBinding hx₁.mem_start hx₁.start_side)
      hx₁.mem_start
    rcases hall r hr with rfl | rfl | rfl | rfl
    · exact absurd (e.trans ez₁.symm) hx₁.edge_ne
    · have h1 := eq_of_tail_eq hp₂ e (hx₁.tail_eq.trans ep₂.symm)
      subst h1
      exact absurd (hx₁.right_unique hy ▸ ez₁.symm) (nE hp₁ hq₂ (ne ep₁ eq₂))
    · exact e
    · rcases aq₂ x₁ e with h | h | h
      · exact absurd h (ne hx₁.tail_eq eq₂)
      · subst h
        exact absurd (hx₁.right_unique hu₂ ▸ ez₁.symm) (nE hp₁ hq₁ (ne ep₁ eq₁))
      · subst h
        exact absurd (hx₁.right_unique hxy) hzy
  obtain ⟨w₁, -, -, -, lq₁, tq₁, -⟩ := exists_other_thin hq₁ ex₁ (ne hx₁.tail_eq eq₁)
  have h1 := hy₂.label_eq
  have h2 := hu₂.label_eq
  have h3 := hy.label_eq
  have h4 := hxy.label_eq
  have h5 := hx₁.label_eq
  refine ⟨label y₁, label z₁, label z₂, tp₁, ?_, ?_, ?_⟩
  · rw [show label y₁ + label z₁ = label y₂ by omega]
    exact tp₂
  · rw [← h5, show label z₂ = label w₁ by omega]
    exact tq₁
  · rw [← h4, show label z₁ + label z₂ = label u₂ by omega]
    exact tq₂.symm

/-- **The labels at a singular point** are those of the local model. -/
theorem exists_hasLabels {v : α} (hv : IsInner F v) (h : (F.thickAt v).card = 4) :
    ∃ a b c, HasLabels F v a b c := by
  classical
  have h1 := card_starting_eq hv
  have h2 := card_thickAt_eq (F := F) v
  obtain ⟨p₁, p₂, hp, hpe⟩ := Finset.card_eq_two.1
    (show ((F.thickAt v).filter fun s => tail F.vertex s = v).card = 2 by omega)
  obtain ⟨q₁, q₂, hq, hqe⟩ := Finset.card_eq_two.1
    (show ((F.thickAt v).filter fun s => head F.vertex s = v).card = 2 by omega)
  have memP : ∀ p, p = p₁ ∨ p = p₂ → p ∈ F.thickAt v ∧ tail F.vertex p = v := fun p h => by
    have : p ∈ ({p₁, p₂} : Finset F.Side) := by simpa using h
    rw [← hpe] at this
    exact Finset.mem_filter.1 this
  have memQ : ∀ q, q = q₁ ∨ q = q₂ → q ∈ F.thickAt v ∧ head F.vertex q = v := fun q h => by
    have : q ∈ ({q₁, q₂} : Finset F.Side) := by simpa using h
    rw [← hqe] at this
    exact Finset.mem_filter.1 this
  have hall : ∀ s ∈ F.thickAt v, s = p₁ ∨ s = p₂ ∨ s = q₁ ∨ s = q₂ := fun s hs => by
    rcases Sym2.mem_iff.1 (mem_thickAt.1 hs).1 with e | e
    · have : s ∈ ({p₁, p₂} : Finset F.Side) := hpe ▸ Finset.mem_filter.2 ⟨hs, e.symm⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      tauto
    · have : s ∈ ({q₁, q₂} : Finset F.Side) := hqe ▸ Finset.mem_filter.2 ⟨hs, e.symm⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      tauto
  obtain ⟨a₁, ep₁⟩ := memP p₁ (Or.inl rfl)
  obtain ⟨a₂, ep₂⟩ := memP p₂ (Or.inr rfl)
  obtain ⟨b₁, eq₁⟩ := memQ q₁ (Or.inl rfl)
  obtain ⟨b₂, eq₂⟩ := memQ q₂ (Or.inr rfl)
  have hset : F.thickAt v = {p₁, p₂, q₁, q₂} := by
    ext s
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨hall s, by rintro (rfl | rfl | rfl | rfl) <;> assumption⟩
  have t₁ := (mem_thickAt.1 a₁).2
  have t₂ := (mem_thickAt.1 a₂).2
  have u₁ := (mem_thickAt.1 b₁).2
  have u₂ := (mem_thickAt.1 b₂).2
  -- the sector between the two bindings whose thick sides start at `v`, and that between the others
  obtain ⟨x, y, hx, hy, hxy, hc⟩ := exists_common_sector hv t₁.1 t₂.1
    (ep₁ ▸ Sym2.mem_mk_left _ _) (ep₂ ▸ Sym2.mem_mk_left _ _) fun e => hp (eq_of_thick t₁ t₂ e)
  obtain ⟨x', y', hx', hy', hxy', hc'⟩ := exists_common_sector hv u₁.1 u₂.1
    (eq₁ ▸ Sym2.mem_mk_right _ _) (eq₂ ▸ Sym2.mem_mk_right _ _) fun e => hq (eq_of_thick u₁ u₂ e)
  have hA : Across v x y := by
    rcases hc with ⟨e, e'⟩ | ⟨e, e'⟩
    · exact .of_isBinding ((isBinding_congr e).2 t₁.1) ((isBinding_congr e').2 t₂.1) hx hy hxy
    · exact .of_isBinding ((isBinding_congr e).2 t₂.1) ((isBinding_congr e').2 t₁.1) hx hy hxy
  have hA' : Across v x' y' := by
    rcases hc' with ⟨e, e'⟩ | ⟨e, e'⟩
    · exact .of_isBinding ((isBinding_congr e).2 u₁.1) ((isBinding_congr e').2 u₂.1) hx' hy' hxy'
    · exact .of_isBinding ((isBinding_congr e).2 u₂.1) ((isBinding_congr e').2 u₁.1) hx' hy' hxy'
  rcases hc with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rcases hc' with ⟨f, f'⟩ | ⟨f, f'⟩
  · have h1 := eq_of_tail_eq t₁ e (hx.trans ep₁.symm)
    have h2 := eq_of_head_eq u₂ f' (hy'.trans eq₂.symm)
    subst h1 h2
    obtain ⟨a, b, c, k⟩ := exists_labels_of_across hv t₁ t₂ u₂ u₁ ep₁ ep₂ eq₂ eq₁ hq.symm
      (fun s hs => by have := hall s hs; tauto) hA e' hA' f
    exact ⟨a, b, c, _, _, _, _, hset.trans (by ext; simp; tauto), k⟩
  · have h1 := eq_of_tail_eq t₁ e (hx.trans ep₁.symm)
    have h2 := eq_of_head_eq u₁ f' (hy'.trans eq₁.symm)
    subst h1 h2
    obtain ⟨a, b, c, k⟩ := exists_labels_of_across hv t₁ t₂ u₁ u₂ ep₁ ep₂ eq₁ eq₂ hq
      hall hA e' hA' f
    exact ⟨a, b, c, _, _, _, _, hset, k⟩
  · have h1 := eq_of_tail_eq t₂ e (hx.trans ep₂.symm)
    have h2 := eq_of_head_eq u₂ f' (hy'.trans eq₂.symm)
    subst h1 h2
    obtain ⟨a, b, c, k⟩ := exists_labels_of_across hv t₂ t₁ u₂ u₁ ep₂ ep₁ eq₂ eq₁ hq.symm
      (fun s hs => by have := hall s hs; tauto) hA e' hA' f
    exact ⟨a, b, c, _, _, _, _, hset.trans (by ext; simp; tauto), k⟩
  · have h1 := eq_of_tail_eq t₂ e (hx.trans ep₂.symm)
    have h2 := eq_of_head_eq u₁ f' (hy'.trans eq₁.symm)
    subst h1 h2
    obtain ⟨a, b, c, k⟩ := exists_labels_of_across hv t₂ t₁ u₁ u₂ ep₂ ep₁ eq₁ eq₂ hq
      (fun s hs => by have := hall s hs; tauto) hA e' hA' f
    exact ⟨a, b, c, _, _, _, _, hset.trans (by ext; simp; tauto), k⟩

end Checks.FoamDegree
