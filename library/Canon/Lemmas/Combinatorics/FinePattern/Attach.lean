/-
Attaching fine patterns to a pattern along their boundary.
-/
import Canon.Lemmas.Combinatorics.FinePattern.Boundary

/-!
# Attaching fine patterns along boundary lines

`G` is the adjacency graph of the faces of a pattern and `H` that of fine patterns on new
surfaces, with boundary `b : X → P`. The label `l x` is the old face along the boundary edge from
`x`, so a new boundary face `b x` touches the old faces `l (σ⁻¹ x)` and `l x`. The attached graph
on `T ⊕ P` is the adjacency graph of the refined pattern.

If consecutive labels are equal or adjacent, label changes are never consecutive, and no label
comes back at once after a change, then every induced square of the attached graph is a square
of `G`, every four pairwise adjacent vertices lie in `G`, and a triangle that is not one of `G` or
`H` is a new corner: a boundary vertex at a change of label with the two labels, or two
consecutive boundary vertices with the label between them.

## Main results

* `FinePattern.attach_square`, `FinePattern.attach_squareFree`,
  `FinePattern.attach_cliqueFree_four`.
* `FinePattern.attach_corner`, `FinePattern.attach_junction`: the new triangles.
* `FinePattern.IsLabelling.double`: labellings subdivide.
-/

universe u v w

namespace FinePattern

variable {T : Type v} {P : Type u} {X : Type w}

/-- Labels of boundary edges by old faces, such that they can be attached. -/
structure IsLabelling (G : SimpleGraph T) (σ : Equiv.Perm X) (l : X → T) : Prop where
  /-- Labels of consecutive edges are equal or adjacent. -/
  eq_or_adj : ∀ x, l x = l (σ x) ∨ G.Adj (l x) (l (σ x))
  /-- Changes of label are not consecutive. -/
  gap : ∀ x, l x ≠ l (σ x) → l (σ x) = l (σ (σ x))
  /-- A label does not come back at once. -/
  no_return : ∀ x, l x ≠ l (σ x) → l (σ (σ x)) ≠ l (σ (σ (σ x))) → l x ≠ l (σ (σ (σ x)))

/-- The old faces touched by a new boundary face. -/
def Touches (b : X → P) (σ : Equiv.Perm X) (l : X → T) (p : P) (t : T) : Prop :=
  ∃ x, b (σ x) = p ∧ (t = l x ∨ t = l (σ x))

/-- The adjacency graph of the refined pattern. -/
def attach (G : SimpleGraph T) (H : SimpleGraph P) (b : X → P) (σ : Equiv.Perm X) (l : X → T) :
    SimpleGraph (T ⊕ P) where
  Adj
    | .inl s, .inl t => G.Adj s t
    | .inr p, .inr q => H.Adj p q
    | .inl t, .inr p => Touches b σ l p t
    | .inr p, .inl t => Touches b σ l p t
  symm := ⟨by rintro (s | p) (t | q) h <;> first | exact h.symm | exact h⟩
  loopless := ⟨by rintro (s | p) h <;> exact h.ne rfl⟩

section

variable {G : SimpleGraph T} {H : SimpleGraph P} {b : X → P} {σ : Equiv.Perm X} {l : X → T}

@[simp] theorem attach_inl_inl {s t : T} :
    (attach G H b σ l).Adj (.inl s) (.inl t) ↔ G.Adj s t := Iff.rfl

@[simp] theorem attach_inr_inr {p q : P} :
    (attach G H b σ l).Adj (.inr p) (.inr q) ↔ H.Adj p q := Iff.rfl

@[simp] theorem attach_inl_inr {t : T} {p : P} :
    (attach G H b σ l).Adj (.inl t) (.inr p) ↔ Touches b σ l p t := Iff.rfl

@[simp] theorem attach_inr_inl {t : T} {p : P} :
    (attach G H b σ l).Adj (.inr p) (.inl t) ↔ Touches b σ l p t := Iff.rfl

theorem Touches.mem_range {p : P} {t : T} (h : Touches b σ l p t) : p ∈ Set.range b :=
  h.elim fun x hx => ⟨σ x, hx.1⟩

theorem touches_apply_iff (hb : Function.Injective b) {x : X} {t : T} :
    Touches b σ l (b (σ x)) t ↔ t = l x ∨ t = l (σ x) :=
  ⟨fun ⟨_, hy, h⟩ => σ.injective (hb hy) ▸ h, fun h => ⟨x, rfl, h⟩⟩

/-- Two old faces touched by one new face are equal or adjacent. -/
theorem Touches.eq_or_adj (hb : Function.Injective b) (hl : IsLabelling G σ l) {p : P} {s t : T}
    (hs : Touches b σ l p s) (ht : Touches b σ l p t) : s = t ∨ G.Adj s t := by
  obtain ⟨x, rfl, hs⟩ := hs
  rw [touches_apply_iff hb] at ht
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · exact .inl rfl
  · exact hl.eq_or_adj x
  · exact (hl.eq_or_adj x).imp Eq.symm fun h => h.symm
  · exact .inl rfl

/-- A new face touches at most two old faces. -/
theorem Touches.eq_of_three (hb : Function.Injective b) {p : P} {r s t : T}
    (hr : Touches b σ l p r) (hs : Touches b σ l p s) (ht : Touches b σ l p t) :
    r = s ∨ r = t ∨ s = t := by
  obtain ⟨x, rfl, hr⟩ := hr
  rw [touches_apply_iff hb] at hs ht
  grind

/-- Where two old faces meet, only one new face touches both. -/
theorem not_touches_both (hH : IsInducedBoundary H b σ) (hl : IsLabelling G σ l) {p q : P}
    {s t : T} (hpq : H.Adj p q) (hst : s ≠ t) (hps : Touches b σ l p s)
    (hpt : Touches b σ l p t) (hqs : Touches b σ l q s) (hqt : Touches b σ l q t) : False := by
  obtain ⟨x, rfl, hps⟩ := hps
  obtain ⟨y, rfl, hqs⟩ := hqs
  rw [touches_apply_iff hH.injective] at hpt hqt
  rcases (hH.adj_iff _ _).1 hpq with e | e <;> have e' := σ.injective e <;> subst e'
  · have := hl.gap x
    grind
  · have := hl.gap y
    grind

/-- Two adjacent new faces touching two old faces: a diagonal. -/
theorem touches_diagonal (hH : IsInducedBoundary H b σ) (hl : IsLabelling G σ l) {p q : P}
    {s t : T} (hpq : H.Adj p q) (hps : Touches b σ l p s) (hqt : Touches b σ l q t) :
    Touches b σ l p t ∨ Touches b σ l q s := by
  obtain ⟨x, rfl, hps⟩ := hps
  obtain ⟨y, rfl, hqt⟩ := hqt
  rw [touches_apply_iff hH.injective, touches_apply_iff hH.injective]
  rcases (hH.adj_iff _ _).1 hpq with e | e <;> have e' := σ.injective e <;> subst e'
  · have := hl.gap x
    grind
  · have := hl.gap y
    grind

/-- Two nonadjacent new faces that touch one old face: a common neighbour touches it too. -/
theorem touches_middle (hH : IsConvexBoundary H b σ) (hl : IsLabelling G σ l) {p q r : P} {t : T}
    (hpr : p ≠ r) (hn : ¬H.Adj p r) (hpq : H.Adj p q) (hrq : H.Adj r q)
    (hp : Touches b σ l p t) (hr : Touches b σ l r t) : Touches b σ l q t := by
  obtain ⟨x, rfl, hp⟩ := hp
  obtain ⟨z, rfl, hr⟩ := hr
  obtain ⟨y', rfl⟩ := hH.mem_range _ _ q (fun e => hpr (congrArg b e)) hn hpq hrq
  obtain ⟨y, rfl⟩ := σ.surjective y'
  rw [touches_apply_iff hH.injective]
  rcases (hH.adj_iff _ _).1 hpq with e | e <;> rcases (hH.adj_iff _ _).1 hrq with f | f <;>
    have e' := σ.injective e <;> have f' := σ.injective f
  · exact absurd (congrArg b (e'.symm.trans f')) hpr
  · subst e' f'
    have := hl.gap x
    have := hl.gap (σ x)
    have := hl.no_return x
    grind
  · subst f' e'
    have := hl.gap z
    have := hl.gap (σ z)
    have := hl.no_return z
    grind
  · exact absurd (congrArg (fun a => b (σ a)) (e'.trans f'.symm)) hpr

/-- The induced squares of the attached graph are those of the old graph. -/
theorem attach_square (hH : IsConvexBoundary H b σ) (hHs : H.SquareFree)
    (hl : IsLabelling G σ l) {a c d e : T ⊕ P} (h₁ : (attach G H b σ l).Adj a c)
    (h₂ : (attach G H b σ l).Adj c d) (h₃ : (attach G H b σ l).Adj d e)
    (h₄ : (attach G H b σ l).Adj e a) (had : a ≠ d) (hce : c ≠ e)
    (n₁ : ¬(attach G H b σ l).Adj a d) (n₂ : ¬(attach G H b σ l).Adj c e) :
    ∃ s t u w : T, a = .inl s ∧ c = .inl t ∧ d = .inl u ∧ e = .inl w := by
  have hb := hH.injective
  have hI := hH.toIsInducedBoundary
  rcases a with a | a <;> rcases c with c | c <;> rcases d with d | d <;> rcases e with e | e <;>
    simp only [attach_inl_inl, attach_inr_inr, attach_inl_inr, attach_inr_inl, ne_eq,
      Sum.inl.injEq, Sum.inr.injEq] at h₁ h₂ h₃ h₄ n₁ n₂ had hce <;>
    first
      | exact ⟨a, c, d, e, rfl, rfl, rfl, rfl⟩
      | exact absurd (hHs h₁ h₂ h₃ h₄ had hce) (by tauto)
      | exfalso
  all_goals
    first
      | (have := h₁.eq_or_adj hb hl h₂; tauto)
      | (have := h₂.eq_or_adj hb hl h₃; tauto)
      | (have := h₃.eq_or_adj hb hl h₄; tauto)
      | (have := h₄.eq_or_adj hb hl h₁; tauto)
      | (have := touches_diagonal hI hl h₁ h₄ h₂; tauto)
      | (have := touches_diagonal hI hl h₂ h₁ h₃; tauto)
      | (have := touches_diagonal hI hl h₃ h₂ h₄; tauto)
      | (have := touches_diagonal hI hl h₄ h₃ h₁; tauto)
      | (have := touches_middle hH hl had n₁ h₁ h₂.symm h₄ h₃; tauto)
      | (have := touches_middle hH hl had n₁ h₄.symm h₃ h₁ h₂; tauto)
      | (have := touches_middle hH hl hce n₂ h₁.symm h₄ h₂ h₃; tauto)
      | (have := touches_middle hH hl hce n₂ h₂ h₃.symm h₁ h₄; tauto)

/-- A pattern without empty squares stays so. -/
theorem attach_squareFree (hH : IsConvexBoundary H b σ) (hHs : H.SquareFree)
    (hl : IsLabelling G σ l) (hG : G.SquareFree) : (attach G H b σ l).SquareFree := by
  intro a c d e h₁ h₂ h₃ h₄ had hce
  by_contra hn
  rw [not_or] at hn
  obtain ⟨s, t, u, w, rfl, rfl, rfl, rfl⟩ :=
    attach_square hH hHs hl h₁ h₂ h₃ h₄ had hce hn.1 hn.2
  exact (hG h₁ h₂ h₃ h₄ (fun e' => had (congrArg Sum.inl e'))
    (fun e' => hce (congrArg Sum.inl e'))).elim hn.1 hn.2

/-- No three pairwise adjacent new faces touch one old face. -/
theorem not_touches_triangle (hH : IsInducedBoundary H b σ) {p q r : P} {t : T}
    (hpq : H.Adj p q) (hqr : H.Adj q r) (hpr : H.Adj p r) (hp : Touches b σ l p t)
    (hq : Touches b σ l q t) (hr : Touches b σ l r t) : False := by
  obtain ⟨x, rfl⟩ := hp.mem_range
  obtain ⟨y, rfl⟩ := hq.mem_range
  obtain ⟨z, rfl⟩ := hr.mem_range
  have hx := hH.apply_ne x
  have hx₂ := hH.apply_apply_ne x
  have hx₃ := hH.apply_apply_apply_ne x
  have hz := hH.apply_apply_apply_ne z
  have hy := hH.apply_apply_apply_ne y
  have hp := hH.apply_ne y
  have hq := hH.apply_apply_ne y
  rw [hH.adj_iff] at hpq hqr hpr
  grind [Equiv.apply_eq_iff_eq]

private theorem not_adjacent_four {α : Type*} {K : SimpleGraph α} (hK : K.CliqueFree 4)
    {a c d e : α} (k₁ : K.Adj a c) (k₂ : K.Adj a d) (k₃ : K.Adj a e) (k₄ : K.Adj c d)
    (k₅ : K.Adj c e) (k₆ : K.Adj d e) : False := by
  classical
  refine hK {a, c, d, e} ⟨?_, Finset.card_eq_four.2
    ⟨a, c, d, e, k₁.ne, k₂.ne, k₃.ne, k₄.ne, k₅.ne, k₆.ne, rfl⟩⟩
  simp [SimpleGraph.isClique_insert, k₁, k₂, k₃, k₄, k₅, k₆]

/-- Four pairwise adjacent faces of the refined pattern lie in the old one; the labels need only
be a labelling for some adjacency `R`. -/
theorem attach_cliqueFree_four {R : SimpleGraph T} (hH : IsInducedBoundary H b σ)
    (hHc : H.CliqueFree 4) (hl : IsLabelling R σ l) (hG : G.CliqueFree 4) :
    (attach G H b σ l).CliqueFree 4 := by
  classical
  intro s hs
  obtain ⟨a, c, d, e, hac, had, hae, hcd, hce, hde, rfl⟩ := Finset.card_eq_four.1 hs.2
  have h₁ := hs.1 (by simp) (by simp) hac
  have h₂ := hs.1 (by simp) (by simp) had
  have h₃ := hs.1 (by simp) (by simp) hae
  have h₄ := hs.1 (by simp) (by simp) hcd
  have h₅ := hs.1 (by simp) (by simp) hce
  have h₆ := hs.1 (by simp) (by simp) hde
  have hb := hH.injective
  rcases a with a | a <;> rcases c with c | c <;> rcases d with d | d <;> rcases e with e | e <;>
    simp only [attach_inl_inl, attach_inr_inr, attach_inl_inr, attach_inr_inl, ne_eq,
      Sum.inl.injEq, Sum.inr.injEq] at h₁ h₂ h₃ h₄ h₅ h₆ hac had hae hcd hce hde <;>
    first
      | exact not_adjacent_four hG h₁ h₂ h₃ h₄ h₅ h₆
      | exact not_adjacent_four hHc h₁ h₂ h₃ h₄ h₅ h₆
      | grind [Touches.eq_of_three, not_touches_both, not_touches_triangle, SimpleGraph.Adj.symm]

/-- The corner where a new surface crosses an old edge: a new face and the two labels at a
change. -/
theorem attach_corner (hH : IsInducedBoundary H b σ) {p : P} {s t : T}
    (hst : s ≠ t) (hs : Touches b σ l p s) (ht : Touches b σ l p t) :
    ∃ x, p = b (σ x) ∧ l x ≠ l (σ x) ∧
      ((s = l x ∧ t = l (σ x)) ∨ (t = l x ∧ s = l (σ x))) := by
  obtain ⟨x, rfl, hs⟩ := hs
  rw [touches_apply_iff hH.injective] at ht
  exact ⟨x, rfl, by grind⟩

/-- The corner on the boundary between two new faces: they are consecutive and the old face is
the label between them. -/
theorem attach_junction (hH : IsInducedBoundary H b σ) (hl : IsLabelling G σ l) {p q : P} {t : T}
    (hpq : H.Adj p q) (hp : Touches b σ l p t) (hq : Touches b σ l q t) :
    ∃ x, ((p = b x ∧ q = b (σ x)) ∨ (q = b x ∧ p = b (σ x))) ∧ t = l x := by
  obtain ⟨x, rfl, hp⟩ := hp
  obtain ⟨y, rfl, hq⟩ := hq
  rcases (hH.adj_iff _ _).1 hpq with e | e <;> have e' := σ.injective e <;> subst e'
  · refine ⟨σ x, .inl ⟨rfl, rfl⟩, ?_⟩
    have := hl.gap x
    grind
  · refine ⟨σ y, .inr ⟨rfl, rfl⟩, ?_⟩
    have := hl.gap y
    grind

/-- Labels are carried to the subdivided boundary. -/
theorem IsLabelling.double (hadj : ∀ x, l x = l (σ x) ∨ G.Adj (l x) (l (σ x)))
    (hback : ∀ x, l x ≠ l (σ x) → l (σ x) ≠ l (σ (σ x)) → l x ≠ l (σ (σ x))) :
    IsLabelling G (doublePerm σ) (l ∘ Prod.fst) where
  eq_or_adj := by rintro ⟨x, _ | _⟩ <;> simp [hadj x]
  gap := by rintro ⟨x, _ | _⟩ <;> simp
  no_return := by rintro ⟨x, _ | _⟩ <;> simp <;> exact hback x

end

end FinePattern
