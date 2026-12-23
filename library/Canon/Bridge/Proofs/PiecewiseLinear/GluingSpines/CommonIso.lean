/-
Two special polyhedra from which one gluing is read.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.ClassNames
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.LineLengths
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.SkeletonMap

/-!
# A gluing determines its polyhedron

When the lines of two readings of one gluing have equal lengths, the places on the lines, and the
wings carried along them, coincide in one polyhedron exactly when they coincide in the other, as
this depends on the gluing and the lengths alone.  So the skeletons match; as every length can be
had in a subdivision and all regions are discs, two special polyhedra from which one gluing is
read are matched by a piecewise affine bijection.

## Main results

* `Canon.GluingSpines.IsWingSystem.exists_skeletonMatching`: lines of equal lengths match.
* `Canon.GluingSpines.exists_bijOn_of_isReading`: two polyhedra with one gluing.
-/

noncomputable section

open Set Geometry
open Canon.Ends

namespace Canon.GluingSpines

/-- Two families which identify the same labels have ranges in bijection. -/
theorem exists_bijOn_of_eq_iff {ι α β : Type*} [Nonempty β] (A : ι → α) (B : ι → β) (S : Set ι)
    (h : ∀ s ∈ S, ∀ t ∈ S, (A s = A t ↔ B s = B t)) :
    ∃ f : α → β, BijOn f (A '' S) (B '' S) ∧ ∀ s ∈ S, f (A s) = B s := by
  classical
  let f : α → β := fun a ↦
    if ha : ∃ s ∈ S, A s = a then B ha.choose else Classical.arbitrary β
  have hf : ∀ s ∈ S, f (A s) = B s := fun s hs ↦ by
    have ha : ∃ t ∈ S, A t = A s := ⟨s, hs, rfl⟩
    simp only [f, dif_pos ha]
    exact (h _ ha.choose_spec.1 s hs).1 ha.choose_spec.2
  refine ⟨f, ⟨?_, ?_, ?_⟩, hf⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨s, hs, (hf s hs).symm⟩
  · rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ e
    rw [hf s hs, hf t ht] at e
    exact (h s hs t ht).2 e
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨A s, mem_image_of_mem A hs, hf s hs⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {L : SimplicialComplex ℝ E} {σ : Type} {g : TetrahedralGluing σ} {η : σ → E}
  {germ : σ → Fin 4 → E} {k : σ × Fin 4 → ℕ} {v : σ × Fin 4 → ℕ → E}
  {T : σ × Fin 4 → Fin 4 → ℕ → Finset E}

/-- A place on the line of a face at one of the two ends, the node of the tetrahedron `t`. -/
def EndAt (g : TetrahedralGluing σ) (k : σ × Fin 4 → ℕ) (p : (σ × Fin 4) × ℕ) (t : σ) : Prop :=
  p.2 = 0 ∧ p.1.1 = t ∨ p.2 = k p.1 ∧ (g.partner p.1).1 = t

/-- Places on lines that are one point in every reading with these lengths. -/
def SamePoint (g : TetrahedralGluing σ) (k : σ × Fin 4 → ℕ) (p q : (σ × Fin 4) × ℕ) : Prop :=
  (∃ t, EndAt g k p t ∧ EndAt g k q t) ∨ p = q ∨ q.1 = g.partner p.1 ∧ q.2 + p.2 = k p.1

/-- Wings on lines that are one wing in every reading with these lengths. -/
def SameWing (g : TetrahedralGluing σ) (k : σ × Fin 4 → ℕ)
    (p q : (σ × Fin 4) × Fin 4 × ℕ) : Prop :=
  p = q ∨ q.1 = g.partner p.1 ∧ q.2.1 = g.vertexMap p.1 p.2.1 ∧ q.2.2 + p.2.2 + 1 = k p.1

/-- Wings at one point on lines that are on one arc of its link in every reading. -/
def SameArc (g : TetrahedralGluing σ) (x : σ × Fin 4) (b : Fin 4) (i : ℕ) (y : σ × Fin 4)
    (c : Fin 4) : Prop :=
  i = 0 ∧ ({x.2, b} : Set (Fin 4)) = {y.2, c} ∨
    0 < i ∧ (x = y ∧ b = c ∨ y = g.partner x ∧ g.vertexMap y c = b)

/-- The vertex map takes no other vertex to the face opposite. -/
theorem vertexMap_ne_partner (g : TetrahedralGluing σ) {x : σ × Fin 4} {b : Fin 4}
    (hb : b ≠ x.2) : g.vertexMap x b ≠ (g.partner x).2 := fun e ↦
  hb ((g.vertexMap x).injective (e.trans (g.vertexMap_self x).symm))

variable (hL : IsSpineComplex L)

namespace IsLineSystem

variable (h : IsLineSystem hL.finite g η germ k v)
include h

/-- A place at an end is a node. -/
theorem eq_node {x : σ × Fin 4} {i : ℕ} {t : σ} (ht : EndAt g k (x, i) t) : v x i = η t := by
  rcases ht with ⟨hi, ht⟩ | ⟨hi, ht⟩ <;> dsimp only at hi ht <;> subst hi ht
  · exact h.start x
  · obtain ⟨-, hm⟩ := h.partner hL x
    rw [← h.start, hm 0 (Nat.zero_le _), Nat.sub_zero]

/-- Two places are one point exactly when the gluing and the lengths say so. -/
theorem vertex_eq_iff {x y : σ × Fin 4} {i j : ℕ} (hi : i ≤ k x) (hj : j ≤ k y) :
    v x i = v y j ↔ SamePoint g k (x, i) (y, j) := by
  refine ⟨fun e ↦ ?_, ?_⟩
  · have hend : ∀ z l, l ≤ k z → v z l ∈ nodes hL.finite → ∃ t, EndAt g k (z, l) t :=
      fun z l hl hn ↦ by
        by_cases h0 : l = 0
        · exact ⟨z.1, .inl ⟨h0, rfl⟩⟩
        by_cases hk : l = k z
        · exact ⟨(g.partner z).1, .inr ⟨hk, rfl⟩⟩
        · exact absurd hn ((h.line z).inner l (by omega) (by omega))
    by_cases hn : v x i ∈ nodes hL.finite
    · obtain ⟨t, ht⟩ := hend x i hi hn
      obtain ⟨t', ht'⟩ := hend y j hj (e ▸ hn)
      have := h.reading.node_bijOn.injOn (mem_univ t) (mem_univ t')
        (by rw [← h.eq_node hL ht, ← h.eq_node hL ht', e])
      exact .inl ⟨t, ht, this ▸ ht'⟩
    · have h0 : 0 < i := Nat.pos_of_ne_zero fun e0 ↦ hn (e0 ▸ (h.line x).first)
      have hi' : i < k x := lt_of_le_of_ne hi fun e0 ↦ hn (e0 ▸ (h.line x).last)
      have hj0 : 0 < j := Nat.pos_of_ne_zero fun e0 ↦ hn (e ▸ e0 ▸ (h.line y).first)
      have hj' : j < k y := lt_of_le_of_ne hj fun e0 ↦ hn (e ▸ e0 ▸ (h.line y).last)
      rcases (h.line y).eq_neighbour hL hj0 hj' (e ▸ (h.line x).edge i hi') with e1 | e1
      · obtain ⟨hy, hk⟩ := h.eq_of_back hL hi' (show j - 1 < k y by omega)
          (by rw [Nat.sub_add_cancel hj0, e]) e1
        exact .inr (.inr ⟨hy, show j + i = k x by omega⟩)
      · obtain ⟨rfl, rfl⟩ := h.eq_of_dir hL hi' hj' e e1
        exact .inr (.inl rfl)
  · rintro (⟨t, ht, ht'⟩ | hp | ⟨hy, hk⟩)
    · rw [h.eq_node hL ht, h.eq_node hL ht']
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hp
      rfl
    · dsimp only at hy hk
      obtain ⟨-, hm⟩ := h.partner hL x
      rw [hy, hm j (by omega)]
      exact congrArg (v x) (by omega)

/-- The singular vertices are the places on the lines. -/
theorem singularVertices_eq [FiniteDimensional ℝ E] (hfull : IsFullSingular hL.finite)
    (hspec : IsSpecialPolyhedron L.space) : singularVertices hL.finite =
      (fun p : (σ × Fin 4) × ℕ ↦ v p.1 p.2) '' {p | p.2 ≤ k p.1} := by
  refine Subset.antisymm (fun q hq ↦ ?_) ?_
  · obtain ⟨-, -, -, e, -, he, -, hqe, -, -⟩ := exists_two_edges hL hfull hq
    obtain ⟨x, i, hi, rfl⟩ := h.exists_index hL hspec he
    simp only [Finset.mem_insert, Finset.mem_singleton] at hqe
    rcases hqe with rfl | rfl
    · exact ⟨(x, i), hi.le, rfl⟩
    · exact ⟨(x, i + 1), hi, rfl⟩
  · rintro _ ⟨⟨x, i⟩, hi, rfl⟩
    rcases (show i ≤ k x from hi).eq_or_lt with e | hi
    · subst e
      have he := (h.line x).edge (k x - 1) (by have := (h.line x).pos; omega)
      rw [Nat.sub_add_cancel (h.line x).pos] at he
      exact mem_singularVertices hL he (by simp)
    · exact mem_singularVertices hL ((h.line x).edge i hi) (by simp)

end IsLineSystem

/-- The wings carried along the lines of a reading, by the faces they lead to. -/
structure IsWingSystem (hK : L.faces.Finite) (g : TetrahedralGluing σ) (η : σ → E)
    (germ : σ → Fin 4 → E) (k : σ × Fin 4 → ℕ) (v : σ × Fin 4 → ℕ → E)
    (T : σ × Fin 4 → Fin 4 → ℕ → Finset E) : Prop where
  /-- The lines are those of the reading. -/
  lines : IsLineSystem hK g η germ k v
  /-- A line starts with the wing towards the face. -/
  start : ∀ x b, b ≠ x.2 → IsWingAt hK η germ x.1 x.2 b (T x b 0)
  /-- It has a wing on each edge. -/
  mem : ∀ x b, b ≠ x.2 → ∀ i, i < k x → T x b i ∈ trianglesAt hK {v x i, v x (i + 1)}
  /-- Consecutive wings are on one arc. -/
  step : ∀ x b, b ≠ x.2 → ∀ i, i + 1 < k x →
    ArcLinked (linkEdges hK (v x (i + 1))) ((T x b i).erase (v x (i + 1)))
      ((T x b (i + 1)).erase (v x (i + 1)))

/-- The lines of a reading carry wings. -/
theorem exists_isWingSystem (h : IsLineSystem hL.finite g η germ k v) :
    ∃ T, IsWingSystem hL.finite g η germ k v T := by
  have hex : ∀ x b, ∃ T : ℕ → Finset E, b ≠ x.2 → IsWingAt hL.finite η germ x.1 x.2 b (T 0) ∧
      (∀ i, i < k x → T i ∈ trianglesAt hL.finite {v x i, v x (i + 1)}) ∧
      ∀ i, i + 1 < k x → ArcLinked (linkEdges hL.finite (v x (i + 1)))
        ((T i).erase (v x (i + 1))) ((T (i + 1)).erase (v x (i + 1))) := fun x b ↦ by
    by_cases hb : b = x.2
    · exact ⟨fun _ ↦ ∅, fun hb' ↦ absurd hb hb'⟩
    obtain ⟨τ, hτ, -⟩ := existsUnique_isWingAt hL h.reading.node_bijOn h.reading.germ_bijOn x.1
      (Ne.symm hb)
    obtain ⟨T, hT0, hT, hstep⟩ := (h.line x).exists_wings hL
      (show τ ∈ trianglesAt hL.finite {v x 0, v x 1} by rw [h.start, h.second]; exact hτ.1)
    exact ⟨T, fun _ ↦ ⟨hT0.symm ▸ hτ, hT, hstep⟩⟩
  choose T hT using hex
  exact ⟨T, h, fun x b hb ↦ (hT x b hb).1, fun x b hb ↦ (hT x b hb).2.1,
    fun x b hb ↦ (hT x b hb).2.2⟩

namespace IsWingSystem

variable (h : IsWingSystem hL.finite g η germ k v T)
include h

/-- The wings of a line are linked to the first. -/
theorem linked {x : σ × Fin 4} {b : Fin 4} (hb : b ≠ x.2) {i : ℕ} (hi : i < k x) :
    WingLinked hL.finite ({v x 0, v x 1}, T x b 0) ({v x i, v x (i + 1)}, T x b i) :=
  ((h.lines.line x).wingLinked_iff hL (h.mem x b hb) (h.step x b hb)).2 ⟨i, hi, rfl⟩

/-- The first wing lies on the first edge. -/
theorem mem_first {x : σ × Fin 4} {b : Fin 4} (hb : b ≠ x.2) :
    T x b 0 ∈ trianglesAt hL.finite {v x 0, v x 1} := h.mem x b hb 0 (h.lines.line x).pos

/-- Different faces have different wings on each edge. -/
theorem inj {x : σ × Fin 4} {b c : Fin 4} (hb : b ≠ x.2) (hc : c ≠ x.2) {i : ℕ} (hi : i < k x)
    (e : T x b i = T x c i) : b = c := by
  have e0 : T x b 0 = T x c 0 := (h.lines.line x).eq_of_linked hL (h.mem_first hL hb) .refl
    ((e ▸ h.linked hL hb hi).trans (WingLinked.symm (h.linked hL hc hi)))
  exact (existsUnique_label hL h.lines.reading.node_bijOn h.lines.reading.germ_bijOn x.1 x.2
    (h.start x b hb).1).unique ⟨hb, h.start x b hb⟩ ⟨hc, e0.symm ▸ h.start x c hc⟩

/-- The partner line carries the same wings backwards. -/
theorem partner_wing {x : σ × Fin 4} {b : Fin 4} (hb : b ≠ x.2) {i j : ℕ}
    (hij : j + i + 1 = k x) : T (g.partner x) (g.vertexMap x b) j = T x b i := by
  obtain ⟨τ', hτ', hl⟩ := h.lines.reading.wing x.1 x.2 b hb.symm _ (h.start x b hb)
  have hc := vertexMap_ne_partner g hb
  obtain ⟨hk, hm⟩ := h.lines.partner hL x
  have hτ : τ' = T (g.partner x) (g.vertexMap x b) 0 := (existsUnique_isWingAt hL
    h.lines.reading.node_bijOn h.lines.reading.germ_bijOn _ hc.symm).unique hτ'
    (h.start _ _ hc)
  rw [hτ, ← h.lines.start, ← h.lines.second, ← h.lines.start, ← h.lines.second] at hl
  have hl' := hl.trans (h.linked hL hc (show j < k (g.partner x) by omega))
  rw [hm j (by omega), hm (j + 1) (by omega), show k x - j = i + 1 by omega,
    show k x - (j + 1) = i by omega, Finset.pair_comm (v x (i + 1))] at hl'
  exact (h.lines.line x).eq_of_linked hL (h.mem_first hL hb) hl' (h.linked hL hb (by omega))

/-- The wings on an edge of a line are those carried along it. -/
theorem exists_label {x : σ × Fin 4} {i : ℕ} (hi : i < k x) {ρ : Finset E}
    (hρ : ρ ∈ trianglesAt hL.finite {v x i, v x (i + 1)}) : ∃ b, b ≠ x.2 ∧ T x b i = ρ := by
  obtain ⟨τ, ⟨hτ, hl⟩, -⟩ := (h.lines.line x).existsUnique_start hL hi hρ
  have hτ' : τ ∈ trianglesAt hL.finite {η x.1, germ x.1 x.2} := by
    rw [← h.lines.start, ← h.lines.second]
    exact hτ
  obtain ⟨b, ⟨hb, hw⟩, -⟩ := existsUnique_label hL h.lines.reading.node_bijOn
    h.lines.reading.germ_bijOn x.1 x.2 hτ'
  obtain rfl := (existsUnique_isWingAt hL h.lines.reading.node_bijOn h.lines.reading.germ_bijOn
    x.1 hb.symm).unique hw (h.start x b hb)
  exact ⟨b, hb, (h.lines.line x).eq_of_linked hL (h.mem_first hL hb) (h.linked hL hb hi) hl⟩

/-- A wing at a singular vertex is carried by a line from that point. -/
theorem exists_label_at [FiniteDimensional ℝ E] (hfull : IsFullSingular hL.finite)
    (hspec : IsSpecialPolyhedron L.space) {q : E} (hq : q ∈ singularVertices hL.finite)
    {t : Finset E} (ht : t ∈ wings hL.finite) (hqt : q ∈ t) :
    ∃ x b i, b ≠ x.2 ∧ i < k x ∧ v x i = q ∧ T x b i = t := by
  obtain ⟨d, hd, htd⟩ := ht
  have hqd := mem_edge_of_mem hL hfull hd htd hqt hq.2
  obtain ⟨x, i, hi, rfl⟩ := h.lines.exists_index hL hspec hd
  obtain ⟨b, hb, hbt⟩ := h.exists_label hL hi htd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hqd
  rcases hqd with rfl | rfl
  · exact ⟨x, b, i, hb, hi, rfl, hbt⟩
  · obtain ⟨hk, hm⟩ := h.lines.partner hL x
    refine ⟨g.partner x, g.vertexMap x b, k x - (i + 1), vertexMap_ne_partner g hb, by omega,
      ?_, ?_⟩
    · rw [hm _ (by omega), Nat.sub_sub_self hi]
    · rw [h.partner_wing hL hb (i := i) (by omega), hbt]

/-- The wings are those carried along the lines. -/
theorem wings_eq [FiniteDimensional ℝ E] (hspec : IsSpecialPolyhedron L.space) :
    wings hL.finite = (fun p : (σ × Fin 4) × Fin 4 × ℕ ↦ T p.1 p.2.1 p.2.2) ''
      {p | p.2.1 ≠ p.1.2 ∧ p.2.2 < k p.1} := by
  refine Subset.antisymm (fun t ⟨d, hd, htd⟩ ↦ ?_) ?_
  · obtain ⟨x, i, hi, rfl⟩ := h.lines.exists_index hL hspec hd
    obtain ⟨b, hb, hbt⟩ := h.exists_label hL hi htd
    exact ⟨(x, b, i), ⟨hb, hi⟩, hbt⟩
  · rintro _ ⟨⟨x, b, i⟩, ⟨hb, hi⟩, rfl⟩
    exact ⟨_, (h.lines.line x).edge i hi, h.mem x b hb i hi⟩

/-- Two carried wings are one exactly when the gluing and the lengths say so. -/
theorem wing_eq_iff (hfull : IsFullSingular hL.finite) {x y : σ × Fin 4} {b c : Fin 4}
    (hb : b ≠ x.2) (hc : c ≠ y.2) {i j : ℕ} (hi : i < k x) (hj : j < k y) :
    T x b i = T y c j ↔ SameWing g k (x, b, i) (y, c, j) := by
  refine ⟨fun e ↦ ?_, ?_⟩
  · have he := singularEdge_unique hL hfull ((h.lines.line y).edge j hj) (h.mem y c hc j hj)
      ((h.lines.line x).edge i hi) (e ▸ ((mem_trianglesAt_iff hL.finite).1 (h.mem x b hb i hi)).2.2)
    rcases h.lines.eq_or_back hL hi hj he with ⟨rfl, rfl⟩ | ⟨rfl, hij⟩
    · obtain rfl := h.inj hL hb hc hi e
      exact .inl rfl
    · rw [← h.partner_wing hL hb (i := i) hij] at e
      exact .inr ⟨rfl, (h.inj hL (vertexMap_ne_partner g hb) hc hj e).symm, hij⟩
  · rintro (hp | ⟨hy, hc', hij⟩)
    · simp only [Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl, rfl⟩ := hp
      rfl
    · dsimp only at hy hc' hij
      subst hy hc'
      exact (h.partner_wing hL hb hij).symm

/-- At an inner point the wings on one side are on different arcs. -/
theorem linked_same_iff {x : σ × Fin 4} {b c : Fin 4} (hb : b ≠ x.2) (hc : c ≠ x.2) {i : ℕ}
    (h0 : 0 < i) (hi : i < k x) :
    ArcLinked (linkEdges hL.finite (v x i)) ((T x b i).erase (v x i)) ((T x c i).erase (v x i)) ↔
      b = c := by
  refine ⟨fun hl ↦ ?_, fun e ↦ e ▸ .refl⟩
  have he := (h.lines.line x).edge i hi
  have hprev := (h.lines.line x).edge (i - 1) (by omega)
  rw [Nat.sub_add_cancel h0] at hprev
  obtain ⟨-, -, -, -, hn⟩ := exists_next hL hprev ((h.lines.line x).inner i h0 hi)
  have hq : ({v x i} : Finset E) ∈ L.faces :=
    L.down_closed he.1 (by simp) (Finset.singleton_nonempty _)
  have hmem : ∀ d, d ≠ x.2 → T x d i ∈ L.faces ∧ (T x d i).card = 3 ∧ v x i ∈ T x d i ∧
      v x (i + 1) ∈ (T x d i).erase (v x i) := fun d hd ↦ by
    obtain ⟨hτ, hτ3, hsub⟩ := (mem_trianglesAt_iff hL.finite).1 (h.mem x d hd i hi)
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hsub
    exact ⟨hτ, hτ3, hsub.1, Finset.mem_erase.2 ⟨he.ne.symm, hsub.2⟩⟩
  obtain ⟨hτ, hτ3, hqτ, haτ⟩ := hmem b hb
  obtain ⟨-, -, hqρ, haρ⟩ := hmem c hc
  have heq := hn.eq_of_linked_at two_ne_zero
    ((mem_branchVertices_iff hL hq).2 ⟨he.ne.symm, he⟩)
    (erase_mem_linkEdges hL.finite hτ hτ3 hqτ) haτ haρ hl
  exact h.inj hL hb hc hi (by rw [← Finset.insert_erase hqτ, heq, Finset.insert_erase hqρ])

/-- Wings at one point are on one arc exactly when the gluing says so. -/
theorem arc_iff {x y : σ × Fin 4} {b c : Fin 4} (hb : b ≠ x.2) (hc : c ≠ y.2) {i j : ℕ}
    (hi : i < k x) (hj : j < k y) (hq : v x i = v y j) :
    ArcLinked (linkEdges hL.finite (v x i)) ((T x b i).erase (v x i)) ((T y c j).erase (v x i)) ↔
      SameArc g x b i y c := by
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · obtain rfl : j = 0 := by
      by_contra hne
      exact (h.lines.line y).inner j (Nat.pos_of_ne_zero hne) hj (hq ▸ (h.lines.line x).first)
    obtain ⟨t, a⟩ := x
    obtain ⟨t', a'⟩ := y
    rw [h.lines.start, h.lines.start] at hq
    obtain rfl : t = t' := h.lines.reading.node_bijOn.injOn (mem_univ _) (mem_univ _) hq
    obtain ⟨hτT, hends⟩ := h.start (t, a) b hb
    obtain ⟨hρT, hends'⟩ := h.start (t, a') c hc
    obtain ⟨hτ, hτ3, hsub⟩ := (mem_trianglesAt_iff hL.finite).1 hτT
    obtain ⟨hρ, hρ3, hsub'⟩ := (mem_trianglesAt_iff hL.finite).1 hρT
    obtain ⟨hη, h4⟩ := h.lines.reading.node_bijOn.mapsTo (mem_univ t)
    obtain ⟨n, hn⟩ := hL.link _ hη
    obtain rfl : n = 4 := hn.card_branch.symm.trans h4
    rw [h.lines.start]
    have hset : ({germ t a, germ t b} : Set E) = {germ t a', germ t c} ↔
        ({a, b} : Set (Fin 4)) = {a', c} := by
      rw [← image_pair, ← image_pair]
      exact (h.lines.reading.germ_bijOn t).injOn.image_eq_image_iff (subset_univ _) (subset_univ _)
    refine ⟨fun hl ↦ .inl ⟨rfl, hset.1 (by rw [← hends, ← hends', hl.arcEnds_eq])⟩, ?_⟩
    rintro (⟨-, e⟩ | ⟨hpos, -⟩)
    · exact hn.linked_of_arcEnds_eq rfl (erase_mem_linkEdges hL.finite hτ hτ3 (hsub (by simp)))
        (erase_mem_linkEdges hL.finite hρ hρ3 (hsub' (by simp)))
        (hends.trans ((hset.2 e).trans hends'.symm))
    · exact absurd hpos (lt_irrefl 0)
  · have hin := (h.lines.line x).inner i h0 hi
    rcases (h.lines.vertex_eq_iff hL hi.le hj.le).1 hq with ⟨t, ht, -⟩ | hp | ⟨hy, hk⟩
    · exact absurd (h.lines.eq_node hL ht ▸ h.lines.reading.node_bijOn.mapsTo (mem_univ t)) hin
    · simp only [Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      rw [h.linked_same_iff hL hb hc h0 hi]
      exact ⟨fun e ↦ .inr ⟨h0, .inl ⟨rfl, e⟩⟩, fun hs ↦ by
        rcases hs with ⟨hi0, -⟩ | ⟨-, ⟨-, e⟩ | ⟨e, -⟩⟩
        exacts [absurd hi0 h0.ne', e, absurd e.symm (g.partner_ne x)]⟩
    · dsimp only at hy hk
      subst hy
      obtain ⟨hkx, -⟩ := h.lines.partner hL x
      obtain ⟨l, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
      have hc' := vertexMap_ne_partner g hc
      have hback := h.partner_wing hL hc (i := j) (j := l) (by omega)
      rw [g.partner_partner] at hback hc'
      rw [← hback]
      have hstep := h.step x _ hc' l hi
      refine Iff.trans (b := b = g.vertexMap (g.partner x) c)
        ⟨fun hl ↦ (h.linked_same_iff hL hb hc' h0 hi).1 (hl.trans hstep),
          fun e ↦ (e.symm ▸ hstep.symm)⟩ ?_
      exact ⟨fun e ↦ .inr ⟨h0, .inr ⟨rfl, e.symm⟩⟩, fun hs ↦ by
        rcases hs with ⟨hi0, -⟩ | ⟨-, ⟨e, -⟩ | ⟨-, e⟩⟩
        exacts [absurd hi0 h0.ne', absurd e.symm (g.partner_ne x), e.symm]⟩

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [DecidableEq F]
  {L2 : SimplicialComplex ℝ F} (hL2 : IsSpineComplex L2) {η2 : σ → F} {germ2 : σ → Fin 4 → F}
  {v2 : σ × Fin 4 → ℕ → F} {T2 : σ × Fin 4 → Fin 4 → ℕ → Finset F}
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- **Lines of equal lengths match.** Two readings of one gluing whose lines have equal lengths
give matched skeletons. -/
theorem exists_skeletonMatching (h2 : IsWingSystem hL2.finite g η2 germ2 k v2 T2)
    (hfull : IsFullSingular hL.finite) (hfull2 : IsFullSingular hL2.finite)
    (hspec : IsSpecialPolyhedron L.space) (hspec2 : IsSpecialPolyhedron L2.space) :
    ∃ (f : E → F) (ω : Finset E → Finset F), IsSkeletonMatching hL.finite hL2.finite f ω := by
  classical
  obtain ⟨f, hf, hfv⟩ := exists_bijOn_of_eq_iff (fun p : (σ × Fin 4) × ℕ ↦ v p.1 p.2)
    (fun p ↦ v2 p.1 p.2) {p | p.2 ≤ k p.1} fun s hs t ht ↦
      (h.lines.vertex_eq_iff hL hs ht).trans (h2.lines.vertex_eq_iff hL2 hs ht).symm
  obtain ⟨ω, hω, hωT⟩ := exists_bijOn_of_eq_iff
    (fun p : (σ × Fin 4) × Fin 4 × ℕ ↦ T p.1 p.2.1 p.2.2) (fun p ↦ T2 p.1 p.2.1 p.2.2)
    {p | p.2.1 ≠ p.1.2 ∧ p.2.2 < k p.1} fun s hs t ht ↦
      (h.wing_eq_iff hL hfull hs.1 ht.1 hs.2 ht.2).trans
        (h2.wing_eq_iff hL2 hfull2 hs.1 ht.1 hs.2 ht.2).symm
  rw [← h.lines.singularVertices_eq hL hfull hspec,
    ← h2.lines.singularVertices_eq hL2 hfull2 hspec2] at hf
  rw [← h.wings_eq hL hspec, ← h2.wings_eq hL2 hspec2] at hω
  have hfv' : ∀ x i, i ≤ k x → f (v x i) = v2 x i := fun x i hi ↦ hfv (x, i) hi
  have hωT' : ∀ x b i, b ≠ x.2 → i < k x → ω (T x b i) = T2 x b i :=
    fun x b i hb hi ↦ hωT (x, b, i) ⟨hb, hi⟩
  refine ⟨f, ω, hf, hω, fun e he ↦ ?_, fun q hq t ht u hu hqt hqu ↦ ?_⟩
  · obtain ⟨x, i, hi, rfl⟩ := h.lines.exists_index hL hspec he
    have himg : ({v x i, v x (i + 1)} : Finset E).image f = {v2 x i, v2 x (i + 1)} := by
      rw [Finset.image_insert, Finset.image_singleton, hfv' x i hi.le, hfv' x (i + 1) hi]
    rw [himg]
    refine ⟨(h2.lines.line x).edge i hi, fun t ht ↦ ?_⟩
    obtain ⟨b, hb, rfl⟩ := h.exists_label hL hi ht
    rw [hωT' x b i hb hi]
    exact h2.mem x b hb i hi
  · obtain ⟨x, b, i, hb, hi, hxq, rfl⟩ := h.exists_label_at hL hfull hspec hq ht hqt
    obtain ⟨y, c, j, hc, hj, hyq, rfl⟩ := h.exists_label_at hL hfull hspec hq hu hqu
    have hq2 : v2 x i = v2 y j := by
      rw [← hfv' x i hi.le, ← hfv' y j hj.le, hxq, hyq]
    subst hxq
    rw [hfv' x i hi.le, hωT' x b i hb hi, hωT' y c j hc hj, h.arc_iff hL hb hc hi hj hyq.symm,
      h2.arc_iff hL2 hb hc hi hj hq2]

end IsWingSystem

variable [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [DecidableEq F] [FiniteDimensional ℝ F] {L2 : SimplicialComplex ℝ F}
  (hL2 : IsSpineComplex L2) {η2 : σ → F} {germ2 : σ → Fin 4 → F}

/-- **A gluing determines its polyhedron.** Two special polyhedra, triangulated with full
singular sets, from which one gluing is read are matched by a piecewise affine bijection. -/
theorem exists_bijOn_of_isReading (hfull : IsFullSingular hL.finite)
    (hfull2 : IsFullSingular hL2.finite) (hspec : IsSpecialPolyhedron L.space)
    (hspec2 : IsSpecialPolyhedron L2.space) (h : IsReading hL.finite g η germ)
    (h2 : IsReading hL2.finite g η2 germ2) :
    ∃ φ, IsPiecewiseAffineBijOn φ L.space L2.space := by
  obtain ⟨k, v, hk⟩ := exists_isLineSystem hL h
  obtain ⟨k', v', hk'⟩ := exists_isLineSystem hL2 h2
  have hsym : ∀ x, max (k (g.partner x)) (k' (g.partner x)) = max (k x) (k' x) := fun x ↦ by
    rw [(hk.partner hL x).1, (hk'.partner hL2 x).1]
  obtain ⟨K, hK, hKs, hKfull, γ, w, hw⟩ := exists_subdivision_lengths hL hk hfull hspec
    (N := fun x ↦ max (k x) (k' x)) (fun _ ↦ le_max_left _ _) hsym
  obtain ⟨K', hK', hKs', hKfull', γ', w', hw'⟩ := exists_subdivision_lengths hL2 hk' hfull2 hspec2
    (N := fun x ↦ max (k x) (k' x)) (fun _ ↦ le_max_right _ _) hsym
  rw [← hKs] at hspec ⊢
  rw [← hKs'] at hspec2 ⊢
  obtain ⟨T, hT⟩ := exists_isWingSystem hK hw
  obtain ⟨T', hT'⟩ := exists_isWingSystem hK' hw'
  obtain ⟨f, ω, hfω⟩ := hT.exists_skeletonMatching hK hK' hT' hKfull hKfull' hspec hspec2
  obtain ⟨c, hc⟩ := exists_isCentreMap K
  obtain ⟨c', hc'⟩ := exists_isCentreMap K'
  obtain ⟨φ, hφ, -⟩ := exists_skeletonMap hK hK' hKfull hKfull' hc hc' hfω
    (fun s hs ↦ isPLCell_chainSet_region hK hc hKfull hspec
      (image_spineSingularSet hK.finite hspec.1) hs)
    (fun s hs ↦ isPLCell_chainSet_region hK' hc' hKfull' hspec2
      (image_spineSingularSet hK'.finite hspec2.1) hs)
  exact ⟨φ, hφ⟩

end Canon.GluingSpines
