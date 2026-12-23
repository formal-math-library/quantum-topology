/-
The diagonal exchange maps of indexed ideal triangulations.
-/
import Canon.Lemmas.Checks.FareySet.FoldedTriangles
import Canon.Lemmas.FareySet.AdjacencyKernel
import Canon.Lemmas.FareySet.NondegenerateFlips
import Canon.Lemmas.FareySet.SquareFaces
import Canon.Lemmas.QuantumTeichmuller.PtolemyRelations
import Canon.QuantumTeichmuller.PtolemyGroupoid

/-!
# The diagonal exchange maps of indexed ideal triangulations

Liu describes the moves between indexed ideal triangulations of a punctured surface by maps: the
`i`-th diagonal exchange `Δ i` replaces the edge `i` by the other diagonal of the square formed by
the two triangles along it, and fixes the triangulation when both sides of the edge belong to the
same triangle; a permutation re-indexes the edges.  This file defines these maps by this
description, shows that they exist and are unique, and that the generators of the Ptolemy groupoid
of the library are exactly the exchanges which move the triangulation, and the re-indexings.  The
relations of the source hold for these maps.

## Main definitions and results

* `Checks.ExchangeMaps.IsExchange`: the description of the maps `Δ i`.
* `Checks.ExchangeMaps.existsUnique_isExchange`: on a surface without boundary there is exactly one
  such family of maps.
* `Checks.ExchangeMaps.IsExchange.exchange_eq_self_iff`: `Δ i` fixes the triangulation exactly when
  `i` is the only edge that leads to some puncture.
* `Checks.ExchangeMaps.IsExchange.stepEquiv`: the generators of the Ptolemy groupoid.
* `Checks.ExchangeMaps.IsExchange.exchange_exchange`, `exchange_reindex`, `exchange_comm`,
  `exchange_pentagon`: the reflexivity, re-indexing, distant commutativity and pentagon relations.
-/

namespace Checks.ExchangeMaps

open FareySet FareySet.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}

/-- The maps `Δ i` are the *diagonal exchanges*.  Let the lifted triangles `b c d` and `d a b` lie
on the two sides of a lift of the edge `i`.  If they are lifts of two different triangles of the
surface, these form a square, and `Δ i` replaces the edge `i`, a diagonal of this square, by the
other diagonal and keeps all other edges with their indices.  If they are lifts of the same triangle
then `Δ i` fixes the triangulation. -/
structure IsExchange
    (Δ : ι → IdealTriangulation G p cusp ι → IdealTriangulation G p cusp ι) : Prop where
  /-- The exchange of the diagonals of a square. -/
  square : ∀ (T : IdealTriangulation G p cusp ι) (i : ι) (a b c d : C),
    T.IsLiftedSquare a b c d → T.label s(b, d) = some i →
    (∀ g : G, (fun x => g • x) '' {b, c, d} ≠ ({d, a, b} : Set C)) →
      (Δ i T).label s(a, c) = some i ∧
        ∀ (j : ι) (s : Sym2 C), j ≠ i → ((Δ i T).label s = some j ↔ T.label s = some j)
  /-- The convention for an edge with the same triangle on both sides. -/
  same : ∀ (T : IdealTriangulation G p cusp ι) (i : ι) (a b c d : C),
    T.IsLiftedSquare a b c d → T.label s(b, d) = some i →
    (∃ g : G, (fun x => g • x) '' {b, c, d} = ({d, a, b} : Set C)) → Δ i T = T

variable {T T' : IdealTriangulation G p cusp ι}

/-- If the two triangles along an edge are different, the edge can be flipped. -/
theorem exists_isFlip_of_forall_image_ne {i : ι} {a b c d : C} (hq : T.IsLiftedSquare a b c d)
    (hi : T.label s(b, d) = some i)
    (hne : ∀ g : G, (fun x => g • x) '' {b, c, d} ≠ ({d, a, b} : Set C)) :
    ∃ T' : IdealTriangulation G p cusp ι, T.IsFlip T' i := by
  have := T.isFareyAction
  rw [hq.exists_isFlip_iff_separates hi]
  rintro ⟨g, hg⟩
  refine hne g⁻¹ ?_
  have key : ({b, c, d} : Set C) = (fun x => g • x) '' {d, a, b} := by
    simp only [Set.image_insert_eq, Set.image_singleton]
    simp only [Prod.mk.injEq] at hg
    rcases hg with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> rw [h1, h2, h3] <;> ext x <;>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] <;> tauto
  rw [key, Set.image_image]
  simp

open Classical in
/-- There are diagonal exchange maps. -/
theorem exists_isExchange :
    ∃ Δ : ι → IdealTriangulation G p cusp ι → IdealTriangulation G p cusp ι, IsExchange Δ := by
  refine ⟨fun i T => if h : ∃ T' : IdealTriangulation G p cusp ι, T.IsFlip T' i then h.choose
    else T, fun T i a b c d hq hi hne => ?_, fun T i a b c d hq hi ⟨g, hg⟩ => ?_⟩
  · have := T.isFareyAction
    have h := exists_isFlip_of_forall_image_ne hq hi hne
    simp only [dif_pos h]
    exact ⟨h.choose_spec.label_diagonal hq hi, fun j s hj => (h.choose_spec.2 s j hj).symm⟩
  · have := T.isFareyAction
    rw [dif_neg]
    rintro ⟨T', hf⟩
    obtain ⟨h1, -, -, h4⟩ := hf.label_side_ne hq hi
    exact (hq.isQuadrilateral hi h1 h4).2 g hg

namespace IsExchange

variable {Δ : ι → IdealTriangulation G p cusp ι → IdealTriangulation G p cusp ι}

/-- An exchange in a square is a flip. -/
theorem isFlip_of_forall_image_ne (hΔ : IsExchange Δ) {i : ι} {a b c d : C}
    (hq : T.IsLiftedSquare a b c d) (hi : T.label s(b, d) = some i)
    (hne : ∀ g : G, (fun x => g • x) '' {b, c, d} ≠ ({d, a, b} : Set C)) : T.IsFlip (Δ i T) i := by
  obtain ⟨h1, h2⟩ := hΔ.square T i a b c d hq hi hne
  refine ⟨fun h => ?_, fun s j hj => (h2 j s hj).symm⟩
  rw [← h] at h1
  exact (T.isEdge_of_label_eq_some h1).not_crosses (T.isEdge_of_label_eq_some hi)
    ⟨a, c, b, d, rfl, rfl, hq.1, hq.2.1⟩

/-- On a surface without boundary a flip is an exchange that moves the triangulation. -/
theorem isFlip_iff (hΔ : IsExchange Δ) (hin : ∀ i, T.IsInnerEdge i) {i : ι} :
    T.IsFlip T' i ↔ Δ i T = T' ∧ T' ≠ T := by
  have := T.isFareyAction
  obtain ⟨s, hs⟩ := T.exists_label_eq i
  induction s using Sym2.ind with
  | _ b d =>
    obtain ⟨a, c, hq⟩ := T.exists_isLiftedSquare_of_isInnerEdge (hin i) hs
    constructor
    · intro hf
      obtain ⟨h1, -, -, h4⟩ := hf.label_side_ne hq hs
      exact ⟨(hΔ.isFlip_of_forall_image_ne hq hs (hq.isQuadrilateral hs h1 h4).2).unique hf,
        hf.1.symm⟩
    · rintro ⟨rfl, hne⟩
      refine hΔ.isFlip_of_forall_image_ne hq hs fun g hg => hne (hΔ.same T i a b c d hq hs ⟨g, hg⟩)

/-- The exchange `Δ i` fixes the triangulation exactly when the edge `i` is folded. -/
theorem exchange_eq_self_iff_isFoldedEdge (hΔ : IsExchange Δ) (hin : ∀ i, T.IsInnerEdge i)
    {i : ι} : Δ i T = T ↔ T.IsFoldedEdge i := by
  constructor
  · intro h
    by_contra hi
    obtain ⟨T', hf, -⟩ := (existsUnique_isFlip_iff (hin i)).1 hi
    obtain ⟨h1, h2⟩ := (hΔ.isFlip_iff hin).1 hf
    exact h2 (h1.symm.trans h)
  · intro hi
    by_contra h
    exact hi.not_isFlip _ ((hΔ.isFlip_iff hin).2 ⟨rfl, h⟩)

/-- **The convention of the source.**  The exchange `Δ i` fixes the triangulation exactly when `i`
is the only edge that leads to a certain puncture of the surface. -/
theorem exchange_eq_self_iff (hΔ : IsExchange Δ) (hin : ∀ i, T.IsInnerEdge i) {i : ι} :
    Δ i T = T ↔ ∃ v : C, (∃ x, T.label s(v, x) = some i) ∧
      ∀ (x : C) (j : ι), T.label s(v, x) = some j → j = i :=
  (hΔ.exchange_eq_self_iff_isFoldedEdge hin).trans
    (FoldedTriangles.isFoldedEdge_iff_forall_label T i)

/-- **The generators of the Ptolemy groupoid.**  On a surface without boundary a generator from `T`
to `T'` is an exchange `Δ k` with `Δ k T = T'` which moves `T`, or a re-indexing `α` in the sense of
the source: the edge `i` of `T'` is the edge `α i` of `T`. -/
def stepEquiv (hΔ : IsExchange Δ) (hin : ∀ i, T.IsInnerEdge i) :
    PtolemyStep T T' ≃ {k : ι // Δ k T = T' ∧ T' ≠ T} ⊕
      {α : Equiv.Perm ι // ∀ (s : Sym2 C) (i : ι), T'.label s = some i ↔ T.label s = some (α i)} :=
  Equiv.sumCongr (Equiv.subtypeEquivRight fun _ => hΔ.isFlip_iff hin)
    ((Equiv.inv (Equiv.Perm ι)).subtypeEquiv fun σ =>
      ⟨fun h s i => by rw [h, label_reindex_eq_some_iff]; rfl, fun h => ext_label_iff fun s i => by
        rw [h, label_reindex_eq_some_iff]; rfl⟩)

/-- **Reflexivity.**  Every exchange is an involution. -/
theorem exchange_exchange (hΔ : IsExchange Δ) (hin : ∀ i, T.IsInnerEdge i) (i : ι) :
    Δ i (Δ i T) = T := by
  by_cases h : Δ i T = T
  · rw [h, h]
  · have hf := (hΔ.isFlip_iff hin).2 ⟨rfl, h⟩
    exact ((hΔ.isFlip_iff (T.isInnerEdge_of_forall _ hin)).1 hf.symm).1

/-- **Re-indexing.**  The exchange of the edge `i` of a re-indexed triangulation is that of the edge
`α i`, re-indexed. -/
theorem exchange_reindex (hΔ : IsExchange Δ) (hin : ∀ i, T.IsInnerEdge i) (α : Equiv.Perm ι)
    (i : ι) : Δ i (T.reindex α) = (Δ (α i) T).reindex α := by
  have hin' := T.isInnerEdge_of_forall (T.reindex α) hin
  by_cases h : Δ (α i) T = T
  · rw [h]
    by_contra h'
    have hf := ((hΔ.isFlip_iff hin').2 ⟨rfl, h'⟩).reindex α⁻¹
    rw [reindex_reindex, mul_inv_cancel, reindex_one] at hf
    exact ((hΔ.isFlip_iff hin).1 hf).2 (((hΔ.isFlip_iff hin).1 hf).1.symm.trans h)
  · have hf := ((hΔ.isFlip_iff hin).2 ⟨rfl, h⟩).reindex α
    rw [Equiv.symm_apply_apply] at hf
    exact ((hΔ.isFlip_iff hin').1 hf).1

/-- If no triangle has both edges `i` and `j` as sides, an exchange at `j` keeps `i` folded. -/
theorem isFoldedEdge_exchange (hΔ : IsExchange Δ) (hin : ∀ i, T.IsInnerEdge i) {i j : ι}
    (hij : i ≠ j) (h : ∀ a b c : C, IsCorner T.label a b c → T.label s(a, b) = some i →
      T.label s(b, c) ≠ some j ∧ T.label s(c, a) ≠ some j) (hi : T.IsFoldedEdge i) :
    (Δ j T).IsFoldedEdge i := by
  by_cases hj : Δ j T = T
  · rwa [hj]
  · have hf := (hΔ.isFlip_iff hin).2 ⟨rfl, hj⟩
    obtain ⟨⟨v, x, y⟩, hs, h1, h2, h3⟩ := hi
    dsimp only at hs h1 h2 h3
    obtain ⟨l, hl⟩ := T.isEdge_iff_exists.mp h3
    have hlj : l ≠ j := by
      rintro rfl
      exact (h v x y ⟨hs, by rw [h1]; rfl, h3, by rw [Sym2.eq_swap, h2]; rfl⟩ h1).1 hl
    exact ⟨(v, x, y), hs, (hf.2 _ i hij).1 h1, (hf.2 _ i hij).1 h2,
      (Δ j T).isEdge_of_label_eq_some ((hf.2 _ l hlj).1 hl)⟩

/-- **Distant commutativity.**  If the edges `i` and `j` do not belong to the same triangle, their
exchanges commute. -/
theorem exchange_comm (hΔ : IsExchange Δ) (hin : ∀ i, T.IsInnerEdge i) {i j : ι}
    (h : ∀ a b c : C, IsCorner T.label a b c → T.label s(a, b) = some i →
      T.label s(b, c) ≠ some j ∧ T.label s(c, a) ≠ some j) :
    Δ i (Δ j T) = Δ j (Δ i T) := by
  have := T.isFareyAction
  have h' : ∀ a b c : C, IsCorner T.label a b c → T.label s(a, b) = some j →
      T.label s(b, c) ≠ some i ∧ T.label s(c, a) ≠ some i := fun a b c hc hj =>
    ⟨fun hi => (h b c a hc.rotate hi).2 hj, fun hi => (h c a b hc.rotate.rotate hi).1 hj⟩
  rcases eq_or_ne i j with rfl | hij
  · rfl
  have hin' : ∀ k l, (Δ k T).IsInnerEdge l := fun k => T.isInnerEdge_of_forall _ hin
  by_cases hi : T.IsFoldedEdge i
  · rw [(hΔ.exchange_eq_self_iff_isFoldedEdge (hin' j)).2 (hΔ.isFoldedEdge_exchange hin hij h hi),
      (hΔ.exchange_eq_self_iff_isFoldedEdge hin).2 hi]
  by_cases hj : T.IsFoldedEdge j
  · rw [(hΔ.exchange_eq_self_iff_isFoldedEdge (hin' i)).2
      (hΔ.isFoldedEdge_exchange hin hij.symm h' hj),
      (hΔ.exchange_eq_self_iff_isFoldedEdge hin).2 hj]
  have h0 : ∀ k l : ι, (∀ a b c : C, IsCorner T.label a b c → T.label s(a, b) = some k →
      T.label s(b, c) ≠ some l ∧ T.label s(c, a) ≠ some l) → T.cornerCount k l = 0 := by
    intro k l hkl
    have : T.cornerSet k l = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 ?_
      rintro ⟨v, x, y⟩ ⟨hs, h1, h2, h3⟩
      dsimp only at hs h1 h2 h3
      refine (hkl v x y ⟨hs, by rw [h1]; rfl, h3, by rw [Sym2.eq_swap, h2]; rfl⟩ h1).2 ?_
      rw [Sym2.eq_swap]
      exact h2
    rw [cornerCount, this, Set.image_empty, Set.ncard_empty]
  obtain ⟨T₁, T₂, T₃, h₁, h₁₃, h₂, h₂₃⟩ := exists_flip_square hin hij hi hj (h0 i j h) (h0 j i h')
  obtain ⟨rfl, -⟩ := (hΔ.isFlip_iff hin).1 h₁
  obtain ⟨rfl, -⟩ := (hΔ.isFlip_iff hin).1 h₂
  exact ((hΔ.isFlip_iff (hin' j)).1 h₂₃).1.trans ((hΔ.isFlip_iff (hin' i)).1 h₁₃).1.symm

omit [CircularOrder C] in
/-- If no deck transformation carries one set of cusps to another, none carries the second back. -/
theorem image_ne_symm {A B : Set C} (h : ∀ g : G, (fun x => g • x) '' A ≠ B) (g : G) :
    (fun x => g • x) '' B ≠ A := by
  rintro rfl
  refine h g⁻¹ ?_
  rw [Set.image_image]
  simp

/-- **The pentagon relation.**  Let the lifted triangles `a b c`, `a c d`, `a d e` form a pentagon
whose diagonals `a c` and `a d` are lifts of the edges `i` and `j`, in one order or the other.  If
they lie over three different triangles of the surface, five exchanges in turn exchange the indices
`i` and `j`. -/
theorem exchange_pentagon [DecidableEq ι] (hΔ : IsExchange Δ) (hin : ∀ i, T.IsInnerEdge i)
    {i j : ι} {a b c d e : C} (h₁ : IsCorner T.label a b c) (h₂ : IsCorner T.label a c d)
    (h₃ : IsCorner T.label a d e)
    (h₁₂ : ∀ g : G, (fun x => g • x) '' {a, b, c} ≠ ({a, c, d} : Set C))
    (h₂₃ : ∀ g : G, (fun x => g • x) '' {a, c, d} ≠ ({a, d, e} : Set C))
    (h₁₃ : ∀ g : G, (fun x => g • x) '' {a, b, c} ≠ ({a, d, e} : Set C))
    (hij : (T.label s(a, c) = some i ∧ T.label s(a, d) = some j) ∨
      (T.label s(a, c) = some j ∧ T.label s(a, d) = some i)) :
    Δ i (Δ j (Δ i (Δ j (Δ i T)))) = T.reindex (Equiv.swap i j) := by
  have := T.isFareyAction
  have key : ∀ k l : ι, T.label s(a, c) = some k → T.label s(a, d) = some l →
      k ≠ l ∧ ¬ T.IsFoldedEdge k ∧ ¬ T.IsFoldedEdge l ∧
        T.cornerCount k l + T.cornerCount l k = 1 := by
    intro k l hk hl
    have hord : sbtw d a b ∧ sbtw b c d ∧ sbtw e a c ∧ sbtw c d e := by
      obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw a
      have := hbot b
      have := hbot c
      have := hbot d
      have := hbot e
      have s₁ := h₁.1
      have s₂ := h₂.1
      have s₃ := h₃.1
      simp only [hL] at *
      grind
    have q₁ : T.IsLiftedSquare d a b c :=
      ⟨hord.1, hord.2.1, h₂.2.2.2, h₁.2.1, h₁.2.2.1, h₂.2.2.1, h₂.2.1⟩
    have q₂ : T.IsLiftedSquare e a c d :=
      ⟨hord.2.2.1, hord.2.2.2, h₃.2.2.2, h₂.2.1, h₂.2.2.1, h₃.2.2.1, h₃.2.1⟩
    have hset : ∀ x y z : C, ({x, y, z} : Set C) = {y, z, x} := fun x y z => by
      ext w
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    obtain ⟨U₁, f₁⟩ := exists_isFlip_of_forall_image_ne q₁ hk fun g => by
      rw [hset c d a, hset d a c]
      exact h₁₂ g
    obtain ⟨U₂, f₂⟩ := exists_isFlip_of_forall_image_ne q₂ hl fun g => by
      rw [hset d e a, hset e a d]
      exact h₂₃ g
    obtain ⟨-, n1, n2, -⟩ := f₂.label_side_ne q₂ hl
    have hout : ∀ x y z : C, IsCorner T.label x y z → ({x, y, z} : Set C) = {a, b, c} →
        T.label s(x, y) ≠ some l := by
      intro x y z hc hs hxy
      obtain ⟨g, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ :=
        q₂.exists_smul_face hl hc.1 hxy hc.2.2.1 hc.2.2.2
      · refine image_ne_symm h₁₃ g ?_
        rw [← hs, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
      · refine image_ne_symm h₁₂ g ?_
        rw [← hs, hset a c d, hset c d a, Set.image_insert_eq, Set.image_insert_eq,
          Set.image_singleton]
    have m1 := hout a b c h₁ rfl
    have m2 := hout b c a h₁.rotate (hset a b c).symm
    obtain ⟨u, hu⟩ := T.isEdge_iff_exists.mp h₁.2.1
    obtain ⟨v, hv⟩ := T.isEdge_iff_exists.mp h₁.2.2.1
    obtain ⟨w, hw⟩ := T.isEdge_iff_exists.mp h₂.2.2.1
    rw [hu] at m1
    rw [hv] at m2
    rw [hw] at n2
    rw [hk] at n1
    refine ⟨fun h => n1 (congrArg some h), fun h => h.not_isFlip _ f₁, fun h => h.not_isFlip _ f₂,
      ?_⟩
    rw [q₁.cornerCount_left hk (Sym2.eq_swap ▸ hl) hv l, q₁.cornerCount_right hk hu hw l,
      if_pos rfl, if_neg fun h => m2 (congrArg some h.symm),
      if_neg fun h => m1 (congrArg some h.symm), if_neg fun h => n2 (congrArg some h.symm)]
  obtain ⟨hne, hi, hj, hsum⟩ : i ≠ j ∧ ¬ T.IsFoldedEdge i ∧ ¬ T.IsFoldedEdge j ∧
      T.cornerCount i j + T.cornerCount j i = 1 := by
    rcases hij with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact key i j h h'
    · obtain ⟨k1, k2, k3, k4⟩ := key j i h h'
      exact ⟨k1.symm, k3, k2, by rwa [add_comm]⟩
  obtain ⟨T₁, T₂, T₃, T₄, f₁, f₂, f₃, f₄, f₅⟩ := exists_flip_pentagon hin hne hi hj hsum
  have hin' : ∀ (U : IdealTriangulation G p cusp ι) (k : ι), U.IsInnerEdge k := fun U =>
    T.isInnerEdge_of_forall U hin
  rw [((hΔ.isFlip_iff hin).1 f₁).1, ((hΔ.isFlip_iff (hin' _)).1 f₂).1,
    ((hΔ.isFlip_iff (hin' _)).1 f₃).1, ((hΔ.isFlip_iff (hin' _)).1 f₄).1,
    ((hΔ.isFlip_iff (hin' _)).1 f₅).1, Equiv.symm_swap]

end IsExchange

/-- **The maps of the source.**  On a surface without boundary the description determines the
diagonal exchange maps, and they exist. -/
theorem existsUnique_isExchange (hin : ∀ i, T.IsInnerEdge i) :
    ∃! Δ : ι → IdealTriangulation G p cusp ι → IdealTriangulation G p cusp ι, IsExchange Δ := by
  obtain ⟨Δ, hΔ⟩ := exists_isExchange (G := G) (p := p) (cusp := cusp) (ι := ι)
  refine ⟨Δ, hΔ, fun Δ' hΔ' => funext fun i => funext fun U => ?_⟩
  have hU := T.isInnerEdge_of_forall U hin
  by_cases h : Δ' i U = U
  · rw [h]
    by_contra h'
    exact ((hΔ'.isFlip_iff hU).1 ((hΔ.isFlip_iff hU).2 ⟨rfl, Ne.symm h'⟩)).2
      (((hΔ'.isFlip_iff hU).1 ((hΔ.isFlip_iff hU).2 ⟨rfl, Ne.symm h'⟩)).1.symm.trans h)
  · exact (((hΔ.isFlip_iff hU).1 ((hΔ'.isFlip_iff hU).2 ⟨rfl, h⟩)).1).symm

end Checks.ExchangeMaps
