import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Cocycle
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Frontier
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# A cut of a triangle in normal position

A disc of triangles has two sides from a vertex `v` to the ends of a base whose edges are not cut.
The vertices are on two sides of a cut, and each class of vertices joined by uncut edges meets the
base or `v`, or both sides.  Then every component of the cut runs from one side to the other, and
the number of components between `v` and a vertex is a function that rises or falls by one across
the cut and counts the crossings along either side.

## Main definitions

* `Canon.TriangleSurface.crossCount`: the cut edges among the first edges of a sequence.
* `Canon.TriangleSurface.IsNormalCut`: the hypotheses.

## Main results

* `Canon.TriangleSurface.IsDisc.hasTrivialCocycles`: on a disc every cocycle is a coboundary.
* `Canon.TriangleSurface.IsNormalCut.exists_potential`: the count of components.
-/

namespace Canon.TriangleSurface

open Finset

variable {α : Type*} [LinearOrder α] {T : Finset (Finset α)} {A : Finset α}

/-- On a disc every edge function with even totals on the triangles is the change of a function
of the vertices. -/
theorem IsDisc.hasTrivialCocycles (hT : IsDisc T) : HasTrivialCocycles T := by
  classical
  intro c hc
  have hac : IsAcyclic T := (isAcyclic_iff_eulerChar_eq_one hT.card_eq hT.degree_le hT.connected
    hT.boundary_nonempty).2 hT.eulerChar_eq
  let B : (edges T → ZMod 2) →ₗ[ZMod 2] (vertices T → ZMod 2) :=
    { toFun := fun z x => ∑ e : edges T, if x.1 ∈ e.1 then z e else 0
      map_add' := fun R S => by ext x; simp [← sum_add_distrib, ite_add_ite]
      map_smul' := fun r R => by ext x; simp [mul_sum] }
  let f : Module.Dual (ZMod 2) (edges T → ZMod 2) :=
    { toFun := fun z => ∑ e : edges T, z e * c e.1
      map_add' := fun R S => by simp [← sum_add_distrib, add_mul]
      map_smul' := fun r R => by simp [mul_sum, mul_assoc] }
  have hf : f ∈ B.ker.dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro z hz
    let z' : Finset α → ZMod 2 := fun e => if he : e ∈ edges T then z ⟨e, he⟩ else 0
    have hz' : ∀ e : edges T, z' e.1 = z e := fun e => by simp [z', e.2]
    obtain ⟨R, hR⟩ := hac z' fun x => by
      by_cases hx : x ∈ vertices T
      · refine Eq.trans ?_ (congrFun (LinearMap.mem_ker.1 hz) ⟨x, hx⟩)
        simp only [B, LinearMap.coe_mk, AddHom.coe_mk, edgeSum, sum_filter,
          ← sum_coe_sort (edges T), hz']
      · refine sum_eq_zero fun e he => absurd ?_ hx
        exact vertices_edges_subset (mem_vertices.2 ⟨e, (mem_filter.1 he).1, (mem_filter.1 he).2⟩)
    show ∑ e : edges T, z e * c e.1 = 0
    rw [← sum_congr rfl fun e _ => congrArg (· * c e.1) (hz' e),
      sum_coe_sort (edges T) fun e => z' e * c e,
      sum_congr rfl fun e he => by rw [← hR e he, coboundary, sum_mul],
      sum_comm' (t' := T) (s' := fun t => t.powersetCard 2)]
    · exact sum_eq_zero fun t ht => by rw [← mul_sum, hc t ht, mul_zero]
    · intro e t
      simp only [mem_filter, mem_powersetCard, mem_edges]
      grind
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hf
  obtain ⟨g, hg⟩ := hf
  refine ⟨fun x => if hx : x ∈ vertices T then g (Pi.single ⟨x, hx⟩ 1) else 0, fun e he => ?_⟩
  have hsub : ∀ x ∈ e, x ∈ vertices T := fun x hx =>
    vertices_edges_subset (mem_vertices.2 ⟨e, he, hx⟩)
  have hB : B (Pi.single ⟨e, he⟩ 1) = ∑ x : e, Pi.single ⟨x.1, hsub x.1 x.2⟩ 1 := by
    funext u
    rw [Finset.sum_apply]
    simp only [B, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, Subtype.ext_iff]
    rw [sum_eq_single ⟨e, he⟩ (fun d _ hd => by
      simp [show d.1 ≠ e from fun h => hd (Subtype.ext h)]) (fun h => absurd (mem_univ _) h),
      if_pos rfl, sum_coe_sort e fun x => if u.1 = x then (1 : ZMod 2) else 0, sum_ite_eq]
  calc c e = f (Pi.single ⟨e, he⟩ 1) := by
        simp [f, Pi.single_apply]
    _ = g (B (Pi.single ⟨e, he⟩ 1)) := by rw [← hg]; rfl
    _ = ∑ x : e, g (Pi.single ⟨x.1, hsub x.1 x.2⟩ 1) := by rw [hB, map_sum]
    _ = _ := by
      rw [← sum_coe_sort e]
      exact sum_congr rfl fun x _ => by rw [dif_pos (hsub x.1 x.2)]

/-- A pair is mixed when its two members lie on different sides. -/
theorem isMixed_pair_iff {a b : α} : IsMixed A {a, b} ↔ (a ∈ A ↔ b ∉ A) := by
  simp only [IsMixed, Finset.Nonempty, mem_inter, mem_sdiff, mem_insert, mem_singleton]
  grind

/-- A triangle has two mixed edges when it is mixed and none when it is not. -/
theorem card_mixed_pairs {t : Finset α} (ht : t.card = 3) :
    ((t.powersetCard 2).filter (IsMixed A ·)).card = if IsMixed A t then 2 else 0 := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.1 ht
  have h1 : ({a, b} : Finset α) ≠ {a, c} := fun h => by
    simpa [hab.symm, hbc] using (Finset.ext_iff.1 h b).1 (by simp)
  have h2 : ({a, b} : Finset α) ≠ {b, c} := fun h => by
    simpa [hab, hac] using (Finset.ext_iff.1 h a).1 (by simp)
  have h3 : ({a, c} : Finset α) ≠ {b, c} := fun h => by
    simpa [hab, hac] using (Finset.ext_iff.1 h a).1 (by simp)
  have hp : ({a, b, c} : Finset α).powersetCard 2 = {{a, b}, {a, c}, {b, c}} := by
    refine (eq_of_subset_of_card_le (fun s hs => ?_) ?_).symm
    · simp only [mem_insert, mem_singleton] at hs
      rcases hs with rfl | rfl | rfl <;>
        simp [mem_powersetCard, insert_subset_iff, hab, hac, hbc]
    · rw [card_powersetCard, ht]
      exact (card_eq_three.2 ⟨_, _, _, h1, h2, h3, rfl⟩).ge
  have hm : IsMixed A {a, b, c} ↔
      (a ∈ A ∨ b ∈ A ∨ c ∈ A) ∧ (a ∉ A ∨ b ∉ A ∨ c ∉ A) := by
    simp only [IsMixed, Finset.Nonempty, mem_inter, mem_sdiff, mem_insert, mem_singleton]
    grind
  simp only [hp, filter_insert, filter_singleton, isMixed_pair_iff, hm]
  by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;> by_cases hc : c ∈ A <;>
    simp [ha, hb, hc, h1, h2, h3]

/-- Two cut edges of one triangle. -/
def CutAdj (T : Finset (Finset α)) (A : Finset α) (e e' : Finset α) : Prop :=
  IsMixed A e ∧ IsMixed A e' ∧ e.card = 2 ∧ e'.card = 2 ∧ ∃ t ∈ T, e ⊆ t ∧ e' ⊆ t

/-- The cut edges among the first `j` edges of a sequence of vertices. -/
def crossCount (A : Finset α) (q : ℕ → α) (j : ℕ) : ℕ :=
  ((range j).filter fun i => IsMixed A ({q i, q (i + 1)} : Finset α)).card

/-- One more edge adds one crossing when it is cut. -/
theorem crossCount_succ (q : ℕ → α) (j : ℕ) :
    crossCount A q (j + 1) =
      crossCount A q j + if IsMixed A ({q j, q (j + 1)} : Finset α) then 1 else 0 := by
  rw [crossCount, crossCount, range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · simp

/-- The crossings are counted without gaps. -/
theorem exists_crossCount_eq {q : ℕ → α} {m i : ℕ} (hi : i < crossCount A q m) :
    ∃ j < m, IsMixed A ({q j, q (j + 1)} : Finset α) ∧ crossCount A q j = i := by
  induction m with
  | zero => simp [crossCount] at hi
  | succ m ih =>
    by_cases h : i < crossCount A q m
    · obtain ⟨j, hj, hj'⟩ := ih h
      exact ⟨j, by omega, hj'⟩
    · rw [crossCount_succ] at hi
      split_ifs at hi with hm
      · exact ⟨m, by omega, hm, by omega⟩
      · omega

/-- The crossings are counted upwards. -/
theorem crossCount_mono (q : ℕ → α) {i j : ℕ} (h : i ≤ j) :
    crossCount A q i ≤ crossCount A q j :=
  card_le_card (filter_subset_filter _ (range_subset_range.2 h))

/-- The ends of a sequence lie on different sides exactly when the crossings are odd. -/
theorem odd_crossCount_iff (q : ℕ → α) (j : ℕ) :
    Odd (crossCount A q j) ↔ ¬(q 0 ∈ A ↔ q j ∈ A) := by
  induction j with
  | zero => simp [crossCount]
  | succ j ih =>
    rw [crossCount_succ]
    split_ifs with h <;> rw [isMixed_pair_iff] at h
    · rw [Nat.odd_add_one, ih]
      tauto
    · rw [add_zero, ih]
      tauto

/-- The edges of a sequence of vertices. -/
def IsSideEdge (q : ℕ → α) (m : ℕ) (e : Finset α) : Prop :=
  ∃ j < m, e = {q j, q (j + 1)}

/-- Two ends of a boundary edge on neither of the two sides. -/
def BaseAdj (T : Finset (Finset α)) (q₁ : ℕ → α) (m₁ : ℕ) (q₂ : ℕ → α) (m₂ : ℕ) (a b : α) :
    Prop :=
  ({a, b} : Finset α) ∈ boundary T ∧ ¬IsSideEdge q₁ m₁ {a, b} ∧ ¬IsSideEdge q₂ m₂ {a, b}

/-- Two ends of an edge which is not cut. -/
def UncutAdj (T : Finset (Finset α)) (A : Finset α) (a b : α) : Prop :=
  ({a, b} : Finset α) ∈ edges T ∧ (a ∈ A ↔ b ∈ A)

/-- A cut of a disc with two sides from `v` in normal position: the rest of the boundary is not
cut, and from every vertex uncut edges lead to `v` or to the base, or else to both sides. -/
structure IsNormalCut (T : Finset (Finset α)) (A : Finset α) (v : α) (q₁ : ℕ → α) (m₁ : ℕ)
    (q₂ : ℕ → α) (m₂ : ℕ) : Prop where
  isDisc : IsDisc T
  start₁ : q₁ 0 = v
  start₂ : q₂ 0 = v
  injOn₁ : Set.InjOn q₁ (Set.Iic m₁)
  injOn₂ : Set.InjOn q₂ (Set.Iic m₂)
  side₁ : ∀ e, IsSideEdge q₁ m₁ e → e ∈ boundary T
  side₂ : ∀ e, IsSideEdge q₂ m₂ e → e ∈ boundary T
  disjoint : ∀ e, IsSideEdge q₁ m₁ e → ¬IsSideEdge q₂ m₂ e
  base_unmixed : ∀ e ∈ boundary T, ¬IsSideEdge q₁ m₁ e → ¬IsSideEdge q₂ m₂ e → ¬IsMixed A e
  base_joined : Relation.ReflTransGen (BaseAdj T q₁ m₁ q₂ m₂) (q₁ m₁) (q₂ m₂)
  normal : ∀ a ∈ vertices T,
    (∃ b, Relation.ReflTransGen (UncutAdj T A) a b ∧
      (b = v ∨ Relation.ReflTransGen (BaseAdj T q₁ m₁ q₂ m₂) (q₁ m₁) b)) ∨
    ((∃ j ≤ m₁, Relation.ReflTransGen (UncutAdj T A) a (q₁ j)) ∧
      ∃ j ≤ m₂, Relation.ReflTransGen (UncutAdj T A) a (q₂ j))

omit [LinearOrder α] in
/-- The ends of an edge of a sequence differ. -/
theorem ne_of_injOn {q : ℕ → α} {m j : ℕ} (hq : Set.InjOn q (Set.Iic m)) (hj : j < m) :
    q j ≠ q (j + 1) := fun h => by
  have := hq (Set.mem_Iic.2 hj.le) (Set.mem_Iic.2 hj) h
  omega

/-- The edges of a sequence without repetition are told apart by their places. -/
theorem eq_of_seq_pair_eq {q : ℕ → α} {m i j : ℕ} (hq : Set.InjOn q (Set.Iic m)) (hi : i < m)
    (hj : j < m) (h : ({q i, q (i + 1)} : Finset α) = {q j, q (j + 1)}) : i = j := by
  have h1 : q i ∈ ({q j, q (j + 1)} : Finset α) := h ▸ by simp
  have h2 : q (i + 1) ∈ ({q j, q (j + 1)} : Finset α) := h ▸ by simp
  simp only [mem_insert, mem_singleton] at h1 h2
  rcases h1 with h1 | h1
  · exact hq (Set.mem_Iic.2 hi.le) (Set.mem_Iic.2 hj.le) h1
  · have := hq (Set.mem_Iic.2 hi.le) (Set.mem_Iic.2 hj) h1
    rcases h2 with h2 | h2
    · have := hq (Set.mem_Iic.2 hi) (Set.mem_Iic.2 hj.le) h2
      omega
    · have := hq (Set.mem_Iic.2 hi) (Set.mem_Iic.2 hj) h2
      omega

open scoped Classical in
/-- The cut edges joined to a given one through triangles. -/
noncomputable def cutComponent (T : Finset (Finset α)) (A : Finset α) (e : Finset α) :
    Finset (Finset α) :=
  (edges T).filter fun e' => IsMixed A e' ∧ Relation.ReflTransGen (CutAdj T A) e e'

/-- Membership in a component of the cut. -/
theorem mem_cutComponent {e e' : Finset α} :
    e' ∈ cutComponent T A e ↔
      e' ∈ edges T ∧ IsMixed A e' ∧ Relation.ReflTransGen (CutAdj T A) e e' := by
  classical
  simp [cutComponent]

/-- Being joined through triangles is symmetric. -/
theorem cutAdj_symm {e e' : Finset α} (h : Relation.ReflTransGen (CutAdj T A) e e') :
    Relation.ReflTransGen (CutAdj T A) e' e :=
  Relation.ReflTransGen.mono
    (fun _ _ ⟨h1, h2, h3, h4, t, ht, ha, hb⟩ => ⟨h2, h1, h4, h3, t, ht, hb, ha⟩) _ _
    (Relation.reflTransGen_swap.2 h)

/-- The components of two joined edges agree. -/
theorem cutComponent_eq {e e' : Finset α} (h : Relation.ReflTransGen (CutAdj T A) e e') :
    cutComponent T A e = cutComponent T A e' := by
  ext d
  simp only [mem_cutComponent]
  exact ⟨fun hd => ⟨hd.1, hd.2.1, (cutAdj_symm h).trans hd.2.2⟩,
    fun hd => ⟨hd.1, hd.2.1, h.trans hd.2.2⟩⟩

/-- The cut edges of a component in a triangle: none or two. -/
theorem card_cutComponent_pairs (h3 : ∀ t ∈ T, t.card = 3) {e t : Finset α} (ht : t ∈ T) :
    ((t.powersetCard 2).filter (· ∈ cutComponent T A e)).card = 0 ∨
      ((t.powersetCard 2).filter (· ∈ cutComponent T A e)).card = 2 := by
  classical
  rcases ((t.powersetCard 2).filter (· ∈ cutComponent T A e)).eq_empty_or_nonempty with h0 | ⟨d, hd⟩
  · exact Or.inl (by rw [h0, card_empty])
  obtain ⟨hdt, hdC⟩ := mem_filter.1 hd
  obtain ⟨hdt, hd2⟩ := mem_powersetCard.1 hdt
  obtain ⟨-, hdm, hed⟩ := mem_cutComponent.1 hdC
  have heq : (t.powersetCard 2).filter (· ∈ cutComponent T A e) =
      (t.powersetCard 2).filter (IsMixed A ·) := by
    refine filter_congr fun d' hd' => ?_
    obtain ⟨hd't, hd'2⟩ := mem_powersetCard.1 hd'
    exact ⟨fun h => (mem_cutComponent.1 h).2.1, fun h => mem_cutComponent.2
      ⟨mem_edges.2 ⟨hd'2, t, ht, hd't⟩, h, hed.tail ⟨hdm, h, hd2, hd'2, t, ht, hdt, hd't⟩⟩⟩
  rw [heq, card_mixed_pairs (h3 t ht)]
  split_ifs with h
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- A component of the cut of a surface has two ends on the boundary or none. -/
theorem card_cutComponent_boundary (hT : IsSurface T) {e : Finset α} (he : e ∈ edges T)
    (hm : IsMixed A e) :
    ((cutComponent T A e).filter (· ∈ boundary T)).card = 0 ∨
      ((cutComponent T A e).filter (· ∈ boundary T)).card = 2 := by
  classical
  set C := cutComponent T A e
  set U := T.filter fun t => ∃ d ∈ C, d ⊆ t
  -- the incidences
  have hinc : ∑ d ∈ C, degree T d = 2 * U.card := by
    simp only [degree]
    refine (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (r := fun d t => d ⊆ t) (s := C)
      (t := T)).trans ?_
    · rw [mul_comm, ← smul_eq_mul, ← sum_const, sum_filter]
      refine sum_congr rfl fun t ht => ?_
      have hset : C.bipartiteBelow (fun d t => d ⊆ t) t =
          (t.powersetCard 2).filter (· ∈ C) := by
        ext d
        simp only [bipartiteBelow, mem_filter, mem_powersetCard]
        exact ⟨fun h => ⟨⟨h.2, (mem_edges.1 (mem_cutComponent.1 h.1).1).1⟩, h.1⟩,
          fun h => ⟨h.2, h.1.1⟩⟩
      rw [hset]
      split_ifs with h
      · obtain ⟨d, hd, hdt⟩ := h
        refine (card_cutComponent_pairs hT.card_eq ht).resolve_left fun h0 => ?_
        exact (eq_empty_iff_forall_notMem.1 (card_eq_zero.1 h0)) d
          (mem_filter.2 ⟨mem_powersetCard.2 ⟨hdt, (mem_edges.1 (mem_cutComponent.1 hd).1).1⟩, hd⟩)
      · exact card_eq_zero.2 (eq_empty_of_forall_notMem fun d hd => h
          ⟨d, (mem_filter.1 hd).2, (mem_powersetCard.1 (mem_filter.1 hd).1).1⟩)
  have hsplit : ∑ d ∈ C, degree T d + (C.filter (· ∈ boundary T)).card = 2 * C.card := by
    rw [card_filter, ← sum_add_distrib, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun d hd => ?_
    have hdE := (mem_cutComponent.1 hd).1
    split_ifs with h
    · rw [(mem_boundary.1 h).2]
    · rw [degree_eq_two hT.degree_le (mem_sdiff.2 ⟨hdE, h⟩)]
  -- a connected graph has at most one more vertex than edges
  let G : SimpleGraph C := SimpleGraph.fromRel fun a b => CutAdj T A a.1 b.1
  have hGconn : G.Connected := by
    have heC : e ∈ C := mem_cutComponent.2 ⟨he, hm, .refl⟩
    have hne : Nonempty C := ⟨⟨e, heC⟩⟩
    have key : ∀ d, Relation.ReflTransGen (CutAdj T A) e d → ∀ hd : d ∈ C,
        G.Reachable ⟨e, heC⟩ ⟨d, hd⟩ := by
      intro d hd
      induction hd with
      | refl => exact fun _ => SimpleGraph.Reachable.refl _
      | @tail x y hex hxy ih =>
        intro hy
        obtain ⟨hxm, -, hx2, -, t, ht, hxt, -⟩ := id hxy
        have hx : x ∈ C := mem_cutComponent.2 ⟨mem_edges.2 ⟨hx2, t, ht, hxt⟩, hxm, hex⟩
        refine (ih hx).trans ?_
        by_cases hxy' : (⟨x, hx⟩ : C) = ⟨y, hy⟩
        · rw [hxy']
        · exact SimpleGraph.Adj.reachable ⟨hxy', Or.inl hxy⟩
    exact ⟨fun a b => (key a.1 (mem_cutComponent.1 a.2).2.2 a.2).symm.trans
      (key b.1 (mem_cutComponent.1 b.2).2.2 b.2)⟩
  have hedge : Nat.card G.edgeSet ≤ U.card := by
    have hw : ∀ s : G.edgeSet, ∃ t : U, ∀ d ∈ s.1, d.1 ⊆ t.1 := by
      rintro ⟨s, hs⟩
      induction s using Sym2.ind with
      | _ a b =>
        have hadj : G.Adj a b := hs
        obtain ⟨-, h | h⟩ := hadj <;> obtain ⟨-, -, -, -, t, ht, ha, hb⟩ := h
        · refine ⟨⟨t, mem_filter.2 ⟨ht, a.1, a.2, ha⟩⟩, fun d hd => ?_⟩
          rcases Sym2.mem_iff.1 hd with rfl | rfl
          exacts [ha, hb]
        · refine ⟨⟨t, mem_filter.2 ⟨ht, b.1, b.2, ha⟩⟩, fun d hd => ?_⟩
          rcases Sym2.mem_iff.1 hd with rfl | rfl
          exacts [hb, ha]
    choose w hw using hw
    rw [← Fintype.card_coe U, ← Nat.card_eq_fintype_card]
    refine Nat.card_le_card_of_injective w fun ⟨s, hs⟩ ⟨s', hs'⟩ h => Subtype.ext ?_
    have h1 := hw ⟨s, hs⟩
    have h2 := hw ⟨s', hs'⟩
    rw [← h] at h2
    clear h
    generalize w ⟨s, hs⟩ = t at h1 h2
    induction s using Sym2.ind with
    | _ a b => induction s' using Sym2.ind with
      | _ a' b' =>
        have hne : a ≠ b := G.ne_of_adj hs
        have hne' : a' ≠ b' := G.ne_of_adj hs'
        set P := (t.1.powersetCard 2).filter (· ∈ C)
        have hP : P.card ≤ 2 := by
          have hP2 : P.card = 0 ∨ P.card = 2 :=
            card_cutComponent_pairs hT.card_eq (mem_filter.1 t.2).1
          omega
        have hmem : ∀ x : C, x.1 ⊆ t.1 → x.1 ∈ P := fun x hx => mem_filter.2
          ⟨mem_powersetCard.2 ⟨hx, (mem_edges.1 (mem_cutComponent.1 x.2).1).1⟩, x.2⟩
        have hPeq : ({a.1, b.1} : Finset (Finset α)) = P := eq_of_subset_of_card_le
          (by simp [insert_subset_iff, hmem a (h1 a (by simp)), hmem b (h1 b (by simp))])
          (hP.trans (card_pair fun h => hne (Subtype.ext h)).ge)
        have ha' : a'.1 ∈ ({a.1, b.1} : Finset (Finset α)) := hPeq ▸ hmem a' (h2 a' (by simp))
        have hb' : b'.1 ∈ ({a.1, b.1} : Finset (Finset α)) := hPeq ▸ hmem b' (h2 b' (by simp))
        simp only [mem_insert, mem_singleton, ← Subtype.ext_iff] at ha' hb'
        rw [Sym2.eq_iff]
        grind
  have hle := hGconn.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hle
  omega

/-- Along a sequence of edges a function of the vertices changes by the sum of the changes. -/
theorem add_eq_sum_range {q : ℕ → α} {f : α → ZMod 2} {c : Finset α → ZMod 2} {m : ℕ}
    (h : ∀ i < m, f (q i) + f (q (i + 1)) = c {q i, q (i + 1)}) {j : ℕ} (hj : j ≤ m) :
    f (q 0) + f (q j) = ∑ i ∈ range j, c {q i, q (i + 1)} := by
  induction j with
  | zero => simp [CharTwo.add_self_eq_zero]
  | succ j ih =>
    rw [sum_range_succ, ← ih (by omega), ← h j (by omega)]
    grind

namespace IsNormalCut

variable {v : α} {q₁ q₂ : ℕ → α} {m₁ m₂ : ℕ}

/-- The two sides may be exchanged. -/
theorem symm (h : IsNormalCut T A v q₁ m₁ q₂ m₂) : IsNormalCut T A v q₂ m₂ q₁ m₁ := by
  have hba : ∀ a b, BaseAdj T q₁ m₁ q₂ m₂ a b → BaseAdj T q₂ m₂ q₁ m₁ b a := fun a b hab => by
    rw [BaseAdj, Finset.pair_comm b a]
    exact ⟨hab.1, hab.2.2, hab.2.1⟩
  have hback : Relation.ReflTransGen (BaseAdj T q₂ m₂ q₁ m₁) (q₂ m₂) (q₁ m₁) :=
    Relation.ReflTransGen.mono (fun a b hab => hba b a hab) _ _
      (Relation.reflTransGen_swap.2 h.base_joined)
  refine ⟨h.isDisc, h.start₂, h.start₁, h.injOn₂, h.injOn₁, h.side₂, h.side₁,
    fun e h2 h1 => h.disjoint e h1 h2, fun e he h2 h1 => h.base_unmixed e he h1 h2, hback,
    fun a ha => ?_⟩
  rcases h.normal a ha with ⟨b, hab, hb⟩ | hb
  · refine Or.inl ⟨b, hab, hb.imp id fun hb => hback.trans ?_⟩
    exact Relation.ReflTransGen.mono (fun x y hxy => by
      have := hba x y hxy
      rwa [BaseAdj, Finset.pair_comm y x] at this) _ _ hb
  · exact Or.inr hb.symm

/-- An edge function as the change of a function of the vertices vanishing at `v`. -/
theorem exists_side (h : IsNormalCut T A v q₁ m₁ q₂ m₂) (e : Finset α) :
    ∃ f : α → ZMod 2, f v = 0 ∧ ∀ a b, a ≠ b → ({a, b} : Finset α) ∈ edges T →
      f a + f b = if ({a, b} : Finset α) ∈ cutComponent T A e then 1 else 0 := by
  classical
  obtain ⟨ψ, hψ⟩ := h.isDisc.hasTrivialCocycles
    (fun d => if d ∈ cutComponent T A e then 1 else 0) fun t ht => by
      rw [sum_boole]
      rcases card_cutComponent_pairs (A := A) (e := e) h.isDisc.card_eq ht with h0 | h0 <;>
        rw [h0] <;> rfl
  refine ⟨fun x => ψ x + ψ v, CharTwo.add_self_eq_zero _, fun a b hab hE => ?_⟩
  rw [hψ _ hE, sum_pair hab]
  grind

/-- A component of the cut reaches each side. -/
theorem exists_mem_side (h : IsNormalCut T A v q₁ m₁ q₂ m₂) {e : Finset α} (he : e ∈ edges T)
    (hm : IsMixed A e) : ∃ d ∈ cutComponent T A e, IsSideEdge q₂ m₂ d := by
  classical
  by_contra hno
  push Not at hno
  obtain ⟨f, hfv, hf⟩ := h.exists_side e
  -- the function vanishes on the second side and on the base
  have hq : ∀ j ≤ m₂, f (q₂ j) = 0 := by
    intro j hj
    have hs := add_eq_sum_range (q := q₂) (m := m₂) (f := f)
      (c := fun d => if d ∈ cutComponent T A e then 1 else 0)
      (fun i hi => hf _ _ (ne_of_injOn h.injOn₂ hi)
        (mem_boundary.1 (h.side₂ _ ⟨i, hi, rfl⟩)).1) hj
    rw [sum_eq_zero fun i hi => if_neg fun hC => hno _ hC
      ⟨i, (mem_range.1 hi).trans_le hj, rfl⟩, h.start₂, hfv, zero_add] at hs
    exact hs
  have hbase : ∀ a b, Relation.ReflTransGen (BaseAdj T q₁ m₁ q₂ m₂) a b → f a = f b := by
    intro a b hab
    induction hab with
    | refl => rfl
    | @tail x y _ hxy ih =>
      obtain ⟨hB, h1, h2⟩ := hxy
      refine ih.trans ?_
      rcases eq_or_ne x y with rfl | hne
      · rfl
      have := hf x y hne (mem_boundary.1 hB).1
      rw [if_neg fun hC => h.base_unmixed _ hB h1 h2 (mem_cutComponent.1 hC).2.1] at this
      exact CharTwo.add_eq_zero.1 this
  have hlink : ∀ a b, Relation.ReflTransGen (UncutAdj T A) a b → f a = f b := by
    intro a b hab
    induction hab with
    | refl => rfl
    | @tail x y _ hxy ih =>
      refine ih.trans ?_
      rcases eq_or_ne x y with rfl | hne
      · rfl
      have := hf x y hne hxy.1
      rw [if_neg fun hC => ?_] at this
      · exact CharTwo.add_eq_zero.1 this
      · have := isMixed_pair_iff.1 (mem_cutComponent.1 hC).2.1
        have := hxy.2
        tauto
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 (mem_edges.1 he).1
  have hzero : ∀ x ∈ vertices T, f x = 0 := fun x hx => by
    rcases h.normal x hx with ⟨y, hxy, rfl | hy⟩ | ⟨-, j, hj, hxy⟩
    · rw [hlink x y hxy, hfv]
    · rw [hlink x y hxy, ← hbase _ _ hy, hbase _ _ h.base_joined, hq m₂ le_rfl]
    · rw [hlink x _ hxy, hq j hj]
  have hsum := hf a b hab he
  rw [if_pos (mem_cutComponent.2 ⟨he, hm, .refl⟩),
    hzero a (vertices_edges_subset (mem_vertices.2 ⟨_, he, by simp⟩)),
    hzero b (vertices_edges_subset (mem_vertices.2 ⟨_, he, by simp⟩))] at hsum
  simp at hsum

/-- A component of the cut crosses a side once. -/
theorem eq_of_mem_side (h : IsNormalCut T A v q₁ m₁ q₂ m₂) {e : Finset α} (he : e ∈ edges T)
    (hm : IsMixed A e) {d d' : Finset α} (hd : d ∈ cutComponent T A e)
    (hd' : d' ∈ cutComponent T A e) (hs : IsSideEdge q₁ m₁ d) (hs' : IsSideEdge q₁ m₁ d') :
    d = d' := by
  classical
  obtain ⟨x, hx, hxs⟩ := h.exists_mem_side he hm
  by_contra hne
  have hsub : ({d, d', x} : Finset (Finset α)) ⊆
      (cutComponent T A e).filter (· ∈ boundary T) := by
    simp [insert_subset_iff, hd, hd', hx, h.side₁ d hs, h.side₁ d' hs', h.side₂ x hxs]
  have h1 : d ≠ x := fun he => h.disjoint d hs (he ▸ hxs)
  have h2 : d' ≠ x := fun he => h.disjoint d' hs' (he ▸ hxs)
  have := card_le_card hsub
  rw [card_eq_three.2 ⟨d, d', x, hne, h1, h2, rfl⟩] at this
  rcases card_cutComponent_boundary h.isDisc.toIsSurface he hm with h0 | h0 <;> omega

/-- **The count of components between `v` and a vertex.** -/
theorem exists_potential (h : IsNormalCut T A v q₁ m₁ q₂ m₂) :
    ∃ N : α → ℕ, N v = 0 ∧
      (∀ a b, a ≠ b → ({a, b} : Finset α) ∈ edges T →
        if IsMixed A ({a, b} : Finset α) then N a = N b + 1 ∨ N b = N a + 1 else N a = N b) ∧
      (∀ j ≤ m₁, N (q₁ j) = crossCount A q₁ j) ∧ (∀ j ≤ m₂, N (q₂ j) = crossCount A q₂ j) ∧
      crossCount A q₁ m₁ = crossCount A q₂ m₂ ∧
      (∀ e ∈ edges T, IsMixed A e → ∃ i < m₁,
        IsMixed A ({q₁ i, q₁ (i + 1)} : Finset α) ∧ e.sup N = crossCount A q₁ i + 1) ∧
      ∀ e ∈ edges T, IsMixed A e → ∀ e' ∈ edges T, IsMixed A e' → e.sup N = e'.sup N →
        Relation.ReflTransGen (CutAdj T A) e e' := by
  classical
  set 𝒞 := ((edges T).filter (IsMixed A ·)).image (cutComponent T A)
  have hrep : ∀ C ∈ 𝒞, ∃ e ∈ edges T, IsMixed A e ∧ cutComponent T A e = C := fun C hC => by
    obtain ⟨e, he, rfl⟩ := mem_image.1 hC
    exact ⟨e, (mem_filter.1 he).1, (mem_filter.1 he).2, rfl⟩
  have hf : ∀ C : Finset (Finset α), ∃ f : α → ZMod 2, C ∈ 𝒞 → f v = 0 ∧
      ∀ a b, a ≠ b → ({a, b} : Finset α) ∈ edges T →
        f a + f b = if ({a, b} : Finset α) ∈ C then 1 else 0 := fun C => by
    by_cases hC : C ∈ 𝒞
    · obtain ⟨e, he, hm, rfl⟩ := hrep C hC
      obtain ⟨f, hf⟩ := h.exists_side e
      exact ⟨f, fun _ => hf⟩
    · exact ⟨0, fun hC' => absurd hC' hC⟩
  choose f hf using hf
  let F : α → Finset (Finset (Finset α)) := fun x => 𝒞.filter fun C => f C x = 1
  have hF : ∀ {x C}, C ∈ F x ↔ C ∈ 𝒞 ∧ f C x = 1 := mem_filter
  have hZ : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have hstep : ∀ a b, a ≠ b → ({a, b} : Finset α) ∈ edges T →
      ∀ C ∈ 𝒞, ((C ∈ F a ↔ C ∈ F b) ↔ ({a, b} : Finset α) ∉ C) := by
    intro a b hab hE C hC
    have := (hf C hC).2 a b hab hE
    rw [hF, hF]
    rcases hZ (f C a) with ha | ha <;> rcases hZ (f C b) with hb | hb <;>
      simp only [ha, hb, hC, true_and] at this ⊢ <;> split_ifs at this <;> simp_all
  set N : α → ℕ := fun x => (F x).card with hN
  have hNv : N v = 0 := card_eq_zero.2 (eq_empty_of_forall_notMem fun C hC => by
    obtain ⟨hC, h1⟩ := hF.1 hC
    rw [(hf C hC).1] at h1
    exact zero_ne_one h1)
  have hedge : ∀ a b, a ≠ b → ({a, b} : Finset α) ∈ edges T →
      if IsMixed A ({a, b} : Finset α) then N a = N b + 1 ∨ N b = N a + 1 else N a = N b := by
    intro a b hab hE
    split_ifs with hm
    · set C₀ := cutComponent T A ({a, b} : Finset α)
      have hC₀ : C₀ ∈ 𝒞 := mem_image.2 ⟨_, mem_filter.2 ⟨hE, hm⟩, rfl⟩
      have hiff : ∀ C ∈ 𝒞, ((C ∈ F a ↔ C ∈ F b) ↔ C ≠ C₀) := fun C hC => by
        rw [hstep a b hab hE C hC]
        obtain ⟨e, -, -, rfl⟩ := hrep C hC
        exact not_congr ⟨fun h => cutComponent_eq (mem_cutComponent.1 h).2.2,
          fun h => h ▸ mem_cutComponent.2 ⟨hE, hm, .refl⟩⟩
      have hC₀' : ¬(C₀ ∈ F a ↔ C₀ ∈ F b) := fun h => (hiff C₀ hC₀).1 h rfl
      have hoff : ∀ C, C ≠ C₀ → (C ∈ F a ↔ C ∈ F b) := fun C hne => by
        by_cases hC : C ∈ 𝒞
        · exact (hiff C hC).2 hne
        · simp [hF, hC]
      by_cases ha : C₀ ∈ F a
      · left
        have heq : F a = insert C₀ (F b) := by
          ext C
          rcases eq_or_ne C C₀ with rfl | hne
          · simp [ha]
          · simp [hne, hoff C hne]
        rw [hN]
        simp only
        rw [heq, card_insert_of_notMem fun hb => hC₀' ⟨fun _ => hb, fun _ => ha⟩]
      · right
        have hb : C₀ ∈ F b := by tauto
        have heq : F b = insert C₀ (F a) := by
          ext C
          rcases eq_or_ne C C₀ with rfl | hne
          · simp [hb]
          · simp [hne, hoff C hne]
        rw [hN]
        simp only
        rw [heq, card_insert_of_notMem ha]
    · refine congrArg card (Finset.ext fun C => ?_)
      by_cases hC : C ∈ 𝒞
      · refine (hstep a b hab hE C hC).2 fun hmem => hm ?_
        obtain ⟨e, -, -, rfl⟩ := hrep C hC
        exact (mem_cutComponent.1 hmem).2.1
      · simp [hF, hC]
  have hcount : ∀ {q q' : ℕ → α} {m m' : ℕ}, IsNormalCut T A v q m q' m' →
      ∀ j ≤ m, N (q j) = crossCount A q j := by
    intro q q' m m' h' j hj
    have hE : ∀ {i}, i < m → ({q i, q (i + 1)} : Finset α) ∈ edges T := fun hi =>
      (mem_boundary.1 (h'.side₁ _ ⟨_, hi, rfl⟩)).1
    symm
    refine card_bij (fun i _ => cutComponent T A ({q i, q (i + 1)} : Finset α)) ?_ ?_ ?_
    · intro i hi
      obtain ⟨hij, hm⟩ := mem_filter.1 hi
      have hij := mem_range.1 hij
      have hC : cutComponent T A ({q i, q (i + 1)} : Finset α) ∈ 𝒞 :=
        mem_image.2 ⟨_, mem_filter.2 ⟨hE (by omega), hm⟩, rfl⟩
      refine hF.2 ⟨hC, ?_⟩
      have hs := add_eq_sum_range (q := q) (m := m) (f := f _)
        (c := fun d => if d ∈ cutComponent T A ({q i, q (i + 1)} : Finset α) then 1 else 0)
        (fun l hl => (hf _ hC).2 _ _ (ne_of_injOn h'.injOn₁ hl) (hE hl)) hj
      rw [h'.start₁, (hf _ hC).1, zero_add, sum_eq_single i, if_pos
        (mem_cutComponent.2 ⟨hE (by omega), hm, .refl⟩)] at hs
      · exact hs
      · intro l hl hne
        refine if_neg fun hlC => hne (eq_of_seq_pair_eq h'.injOn₁
          (by have := mem_range.1 hl; omega) (show i < m by omega) ?_)
        exact h'.eq_of_mem_side (hE (show i < m by omega)) hm hlC
          (mem_cutComponent.2 ⟨hE (by omega), hm, .refl⟩)
          ⟨l, by have := mem_range.1 hl; omega, rfl⟩ ⟨i, by omega, rfl⟩
      · exact fun hni => absurd (mem_range.2 hij) hni
    · intro i hi i' hi' heq
      obtain ⟨hij, hm⟩ := mem_filter.1 hi
      obtain ⟨hij', hm'⟩ := mem_filter.1 hi'
      have hij := mem_range.1 hij
      have hij' := mem_range.1 hij'
      refine eq_of_seq_pair_eq h'.injOn₁ (show i < m by omega) (show i' < m by omega) ?_
      exact h'.eq_of_mem_side (hE (show i < m by omega)) hm
        (mem_cutComponent.2 ⟨hE (by omega), hm, .refl⟩)
        (heq ▸ mem_cutComponent.2 ⟨hE (show i' < m by omega), hm', .refl⟩)
        ⟨i, by omega, rfl⟩ ⟨i', by omega, rfl⟩
    · intro C hC
      obtain ⟨hC, hfC⟩ := hF.1 hC
      have hs := add_eq_sum_range (q := q) (m := m) (f := f C)
        (c := fun d => if d ∈ C then 1 else 0)
        (fun l hl => (hf C hC).2 _ _ (ne_of_injOn h'.injOn₁ hl) (hE hl)) hj
      rw [h'.start₁, (hf C hC).1, zero_add, hfC] at hs
      obtain ⟨i, hi, hne⟩ := exists_ne_zero_of_sum_ne_zero (hs ▸ one_ne_zero)
      rw [ne_eq, ite_eq_right_iff, Classical.not_imp] at hne
      obtain ⟨e, -, -, rfl⟩ := hrep C hC
      obtain ⟨-, hm, hei⟩ := mem_cutComponent.1 hne.1
      exact ⟨i, mem_filter.2 ⟨hi, hm⟩, (cutComponent_eq hei).symm⟩
  have hbase : ∀ a b, Relation.ReflTransGen (BaseAdj T q₁ m₁ q₂ m₂) a b → N a = N b := by
    intro a b hab
    induction hab with
    | refl => rfl
    | @tail x y _ hxy ih =>
      obtain ⟨hB, h1, h2⟩ := hxy
      refine ih.trans ?_
      rcases eq_or_ne x y with rfl | hne
      · rfl
      simpa [if_neg (h.base_unmixed _ hB h1 h2)] using hedge x y hne (mem_boundary.1 hB).1
  have h₁ := hcount h
  refine ⟨N, hNv, hedge, h₁, hcount h.symm, ?_, ?_⟩
  · rw [← h₁ m₁ le_rfl, ← hcount h.symm m₂ le_rfl, hbase _ _ h.base_joined]
  · -- the index is constant on components and tells the crossings of the first side apart
    have hpair : ∀ e e', CutAdj T A e e' → e.sup N = e'.sup N := by
      rintro e e' ⟨hm, hm', he2, he2', t, ht, het, he't⟩
      rcases eq_or_ne e e' with rfl | hne
      · rfl
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 he2
      obtain ⟨c, d, hcd, rfl⟩ := card_eq_two.1 he2'
      -- a common end and two ends on one side
      obtain ⟨x, y, z, hyz, hxy, hxz, h1, h2⟩ : ∃ x y z, y ≠ z ∧ x ≠ y ∧ x ≠ z ∧
          ({a, b} : Finset α) = {x, y} ∧ ({c, d} : Finset α) = {x, z} := by
        have h3 := h.isDisc.card_eq t ht
        have hc : c = a ∨ c = b ∨ d = a ∨ d = b := by
          by_contra hcon
          push Not at hcon
          have : ({a, b, c, d} : Finset α).card ≤ t.card := card_le_card (by
            simp [insert_subset_iff] at het he't ⊢
            exact ⟨het.1, het.2, he't.1, he't.2⟩)
          rw [h3, card_insert_of_notMem, card_insert_of_notMem, card_pair hcd] at this
          · omega
          · simp; grind
          · simp; grind
        rcases hc with rfl | rfl | rfl | rfl
        · exact ⟨_, b, d, fun h => hne (by subst h; rfl), hab, hcd, rfl, rfl⟩
        · exact ⟨_, a, d, fun h => hne (by subst h; exact Finset.pair_comm _ _), hab.symm, hcd,
            Finset.pair_comm _ _, rfl⟩
        · exact ⟨_, b, c, fun h => hne (by subst h; exact Finset.pair_comm _ _), hab, hcd.symm,
            rfl, Finset.pair_comm _ _⟩
        · exact ⟨_, a, c, fun h => hne (by subst h; rfl), hab.symm, hcd.symm,
            Finset.pair_comm _ _, Finset.pair_comm _ _⟩
      rw [h1] at hm het ⊢
      rw [h2] at hm' he't ⊢
      have hyzE : ({y, z} : Finset α) ∈ edges T := mem_edges.2 ⟨card_pair hyz, t, ht, by
        simp only [insert_subset_iff, singleton_subset_iff] at het he't ⊢
        exact ⟨het.2, he't.2⟩⟩
      have hum : ¬IsMixed A ({y, z} : Finset α) := by
        rw [isMixed_pair_iff]
        rw [isMixed_pair_iff] at hm
        rw [isMixed_pair_iff] at hm'
        tauto
      have := hedge y z hyz hyzE
      rw [if_neg hum] at this
      simp [this]
    have hside : ∀ e ∈ edges T, IsMixed A e → ∃ i < m₁, IsMixed A ({q₁ i, q₁ (i + 1)} : Finset α) ∧
        Relation.ReflTransGen (CutAdj T A) e {q₁ i, q₁ (i + 1)} ∧
        e.sup N = crossCount A q₁ i + 1 := by
      intro e he hm
      obtain ⟨d, hd, i, hi, rfl⟩ := h.symm.exists_mem_side he hm
      obtain ⟨-, hdm, hed⟩ := mem_cutComponent.1 hd
      refine ⟨i, hi, hdm, hed, ?_⟩
      have hconst : ∀ d, Relation.ReflTransGen (CutAdj T A) e d → e.sup N = d.sup N := fun d hd => by
        induction hd with
        | refl => rfl
        | tail _ hxy ih => exact ih.trans (hpair _ _ hxy)
      rw [hconst _ hed, sup_insert, sup_singleton, h₁ i hi.le, h₁ (i + 1) hi, crossCount,
        crossCount, range_add_one, filter_insert, if_pos hdm, card_insert_of_notMem (by simp)]
      exact max_eq_right (Nat.le_succ _)
    refine ⟨fun e he hm => ?_, fun e he hm e' he' hm' heq => ?_⟩
    · obtain ⟨i, hi, him, -, h1⟩ := hside e he hm
      exact ⟨i, hi, him, h1⟩
    obtain ⟨i, hi, him, hei, h1⟩ := hside e he hm
    obtain ⟨i', hi', him', hei', h2⟩ := hside e' he' hm'
    suffices i = i' by subst this; exact hei.trans (cutAdj_symm hei')
    have hcc : crossCount A q₁ i = crossCount A q₁ i' := by omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have : crossCount A q₁ i < crossCount A q₁ i' := card_lt_card ⟨filter_subset_filter _
        (range_subset_range.2 hlt.le), fun hs => by
          have := hs (mem_filter.2 ⟨mem_range.2 hlt, him⟩)
          simp at this⟩
      omega
    · have : crossCount A q₁ i' < crossCount A q₁ i := card_lt_card ⟨filter_subset_filter _
        (range_subset_range.2 hlt.le), fun hs => by
          have := hs (mem_filter.2 ⟨mem_range.2 hlt, him'⟩)
          simp at this⟩
      omega

end IsNormalCut

end Canon.TriangleSurface
