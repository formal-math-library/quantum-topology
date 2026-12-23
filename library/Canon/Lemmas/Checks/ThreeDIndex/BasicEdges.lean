/-
Which edges are basic: the omitted ones form a maximal tree with a loop or a triangle.
-/
import Canon.Lemmas.ThreeDIndex.BasicEdges
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Basic edges and omitted edges

Basic edges are those whose rows form a basis of the lattice spanned by all rows.  They do not
depend on the quad choice.  With one cusp all edges but any one are basic; with more cusps the edges
outside a maximal tree together with a loop, or with one more side of a triangle, are basic.
-/

noncomputable section

open Finset

namespace Checks.ThreeDIndex

open TuraevViro TuraevViro.GluedTetrahedra ThreeDIndex.OddCycleBasis

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The lattice spanned by the rows of all edges. -/
def rowLattice (T : GluedTetrahedra M) (Q : T.Tet → Fin 3) : Submodule ℤ (T.Tet → ℤ × ℤ) :=
  Submodule.span ℤ (Set.range (T.edgeEquationRow Q))

/-- Basic edges are as many edges as tetrahedra less cusps whose rows are an integer basis of the
lattice of all rows. -/
theorem isBasicEdges_iff_exists_basis {Q : T.Tet → Fin 3} {B : Finset T.Edge} :
    T.IsBasicEdges Q B ↔ B.card + Fintype.card T.Cusp = Fintype.card T.Tet ∧
      ∃ b : Module.Basis {e // e ∈ B} ℤ (rowLattice T Q),
        ∀ e, (b e : T.Tet → ℤ × ℤ) = T.edgeEquationRow Q e.1 := by
  refine and_congr_right fun _ => ⟨fun ⟨hli, hsp⟩ => ?_, fun ⟨b, hb⟩ => ⟨?_, fun e => ?_⟩⟩
  · have hs : Submodule.span ℤ (Set.range fun e : {e // e ∈ B} => T.edgeEquationRow Q e.1) =
        rowLattice T Q := le_antisymm
      (Submodule.span_mono (Set.range_comp_subset_range _ (T.edgeEquationRow Q)))
      (Submodule.span_le.2 (Set.range_subset_iff.2 hsp))
    refine ⟨(Module.Basis.span hli).map (LinearEquiv.ofEq _ _ hs), fun e => ?_⟩
    simp [Module.Basis.span_apply]
  · have he : (fun e : {e // e ∈ B} => T.edgeEquationRow Q e.1) = (rowLattice T Q).subtype ∘ b :=
      funext fun e => (hb e).symm
    rw [he]
    exact b.linearIndependent.map' (rowLattice T Q).subtype (Submodule.ker_subtype _)
  · have hmem : T.edgeEquationRow Q e ∈ rowLattice T Q := Submodule.subset_span ⟨e, rfl⟩
    have := (Submodule.map_span (rowLattice T Q).subtype (Set.range b)).symm
    rw [b.span_eq, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp] at this
    convert hmem using 1
    convert this using 3
    exact funext fun e => (hb e).symm

/-- Edges are basic exactly when there is one omitted edge for each cusp and every weight is
congruent, modulo the redundant ones, to exactly one that vanishes on the omitted edges. -/
theorem isBasicEdges_iff_omitted (hT : T.IsTorusCusped) {Q : T.Tet → Fin 3} {B : Finset T.Edge} :
    T.IsBasicEdges Q B ↔ B.card + Fintype.card T.Cusp = Fintype.card T.Edge ∧
      (∀ k ∈ T.redundantWeights, (∀ e ∉ B, k e = 0) → k = 0) ∧
        ∀ k : T.Edge → ℤ, ∃ l ∈ T.redundantWeights, ∀ e ∉ B, k e = l e := by
  classical
  rw [hT.card_edge_eq_card_tet]
  refine and_congr_right fun _ => and_congr ⟨fun h k hk h0 => ?_, fun h => ?_⟩
    ⟨fun h k => ?_, fun h e => ?_⟩
  · have hkB := T.extendWeights_restrict B k h0
    have hsum : ∑ i : {e // e ∈ B}, k i.1 • T.edgeEquationRow Q i.1 = 0 := by
      rw [← T.sum_extendWeights_smul Q B fun i => k i.1, hkB,
        (T.sum_smul_edgeEquationRow_eq_zero_iff Q k).2 hk]
    funext e
    by_cases he : e ∈ B
    · exact Fintype.linearIndependent_iff.1 h _ hsum ⟨e, he⟩
    · exact h0 e he
  · refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
    have h0 := h _ ((T.sum_smul_edgeEquationRow_eq_zero_iff Q _).1
      ((T.sum_extendWeights_smul Q B g).trans hg)) fun e he => by simp [extendWeights, he]
    simpa [extendWeights, i.2] using congrFun h0 i.1
  · obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1
      (Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ (k e) (h e) :
        ∑ e, k e • T.edgeEquationRow Q e ∈
          Submodule.span ℤ (Set.range fun e : {e // e ∈ B} => T.edgeEquationRow Q e.1))
    refine ⟨k - T.extendWeights B g, ?_, fun e he => by simp [extendWeights, he]⟩
    rw [← T.sum_smul_edgeEquationRow_eq_zero_iff Q]
    simp only [Pi.sub_apply, sub_smul, sum_sub_distrib, T.sum_extendWeights_smul Q B g, hg,
      sub_self]
  · obtain ⟨l, hl, hkl⟩ := h fun e' => if e' = e then 1 else 0
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun i => (if i.1 = e then 1 else 0) - l i.1, ?_⟩
    rw [← T.sum_extendWeights_smul Q B,
      T.extendWeights_restrict B (fun e' => (if e' = e then 1 else 0) - l e') fun e' he => by
        rw [hkl e' he, sub_self]]
    simp only [sub_smul, sum_sub_distrib, (T.sum_smul_edgeEquationRow_eq_zero_iff Q l).2 hl,
      ite_smul, one_smul, zero_smul, sum_ite_eq', mem_univ, if_true, sub_zero]

/-- Which edges are basic does not depend on the quad choice. -/
theorem isBasicEdges_congr (hT : T.IsTorusCusped) (Q Q' : T.Tet → Fin 3) {B : Finset T.Edge} :
    T.IsBasicEdges Q B ↔ T.IsBasicEdges Q' B := by
  rw [isBasicEdges_iff_omitted hT, isBasicEdges_iff_omitted hT]

/-- Omitted edges that determine and realise labels of the cusps leave basic edges. -/
theorem isBasicEdges_of_isBasisOn [DecidableEq T.Edge] (hT : T.IsTorusCusped)
    {p q : T.Edge → T.Cusp} (hpq : ∀ e, T.ends e = s(p e, q e)) {X : Finset T.Edge}
    (hX : IsBasisOn p q univ X) (Q : T.Tet → Fin 3) : T.IsBasicEdges Q Xᶜ := by
  have hjoin : ∀ (w : T.Cusp → ℤ) t {a b}, a ≠ b → w (p (T.joinEdge t a b)) +
      w (q (T.joinEdge t a b)) = w (Quot.mk _ (t, a)) + w (Quot.mk _ (t, b)) := by
    intro w t a b h
    rcases Sym2.eq_iff.1 ((hpq _).symm.trans (T.ends_joinEdge t h)) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rw [h1, h2]
    ring
  refine (isBasicEdges_iff_omitted hT).2 ⟨?_, fun k hk h0 => ?_, fun k => ?_⟩
  · rw [← card_univ (α := T.Cusp), ← hX.card_eq, card_compl]
    exact Nat.sub_add_cancel (card_le_univ X)
  · obtain ⟨w, hw⟩ := (T.mem_redundantWeights_iff k).1 hk
    have hw' : ∀ e, w (p e) + w (q e) = 2 * k e := fun e => by
      obtain ⟨t, a, b, h, rfl⟩ := T.exists_joinEdge e
      rw [hjoin w t h, hw t a b h]
    have h1 := hX.unique w fun e he => by rw [hw', h0 e (by simpa using he), mul_zero]
    funext e
    have h2 := hw' e
    rw [h1 _ (mem_univ _), h1 _ (mem_univ _)] at h2
    simp only [Pi.zero_apply]
    omega
  · obtain ⟨w, hw, hpar⟩ := hX.realise k
    choose l hl using fun e => hpar (p e) (mem_univ _) (q e) (mem_univ _)
      (.single ⟨e, Or.inl ⟨rfl, rfl⟩⟩)
    refine ⟨l, (T.mem_redundantWeights_iff l).2 ⟨w, fun t a b h => ?_⟩, fun e he => ?_⟩
    · have := hl (T.joinEdge t a b)
      rw [hjoin w t h] at this
      omega
    · have := hw e (by simpa using he)
      have := hl e
      omega

/-- **With one cusp any one edge may be omitted:** all the others are basic. -/
theorem isBasicEdges_erase [DecidableEq T.Edge] (hT : T.IsTorusCusped)
    (h : Fintype.card T.Cusp = 1) (Q : T.Tet → Fin 3) (e : T.Edge) :
    T.IsBasicEdges Q (univ.erase e) := by
  classical
  obtain ⟨c, hc⟩ := Fintype.card_eq_one_iff.1 h
  rw [← Finset.compl_singleton]
  refine isBasicEdges_of_isBasisOn hT (p := fun _ => c) (q := fun _ => c) (fun e' => ?_)
    ⟨by simp [h], by simp, fun w hw d _ => ?_, fun s => ⟨fun _ => s e, by simp [two_mul], by simp⟩⟩
    Q
  · obtain ⟨a, b, hab⟩ : ∃ a b, T.ends e' = s(a, b) := Sym2.ind (fun a b => ⟨a, b, rfl⟩) (T.ends e')
    rw [hab, hc a, hc b]
    rfl
  · have := hw e (mem_singleton_self e)
    rw [hc d]
    omega

/-! ### Maximal trees with a loop or a triangle -/

/-- A **maximal tree** in the graph of the cusps and the edges: edges that join any two cusps, one
less than there are cusps. -/
def IsMaximalTree (T : GluedTetrahedra M) (Y : Finset T.Edge) : Prop :=
  Y.card + 1 = Fintype.card T.Cusp ∧
    ∀ c d : T.Cusp, Relation.ReflTransGen (fun a b => ∃ e ∈ Y, T.ends e = s(a, b)) c d

section Graph

variable {V E : Type*} [DecidableEq V] [DecidableEq E] {p q : E → V}

omit [DecidableEq V] [DecidableEq E] in
/-- A loop determines and realises the label of its vertex. -/
theorem isBasisOn_loop {a : V} {x : E} (hp : p x = a) (hq : q x = a) :
    IsBasisOn p q {a} {x} := by
  refine ⟨by simp, by simp [hp, hq], fun w hw d hd => ?_, fun s => ⟨fun _ => s x, ?_, by simp⟩⟩
  · have := hw x (mem_singleton_self x)
    rw [hp, hq] at this
    rw [mem_singleton.1 hd]
    omega
  · simp [two_mul]

/-- A triangle determines and realises the labels of its vertices. -/
theorem isBasisOn_triangle {a b c : V} {x y z : E} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hx : s(p x, q x) = s(a, b)) (hy : s(p y, q y) = s(b, c)) (hz : s(p z, q z) = s(c, a)) :
    IsBasisOn p q {a, b, c} {x, y, z} := by
  have sums {e : E} {u v : V} (h : s(p e, q e) = s(u, v)) (w : V → ℤ) :
      w (p e) + w (q e) = w u + w v := by
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    ring
  have mem {e : E} {u v : V} (h : s(p e, q e) = s(u, v)) (S : Finset V) (hu : u ∈ S)
      (hv : v ∈ S) : p e ∈ S ∧ q e ∈ S := by
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    exacts [⟨hu, hv⟩, ⟨hv, hu⟩]
  have hxy : x ≠ y := by rintro rfl; rcases Sym2.eq_iff.1 (hx.symm.trans hy) with h | h <;> tauto
  have hyz : y ≠ z := by rintro rfl; rcases Sym2.eq_iff.1 (hy.symm.trans hz) with h | h <;> tauto
  have hxz : x ≠ z := by rintro rfl; rcases Sym2.eq_iff.1 (hx.symm.trans hz) with h | h <;> tauto
  refine ⟨?_, fun e he => ?_, fun w hw d hd => ?_, fun s => ?_⟩
  · rw [card_eq_three.2 ⟨x, y, z, hxy, hxz, hyz, rfl⟩,
      card_eq_three.2 ⟨a, b, c, hab, hca.symm, hbc, rfl⟩]
  · simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl
    exacts [mem hx _ (by simp) (by simp), mem hy _ (by simp) (by simp),
      mem hz _ (by simp) (by simp)]
  · have e1 := hw x (by simp)
    have e2 := hw y (by simp)
    have e3 := hw z (by simp)
    rw [sums hx] at e1
    rw [sums hy] at e2
    rw [sums hz] at e3
    simp only [mem_insert, mem_singleton] at hd
    rcases hd with rfl | rfl | rfl <;> omega
  · let w : V → ℤ := fun v => if v = a then s x + s z - s y else if v = b then s x + s y - s z
      else s y + s z - s x
    have ha : w a = s x + s z - s y := if_pos rfl
    have hb : w b = s x + s y - s z := by simp only [w, if_neg hab.symm, if_true]
    have hc : w c = s y + s z - s x := by simp only [w, if_neg hca, if_neg hbc.symm]
    refine ⟨w, fun e he => ?_, fun u hu v hv _ => ?_⟩
    · simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · rw [sums hx, ha, hb]; ring
      · rw [sums hy, hb, hc]; ring
      · rw [sums hz, hc, ha]; ring
    · simp only [mem_insert, mem_singleton] at hu hv
      rw [Int.even_iff]
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        simp only [ha, hb, hc] <;> omega

/-- Along connecting edges a part on which labels are determined and realised grows to all. -/
theorem exists_isBasisOn_univ [Fintype V] {Z : Finset E}
    (hZ : ∀ c d, Relation.ReflTransGen (fun a b => ∃ e ∈ Z, s(p e, q e) = s(a, b)) c d)
    {S : Finset V} {X : Finset E} (h : IsBasisOn p q S X) (hS : S.Nonempty) (hX : X ⊆ Z) :
    ∃ X' ⊆ Z, IsBasisOn p q univ X' := by
  induction hn : Fintype.card V - S.card generalizing S X with
  | zero =>
    refine ⟨X, hX, ?_⟩
    rwa [← (card_eq_iff_eq_univ S).1 (le_antisymm (card_le_univ S) (by omega))]
  | succ n ih =>
    obtain ⟨r, hr⟩ := hS
    obtain ⟨d, hd⟩ : ∃ d, d ∉ S := by
      by_contra hall
      push Not at hall
      rw [eq_univ_iff_forall.2 hall, card_univ] at hn
      omega
    obtain ⟨a, b, ha, hb, e, he, hab⟩ : ∃ a b, a ∈ S ∧ b ∉ S ∧ ∃ e ∈ Z, s(p e, q e) = s(a, b) := by
      by_contra hall
      push Not at hall
      refine hd ?_
      have key : ∀ c, Relation.ReflTransGen (fun a b => ∃ e ∈ Z, s(p e, q e) = s(a, b)) r c →
          c ∈ S := fun c hc => by
        induction hc with
        | refl => exact hr
        | tail _ hbc ihc =>
          obtain ⟨e, he, h'⟩ := hbc
          by_contra hn'
          exact hall _ _ ihc hn' e he h'
      exact key d (hZ r d)
    refine ih (h.attach (e := e) (c := b) (d := a) ?_ hb ha) (insert_nonempty _ _)
      (insert_subset he hX) ?_
    · rcases Sym2.eq_iff.1 hab with h' | h'
      exacts [Or.inr h', Or.inl h']
    · rw [card_insert_of_notMem hb]
      omega

end Graph

/-- **The edges outside a maximal tree with a loop or a triangle are basic:** one omits a maximal
tree and one more edge, which is a loop or closes a triangle with two edges of the tree. -/
theorem isBasicEdges_of_isMaximalTree [DecidableEq T.Edge] (hT : T.IsTorusCusped)
    (Q : T.Tet → Fin 3) {Y : Finset T.Edge} (hY : IsMaximalTree T Y) {x : T.Edge} (hx : x ∉ Y)
    (h : (∃ a, T.ends x = s(a, a)) ∨ ∃ a b c, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ T.ends x = s(a, b) ∧
      (∃ y ∈ Y, T.ends y = s(b, c)) ∧ ∃ z ∈ Y, T.ends z = s(c, a)) :
    T.IsBasicEdges Q (insert x Y)ᶜ := by
  classical
  choose pq hpq using fun e => (show ∃ x : T.Cusp × T.Cusp, T.ends e = s(x.1, x.2) from
    ⟨(T.ends e).out, (T.ends e).out_eq.symm⟩)
  have hconn : ∀ c d : T.Cusp, Relation.ReflTransGen
      (fun a b => ∃ e ∈ insert x Y, s((pq e).1, (pq e).2) = s(a, b)) c d := fun c d =>
    Relation.ReflTransGen.mono (fun a b ⟨e, he, hab⟩ =>
      ⟨e, mem_insert_of_mem he, (hpq e).symm.trans hab⟩) c d (hY.2 c d)
  obtain ⟨S, X, hX, hS, hsub⟩ : ∃ S X, IsBasisOn (fun e => (pq e).1) (fun e => (pq e).2) S X ∧
      S.Nonempty ∧ X ⊆ insert x Y := by
    rcases h with ⟨a, ha⟩ | ⟨a, b, c, hab, hbc, hca, h1, ⟨y, hy, h2⟩, z, hz, h3⟩
    · have := Sym2.eq_iff.1 ((hpq x).symm.trans ha)
      exact ⟨{a}, {x}, isBasisOn_loop (by tauto) (by tauto), singleton_nonempty a, by simp⟩
    · refine ⟨{a, b, c}, {x, y, z}, isBasisOn_triangle hab hbc hca ((hpq x).symm.trans h1)
        ((hpq y).symm.trans h2) ((hpq z).symm.trans h3), insert_nonempty _ _, ?_⟩
      simp only [insert_subset_iff, singleton_subset_iff, mem_insert]
      tauto
  obtain ⟨X', hsub', hX'⟩ := exists_isBasisOn_univ hconn hX hS hsub
  have : X' = insert x Y := eq_of_subset_of_card_le hsub' (by
    rw [hX'.card_eq, card_univ, card_insert_of_notMem hx, hY.1])
  exact this ▸ isBasicEdges_of_isBasisOn hT hpq hX' Q

end Checks.ThreeDIndex

end
