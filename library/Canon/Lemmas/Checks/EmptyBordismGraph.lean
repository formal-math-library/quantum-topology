import Canon.Lemmas.CGP.ClosedGraph
import Canon.Lemmas.CGP.VoidGraph

/-!
# Ribbon graphs in the empty bordism

A ribbon graph without neighbourhood has neither ribbons nor coupons.  So an empty bordism has
exactly one ribbon graph.

## Main results

* `Checks.EmptyBordismGraph.eq_void_of_nhd_eq_empty`: graphs without neighbourhood.
* `Checks.EmptyBordismGraph.nonempty_unique`: the graph in an empty bordism.
-/

open BordismB CGP QuantumGroup.UnrolledSl2 RibbonGraphB Set

universe u v

noncomputable section

namespace Checks.EmptyBordismGraph

section Diagram

open CategoryTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A diagram without points in the open cube is the one without ribbons and coupons. -/
theorem eq_void_of_disjoint {D : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    (h : D.support ∩ openCube = ∅) : D = Diagram.void rfl rfl := by
  have hr (ρ : Fin D.graph.ribbons) : False := by
    have hρ : D.strand ρ 2⁻¹ ∈ openCube :=
      D.strand_mem_openCube ρ _ ⟨by norm_num, by norm_num⟩ fun e _ => by
        cases e <;> norm_num [level]
    exact h.subset ⟨Or.inl (mem_iUnion.2 ⟨ρ, _, ⟨by norm_num, by norm_num⟩, rfl⟩), hρ⟩
  have hc (c : Fin D.graph.coupons) : False := by
    have h₀ : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := by simp [unitSquare]
    exact h.subset ⟨Or.inr (mem_iUnion.2 ⟨c, _, h₀, rfl⟩), D.plaque_mem_openCube c _ h₀⟩
  obtain ⟨⟨m, n, d, a, l, _, _, _⟩, ⟨X, f⟩, s, t, p⟩ := D
  obtain rfl : m = 0 := Nat.eq_zero_of_not_pos fun hm => hr ⟨0, hm⟩
  obtain rfl : n = 0 := Nat.eq_zero_of_not_pos fun hn => hc ⟨0, hn⟩
  obtain rfl : d = fun r => r.elim0 := funext fun r => r.elim0
  obtain rfl : a = fun r => r.elim0 := funext fun r => r.elim0
  obtain rfl : l = fun c => c.elim0 := funext fun c => c.elim0
  obtain rfl : X = fun r => r.elim0 := funext fun r => r.elim0
  obtain rfl : f = fun c => c.elim0 := funext fun c => c.elim0
  obtain rfl : s = fun r => r.elim0 := funext fun r => r.elim0
  obtain rfl : t = fun r => r.elim0 := funext fun r => r.elim0
  obtain rfl : p = fun c => c.elim0 := funext fun c => c.elim0
  rfl

end Diagram

variable {r : ℕ} [NeZero r] {S S' : DecoratedSurface r} {W : BordismB S.surface S'.surface}

/-- A ribbon graph without neighbourhood is the one without ribbons and coupons. -/
theorem eq_void_of_nhd_eq_empty {T : CobordismGraph (S := S) (S' := S') W} (h : T.nhd = ∅) :
    ∃ hS hS', T = .void hS hS' W := by
  have hne : ¬T.nhd.Nonempty := not_nonempty_iff_eq_empty.2 h
  have hS : S.marks = ∅ := eq_empty_of_forall_notMem fun p hp =>
    let ⟨_, _, h₁, _⟩ := T.marks_bottom p hp
    hne h₁
  have hS' : S'.marks = ∅ := eq_empty_of_forall_notMem fun p hp =>
    let ⟨_, _, h₁, _⟩ := T.marks_top p hp
    hne h₁
  refine ⟨hS, hS', ?_⟩
  have hb := T.bottom_eq_empty hS
  have ht := T.top_eq_empty hS'
  obtain ⟨b, t, D, N, χ, _, hD⟩ := T
  obtain rfl : b = Boundary.empty := hb
  obtain rfl : t = Boundary.empty := ht
  obtain rfl : N = ∅ := h
  obtain rfl := eq_void_of_disjoint (subset_empty_iff.1 hD)
  obtain rfl : χ = fun h => (not_nonempty_empty h).elim := funext fun h => (hne h).elim
  rfl

/-- An empty bordism has exactly one ribbon graph. -/
theorem nonempty_unique [IsEmpty W.carrier] :
    Nonempty (Unique (CobordismGraph (S := S) (S' := S') W)) := by
  have hS : S.marks = ∅ := eq_empty_of_forall_notMem fun p _ => isEmptyElim (W.inEnd p.pt)
  have hS' : S'.marks = ∅ := eq_empty_of_forall_notMem fun p _ => isEmptyElim (W.outEnd p.pt)
  refine ⟨⟨⟨.void hS hS' W⟩, fun T => ?_⟩⟩
  obtain ⟨_, _, h⟩ := eq_void_of_nhd_eq_empty (T := T) <|
    eq_empty_of_forall_notMem fun p hp => isEmptyElim (T.chart ⟨p, hp⟩ p)
  exact h

end Checks.EmptyBordismGraph
