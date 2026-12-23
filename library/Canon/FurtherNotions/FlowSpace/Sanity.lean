/-
Tests for flow spaces.
-/
import Canon.Lemmas.ComparisonTheorems.Anosov.ExistsFlowSpace
import Canon.Lemmas.ComparisonTheorems.Anosov.IntegersFlowSpace
import Canon.Lemmas.ComparisonTheorems.Anosov.QuasiIsometry

/-!
# Tests for flow spaces
-/

namespace ComparisonTheorems.Anosov.FlowSpaceSanity

open Set

universe u

/-! ### The integers -/

section Integers

open Integers

/-- Two parallel lines with opposite flows are a flow space of the integers. -/
theorem exists_flow_eq : ∃ X : FlowSpace gen TwoLines, X.flow = TwoLines.flow :=
  ⟨TwoLines.flowSpace, rfl⟩

/-- On the line on which the flow runs up the first end is the lower one, on the other line it is
the upper one. -/
theorem ends_twoLines (X : FlowSpace gen TwoLines) (h : X.flow = TwoLines.flow) (p : TwoLines) :
    (X.ends p).1 = (point (-p.side), point p.side) :=
  Prod.ext ((h ▸ X.runsTo_fst p).eq closure_gen (TwoLines.flowSpace.runsTo_fst p))
    ((h ▸ X.runsTo_snd p).eq closure_gen (TwoLines.flowSpace.runsTo_snd p))

/-- One line is not enough: the flow spaces of the integers are not connected. -/
theorem not_preconnectedSpace {U : Type*} [MetricSpace U] [MulAction (Multiplicative ℤ) U]
    (X : FlowSpace gen U) : ¬ PreconnectedSpace U := fun _ => by
  obtain ⟨p, hp⟩ := X.isQuotientMap_ends.surjective (TwoLines.ends ⟨1, 0⟩)
  obtain ⟨q, hq⟩ := X.isQuotientMap_ends.surjective (TwoLines.ends ⟨-1, 0⟩)
  have h : TwoLines.ends ⟨1, 0⟩ = TwoLines.ends ⟨-1, 0⟩ := by
    rw [← hp, ← hq]
    exact PreconnectedSpace.constant ‹_› X.isQuotientMap_ends.continuous
  exact absurd ((TwoLines.ends_eq_ends_iff _ _).1 h) (by decide)

/-- The flow spaces of the integers have exactly two flow lines. -/
theorem exists_two_lines {U : Type*} [MetricSpace U] [MulAction (Multiplicative ℤ) U]
    (X : FlowSpace gen U) : ∃ p q, (∀ t, X.flow t p ≠ q) ∧
      ∀ r, (∃ t, X.flow t p = r) ∨ ∃ t, X.flow t q = r := by
  obtain ⟨p, hp⟩ := X.isQuotientMap_ends.surjective (TwoLines.ends ⟨1, 0⟩)
  obtain ⟨q, hq⟩ := X.isQuotientMap_ends.surjective (TwoLines.ends ⟨-1, 0⟩)
  refine ⟨p, q, fun t h => ?_, fun r => ?_⟩
  · have := (X.ends_eq_iff p q).2 ⟨t, h⟩
    rw [hp, hq, TwoLines.ends_eq_ends_iff] at this
    exact absurd this (by decide)
  · obtain ⟨v, hv⟩ := TwoLines.isQuotientMap_ends.surjective (X.ends r)
    refine (Int.units_eq_one_or v.side).imp (fun h => (X.ends_eq_iff p r).1 ?_)
      fun h => (X.ends_eq_iff q r).1 ?_
    · rw [hp, ← hv, TwoLines.ends_eq_ends_iff, h]
    · rw [hq, ← hv, TwoLines.ends_eq_ends_iff, h]

end Integers

/-! ### Hyperbolic groups -/

variable {G : Type*} [Group G] {S : Set G} {U : Type u} [MetricSpace U] [MulAction G U]

/-- The space of the flow lines is the space of the pairs of distinct points of the boundary. -/
theorem exists_homeomorph_pairs (X : FlowSpace S U) :
    ∃ (s : Setoid U) (e : Quotient s ≃ₜ {p : GroupBoundary S × GroupBoundary S // p.1 ≠ p.2}),
      (∀ u v, s u v ↔ ∃ t, X.flow t u = v) ∧ ∀ u, e ⟦u⟧ = X.ends u :=
  ⟨Setoid.ker X.ends, Topology.IsQuotientMap.homeomorph
    (f := ⟨X.ends, X.isQuotientMap_ends.continuous⟩) X.isQuotientMap_ends, X.ends_eq_iff,
    fun _ => rfl⟩

/-- The ends of the flow lines are determined by the flow. -/
theorem ends_eq_of_flow_eq (hgen : Subgroup.closure S = ⊤) (X Y : FlowSpace S U)
    (h : X.flow = Y.flow) : X.ends = Y.ends := by
  have := X.properSpace
  have := X.isIsometricSMul
  have := X.properlyDiscontinuousSMul
  exact funext fun u => Subtype.ext (Prod.ext
    ((h ▸ X.runsTo_fst u).eq hgen (Y.runsTo_fst u)) ((h ▸ X.runsTo_snd u).eq hgen (Y.runsTo_snd u)))

/-- The group moves the ends with the points. -/
theorem ends_smul (hgen : Subgroup.closure S = ⊤) (X : FlowSpace S U) (g : G) (u : U) :
    (X.ends (g • u)).1 = g • (X.ends u).1 :=
  X.ends_smul hgen g u

/-- The flow has no periodic points. -/
theorem eq_zero_of_flow_eq_self (hG : Group.IsWordHyperbolic G) (hS : S.Finite)
    (hgen : Subgroup.closure S = ⊤) (X : FlowSpace S U) {t : ℝ} {u : U} (h : X.flow t u = u) :
    t = 0 := by
  obtain ⟨L, -, h1⟩ := X.exists_abs_le_wordLength hG hS hgen
  obtain ⟨M, hM⟩ := h1 {u} isCompact_singleton
  have h2 : ∀ n : ℕ, X.flow (n * t) u = u := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, add_one_mul, X.flow.map_add, h, ih]
  by_contra ht
  obtain ⟨n, hn⟩ := exists_nat_gt ((L * FockGoncharov.wordLength S 1 + M) / |t|)
  have h3 := hM u rfl (n * t) 1 (by rw [inv_one, one_smul, h2]; rfl)
  rw [div_lt_iff₀ (abs_pos.2 ht)] at hn
  rw [abs_mul, Nat.abs_cast] at h3
  linarith

/-- Every hyperbolic group has a flow space, and that of an infinite one is not empty. -/
theorem exists_flowSpace {G : Type u} [Group G] {S : Set G} (hG : Group.IsWordHyperbolic G)
    (hS : S.Finite) (hgen : Subgroup.closure S = ⊤) :
    ∃ (V : Type u) (_ : MetricSpace V) (_ : MulAction G V), Nonempty (FlowSpace S V) ∧
      (Infinite G → Nonempty V) := by
  obtain ⟨V, _, _, ⟨X⟩⟩ := Anosov.exists_flowSpace hG hS hgen
  refine ⟨V, _, _, ⟨X⟩, fun _ => ?_⟩
  obtain ⟨_, -, -, h⟩ := X.exists_isCompact_flow hG hS hgen
  exact ⟨(h 1).choose⟩

/-- A finite group has the empty flow space only. -/
theorem isEmpty_of_finite [Finite G] (X : FlowSpace S U) : IsEmpty U := by
  refine ⟨fun u => ?_⟩
  obtain ⟨r, -⟩ := X.runsTo_snd u
  obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite r.1
  wlog hlt : i < j
  · exact this X u r j i hij.symm h.symm (by omega)
  have h1 := r.2 i j hlt.le
  have h2 : FockGoncharov.wordLength S 1 = 0 := Nat.le_zero.1 (Nat.sInf_le ⟨[], rfl, by simp, rfl⟩)
  rw [h, inv_mul_cancel, h2] at h1
  omega

/-- **The clauses of the sources.** Up to an equivariant homeomorphism that keeps the flow and the
ends of the flow lines, the orbit maps of the group and the flow lines are quasi-isometric
embeddings. -/
theorem exists_quasiIsometric (X : FlowSpace S U) (hG : Group.IsWordHyperbolic G) (hS : S.Finite)
    (hgen : Subgroup.closure S = ⊤) :
    ∃ (V : Type u) (_ : MetricSpace V) (_ : MulAction G V) (Y : FlowSpace S V) (e : U ≃ₜ V),
      (∀ (g : G) u, e (g • u) = g • e u) ∧ (∀ t u, e (X.flow t u) = Y.flow t (e u)) ∧
      (∀ u, Y.ends (e u) = X.ends u) ∧
      (∀ v : V, ∃ C : ℝ, ∀ g h : G,
        |dist (g • v) (h • v) - FockGoncharov.wordLength S (g⁻¹ * h)| ≤ C) ∧
      ∃ L C : ℝ, 0 < L ∧ ∀ v s t, |s - t| / L - C ≤ dist (Y.flow s v) (Y.flow t v) ∧
        dist (Y.flow s v) (Y.flow t v) ≤ L * |s - t| + C :=
  X.exists_quasiIsometric hG hS hgen

end ComparisonTheorems.Anosov.FlowSpaceSanity
