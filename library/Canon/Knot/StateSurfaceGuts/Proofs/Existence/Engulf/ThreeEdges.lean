/-
Three edges fix a component of a section.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Engulf.RimTrace

/-!
# Three edges fix a component

Of three edges in their order round the rim, two disjoint components of a section cannot both
meet all, as points of one would separate points of the other.

## Main results

* `SkeinStructure.Guts.DiscSystem.ThinPosition.component_eq_of_three_edges`
-/

open Set Topology Metric
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts.DiscSystem.ThinPosition

variable {X : Type*} [TopologicalSpace X] [T2Space X] {P C : Set X} {m : ℕ} {D : DiscSystem P m}

/-- **Three edges fix a component.** -/
theorem component_eq_of_three_edges (T : D.ThinPosition C) {i : Fin m}
    {z z' : closedBall (0 : ℂ) 1} {A : Set (Fin (D.sides i))} (h3 : 3 ≤ A.ncard)
    (hA : A ⊆ D.meetingEdges C i z) (hA' : A ⊆ D.meetingEdges C i z') :
    connectedComponentIn (D.middleTrace C i) z = connectedComponentIn (D.middleTrace C i) z' := by
  obtain ⟨a, b, c, ha, hb, hc, hab, hbc⟩ : ∃ a b c, a ∈ A ∧ b ∈ A ∧ c ∈ A ∧ a < b ∧ b < c := by
    classical
    let s := A.toFinite.toFinset
    have hs : 3 ≤ s.card := by rwa [← ncard_eq_toFinset_card A]
    have hmem : ∀ n, s.orderEmbOfFin rfl n ∈ A := fun n =>
      A.toFinite.mem_toFinset.1 (s.orderEmbOfFin_mem rfl n)
    exact ⟨_, _, _, hmem ⟨0, by omega⟩, hmem ⟨1, by omega⟩, hmem ⟨2, by omega⟩,
      (s.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.2 zero_lt_one),
      (s.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.2 one_lt_two)⟩
  have hk : (0 : ℝ) < D.sides i := Nat.cast_pos.2 a.pos
  -- points of an edge come before those of a later one, within one turn
  have hpt : ∀ {j : Fin (D.sides i)} {v}, j ∈ D.meetingEdges C i v →
      ∃ θ, rimPoint θ ∈ connectedComponentIn (D.middleTrace C i) v ∧
        π * (2 * (j : ℕ)) ≤ θ * D.sides i ∧ θ * D.sides i ≤ π * (2 * (j : ℕ) + 1) := by
    rintro j v ⟨_, h, θ, ⟨h0, h1⟩, rfl⟩
    exact ⟨θ, h, (div_le_iff₀ hk).1 h0, (le_div_iff₀ hk).1 h1⟩
  have hord : ∀ {j j' : Fin (D.sides i)} {θ θ' : ℝ}, j < j' →
      π * (2 * (j : ℕ)) ≤ θ * D.sides i → θ * D.sides i ≤ π * (2 * (j : ℕ) + 1) →
      π * (2 * (j' : ℕ)) ≤ θ' * D.sides i → θ' * D.sides i ≤ π * (2 * (j' : ℕ) + 1) →
      θ < θ' ∧ θ' < θ + 2 * π := by
    intro j j' θ θ' hjj h1 h2 h3 h4
    have e1 : ((j : ℕ) : ℝ) + 1 ≤ (j' : ℕ) := by exact_mod_cast hjj
    have e2 : ((j' : ℕ) : ℝ) + 1 ≤ D.sides i := by exact_mod_cast j'.isLt
    have e0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
    constructor <;> nlinarith [Real.pi_pos]
  obtain ⟨pa, hpa, a0, a1⟩ := hpt (hA ha)
  obtain ⟨pb, hpb, b0, b1⟩ := hpt (hA hb)
  obtain ⟨pc, hpc, c0, c1⟩ := hpt (hA hc)
  obtain ⟨qa, hqa, a0', a1'⟩ := hpt (hA' ha)
  obtain ⟨qb, hqb, b0', b1'⟩ := hpt (hA' hb)
  obtain ⟨qc, hqc, c0', c1'⟩ := hpt (hA' hc)
  have hac := hab.trans hbc
  rcases lt_trichotomy pa qa with h | rfl | h
  · exact T.component_eq_of_alternate h (hord hab a0' a1' b0 b1).1
      (hord hbc b0 b1 c0' c1').1 (hord hac a0 a1 c0' c1').2 hpa hpb hqa hqc
  · rw [connectedComponentIn_eq hpa, connectedComponentIn_eq hqa]
  · exact (T.component_eq_of_alternate h (hord hab a0 a1 b0' b1').1
      (hord hbc b0' b1' c0 c1).1 (hord hac a0' a1' c0 c1).2 hqa hqb hpa hpc).symm

end SkeinStructure.Guts.DiscSystem.ThinPosition

end
