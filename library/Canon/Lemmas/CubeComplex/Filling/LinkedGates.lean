/-
Long stretches between two members of a linked set.
-/
import Canon.Lemmas.CubeComplex.Filling.LinkedSet

/-!
# Long stretches in linked sets

Two members of a linked set that separate two vertices leave a long stretch between the gates of
these vertices on a set cut by the first.

## Main results

* `CubeComplex.HalfspaceSystem.IsLinkedSet.exists_cutsSet_lt_dist_gate`: long stretches.
-/

namespace CubeComplex.HalfspaceSystem

variable {V P ι : Type*} {X : HalfspaceSystem V P} {C : ι → Set V} {δ B R : ℕ} {O : Set P}

/-- Two members of a linked set separating two vertices leave a long stretch between their gates
on a set cut by the first. -/
theorem IsLinkedSet.exists_cutsSet_lt_dist_gate (hO : X.IsLinkedSet C R O)
    (hP : X.HasBoundedOverlaps C δ B) (hR : 1000 * (δ + B + 1) ≤ R) {p q : P} (hp : p ∈ O)
    (hq : q ∈ O) (hpq : p ≠ q) {x y : V} (hpx : X.side p x ≠ X.side p y)
    (hqx : X.side q x ≠ X.side q y) :
    ∃ i, X.CutsSet (C i) p ∧ ∀ u v, X.IsGate (C i) x u → X.IsGate (C i) y v →
      R / 2 < X.graph.dist u v := by
  obtain ⟨s, P', I, hch, -, h0, h1⟩ := hO p hp q hq hpq
  have hs : 0 < s := Nat.pos_of_ne_zero fun e => hpq (h0.symm.trans (e ▸ h1))
  have hcut : X.CutsSet (C (I 0)) p := h0 ▸ hch.cuts 0 hs
  refine ⟨I 0, hcut, fun u v hu hv => ?_⟩
  have : Nonempty V := ⟨x⟩
  obtain ⟨a₁, ha₁, a₂, ha₂, hne⟩ := hcut
  have huv : X.side p u ≠ X.side p v := by
    rwa [hu.side_eq_of_cuts ha₁ ha₂ hne, hv.side_eq_of_cuts ha₁ ha₂ hne]
  obtain ⟨c, c', hs', hc₁, -⟩ := exists_step_between huv
  have hcI : c ∈ C (I 0) := hP.convex _ u hu.1 v hv.1 c hc₁
  -- the far hyperplane pushes the gate of one of the two vertices away from `c`
  have key : ∀ {w g : V}, X.IsGate (C (I 0)) w g → X.side q c ≠ X.side q w →
      R < X.graph.dist c g + (2 * B + 3 * δ) := by
    intro w g hg hside
    obtain ⟨z, z', hz, hzb, -⟩ := exists_step_between hside
    obtain ⟨yy, hy0, hy1, -, hyi, -, hmid, hlong⟩ :=
      hch.exists_corners hP hR (h0 ▸ hs') (h1 ▸ hz)
    obtain ⟨gz, hgz⟩ := (hP.convex (I 0)).exists_isGate (hP.nonempty _) z
    have e1 := hgz.dist_eq (hyi 0 hs)
    have e2 := hgz.dist_eq hcI
    have e3 := ((isGate_self hcI).between_gates hgz hg hzb).dist_add
    have e4 := hmid 1 (by omega)
    have e5 := hlong 0 hs
    rw [hy0] at e5
    simp only [Nat.zero_add] at e1 e4 e5
    have e6 := SimpleGraph.dist_comm (G := X.graph) (u := yy 1) (v := z)
    have e7 := SimpleGraph.dist_comm (G := X.graph) (u := gz) (v := c)
    have e8 := SimpleGraph.dist_comm (G := X.graph) (u := z) (v := c)
    omega
  have hd := hc₁.dist_add
  by_cases hqc : X.side q c = X.side q x
  · have := key hv (hqc ▸ hqx)
    omega
  · have := key hu hqc
    rw [SimpleGraph.dist_comm (u := u) (v := c)] at hd
    omega

end CubeComplex.HalfspaceSystem
