/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FundamentalGroup.PointPush
import Canon.Lemmas.HomotopyFinite.ClassifyingSpaceMaps
import Canon.Lemmas.HomotopyFinite.NeighbourhoodExtension
import Canon.Topology.EilenbergMacLane

/-!
# Pointed maps from a compact manifold to a `K(G, 1)`

Two pointed maps from a compact connected manifold to a `K(G, 1)` that induce the same homomorphism
of fundamental groups are homotopic, with the base point fixed.

## Main results

* `IsEilenbergMacLaneOneB.homotopicRel_of_map_eq`
* `IsEilenbergMacLaneOneB.exists_map_eq_conj`
-/

open HomotopyFinite

namespace IsEilenbergMacLaneOneB

variable {X G M : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace M]

theorem homotopicRel_of_map_eq (hX : IsEilenbergMacLaneOneB G X) [T2Space M] [CompactSpace M]
    [PathConnectedSpace M] {n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {m : M} {x : X}
    {a b : C(M, X)} (ha : a m = x) (hb : b m = x)
    (h : ∀ α, FundamentalGroup.Concat.map a ha α = FundamentalGroup.Concat.map b hb α) :
    a.HomotopicRel b {m} := by
  have := hX.1
  obtain ⟨U, -, hsurj, hinj⟩ := exists_transport_of_mulEquiv x (hX.2 x).1.some
  obtain ⟨N, C, hC, e, r, hr⟩ := exists_retract_gridComplex_euclidean M n
  let τ := pullTransport U a
  let τ' := pullTransport U b
  have hU : ∀ q : Path m m, τ.toFun q = τ'.toFun q := fun q => by
    have h₁ := h (.mk q)
    rw [FundamentalGroup.Concat.map_mk, FundamentalGroup.Concat.map_mk] at h₁
    have h₂ {f : C(M, X)} (hf : f m = x) : (pullTransport U f).toFun q =
        U.toFun ((q.map f.continuous).cast hf.symm hf.symm) :=
      U.toFun_congr (q.map f.continuous) _ fun _ => rfl
    rw [h₂ ha, h₂ hb]
    exact U.map_homotopic (Path.Homotopic.Quotient.eq.1
      (congrArg (fun c => FundamentalGroup.toPath c.unop) h₁))
  let p : ∀ y, Path m y := PathConnectedSpace.somePath m
  let k : M → G := fun y => (τ.toFun (p y))⁻¹ * τ'.toFun (p y)
  have hk : τ' = τ.gauge k := PathTransport.ext' fun {y z} γ => by
    have h₁ := hU (((p y).trans γ).trans (p z).symm)
    simp only [PathTransport.map_trans, PathTransport.toFun_symm] at h₁
    have h₂ : τ'.toFun γ = (τ'.toFun (p y))⁻¹ * (τ'.toFun (p y) * τ'.toFun γ *
      (τ'.toFun (p z))⁻¹) * τ'.toFun (p z) := by group
    rw [h₂, ← h₁, PathTransport.gauge_toFun]
    simp only [k]
    group
  obtain ⟨H, hH⟩ := exists_homotopy_evalAt hsurj hinj (fun y => (hX.2 y).2) hC e r hr a b k hk
  refine (isCollapsible_of_chartedSpace (E := EuclideanSpace ℝ (Fin n)) m).homotopicRel ha hb H
    (δ := (H.evalAt m).cast ha.symm hb.symm) (fun t => rfl) (hinj _ _ ?_)
  rw [U.map_refl, U.toFun_congr ((H.evalAt m).cast ha.symm hb.symm) (H.evalAt m) fun _ => rfl, hH]
  exact (inv_mul_eq_one.2 (hU _)).symm

/-- An inner automorphism of the fundamental group of a closed manifold that is a `K(G, 1)` is
induced by a self-map, which is unique up to homotopy. -/
theorem exists_map_eq_conj (hX : IsEilenbergMacLaneOneB G X) [T2Space X] [CompactSpace X] {n : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] {x : X} (κ : FundamentalGroup.Concat X x) :
    ∃ (h : C(X, X)) (hx : h x = x), (∀ α, FundamentalGroup.Concat.map h hx α = κ⁻¹ * α * κ) ∧
      ∀ (h' : C(X, X)) (hx' : h' x = x),
        (∀ α, FundamentalGroup.Concat.map h' hx' α = κ⁻¹ * α * κ) → h'.HomotopicRel h {x} := by
  have := hX.1
  obtain ⟨h, hx, H⟩ := (isCollapsible_of_chartedSpace (E := EuclideanSpace ℝ (Fin n))
    x).exists_map_eq_conj κ
  exact ⟨h, hx, H, fun h' hx' H' => hX.homotopicRel_of_map_eq (n := n) hx' hx fun α =>
    (H' α).trans (H α).symm⟩

end IsEilenbergMacLaneOneB
