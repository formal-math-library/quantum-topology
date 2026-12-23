/-
Handles with equal feet are homeomorphic relative to the incoming end.
-/
import Canon.Lemmas.BordismPresentation.Generation.Handle.Basic
import Canon.Lemmas.Manifold.DiffeomorphComp
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Connected.Basic

/-!
# Matching the pieces of two handles

A handle is glued from the pieces of its decomposition.  So two handles of index one whose feet
are the same parametrised discs, and any two handles of index zero, are homeomorphic by a map
which is the identity of the incoming end.

## Main results

* `BordismPresentation.Handle.exists_homeomorph_of_pieces`: spaces glued alike from two pieces.
* `BordismPresentation.Handle.IsOneHandle.comp_equiv`: a change of parameters of the feet.
* `BordismPresentation.Handle.IsOneHandle.exists_homeomorph`: handles of index one with equal
  feet.
* `BordismPresentation.Handle.IsOneHandle.exists_inEnd_mem_connectedComponent`: every component of
  a handle of index one meets the incoming end.
-/

open scoped Manifold ContDiff unitInterval
open Set Function Metric BordismB

noncomputable section

namespace BordismPresentation.Handle

/-- Two compact Hausdorff spaces covered by two pieces each, the pieces matched so that the
overlaps correspond, are homeomorphic by a map which respects the pieces. -/
theorem exists_homeomorph_of_pieces {X Y A B : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [TopologicalSpace Y] [T2Space Y] [TopologicalSpace A] [CompactSpace A]
    [TopologicalSpace B] [CompactSpace B] {c : A → X} {h : B → X} {c' : A → Y} {h' : B → Y}
    (hc : Continuous c) (hh : Continuous h) (hc' : Continuous c') (hh' : Continuous h')
    (hci : Injective c) (hhi : Injective h) (hci' : Injective c') (hhi' : Injective h')
    (hu : range c ∪ range h = univ) (hu' : range c' ∪ range h' = univ)
    (hm : ∀ p q, c p = h q ↔ c' p = h' q) :
    ∃ ψ : X ≃ₜ Y, (∀ p, ψ (c p) = c' p) ∧ ∀ q, ψ (h q) = h' q := by
  let Φ : A ⊕ B → X := Sum.elim c h
  let Φ' : A ⊕ B → Y := Sum.elim c' h'
  have hsurj : Surjective Φ := fun x => by
    rcases (hu.symm ▸ mem_univ x : x ∈ range c ∪ range h) with ⟨p, rfl⟩ | ⟨q, rfl⟩
    exacts [⟨.inl p, rfl⟩, ⟨.inr q, rfl⟩]
  have hsurj' : Surjective Φ' := fun y => by
    rcases (hu'.symm ▸ mem_univ y : y ∈ range c' ∪ range h') with ⟨p, rfl⟩ | ⟨q, rfl⟩
    exacts [⟨.inl p, rfl⟩, ⟨.inr q, rfl⟩]
  have hker : ∀ u v, Φ u = Φ v ↔ Φ' u = Φ' v := by
    rintro (p | q) (p' | q')
    · exact hci.eq_iff.trans hci'.eq_iff.symm
    · exact hm p q'
    · exact eq_comm.trans ((hm p' q).trans eq_comm)
    · exact hhi.eq_iff.trans hhi'.eq_iff.symm
  let f : X → Y := fun x => Φ' (surjInv hsurj x)
  have hf : ∀ u, f (Φ u) = Φ' u := fun u => (hker _ _).1 (surjInv_eq hsurj _)
  have hfc : Continuous f := by
    have hΦ : Continuous Φ := continuous_sumElim.2 ⟨hc, hh⟩
    rw [(hΦ.isClosedMap.isQuotientMap hΦ hsurj).continuous_iff]
    exact (continuous_sumElim.2 ⟨hc', hh'⟩).congr fun u => (hf u).symm
  have hfb : Bijective f := by
    refine ⟨fun x x' e => ?_, fun y => ?_⟩
    · obtain ⟨u, rfl⟩ := hsurj x
      obtain ⟨v, rfl⟩ := hsurj x'
      rw [hf, hf] at e
      exact (hker u v).2 e
    · obtain ⟨u, rfl⟩ := hsurj' y
      exact ⟨Φ u, hf u⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hfb) hfc,
    fun p => hf (.inl p), fun q => hf (.inr q)⟩

variable {L L' M' : ClosedOrientedManifold 2} {W : BordismB L L'}
  {d : Bool → EuclideanSpace ℝ (Fin 2) → L.carrier}

/-- The parameters of the feet may be changed by a linear isometry, the same for the two. -/
theorem IsOneHandle.comp_equiv (hW : IsOneHandle W d)
    (ρ : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)) (hρ : ∀ v, ‖ρ v‖ = ‖v‖) :
    IsOneHandle W fun i => d i ∘ ρ := by
  obtain ⟨hd, c, h, hc, hh, hhi, hu, h0, h1, hm⟩ := hW
  have hmem : ∀ v, v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ↔ ρ v ∈ closedBall 0 1 :=
    fun v => by simp [hρ]
  let r : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ρ.toHomeomorph.subtype hmem
  refine ⟨⟨fun i => (Diffeomorph.isLocalDiffeomorph_comp_diffeomorph_iff ρ.toDiffeomorph).2
      (hd.isLocalDiffeomorph i), hd.injective.comp (injective_id.prodMap ρ.injective)⟩,
    c, h ∘ Prod.map id r, hc, hh.comp (continuous_id.prodMap r.continuous),
    hhi.comp (injective_id.prodMap r.injective), ?_, fun z => h0 (r z), fun z => h1 (r z),
    fun q hq => hm (q.1, r q.2) hq⟩
  rw [(surjective_id.prodMap r.surjective).range_comp]
  exact hu

/-- Handles of index one with the same parametrised feet are homeomorphic relative to the
incoming end. -/
theorem IsOneHandle.exists_homeomorph {W' : BordismB L M'}
    {d' : Bool → EuclideanSpace ℝ (Fin 2) → L.carrier} (hW : IsOneHandle W d)
    (hW' : IsOneHandle W' d')
    (he : ∀ i, ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, d i v = d' i v) :
    ∃ ψ : W.carrier ≃ₜ W'.carrier, ∀ x, ψ (W.inEnd x) = W'.inEnd x := by
  obtain ⟨-, c, h, hc, hh, hhi, hu, h0, h1, hm⟩ := hW
  obtain ⟨-, c', h', hc', hh', hhi', hu', h0', h1', hm'⟩ := hW'
  obtain ⟨ψ, hψ, -⟩ := exists_homeomorph_of_pieces hc.continuous hh hc'.continuous hh'
    hc.injective hhi hc'.injective hhi' hu hu' fun p q => by
      obtain ⟨t, z⟩ := q
      constructor <;> intro e
      · rcases hm _ ⟨p, e⟩ with rfl | rfl
        · rw [h0] at e
          rw [hc.injective e, h0', he false z z.2]
        · rw [h1] at e
          rw [hc.injective e, h1', he true z z.2]
      · rcases hm' _ ⟨p, e⟩ with rfl | rfl
        · rw [h0'] at e
          rw [hc'.injective e, h0, he false z z.2]
        · rw [h1'] at e
          rw [hc'.injective e, h1, he true z z.2]
  exact ⟨ψ, fun x => by rw [← hc.apply_zero, hψ, hc'.apply_zero]⟩

/-- A point of a cylinder on the incoming end is connected to that end. -/
theorem IsEndCylinder.inEnd_mem_connectedComponent {c : L.carrier × I → W.carrier}
    (hc : IsEndCylinder W c) (p : L.carrier × I) :
    W.inEnd p.1 ∈ connectedComponent (c p) :=
  (isPreconnected_range (hc.continuous.comp (continuous_const.prodMk continuous_id) :
    Continuous fun t : I => c (p.1, t))).subset_connectedComponent ⟨p.2, rfl⟩
      ⟨0, hc.apply_zero p.1⟩

/-- Every component of a handle of index one meets the incoming end. -/
theorem IsOneHandle.exists_inEnd_mem_connectedComponent (hW : IsOneHandle W d) (w : W.carrier) :
    ∃ x, W.inEnd x ∈ connectedComponent w := by
  obtain ⟨-, c, h, hc, hh, -, hu, h0, -, -⟩ := hW
  rcases (hu.symm ▸ mem_univ w : w ∈ range c ∪ range h) with ⟨p, rfl⟩ | ⟨⟨t, z⟩, rfl⟩
  · exact ⟨p.1, hc.inEnd_mem_connectedComponent p⟩
  · refine ⟨d false z, ?_⟩
    have h' : h (0, z) ∈ connectedComponent (h (t, z)) :=
      (isPreconnected_range (hh.comp (continuous_id.prodMk continuous_const) :
        Continuous fun s : I => h (s, z))).subset_connectedComponent ⟨t, rfl⟩ ⟨0, rfl⟩
    rw [connectedComponent_eq h', h0]
    exact hc.inEnd_mem_connectedComponent (d false z, 1)

end BordismPresentation.Handle

end
