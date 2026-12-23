/-
Counting the boundary circles of a cobordism.
-/
import Canon.Lemmas.BarNatan.DiscSystem.DiscRecognition
import Canon.Lemmas.BarNatan.Underlying.Surface
import Canon.Lemmas.BarNatan.Proofs.Discs

/-!
# Euler characteristic and discs

Let every component of a cobordism reach the boundary of the cylinder.  The Euler characteristic of
the cobordism is the number of its boundary circles if its components are discs, and otherwise it is
smaller by an even number.

## Main results

* `BarNatan.DiskCob3.exists_ncard_pieces_rim`
-/

open Set Metric Topology FurtherNotions AlgebraicTopology
open BarNatan.DiscSystem BarNatan.Underlying

noncomputable section

namespace BarNatan.DiskCob3

open CylinderCobordism (solidCylinder)

variable {B : Set ℂ} {S S' : DiskCob3 B} {C P : Set (ℂ × ℝ)}

theorem border_eq_rim (hC : IsCobordism S S' C) : border C = rim S S' := by
  ext p
  have hp : p ∈ ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1 ↔ p ∈ openCylinder := by
    rw [mem_prod, mem_ball_zero_iff]
    exact mem_openCylinder.symm
  constructor
  · exact fun h => (hC.mem_iff_mem_rim (mt hp.2 h.2)).1 h.1
  · exact fun h => ⟨(hC.mem_iff_mem_rim (notMem_openCylinder_of_mem_rim h)).2 h,
      mt hp.1 (notMem_openCylinder_of_mem_rim h)⟩

theorem isCompact_of_isCobordism (hC : IsCobordism S S' C) : IsCompact C :=
  hC.isCompact

theorem finite_pieces_of_isCobordism (hB : B.Finite) (hC : IsCobordism S S' C) :
    (pieces C).Finite := by
  have := locallyConnectedSpace_of_isCobordism hB hC
  exact finite_pieces (isCompact_of_isCobordism hC)

theorem border_of_mem_pieces (hC : IsCobordism S S' C) (hP : P ∈ pieces C) :
    border P = P ∩ rim S S' := by
  rw [← border_eq_rim hC, border, border, ← inter_sdiff_assoc,
    inter_eq_left.2 (subset_of_mem_pieces hP)]

/-- The boundary circles of a cobordism are those of its components. -/
theorem ncard_pieces_rim (hB : B.Finite) (hC : IsCobordism S S' C) :
    (pieces (rim S S')).ncard =
      ∑ P ∈ (finite_pieces_of_isCobordism hB hC).toFinset, (pieces (border P)).ncard := by
  have hR : rim S S' ⊆ C := border_eq_rim hC ▸ sdiff_subset
  have hP : ∀ P ∈ pieces C, pieces (border P) = {K ∈ pieces (rim S S') | K ⊆ P} := fun P hP => by
    rw [border_of_mem_pieces hC hP, pieces_inter_of_mem_pieces hR hP]
  have h : pieces (rim S S') = ⋃ P ∈ pieces C, pieces (border P) := by
    ext K
    rw [mem_iUnion₂]
    constructor
    · rintro ⟨p, hp, rfl⟩
      have h1 : connectedComponentIn C p ∈ pieces C := ⟨p, hR hp, rfl⟩
      exact ⟨_, h1, (Set.ext_iff.1 (hP _ h1) _).2 ⟨⟨p, hp, rfl⟩, connectedComponentIn_mono p hR⟩⟩
    · rintro ⟨P, h1, h2⟩
      exact ((Set.ext_iff.1 (hP _ h1) _).1 h2).1
  rw [h, (finite_pieces_of_isCobordism hB hC).ncard_biUnion, finsum_mem_eq_finite_toFinset_sum]
  · exact fun P h1 => (finite_components_rim hB S S').subset fun K hK =>
      ((Set.ext_iff.1 (hP _ h1) _).1 hK).1
  · refine fun P h1 Q h2 hPQ => disjoint_left.2 fun K hK hK' => hPQ ?_
    have hK := (Set.ext_iff.1 (hP P h1) K).1 hK
    obtain ⟨x, hx⟩ := nonempty_of_mem_pieces hK.1
    exact eq_of_mem_pieces h1 h2 (hK.2 hx) (((Set.ext_iff.1 (hP Q h2) K).1 hK').2 hx)

/-- The homology of a cobordism is of finite type, and the Euler characteristics of the components
add up. -/
theorem eulerCharacteristic_eq_sum (hB : B.Finite) (hB1 : ∀ b ∈ B, ‖b‖ = 1)
    (hC : IsCobordism S S' C) : (∃ N, IsHomologyFinite C N) ∧ eulerCharacteristic C =
      ∑ P ∈ (finite_pieces_of_isCobordism hB hC).toFinset, eulerCharacteristic P := by
  have hf := finite_pieces_of_isCobordism hB hC
  have h : C = ⋃ P ∈ hf.toFinset, P := by
    ext p
    simp only [mem_iUnion₂, Finite.mem_toFinset]
    exact ⟨fun hp => ⟨_, ⟨p, hp, rfl⟩, mem_connectedComponentIn hp⟩,
      fun ⟨P, hP, hp⟩ => subset_of_mem_pieces hP hp⟩
  have key := eulerCharacteristic_biUnion (s := hf.toFinset) (K := fun P => P) (fun P hP => ?_)
    (fun P hP Q hQ hPQ => ?_) fun P hP => ?_
  · rwa [← h] at key
  · exact (isCompact_of_isCobordism hC).of_isClosed_subset
      (isClosed_of_mem_pieces hC.isCompact.isClosed (hf.mem_toFinset.1 hP))
      (subset_of_mem_pieces (hf.mem_toFinset.1 hP))
  · exact disjoint_left.2 fun x hx hx' =>
      hPQ (eq_of_mem_pieces (hf.mem_toFinset.1 hP) (hf.mem_toFinset.1 hQ) hx hx')
  · exact (exists_genus hB hC (hf.mem_toFinset.1 hP) hB1).1

/-- A disc reaches the boundary of the cylinder. -/
theorem border_nonempty_of_homeomorph (hB : B.Finite) (hB1 : ∀ b ∈ B, ‖b‖ = 1)
    (hC : IsCobordism S S' C) (hP : P ∈ pieces C) (e : P ≃ₜ closedBall (0 : ℂ) 1) :
    (border P).Nonempty := by
  rw [nonempty_iff_ne_empty]
  intro h
  obtain ⟨-, g, hg⟩ := exists_genus hB hC hP hB1
  have := (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have := e.contractibleSpace
  rw [BordismB.eulerCharacteristic_eq_one_of_contractibleSpace, h, pieces, image_empty,
    ncard_empty] at hg
  omega

/-- **The Euler characteristic and the number of boundary circles** of a cobordism without closed
components. -/
theorem exists_ncard_pieces_rim (hB : B.Finite) (hB1 : ∀ b ∈ B, ‖b‖ = 1) (hC : IsCobordism S S' C)
    (hb : ∀ P ∈ pieces C, (border P).Nonempty) :
    ∃ m : ℕ, ((pieces (rim S S')).ncard : ℤ) = eulerCharacteristic C + 2 * m ∧
      (m = 0 ↔ IsDiscs C) := by
  have hf := finite_pieces_of_isCobordism hB hC
  choose! g hg using fun P (hP : P ∈ pieces C) => (exists_genus hB hC hP hB1).2
  have hb1 : ∀ P ∈ pieces C, 1 ≤ (pieces (border P)).ncard := fun P hP => by
    refine (ncard_pos ((finite_components_rim hB S S').subset fun K hK => ?_)).2
      ((hb P hP).image _)
    rw [border_of_mem_pieces hC hP, pieces_inter_of_mem_pieces (border_eq_rim hC ▸ sdiff_subset) hP]
      at hK
    exact hK.1
  have hd : ∀ P ∈ pieces C, Nonempty (P ≃ₜ closedBall (0 : ℂ) 1) ↔
      g P + ((pieces (border P)).ncard - 1) = 0 := fun P hP => by
    have h1 := hg P hP
    have h2 := hb1 P hP
    rw [nonempty_homeomorph_closedBall_iff hB hB1 hC hP]
    omega
  refine ⟨∑ P ∈ hf.toFinset, (g P + ((pieces (border P)).ncard - 1)), ?_, ?_⟩
  · rw [ncard_pieces_rim hB hC, (eulerCharacteristic_eq_sum hB hB1 hC).2, Nat.cast_sum,
      Nat.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun P hP => ?_
    have h1 := hg P (hf.mem_toFinset.1 hP)
    have h2 := hb1 P (hf.mem_toFinset.1 hP)
    omega
  · rw [Finset.sum_eq_zero_iff]
    exact ⟨fun h P hP => (hd P hP).2 (h P (hf.mem_toFinset.2 hP)), fun h P hP =>
      (hd P (hf.mem_toFinset.1 hP)).1 (h P (hf.mem_toFinset.1 hP))⟩

end BarNatan.DiskCob3

end
