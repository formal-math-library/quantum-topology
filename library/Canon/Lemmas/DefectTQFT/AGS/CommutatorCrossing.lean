import Mathlib.Tactic.Group

/-!
# The commutator of two linked loops on two strands

In a group let `av, au` and `bv, bu` be the operators of two linked loops on two strands `v`,
`u` and `q` the double braiding of the strands, the products written in the order of composition.
The relations of multiplicativity and exchange determine the commutator of the loops on the
product strand, and show that it encloses both loops.

## Main results

* `DefectTQFT.CrossingRelations.commutator_mul`: the commutator on the product strand.
* `DefectTQFT.CrossingRelations.enclosed_first`, `DefectTQFT.CrossingRelations.enclosed_second`.
-/

namespace DefectTQFT

/-- The relations of the operators of two linked loops on two strands. -/
structure CrossingRelations {G : Type*} [Group G] (av au bv bu q : G) : Prop where
  /-- The crossing commutes with the first loop on both strands. -/
  comm_a : q * (av * au) = av * au * q
  /-- The first loop on the two strands in the other order. -/
  swap_a : au * q * av = q * (av * au)
  /-- The crossing commutes with the second loop on both strands. -/
  comm_b : q * (bv * bu) = bv * bu * q
  /-- The second loop on the two strands in the other order. -/
  swap_b : bu * q * bv = q * (bv * bu)
  /-- The exchange. -/
  exchange : av * bu = bu * q * av
  /-- The exchange in the other order of the strands. -/
  exchange' : au * q * bv = q * bv * au * q

variable {G : Type*} [Group G] {av au bv bu q : G} (h : CrossingRelations av au bv bu q)

include h

/-- Conjugation by the first loop on the strand `v`. -/
theorem CrossingRelations.conj_a :
    av * au * av⁻¹ = q⁻¹ * au * q ∧ av * q * av⁻¹ = q⁻¹ * au⁻¹ * q * au * q ∧
      av * bu * av⁻¹ = bu * q ∧ av⁻¹ * q * av = au * q * au⁻¹ ∧
      av⁻¹ * au * av = au * q * au * q⁻¹ * au⁻¹ ∧ av⁻¹ * bu * av = bu * au * q⁻¹ * au⁻¹ := by
  have h₁ : av * au * av⁻¹ = q⁻¹ * au * q := by
    calc av * au * av⁻¹ = q⁻¹ * (q * (av * au)) * av⁻¹ := by group
      _ = _ := by rw [← h.swap_a]; group
  have h₄ : av⁻¹ * q * av = au * q * au⁻¹ := by
    calc av⁻¹ * q * av = av⁻¹ * (q * (av * au)) * au⁻¹ := by group
      _ = _ := by rw [h.comm_a]; group
  have h₃ : av * bu * av⁻¹ = bu * q := by rw [h.exchange]; group
  refine ⟨h₁, ?_, h₃, h₄, ?_, ?_⟩
  · calc av * q * av⁻¹ = (av * au * av⁻¹)⁻¹ * ((av * au * q) * au⁻¹ * av⁻¹) *
          (av * au * av⁻¹) := by group
      _ = _ := by rw [h₁, ← h.comm_a]; group
  · calc av⁻¹ * au * av = av⁻¹ * (q * (q⁻¹ * au * q) * q⁻¹) * av := by group
      _ = (av⁻¹ * q * av) * au * (av⁻¹ * q * av)⁻¹ := by rw [← h₁]; group
      _ = _ := by rw [h₄]; group
  · calc av⁻¹ * bu * av = av⁻¹ * (bu * q) * av * (av⁻¹ * q * av)⁻¹ := by group
      _ = _ := by rw [← h₃, h₄]; group

/-- Conjugation by the second loop on the strand `v`. -/
theorem CrossingRelations.conj_b :
    bv * bu * bv⁻¹ = q⁻¹ * bu * q ∧ bv * q * bv⁻¹ = q⁻¹ * bu⁻¹ * q * bu * q ∧
      bv * au * bv⁻¹ = q⁻¹ * au * bu⁻¹ * q⁻¹ * bu * q ∧
      bv⁻¹ * q * bv = bu * q * bu⁻¹ := by
  have h₁ : bv * bu * bv⁻¹ = q⁻¹ * bu * q := by
    calc bv * bu * bv⁻¹ = q⁻¹ * (q * (bv * bu)) * bv⁻¹ := by group
      _ = _ := by rw [← h.swap_b]; group
  have h₂ : bv * q * bv⁻¹ = q⁻¹ * bu⁻¹ * q * bu * q := by
    calc bv * q * bv⁻¹ = (bv * bu * bv⁻¹)⁻¹ * ((bv * bu * q) * bu⁻¹ * bv⁻¹) *
          (bv * bu * bv⁻¹) := by group
      _ = _ := by rw [h₁, ← h.comm_b]; group
  refine ⟨h₁, h₂, ?_, ?_⟩
  · calc bv * au * bv⁻¹ = q⁻¹ * (q * bv * au * q) * bv⁻¹ * (bv * q * bv⁻¹)⁻¹ := by group
      _ = _ := by rw [← h.exchange', h₂]; group
  · calc bv⁻¹ * q * bv = bv⁻¹ * (q * (bv * bu)) * bu⁻¹ := by group
      _ = _ := by rw [h.comm_b]; group

/-- **The commutator on the product strand.** -/
theorem CrossingRelations.commutator_mul :
    bv * bu * (av * au)⁻¹ * (bv * bu)⁻¹ * (av * au) =
      bv * av⁻¹ * bv⁻¹ * av * (bu * au⁻¹ * bu⁻¹ * au) * (q * q) := by
  obtain ⟨a₁, -, a₃, a₄, a₅, a₆⟩ := h.conj_a
  obtain ⟨b₁, b₂, b₃, -⟩ := h.conj_b
  have s₁ : bu * au⁻¹ * av⁻¹ = av⁻¹ * (bu * au⁻¹ * q) := by
    calc bu * au⁻¹ * av⁻¹ = av⁻¹ * ((av * bu * av⁻¹) * (av * au * av⁻¹)⁻¹) := by group
      _ = _ := by rw [a₁, a₃]; group
  have s₂ : bu * au⁻¹ * q * bu⁻¹ * bv⁻¹ = bv⁻¹ * (bu * au⁻¹ * bu⁻¹ * q * q) := by
    calc bu * au⁻¹ * q * bu⁻¹ * bv⁻¹ = bv⁻¹ * ((bv * bu * bv⁻¹) * (bv * au * bv⁻¹)⁻¹ *
          (bv * q * bv⁻¹) * (bv * bu * bv⁻¹)⁻¹) := by group
      _ = _ := by rw [b₁, b₂, b₃]; group
  have s₃ : bu * au⁻¹ * bu⁻¹ * q * q * av =
      av * (bu * au⁻¹ * bu⁻¹ * au * q * q * au⁻¹) := by
    calc bu * au⁻¹ * bu⁻¹ * q * q * av = av * ((av⁻¹ * bu * av) * (av⁻¹ * au * av)⁻¹ *
          (av⁻¹ * bu * av)⁻¹ * (av⁻¹ * q * av) * (av⁻¹ * q * av)) := by group
      _ = _ := by rw [a₄, a₅, a₆]; group
  calc bv * bu * (av * au)⁻¹ * (bv * bu)⁻¹ * (av * au) =
        bv * (bu * au⁻¹ * av⁻¹) * bu⁻¹ * bv⁻¹ * av * au := by group
    _ = bv * av⁻¹ * (bu * au⁻¹ * q * bu⁻¹ * bv⁻¹) * av * au := by rw [s₁]; group
    _ = bv * av⁻¹ * bv⁻¹ * (bu * au⁻¹ * bu⁻¹ * q * q * av) * au := by rw [s₂]; group
    _ = _ := by rw [s₃]; group

/-- The commutator encloses the first loop. -/
theorem CrossingRelations.enclosed_first :
    au * q * (bv * av⁻¹ * bv⁻¹ * av) = q * (bv * av⁻¹ * bv⁻¹ * av) * au := by
  obtain ⟨a₁, a₂, -, a₄, a₅, -⟩ := h.conj_a
  obtain ⟨-, b₂, b₃, -⟩ := h.conj_b
  have s₁ : au * q * av⁻¹ = av⁻¹ * (au * q) := by
    calc au * q * av⁻¹ = av⁻¹ * ((av * au * av⁻¹) * (av * q * av⁻¹)) := by group
      _ = _ := by rw [a₁, a₂]; group
  have s₂ : au * q * bv⁻¹ = bv⁻¹ * (q⁻¹ * au * q) := by
    calc au * q * bv⁻¹ = bv⁻¹ * ((bv * au * bv⁻¹) * (bv * q * bv⁻¹)) := by group
      _ = _ := by rw [b₂, b₃]; group
  have s₃ : q⁻¹ * au * q * av = av * au := by
    calc q⁻¹ * au * q * av =
          av * ((av⁻¹ * q * av)⁻¹ * (av⁻¹ * au * av) * (av⁻¹ * q * av)) := by group
      _ = _ := by rw [a₄, a₅]; group
  calc au * q * (bv * av⁻¹ * bv⁻¹ * av) = au * q * bv * av⁻¹ * bv⁻¹ * av := by group
    _ = q * bv * (au * q * av⁻¹) * bv⁻¹ * av := by rw [h.exchange']; group
    _ = q * bv * av⁻¹ * (au * q * bv⁻¹) * av := by rw [s₁]; group
    _ = q * bv * av⁻¹ * bv⁻¹ * (q⁻¹ * au * q * av) := by rw [s₂]; group
    _ = _ := by rw [s₃]; group

/-- The commutator encloses the second loop. -/
theorem CrossingRelations.enclosed_second :
    bu * q * (bv * av⁻¹ * bv⁻¹ * av) = q * (bv * av⁻¹ * bv⁻¹ * av) * bu := by
  obtain ⟨-, -, a₃, a₄, -, a₆⟩ := h.conj_a
  obtain ⟨b₁, b₂, -, -⟩ := h.conj_b
  have s₂ : bu * q * bv⁻¹ = bv⁻¹ * (bu * q) := by
    calc bu * q * bv⁻¹ = bv⁻¹ * ((bv * bu * bv⁻¹) * (bv * q * bv⁻¹)) := by group
      _ = _ := by rw [b₁, b₂]; group
  have s₃ : bu * q * av = av * bu := by rw [← h.exchange]
  calc bu * q * (bv * av⁻¹ * bv⁻¹ * av) = bu * q * bv * av⁻¹ * bv⁻¹ * av := by group
    _ = q * bv * (bu * av⁻¹) * bv⁻¹ * av := by rw [h.swap_b]; group
    _ = q * bv * av⁻¹ * ((av * bu * av⁻¹) * bv⁻¹) * av := by group
    _ = q * bv * av⁻¹ * bv⁻¹ * (bu * q * av) := by rw [a₃, s₂]; group
    _ = _ := by rw [s₃]; group

end DefectTQFT
