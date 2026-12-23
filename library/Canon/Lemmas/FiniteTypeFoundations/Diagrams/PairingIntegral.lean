import Canon.Lemmas.FiniteTypeFoundations.Diagrams.GaussianPairing
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.PairingLinks

/-!
# Gluing into kept colours commutes with integrating the others

Let a series `K` be glued into the kept colours `C` of a series on `C ⊕ T`. A factor in the other
colours `T` passes this gluing, and by associativity so does integrating them.

## Main definitions and results

* `FiniteTypeFoundations.keptPairing K P`: `P` with `K` glued into its kept colours.
* `FiniteTypeFoundations.keptPairing_recolour_inr_mul`: factors in the other colours pass.
* `FiniteTypeFoundations.wick_keptPairing`: the gluing of the others passes.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi

variable {C C' S T : Type}

/-- The series `P` with `K` glued into its colours on the left. -/
def keptPairing (K : JacobiSeries ℚ (C' ⊕ C)) (P : JacobiSeries ℚ (C ⊕ T)) :
    JacobiSeries ℚ (C' ⊕ T) :=
  JacobiSeries.pairing ℚ C' T C K (JacobiSeries.recolour ℚ Sum.swap P)

variable {K : JacobiSeries ℚ (C' ⊕ C)}

/-- It keeps a series substantial in the other colours. -/
theorem keptPairing_mem_substantial (hK : K ∈ JacobiSeries.substantial ℚ (Set.range Sum.inr))
    {P : JacobiSeries ℚ (C ⊕ T)} (hP : P ∈ JacobiSeries.substantial ℚ (Set.range Sum.inr)) :
    keptPairing K P ∈ JacobiSeries.substantial ℚ (Set.range Sum.inr) :=
  JacobiSeries.pairing_mem_substantial hK
    (JacobiSeries.recolour_mem_substantial Sum.swap
      (by rintro (a | a) ⟨b, hb⟩ <;> simp at hb ⊢) hP)

/-- Pairing along no colour is renaming. -/
theorem pairing_one_recolour_inl (z : JacobiSeries ℚ T) :
    JacobiSeries.pairing ℚ Empty T Empty 1 (JacobiSeries.recolour ℚ Sum.inl z) =
      JacobiSeries.recolour ℚ Sum.inr z := by
  have h1 : (1 : JacobiSeries ℚ (Empty ⊕ Empty)) =
      JacobiSeries.linksSeries ℚ (id : Empty → Empty) := by
    refine (Eq.trans (congrArg GradedCompletion.exp ?_) GradedCompletion.exp_zero).symm
    rw [← map_zero (GradedCompletion.ofHomogeneous (DiagramSpace.degreePart ℚ (Empty ⊕ Empty)) 1)]
    exact congrArg _ (Subtype.ext (by simp [DiagramSpace.linkStruts]))
  rw [h1, JacobiSeries.pairing_comm, JacobiSeries.pairing_linksSeries, Sum.map_id_id,
    JacobiSeries.recolour_id_apply, JacobiSeries.recolour_recolour_apply]
  rfl

/-- **A factor in the other colours passes.** -/
theorem keptPairing_recolour_inr_mul (hK : K ∈ JacobiSeries.substantial ℚ (Set.range Sum.inr))
    (z : JacobiSeries ℚ T) (P : JacobiSeries ℚ (C ⊕ T)) :
    keptPairing K (JacobiSeries.recolour ℚ Sum.inr z * P) =
      JacobiSeries.recolour ℚ Sum.inr z * keptPairing K P := by
  have h := JacobiSeries.pairing_mul (S := C) (Empty.elim : Empty → C') (id : C' → C')
    (id : T → T) (id : T → T) (t₁ := (Empty.elim : Empty → C)) (t₂ := (id : C → C))
    (fun a => a.elim) Function.injective_id (fun a => a.elim)
    (x₁ := 1) (x₂ := K) (JacobiSeries.one_mem_substantial _) hK
    (JacobiSeries.recolour ℚ Sum.inl z) (JacobiSeries.recolour ℚ Sum.swap P)
  simp only [map_one, one_mul, Sum.map_id_id, JacobiSeries.recolour_id_apply,
    pairing_one_recolour_inl, JacobiSeries.recolour_recolour_apply] at h
  simp only [keptPairing, map_mul, JacobiSeries.recolour_recolour_apply]
  exact h

variable [Fintype S]

/-- **Gluing the other colours passes.** -/
theorem wick_keptPairing (w : Sym2 S → ℚ)
    (hK : K ∈ JacobiSeries.substantial ℚ (Set.range Sum.inr)) {P : JacobiSeries ℚ (C ⊕ S)}
    (hP : P ∈ JacobiSeries.substantial ℚ (Set.range Sum.inr)) :
    JacobiSeries.wick w (keptPairing K P) = JacobiSeries.recolour ℚ (Sum.elim id Empty.elim)
      (keptPairing K (JacobiSeries.recolour ℚ Sum.inl (JacobiSeries.wick w P))) := by
  rw [JacobiSeries.wick, keptPairing, JacobiSeries.pairing_pairing _ hK
      (JacobiSeries.recolour_mem_substantial Sum.swap
        (by rintro (a | a) ⟨b, hb⟩ <;> simp at hb ⊢) hP),
    JacobiSeries.recolour_recolour_apply Sum.swap, Sum.swap_swap_eq,
    JacobiSeries.recolour_id_apply, JacobiSeries.wick, keptPairing,
    JacobiSeries.recolour_recolour_apply, JacobiSeries.recolour_recolour_apply]
  refine congrArg _ (congrArg _ (congrArg (fun f => JacobiSeries.recolour ℚ f _) ?_))
  funext x
  rcases x with x | x
  · rfl
  · exact x.elim

end FiniteTypeFoundations

end
