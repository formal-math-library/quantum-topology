/-
The connected symplectic Jacobi diagrams with loops and the filtration by the first Betti number.
-/
import Canon.FiniteTypeFoundations.SymplecticJacobi.Matching
import Canon.Models.FurtherTheory.LoopGrading

/-!
# Diagrams with loops and the loop filtration

The loop degree of a Jacobi diagram is its first Betti number, and the first step of the loop
filtration of `A(H)` is spanned by the diagrams, connected or not, of loop degree at least one.  A
connected diagram with `k` trivalent vertices, `m` legs and the first Betti number `b` has
`m + 2 * b = k + 2`.  So the span of the connected diagrams with fewer than `k + 2` legs is the
intersection of that step with the connected part of internal degree `k`.

## Main results

* `FiniteTypeFoundations.SymplecticJacobi.Space.card_add_two_mul_firstBetti`: the count of the legs
  of a connected diagram.
* `FiniteTypeFoundations.SymplecticJacobi.Space.loopPart_eq_inf_connectedPart`: the diagrams with
  loops are the first step of the loop filtration.
-/

noncomputable section

namespace FiniteTypeFoundations.SymplecticJacobi.Space

open Jacobi FurtherTheory.LoopGrading

/-- **The legs of a connected diagram.** The number of legs and twice the first Betti number add up
to the number of trivalent vertices plus two. -/
theorem card_add_two_mul_firstBetti {V L : Type*} [Fintype V] [Fintype L] {F : Diagram V L}
    (hF : F.Connected) : Fintype.card L + 2 * firstBetti F = Fintype.card V + 2 := by
  have h := two_mul_firstBetti_add F
  obtain ⟨a⟩ := hF.1
  have : Subsingleton (Quotient (componentSetoid F)) :=
    ⟨fun q q' => Quotient.inductionOn₂ q q' fun a b => Quotient.sound (hF.2 a b)⟩
  have : Nonempty (Quotient (componentSetoid F)) := ⟨Quotient.mk _ a⟩
  rw [Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩] at h
  omega

section swap

variable {V L : Type*} [Fintype V] [Fintype L] [DecidableEq V] [DecidableEq L] (F : Diagram V L)

/-- Exchanging two half-edges at one vertex keeps the first Betti number. -/
theorem firstBetti_conj_swap_slots (v : V) (i j : Fin 3) :
    firstBetti (F.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))) = firstBetti F :=
  firstBetti_congr (Diagram.linked_conj_swap_iff F (Sum.inl (v, i)) (Sum.inl (v, j))
    (Diagram.Linked.refl F (Sum.inl v)) (Diagram.Linked.refl _ (Sum.inl v)))

/-- The exchanges of the IHX relation keep the first Betti number. -/
theorem firstBetti_conj_swap_ihx {v w : V} (h : F.pair (Sum.inl (v, 0)) = Sum.inl (w, 0))
    {j : Fin 3} (hj : j ≠ 0) :
    firstBetti (F.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j)))) = firstBetti F := by
  have hl : F.Linked (Sum.inl v) (Sum.inl w) := by
    have h1 := F.linked_pair (Sum.inl (v, 0))
    rwa [h] at h1
  exact firstBetti_congr (Diagram.linked_conj_swap_iff F (Sum.inl (v, 2)) (Sum.inl (w, j)) hl
    (Diagram.Linked.conj_swap_ihx h (by decide) hj hl))

end swap

/-- The first Betti number is at least one when there is a nonzero cycle with rational
coefficients: numbers on the half-edges that are opposite on the two halves of every edge and add
up to zero at every vertex. -/
theorem one_le_firstBetti_iff {V L : Type*} [Fintype V] [Fintype L] [DecidableEq (V ⊕ L)]
    (F : Diagram V L) : 1 ≤ firstBetti F ↔ ∃ f : HalfEdge V L → ℚ, f ≠ 0 ∧
      (∀ h, f (F.pair h) = -f h) ∧ ∀ v, ∑ h with Diagram.vertexOf h = v, f h = 0 := by
  rw [firstBetti, Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero, ← Ne,
    Submodule.ne_bot_iff]
  refine exists_congr fun f => ?_
  rw [and_comm]
  refine and_congr_right' (and_congr_right' (forall_congr' fun v => ?_))
  rw [Finset.filter_congr_decidable]

variable {H : Type} [AddCommGroup H] [Module ℚ H]

/-- The projection that keeps the diagrams without loops and kills the others. -/
def forestProj : Space H →ₗ[ℚ] Space H :=
  lift (fun _ _ _ c => (ofSpace c).comp
      (Jacobi.Space.lift (fun n D => if firstBetti D = 0 then Jacobi.Space.of ℚ n D else 0)
        (fun n D f => by
          rw [Jacobi.Space.of_relabel]
          exact if_congr (by rw [← firstBetti_map D f (Equiv.refl _)]; rfl) rfl rfl)
        (fun n D v i j hij => by
          rw [Jacobi.Space.of_swap_slots _ _ _ hij, firstBetti_conj_swap_slots]
          split_ifs <;> simp)
        (fun n D v w hvw h => by
          rw [firstBetti_conj_swap_ihx D h (by decide), firstBetti_conj_swap_ihx D h (by decide)]
          split_ifs
          · exact Jacobi.Space.of_ihx n D hvw h
          · rw [add_zero])))
    (fun L L' _ _ _ _ e c x => by
      induction x using Jacobi.Space.induction_on with
      | h0 => simp
      | hof n D =>
        simp only [LinearMap.comp_apply, Jacobi.Space.relabelLegs_of, Jacobi.Space.lift_of]
        have hb : firstBetti (D.relabelLegs e) = firstBetti D := by
          rw [← firstBetti_map D (Equiv.refl _) e]
          rfl
        rw [hb]
        split_ifs <;> simp [← ofSpace_relabelLegs]
      | hadd x y hx hy => simp only [map_add, hx, hy]
      | hsmul r x hx => simp only [map_smul, hx])
    (fun _ _ _ c l a b => by rw [← LinearMap.add_comp, ofSpace_update_add])
    (fun _ _ _ c l r a => by rw [← LinearMap.smul_comp, ofSpace_update_smul])
    (fun n m D c h => by
      simp only [LinearMap.comp_apply, Jacobi.Space.lift_of]
      split_ifs <;> simp [ofFin_eq_zero h])

theorem forestProj_ofFin {n m : ℕ} (D : Diagram (Fin n) (Fin m)) (c : Fin m → H) :
    forestProj (ofFin D c) = if firstBetti D = 0 then ofFin D c else 0 := by
  rw [forestProj, lift_ofFin]
  simp only [LinearMap.comp_apply, Jacobi.Space.lift_of]
  split_ifs <;> simp

/-- **The diagrams with loops are the first step of the loop filtration.** The loop degree of a
diagram is its first Betti number.  In internal degree `k` the span of the connected diagrams with
fewer than `k + 2` legs consists of the combinations of connected diagrams that are also
combinations of diagrams of loop degree at least one, connected or not: diagrams with a nonzero
cycle `f` with rational coefficients. -/
theorem loopPart_eq_inf_connectedPart (k : ℕ) :
    loopPart H k = Submodule.span ℚ {x | ∃ (n m : ℕ) (F : Diagram (Fin n) (Fin m)) (e : Fin m → H),
      (∃ f : HalfEdge (Fin n) (Fin m) → ℚ, f ≠ 0 ∧ (∀ h, f (F.pair h) = -f h) ∧
        ∀ v, ∑ h with Diagram.vertexOf h = v, f h = 0) ∧ x = ofFin F e} ⊓ connectedPart H k := by
  simp only [← one_le_firstBetti_iff]
  refine le_antisymm (Submodule.span_le.mpr ?_) fun x hx => ?_
  · rintro _ ⟨m, F, e, hF, hm, rfl⟩
    have h := card_add_two_mul_firstBetti hF
    rw [Fintype.card_fin, Fintype.card_fin] at h
    exact ⟨Submodule.subset_span ⟨k, m, F, e, by omega, rfl⟩,
      Submodule.subset_span ⟨m, F, e, hF, rfl⟩⟩
  · have h0 : forestProj x = 0 := by
      have hle : Submodule.span ℚ {x : Space H | ∃ (n m : ℕ) (F : Diagram (Fin n) (Fin m))
          (e : Fin m → H), 1 ≤ firstBetti F ∧ x = ofFin F e} ≤ LinearMap.ker forestProj :=
        Submodule.span_le.mpr fun y ⟨n, m, F, e, hF, hy⟩ => by
          subst hy
          exact (forestProj_ofFin F e).trans (if_neg (by omega))
      exact hle hx.1
    have h1 : x - forestProj x ∈ loopPart H k := by
      refine Submodule.span_induction (p := fun x _ => x - forestProj x ∈ loopPart H k)
        ?_ ?_ ?_ ?_ hx.2
      · rintro _ ⟨m, F, e, hF, rfl⟩
        have h := card_add_two_mul_firstBetti hF
        rw [Fintype.card_fin, Fintype.card_fin] at h
        rw [forestProj_ofFin]
        split_ifs with hb
        · rw [sub_self]
          exact Submodule.zero_mem _
        · rw [sub_zero]
          exact Submodule.subset_span ⟨m, F, e, hF, by omega, rfl⟩
      · simp
      · intro y z _ _ hy hz
        rw [map_add, add_sub_add_comm]
        exact Submodule.add_mem _ hy hz
      · intro r y _ hy
        rw [map_smul, ← smul_sub]
        exact Submodule.smul_mem _ r hy
    rwa [h0, sub_zero] at h1

end FiniteTypeFoundations.SymplecticJacobi.Space

end
