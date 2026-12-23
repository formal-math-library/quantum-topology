import Canon.Lemmas.DerivedGeometry.EtaleLift.RegularSequence
import Canon.Lemmas.DerivedGeometry.EtaleLift.StandardPresentation

/-!
# Étale algebras as quotients by the relations `t J - 1, f`

An étale algebra over `C` is the quotient of `C[x₁, …, xₙ, t]` by relations `t J - 1, f₁, …, fₙ`,
with `J` the Jacobian of `f`.
-/

open MvPolynomial

namespace DerivedGeometry

universe u

/-- An étale algebra is the quotient of `C[x, t]` by the relations `t J - 1, f`. -/
theorem exists_inverted_presentation {C T : Type u} [CommRing C] [CommRing T] [Algebra C T]
    [Algebra.Etale C T] :
    ∃ (n : ℕ) (f : Fin n → MvPolynomial (Fin n) C)
      (ψ : MvPolynomial (Option (Fin n)) C →ₐ[C] T),
      Function.Surjective ψ ∧ RingHom.ker ψ = Ideal.ofList (StandardEtale.relations f) := by
  obtain ⟨n, f, φ, hφ, hker, hu⟩ := exists_square_presentation (R := C) (T := T)
  set J := (StandardEtale.jacobian f).det with hJdef
  have hJ : φ J = (squareJacobian f φ).det := by
    rw [hJdef, AlgHom.map_det]
    rfl
  let ψ : MvPolynomial (Option (Fin n)) C →ₐ[C] T :=
    aeval fun o => o.elim ↑hu.unit⁻¹ fun i => φ (X i)
  have hψ : ∀ p, ψ (StandardEtale.lift p) = φ p := fun p => by
    show (ψ.comp (rename some)) p = φ p
    exact congrArg (fun g : MvPolynomial (Fin n) C →ₐ[C] T => g p)
      (MvPolynomial.algHom_ext fun i => by simp [ψ])
  refine ⟨n, f, ψ, fun t => ?_, ?_⟩
  · obtain ⟨p, rfl⟩ := hφ t
    exact ⟨StandardEtale.lift p, hψ p⟩
  set I := Ideal.ofList (StandardEtale.relations f) with hI
  have hle : I ≤ RingHom.ker ψ := Ideal.span_le.2 fun r hr => by
    rw [SetLike.mem_coe, RingHom.mem_ker]
    rcases List.mem_cons.1 hr with rfl | hr
    · rw [StandardEtale.inverter, map_sub, map_mul, map_one, hψ, hJ]
      simp [ψ]
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hr
      rw [hψ]
      exact RingHom.mem_ker.1 (hker ▸ Ideal.subset_span ⟨j, rfl⟩)
  have hker' : ∀ p, φ p = 0 → StandardEtale.lift p ∈ I := fun p hp => by
    have hp' : p ∈ Ideal.span (Set.range f) := hker ▸ RingHom.mem_ker.2 hp
    have := Ideal.mem_map_of_mem (StandardEtale.lift (n := n) (C := C)) hp'
    rw [Ideal.map_span, ← Set.range_comp] at this
    refine Ideal.span_le.2 ?_ this
    rintro _ ⟨i, rfl⟩
    exact Ideal.subset_span (List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨i, rfl⟩))
  obtain ⟨v, hv⟩ := hφ ↑hu.unit⁻¹
  have hX : X none - StandardEtale.lift v ∈ I := by
    have h₁ : StandardEtale.inverter f ∈ I := Ideal.subset_span List.mem_cons_self
    have h₂ := hker' (v * J - 1)
      (by rw [map_sub, map_mul, map_one, hv, hJ, IsUnit.val_inv_mul, sub_self])
    rw [map_sub, map_mul, map_one] at h₂
    have := sub_mem (I.mul_mem_left (StandardEtale.lift v) h₁) (I.mul_mem_left (X none) h₂)
    convert this using 1
    simp only [StandardEtale.inverter, ← hJdef]
    ring
  refine le_antisymm (fun p hp => ?_) hle
  have key : ∀ p : MvPolynomial (Option (Fin n)) C, ∃ q, p - StandardEtale.lift q ∈ I := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => exact ⟨MvPolynomial.C a, by simp⟩
    | add p q hp hq =>
      obtain ⟨a, ha⟩ := hp
      obtain ⟨b, hb⟩ := hq
      exact ⟨a + b, by rw [map_add, add_sub_add_comm]; exact add_mem ha hb⟩
    | mul_X p o hp =>
      obtain ⟨a, ha⟩ := hp
      cases o with
      | some i =>
        refine ⟨a * X i, ?_⟩
        rw [map_mul, StandardEtale.lift, rename_X, ← sub_mul]
        exact I.mul_mem_right _ ha
      | none =>
        refine ⟨a * v, ?_⟩
        rw [map_mul]
        have := add_mem (I.mul_mem_right (X none) ha)
          (I.mul_mem_left (StandardEtale.lift a) hX)
        convert this using 1
        ring
  obtain ⟨q, hq⟩ := key p
  have : φ q = 0 := by
    have := RingHom.mem_ker.1 (hle hq)
    rw [map_sub, RingHom.mem_ker.1 hp, hψ, zero_sub, neg_eq_zero] at this
    exact this
  simpa using add_mem hq (hker' q this)

end DerivedGeometry
