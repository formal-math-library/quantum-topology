/-
The normalised Cartan data of a simple Lie algebra are those of the inner product for which the
short roots have square length `2`.
-/
import Canon.Lemmas.Checks.SimpleLieRoots
import Canon.RootSystem.Datum

/-!
# The normalised inner product of a simple Lie algebra

Let `L` be a complex simple Lie algebra with a Cartan subalgebra `H`.  The inner product on the
forms on `H` that is invariant under the Weyl group is unique up to a factor, and it is normalised
by the square length `2` of the short roots.  The library states the normalisation for a Cartan
datum, that is for the square lengths `2 d i` of the simple roots alone.  This file proves that it
is the normalisation of the inner product.
-/

noncomputable section

open LieModule Module LieAlgebra LieAlgebra.IsKilling QuantumGroup QuantumGroup.CartanDatum
open scoped ComplexOrder

namespace Checks.SimpleLieRoots

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [IsSimple ℂ L]
  {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra] {b : (rootSystem H).Base} {I : Type*} [Fintype I]
  {e : I ≃ b.support} {B : (rootSystem H).InvariantForm} {C : CartanDatum I}

/-- **The normalisation of a Cartan datum is that of the inner product.**  Let the matrix of `C` be
that of the simple roots of a simple Lie algebra, and `2 d i` their square lengths for an invariant
form.  Then `C` is normalised exactly when all short roots have the square length `2`. -/
theorem isNormalized_iff
    (hC : ∀ i j, (rootSystem H).pairing (e j : H.root) (e i : H.root) = (C.cartan i j : ℂ))
    (hB : ∀ i, B.form ((rootSystem H).root (e i : H.root)) ((rootSystem H).root (e i : H.root)) =
      2 * (C.d i : ℂ)) :
    C.IsNormalized ↔ ∀ α : H.root,
      (∀ γ, B.form ((rootSystem H).root α) ((rootSystem H).root α) ≤
        B.form ((rootSystem H).root γ) ((rootSystem H).root γ)) →
      B.form ((rootSystem H).root α) ((rootSystem H).root α) = 2 := by
  constructor
  · intro h α hα
    have := (isIndecomposable hC).1
    obtain ⟨j, -, hj⟩ := h Finset.univ Finset.univ_nonempty fun _ _ k hk =>
      absurd (Finset.mem_univ k) hk
    exact IsDatum.form_root_short ⟨hC, hB, j, hj⟩ hα
  · intro h
    obtain ⟨C', m, hm, -, hind, i₀, hi₀⟩ :=
      exists_isMultiple_isSimple (isFiniteType hC) (isIndecomposable hC)
    have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm.pos.ne'
    let B' : (rootSystem H).InvariantForm :=
      { form := (m : ℂ)⁻¹ • B.form
        symm := ⟨fun x y => congrArg ((m : ℂ)⁻¹ * ·) (B.symm.eq x y)⟩
        ne_zero := fun i => mul_ne_zero (inv_ne_zero hm0) (B.ne_zero i)
        isOrthogonal_reflection := fun i x y =>
          congrArg ((m : ℂ)⁻¹ * ·) (B.isOrthogonal_reflection i x y) }
    have h' : IsDatum e B' C' := ⟨by rwa [hm.cartan_eq], fun i => by
      change (m : ℂ)⁻¹ * B.form _ _ = _
      rw [hB, hm.d_eq, inv_mul_eq_iff_eq_mul₀ hm0]
      push_cast
      ring, i₀, hi₀⟩
    have key := h (e i₀) fun γ => by
      obtain ⟨i, hi⟩ := h'.exists_form_root γ
      change (m : ℂ)⁻¹ * B.form _ _ = _ at hi
      rw [inv_mul_eq_iff_eq_mul₀ hm0] at hi
      rw [hi, hB, hm.d_eq, hi₀]
      have := C'.d_pos i
      exact_mod_cast (by nlinarith [hm.pos] : 2 * (m * 1) ≤ m * (2 * C'.d i))
    have hm1 : m = 1 := by
      rw [hB, hm.d_eq, hi₀] at key
      have : 2 * (m * 1) = 2 := by exact_mod_cast key
      omega
    intro S hS hc
    refine ⟨i₀, ?_, by rw [hm.d_eq, hi₀, hm1]⟩
    rw [(isIndecomposable hC).2 S hS fun i hi k hk =>
      le_antisymm (C.cartan_nonpos i k fun h => hk (h ▸ hi)) (not_lt.1 (hc i hi k hk))]
    exact Finset.mem_univ i₀

end Checks.SimpleLieRoots
