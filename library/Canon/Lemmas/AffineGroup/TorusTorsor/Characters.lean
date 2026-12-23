import Canon.Lemmas.AffineGroup.TorusTorsor.StronglyGraded
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Smooth.Fiber

/-!
# Points of torsors under a diagonalisable group

Two points of a strongly graded algebra that agree on the part of degree zero differ by a character
of the group of degrees: the diagonalisable group acts simply transitively on the fibres.  So the
algebra is finite and etale over its part of degree zero if the group of degrees is finite and its
order is invertible.

* `GradedAlgebra.IsStronglyGraded.exists_character`: the character of two points.
* `GradedAlgebra.IsStronglyGraded.finite_and_etale`: finite groups of degrees.
-/

namespace GradedAlgebra.IsStronglyGraded

variable {Λ R A : Type*} [AddCommGroup Λ] [CommRing R] [CommRing A] [Algebra R A]
  {𝒜 : Λ → Submodule R A} (hs : IsStronglyGraded 𝒜)

include hs

/-- The elements of one degree have no common annihilator. -/
theorem eq_zero_of_forall_mul {B : Type*} [CommRing B] (g : A →+* B) {l : Λ} {b : B}
    (h : ∀ a ∈ 𝒜 l, b * g a = 0) : b = 0 := by
  suffices ∀ x ∈ 𝒜 l * 𝒜 (-l), b * g x = 0 by simpa using this 1 (hs l)
  intro x hx
  induction hx using Submodule.mul_induction_on' with
  | mem_mul_mem u hu v _ => rw [map_mul, ← mul_assoc, h u hu, zero_mul]
  | add x _ y _ hx hy => rw [map_add, mul_add, hx, hy, add_zero]

variable [DecidableEq Λ] [GradedAlgebra 𝒜]

/-- **Two points over the same point of the base differ by a character.** -/
theorem exists_character {B : Type*} [CommRing B] {g g' : A →+* B} (h : ∀ a ∈ 𝒜 0, g a = g' a) :
    ∃ t : Multiplicative Λ →* B, ∀ l, ∀ a ∈ 𝒜 l, g a = t (.ofAdd l) * g' a := by
  have h1 : ∀ l, ∃ c, ∀ a ∈ 𝒜 l, g a = c * g' a := fun l ↦ by
    suffices ∀ x ∈ 𝒜 l * 𝒜 (-l), ∃ c, ∀ a ∈ 𝒜 l, g (x * a) = c * g' a by
      simpa using this 1 (hs l)
    intro x hx
    induction hx using Submodule.mul_induction_on' with
    | mem_mul_mem u _ v hv =>
      refine ⟨g u * g' v, fun a ha ↦ ?_⟩
      rw [mul_assoc, map_mul g u, h (v * a) (neg_add_cancel l ▸ SetLike.mul_mem_graded hv ha),
        map_mul, mul_assoc]
    | add x _ y _ hx hy =>
      obtain ⟨c, hc⟩ := hx
      obtain ⟨d, hd⟩ := hy
      exact ⟨c + d, fun a ha ↦ by rw [add_mul, map_add, hc a ha, hd a ha, add_mul]⟩
  choose t ht using h1
  refine ⟨{ toFun := fun l ↦ t l.toAdd, map_one' := ?_, map_mul' := fun l m ↦ ?_ }, ht⟩
  · simpa using (ht 0 1 (SetLike.one_mem_graded 𝒜)).symm
  · refine sub_eq_zero.1 (hs.eq_zero_of_forall_mul g' (l := l.toAdd) fun a ha ↦
      hs.eq_zero_of_forall_mul g' (l := m.toAdd) fun b hb ↦ ?_)
    have h2 := ht _ _ (SetLike.mul_mem_graded ha hb)
    rw [map_mul, map_mul, ht _ a ha, ht _ b hb] at h2
    rw [toAdd_mul]
    linear_combination -h2

/-- **A torsor under a finite group of invertible order is finite and etale.** -/
theorem finite_and_etale [Finite Λ] (hΛ : IsUnit (Nat.card Λ : A)) (h0 : 𝒜 0 ≤ 1)
    (hinj : Function.Injective (algebraMap R A)) : Module.Finite R A ∧ Algebra.Etale R A := by
  have hI : ∀ l, Module.Invertible R (𝒜 l) := invertible_part hs h0 hinj
  have := Fintype.ofFinite Λ
  have hfin : Module.Finite R A := Module.Finite.equiv
    (DirectSum.decomposeLinearEquiv 𝒜 ≪≫ₗ DirectSum.linearEquivFunOnFintype R Λ _).symm
  have hproj : Module.Projective R A :=
    Module.Projective.of_equiv (DirectSum.decomposeLinearEquiv 𝒜).symm
  have : Module.FinitePresentation R A := Module.finitePresentation_of_projective R A
  have : Algebra.FormallyUnramified R A := by
    refine Algebra.FormallyUnramified.iff_comp_injective.2 fun B _ _ I hI2 g g' hg ↦ ?_
    obtain ⟨t, ht⟩ := hs.exists_character (g := (g : A →+* B)) (g' := (g' : A →+* B)) fun a ha ↦ by
      obtain ⟨r, rfl⟩ := exists_eq_algebraMap h0 ha
      simp
    have h1 : ∀ l, t l = 1 := fun l ↦ by
      have h2 : t l - 1 ∈ I := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        refine hs.eq_zero_of_forall_mul ((Ideal.Quotient.mk I).comp (g' : A →+* B)) (l := l.toAdd)
          fun a ha ↦ ?_
        have h3 : Ideal.Quotient.mk I (g a) = Ideal.Quotient.mk I (g' a) := DFunLike.congr_fun hg a
        rw [RingHom.comp_apply, ← map_mul, sub_mul, one_mul, map_sub, sub_eq_zero]
        exact (congrArg _ (ht _ a ha)).symm.trans h3
      have h3 : (t l - 1) * (t l - 1) = 0 := by
        have := Ideal.mul_mem_mul h2 h2
        rwa [← sq, hI2, Ideal.mem_bot] at this
      have h4 : ∀ n : ℕ, t l ^ n = 1 + n * (t l - 1) := fun n ↦ by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ, ih]
          push_cast
          linear_combination (n : B) * h3
      have h5 := h4 (Nat.card Λ)
      rw [← map_pow, show l ^ Nat.card Λ = 1 from pow_card_eq_one', map_one] at h5
      have h6 : IsUnit (Nat.card Λ : B) := by simpa using hΛ.map (g : A →+* B)
      exact sub_eq_zero.1 (h6.mul_right_eq_zero.1 (by linear_combination -h5))
    refine AlgHom.ext fun a ↦ ?_
    induction a using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | @homogeneous l a => simpa [h1] using ht l a a.2
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  exact ⟨hfin, Algebra.Etale.of_formallyUnramified_of_flat⟩

end GradedAlgebra.IsStronglyGraded
