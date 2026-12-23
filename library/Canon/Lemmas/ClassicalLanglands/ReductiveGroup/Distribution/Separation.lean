/-
Distributions at the unit separate the functions on a connected affine algebraic group.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Distribution.Enveloping
import Canon.Lemmas.Hopf.CartierReduced
import Canon.Algebra.Lie.UniversalEnveloping.HopfAlgebra
import Canon.Lemmas.Hopf.UnipotentPoints
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Separation of functions by distributions at the unit

Let `k` be algebraically closed of characteristic zero and `G = Spec H` connected of finite type.
A function killed by all iterated invariant derivations at the unit is zero: the ideal `J` of
its translates by distributions and its annihilator `A` satisfy `J + A = 1`, by translation to
each point and the intersection theorem of Krull, and `J * A = 0` as `H` is reduced; connectedness
leaves `A = 1`.

## Main results

* `HopfAlgebra.mem_pow_ker_counit_of_distribution_eq_zero`
* `HopfAlgebra.eq_zero_of_forall_distribution_eq_zero`
-/

noncomputable section

open Coalgebra TensorProduct WithConv

namespace HopfAlgebra

variable {k : Type*} [Field k] [CharZero k] {H : Type*} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H]

/-- A function killed by all distributions at the unit lies in every power of the augmentation
ideal. -/
theorem mem_pow_ker_counit_of_distribution_eq_zero {f : H}
    (hf : ∀ u, (distribution k H u).ofConv f = 0) (n : ℕ) :
    f ∈ RingHom.ker (Bialgebra.counitAlgHom k H) ^ n := by
  refine mem_pow_ker_counit_of_forall_derivation_mem
    {g : H | ∀ u, (distribution k H u).ofConv g = 0} (fun g hg ↦ ?_) (invariantDerivation k H)
    (fun ξ g ↦ ?_) (fun ξ g hg u ↦ ?_) hf n
  · rw [← distribution_one_apply]
    exact hg 1
  · rw [invariantDerivation_apply, counit_formTranslate]
  · rw [invariantDerivation_apply, ← distribution_ι, ← distribution_mul_apply]
    exact hg _

variable [IsAlgClosed k]

/-- A maximal ideal of the functions is the kernel of a point. -/
theorem exists_point_ker_eq (M : Ideal H) [M.IsMaximal] :
    ∃ g : H →ₐ[k] k, RingHom.ker g = M := by
  let _ : Field (H ⧸ M) := Ideal.Quotient.field M
  have : Algebra.FiniteType k (H ⧸ M) :=
    .of_surjective (Ideal.Quotient.mkₐ k M) (Ideal.Quotient.mkₐ_surjective k M)
  have : Module.Finite k (H ⧸ M) := finite_of_finite_type_of_isJacobsonRing k _
  let e : k ≃ₐ[k] (H ⧸ M) := AlgEquiv.ofBijective (Algebra.ofId k _)
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k M), Ideal.ext fun y ↦ ?_⟩
  rw [RingHom.mem_ker, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    map_eq_zero_iff e.symm e.symm.injective]
  exact Ideal.Quotient.eq_zero_iff_mem

omit [Algebra.FiniteType k H] [CharZero k] [IsAlgClosed k] in
/-- An element killing a function in a reduced ring kills its derivatives. -/
theorem mul_derivation_eq_zero [IsReduced H] (D : Derivation k H H) {a f : H} (h : a * f = 0) :
    a * D f = 0 := by
  have h1 : D (a * f) = 0 := by rw [h, map_zero]
  rw [D.leibniz, smul_eq_mul, smul_eq_mul] at h1
  refine IsReduced.eq_zero _ ⟨2, ?_⟩
  linear_combination (a * D f) * h1 - (D f * D a) * h

/-- An element killing a function kills all its translates by distributions. -/
theorem mul_formTranslate_distribution_eq_zero {a : H}
    (u : UniversalEnvelopingAlgebra k (PointDerivation k H)) :
    ∀ f, a * f = 0 → a * formTranslate k H (distribution k H u) f = 0 := by
  have : IsReduced H := isReduced_of_charZero (k := k)
  let S : Submodule k H := (LinearMap.mulLeft k a).ker
  let B : Subalgebra k (Module.End k H) :=
    { carrier := {φ | ∀ f ∈ S, φ f ∈ S}
      mul_mem' := fun {φ ψ} hφ hψ f hf ↦ hφ _ (hψ f hf)
      one_mem' := fun f hf ↦ hf
      add_mem' := fun {φ ψ} hφ hψ f hf ↦ S.add_mem (hφ f hf) (hψ f hf)
      zero_mem' := fun f _ ↦ S.zero_mem
      algebraMap_mem' := fun c f hf ↦ by
        rw [Module.algebraMap_end_apply]
        exact S.smul_mem c hf }
  suffices h : formTranslate k H (distribution k H u) ∈ B from h
  induction u using UniversalEnvelopingAlgebra.hopfAlgebra.induction k (PointDerivation k H) with
  | hr r => rw [AlgHom.commutes, AlgHom.commutes]; exact B.algebraMap_mem r
  | hι ξ =>
    intro f hf
    rw [distribution_ι, ← invariantDerivation_apply]
    exact mul_derivation_eq_zero _ hf
  | hmul x y hx hy => rw [map_mul, map_mul]; exact B.mul_mem hx hy
  | hadd x y hx hy => rw [map_add, map_add]; exact B.add_mem hx hy

/-- **Separation.**  On a connected affine algebraic group in characteristic zero, a function
killed by every distribution at the unit is zero. -/
theorem eq_zero_of_forall_distribution_eq_zero [ConnectedSpace (PrimeSpectrum H)] {f : H}
    (hf : ∀ u, (distribution k H u).ofConv f = 0) : f = 0 := by
  have : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing k H
  let J : Ideal H := Ideal.span (Set.range fun u ↦ formTranslate k H (distribution k H u) f)
  let A : Ideal H := (Submodule.span H {f}).annihilator
  have hA : ∀ a, a ∈ A ↔ a * f = 0 := fun a ↦ Submodule.mem_annihilator_span_singleton f a
  have hJA : J * A = ⊥ := by
    refine le_bot_iff.1 (Ideal.mul_le.2 fun j hj a ha ↦ Ideal.mem_bot.2 ?_)
    induction hj using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, rfl⟩ := hx
      rw [mul_comm]
      exact mul_formTranslate_distribution_eq_zero u f ((hA a).1 ha)
    | zero => rw [zero_mul]
    | add x y _ _ hx hy => rw [add_mul, hx, hy, add_zero]
    | smul r x _ hx => rw [smul_eq_mul, mul_assoc, hx, mul_zero]
  have htop : J ⊔ A = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨g, rfl⟩ := exists_point_ker_eq (k := k) M
    have hjet : ∀ u, (distribution k H u).ofConv (leftShift g f) = 0 := fun u ↦ by
      rw [apply_leftShift_linear, ← apply_formTranslate, ofConv_toConv]
      exact hle (Ideal.mem_sup_left (Ideal.subset_span ⟨u, rfl⟩))
    have hback : leftShift (pointInv g) (leftShift g f) = f := by
      rw [← AlgHom.comp_apply, leftShift_comp_leftShift, toConv_pointInv, mul_inv_cancel,
        leftShift_one, AlgHom.id_apply]
    have hmap : (RingHom.ker (Bialgebra.counitAlgHom k H)).map (leftShift (pointInv g)) ≤
        RingHom.ker g := by
      refine Ideal.map_le_iff_le_comap.2 fun y hy ↦ RingHom.mem_ker.2 ?_
      rw [apply_leftShift, toConv_pointInv, inv_mul_cancel]
      exact hy
    have hf' : f ∈ (⨅ i : ℕ, RingHom.ker g ^ i • ⊤ : Submodule H H) := by
      simp only [Submodule.mem_iInf, smul_eq_mul, Ideal.mul_top]
      intro i
      have h1 : f ∈ ((RingHom.ker (Bialgebra.counitAlgHom k H)) ^ i).map
          (leftShift (pointInv g)) :=
        hback ▸ Ideal.mem_map_of_mem _ (mem_pow_ker_counit_of_distribution_eq_zero hjet i)
      rw [Ideal.map_pow] at h1
      exact Ideal.pow_right_mono hmap i h1
    obtain ⟨r, hr⟩ := ((RingHom.ker g).mem_iInf_smul_pow_eq_bot_iff f).1 hf'
    have h1 : (1 - (r : H)) ∈ RingHom.ker g := hle (Ideal.mem_sup_right ((hA _).2
      (by rw [sub_mul, one_mul, ← smul_eq_mul, hr, sub_self])))
    exact hM.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using add_mem h1 r.2))
  have hJne : (1 : H) ∉ J := fun h ↦ by
    have : J ≤ RingHom.ker (Bialgebra.counitAlgHom k H) := Ideal.span_le.2 (by
      rintro _ ⟨u, rfl⟩
      exact (counit_formTranslate _ f).trans (hf u))
    simpa using this h
  rw [Ideal.eq_top_iff_one, Submodule.mem_sup] at htop
  obtain ⟨j, hj, a, ha, hja⟩ := htop
  have h0 : j * a = 0 := by
    simpa [hJA] using Ideal.mul_mem_mul hj ha
  have hidem : IsIdempotentElem a := show a * a = a by linear_combination a * hja - h0
  rcases HopfPoint.eq_zero_or_eq_one_of_connectedSpace hidem with rfl | rfl
  · rw [add_zero] at hja
    exact absurd (hja ▸ hj) hJne
  · simpa using (hA 1).1 ha

end HopfAlgebra
