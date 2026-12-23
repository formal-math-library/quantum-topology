/-
Étale algebras: the definition by a splitting of the diagonal, examples and non-examples.
-/
import Canon.DerivedGeometry.EtaleAlgebras
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.Unramified.Finite

/-!
# Étale algebras over a commutative ring

## Main results

* `DerivedGeometry.EtaleAlgebras.isEtaleAlgebra_iff`: an algebra is étale exactly when it is
  finitely presented and flat, and multiplication is the projection of `B ⊗ B` onto a factor.
* `DerivedGeometry.EtaleAlgebras.complex_mem`, `DerivedGeometry.EtaleAlgebras.zmod_two_not_mem`:
  an extension of fields that is étale, and a quotient that is not.
* `DerivedGeometry.EtaleAlgebras.exists_iso_pow`: over an algebraically closed field the étale
  algebras are the finite powers of the field.
* `DerivedGeometry.EtaleAlgebras.baseChange`: étale algebras are stable under base change.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct DerivedGeometry.animatedAlgebras

namespace DerivedGeometry.EtaleAlgebras

/-- For an algebra of finite type unramified means that multiplication is the projection of the
tensor square onto a factor. -/
theorem formallyUnramified_iff {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    [Algebra.FiniteType R B] :
    Algebra.FormallyUnramified R B ↔ ∃ (C : Type u) (_ : CommRing C) (q : B ⊗[R] B →+* C),
      Function.Bijective ((Algebra.TensorProduct.lmul' R (S := B)).toRingHom.prod q) := by
  rw [Algebra.FormallyUnramified.iff_exists_tensorProduct]
  constructor
  · rintro ⟨t, ht, h1⟩
    have hI (x : B ⊗[R] B) (hx : Algebra.TensorProduct.lmul' R x = 0) : x * t = 0 := by
      have hm : x ∈ KaehlerDifferential.ideal R B := hx
      rw [← KaehlerDifferential.span_range_eq_ideal] at hm
      clear hx
      induction hm using Submodule.span_induction with
      | mem x h => obtain ⟨s, rfl⟩ := h; exact ht s
      | zero => exact zero_mul t
      | add x y _ _ hx hy => rw [add_mul, hx, hy, add_zero]
      | smul a x _ hx => rw [smul_eq_mul, mul_assoc, hx, mul_zero]
    have htt : t * t = t := by
      have := hI (t - 1) (by rw [map_sub, h1, map_one, sub_self])
      rwa [sub_mul, one_mul, sub_eq_zero] at this
    refine ⟨_, inferInstance, Ideal.Quotient.mk (Ideal.span {t}),
      (injective_iff_map_eq_zero _).2 fun x hx => ?_, fun ⟨b, c⟩ => ?_⟩
    · obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.1
        (Ideal.Quotient.eq_zero_iff_mem.1 (congrArg Prod.snd hx))
      have h := hI _ (congrArg Prod.fst hx)
      rwa [mul_right_comm, htt] at h
    · obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective c
      refine ⟨t * (b ⊗ₜ[R] 1) + (1 - t) * y, Prod.ext ?_ ?_⟩
      · change Algebra.TensorProduct.lmul' R _ = b
        simp [h1]
      · change Ideal.Quotient.mk (Ideal.span {t}) _ = _
        have h0 : Ideal.Quotient.mk (Ideal.span {t}) t = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self t)
        simp [h0]
  · rintro ⟨C, _, q, hq⟩
    obtain ⟨t, ht⟩ := hq.2 (1, 0)
    have h1 : Algebra.TensorProduct.lmul' R t = 1 := congrArg Prod.fst ht
    have h2 : q t = 0 := congrArg Prod.snd ht
    refine ⟨t, fun s => hq.1 (Prod.ext ?_ ?_), h1⟩
    · change Algebra.TensorProduct.lmul' R _ = Algebra.TensorProduct.lmul' R 0
      simp
    · change q _ = q 0
      rw [map_mul, h2, mul_zero, map_zero]

/-- An algebra is étale exactly when it is finitely presented, flat, and multiplication is the
projection of the tensor square onto a factor. -/
theorem isEtaleAlgebra_iff (R : Type u) [CommRing R] (B : CommAlgCat.{u} R) :
    isEtaleAlgebra R B ↔ Algebra.FinitePresentation R B ∧ Module.Flat R B ∧
      ∃ (C : Type u) (_ : CommRing C) (q : B ⊗[R] B →+* C),
        Function.Bijective ((Algebra.TensorProduct.lmul' R (S := B)).toRingHom.prod q) := by
  constructor
  · intro (h : Algebra.Etale R B)
    exact ⟨inferInstance, inferInstance, formallyUnramified_iff.1 inferInstance⟩
  · rintro ⟨_, _, h⟩
    have := formallyUnramified_iff.2 h
    exact (Algebra.Etale.of_formallyUnramified_of_flat : Algebra.Etale R B)

/-- The differentials of an étale algebra vanish. -/
theorem subsingleton_kaehlerDifferential {R : Type u} [CommRing R] {B : CommAlgCat.{u} R}
    (h : isEtaleAlgebra R B) : Subsingleton Ω[B⁄R] :=
  have : Algebra.Etale R B := h
  Algebra.FormallyUnramified.subsingleton_kaehlerDifferential

/-- Étale algebras stay étale under change of the base ring. -/
theorem baseChange {R : Type u} [CommRing R] {B : CommAlgCat.{u} R} (h : isEtaleAlgebra R B)
    (S : Type u) [CommRing S] [Algebra R S] : isEtaleAlgebra S (CommAlgCat.of S (S ⊗[R] B)) :=
  have : Algebra.Etale R B := h
  (inferInstance : Algebra.Etale S (S ⊗[R] B))

/-- The complex numbers are an étale algebra over the real numbers. -/
theorem complex_mem : isEtaleAlgebra ℝ (CommAlgCat.of ℝ ℂ) :=
  have : Algebra.FormallyEtale ℝ ℂ := Algebra.FormallyEtale.of_isSeparable ℝ ℂ
  (⟨inferInstance, Algebra.FinitePresentation.of_finiteType.1 inferInstance⟩ : Algebra.Etale ℝ ℂ)

/-- Over an algebraically closed field the étale algebras are the finite powers of the field. -/
theorem exists_iso_pow {K : Type u} [Field K] [IsAlgClosed K] (B : CommAlgCat.{u} K) :
    isEtaleAlgebra K B ↔ ∃ n : ℕ, Nonempty (B ≅ CommAlgCat.of K (Fin n → K)) := by
  constructor
  · intro h
    obtain ⟨I, _, A, _, _, e, hA⟩ := (Algebra.Etale.iff_exists_algEquiv_prod K B).1 h
    have (i : I) : Function.Bijective (Algebra.ofId K (A i)) :=
      have := (hA i).1
      IsAlgClosed.algebraMap_bijective_of_isIntegral
    let e' : B ≃ₐ[K] (I → K) :=
      e.trans (AlgEquiv.piCongrRight fun i => (AlgEquiv.ofBijective _ (this i)).symm)
    exact ⟨Nat.card I, ⟨CommAlgCat.isoMk
      (e'.trans (AlgEquiv.piCongrLeft K (fun _ => K) (Finite.equivFin I)))⟩⟩
  · rintro ⟨n, ⟨e⟩⟩
    exact (Algebra.Etale.of_equiv (CommAlgCat.algEquivOfIso e.symm) : Algebra.Etale K B)

/-- The integers modulo two are finitely presented and unramified over the integers, and not an
étale algebra: they are not flat. -/
theorem zmod_two_not_mem :
    Algebra.FinitePresentation ℤ (ZMod 2) ∧ Algebra.FormallyUnramified ℤ (ZMod 2) ∧
      ¬ isEtaleAlgebra ℤ (CommAlgCat.of ℤ (ZMod 2)) := by
  have hs : Function.Surjective (algebraMap ℤ (ZMod 2)) := ZMod.intCast_surjective
  refine ⟨Algebra.FinitePresentation.of_finiteType.1 (.of_surjective (Algebra.ofId ℤ _) hs),
    .of_surjective (Algebra.ofId ℤ _) hs, fun h => ?_⟩
  have : Algebra.Etale ℤ (ZMod 2) := h
  have h2 : Function.Injective fun x : ZMod 2 => (2 : ℤ) • x :=
    Module.Flat.isSMulRegular_of_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero two_ne_zero)
  exact absurd (@h2 1 0 (by decide)) (by decide)

end DerivedGeometry.EtaleAlgebras

end
