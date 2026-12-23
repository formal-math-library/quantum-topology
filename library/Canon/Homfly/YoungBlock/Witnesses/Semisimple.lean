/-
Semisimplicity of the skein algebra of braids, and the ideals of semisimple rings.
-/
import Canon.Homfly.SkeinAlgebra
import Canon.Lemmas.Hecke.GenericSemisimple
import Canon.Lemmas.Homfly.SkeinOfHecke
import Mathlib.RingTheory.TwoSidedIdeal.Operations

/-!
# Blocks of the skein algebra of braids

Where `s` is transcendental the skein algebra of braids is semisimple, as a quotient of a generic
Hecke algebra, so each of its two-sided ideals has a unit, a central idempotent.

## Main results

* `Homfly.YoungBlockSanity.isSemisimpleRing_skeinAlgebra`: the skein algebra is semisimple.
* `Homfly.YoungBlockSanity.exists_central_idempotent`: the unit of a two-sided ideal.
-/

noncomputable section

namespace Homfly.YoungBlockSanity

open Polynomial

/-- The Hecke algebra with `T ^ 2 = (q - 1) T + q` is semisimple for transcendental `q`. -/
theorem isSemisimpleRing_hecke {K : Type*} [Field K] {q : K} (hq : Transcendental ℤ q) (n : ℕ) :
    IsSemisimpleRing (HeckeAlgebraB K (q - 1) q n) := by
  classical
  have hfree := HeckeAlgebraB.free ℤ[X] (X - 1) X n
  have hfin := HeckeAlgebraB.finite ℤ[X] (X - 1) X n
  let c := Module.Free.chooseBasis ℤ[X] (HeckeAlgebraB ℤ[X] (X - 1) X n)
  -- the trace form is non-degenerate at `q = 1`
  let φ₀ : ℤ[X] →+* ℚ := eval₂RingHom (Int.castRingHom ℚ) 1
  obtain ⟨e₀, he₀⟩ := HeckeAlgebraB.exists_basis_mapRingHom φ₀ (X - 1) X n c
  have h₀ : RegularTrace.IsFibre c φ₀ (HeckeAlgebraB.mapRingHom φ₀ (X - 1) X n) e₀ :=
    ⟨fun r x => HeckeAlgebraB.mapRingHom_smul _ _ _ _ r x, fun i => (he₀ i).symm⟩
  have := HeckeAlgebraB.isSemisimpleRing_of_zero_one (n := n) (φ₀ (X - 1)) (φ₀ X) (by simp [φ₀])
    (by simp [φ₀])
  have hdet : (RegularTrace.gram c).det ≠ 0 := fun h =>
    RegularTrace.det_gram_ne_zero e₀ (by rw [h₀.det_gram, h, map_zero])
  -- so it is non-degenerate at every transcendental value
  let φ : ℤ[X] →+* K := (aeval q : ℤ[X] →ₐ[ℤ] K)
  obtain ⟨e, he⟩ := HeckeAlgebraB.exists_basis_mapRingHom φ (X - 1) X n c
  have h : RegularTrace.IsFibre c φ (HeckeAlgebraB.mapRingHom φ (X - 1) X n) e :=
    ⟨fun r x => HeckeAlgebraB.mapRingHom_smul _ _ _ _ r x, fun i => (he i).symm⟩
  have hss := RegularTrace.isSemisimpleRing_of_det_gram_ne_zero e (by
    rw [h.det_gram]
    exact fun h0 => hdet (transcendental_iff_injective.1 hq (h0.trans (map_zero _).symm)))
  have h1 : φ (X - 1) = q - 1 := by simp [φ]
  have h2 : φ X = q := by simp [φ]
  rwa [h1, h2] at hss

/-- For transcendental `s` the skein algebra of braids is semisimple. -/
theorem isSemisimpleRing_skeinAlgebra {K : Type*} [Field K] (x s : Kˣ)
    (hs : Transcendental ℤ (s : K)) (n : ℕ) :
    IsSemisimpleRing (SkeinAlgebra K (↑x⁻¹ : K) ((s : K) - ↑s⁻¹) n) := by
  have := isSemisimpleRing_hecke (hs.pow two_pos) n
  have h0 := s.ne_zero
  let e := (HeckeAlgebraB.rescale n (x * s⁻¹) ((s : K) ^ 2 - 1) ((s : K) ^ 2)).trans
    (HeckeAlgebraB.congrParam n (a' := (x : K) * ((s : K) - ↑s⁻¹)) (b' := (x : K) ^ 2)
      (by simp; field_simp) (by simp; field_simp))
  have := e.toRingEquiv.isSemisimpleRing
  exact (SkeinAlgebra.ofHecke x ((s : K) - ↑s⁻¹) n).toRingHom.isSemisimpleRing_of_surjective
    (SkeinAlgebra.ofHecke_surjective x _ n)

/-- A two-sided ideal of a semisimple ring has a unit, which is a central idempotent. -/
theorem exists_central_idempotent {A : Type*} [Ring A] [IsSemisimpleRing A]
    (I : TwoSidedIdeal A) :
    ∃ e ∈ I, IsIdempotentElem e ∧ (∀ a, Commute e a) ∧ ∀ a ∈ I, e * a = a := by
  obtain ⟨e, he, hI⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (TwoSidedIdeal.asIdeal I)
  have hmem : ∀ a, a ∈ I ↔ ∃ b, b * e = a := fun a => by
    rw [← Ideal.mem_span_singleton', ← hI, TwoSidedIdeal.mem_asIdeal]
  have heI : e ∈ I := (hmem e).2 ⟨1, one_mul e⟩
  have hr : ∀ a ∈ I, a * e = a := fun a ha => by
    obtain ⟨b, rfl⟩ := (hmem a).1 ha
    rw [mul_assoc, he]
  have hl : ∀ a ∈ I, e * a = a := fun a ha => by
    -- the left ideal of `y = a - e a` is nilpotent
    have hy : a - e * a ∈ I := I.sub_mem ha (I.mul_mem_left _ _ ha)
    have h0 : ∀ z ∈ I, z * (a - e * a) = 0 := fun z hz => by
      rw [mul_sub, ← mul_assoc, hr z hz, sub_self]
    obtain ⟨f, hf, hJ⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (Ideal.span {a - e * a})
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1
      (hJ.symm ▸ Ideal.mem_span_singleton_self f : f ∈ Ideal.span {a - e * a})
    have hf0 : f = 0 := by
      rw [← hf.eq, ← hb, mul_assoc, ← mul_assoc _ b, h0 _ (I.mul_mem_right _ _ hy), mul_zero]
    have := Ideal.mem_span_singleton_self (a - e * a)
    rw [hJ, hf0, Ideal.span_singleton_eq_bot.2 rfl, Ideal.mem_bot, sub_eq_zero] at this
    exact this.symm
  exact ⟨e, heI, he, fun a => (hr _ (I.mul_mem_right _ a heI)).symm.trans
    ((mul_assoc _ _ _).trans (hl _ (I.mul_mem_left a _ heI))), hl⟩

end Homfly.YoungBlockSanity

end
