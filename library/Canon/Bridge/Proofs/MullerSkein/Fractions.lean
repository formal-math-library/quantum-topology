import Canon.Other.Proofs.Lemmas.Algebra.FractionDivisionRing
import Canon.Other.Proofs.Lemmas.Skein.BasedQuantumTorus.Embedding
import Canon.Other.Proofs.Lemmas.Skein.BasedQuantumTorus.FractionRing
import Canon.RingTheory.SkewFieldOfFractions

/-!
# Left and right fractions

An algebra that sits in a based quantum torus over a domain with the generators as images has
common right multiples as well as left ones, as the transposed torus is its opposite. So for it
division rings of left fractions and skew fields of right fractions are the same.

## Main results

* `Canon.BasedQuantumTorus.exists_mul_eq_mul_right`;
* `Canon.BasedQuantumTorus.exists_mul_eq_mul_of_apply_gen`;
* `Canon.IsFractionDivisionRing.isSkewFieldOfFractions`;
* `Canon.IsFractionDivisionRing.of_isSkewFieldOfFractions`.
-/

noncomputable section

open Matrix MulOpposite

namespace Canon.BasedQuantumTorus

variable {ι : Type*} [Fintype ι] {R : Type*} [CommRing R] {u : Rˣ} {L : Matrix ι ι ℤ}

/-- Two elements of a quantum torus over a domain, the second nonzero, have a common right
multiple. -/
theorem exists_mul_eq_mul_right [IsDomain R] (r : BasedQuantumTorus u L)
    {s : BasedQuantumTorus u L} (hs : s ≠ 0) : ∃ c d, d ≠ 0 ∧ r * d = s * c := by
  let κ : BasedQuantumTorus u L.transpose →ₐ[R] (BasedQuantumTorus u L)ᵐᵒᵖ :=
    lift (fun a => op (monomial u L a)) (by simp) fun a b => by
      rw [← op_mul, monomial_mul_monomial, dotProduct_mulVec a, vecMul_transpose, op_smul,
        dotProduct_comm (L *ᵥ a), add_comm]
  let κ' : BasedQuantumTorus u L.transpose →ₗ[R] BasedQuantumTorus u L :=
    (opLinearEquiv R).symm.toLinearMap.comp κ.toLinearMap
  have hκ' : κ' = ((basis u L.transpose).equiv (basis u L) (Equiv.refl _)).toLinearMap :=
    (basis u L.transpose).ext fun a => by
      rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply, Equiv.refl_apply, basis_apply, basis_apply]
      simp [κ', κ]
  have hbij : Function.Bijective κ' := hκ' ▸ LinearEquiv.bijective _
  obtain ⟨r', rfl⟩ := hbij.2 r
  obtain ⟨s', rfl⟩ := hbij.2 s
  have hs' : s' ≠ 0 := fun h => hs (by rw [h, map_zero])
  have hF := toFractionRing_ne_zero u L.transpose hs'
  obtain ⟨q, p, hp, hx⟩ := exists_inv_mul_eq u L.transpose
    (toFractionRing u L.transpose r' * (toFractionRing u L.transpose s')⁻¹)
  rw [eq_inv_mul_iff_mul_eq₀ (toFractionRing_ne_zero u _ hp), ← mul_assoc,
    mul_inv_eq_iff_eq_mul₀ hF, ← map_mul, ← map_mul] at hx
  refine ⟨κ' q, κ' p, fun h => hp (hbij.1 (h.trans (map_zero κ').symm)), ?_⟩
  have := congrArg unop (congrArg κ (toFractionRing_injective u _ hx))
  simpa [κ', map_mul] using this

variable [DecidableEq ι]

/-- Every element times a monomial with large exponents on the right is a polynomial in the
generators. -/
theorem exists_forall_mul_monomial_mem_adjoin (y : BasedQuantumTorus u L) :
    ∃ n : ℕ, ∀ a : ι → ℤ, (∀ i, (n : ℤ) ≤ a i) →
      y * monomial u L a ∈ Algebra.adjoin R (Set.range (gen u L)) := by
  have hy := mem_span_monomial u L y
  induction hy using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨b, rfl⟩ := h
    refine ⟨Finset.univ.sup fun i => (b i).natAbs, fun a ha => ?_⟩
    rw [monomial_mul_monomial]
    refine Subalgebra.smul_mem _ (monomial_mem_adjoin_gen fun i => ?_) _
    have := ha i
    have : (b i).natAbs ≤ Finset.univ.sup fun i => (b i).natAbs :=
      Finset.le_sup (f := fun i => (b i).natAbs) (Finset.mem_univ i)
    simp only [Pi.add_apply]
    omega
  | zero => exact ⟨0, fun a _ => by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨m, hm⟩ := hy
    obtain ⟨n, hn⟩ := hz
    refine ⟨m + n, fun a ha => ?_⟩
    rw [add_mul]
    refine add_mem (hm a fun i => ?_) (hn a fun i => ?_) <;>
      · have := ha i; omega
  | smul c y _ hy =>
    obtain ⟨n, hn⟩ := hy
    exact ⟨n, fun a ha => by rw [smul_mul_assoc]; exact Subalgebra.smul_mem _ (hn a ha) c⟩

variable {A : Type*} [Semiring A] [Algebra R A] {f : A →ₐ[R] BasedQuantumTorus u L} {x : ι → A}

/-- An algebra in a quantum torus over a domain that contains the generators has common right
multiples. -/
theorem exists_mul_eq_mul_of_apply_gen [IsDomain R] (hf : Function.Injective f)
    (hx : ∀ i, f (x i) = gen u L i) (a : A) {b : A} (hb : f b ≠ 0) :
    ∃ c d, d ≠ 0 ∧ a * d = b * c := by
  obtain ⟨C, D, hD, hCD⟩ := exists_mul_eq_mul_right (f a) hb
  obtain ⟨m, hm⟩ := exists_forall_mul_monomial_mem_adjoin C
  obtain ⟨n, hn⟩ := exists_forall_mul_monomial_mem_adjoin D
  have h : Algebra.adjoin R (Set.range (gen u L)) =
      (Algebra.adjoin R (Set.range x)).map f := by
    rw [AlgHom.map_adjoin, ← Set.range_comp]
    exact congrArg (fun g => Algebra.adjoin R (Set.range g)) (funext fun i => (hx i).symm)
  set e : ι → ℤ := fun _ => ((m + n : ℕ) : ℤ)
  have hc := hm e fun i => by simp [e]
  have hd := hn e fun i => by simp [e]
  rw [h, Subalgebra.mem_map] at hc hd
  obtain ⟨c, -, hc⟩ := hc
  obtain ⟨d, -, hd⟩ := hd
  refine ⟨c, d, fun h0 => hD ?_, hf ?_⟩
  · refine (isUnit_monomial u L e).mul_left_eq_zero.1 ?_
    rw [← hd, h0, map_zero]
  · rw [map_mul, map_mul, hc, hd, ← mul_assoc, hCD, mul_assoc]

end Canon.BasedQuantumTorus

namespace Canon.IsFractionDivisionRing

variable {R A K : Type*} [CommRing R] [Ring A] [Algebra R A] [DivisionRing K] [Algebra R K]
  {ι : A →ₐ[R] K}

/-- With common right multiples, left fractions are right fractions. -/
theorem isSkewFieldOfFractions (hι : IsFractionDivisionRing ι)
    (hright : ∀ a b : A, b ≠ 0 → ∃ c d, d ≠ 0 ∧ a * d = b * c) :
    IsSkewFieldOfFractions ι.toRingHom := by
  refine ⟨hι.1, fun x => ?_⟩
  obtain ⟨a, b, hb, rfl⟩ := hι.2 x
  obtain ⟨c, d, hd, h⟩ := hright a b fun e => hb (by rw [e, map_zero])
  have hd' : ι d ≠ 0 := fun e => hd (hι.1 (e.trans (map_zero ι).symm))
  refine ⟨c, d, hd, ?_⟩
  show _ = ι c * (ι d)⁻¹
  rw [eq_mul_inv_iff_mul_eq₀ hd', mul_assoc, ← map_mul, h, map_mul, inv_mul_cancel_left₀ hb]

/-- With a division ring of left fractions, right fractions are left fractions. -/
theorem of_isSkewFieldOfFractions {D : Type*} [DivisionRing D] [Algebra R D] {ι₀ : A →ₐ[R] D}
    (hι₀ : IsFractionDivisionRing ι₀) (h : IsSkewFieldOfFractions ι.toRingHom) :
    IsFractionDivisionRing ι := by
  refine ⟨h.1, fun x => ?_⟩
  obtain ⟨a, b, hb, rfl⟩ := h.2 x
  obtain ⟨p, q, hq, hpq⟩ := hι₀.exists_mul_eq_mul a
    (d := b) fun e => hb (hι₀.1 (e.trans (map_zero ι₀).symm))
  have hb' : ι b ≠ 0 := fun e => hb (h.1 (e.trans (map_zero ι).symm))
  have hq' : ι q ≠ 0 := fun e => hq (by rw [h.1 (e.trans (map_zero ι).symm), map_zero])
  refine ⟨p, q, hq', ?_⟩
  show ι a * (ι b)⁻¹ = _
  rw [eq_inv_mul_iff_mul_eq₀ hq', ← mul_assoc, mul_inv_eq_iff_eq_mul₀ hb', ← map_mul, ← map_mul,
    hpq]

end Canon.IsFractionDivisionRing

end
