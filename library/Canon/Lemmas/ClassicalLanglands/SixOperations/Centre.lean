import Canon.Lemmas.ClassicalLanglands.Differential.Constants
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Frame

/-!
# The centre of a ring of differential operators

In a ring with a frame of coordinate derivations the functions are their own centraliser, so the
centre consists of the functions killed by all the derivations.  For the differential operators of
a domain with coordinates over an algebraically closed field of characteristic zero these are the
constants.  Hence the automorphisms of `D_X` as a bimodule over itself are constants on
irreducible opens, which is the torsor condition of the rigidity lemma.

## Main results

* `DifferentialFrame.exists_coeff_eq_of_forall_commute_coeff`.
* `DerivedGeometry.CoordinateSystem.exists_algebraMap_eq_of_forall_commute`: the centre is `k`.
-/

universe u v

noncomputable section

open MvPolynomial

namespace DifferentialFrame

variable {R : Type u} {D : Type v} [CommRing R] [Ring D] {n : ℕ} (Φ : DifferentialFrame R D n)

/-- An operator of order zero is a function. -/
theorem exists_coeff_eq_of_mem_orderLT_one {P : D} (hP : P ∈ Φ.orderLT 1) :
    ∃ g, Φ.coeff g = P := by
  obtain ⟨s, rfl⟩ := Φ.nf.surjective P
  rw [mem_orderLT, AddEquiv.symm_apply_apply, mem_polyLT] at hP
  refine ⟨s.coeff 0, ?_⟩
  rw [← nf_C]
  congr 1
  ext α
  rw [coeff_C]
  split_ifs with h
  · rw [h]
  · by_contra hne
    exact h ((Finsupp.degree_eq_zero_iff α).1
      (Nat.lt_one_iff.1 (hP α (Ne.symm hne)))).symm

/-- **The functions are their own centraliser.**  If there are functions on which the derivations
of the frame are dual, an operator commuting with all functions is a function. -/
theorem exists_coeff_eq_of_forall_commute_coeff [IsAddTorsionFree R]
    (hx : ∃ x : Fin n → R, ∀ i j, Φ.der i (x j) = if i = j then 1 else 0) {P : D}
    (hP : ∀ f, Commute P (Φ.coeff f)) : ∃ g, Φ.coeff g = P := by
  classical
  obtain ⟨x, hx⟩ := hx
  suffices ∀ d, ∀ P ∈ Φ.orderLT (d + 1), (∀ f, Commute P (Φ.coeff f)) → P ∈ Φ.orderLT 1 by
    obtain ⟨d, hd⟩ := Φ.exists_mem_orderLT P
    exact Φ.exists_coeff_eq_of_mem_orderLT_one (this d P hd hP)
  intro d
  induction d with
  | zero => exact fun P hP _ => hP
  | succ d ih =>
    intro P hPd hP
    refine ih P ?_ hP
    obtain ⟨s, rfl⟩ := Φ.nf.surjective P
    rw [mem_orderLT, AddEquiv.symm_apply_apply] at hPd ⊢
    have hpd : ∀ j, pderiv j s ∈ polyLT R n d := by
      intro j
      have h := Φ.commutator_coeff_sub_mem (d + 1) (x j) hPd
      rw [(hP (x j)).eq, sub_self, zero_sub, neg_mem_iff, Nat.add_sub_cancel, mem_orderLT,
        AddEquiv.symm_apply_apply, hamiltonian_apply] at h
      simpa [hx] using h
    rw [mem_polyLT] at hPd ⊢
    intro α hα
    by_contra hdeg
    rw [not_lt] at hdeg
    obtain ⟨β, j, rfl⟩ := exists_eq_add_single (α := α) fun h => by simp [h] at hdeg
    have hβ : d ≤ β.degree := by simpa [Finsupp.degree_single] using hdeg
    have h0 : MvPolynomial.coeff β (pderiv j s) = 0 := by
      by_contra hne
      exact absurd (mem_polyLT.1 (hpd j) β hne) (not_lt.2 hβ)
    have h0' : (β j + 1) • MvPolynomial.coeff (β + Finsupp.single j 1) s = 0 := by
      rw [coeff_pderiv] at h0
      rw [nsmul_eq_mul, mul_comm, Nat.cast_add, Nat.cast_one]
      exact h0
    exact hα ((smul_eq_zero.1 h0').resolve_left (Nat.succ_ne_zero _))

/-- A function that commutes with the operators of the frame is killed by their derivations. -/
theorem der_eq_zero_of_commute {i : Fin n} {g : R} (h : Commute (Φ.coeff g) (Φ.op i)) :
    Φ.der i g = 0 := by
  refine Φ.coeff_injective (?_ : _ = Φ.coeff 0)
  have := Φ.op_coeff i g
  rw [← h.eq, eq_comm, add_eq_left] at this
  rw [this, map_zero]

end DifferentialFrame

namespace DerivedGeometry.CoordinateSystem

variable {k A : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A] {n : ℕ}
  (c : CoordinateSystem k A (Fin n))

include c in
/-- Over an algebraically closed field of characteristic zero, a function on a domain killed by
all coordinate derivations is constant. -/
theorem exists_algebraMap_eq_of_deriv_eq_zero [IsAlgClosed k] [IsDomain A] {g : A}
    (hg : ∀ i, c.deriv i g = 0) : ∃ a : k, algebraMap k A a = g := by
  have hD : KaehlerDifferential.D k A g = 0 :=
    c.basis.repr.injective (Finsupp.ext fun i => by rw [← deriv_apply, hg, map_zero]; rfl)
  let K := FractionRing A
  have hDK : KaehlerDifferential.D k K (algebraMap A K g) = 0 := by
    rw [← KaehlerDifferential.map_D k k A K, hD, map_zero]
  obtain ⟨a, ha⟩ := KaehlerDifferential.exists_algebraMap_eq_of_D_eq_zero hDK
  refine ⟨a, IsFractionRing.injective A K ?_⟩
  rw [← IsScalarTower.algebraMap_apply, ha]

include c in
/-- **The centre of the differential operators is the constants**, for a domain with coordinates
over an algebraically closed field of characteristic zero. -/
theorem exists_algebraMap_eq_of_forall_commute [IsAlgClosed k] [IsDomain A]
    (P : differentialOperators k A) (hP : ∀ Q, Commute P Q) :
    ∃ a : k, algebraMap k (differentialOperators k A) a = P := by
  classical
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap k A).injective
  obtain ⟨g, rfl⟩ := c.differentialFrame.exists_coeff_eq_of_forall_commute_coeff
    ⟨c.coord, fun i j => c.deriv_coord i j⟩ fun f => hP _
  obtain ⟨a, rfl⟩ := c.exists_algebraMap_eq_of_deriv_eq_zero fun i =>
    c.differentialFrame.der_eq_zero_of_commute (hP _)
  exact ⟨a, ((mulOperator (k := k)).commutes a).symm⟩

end DerivedGeometry.CoordinateSystem
