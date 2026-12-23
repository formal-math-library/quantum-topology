/-
Lattices in a band over the disc as submodules of the truncated standard lattice.
-/
import Canon.Lemmas.AlgebraicGeometry.Grassmannian.Incidence
import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.Admissible
import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.Disc
import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.Lattice
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.StableTwist

/-!
# Bands of lattices over the disc

A lattice `Λ` with `tᴺ R⟦t⟧ⁿ ⊆ Λ ⊆ t⁻ᴺ R⟦t⟧ⁿ` is recorded by its coordinates: the submodule of
`R^(2Nn)` of the first `2N` coefficients of `tᴺ Λ`. The coordinates are stable under the shift,
have finite projective quotient and commute with change of `R`, and an ideal decides when a
submodule becomes the coordinates of an admissible lattice.

## Main definitions

* `HopfAlgebra.DiscBand.bandCoords`: the coordinates of a lattice in a band.
* `HopfAlgebra.DiscBand.IsBandCoords`: coordinates of admissible lattices.

## Main results

* `HopfAlgebra.DiscBand.bandCoords_injective`: coordinates determine the lattice.
* `HopfAlgebra.DiscBand.bandCoords_mapLattice`: coordinates commute with change of `R`.
* `HopfAlgebra.DiscBand.exists_ideal_isBandCoords`: admissible lattices are a closed condition.
-/

noncomputable section

universe u

open PowerSeries BeilinsonDrinfeldGrassmannian RightComodule Matrix
open Grassmannian (extendSubmodule vectorMap)

namespace HopfAlgebra

section Pair

variable {S K : Type*} [CommRing S] [CommRing K] [Algebra S K] (f : S) [IsLocalization.Away f K]
  {n : ℕ}

omit [IsLocalization.Away f K] in
/-- Bands grow with their bound. -/
theorem InBand.mono {N N' : ℕ} (h : N ≤ N') {Λ : Submodule S (Fin n → K)} (hΛ : InBand f N Λ) :
    InBand f N' Λ := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨fun s ↦ ?_, fun w hw i ↦ ?_⟩
  · simpa [pow_add, mul_assoc] using hΛ.lower fun i ↦ f ^ e * s i
  · rw [pow_add, mul_comm (f ^ N), map_mul, mul_assoc]
    exact mul_mem ⟨f ^ e, rfl⟩ (hΛ.upper hw i)

section Quotient

variable [FaithfulSMul S K] {R : Type*} [CommRing R] [Algebra R S]

omit [FaithfulSMul S K] in
/-- Numerators identify the quotient of a band. -/
theorem nonempty_quotient_comap_divPow_equiv [Algebra R K] [IsScalarTower R S K]
    {N : ℕ} {Λ : Submodule S (Fin n → K)} :
    Nonempty (((Fin n → S) ⧸ Λ.comap (divPow K f n N)) ≃ₗ[R] BandQuotient f N Λ) := by
  let q : (Fin n → S) →ₗ[S] BandQuotient f N Λ := Submodule.mkQ _ ∘ₗ
    (divPow K f n N).codRestrict (upperBound K f n N) fun s ↦
      (range_divPow (K := K) f N).le (LinearMap.mem_range_self _ s)
  have hsurj : Function.Surjective q := fun x ↦ by
    obtain ⟨⟨w, hw⟩, rfl⟩ := Submodule.mkQ_surjective _ x
    obtain ⟨s, rfl⟩ := (range_divPow (K := K) f N).ge hw
    exact ⟨s, rfl⟩
  have hker : LinearMap.ker q = Λ.comap (divPow K f n N) := by
    ext s
    exact Submodule.Quotient.mk_eq_zero _
  exact ⟨((Submodule.quotEquivOfEq _ _ hker).symm ≪≫ₗ
    q.quotKerEquivOfSurjective hsurj).restrictScalars R⟩

variable {f} (hf : Algebra.IsParameter R f) {N : ℕ} {Λ : Submodule S (Fin n → K)} (hN : InBand f N Λ)
include hf hN

/-- The numerators of a lattice in a band have finite projective quotient over the base. -/
theorem IsFrameLattice.projective_quotient_comap (hΛ : IsFrameLattice Λ) :
    Module.Projective R ((Fin n → S) ⧸ Λ.comap (divPow K f n N)) ∧
      Module.Finite R ((Fin n → S) ⧸ Λ.comap (divPow K f n N)) := by
  let : Algebra R K := ((algebraMap S K).comp (algebraMap R S)).toAlgebra
  have : IsScalarTower R S K := .of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨_, _⟩ := hΛ.projective_bandQuotient hf hN
  obtain ⟨e⟩ := nonempty_quotient_comap_divPow_equiv (R := R) (K := K) f (N := N) (Λ := Λ)
  exact ⟨.of_equiv e.symm, .equiv e.symm⟩

/-- A submodule in a band whose numerators have finite projective quotient is a lattice. -/
theorem isFrameLattice_of_projective_quotient_comap
    [Module.Projective R ((Fin n → S) ⧸ Λ.comap (divPow K f n N))]
    [Module.Finite R ((Fin n → S) ⧸ Λ.comap (divPow K f n N))] : IsFrameLattice Λ := by
  let : Algebra R K := ((algebraMap S K).comp (algebraMap R S)).toAlgebra
  have : IsScalarTower R S K := .of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨e⟩ := nonempty_quotient_comap_divPow_equiv (R := R) (K := K) f (N := N) (Λ := Λ)
  have : Module.Projective R (BandQuotient f N Λ) := .of_equiv e
  have : Module.Finite R (BandQuotient f N Λ) := .equiv e
  exact isFrameLattice_of_projective_bandQuotient hf hN

end Quotient

variable {S' K' : Type*} [CommRing S'] [CommRing K'] [Algebra S' K'] {f' : S'}
  [IsLocalization.Away f' K'] {k : Type*} [Field k] [Algebra k K] [Algebra k K']
  {ψ : K →ₐ[k] K'} {θ : S →+* S'}
  (hψ : ∀ s, ψ (algebraMap S K s) = algebraMap S' K' (θ s)) (hθ : θ f = f')
include hψ hθ

/-- Division by powers commutes with maps of pairs. -/
theorem comp_divPow (N : ℕ) (s : Fin n → S) :
    ψ ∘ divPow K f n N s = divPow K' f' n N (θ ∘ s) :=
  funext fun i ↦ (isUnit_algebraMap_pow f' N).mul_left_cancel (by
    rw [pow_mul_divPow, Function.comp_apply, ← hθ, ← map_pow, ← hψ, ← map_mul, pow_mul_divPow,
      hψ, Function.comp_apply])

omit [IsLocalization.Away f K] [IsLocalization.Away f' K'] in
/-- The image of a submodule in a band lies in the band. -/
theorem InBand.mapLattice {N : ℕ} {Λ : Submodule S (Fin n → K)} (hΛ : InBand f N Λ) :
    InBand f' N (mapLattice S' ψ Λ) := by
  classical
  refine ⟨fun s ↦ ?_, fun w hw ↦ ?_⟩
  · have he : (fun i ↦ algebraMap S' K' (f' ^ N * s i)) =
        ∑ l, s l • ψ ∘ fun i ↦ algebraMap S K (f ^ N * (Pi.single l 1 : Fin n → S) i) := by
      funext i
      rw [Finset.sum_apply,
        Finset.sum_eq_single i (fun l _ hl ↦ by simp [Pi.single_eq_of_ne' hl]) (by simp),
        Pi.smul_apply, Function.comp_apply, Pi.single_eq_same, mul_one, hψ, map_pow θ, hθ,
        Algebra.smul_def, ← map_mul, mul_comm]
    rw [he]
    exact sum_mem fun l _ ↦ Submodule.smul_mem _ _ (comp_mem_mapLattice ψ (hΛ.lower _))
  · induction hw using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨w, hw, rfl⟩ := h
      intro i
      obtain ⟨r, hr⟩ := hΛ.upper hw i
      exact ⟨θ r, by rw [← hψ, hr, map_mul, hψ, map_pow, hθ]; rfl⟩
    | zero => exact zero_mem _
    | add a b _ _ ha hb => exact add_mem ha hb
    | smul r a _ ha => exact Submodule.smul_mem _ r ha

end Pair

namespace DiscBand

variable (R : Type u) [CommRing R] (N n : ℕ)

/-- The powers of `t` below `t²ᴺ`. -/
def monomials : ULift.{u} (Fin (2 * N)) → R⟦X⟧ :=
  fun j ↦ X ^ (j.down : ℕ)

/-- The coefficients below `t²ᴺ`. -/
def lowCoeffs : R⟦X⟧ →ₗ[R] ULift.{u} (Fin (2 * N)) → R :=
  LinearMap.pi fun j ↦ PowerSeries.coeff (j.down : ℕ)

/-- Multiplication by `t` on coefficients below `t²ᴺ`. -/
def shiftMatrix : Matrix (ULift.{u} (Fin (2 * N)) × Fin n) (ULift.{u} (Fin (2 * N)) × Fin n) R :=
  Matrix.of fun p q ↦ if (p.1.down : ℕ) = q.1.down + 1 ∧ p.2 = q.2 then 1 else 0

variable {R N n}

/-- The coefficients below `t²ᴺ` are a section modulo `t²ᴺ`. -/
theorem isTwistSection_lowCoeffs :
    IsTwistSection (monomials R N) ((X : R⟦X⟧) ^ (2 * N)) (lowCoeffs R N) := by
  refine ⟨fun s ↦ ⟨PowerSeries.mk fun m ↦ coeff (m + 2 * N) s, PowerSeries.ext fun m ↦ ?_⟩,
    fun t ↦ funext fun j ↦ ?_⟩
  · rw [map_add, map_sum, coeff_X_pow_mul']
    simp only [monomials, lowCoeffs, LinearMap.pi_apply, map_smul, coeff_X_pow, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    by_cases hm : 2 * N ≤ m
    · rw [Finset.sum_eq_zero fun j _ ↦ if_neg (by omega), if_pos hm, coeff_mk,
        Nat.sub_add_cancel hm, zero_add]
    · rw [Finset.sum_eq_single (ULift.up (⟨m, by omega⟩ : Fin (2 * N)))
        (fun j _ hj ↦ if_neg fun h ↦ hj (ULift.ext _ _ (Fin.ext h.symm)))
        (fun h ↦ absurd (Finset.mem_univ _) h), if_pos rfl, if_neg hm, add_zero]
  · simp only [lowCoeffs, LinearMap.pi_apply, Pi.zero_apply, coeff_X_pow_mul']
    exact if_neg (by omega)

/-- The coefficients of a combination of monomials. -/
theorem sectionPi_twistMap (v : ULift.{u} (Fin (2 * N)) × Fin n → R) :
    sectionPi n (lowCoeffs R N) (twistMap R n (monomials R N) v) = v := by
  funext ⟨j, i⟩
  simp only [sectionPi_apply, twistMap_apply, lowCoeffs, LinearMap.pi_apply, map_sum, map_smul,
    monomials, coeff_X_pow, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single j
    (fun l _ hl ↦ if_neg fun h ↦ hl (ULift.ext _ _ (Fin.ext h.symm)))
    (fun h ↦ absurd (Finset.mem_univ _) h), if_pos rfl]

/-- Multiplication by `t` shifts the coefficients. -/
theorem sectionPi_X_smul (x : Fin n → R⟦X⟧) :
    sectionPi n (lowCoeffs R N) ((X : R⟦X⟧) • x) =
      shiftMatrix R N n *ᵥ sectionPi n (lowCoeffs R N) x := by
  funext ⟨j, i⟩
  simp only [sectionPi_apply, lowCoeffs, LinearMap.pi_apply, Pi.smul_apply, smul_eq_mul, mulVec,
    dotProduct, shiftMatrix, of_apply, ite_mul, one_mul, zero_mul]
  rcases hj : (j.down : ℕ) with - | m
  · rw [coeff_zero_X_mul]
    exact (Finset.sum_eq_zero fun p _ ↦ if_neg fun h ↦ by omega).symm
  · rw [coeff_succ_X_mul, Finset.sum_eq_single
      ((ULift.up ⟨m, by omega⟩, i) : ULift.{u} (Fin (2 * N)) × Fin n)
      (fun p _ hp ↦ if_neg fun h ↦ hp (Prod.ext (ULift.ext _ _ (Fin.ext (by simp only; omega)))
        h.2.symm)) (fun h ↦ absurd (Finset.mem_univ _) h)]
    rw [if_pos ⟨rfl, rfl⟩]
    rfl

/-- A submodule stable under the shift is stable under multiplication by power series. -/
theorem sectionPi_smul_mem {M : Submodule R (ULift.{u} (Fin (2 * N)) × Fin n → R)}
    (hM : ∀ v ∈ M, shiftMatrix R N n *ᵥ v ∈ M) (s : R⟦X⟧) {x : Fin n → R⟦X⟧}
    (hx : sectionPi n (lowCoeffs R N) x ∈ M) : sectionPi n (lowCoeffs R N) (s • x) ∈ M := by
  have hpow : ∀ m : ℕ, sectionPi n (lowCoeffs R N) ((X : R⟦X⟧) ^ m • x) ∈ M := fun m ↦ by
    induction m with
    | zero => simpa using hx
    | succ m ih => rw [pow_succ', mul_smul, sectionPi_X_smul]; exact hM _ ih
  obtain ⟨t, ht⟩ := (isTwistSection_lowCoeffs (N := N)).exists_eq s
  rw [ht, add_smul, mul_smul, isTwistSection_lowCoeffs.sectionPi_add, Finset.sum_smul, map_sum]
  refine sum_mem fun j _ ↦ ?_
  rw [smul_assoc, map_smul]
  exact M.smul_mem _ (hpow _)

section Coords

variable (R N) in
/-- The **coordinates** of a submodule in the band: the coefficients below `t²ᴺ` of `tᴺ Λ`. -/
def bandCoords (Λ : Submodule R⟦X⟧ (Fin n → LaurentSeries R)) :
    Submodule R (ULift.{u} (Fin (2 * N)) × Fin n → R) :=
  twistSubmodule R (monomials R N) (Λ.comap (divPow (LaurentSeries R) X n N))

/-- Numerators of a submodule in a band contain the multiples of `t²ᴺ`. -/
theorem pow_smul_mem_comap {Λ : Submodule R⟦X⟧ (Fin n → LaurentSeries R)} (hΛ : InBand X N Λ)
    (x : Fin n → R⟦X⟧) :
    (X : R⟦X⟧) ^ (2 * N) • x ∈ Λ.comap (divPow (LaurentSeries R) X n N) := by
  have h : divPow (LaurentSeries R) (X : R⟦X⟧) n N ((X : R⟦X⟧) ^ (2 * N) • x) =
      fun i ↦ algebraMap R⟦X⟧ (LaurentSeries R) (X ^ N * x i) :=
    funext fun i ↦ (isUnit_algebraMap_pow (X : R⟦X⟧) N).mul_left_cancel (by
      rw [pow_mul_divPow, ← map_mul, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← pow_add, two_mul])
  rw [Submodule.mem_comap, h]
  exact hΛ.lower x

/-- **Coordinates determine a submodule in the band.** -/
theorem bandCoords_injective {Λ Λ' : Submodule R⟦X⟧ (Fin n → LaurentSeries R)}
    (hΛ : InBand X N Λ) (hΛ' : InBand X N Λ') (h : bandCoords R N Λ = bandCoords R N Λ') :
    Λ = Λ' := by
  have h' := (isTwistSection_lowCoeffs.twistSubmodule_inj (pow_smul_mem_comap hΛ)
    (pow_smul_mem_comap hΛ')).mp h
  rw [← inf_eq_right.2 hΛ.upper, ← inf_eq_right.2 hΛ'.upper, ← range_divPow,
    ← Submodule.map_comap_eq, ← Submodule.map_comap_eq, h']

/-- Coordinates are stable under the shift. -/
theorem shiftMatrix_mulVec_mem {Λ : Submodule R⟦X⟧ (Fin n → LaurentSeries R)}
    (hΛ : InBand X N Λ) {v : ULift.{u} (Fin (2 * N)) × Fin n → R}
    (hv : v ∈ bandCoords R N Λ) : shiftMatrix R N n *ᵥ v ∈ bandCoords R N Λ := by
  rw [← sectionPi_twistMap v, ← sectionPi_X_smul]
  exact isTwistSection_lowCoeffs.lift_mem_twistSubmodule (pow_smul_mem_comap hΛ) X hv

/-- **Coordinates of lattices have finite projective quotient.** -/
theorem projective_quotient_bandCoords {Λ : Submodule R⟦X⟧ (Fin n → LaurentSeries R)}
    (hΛ : InBand X N Λ) (hfr : IsFrameLattice Λ) :
    Module.Projective R ((ULift.{u} (Fin (2 * N)) × Fin n → R) ⧸ bandCoords R N Λ) ∧
      Module.Finite R ((ULift.{u} (Fin (2 * N)) × Fin n → R) ⧸ bandCoords R N Λ) := by
  obtain ⟨_, _⟩ := hfr.projective_quotient_comap PowerSeries.isParameter_X hΛ
  obtain ⟨e⟩ := isTwistSection_lowCoeffs.nonempty_quotient_equiv (pow_smul_mem_comap hΛ)
  exact ⟨.of_equiv e.symm, .equiv e.symm⟩

/-- **Every shift-stable submodule with finite projective quotient is the coordinates of a
lattice.** -/
theorem exists_bandCoords_eq {M : Submodule R (ULift.{u} (Fin (2 * N)) × Fin n → R)}
    (hM : ∀ v ∈ M, shiftMatrix R N n *ᵥ v ∈ M)
    [Module.Projective R ((ULift.{u} (Fin (2 * N)) × Fin n → R) ⧸ M)] :
    ∃ Λ : Submodule R⟦X⟧ (Fin n → LaurentSeries R),
      InBand X N Λ ∧ IsFrameLattice Λ ∧ bandCoords R N Λ = M := by
  obtain ⟨L, hL, rfl⟩ := isTwistSection_lowCoeffs.exists_eq_twistSubmodule_iff.mpr
    ⟨fun v ↦ by rw [sectionPi_twistMap, sub_self]; exact M.zero_mem,
      fun j v hv ↦ sectionPi_smul_mem hM _ (by rwa [sectionPi_twistMap])⟩
  let D := divPow (LaurentSeries R) (X : R⟦X⟧) n N
  have hD : Function.Injective D := fun s t h ↦ funext fun i ↦
    FaithfulSMul.algebraMap_injective R⟦X⟧ (LaurentSeries R)
      (by rw [← pow_mul_divPow (X : R⟦X⟧) N s i, ← pow_mul_divPow (X : R⟦X⟧) N t i]
          exact congrArg (_ * ·) (congrFun h i))
  have hband : InBand X N (L.map D) := by
    refine ⟨fun s ↦ ⟨(X : R⟦X⟧) ^ (2 * N) • s, hL s, funext fun i ↦ ?_⟩, ?_⟩
    · refine (isUnit_algebraMap_pow (X : R⟦X⟧) N).mul_left_cancel ?_
      rw [pow_mul_divPow, ← map_mul, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← pow_add, two_mul]
    · rw [← range_divPow]
      exact LinearMap.map_le_range
  have hcoords : (L.map D).comap D = L := Submodule.comap_map_eq_of_injective hD L
  obtain ⟨e⟩ := isTwistSection_lowCoeffs.nonempty_quotient_equiv hL
  let e'' := e ≪≫ₗ (Submodule.quotEquivOfEq _ _ hcoords.symm).restrictScalars R
  have : Module.Projective R ((Fin n → R⟦X⟧) ⧸ (L.map D).comap D) := .of_equiv e''
  have : Module.Finite R ((Fin n → R⟦X⟧) ⧸ (L.map D).comap D) := .equiv e''
  exact ⟨L.map D, hband,
    isFrameLattice_of_projective_quotient_comap PowerSeries.isParameter_X hband,
    congrArg (twistSubmodule R (monomials R N)) hcoords⟩

end Coords

section BaseChange

variable {k : Type u} [Field k] [Algebra k R] {R' : Type u} [CommRing R'] [Algebra k R']
  [Algebra R R'] [IsScalarTower k R R']

/-- The map of Laurent series along a map of coefficients. -/
abbrev coeffHom (k R R' : Type u) [Field k] [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
    [Algebra R R'] [IsScalarTower k R R'] : LaurentSeries R →ₐ[k] LaurentSeries R' :=
  LaurentSeries.mapCoeffAlgHom (IsScalarTower.toAlgHom k R R')

/-- The map of Laurent series on power series. -/
theorem coeffHom_algebraMap (s : R⟦X⟧) :
    coeffHom k R R' (algebraMap R⟦X⟧ (LaurentSeries R) s) =
      algebraMap R'⟦X⟧ (LaurentSeries R') (PowerSeries.map (algebraMap R R') s) := by
  refine HahnSeries.ext (funext fun j ↦ ?_)
  rw [LaurentSeries.coeff_mapCoeffAlgHom]
  refine (congrArg _ (PowerSeries.coeff_coe s j)).trans
    (Eq.trans ?_ (PowerSeries.coeff_coe _ j).symm)
  split_ifs <;> simp

/-- Coefficients below `t²ᴺ` commute with change of coefficients. -/
theorem sectionPi_map (x : Fin n → R⟦X⟧) :
    sectionPi n (lowCoeffs R' N) (fun i ↦ PowerSeries.map (algebraMap R R') (x i)) =
      vectorMap R' (sectionPi n (lowCoeffs R N) x) :=
  funext fun p ↦ by simp [sectionPi, lowCoeffs]

/-- The shift commutes with change of coefficients. -/
theorem shiftMatrix_map :
    (shiftMatrix R N n).map (algebraMap R R') = shiftMatrix R' N n := by
  ext p q
  simp [shiftMatrix, apply_ite (algebraMap R R')]

/-- **Coordinates commute with change of coefficients.** -/
theorem bandCoords_mapLattice {Λ : Submodule R⟦X⟧ (Fin n → LaurentSeries R)} (hΛ : InBand X N Λ) :
    bandCoords R' N (mapLattice R'⟦X⟧ (coeffHom k R R') Λ) =
      extendSubmodule R' (bandCoords R N Λ) := by
  have hD : ∀ s : Fin n → R⟦X⟧, coeffHom k R R' ∘ divPow (LaurentSeries R) X n N s =
      divPow (LaurentSeries R') X n N (fun i ↦ PowerSeries.map (algebraMap R R') (s i)) :=
    comp_divPow (X : R⟦X⟧) coeffHom_algebraMap (PowerSeries.map_X _) N
  have hshift : ∀ v ∈ extendSubmodule R' (bandCoords R N Λ),
      shiftMatrix R' N n *ᵥ v ∈ extendSubmodule R' (bandCoords R N Λ) := fun v hv ↦ by
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨v, hv, rfl⟩ := hv
      have h : shiftMatrix R' N n *ᵥ vectorMap R' v = vectorMap R' (shiftMatrix R N n *ᵥ v) :=
        funext fun p ↦ by
          rw [← shiftMatrix_map (R := R)]
          exact (RingHom.map_mulVec (algebraMap R R') (shiftMatrix R N n) v p).symm
      rw [h]
      exact Grassmannian.vectorMap_mem_extendSubmodule (shiftMatrix_mulVec_mem hΛ hv)
    | zero => simp
    | add a b _ _ ha hb => rw [mulVec_add]; exact add_mem ha hb
    | smul r a _ ha => rw [mulVec_smul]; exact Submodule.smul_mem _ r ha
  refine le_antisymm (fun v hv ↦ ?_) (Submodule.span_le.mpr ?_)
  · suffices h : ∀ w ∈ mapLattice R'⟦X⟧ (coeffHom k R R') Λ, ∃ x : Fin n → R'⟦X⟧,
        divPow (LaurentSeries R') X n N x = w ∧
          sectionPi n (lowCoeffs R' N) x ∈ extendSubmodule R' (bandCoords R N Λ) by
      obtain ⟨x, hx, hmem⟩ := h _ hv
      have hxv : x = twistMap R' n (monomials R' N) v := funext fun i ↦
        FaithfulSMul.algebraMap_injective R'⟦X⟧ (LaurentSeries R') (by
          rw [← pow_mul_divPow (X : R'⟦X⟧) N x i, hx, pow_mul_divPow])
      rwa [hxv, sectionPi_twistMap] at hmem
    intro w hw
    induction hw using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨w, hw, rfl⟩ := h
      obtain ⟨s, rfl⟩ : w ∈ LinearMap.range (divPow (LaurentSeries R) (X : R⟦X⟧) n N) := by
        rw [range_divPow]; exact hΛ.upper hw
      refine ⟨_, (hD s).symm, ?_⟩
      rw [sectionPi_map]
      exact Grassmannian.vectorMap_mem_extendSubmodule
        ((isTwistSection_lowCoeffs.sectionPi_mem_twistSubmodule (pow_smul_mem_comap hΛ) s).mpr hw)
    | zero => exact ⟨0, map_zero _, by rw [map_zero]; exact zero_mem _⟩
    | add a b _ _ ha hb =>
      obtain ⟨x, rfl, hx⟩ := ha
      obtain ⟨y, rfl, hy⟩ := hb
      exact ⟨x + y, map_add _ _ _, by rw [map_add]; exact add_mem hx hy⟩
    | smul r a _ ha =>
      obtain ⟨x, rfl, hx⟩ := ha
      exact ⟨r • x, map_smul _ _ _, sectionPi_smul_mem hshift r hx⟩
  · rintro _ ⟨v, hv, rfl⟩
    show divPow (LaurentSeries R') X n N (twistMap R' n (monomials R' N) (vectorMap R' v)) ∈
      mapLattice R'⟦X⟧ (coeffHom k R R') Λ
    have h : twistMap R' n (monomials R' N) (vectorMap R' v) =
        fun i ↦ PowerSeries.map (algebraMap R R') (twistMap R n (monomials R N) v i) :=
      funext fun i ↦ by
        simp only [twistMap_apply, monomials, PowerSeries.smul_eq_C_mul, Grassmannian.vectorMap_apply,
          map_sum, map_mul, map_pow, PowerSeries.map_C, PowerSeries.map_X]
    rw [h, ← hD]
    exact comp_mem_mapLattice (coeffHom k R R') hv

end BaseChange

section Admissible

variable (k : Type u) {H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  (c : Fin n → Fin n → H)

variable (R N) in
/-- A submodule is the **coordinates of an admissible lattice** in the band. -/
def IsBandCoords [Algebra k R] (M : Submodule R (ULift.{u} (Fin (2 * N)) × Fin n → R)) : Prop :=
  ∃ Λ : Submodule R⟦X⟧ (Fin n → LaurentSeries R),
    InBand X N Λ ∧ IsFrameLattice Λ ∧ IsAdmissible k c Λ ∧ bandCoords R N Λ = M

variable {k c} {μ : H →ₗ[k] k}

/-- **Admissible lattices are a closed condition on coordinates.** -/
theorem exists_ideal_isBandCoords (hμ : IsNormalizedIntegral μ)
    (hc : FDComod.IsComatrix (k := k) c) [Algebra k R]
    (M : Submodule R (ULift.{u} (Fin (2 * N)) × Fin n → R))
    [Module.Projective R ((ULift.{u} (Fin (2 * N)) × Fin n → R) ⧸ M)] :
    ∃ I : Ideal R, ∀ (B : Type u) [CommRing B] [Algebra k B] [Algebra R B] [IsScalarTower k R B],
      IsBandCoords B N k c (extendSubmodule B M) ↔ I ≤ RingHom.ker (algebraMap R B) := by
  obtain ⟨I, hI⟩ := Grassmannian.exists_ideal_stable_extendSubmodule.{u, u} M {shiftMatrix R N n}
  simp only [Set.mem_singleton_iff, forall_eq, shiftMatrix_map] at hI
  -- the lattice over the universal base
  have := Grassmannian.projective_quotient_extendSubmodule M (R ⧸ I)
  obtain ⟨Λ, hband, hfr, hM⟩ := exists_bandCoords_eq
    ((hI (R ⧸ I)).mpr (Ideal.Quotient.algebraMap_eq I ▸ Ideal.mk_ker.ge))
  obtain ⟨m, v, φ, hv, hφ, hres⟩ := hfr
  let J : Ideal (R ⧸ I) := Ideal.span {a | ∃ j < (0 : ℤ),
    ∃ w ∈ Submonoid.closure (Set.range (frameCoords k c v φ)), (legContract μ w).coeff j = a}
  have key : ∀ (B : Type u) [CommRing B] [Algebra k B] [Algebra R B] [IsScalarTower k R B]
      (h : I ≤ RingHom.ker (algebraMap R B)),
      IsBandCoords B N k c (extendSubmodule B M) ↔
        J ≤ RingHom.ker (Ideal.Quotient.lift I (algebraMap R B) h) := fun B _ _ _ _ h ↦ by
    let : Algebra (R ⧸ I) B := (Ideal.Quotient.lift I (algebraMap R B) h).toAlgebra
    have : IsScalarTower R (R ⧸ I) B :=
      IsScalarTower.of_algebraMap_eq fun r ↦ (Ideal.Quotient.lift_mk I _ h).symm
    have : IsScalarTower k (R ⧸ I) B := IsScalarTower.of_algebraMap_eq fun r ↦ by
      rw [IsScalarTower.algebraMap_apply k R (R ⧸ I), ← IsScalarTower.algebraMap_apply R (R ⧸ I) B,
        ← IsScalarTower.algebraMap_apply k R B]
    set ψ := coeffHom k (R ⧸ I) B
    have hψ : ∀ s, ψ (algebraMap (R ⧸ I)⟦X⟧ (LaurentSeries (R ⧸ I)) s) ∈
        (algebraMap B⟦X⟧ (LaurentSeries B)).range :=
      fun s ↦ ⟨_, (coeffHom_algebraMap s).symm⟩
    have hband' : InBand X N (mapLattice B⟦X⟧ ψ Λ) :=
      hband.mapLattice (X : (R ⧸ I)⟦X⟧) coeffHom_algebraMap (PowerSeries.map_X _)
    have hcoords : bandCoords B N (mapLattice B⟦X⟧ ψ Λ) = extendSubmodule B M := by
      rw [bandCoords_mapLattice hband, hM, Grassmannian.extendSubmodule_extendSubmodule]
    have hiff : IsAdmissible k c (mapLattice B⟦X⟧ ψ Λ) ↔
        J ≤ RingHom.ker (algebraMap (R ⧸ I) B) := by
      rw [isAdmissible_mapLattice_iff hv hφ hres hμ hc hψ, Ideal.span_le]
      simp only [LaurentSeries.mem_range_algebraMap_iff]
      constructor
      · rintro hall _ ⟨j, hj, w, hw, rfl⟩
        exact (LaurentSeries.coeff_mapCoeffAlgHom _ _ j).symm.trans (hall w hw j hj)
      · intro hall w hw j hj
        rw [LaurentSeries.coeff_mapCoeffAlgHom]
        exact hall ⟨j, hj, w, hw, rfl⟩
    refine Iff.trans ⟨?_, fun hadm ↦ ?_⟩ hiff
    · rintro ⟨Λ', hband'', -, hadm, hcoords'⟩
      rwa [bandCoords_injective hband' hband'' (hcoords.trans hcoords'.symm)]
    · exact ⟨_, hband', isFrameLattice_mapLattice hψ ⟨m, v, φ, hv, hφ, hres⟩, hadm, hcoords⟩
  refine ⟨J.comap (Ideal.Quotient.mk I), fun B _ _ _ _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · obtain ⟨Λ', hband', -, -, hM'⟩ := id h
    have hIB : I ≤ RingHom.ker (algebraMap R B) := (hI B).mp fun x hx ↦
      hM' ▸ shiftMatrix_mulVec_mem hband' (hM'.symm ▸ hx)
    intro a ha
    exact (Ideal.Quotient.lift_mk I (algebraMap R B) hIB).symm.trans ((key B hIB).mp h ha)
  · have hIB : I ≤ RingHom.ker (algebraMap R B) := fun a ha ↦ h (by
      rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr ha]; exact J.zero_mem)
    refine (key B hIB).mpr fun y hy ↦ ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact (Ideal.Quotient.lift_mk I (algebraMap R B) hIB).trans (h hy)

end Admissible

end DiscBand

end HopfAlgebra

end
