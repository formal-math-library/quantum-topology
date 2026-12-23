/-
Tests for the q-character by transfer matrices.
-/
import Canon.Lemmas.ComparisonTheorems.QuantumAffine.Modes.Half
import Canon.Lemmas.GarsideBaxter.Transfer.BaxterSeries
import Canon.Lemmas.GarsideBaxter.Transfer.Evaluation
import Canon.Lemmas.Published5.QCharacterTrace.HighestValues
import Canon.Lemmas.Published5.QCharacterTrace.HighestVector
import Canon.Lemmas.Published5.QCharacterTrace.RankOne
import Canon.Lemmas.Published5.QCharacterTrace.TraceCharacter
import Canon.Lemmas.Published5.QCharacterTrace.Value
import Canon.Lemmas.QuantumAffine.QCharacterGlue
import Canon.Lemmas.QuantumAffine.ScreeningDominant
import Canon.Lemmas.QuantumAffine.TensorCharacter
import Canon.Lemmas.QuantumGroup.QuantumAffine.EvalRMatrixSlTwo
import Canon.Lemmas.QuantumGroup.QuantumAffine.ExpCoeffAdd
import Canon.Lemmas.QuantumGroup.QuantumAffine.VectorSlThreeExample
import Canon.Lemmas.RootSystem.SmallRank
import Canon.FurtherNotions.TransferMatrixCharacter

/-!
# Tests for the q-character by transfer matrices

The q-character is the part over `H` of the transfer matrix of the universal R-matrix, as in the
source's definition.  It is a ring homomorphism, its constant term is the ordinary character, and it
is computed on the evaluation modules of rank one and on the vector module of `sl(3)`.  The
variables `Y_{i,a}` multiply to the source's series `A_{i,a}`.
-/

namespace FurtherNotions.TransferMatrixCharacter.Sanity

open Module QuantumGroup QuantumGroup.QuantumAffine TensorProduct Published5.QCharacterTrace
open ComparisonTheorems.QuantumAffine (expCoeff_congr)
open QuantumGroup.QuantumAffine.EvalRMatrix (expCoeff_one)

noncomputable section

section Algebra

variable {I : Type}

/-- The `k̃_λ` are group-like: `k̃_λ k̃_μ = k̃_{λ+μ}` and `k̃_0 = 1`. -/
theorem kTilde_add (x y : I → ℤ) :
    kTilde (x + y) = kTilde x * kTilde y ∧ kTilde (0 : I → ℤ) = 1 := by
  refine ⟨?_, rfl⟩
  rw [kTilde, kTilde, kTilde, AddMonoidAlgebra.single_mul_single, one_mul]

/-- The generators `h_{j,-n}` of `H` are different from each other, and so are the `k̃_λ`. -/
theorem injective_hNeg_and_kTilde :
    Function.Injective (fun p : I × ℕ+ => hNeg p.1 p.2) ∧ Function.Injective (kTilde (I := I)) :=
  ⟨fun _ _ h => MvPolynomial.X_injective (AddMonoidAlgebra.single_right_inj.1 h),
    AddMonoidAlgebra.single_left_injective one_ne_zero⟩

/-- The generators of `H` satisfy no other relation: the algebra maps from `H` to a commutative
algebra are given by a character of the weight lattice and free values of the `h_{j,-n}`. -/
theorem existsUnique_algHom {A : Type} [CommRing A] [Algebra ℂ A] (κ : Multiplicative (I → ℤ) →* A)
    (b : I × ℕ+ → A) : ∃! f : CartanHalf I →ₐ[ℂ] A,
      (∀ y, f (kTilde y) = κ (Multiplicative.ofAdd y)) ∧ ∀ j n, f (hNeg j n) = b (j, n) := by
  refine ⟨AddMonoidAlgebra.liftNCAlgHom (MvPolynomial.aeval b) κ fun _ _ => Commute.all _ _,
    ⟨fun y => ?_, fun j n => ?_⟩, fun g hg => ?_⟩
  · simp [kTilde]
  · simp [hNeg]
  · refine AddMonoidAlgebra.algHom_ext' (MonoidHom.ext fun y => ?_)
      (MvPolynomial.algHom_ext fun x => ?_)
    · simpa [kTilde] using hg.1 y.toAdd
    · simpa [hNeg] using hg.2 x.1 x.2

end Algebra

section Matrix

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- The entries of `B(v)` are the `[(α_i, α_j)]_v`, and `B(v)` is symmetric. -/
theorem symmetrizedQuantumCartanMatrix_apply (v : ℂˣ) (i j : I) :
    symmetrizedQuantumCartanMatrix C v i j = qInt v (C.form (Pi.single i 1) (C.simpleRoot j)) ∧
      symmetrizedQuantumCartanMatrix C v i j = symmetrizedQuantumCartanMatrix C v j i := by
  refine ⟨?_, congrArg (qInt v) (C.symm i j)⟩
  simp [symmetrizedQuantumCartanMatrix, CartanDatum.pairing, CartanDatum.form,
    CartanDatum.simpleRoot, Pi.single_apply]

/-- **`B(v) = D(v) C(v)`** for a simple Lie algebra, `D(v)` the diagonal matrix of the `[d_i]_v`. -/
theorem symmetrizedQuantumCartanMatrix_eq_mul (hC : C.IsSimple) (v : ℂˣ) :
    symmetrizedQuantumCartanMatrix C v =
      Matrix.diagonal (fun i => qInt v (C.d i)) * quantumCartanMatrix C v := by
  obtain ⟨hfin, hind, i₀, hi₀⟩ := hC
  exact symmetrizedQuantumCartanMatrix_eq hfin hind
    (Nat.dvd_one.1 (hi₀ ▸ Finset.gcd_dvd (Finset.mem_univ i₀))) v

/-- `B(v)` of type `B₂`. -/
theorem symmetrizedQuantumCartanMatrix_typeB2 (v : ℂˣ) :
    symmetrizedQuantumCartanMatrix CartanDatum.typeB2 v =
      !![(v : ℂ) + (v : ℂ)⁻¹, -((v : ℂ) + (v : ℂ)⁻¹); -((v : ℂ) + (v : ℂ)⁻¹),
        (v : ℂ) ^ 3 + v + (v : ℂ)⁻¹ + ((v : ℂ) ^ 3)⁻¹] := by
  have hA : CartanDatum.typeB2.cartan = !![2, -2; -1, 2] := by decide
  have hd : CartanDatum.typeB2.d 0 = 1 ∧ CartanDatum.typeB2.d 1 = 2 := ⟨rfl, rfl⟩
  have h4 : qInt v 4 = (v : ℂ) ^ 3 + v + (v : ℂ)⁻¹ + ((v : ℂ) ^ 3)⁻¹ := by
    rw [show (4 : ℤ) = 2 + 2 from rfl, qInt_add, qInt_two]
    have hv : (v : ℂ) ≠ 0 := v.ne_zero
    simp
    field_simp
    ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [symmetrizedQuantumCartanMatrix, CartanDatum.pairing, hA, hd.1, hd.2, qInt_two, qInt_neg,
      h4]

/-- `B(v)` of type `A₂`. -/
theorem symmetrizedQuantumCartanMatrix_typeA2 (v : ℂˣ) :
    symmetrizedQuantumCartanMatrix (CartanDatum.typeA 2) v =
      !![(v : ℂ) + (v : ℂ)⁻¹, -1; -1, (v : ℂ) + (v : ℂ)⁻¹] := by
  have hA : (CartanDatum.typeA 2).cartan = !![2, -1; -1, 2] := by decide
  have hd : ∀ i, (CartanDatum.typeA 2).d i = 1 := fun _ => rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [symmetrizedQuantumCartanMatrix, CartanDatum.pairing, hA, hd, qInt_two, qInt_neg]

end Matrix

section Diagonal

variable {I ι : Type} [Fintype I] [DecidableEq I] [Fintype ι] [DecidableEq ι] {C : CartanDatum I}
  {q : ℂˣ}

/-- **The trace over a basis of common eigenvectors.**  If `V` has a basis of weight vectors on
which the `h_{i,n}` of the source have the eigenvalues `c i n`, the q-character is the sum over the
basis. -/
theorem coeff_traceCharacter_of_basis (hq : ¬ IsOfFinOrder q) (V : TypeOneModule C q)
    (b : Basis ι ℂ V) {wt : ι → I → ℤ} (hb : ∀ p, b p ∈ weightSpace C q V (wt p))
    {c : I → ℕ+ → ι → ℂ} (hc : ∀ i n p, hAction C q V i n (b p) = c i n p • b p) (n : ℕ) :
    PowerSeries.coeff n (traceCharacter C q V) =
      ∑ p, ((q ^ C.form C.twoRho (wt p) : ℂˣ) : ℂ) • (kTilde (-wt p) *
        expCoeff (fun m => -((q : ℂ) - (q⁻¹ : ℂˣ)) • ∑ i, ∑ j,
          ((m.toPNat' : ℂ) / qInt q m.toPNat' *
            (symmetrizedQuantumCartanMatrix C (q ^ (m.toPNat' : ℕ)))⁻¹ i j * c i m.toPNat' p) •
            hNeg j m.toPNat') n) := by
  have hw : ∀ f : (I → ℤ) → CartanHalf I, weightOperator C q V f =
      diagonalOperator (CartanHalf I) b (∑ p, Pi.single p 1 ⊗ₜ f (wt p)) := fun f =>
    finsum_projection_eq_diagonalOperator b hq V.typeOne hb f
  have hx : ∀ m : ℕ+, exponent C q V m = diagonalOperator (CartanHalf I) b
      (-((q : ℂ) - (q⁻¹ : ℂˣ)) • ∑ i, ∑ j, ((m : ℂ) / qInt q m *
        (symmetrizedQuantumCartanMatrix C (q ^ (m : ℕ)))⁻¹ i j) • (c i m ⊗ₜ[ℂ] hNeg j m)) := by
    intro m
    simp only [exponent, map_smul, map_sum]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    rw [eq_diagonalEnd b (hc i m)]
    rfl
  rw [traceCharacter, PowerSeries.coeff_mk]
  simp only [hw, hx]
  refine (trace_diagonalOperator_expCoeff b _ _ _ n).trans (Finset.sum_congr rfl fun p _ => ?_)
  rw [diagonalEntry_sum_single p fun r => ((q ^ C.form C.twoRho (wt r) : ℂˣ) : ℂ) • 1,
    diagonalEntry_sum_single p fun r => kTilde (-wt r), smul_mul_assoc, one_mul, smul_mul_assoc,
    mul_comm]
  simp only [map_smul, map_sum, diagonalEntry_tmul, smul_smul]

end Diagonal

section General

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- **The constant term of the q-character is the ordinary character**: the sum of the
`q^{(2ρ,λ)} k̃_{-λ}`, counted with the dimensions of the weight spaces. -/
theorem coeff_zero_traceCharacter (hq : ¬ IsOfFinOrder q) (V : TypeOneModule C q) :
    PowerSeries.coeff 0 (traceCharacter C q V) = ∑ᶠ y, finrank ℂ (weightSpace C q V y) •
      (((q ^ C.form C.twoRho y : ℂˣ) : ℂ) • kTilde (-y)) := by
  have hind : iSupIndep (weightSpace C q V) :=
    iSupIndep_weightSpace fun i h => hq (h.of_pow (C.d_pos i).ne')
  have hfin : {z | weightSpace C q V z ≠ ⊥}.Finite := WellFoundedGT.finite_ne_bot_of_iSupIndep hind
  have hz : ∀ (g : (I → ℤ) → CartanHalf I) z, z ∉ hfin.toFinset →
      ((weightSpace C q V z).subtype ∘ₗ componentProjection (weightSpace C q V) z : End ℂ V)
        ⊗ₜ[ℂ] g z = 0 := fun g z hz => by
    have h0 : weightSpace C q V z = ⊥ := by simpa using hz
    have h1 : ((weightSpace C q V z).subtype ∘ₗ componentProjection (weightSpace C q V) z :
        End ℂ V) = 0 := LinearMap.ext fun v =>
      (Submodule.eq_bot_iff _).1 h0 _ (componentProjection (weightSpace C q V) z v).2
    rw [h1, zero_tmul]
  have htr : ∀ z, LinearMap.trace ℂ V ((weightSpace C q V z).subtype ∘ₗ
      componentProjection (weightSpace C q V) z) = finrank ℂ (weightSpace C q V z) := fun z => by
    rw [LinearMap.trace_comp_comm', ← LinearMap.trace_one ℂ (weightSpace C q V z)]
    exact congrArg _ (LinearMap.ext fun v => Subtype.ext
      (GarsideBaxter.Transfer.componentProjection_apply_of_mem hind V.typeOne.2 v.2))
  rw [traceCharacter, PowerSeries.coeff_mk, expCoeff_zero, mul_one]
  have hg : weightOperator C q V (fun y => kTilde (-y)) = ∑ z ∈ hfin.toFinset,
      ((weightSpace C q V z).subtype ∘ₗ componentProjection (weightSpace C q V) z : End ℂ V)
        ⊗ₜ[ℂ] kTilde (-z) :=
    finsum_eq_sum_of_support_subset _ fun z h => by_contra fun h' =>
      h (hz (fun z => kTilde (-z)) z h')
  rw [hg, Finset.mul_sum, map_sum, finsum_eq_sum_of_support_subset (s := hfin.toFinset) _
    fun z h => by_contra fun h' => h (by
      have h0 : weightSpace C q V z = ⊥ := by simpa using h'
      rw [h0, finrank_bot, zero_smul])]
  refine Finset.sum_congr rfl fun z _ => ?_
  refine (congrArg (partialTrace C q V) (weightSum_mul hq V.typeOne
    (fun y => ((q ^ C.form C.twoRho y : ℂˣ) : ℂ) • (1 : CartanHalf I)) (y := z) ?_ _)).trans ?_
  · rintro _ ⟨v, rfl⟩
    exact (componentProjection (weightSpace C q V) z v).2
  · rw [partialTrace, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_coe,
      TensorProduct.lid_tmul, htr, smul_mul_assoc, one_mul, Nat.cast_smul_eq_nsmul]

/-- The q-character by transfer matrices is a homomorphic image of the one that counts ℓ-weights. -/
theorem exists_ringHom (hC : C.IsSimple) (hq : ¬ IsOfFinOrder q) :
    ∃ Φ : QCharacterRing I →+* PowerSeries (CartanHalf I),
      ∀ V : TypeOneModule C q, traceCharacter C q V = Φ (qCharacter C q V) := by
  obtain ⟨hfin, hind, i₀, hi₀⟩ := hC
  have hgcd : Finset.univ.gcd C.d = 1 :=
    Nat.dvd_one.1 (hi₀ ▸ Finset.gcd_dvd (Finset.mem_univ i₀))
  exact ⟨(AddMonoidAlgebra.lift ℤ _ _ (yMonomial C q)).toRingHom,
    traceCharacter_eq_lift hfin hind hgcd hq⟩

/-- The series `S` is the part over `H` of the transfer matrix `t_V(z)` of the universal R-matrix
with the twist `q^{2ρ}`: on highest vectors `w`, which the other parts of `t_V(z)` kill, its
coefficients act as those of `S`.  The `w` are taken in tensor products `W` of simple modules, and
`χ` is the action of `H` on `w`. -/
def IsCartanPart {h : ℂ} (hh : Complex.exp h = q) (V : TypeOneModule C q)
    (S : PowerSeries (CartanHalf I)) : Prop :=
  ∀ W : TypeOneModule C q, IsTensorOfSimples C q W → ∀ ω top, IsHighestMonomial C q W ω top →
    ∀ w ∈ weightSpace C q W ω, ∀ χ : CartanHalf I →ₐ[ℂ] ℂ,
      (∀ y, χ (kTilde y) = Complex.exp (h * (weightPairing C y ω : ℂ))) →
      (∀ j (n : ℕ+), (qInt q (C.d j) • QuantumAffine.h C q j ⟨-(n : ℤ), by simp⟩) • w =
        χ (hNeg j n) • w) →
      ∀ m, (transferMatrix C q hh (Borel.restrict C q V)
        (fun i => q ^ C.form C.twoRho (Pi.single i 1)) m).1 W w = χ (PowerSeries.coeff m S) • w

/-- **The source's definition:** the q-character of `V` is the part over `H` of the transfer matrix
of the universal R-matrix. -/
theorem isCartanPart_iff (hC : C.IsSimple) (hq : ¬ IsOfFinOrder q) {h : ℂ} (hh : Complex.exp h = q)
    (V : TypeOneModule C q) (S : PowerSeries (CartanHalf I)) :
    IsCartanPart hh V S ↔ S = traceCharacter C q V := by
  obtain ⟨hfin, hind, i₀, hi₀⟩ := id hC
  have hgcd : Finset.univ.gcd C.d = 1 :=
    Nat.dvd_one.1 (hi₀ ▸ Finset.gcd_dvd (Finset.mem_univ i₀))
  constructor
  · refine fun hS => PowerSeries.ext fun m => sub_eq_zero.1 (eq_zero_of_forall_highest hfin hind hq
      hgcd hh fun W hW ω top htop w hw hw0 χ hκ hχ => ?_)
    rw [map_sub, sub_eq_zero]
    exact smul_left_injective ℂ hw0 ((hS W hW ω top htop w hw χ hκ hχ m).symm.trans
      (transferMatrix_highest hq hW htop hw hχ hC hh hκ V m))
  · rintro rfl W hW ω top htop w hw χ hκ hχ m
    exact transferMatrix_highest hq hW htop hw hχ hC hh hκ V m

/-- **The q-character of a tensor product** is the product of the q-characters. -/
theorem traceCharacter_of_isTensorProduct (hC : C.IsSimple) (hq : ¬ IsOfFinOrder q)
    {V W T : TypeOneModule C q} (h : IsTensorProduct C q V W T) :
    traceCharacter C q T = traceCharacter C q V * traceCharacter C q W := by
  obtain ⟨Φ, hΦ⟩ := exists_ringHom hC hq
  rw [hΦ, hΦ, hΦ, ← map_mul, qCharacter_of_isTensorProduct hC.1 hC.2.1 hq V W T h]

/-- **The q-character is additive** in short exact sequences. -/
theorem traceCharacter_of_exact (hC : C.IsSimple) (hq : ¬ IsOfFinOrder q)
    {N M P : TypeOneModule C q} (f : N →ₗ[QuantumAffine C q] M) (g : M →ₗ[QuantumAffine C q] P)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hex : Function.Exact f g) :
    traceCharacter C q M = traceCharacter C q N + traceCharacter C q P := by
  obtain ⟨Φ, hΦ⟩ := exists_ringHom hC hq
  rw [hΦ, hΦ, hΦ, ← map_add, qCharacter_add_of_exact hq f g hf hg hex]

variable (C)

/-- **The trivial module** has the q-character `1`. -/
theorem traceCharacter_unitModule (hq : ¬ IsOfFinOrder q) :
    traceCharacter C q (QuantumAffineExampleModules.unitModule C q) = 1 := by
  let e : ℂ ≃ₗ[ℂ] QuantumAffineExampleModules.unitModule C q := RepModule.of _
  have hk : ∀ (x : QuantumAffine C q) (z : ℂ), x • e z =
      e (QuantumAffineExampleModules.signHom C q (fun _ => 1) x * z) := fun _ _ => rfl
  have h := coeff_traceCharacter_of_basis hq (QuantumAffineExampleModules.unitModule C q)
    ((Basis.singleton Unit ℂ).map e) (wt := fun _ => 0) (c := 0) (fun _ i => ?_) (fun i n _ => ?_)
  · ext1 n
    rw [h n]
    have h1 : PowerSeries.mk (expCoeff fun _ => (0 : CartanHalf I)) = 1 := map_one expHom
    have h2 : kTilde (0 : I → ℤ) = 1 := rfl
    simp [CartanDatum.form, ← h1, h2]
  · rw [Basis.map_apply, Basis.singleton_apply, hk,
      (QuantumAffineExampleModules.signHom_values C q _ 1 i 0).2]
    simp
  · rw [Basis.map_apply, Basis.singleton_apply]
    change qInt q (C.d i) • (h C q i _ • e 1) = _
    rw [hk]
    simp [QuantumAffineExampleModules.signHom, h, freeH, QuantumAffineExampleModules.signGen]

end General

section RankOne

open GarsideBaxter.Baxter

variable {q : ℂˣ} (C : CartanDatum (Fin 1)) (hq : ¬ IsOfFinOrder q) (a : ℂˣ)

include hq in
/-- `[d]_q [n]_{q^d} = [d]_{q^n} [n]_q`. -/
theorem qInt_mul_qInt_pow (d n : ℕ) :
    qInt q d * qInt (q ^ d) n = qInt (q ^ n) d * qInt q n := by
  have h1 : (q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ) ≠ 0 := by
    simpa using _root_.QuantumAffine.sub_inv_ne_zero_of_not_isOfFinOrder hq
  refine mul_left_cancel₀ h1 ?_
  have ha := sub_inv_mul_qInt (q ^ d) (n : ℤ)
  have hb := sub_inv_mul_qInt (q ^ n) (d : ℤ)
  have hc := sub_inv_mul_qInt q (d : ℤ)
  have hd := sub_inv_mul_qInt q (n : ℤ)
  simp only [zpow_neg, zpow_natCast, ← pow_mul, mul_comm d n] at ha hb hc hd ⊢
  rw [← mul_assoc, hc, ha, ← hb, ← hd]
  ring

include hq in
/-- The coefficient of `h_{-n}` in the exponent. -/
theorem rankOne_coeff {n : ℕ} (hn : n ≠ 0) (c : ℂ) :
    (n : ℂ) / qInt q n * (symmetrizedQuantumCartanMatrix C (q ^ n))⁻¹ 0 0 *
        (qInt q (C.d 0) * ((n : ℂ)⁻¹ * qInt (qPow C q 0) n * c)) =
      c / ((qPow C q 0 : ℂ) ^ n + ((qPow C q 0 : ℂ) ^ n)⁻¹) := by
  have h0 : (symmetrizedQuantumCartanMatrix C (q ^ n))⁻¹ 0 0 =
      (qInt (q ^ n) (C.d 0) * ((qPow C q 0 : ℂ) ^ n + ((qPow C q 0 : ℂ) ^ n)⁻¹))⁻¹ := by
    rw [Matrix.inv_subsingleton, Matrix.diagonal_apply_eq, Ring.inverse_eq_inv',
      symmetrizedQuantumCartanMatrix, Matrix.of_apply, CartanDatum.pairing, C.cartan_diag, mul_two,
      qInt_add]
    simp [qPow, pow_right_comm, mul_add]
    ring
  have h1 := qInt_mul_qInt_pow hq (C.d 0) n
  have h2 : qInt q (n : ℤ) ≠ 0 := _root_.QuantumAffine.qInt_ne_zero hq (Nat.cast_ne_zero.2 hn)
  have h3 : qInt (q ^ n) (C.d 0 : ℤ) ≠ 0 := _root_.QuantumAffine.qInt_ne_zero
    (fun h => hq (h.of_pow hn)) (Nat.cast_ne_zero.2 (C.d_pos 0).ne')
  have h4 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [h0, mul_inv, div_eq_mul_inv c]
  field_simp
  rw [qPow, h1]
  ring

/-- **The evaluation module in rank one**, `v = q ^ d`: the sum over the two coordinate vectors. -/
theorem coeff_traceCharacter_evalModule (n : ℕ) :
    PowerSeries.coeff n (traceCharacter C q (evalModule C hq a)) =
      (qPow C q 0 : ℂ) • (kTilde (fun _ => -1) * expCoeff (fun m => (-((q : ℂ) - (q : ℂ)⁻¹) *
        ((a : ℂ) / qPow C q 0) ^ m / ((qPow C q 0 : ℂ) ^ m + ((qPow C q 0 : ℂ) ^ m)⁻¹)) •
          hNeg 0 m.toPNat') n) +
      (qPow C q 0 : ℂ)⁻¹ • (kTilde (fun _ => 1) * expCoeff (fun m => (((q : ℂ) - (q : ℂ)⁻¹) *
        ((a : ℂ) * qPow C q 0) ^ m / ((qPow C q 0 : ℂ) ^ m + ((qPow C q 0 : ℂ) ^ m)⁻¹)) •
          hNeg 0 m.toPNat') n) := by
  have h := trace_evalModule C hq a
    (fun y => ((q ^ C.form C.twoRho y : ℂˣ) : ℂ) • (1 : CartanHalf (Fin 1))) (fun y => kTilde (-y))
    (y := fun m => exponent C q _ m.toPNat') (x := fun m => (-((q : ℂ) - (q : ℂ)⁻¹) *
      ((m : ℂ) / qInt q m * (symmetrizedQuantumCartanMatrix C (q ^ m))⁻¹ 0 0) * qInt q (C.d 0)) •
        hNeg 0 m.toPNat') (n := n) (fun m _ hm => ?_)
  · refine (PowerSeries.coeff_mk _ _).trans (h.trans (congrArg₂ (· + ·) ?_ ?_))
    all_goals
      rw [form_twoRho_fin_one, smul_mul_assoc, one_mul, smul_mul_assoc, mul_comm (expCoeff _ n)]
      refine congrArg₂ (· • ·) (by simp [qPow]) (congrArg₂ (· * ·) ?_
        (expCoeff_congr (fun m hm => ?_) n))
    · rfl
    · rw [smul_smul, div_pow]
      refine congrArg (· • _) ?_
      have := rankOne_coeff C hq hm ((a : ℂ) ^ m * ((qPow C q 0 : ℂ) ^ m)⁻¹)
      rw [mul_div_assoc, div_eq_mul_inv ((a : ℂ) ^ m), ← this, evalValue, if_pos rfl]
      ring
    · exact congrArg kTilde (funext fun _ => neg_neg (1 : ℤ))
    · rw [smul_smul, mul_pow]
      refine congrArg (· • _) ?_
      have := rankOne_coeff C hq hm ((a : ℂ) ^ m * (qPow C q 0 : ℂ) ^ m)
      rw [mul_div_assoc, ← this, evalValue, if_neg one_ne_zero]
      ring
  · have hm' : (m.toPNat' : ℕ) = m := by
      rw [Nat.toPNat'_coe, if_pos (Nat.pos_of_ne_zero (Nat.cast_ne_zero.1 hm))]
    have h1 : hAction C q (evalModule C hq a) 0 m.toPNat' = qInt q (C.d 0) •
        Algebra.lsmul ℂ ℂ (evalModule C hq a) (h C q 0 ⟨m, hm⟩) := by
      simp only [hAction, hm']
    rw [exponent, Fin.sum_univ_one, Fin.sum_univ_one, h1, hm', smul_smul, Units.val_inv_eq_inv_val,
      ← smul_tmul', smul_smul, tmul_smul]

/-- The constant term of the q-character of the evaluation module. -/
theorem coeff_zero_traceCharacter_evalModule :
    PowerSeries.coeff 0 (traceCharacter C q (evalModule C hq a)) =
      (qPow C q 0 : ℂ) • kTilde (fun _ => -1) + (qPow C q 0 : ℂ)⁻¹ • kTilde fun _ => 1 := by
  rw [coeff_traceCharacter_evalModule, expCoeff_zero, expCoeff_zero, mul_one, mul_one]

/-- The coefficient of `z` in the q-character of the evaluation module. -/
theorem coeff_one_traceCharacter_evalModule :
    ((qPow C q 0 : ℂ) + (qPow C q 0 : ℂ)⁻¹) •
        PowerSeries.coeff 1 (traceCharacter C q (evalModule C hq a)) =
      (((q : ℂ) - (q : ℂ)⁻¹) * a) • ((kTilde (fun _ => 1) - kTilde fun _ => -1) * hNeg 0 1) := by
  have h0 : (qPow C q 0 : ℂ) + (qPow C q 0 : ℂ)⁻¹ ≠ 0 := fun h0 => by
    refine hq (isOfFinOrder_iff_pow_eq_one.2 ⟨C.d 0 * 4, by have := C.d_pos 0; omega, ?_⟩)
    have hq0 : (qPow C q 0 : ℂ) ≠ 0 := Units.ne_zero _
    field_simp at h0
    rw [pow_mul]
    refine Units.ext ?_
    change ((qPow C q 0 : ℂˣ) : ℂ) ^ 4 = 1
    linear_combination ((qPow C q 0 : ℂ) ^ 2 - 1) * h0
  have h1 : (Nat.toPNat' 1) = 1 := rfl
  have hq0 : (qPow C q 0 : ℂ) ≠ 0 := Units.ne_zero _
  rw [coeff_traceCharacter_evalModule, expCoeff_one, expCoeff_one, h1, pow_one, pow_one, pow_one]
  generalize (qPow C q 0 : ℂ) + (qPow C q 0 : ℂ)⁻¹ = D at h0 ⊢
  simp only [sub_mul, mul_smul_comm]
  match_scalars <;> field_simp

/-- **The variables in rank one.** -/
theorem coeff_yVariable_rankOne (n : ℕ) :
    PowerSeries.coeff n (yVariable C q 0 a) =
      (qPow C q 0 : ℂ) • (kTilde (fun _ => -1) * expCoeff (fun m => (-((q : ℂ) - (q : ℂ)⁻¹) *
        (a : ℂ) ^ m / ((qPow C q 0 : ℂ) ^ m + ((qPow C q 0 : ℂ) ^ m)⁻¹)) •
          hNeg 0 m.toPNat') n) := by
  rw [yVariable, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, form_twoRho_fin_one, smul_mul_assoc]
  refine congrArg₂ (· • ·) (by simp [qPow]) (congrArg₂ (· * ·)
    (congrArg kTilde (funext fun i => ?_)) (expCoeff_congr (fun m hm => ?_) n))
  · obtain rfl := Fin.eq_zero i
    simp
  have hm' : (m.toPNat' : ℕ) = m := by rw [Nat.toPNat'_coe, if_pos (Nat.pos_of_ne_zero hm)]
  rw [hTilde, Fin.sum_univ_one, smul_smul, hm', Matrix.inv_subsingleton, Matrix.diagonal_apply_eq,
    Ring.inverse_eq_inv']
  simp [quantumCartanMatrix, qInt_two, qPow, pow_right_comm, div_eq_mul_inv]

/-- **The q-character of the evaluation module is `Y_{a/v} + Y_{av}⁻¹`.** -/
theorem traceCharacter_evalModule_sub_mul :
    (traceCharacter C q (evalModule C hq a) - yVariable C q 0 (a / qPow C q 0)) *
      yVariable C q 0 (a * qPow C q 0) = 1 := by
  set x : ℕ → CartanHalf (Fin 1) := fun m => (((q : ℂ) - (q : ℂ)⁻¹) *
    ((a : ℂ) * qPow C q 0) ^ m / ((qPow C q 0 : ℂ) ^ m + ((qPow C q 0 : ℂ) ^ m)⁻¹)) •
      hNeg 0 m.toPNat' with hx
  have h1 : traceCharacter C q (evalModule C hq a) - yVariable C q 0 (a / qPow C q 0) =
      PowerSeries.C ((qPow C q 0 : ℂ)⁻¹ • kTilde fun _ => 1) * expHom (.ofAdd x) := by
    ext1 n
    rw [map_sub, coeff_traceCharacter_evalModule, coeff_yVariable_rankOne, Units.val_div_eq_div_val,
      add_sub_cancel_left, PowerSeries.coeff_C_mul, smul_mul_assoc]
    exact congrArg _ (congrArg _ (PowerSeries.coeff_mk _ _).symm)
  have h2 : yVariable C q 0 (a * qPow C q 0) =
      PowerSeries.C ((qPow C q 0 : ℂ) • kTilde fun _ => -1) * expHom (.ofAdd (-x)) := by
    ext1 n
    rw [coeff_yVariable_rankOne, PowerSeries.coeff_C_mul, smul_mul_assoc]
    refine congrArg _ (congrArg _ (.trans ?_ (PowerSeries.coeff_mk n (expCoeff (-x))).symm))
    refine congrArg (expCoeff · n) (funext fun m => ?_)
    rw [Pi.neg_apply, hx, ← neg_smul, neg_mul, neg_div, Units.val_mul]
  rw [h1, h2, mul_mul_mul_comm, ← map_mul, ← map_mul, ← ofAdd_add, add_neg_cancel, ofAdd_zero,
    map_one, mul_one, smul_mul_smul_comm, inv_mul_cancel₀ (Units.ne_zero _), one_smul, kTilde,
    kTilde, AddMonoidAlgebra.single_mul_single, one_mul]
  exact (congrArg (fun y => PowerSeries.C (AddMonoidAlgebra.single y 1))
    (funext fun _ => add_neg_cancel (1 : ℤ))).trans (map_one PowerSeries.C)

end RankOne

section SlThree

open QuantumAffineExampleModules

variable {q : ℂˣ} (a : ℂˣ) (hv : (q : ℂ) - (q⁻¹ : ℂˣ) ≠ 0)

/-- The identification of the vector module with `ℂ³`. -/
def vectorCoord : (Fin 3 → ℂ) ≃ₗ[ℂ] vectorThree a hv :=
  RepModule.of (slThreeEnd a hv)

theorem smul_vectorCoord (z : QuantumAffine (CartanDatum.typeA 2) q) (w : Fin 3 → ℂ) :
    z • vectorCoord a hv w = vectorCoord a hv ((slThreeRep a hv z).mulVec w) :=
  rfl

/-- The basis of the vector module. -/
def vectorBasis : Basis (Fin 3) ℂ (vectorThree a hv) :=
  (Pi.basisFun ℂ (Fin 3)).map (vectorCoord a hv)

theorem vectorBasis_apply (p : Fin 3) :
    vectorBasis a hv p = vectorCoord a hv (Pi.single p 1) := by
  rw [vectorBasis, Basis.map_apply, Pi.basisFun_apply]

/-- The eigenvalues of the `h_{i,n}` on the vector module. -/
theorem hAction_vectorBasis (i : Fin 2) (n : ℕ+) (p : Fin 3) :
    hAction (CartanDatum.typeA 2) q (vectorThree a hv) i n (vectorBasis a hv p) =
      ((n : ℂ)⁻¹ * qInt q n * ((a : ℂ) * (q : ℂ) ^ (i : ℕ)) ^ (n : ℕ) *
        ((slThreeWeight i p : ℂ) * ((q ^ (-(slThreeWeight i p * (n : ℤ))) : ℂˣ) : ℂ))) •
        vectorBasis a hv p := by
  rw [vectorBasis_apply]
  change qInt q (1 : ℕ) • (h (CartanDatum.typeA 2) q i _ • vectorCoord a hv (Pi.single p 1)) = _
  rw [smul_vectorCoord, ← map_smul, ← map_smul]
  congr 1
  funext j
  rcases eq_or_ne j p with rfl | hj
  · simp [slThreeRep, h, freeH, slThreeGen]
  · simp [slThreeRep, h, freeH, slThreeGen, hj]

theorem vectorBasis_mem_weightSpace (p : Fin 3) : vectorBasis a hv p ∈
    weightSpace (CartanDatum.typeA 2) q (vectorThree a hv) fun i => slThreeWeight i p := fun i => by
  rw [vectorBasis_apply]
  exact slThree_k_single a hv i p 1

theorem form_twoRho_typeA2 (y : Fin 2 → ℤ) :
    (CartanDatum.typeA 2).form (CartanDatum.typeA 2).twoRho y = 2 * (y 0 + y 1) := by
  have h := CartanDatum.typeA2_isFiniteType_and_isIndecomposable.1.toWeight_twoRho_apply
  have hA : (CartanDatum.typeA 2).cartan = !![2, -1; -1, 2] := by decide
  have h0 := h 0
  have h1 := h 1
  simp [CartanDatum.toWeight, CartanDatum.simpleRoot, hA, Fin.sum_univ_two] at h0 h1
  have e0 : (CartanDatum.typeA 2).twoRho 0 = 2 := by omega
  have e1 : (CartanDatum.typeA 2).twoRho 1 = 2 := by omega
  have hd : ∀ i, (CartanDatum.typeA 2).d i = 1 := fun _ => rfl
  simp [CartanDatum.form, Fin.sum_univ_two, e0, e1, hd]
  ring

/-- **The vector module of `sl(3)`**: the constant term of the q-character is the character. -/
theorem coeff_zero_traceCharacter_vectorThree (hq : ¬ IsOfFinOrder q) :
    PowerSeries.coeff 0 (traceCharacter (CartanDatum.typeA 2) q (vectorThree a hv)) =
      (q : ℂ) ^ 2 • kTilde ![-1, 0] + kTilde ![1, -1] + ((q : ℂ) ^ 2)⁻¹ • kTilde ![0, 1] := by
  rw [coeff_traceCharacter_of_basis hq _ (vectorBasis a hv) (vectorBasis_mem_weightSpace a hv)
    (hAction_vectorBasis a hv), Fin.sum_univ_three]
  rw [show (fun i => slThreeWeight i 0) = ![1, 0] by decide,
    show (fun i => slThreeWeight i 1) = ![-1, 1] by decide,
    show (fun i => slThreeWeight i 2) = ![0, -1] by decide]
  simp [expCoeff_zero, form_twoRho_typeA2, zpow_neg]

/-- The coefficient of `z` in the q-character of the vector module of `sl(3)`. -/
theorem coeff_one_traceCharacter_vectorThree (hq : ¬ IsOfFinOrder q) :
    ((q : ℂ) ^ 2 + 1 + ((q : ℂ) ^ 2)⁻¹) •
        PowerSeries.coeff 1 (traceCharacter (CartanDatum.typeA 2) q (vectorThree a hv)) =
      -(((q : ℂ) - (q : ℂ)⁻¹) * a) •
        ((q : ℂ) • (kTilde ![-1, 0] * (((q : ℂ) + (q : ℂ)⁻¹) • hNeg 0 1 + hNeg 1 1)) +
          kTilde ![1, -1] * ((q : ℂ)⁻¹ • hNeg 1 1 - (q : ℂ) ^ 2 • hNeg 0 1) -
          kTilde ![0, 1] * (hNeg 0 1 + ((q : ℂ) + (q : ℂ)⁻¹) • hNeg 1 1)) := by
  have hq0 : (q : ℂ) ≠ 0 := q.ne_zero
  have hdet : (q : ℂ) ^ 2 + 1 + ((q : ℂ) ^ 2)⁻¹ ≠ 0 := fun h0 => by
    refine hq (isOfFinOrder_iff_pow_eq_one.2 ⟨6, by norm_num, Units.ext ?_⟩)
    field_simp at h0
    push_cast
    linear_combination ((q : ℂ) ^ 2 - 1) * h0
  have hB : (symmetrizedQuantumCartanMatrix (CartanDatum.typeA 2) q)⁻¹ =
      ((q : ℂ) ^ 2 + 1 + ((q : ℂ) ^ 2)⁻¹)⁻¹ •
        !![(q : ℂ) + (q : ℂ)⁻¹, 1; 1, (q : ℂ) + (q : ℂ)⁻¹] := by
    rw [symmetrizedQuantumCartanMatrix_typeA2, Matrix.inv_def, Matrix.det_fin_two_of,
      Matrix.adjugate_fin_two_of, Ring.inverse_eq_inv']
    congr 1
    · field_simp
      ring
    · simp
  rw [coeff_traceCharacter_of_basis hq _ (vectorBasis a hv) (vectorBasis_mem_weightSpace a hv)
    (hAction_vectorBasis a hv), Fin.sum_univ_three]
  rw [show (fun i => slThreeWeight i 0) = ![1, 0] by decide,
    show (fun i => slThreeWeight i 1) = ![-1, 1] by decide,
    show (fun i => slThreeWeight i 2) = ![0, -1] by decide]
  simp only [expCoeff_one, form_twoRho_typeA2, Fin.sum_univ_two]
  have h1 : (Nat.toPNat' 1) = 1 := rfl
  simp [h1, hB, slThreeWeight, zpow_neg]
  generalize (q : ℂ) ^ 2 + 1 + ((q : ℂ) ^ 2)⁻¹ = D at hdet ⊢
  simp only [← neg_smul, mul_add, mul_sub, mul_smul_comm]
  match_scalars <;> field_simp <;> ring

end SlThree

section Variables

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

omit [Fintype I] [DecidableEq I] in
/-- Rescaling the variable of an exponential series. -/
theorem rescale_expCoeff (b : ℂ) (e : ℕ → CartanHalf I) :
    PowerSeries.rescale (algebraMap ℂ (CartanHalf I) b) (PowerSeries.mk (expCoeff e)) =
      PowerSeries.mk (expCoeff fun n => b ^ n • e n) := by
  ext1 n
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_mk, PowerSeries.coeff_mk, expCoeff_pow_smul,
    ← map_pow, Algebra.smul_def]

/-- `Y_{i,a}(bz) = Y_{i,ab}(z)`. -/
theorem rescale_yVariable (i : I) (a b : ℂˣ) :
    PowerSeries.rescale (algebraMap ℂ (CartanHalf I) b) (yVariable C q i a) =
      yVariable C q i (a * b) := by
  rw [yVariable, yVariable, map_mul, rescale_expCoeff]
  refine congrArg₂ (· * ·) ?_ (congrArg _ (congrArg _ (funext fun n => ?_)))
  · ext1 n
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
    split_ifs with hn <;> simp [hn]
  · rw [smul_smul, Units.val_mul, mul_pow]
    ring_nf

/-- The monomial `A_{i,a}` over `H`. -/
theorem yMonomial_aExponent (hC : C.IsSimple) (hq : ¬ IsOfFinOrder q) (i : I) (a : ℂˣ) :
    yMonomial C q (.ofAdd (aExponent C q i a)) =
      PowerSeries.C (((q : ℂ) ^ (2 * C.d i)) • kTilde (-C.simpleRoot i)) *
        PowerSeries.mk (expCoeff fun n =>
          (-((q : ℂ) - (q : ℂ)⁻¹) * (a : ℂ) ^ n) • hNeg i n.toPNat') := by
  obtain ⟨hfin, hind, i₀, hi₀⟩ := hC
  have hgcd : Finset.univ.gcd C.d = 1 :=
    Nat.dvd_one.1 (hi₀ ▸ Finset.gcd_dvd (Finset.mem_univ i₀))
  have hd : ∀ i j, C.cartan i j < -1 → C.d i = 1 := fun _ _ =>
    GarsideBaxter.Transfer.d_eq_one_of_cartan_lt_neg_one hfin hind hgcd
  change PowerSeries.C (weightHom C q
      (.ofAdd (_root_.QuantumAffine.monomialWeight (aExponent C q i a)))) *
    PowerSeries.mk (expCoeff (monomialExponent C q (fun j n => hNeg j n.toPNat')
      (aExponent C q i a))) = _
  rw [QuantumGroup.QuantumAffine.monomialWeight_aExponent]
  refine congrArg₂ (· * ·) (congrArg _ ?_) (congrArg _ (funext fun n =>
    expCoeff_congr (fun m hm => ?_) n))
  · change ((q ^ C.form C.twoRho (C.simpleRoot i) : ℂˣ) : ℂ) • kTilde (-C.simpleRoot i) = _
    rw [hfin.form_twoRho_simpleRoot]
    norm_cast
  · have h1 : monomialExponent C q (fun j n => hNeg j n.toPNat') (aExponent C q i a) m =
        -((q : ℂ) - (q : ℂ)⁻¹) • ∑ j, ((aExponent C q i a).sum fun x e =>
          (e : ℂ) * (((x.2 ^ (m : ℤ) : ℂˣ) : ℂ) * (quantumCartanMatrix C (q ^ m))⁻¹ j x.1)) •
            hNeg j m.toPNat' := by
      generalize aExponent C q i a = u
      induction u using Finsupp.induction_linear with
      | zero => simp
      | add u u' hu hu' =>
        rw [map_add, Pi.add_apply, hu, hu', ← smul_add, ← Finset.sum_add_distrib]
        refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
        rw [← add_smul, Finsupp.sum_add_index' (by simp) (by simp [add_mul])]
      | single x e =>
        simp only [monomialExponent, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply,
          Pi.smul_apply]
        rw [← Int.cast_smul_eq_zsmul ℂ, smul_smul, Finset.smul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_smul, smul_smul, Finsupp.sum_single_index (by simp)]
        refine congrArg (· • _) ?_
        push_cast
        simp only [zpow_natCast]
        ring
    have h2 : ∀ j, ((aExponent C q i a).sum fun x e =>
        (e : ℂ) * (((x.2 ^ (m : ℤ) : ℂˣ) : ℂ) * (quantumCartanMatrix C (q ^ m))⁻¹ j x.1)) =
          (a : ℂ) ^ m * if j = i then 1 else 0 := fun j => by
      have h := GarsideBaxter.Transfer.aExponent_sum (C := C) (q := q) i a m
        fun k => (quantumCartanMatrix C (q ^ m))⁻¹ j k
      simp only [Algebra.algebraMap_self, RingHom.id_apply, zpow_natCast,
        GarsideBaxter.Transfer.qInt_pow_d_cartan hd] at h
      simp only [zpow_natCast]
      rw [h, Units.val_pow_eq_pow_val, ← Matrix.one_apply, ← Matrix.nonsing_inv_mul _
        (GarsideBaxter.Transfer.isUnit_det_quantumCartanMatrix hfin hind hgcd hq hm),
        Matrix.mul_apply]
      exact congrArg _ (Finset.sum_congr rfl fun k _ => mul_comm _ _)
    rw [h1]
    simp only [h2]
    simp [smul_smul]

/-- **The series `A_{i,a}`.**  The product `Y_{i,aq_i} Y_{i,aq_i⁻¹}` is the series
`q_i² k_i⁻¹ exp (-(q - q⁻¹) ∑ h_{i,-n} z^n a^n)` times a string of variables at each neighbour of
`i`. -/
theorem yVariable_mul_yVariable (hC : C.IsSimple) (hq : ¬ IsOfFinOrder q) (i : I) (a : ℂˣ) :
    yVariable C q i (a * (qPow C q i)⁻¹) * yVariable C q i (a * qPow C q i) =
      PowerSeries.C (((q : ℂ) ^ (2 * C.d i)) • kTilde (-C.simpleRoot i)) *
          PowerSeries.mk (expCoeff fun n =>
            (-((q : ℂ) - (q : ℂ)⁻¹) * (a : ℂ) ^ n) • hNeg i n.toPNat') *
        ∏ j ∈ Finset.univ.erase i, ∏ k ∈ Finset.range (-C.cartan j i).toNat,
          yVariable C q j (a * qPow C q j ^ (2 * (k : ℤ) + 1 - (-C.cartan j i).toNat)) := by
  rw [← yMonomial_aExponent hC hq]
  simp only [← yMonomial_single, ← map_prod, ← map_mul]
  refine congrArg _ (Multiplicative.toAdd.injective ?_)
  simp [aExponent, _root_.QuantumAffine.rootExponent, qPow]

/-- The coefficient of `z` in the variable of the short root of type `B₂`. -/
theorem coeff_one_yVariable_typeB2 (hq : ¬ IsOfFinOrder q) (a : ℂˣ) :
    ((q : ℂ) ^ 3 + ((q : ℂ) ^ 3)⁻¹) • PowerSeries.coeff 1 (yVariable CartanDatum.typeB2 q 0 a) =
      -(((q : ℂ) - (q : ℂ)⁻¹) * a * q ^ 4) •
        (kTilde ![-1, 0] * (((q : ℂ) ^ 2 + ((q : ℂ) ^ 2)⁻¹) • hNeg 0 1 + hNeg 1 1)) := by
  have hdet : (q : ℂ) ^ 3 + ((q : ℂ) ^ 3)⁻¹ ≠ 0 := fun h0 => by
    refine hq (isOfFinOrder_iff_pow_eq_one.2 ⟨12, by norm_num, Units.ext ?_⟩)
    have hq0 : (q : ℂ) ≠ 0 := q.ne_zero
    field_simp at h0
    push_cast
    linear_combination ((q : ℂ) ^ 6 - 1) * h0
  have hA : CartanDatum.typeB2.cartan = !![2, -2; -1, 2] := by decide
  have hd : CartanDatum.typeB2.d 0 = 1 ∧ CartanDatum.typeB2.d 1 = 2 := ⟨rfl, rfl⟩
  have hform : CartanDatum.typeB2.form CartanDatum.typeB2.twoRho (Pi.single 0 1) = 4 := by
    have h := CartanDatum.typeB2_isFiniteType_and_isIndecomposable.1.toWeight_twoRho_apply
    have h0 := h 0
    have h1 := h 1
    simp [CartanDatum.toWeight, CartanDatum.simpleRoot, hA, Fin.sum_univ_two] at h0 h1
    simp [CartanDatum.form, Fin.sum_univ_two, hd.1]
    omega
  have hC : (quantumCartanMatrix CartanDatum.typeB2 q)⁻¹ = ((q : ℂ) ^ 3 + ((q : ℂ) ^ 3)⁻¹)⁻¹ •
      !![(q : ℂ) ^ 2 + ((q : ℂ) ^ 2)⁻¹, (q : ℂ) + (q : ℂ)⁻¹; 1, (q : ℂ) + (q : ℂ)⁻¹] := by
    have h0 : quantumCartanMatrix CartanDatum.typeB2 q = !![(q : ℂ) + (q : ℂ)⁻¹,
        -((q : ℂ) + (q : ℂ)⁻¹); -1, (q : ℂ) ^ 2 + ((q : ℂ) ^ 2)⁻¹] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [quantumCartanMatrix, hA, hd.1, hd.2, qInt_two, qInt_neg]
    have hq0 : (q : ℂ) ≠ 0 := q.ne_zero
    rw [h0, Matrix.inv_def, Matrix.det_fin_two_of, Matrix.adjugate_fin_two_of,
      Ring.inverse_eq_inv']
    congr 1
    · field_simp
      ring
    · simp
  rw [yVariable, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, expCoeff_one, hform]
  have h1 : (Nat.toPNat' 1) = 1 := rfl
  have h2 : (-Pi.single 0 1 : Fin 2 → ℤ) = ![-1, 0] := by decide
  simp [h1, h2, hTilde, hC, Fin.sum_univ_two]
  generalize (q : ℂ) ^ 3 + ((q : ℂ) ^ 3)⁻¹ = D at hdet ⊢
  have hq0 : (q : ℂ) ≠ 0 := q.ne_zero
  simp only [← neg_smul, mul_add, mul_smul_comm]
  match_scalars <;> field_simp <;> ring

end Variables

end

end FurtherNotions.TransferMatrixCharacter.Sanity
