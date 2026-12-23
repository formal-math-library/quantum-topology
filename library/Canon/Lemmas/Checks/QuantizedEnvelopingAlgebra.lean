/-
The quantum group over the field of rational functions, with a torus indexed by the weight lattice.
-/
import Canon.Lemmas.QuantumGroup.Presentation
import Canon.Lemmas.QuantumGroup.GenericParameter
import Canon.Lemmas.QuantumGroup.WeightRootDatum
import Canon.QuantumGroup.InvariantForm

/-!
# The quantized enveloping algebra of a realization

Berenstein and Zelevinsky define the quantized enveloping algebra `U` of a symmetrizable Cartan
matrix over `ℚ(q)`. Its generators are `E i`, `F i` and one `K μ` for each weight `μ` of a
realization, its exponents are values of the invariant form on the dual of `h`, and its Serre
relations are sums of divided powers. The library's `QuantumGroup.Uq` takes any field, any unit
`q` and any lattice, and writes the Serre relations without division.

## Main definitions

* `Checks.QuantizedEnvelopingAlgebra.Rel`: the relations between the generators, in the form of
  the source.

## Main results

* `Checks.QuantizedEnvelopingAlgebra.exists_algEquiv`: for the weight lattice of a realization the
  algebra `QuantumGroup.Uq` over `ℚ(q)` is the algebra `U`, with the same generators.
-/

open QuantumGroup

noncomputable section

namespace Checks.QuantizedEnvelopingAlgebra

/-- The indeterminate `q` of the field `ℚ(q)`. -/
abbrev q : RatFunc ℚ :=
  RatFunc.X

/-- The quantum integer `(q ^ (m d) - q ^ (-m d)) / (q ^ d - q ^ (-d))` in `ℚ(q)`. -/
def quantumInteger (d m : ℕ) : RatFunc ℚ :=
  (q ^ ((m : ℤ) * d) - q ^ (-((m : ℤ) * d))) / (q ^ (d : ℤ) - q ^ (-(d : ℤ)))

/-- The divided power `x ^ p / ([1] [2] ⋯ [p])` with the quantum integers of `q ^ d`. -/
def dividedPower {A : Type*} [Ring A] [Algebra (RatFunc ℚ) A] (d : ℕ) (x : A) (p : ℕ) : A :=
  (∏ m ∈ Finset.Icc 1 p, quantumInteger d m)⁻¹ • x ^ p

/-- The left side of the quantum Serre relation, the alternating sum of the products
`x^[n - p] y x^[p]` with divided powers. -/
def serreSum {A : Type*} [Ring A] [Algebra (RatFunc ℚ) A] (d n : ℕ) (x y : A) : A :=
  ∑ p ∈ Finset.range (n + 1),
    (-1 : RatFunc ℚ) ^ p • (dividedPower d x (n - p) * y * dividedPower d x p)

variable {I : Type*} [Fintype I] {C : CartanDatum I} {h : Type*} [AddCommGroup h] [Module ℂ h]

/-- The generators of the quantized enveloping algebra of a realization: `E i`, `F i` for each
index and `K μ` for each weight `μ`. -/
inductive Generator (Rz : Realization C h)
  /-- The generator `E i`. -/
  | E (i : I)
  /-- The generator `F i`. -/
  | F (i : I)
  /-- The generator `K μ`. -/
  | K (μ : Rz.weightLattice)

/-- A simple root, as a weight. -/
def simpleRoot (Rz : Realization C h) (i : I) : Rz.weightLattice :=
  ⟨Rz.root i, fun j => ⟨C.cartan j i, Rz.root_coroot j i⟩⟩

variable {Rz : Realization C h}

/-- The generator `E i` in the free algebra. -/
abbrev e (i : I) : FreeAlgebra (RatFunc ℚ) (Generator Rz) :=
  FreeAlgebra.ι _ (.E i)

/-- The generator `F i` in the free algebra. -/
abbrev f (i : I) : FreeAlgebra (RatFunc ℚ) (Generator Rz) :=
  FreeAlgebra.ι _ (.F i)

/-- The generator `K μ` in the free algebra. -/
abbrev κ (μ : Rz.weightLattice) : FreeAlgebra (RatFunc ℚ) (Generator Rz) :=
  FreeAlgebra.ι _ (.K μ)

/-- The relations of the quantized enveloping algebra of a realization with invariant form `B`.
The exponent `(α_i | μ)` is the value of `B`, which is an integer for every weight `μ`. -/
inductive Rel (B : Rz.InvariantForm) : FreeAlgebra (RatFunc ℚ) (Generator Rz) →
    FreeAlgebra (RatFunc ℚ) (Generator Rz) → Prop
  /-- The elements `K μ` multiply as the weights add. -/
  | K_mul_K (μ ν : Rz.weightLattice) : Rel B (κ μ * κ ν) (κ (μ + ν))
  /-- The element of the weight zero is the unit. -/
  | K_zero : Rel B (κ 0) 1
  /-- The elements `K μ` act on `E i` by `q ^ (α_i | μ)`. -/
  | K_mul_E (μ : Rz.weightLattice) (i : I) (n : ℤ) (hn : B.form (Rz.root i) μ = n) :
    Rel B (κ μ * e i) (q ^ n • (e i * κ μ))
  /-- The elements `K μ` act on `F i` by `q ^ (-(α_i | μ))`. -/
  | K_mul_F (μ : Rz.weightLattice) (i : I) (n : ℤ) (hn : B.form (Rz.root i) μ = n) :
    Rel B (κ μ * f i) (q ^ (-n) • (f i * κ μ))
  /-- The commutator of `E i` and `F i`. -/
  | commutator_self (i : I) : Rel B (e i * f i - f i * e i)
    ((q ^ (C.d i : ℤ) - q ^ (-(C.d i : ℤ)))⁻¹ • (κ (simpleRoot Rz i) - κ (-simpleRoot Rz i)))
  /-- The commutator of `E i` and `F j` for different indices. -/
  | commutator (i j : I) (hij : i ≠ j) : Rel B (e i * f j - f j * e i) 0
  /-- The quantum Serre relation between `E i` and `E j`. -/
  | serre_E (i j : I) (hij : i ≠ j) (n : ℕ) (hn : (n : ℤ) = 1 - C.cartan i j) :
    Rel B (serreSum (C.d i) n (e i) (e j)) 0
  /-- The quantum Serre relation between `F i` and `F j`. -/
  | serre_F (i j : I) (hij : i ≠ j) (n : ℕ) (hn : (n : ℤ) = 1 - C.cartan i j) :
    Rel B (serreSum (C.d i) n (f i) (f j)) 0

section Serre

/-- The indeterminate as a unit. -/
abbrev qUnit : (RatFunc ℚ)ˣ :=
  Units.mk0 RatFunc.X RatFunc.X_ne_zero

/-- For `d ≠ 0` the powers of `q ^ d` with different exponents are different. -/
theorem qUnit_pow_zpow_eq_one {d : ℕ} (hd : d ≠ 0) (n : ℤ) (h : (qUnit ^ d) ^ n = 1) : n = 0 :=
  pow_zpow_eq_one _ ratFuncX_zpow_eq_one hd n h

/-- The quantum integers of the source are the library's. -/
theorem quantumInteger_eq {d : ℕ} (hd : d ≠ 0) (m : ℕ) :
    quantumInteger d m = qInt (qUnit ^ d) m := by
  have h0 := val_sub_val_inv_ne_zero _ (qUnit_pow_zpow_eq_one hd)
  rw [qInt_eq_div _ (by simpa using h0), quantumInteger]
  congr 1
  · simp [zpow_mul', ← zpow_natCast]
  · simp [← zpow_natCast]

/-- The product of the first `p` quantum integers of `q ^ d` is the quantum factorial. -/
theorem prod_quantumInteger {d : ℕ} (hd : d ≠ 0) (p : ℕ) :
    ∏ m ∈ Finset.Icc 1 p, quantumInteger d m = qFactorial (qUnit ^ d) p := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih, qFactorial_succ, quantumInteger_eq hd]
    push_cast
    rfl

/-- The Serre sum with divided powers is a nonzero multiple of the library's. -/
theorem qFactorial_smul_serreSum {A : Type*} [Ring A] [Algebra (RatFunc ℚ) A] {d : ℕ} (hd : d ≠ 0)
    (n : ℕ) (x y : A) :
    qFactorial (qUnit ^ d) n • serreSum d n x y = qSerre (RatFunc ℚ) (qUnit ^ d) n x y := by
  have h0 : ∀ p, qFactorial (qUnit ^ d) p ≠ 0 :=
    qFactorial_ne_zero _ (qUnit_pow_zpow_eq_one hd)
  rw [serreSum, qSerre, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  rw [dividedPower, dividedPower, prod_quantumInteger hd, prod_quantumInteger hd,
    smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul, smul_smul,
    ← qBinomial_mul_qFactorial _ hp']
  congr 1
  field_simp [h0]

end Serre

section Comparison

/-- The image of a generator in the library's algebra. -/
def toUq : Generator Rz → Uq (RatFunc ℚ) qUnit Rz.rootDatum
  | .E i => Uq.E _ _ _ i
  | .F i => Uq.F _ _ _ i
  | .K μ => Uq.K _ _ _ μ

/-- The simple roots are the distinguished weights of the lattice datum. -/
theorem simpleRoot_eq (Rz : Realization C h) (i : I) : simpleRoot Rz i = Rz.rootDatum.root i :=
  rfl

/-- The exponent `(α_i | μ)` of the source is the pairing of the lattice datum. -/
theorem eq_pairing (B : Rz.InvariantForm) {μ : Rz.weightLattice} {i : I} {n : ℤ}
    (hn : B.form (Rz.root i) μ = n) : n = Rz.rootDatum.pairing i μ := by
  apply Int.cast_injective (α := ℂ)
  rw [Rz.rootDatum_pairing_cast, ← hn, B.form_root]

omit [Fintype I] in
/-- The Serre relation of the source holds exactly when the library's does. -/
theorem serreSum_eq_zero_iff {A : Type*} [Ring A] [Algebra (RatFunc ℚ) A] {i j : I} {n : ℕ}
    (hn : (n : ℤ) = 1 - C.cartan i j) (x y : A) :
    serreSum (C.d i) n x y = 0 ↔ qSerre (RatFunc ℚ) (qUnit ^ C.d i) (C.serreExp i j) x y = 0 := by
  have hd := (C.d_pos i).ne'
  have h1 : C.serreExp i j = n := by rw [CartanDatum.serreExp, ← hn, Int.toNat_natCast]
  have h2 := qFactorial_ne_zero _ (qUnit_pow_zpow_eq_one hd) n
  rw [h1, ← qFactorial_smul_serreSum hd]
  exact ⟨fun h => by rw [h, smul_zero], fun h => (smul_eq_zero_iff_right h2).1 h⟩

/-- Algebra maps carry Serre sums to Serre sums. -/
theorem map_serreSum {A B : Type*} [Ring A] [Algebra (RatFunc ℚ) A] [Ring B]
    [Algebra (RatFunc ℚ) B] (φ : A →ₐ[RatFunc ℚ] B) (d n : ℕ) (x y : A) :
    φ (serreSum d n x y) = serreSum d n (φ x) (φ y) := by
  simp [serreSum, dividedPower]

/-- The class of an element of the free algebra in the algebra of the source. -/
abbrev mk (B : Rz.InvariantForm) :
    FreeAlgebra (RatFunc ℚ) (Generator Rz) →ₐ[RatFunc ℚ] RingQuot (Rel B) :=
  RingQuot.mkAlgHom (RatFunc ℚ) (Rel B)

/-- The map from the algebra of the source to the library's. -/
def toUqHom (B : Rz.InvariantForm) :
    RingQuot (Rel B) →ₐ[RatFunc ℚ] Uq (RatFunc ℚ) qUnit Rz.rootDatum :=
  RingQuot.liftAlgHom (RatFunc ℚ) ⟨FreeAlgebra.lift (RatFunc ℚ) toUq, by
    rintro _ _ (⟨μ, ν⟩ | _ | ⟨μ, i, n, hn⟩ | ⟨μ, i, n, hn⟩ | ⟨i⟩ | ⟨i, j, hij⟩ |
      ⟨i, j, hij, n, hn⟩ | ⟨i, j, hij, n, hn⟩)
    · simpa [toUq] using Uq.K_mul_K μ ν
    · simp [toUq]
    · rw [eq_pairing B hn]
      simpa [toUq] using Uq.K_mul_E (q := qUnit) (R := Rz.rootDatum) μ i
    · rw [eq_pairing B hn]
      simpa [toUq] using Uq.K_mul_F (q := qUnit) (R := Rz.rootDatum) μ i
    · rw [simpleRoot_eq]
      simpa [toUq] using Uq.E_mul_F_sub (q := qUnit) (R := Rz.rootDatum) i
    · simpa [toUq, sub_eq_zero] using Uq.E_mul_F_comm hij
    · rw [map_serreSum, map_zero, serreSum_eq_zero_iff hn]
      simpa [toUq] using Uq.qSerre_E hij
    · rw [map_serreSum, map_zero, serreSum_eq_zero_iff hn]
      simpa [toUq] using Uq.qSerre_F hij⟩

/-- The map from the algebra of the source to the library's algebra sends each generator to the
generator of the same name. -/
@[simp]
theorem toUqHom_mk (B : Rz.InvariantForm) (x : Generator Rz) :
    toUqHom B (mk B (FreeAlgebra.ι _ x)) = toUq x :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (by simp)

/-- The map from the library's algebra to the algebra of the source. -/
def ofUqHom (B : Rz.InvariantForm) :
    Uq (RatFunc ℚ) qUnit Rz.rootDatum →ₐ[RatFunc ℚ] RingQuot (Rel B) :=
  Uq.lift (fun i => mk B (e i)) (fun i => mk B (f i)) (fun μ => mk B (κ μ))
    (by simpa using RingQuot.mkAlgHom_rel (RatFunc ℚ) (Rel.K_zero (B := B)))
    (fun μ ν => by simpa using RingQuot.mkAlgHom_rel (RatFunc ℚ) (Rel.K_mul_K (B := B) μ ν))
    (fun μ i => by
      simpa using RingQuot.mkAlgHom_rel (RatFunc ℚ) (Rel.K_mul_E (B := B) μ i _
        (by rw [Rz.rootDatum_pairing_cast, B.form_root])))
    (fun μ i => by
      simpa using RingQuot.mkAlgHom_rel (RatFunc ℚ) (Rel.K_mul_F (B := B) μ i _
        (by rw [Rz.rootDatum_pairing_cast, B.form_root])))
    (fun i => by
      have h := RingQuot.mkAlgHom_rel (RatFunc ℚ) (Rel.commutator_self (B := B) i)
      rw [simpleRoot_eq] at h
      simpa using h)
    (fun i j hij => by
      simpa [sub_eq_zero] using
        RingQuot.mkAlgHom_rel (RatFunc ℚ) (Rel.commutator (B := B) i j hij))
    (fun i j hij => by
      have hn : ((1 - C.cartan i j).toNat : ℤ) = 1 - C.cartan i j :=
        Int.toNat_of_nonneg (by have := C.cartan_nonpos i j hij; omega)
      rw [← serreSum_eq_zero_iff hn, ← map_serreSum]
      simpa using RingQuot.mkAlgHom_rel (RatFunc ℚ) (Rel.serre_E (B := B) i j hij _ hn))
    (fun i j hij => by
      have hn : ((1 - C.cartan i j).toNat : ℤ) = 1 - C.cartan i j :=
        Int.toNat_of_nonneg (by have := C.cartan_nonpos i j hij; omega)
      rw [← serreSum_eq_zero_iff hn, ← map_serreSum]
      simpa using RingQuot.mkAlgHom_rel (RatFunc ℚ) (Rel.serre_F (B := B) i j hij _ hn))

/-- The quantized enveloping algebra of the source is the library's `Uq` over `ℚ(q)` for the
weight lattice, with the same generators. -/
theorem exists_algEquiv (B : Rz.InvariantForm) :
    ∃ φ : RingQuot (Rel B) ≃ₐ[RatFunc ℚ] Uq (RatFunc ℚ) qUnit Rz.rootDatum,
      (∀ i, φ (mk B (e i)) = Uq.E _ _ _ i) ∧ (∀ i, φ (mk B (f i)) = Uq.F _ _ _ i) ∧
        ∀ μ, φ (mk B (κ μ)) = Uq.K _ _ _ μ := by
  refine ⟨AlgEquiv.ofAlgHom (toUqHom B) (ofUqHom B) ?_ ?_, fun i => toUqHom_mk B _,
    fun i => toUqHom_mk B _, fun μ => toUqHom_mk B _⟩
  · refine Uq.hom_ext (fun i => ?_) (fun i => ?_) fun μ => ?_
    · simp [ofUqHom, toUq]
    · simp [ofUqHom, toUq]
    · simp [ofUqHom, toUq]
  · refine RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext fun x => ?_))
    rcases x with i | i | μ
    · simp [ofUqHom, toUq]
    · simp [ofUqHom, toUq]
    · simp [ofUqHom, toUq]

end Comparison

end Checks.QuantizedEnvelopingAlgebra

end
