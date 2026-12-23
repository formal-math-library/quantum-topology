/-
The division algebra of the rational fractions in variables that commute up to powers of `q`.
-/
import Canon.Lemmas.QuantumTorus.OrderedMonomials
import Canon.Lemmas.QuantumTorus.Presentation

/-!
# Rational fractions in variables that commute up to powers of a unit

The division algebra of the non-commutative rational fractions in variables `X i`, subject to the
relations `X i * X j = q ^ (2 * σ i j) • (X j * X i)` and to no others, is described by three
properties: the variables satisfy these relations; the ordered monomials in them are linearly
independent, so that they satisfy no others; every element is obtained from them and the scalars by
sums, products and inverses.  The skew field of fractions of a quantum torus has these properties,
and every division algebra with variables that have them is isomorphic to it, by exactly one
isomorphism that respects the variables.

## Main definitions and results

* `Checks.RationalFractions.AreFractionVariables`: the three properties.
* `Checks.RationalFractions.areFractionVariables`: the generators of the skew field of fractions of
  a quantum torus have them.
* `Checks.RationalFractions.existsUnique_algEquiv`: they determine the division algebra.
-/

namespace Checks.RationalFractions

open Skein Skein.QuantumTorus

variable {κ R D : Type*} [CommRing R] [DivisionRing D] [Algebra R D]

/-- The elements `Y i` of the division algebra `D` are *variables of a division algebra of rational
fractions* with the relations `Y i * Y j = q ^ (2 * σ i j) • (Y j * Y i)`: they satisfy these
relations, the monomials in them, ordered as in the list `l`, are linearly independent, and a
subalgebra which contains them and the inverses of its elements is everything. -/
structure AreFractionVariables (q : Rˣ) (σ : κ → κ → ℤ) (l : List κ) (Y : κ → D) : Prop where
  /-- The variables commute up to powers of `q`. -/
  mul_eq : ∀ i j, Y i * Y j = ((q ^ (2 * σ i j) : Rˣ) : R) • (Y j * Y i)
  /-- There are no other relations between them. -/
  linearIndependent : LinearIndependent R fun k : κ → ℕ => (l.map fun i => Y i ^ k i).prod
  /-- They generate the division algebra. -/
  eq_top : ∀ S : Subalgebra R D, (∀ i, Y i ∈ S) → (∀ x ∈ S, x⁻¹ ∈ S) → S = ⊤

variable {q : Rˣ} {l : List κ}

/-- The variables are not zero. -/
theorem AreFractionVariables.ne_zero [Nontrivial R] {σ : κ → κ → ℤ} {Y : κ → D}
    (h : AreFractionVariables q σ l Y) (hl : l.Nodup) (hmem : ∀ i, i ∈ l) (i : κ) : Y i ≠ 0 := by
  classical
  have h1 := h.linearIndependent.ne_zero (Pi.single i 1)
  have h2 : (l.map fun j => Y j ^ (Pi.single i 1 : κ → ℕ) j).prod = Y i := by
    rw [List.prod_map_eq_pow_single i _ fun j hj _ => by simp [hj],
      List.count_eq_one_of_mem hl (hmem i)]
    simp
  rwa [h2] at h1

variable [DecidableEq κ] [IsDomain R] {ω : (κ → ℤ) →+ (κ → ℤ) →+ ℤ}

/-- An ordered monomial in the generators of the coordinate vectors is a unit multiple of the basis
vector of its exponents. -/
theorem exists_prod_pow_eq_smul [UniqueSums (κ → ℤ)]
    (hω : ∀ i, ω (Pi.single i 1) (Pi.single i 1) = 0) (hl : l.Nodup) (hmem : ∀ i, i ∈ l)
    (k : κ → ℕ) :
    ∃ c : Rˣ, (l.map fun i => e q ω (Pi.single i 1) ^ k i).prod =
      (c : R) • e q ω fun i => (k i : ℤ) := by
  obtain ⟨c, hc⟩ := FractionField.exists_prod_zpow_eq_smul (q := q) (ω := ω)
    (fun i => (Pi.single i 1 : κ → ℤ)) hω l fun i => (k i : ℤ)
  refine ⟨c, toFractionField_injective ?_⟩
  have hsum : (l.map fun i => (k i : ℤ) • (Pi.single i 1 : κ → ℤ)).sum = fun i => (k i : ℤ) := by
    rw [← List.sum_toFinset _ hl]
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [hij.symm]
    · intro hj
      exact absurd (List.mem_toFinset.2 (hmem j)) hj
  rw [hsum] at hc
  rw [map_smul, ← hc, map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp

/-- A homomorphism from the quantum torus to a division algebra is injective if the ordered
monomials in the values of the generators are linearly independent. -/
theorem injective_of_linearIndependent [UniqueSums (κ → ℤ)]
    (hω : ∀ i, ω (Pi.single i 1) (Pi.single i 1) = 0) (hl : l.Nodup) (hmem : ∀ i, i ∈ l)
    (f : QuantumTorus R q ω →ₐ[R] D)
    (h : LinearIndependent R fun k : κ → ℕ =>
      (l.map fun i => f (e q ω (Pi.single i 1)) ^ k i).prod) :
    Function.Injective f := by
  choose c hc using exists_prod_pow_eq_smul (q := q) hω hl hmem
  -- the images of the basis vectors with exponents at least zero
  have h0 : LinearIndependent R fun k : κ → ℕ => f (e q ω fun i => (k i : ℤ)) := by
    have h2 : (fun k : κ → ℕ => f (e q ω fun i => (k i : ℤ))) = (fun k => (c k)⁻¹) •
        fun k : κ → ℕ => (l.map fun i => f (e q ω (Pi.single i 1)) ^ k i).prod := by
      funext k
      have h3 := congrArg f (hc k)
      rw [map_list_prod, List.map_map, map_smul, show (f ∘ fun i => e q ω (Pi.single i 1) ^ k i) =
        fun i => f (e q ω (Pi.single i 1)) ^ k i from funext fun i => map_pow _ _ _] at h3
      rw [Pi.smul_apply', h3, Units.smul_def, smul_smul, Units.inv_mul, one_smul]
    rw [h2]
    exact h.units_smul _
  -- those of finitely many basis vectors, after a product with one more
  have h1 : LinearIndependent R fun a : κ → ℤ => f (e q ω a) := by
    rw [linearIndependent_iff_finset_linearIndependent]
    intro s
    let N : κ → ℤ := fun i => ((s.sup fun a => (-a i).toNat : ℕ) : ℤ)
    have hN : ∀ a ∈ s, ∀ i, 0 ≤ a i + N i := fun a ha i => by
      have h2 : (-a i).toNat ≤ s.sup fun a => (-a i).toNat :=
        Finset.le_sup (f := fun a : κ → ℤ => (-a i).toNat) ha
      have h3 : ((-a i).toNat : ℤ) ≤ N i := Int.ofNat_le.2 h2
      omega
    refine LinearIndependent.of_comp (LinearMap.mulRight R (f (e q ω N))) ?_
    have hinj : Function.Injective fun (a : s) i => ((a : κ → ℤ) i + N i).toNat := by
      intro a b hab
      refine Subtype.ext (funext fun i => ?_)
      have h2 := congrFun hab i
      have h3 := hN a a.2 i
      have h4 := hN b b.2 i
      simp only at h2
      omega
    have h4 : (LinearMap.mulRight R (f (e q ω N)) ∘ fun a : s => f (e q ω (a : κ → ℤ))) =
        (fun a : s => q ^ ω (a : κ → ℤ) N) • ((fun k : κ → ℕ => f (e q ω fun i => (k i : ℤ))) ∘
          fun (a : s) i => ((a : κ → ℤ) i + N i).toNat) := by
      funext a
      have h5 : (fun i => ((((a : κ → ℤ) i + N i).toNat : ℕ) : ℤ)) = (a : κ → ℤ) + N :=
        funext fun i => Int.toNat_of_nonneg (hN a a.2 i)
      show f (e q ω a) * f (e q ω N) = (q ^ ω a N) • f (e q ω fun i =>
        ((((a : κ → ℤ) i + N i).toNat : ℕ) : ℤ))
      rw [h5, ← map_mul, e_mul_e, map_smul, Units.smul_def]
    exact h4 ▸ (h0.comp _ hinj).units_smul _
  rw [injective_iff_map_eq_zero]
  intro x hx
  have h6 : Finsupp.linearCombination R (fun a => f (e q ω a)) ((basis q ω).repr x) = 0 := by
    rw [← hx]
    conv_rhs => rw [← (basis q ω).linearCombination_repr x]
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, map_finsuppSum]
    refine Finsupp.sum_congr fun a _ => ?_
    rw [map_smul, basis_apply]
  exact (basis q ω).repr.map_eq_zero_iff.1 (linearIndependent_iff.1 h1 _ h6)

variable [Finite κ]

/-- **The generators are such variables.**  In the skew field of fractions of the quantum torus of a
lattice `κ → ℤ` with an alternating form, the generators of the coordinate vectors are variables of
a division algebra of rational fractions. -/
theorem areFractionVariables (hω : ∀ a b, ω b a = -ω a b) (hl : l.Nodup) (hmem : ∀ i, i ∈ l) :
    AreFractionVariables q (fun i j => ω (Pi.single i 1) (Pi.single j 1)) l
      fun i => toFractionField q ω (e q ω (Pi.single i 1)) := by
  have := Fintype.ofFinite κ
  have hω' : ∀ i, ω (Pi.single i 1) (Pi.single i 1) = 0 := fun i => by
    have := hω (Pi.single i 1) (Pi.single i 1)
    omega
  refine ⟨fun i j => ?_, ?_, fun S hS hinv => ?_⟩
  · rw [← map_mul, ← map_mul, e_mul_e_comm, hω (Pi.single i 1) (Pi.single j 1), map_smul,
      sub_neg_eq_add, two_mul]
  · have h1 := (FractionField.linearIndependent_prod_zpow (R := R) (q := q) hω' l hl hmem).comp
      (fun (k : κ → ℕ) i => (k i : ℤ)) fun k k' hk => funext fun i =>
        Int.ofNat_inj.1 (congrFun hk i)
    simpa only [Function.comp_def, zpow_natCast] using h1
  · have hcl : AddSubgroup.closure (Set.range fun i : κ => (Pi.single i 1 : κ → ℤ)) = ⊤ := by
      refine top_unique fun a _ => ?_
      rw [← Finset.univ_sum_single a]
      refine sum_mem fun i _ => ?_
      rw [show (Pi.single i (a i) : κ → ℤ) = a i • Pi.single i 1 by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]]
      exact zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self i)) _
    refine FractionField.eq_top_of_inv_mem _ (fun a =>
      FractionField.toFractionField_mem_of_closure _ _ hcl ?_ _) hinv
    rintro _ ⟨i, rfl⟩
    refine ⟨hS i, ?_⟩
    have h2 := hinv _ (hS i)
    rwa [FractionField.inv_toFractionField_e, hω' i, zpow_zero, Units.val_one, one_smul] at h2

/-- **The division algebra is determined.**  A division algebra with such variables `Y i` is
isomorphic to the skew field of fractions of the quantum torus, by exactly one isomorphism that
sends its generators to the `Y i`. -/
theorem existsUnique_algEquiv (hω : ∀ a b, ω b a = -ω a b) (hl : l.Nodup) (hmem : ∀ i, i ∈ l)
    {Y : κ → D}
    (h : AreFractionVariables q (fun i j => ω (Pi.single i 1) (Pi.single j 1)) l Y) :
    ∃! φ : FractionField R q ω ≃ₐ[R] D,
      ∀ i, φ (toFractionField q ω (e q ω (Pi.single i 1))) = Y i := by
  have := Fintype.ofFinite κ
  have h0 := h.ne_zero hl hmem
  obtain ⟨f, hf, -⟩ := existsUnique_algHom_single q ω hω (fun i => Units.mk0 (Y i) (h0 i))
    fun i j => h.mul_eq i j
  have hinj : Function.Injective f := by
    refine injective_of_linearIndependent (fun i => ?_) hl hmem f ?_
    · have := hω (Pi.single i 1) (Pi.single i 1)
      omega
    · simpa only [hf, Units.val_mk0] using h.linearIndependent
  have hX : ∀ i, FractionField.lift f hinj (toFractionField q ω (e q ω (Pi.single i 1))) = Y i :=
    fun i => (FractionField.lift_toFractionField f hinj _).trans (hf i)
  refine ⟨AlgEquiv.ofBijective (FractionField.lift f hinj)
    ⟨FractionField.lift_injective f hinj, ?_⟩, hX, fun ψ hψ => ?_⟩
  · rw [← AlgHom.range_eq_top]
    refine h.eq_top _ (fun i => ⟨_, hX i⟩) ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨x⁻¹, map_inv₀ _ _⟩
  · have h1 : (ψ : FractionField R q ω →ₐ[R] D).comp (toFractionField q ω) = f :=
      algHom_ext_single q ω fun i => (hψ i).trans (hf i).symm
    have h2 := FractionField.eq_lift f hinj (ψ : FractionField R q ω →ₐ[R] D)
      fun t => DFunLike.congr_fun h1 t
    exact AlgEquiv.ext fun x => DFunLike.congr_fun h2 x

end Checks.RationalFractions
