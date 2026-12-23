import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.CharacteristicPullback
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.SplitCohomology
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.WeightedCoefficients

/-!
# The cohomology of weighted coordinates of a module with an action of an algebra

A noetherian algebra acts on a module over a ring with a differential frame. The Koszul complex of
weighted coordinates with a splitting on the characteristic variety over this algebra is
concentrated in one degree.

## Main results

* `DifferentialFrame.forall_characteristicPrimes_iff`: primes and covectors with values in fields.
* `DifferentialFrame.WeightedCoordinates.exactAt_koszulComplex_iff_of_action`
-/

noncomputable section

universe u

open CategoryTheory TensorProduct MvPolynomial

/-- **The primes of the characteristic variety** are the kernels of the covectors with values in
fields. -/
theorem DifferentialFrame.forall_characteristicPrimes_iff {R : Type u} {D M : Type*} [CommRing R]
    [Ring D] {n : ℕ} {Φ : DifferentialFrame R D n} [AddCommGroup M] [Module D M]
    {Q : PrimeSpectrum (MvPolynomial (Fin n) R) → Prop} :
    (∀ P ∈ Φ.characteristicPrimes M, Q P) ↔ ∀ (L : Type u) [Field L] (q : R →+* L) (η : Fin n → L),
      Φ.IsCharacteristic M q η → Q (PrimeSpectrum.comap (eval₂Hom q η) ⊥) := by
  refine ⟨fun h L _ q η hη => h _ hη, fun h P hP => ?_⟩
  let f := algebraMap (MvPolynomial (Fin n) R) P.asIdeal.ResidueField
  have hf : eval₂Hom (f.comp C) (fun i => f (X i)) = f := by
    ext <;> simp
  have h1 : PrimeSpectrum.comap (eval₂Hom (f.comp C) fun i => f (X i)) ⊥ = P := by
    rw [hf]
    exact PrimeSpectrum.ext (Ideal.ker_algebraMap_residueField P.asIdeal)
  exact h1 ▸ h P.asIdeal.ResidueField (f.comp C) (fun i => f (X i))
    ((congrArg (· ∈ Φ.characteristicPrimes M) h1).mpr hP)

/-- Koszul complexes of the same operators over two rings are exact in the same degrees. -/
theorem Koszul.exactAt_koszulComplex_congr {A B : Type*} [CommRing A] [CommRing B] {M : Type*}
    [AddCommGroup M] [Module A M] [Module B M] {n : ℕ} {f : Fin n → Module.End A M}
    {g : Fin n → Module.End B M} (h : ∀ i x, f i x = g i x)
    (hf : ∀ i j, ModuleCat.ofHom (f i) ≫ ModuleCat.ofHom (f j) =
      ModuleCat.ofHom (f j) ≫ ModuleCat.ofHom (f i))
    (hg : ∀ i j, ModuleCat.ofHom (g i) ≫ ModuleCat.ofHom (g j) =
      ModuleCat.ofHom (g j) ≫ ModuleCat.ofHom (g i)) (m : ℤ) :
    (CochainComplex.koszulComplex n (fun i => ModuleCat.ofHom (f i)) hf).ExactAt m ↔
      (CochainComplex.koszulComplex n (fun i => ModuleCat.ofHom (g i)) hg).ExactAt m := by
  have h1 (c : Finset (Fin n) → M) : deriv f c = deriv g c := funext fun t => by
    rw [deriv_apply, deriv_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [h]
  rw [exactAt_koszulComplex_iff, exactAt_koszulComplex_iff]
  refine forall₂_congr fun c _ => ?_
  exact imp_congr (iff_of_eq (congrArg (· = 0) (h1 c)))
    (exists_congr fun b => iff_of_eq (congrArg (· = c) (h1 b)))

/-- Vectors that an operator multiplies by rational numbers with a given denominator. -/
private theorem iSup_eigenspace_eq_top {M : Type*} [AddCommGroup M] [Module ℚ M]
    {f : Module.End ℚ M} {m : ℤ} (hm : m ≠ 0)
    (h : AddSubgroup.closure {x : M | ∃ μ : ℤ, m • f x = μ • x} = ⊤) :
    ⨆ μ, f.eigenspace μ = ⊤ := by
  refine top_unique fun x _ => (AddSubgroup.closure_le
    (⨆ μ, f.eigenspace μ).toAddSubgroup).2 ?_ (h.ge (AddSubgroup.mem_top x))
  rintro x ⟨μ, hμ⟩
  have hm' : (m : ℚ) ≠ 0 := Int.cast_ne_zero.2 hm
  refine Submodule.mem_iSup_of_mem ((m : ℚ)⁻¹ * μ) (Module.End.mem_eigenspace_iff.2 ?_)
  rw [mul_smul, eq_inv_smul_iff₀ hm', Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, hμ]

namespace DifferentialFrame.WeightedCoordinates

attribute [local instance] TensorProduct.Algebra.module

section Coefficients

variable {k R D : Type*} [Field k] [CommRing R] [Algebra k R] [Ring D] [Algebra k D] {n : ℕ}
  {Φ : DifferentialFrame R D n} (W : Φ.WeightedCoordinates k) (A : Type*) [CommRing A] [Algebra k A]

theorem withCoefficients_operator (i : Fin n) :
    (W.withCoefficients A).operator i = 1 ⊗ₜ W.operator i := by
  by_cases hi : 0 < W.weight i
  · rw [W.operator_of_pos hi, tmul_sub]
    refine ((W.withCoefficients A).operator_of_pos hi).trans (congrArg (1 ⊗ₜ Φ.op i - ·) ?_)
    exact ((Algebra.TensorProduct.includeRight : D →ₐ[k] A ⊗[k] D).commutes _).symm
  · rw [W.operator_of_nonpos hi]
    exact ((W.withCoefficients A).operator_of_nonpos hi).trans
      (Algebra.TensorProduct.map_tmul _ _ _ _)

theorem withCoefficients_euler : (W.withCoefficients A).euler = 1 ⊗ₜ W.euler := by
  have h1 := map_sum (Algebra.TensorProduct.includeRight : D →ₐ[k] A ⊗[k] D)
    (fun i => W.weight i • (Φ.coeff (W.coord i) * Φ.op i)) Finset.univ
  refine (Finset.sum_congr rfl fun i _ => ?_).trans h1.symm
  rw [map_zsmul, map_mul]
  exact congrArg (fun y => W.weight i • (y * 1 ⊗ₜ Φ.op i)) (Algebra.TensorProduct.map_tmul _ _ _ _)

end Coefficients

variable {k R D K M : Type*} [Field k] [CommRing R] [Algebra k R] [Ring D] [Algebra k D] {n : ℕ}
  {Φ : DifferentialFrame R D n} (W : Φ.WeightedCoordinates k) [CommRing K] [Algebra k K]
  [AddCommGroup M] [Module k M] [Module K M] [Module D M]
  [IsScalarTower k K M] [IsScalarTower k D M] [SMulCommClass K D M]

/-- An algebra that acts on a module is one of scalars for the operators with its coefficients. -/
theorem isScalarTower_coefficients : IsScalarTower K (K ⊗[k] D) M := ⟨fun b r x => by
  induction r with
  | zero => rw [smul_zero, zero_smul, smul_zero]
  | add r r' hr hr' => rw [smul_add, add_smul, add_smul, smul_add, hr, hr']
  | tmul b' d =>
    refine (TensorProduct.Algebra.smul_def (b * b') d x).trans ((mul_smul _ _ _).trans ?_)
    exact congrArg (b • ·) (TensorProduct.Algebra.smul_def b' d x).symm⟩

theorem withCoefficients_operator_smul (i : Fin n) (x : M) :
    (W.withCoefficients K).operator i • x = W.operator i • x := by
  rw [withCoefficients_operator]
  exact (TensorProduct.Algebra.smul_def 1 _ x).trans (one_smul _ _)

/-- The eigenvectors of the Euler operator with coefficients span the module if those of the Euler
operator do. -/
theorem iSup_eigenspace_withCoefficients [Module ℚ M] {m₀ : ℤ} (hm₀ : m₀ ≠ 0)
    (hE : AddSubgroup.closure {x : M | ∃ μ : ℤ, m₀ • W.euler • x = μ • x} = ⊤) :
    ⨆ μ, ((W.withCoefficients K).eulerEnd M).eigenspace μ = ⊤ := by
  refine iSup_eigenspace_eq_top hm₀ ?_
  refine (congrArg AddSubgroup.closure (Set.ext fun x => exists_congr fun μ => ?_)).trans hE
  refine iff_of_eq (congrArg (fun y => m₀ • y = μ • x) ?_)
  refine (congrArg (· • x) (W.withCoefficients_euler K)).trans ?_
  exact (TensorProduct.Algebra.smul_def 1 _ x).trans (one_smul _ _)

variable [CharZero k] [IsNoetherianRing K] [IsNoetherianRing (K ⊗[k] R)] {H : Finset (Fin n)}

/-- **The Koszul complex of weighted coordinates with a splitting**, for a module on which a
noetherian algebra acts. If the module is finitely generated over the operators and the algebra, its
cohomology is finitely generated over the algebra. -/
theorem exactAt_koszulComplex_iff_of_action {m₀ : ℤ} (hm₀ : m₀ ≠ 0)
    (hE : AddSubgroup.closure {x : M | ∃ μ : ℤ, m₀ • W.euler • x = μ • x} = ⊤)
    (e : Fin n → Fin n → MvPolynomial (Fin n) (K ⊗[k] R))
    (he : ∀ i ∈ H, ∀ j ∈ H, W.drop j ≤ W.drop i →
      e i j ∈ Ideal.span (Set.range (W.withCoefficients K).symbol))
    (hη : ∀ P ∈ (Φ.withCoefficients W.coeff_algebraMap K).characteristicPrimes M, ∀ i ∈ H,
      (W.withCoefficients K).symbol i + ∑ j, (W.withCoefficients K).symbol j * e i j ∈ P.asIdeal)
    (hθ : ∀ P ∈ (Φ.withCoefficients W.coeff_algebraMap K).characteristicPrimes M,
      (∀ i, (W.withCoefficients K).symbol i ∈ P.asIdeal) →
        (∀ i ∈ H, (W.withCoefficients K).partnerSymbol i ∈ P.asIdeal) →
          ∀ i, (W.withCoefficients K).partnerSymbol i ∈ P.asIdeal) :
    (∀ (h : ∀ i j, ModuleCat.ofHom (W.toEnd M i) ≫ ModuleCat.ofHom (W.toEnd M j) =
        ModuleCat.ofHom (W.toEnd M j) ≫ ModuleCat.ofHom (W.toEnd M i)) (m : ℤ),
      (CochainComplex.koszulComplex n (fun i => ModuleCat.ofHom (W.toEnd M i)) h).ExactAt m ↔
        m ≠ -H.card ∨ ∀ P ∈ (Φ.withCoefficients W.coeff_algebraMap K).characteristicPrimes M,
          ∃ i, (W.withCoefficients K).symbol i ∉ P.asIdeal) ∧
      (Module.Finite (K ⊗[k] D) M →
        Koszul.IsFiniteAt (fun (r : K) x => r • x) (W.toEnd M) Finset.univ Hᶜ.card) := by
  let _ : Algebra ℚ K := Algebra.compHom K (algebraMap ℚ k)
  let _ : Module ℚ M := Module.compHom M (algebraMap ℚ K)
  have : IsScalarTower K (K ⊗[k] D) M := isScalarTower_coefficients
  have h1 (i : Fin n) (x : M) : W.toEnd M i x = (W.withCoefficients K).toEnd M i x :=
    (W.withCoefficients_operator_smul i x).symm
  have h2 := W.iSup_eigenspace_withCoefficients (K := K) hm₀ hE
  exact ⟨fun h m => (Koszul.exactAt_koszulComplex_congr h1 h (W.withCoefficients K).ofHom_toEnd_comm
    m).trans ((W.withCoefficients K).exactAt_koszulComplex_iff h2 e he hη hθ m), fun _ =>
      (isExactAt_iff_of_finite he hη hθ h2 subset_rfl).2.congr fun i x => (h1 i x).symm⟩

end DifferentialFrame.WeightedCoordinates

end
