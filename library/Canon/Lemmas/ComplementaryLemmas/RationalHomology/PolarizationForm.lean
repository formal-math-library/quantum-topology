import Canon.Lemmas.ComplementaryLemmas.RationalHomology.Period
import Canon.Lemmas.ComplementaryLemmas.RationalHomology.PlaneForm
import Canon.Lemmas.ComplementaryLemmas.WeilPairing.PolarizationForm
import Canon.Lemmas.ComplementaryLemmas.WeilPairing.TateForm
import Canon.Lemmas.ComplementaryLemmas.WeilPairing.Values

/-!
# The polarization forms of a complex elliptic curve

Let `A` be a complex abelian variety with `H₁(A, ℤ)` of rank two. The form on `V_f A` of a class in
`NS(A) ⊗ ℚ` is a multiple of the determinant form of `H₁(A, ℤ)`.

## Main definitions and results

* `ComplementaryLemmas.RationalHomology.periodValue`: the factor, an element of `𝔸_f(1)`.
* `ComplementaryLemmas.RationalHomology.twistEquiv_polarizationForm`: the form on `V_f A`.
* `ComplementaryLemmas.RationalHomology.polarizationForm_baseChange`: the form on `H₁(A, ℚ)`.
* `ComplementaryLemmas.RationalHomology.isUnit_periodValue`: the factor of a polarization is invertible.
* `ComplementaryLemmas.RationalHomology.exists_eq_natCast_smul_planeForm`: the factor of an effective
  polarization is a positive integer, if `Ẑ(1)` is identified with `Ẑ` suitably.
-/

open CategoryTheory MonObj AlgebraicGeometry IsDedekindDomain FiniteAdeleRing
open scoped TensorProduct

noncomputable section

namespace ComplementaryLemmas.RationalHomology

variable {A : IsogenyCategory ℂ ℚ} (N : NeronSeveri A) (e : N.WeilPairing) (p : ℚ ⊗[ℤ] N.carrier)
  (E : ExponentialUniformization A.toOver) (b : Module.Basis (Fin 2) ℤ E.torus.L)

/-- The value of the form of `p` at a basis of `H₁(A, ℤ)`. -/
def periodValue : AdelicTwist ℂ :=
  N.polarizationForm e p (1 ⊗ₜ periodTateMap E (b 0)) (1 ⊗ₜ periodTateMap E (b 1))

/-- **The polarization forms of a complex elliptic curve are multiples of the determinant.** -/
theorem twistEquiv_polarizationForm {ζ : rootsOfUnityLimit (AlgebraicClosure ℂ)}
    (hζ : ∀ n : ℕ+, IsPrimitiveRoot (ζ.1 n) n) (x y : rationalAdelicTateModule A.toOver) :
    twistEquiv hζ (N.polarizationForm e p x y) = twistEquiv hζ (periodValue N e p E b) *
      (planeForm b).baseChange 𝔸ᶠ[ℤ, ℚ] (periodEquiv E x) (periodEquiv E y) := by
  obtain ⟨q, c, rfl⟩ := WeilPairing.exists_eq_smul_tmul p
  have h := twistEquiv_bilinear hζ (isTorsionMap_periodTateMap E) b (WeilPairing.tateForm_self N c)
    (fun n _ _ _ _ => WeilPairing.tateForm_congr N c)
    (fun _ _ => WeilPairing.polarizationForm_tmul_tmul N c e) x y
  have hq : N.polarizationForm e (q • 1 ⊗ₜ c) = q • N.polarizationForm e (1 ⊗ₜ c) := by
    rw [← WeilPairing.tmul_eq_smul, WeilPairing.polarizationForm_tmul,
      WeilPairing.polarizationForm_tmul, one_smul]
  rw [periodValue, hq, periodEquiv_eq E b, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, map_smul, map_smul, smul_mul_assoc]
  exact congrArg (q • ·) h

/-- The polarization forms on `H₁(A, ℚ)`. -/
theorem polarizationForm_baseChange (x y : ℚ ⊗[ℤ] E.torus.L) :
    N.polarizationForm e p ((periodTateMap E).toIntLinearMap.baseChange ℚ x)
      ((periodTateMap E).toIntLinearMap.baseChange ℚ y) =
        planeForm b x y • periodValue N e p E b := by
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot (AlgebraicClosure ℂ)
  refine (twistEquiv hζ).injective ?_
  rw [twistEquiv_polarizationForm N e p E b hζ, periodEquiv_baseChange, periodEquiv_baseChange,
    LinearMap.BilinForm.baseChange_tmul, map_smul, _root_.mul_one, mul_smul_comm, _root_.mul_one]

variable {p}

/-- The form of a polarization does not vanish. -/
theorem periodValue_ne_zero (hp : N.IsPolarization p) : periodValue N e p E b ≠ 0 := fun h => by
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot (AlgebraicClosure ℂ)
  have hz (x : rationalAdelicTateModule A.toOver) : x = 0 :=
    (WeilPairing.nondegenerate_polarizationForm N e hp).1 x fun y => (twistEquiv hζ).injective (by
      rw [twistEquiv_polarizationForm N e p E b hζ, h, map_zero, zero_mul])
  refine (adelicBasis b).ne_zero 0 ?_
  have hb : adelicBasis b 0 = 1 ⊗ₜ b.baseChange ℚ 0 := Module.Basis.baseChange_apply ..
  rw [hb, ← periodEquiv_baseChange E]
  exact (congrArg _ (hz _)).trans (map_zero _)

/-- The members of a basis of `H₁(A, ℤ)` give points of exact order `n`. -/
theorem dvd_of_periodTateMap_pow_eq_one (i : Fin 2) (n : ℕ+) (j : ℕ)
    (h : (periodTateMap E (b i)).toMul.1 n ^ j = 1) : (n : ℕ) ∣ j := by
  obtain ⟨l, hl⟩ := (isTorsionMap_periodTateMap E).exists_eq_smul n ((j : ℤ) • b i) (by
    rw [map_zsmul, natCast_zsmul]
    exact h)
  have hl' := congrArg (fun l => b.repr l i) hl
  simp only [map_smul, Finsupp.smul_apply, b.repr_self, Finsupp.single_eq_same, smul_eq_mul,
    _root_.mul_one] at hl'
  exact Int.natCast_dvd_natCast.1 ⟨_, hl'⟩

theorem baseChange_planeForm_periodTateMap (t : Additive (adelicTateModule A.toOver)) :
    (planeForm b).baseChange 𝔸ᶠ[ℤ, ℚ] (periodEquiv E (1 ⊗ₜ periodTateMap E (b 0)))
      (periodEquiv E (1 ⊗ₜ t)) = coord b (isTorsionMap_periodTateMap E).isLimit t 1 := by
  have h₀ : periodEquiv E (1 ⊗ₜ periodTateMap E (b 0)) = 1 ⊗ₜ (1 ⊗ₜ b 0) :=
    periodEquiv_baseChange E (1 ⊗ₜ b 0)
  rw [h₀, baseChange_planeForm, periodEquiv_eq E b, equivFun_torsionEquiv, coordEquiv_tmul,
    equivFun_tmul_tmul, equivFun_tmul_tmul]
  simp

/-- **The form of a polarization is an invertible multiple of the determinant form.** -/
theorem isUnit_periodValue (hp : N.IsPolarization p) {ζ : rootsOfUnityLimit (AlgebraicClosure ℂ)}
    (hζ : ∀ n : ℕ+, IsPrimitiveRoot (ζ.1 n) n) :
    IsUnit (twistEquiv hζ (periodValue N e p E b)) := by
  have := ComplementaryLemmas.isIso_homQ N hp
  obtain ⟨q, g, hg⟩ := WeilPairing.exists_eq_smul_tmul (M := HomGroup N.dual.toOver A.toOver)
    (inv (N.homQ p))
  let x := (periodTateMap E (b 0)).toMul
  let G : adelicTateModule N.dual.toOver →* adelicTateModule A.toOver :=
    adelicTateModule.map (IsMonHom.monoidHom g.hom (geometricPointOver ℂ))
  have h₁ (y : adelicTateModule N.dual.toOver) :
      e.toLinearMap (1 ⊗ₜ .ofMul x) (1 ⊗ₜ .ofMul y) =
        q • N.polarizationForm e p (1 ⊗ₜ .ofMul x) (1 ⊗ₜ .ofMul (G y)) := by
    have h : IsogenyCategory.tateMap (inv (N.homQ p)) (1 ⊗ₜ .ofMul y) =
        q • (1 ⊗ₜ .ofMul (G y)) := by
      rw [hg, ← WeilPairing.tmul_eq_smul, WeilPairing.tateMap_tmul]
      rfl
    rw [← map_smul, ← h, WeilPairing.polarizationForm_apply, ← LinearMap.comp_apply
      (IsogenyCategory.tateMap (N.homQ p)), ← WeilPairing.tateMap_comp, IsIso.inv_hom_id,
      WeilPairing.tateMap_id, LinearMap.id_apply]
  let ω := twistEquiv hζ (periodValue N e p E b)
  have h₂ : ∃ s ∈ integralSubring, (q • ω) * s = 1 := exists_mul_eq_one fun n => by
    obtain ⟨z, hz, hz'⟩ := WeilPairing.exists_dualValue_eq N.isDual N.isTensorLaw n.ne_zero
      (WeilPairing.adelicTateModule_pow_eq_one x n)
      (dvd_of_periodTateMap_pow_eq_one E b 0 n) (hζ n).pow_eq_one
    obtain ⟨y, hy₁, hy, rfl⟩ := WeilPairing.exists_compatible_system
      (fun n hn => WeilPairing.exists_geometricPoint_pow_eq (A := N.dual.toOver) hn) hz
    let y' : adelicTateModule N.dual.toOver := ⟨y, hy₁, hy⟩
    refine ⟨coord b (isTorsionMap_periodTateMap E).isLimit (.ofMul (G y')) 1, coord_mem _ _ _ _, ?_⟩
    have h₃ := twistEquiv_sub_mem hζ (ξ := WeilPairing.tatePairing N.isDual N.isTensorLaw x y')
      (n := n) (m := 1) (hz'.trans (zpow_one _).symm)
    have h₄ : e.toLinearMap (1 ⊗ₜ .ofMul x) (1 ⊗ₜ .ofMul y') =
        1 ⊗ₜ .ofMul (WeilPairing.tatePairing N.isDual N.isTensorLaw x y') := by
      rw [WeilPairing.toLinearMap_eq, WeilPairing.rationalPairing_tmul_tmul, _root_.one_mul]
    rw [← h₄, h₁, map_smul, twistEquiv_polarizationForm N e p E b hζ] at h₃
    refine (congrArg (· ∈ multiples n) ?_).mp h₃
    rw [Int.cast_one, smul_mul_assoc]
    exact congrArg (q • (ω * ·) - 1) (baseChange_planeForm_periodTateMap E b (.ofMul (G y')))
  obtain ⟨s, -, hs⟩ := h₂
  exact IsUnit.of_mul_eq_one (q • s) (by rw [mul_smul_comm, ← smul_mul_assoc, hs])

/-- The form of an effective polarization is an integral multiple of the determinant form, for a
suitable identification of `Ẑ(1)` with `Ẑ`. -/
theorem exists_eq_natCast_smul_planeForm {c : N.carrier} (hc : N.IsEffectivePolarization c) :
    ∃ d : ℕ, d ≠ 0 ∧ ∃ ε : AdelicTwist ℂ ≃ₗ[ℚ] 𝔸ᶠ[ℤ, ℚ],
      (∀ z, (∃ ξ, 1 ⊗ₜ ξ = z) ↔ ε z ∈ integralSubring) ∧
      ∀ x y, ε (N.polarizationForm e (1 ⊗ₜ c) x y) =
        ((d : ℚ) • planeForm b).baseChange 𝔸ᶠ[ℤ, ℚ] (periodEquiv E x) (periodEquiv E y) := by
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot (AlgebraicClosure ℂ)
  have hp : N.IsPolarization (1 ⊗ₜ c) := by
    obtain ⟨n, hn, h⟩ := hc
    exact ⟨n, hn, _, h, (TensorProduct.tmul_smul n (1 : ℚ) c).symm⟩
  let ω := twistEquiv hζ (periodValue N e (1 ⊗ₜ c) E b)
  have hω : ω ∈ integralSubring := (exists_tmul_eq_iff_twistEquiv hζ _).1
    ⟨_, (WeilPairing.polarizationForm_tmul_tmul N c e).symm⟩
  obtain ⟨d, hd, u, hu, v, hv, huv, hω'⟩ :=
    exists_eq_natCast_mul hω (isUnit_periodValue N e E b hp hζ)
  refine ⟨d, hd, (twistEquiv hζ).trans
    (DistribMulAction.toLinearEquiv ℚ 𝔸ᶠ[ℤ, ℚ] (⟨v, u, by rw [mul_comm, huv], huv⟩ : 𝔸ᶠ[ℤ, ℚ]ˣ)),
    fun z => (exists_tmul_eq_iff_twistEquiv hζ z).trans ⟨fun h => mul_mem hv h, fun h => ?_⟩,
    fun x y => ?_⟩
  · have h' : u * (v * twistEquiv hζ z) ∈ integralSubring := mul_mem hu h
    rw [← _root_.mul_assoc, huv, _root_.one_mul] at h'
    exact h'
  · change v * twistEquiv hζ (N.polarizationForm e (1 ⊗ₜ c) x y) = _
    rw [twistEquiv_polarizationForm N e _ E b hζ, baseChange_smul, Algebra.smul_def, map_natCast]
    change v * (ω * _) = _
    rw [hω']
    linear_combination d * (planeForm b).baseChange 𝔸ᶠ[ℤ, ℚ] (periodEquiv E x) (periodEquiv E y) *
      huv

end ComplementaryLemmas.RationalHomology
