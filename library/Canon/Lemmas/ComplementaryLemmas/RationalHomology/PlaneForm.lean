import Canon.Lemmas.ComplementaryLemmas.RationalHomology.Twist

/-!
# Alternating pairings on a lattice of rank two in the finite adeles

Let `T` be the lattice `Ẑ ⊗ Λ` of compatible systems of elements of finite order of a group, with
`Λ` a free abelian group of rank two. Every alternating pairing of `T` with values in the compatible
systems of roots of unity is a multiple of the determinant.

## Main definitions and results

* `ComplementaryLemmas.RationalHomology.planeForm`: the determinant form of `ℚ ⊗ Λ`.
* `ComplementaryLemmas.RationalHomology.twistEquiv_bilinear`: an alternating pairing is a multiple of the
  determinant form.
-/

open IsDedekindDomain FiniteAdeleRing
open scoped TensorProduct

noncomputable section

namespace ComplementaryLemmas.RationalHomology

theorem mul_mem_multiples {n : ℕ} {a s : 𝔸ᶠ[ℤ, ℚ]} (ha : a ∈ multiples n)
    (hs : s ∈ integralSubring) : a * s ∈ multiples n := by
  obtain ⟨b, hb, rfl⟩ := ha
  exact ⟨b * s, integralSubring.mul_mem hb hs, by simp [mul_assoc]⟩

variable {K : Type} [Field K] {ζ : rootsOfUnityLimit (AlgebraicClosure K)}
  (hζ : ∀ n : ℕ+, IsPrimitiveRoot (ζ.1 n) n) {Λ : Type} {G : Type*} [AddCommGroup Λ] [CommGroup G]
  {T : Subgroup (ℕ+ → G)} {f : Λ →+ Additive T} (hf : IsTorsionMap f)
  (b : Module.Basis (Fin 2) ℤ Λ) {F : T →* T →* rootsOfUnityLimit (AlgebraicClosure K)}

/-- An alternating pairing on a free abelian group of rank two is a power of the determinant. -/
theorem pairing_eq_zpow (hF : ∀ x, F x x = 1) (l m : Λ) : F (f l).toMul (f m).toMul =
    F (f (b 0)).toMul (f (b 1)).toMul ^ (b.repr l 0 * b.repr m 1 - b.repr l 1 * b.repr m 0) := by
  have hl (l : Λ) : (f l).toMul =
      (f (b 0)).toMul ^ b.repr l 0 * (f (b 1)).toMul ^ b.repr l 1 := by
    conv_lhs => rw [← b.sum_repr l, Fin.sum_univ_two, map_add, map_zsmul, map_zsmul]
    rfl
  have hvu (u v : T) : F v u = (F u v)⁻¹ := by
    have h := hF (u * v)
    simp only [map_mul, MonoidHom.mul_apply, hF, one_mul, mul_one] at h
    exact eq_inv_of_mul_eq_one_left h
  rw [hl l, hl m]
  simp only [map_mul, map_zpow, MonoidHom.mul_apply, MonoidHom.zpow_apply, hF, one_zpow, one_mul,
    mul_one, hvu (f (b 0)).toMul (f (b 1)).toMul]
  rw [inv_zpow', ← zpow_mul, ← zpow_mul, ← zpow_add]
  congr 1
  ring

/-- An alternating pairing on `Ẑ²` is a multiple of the determinant. -/
theorem twistEquiv_pairing (hF : ∀ x, F x x = 1)
    (hF' : ∀ (n : ℕ+) (x x' y y' : T), x.1 n = x'.1 n → y.1 n = y'.1 n →
      (F x y).1 n = (F x' y').1 n) (x y : T) :
    twistEquiv hζ (1 ⊗ₜ .ofMul (F x y)) =
      twistEquiv hζ (1 ⊗ₜ .ofMul (F (f (b 0)).toMul (f (b 1)).toMul)) *
        (coord b hf.isLimit (.ofMul x) 0 * coord b hf.isLimit (.ofMul y) 1 -
          coord b hf.isLimit (.ofMul x) 1 * coord b hf.isLimit (.ofMul y) 0) := by
  let w := F (f (b 0)).toMul (f (b 1)).toMul
  have hw (n : ℕ+) : ∃ o : ℤ, w.1 n = ζ.1 n ^ o := by
    obtain ⟨i, -, hi⟩ := (hζ n).eq_pow_of_mem_rootsOfUnity (w.2.1 n)
    exact ⟨i, by rw [zpow_natCast, hi]⟩
  choose o ho using hw
  let r (n : ℕ+) (x : T) : Λ := representative f n (.ofMul x)
  have hr (n : ℕ+) (x : T) : x.1 n = (f (r n x)).toMul.1 n :=
    (hf.apply_representative n (.ofMul x)).symm
  let d (n : ℕ+) : ℤ := b.repr (r n x) 0 * b.repr (r n y) 1 - b.repr (r n x) 1 * b.repr (r n y) 0
  have hmem (x : T) (i : Fin 2) := coord_mem b hf.isLimit (.ofMul x) i
  refine eq_of_forall_sub_mem (m := fun n => o n * d n) (fun n => ?_) fun n => ?_
  · refine twistEquiv_sub_mem hζ ?_
    rw [hF' n x _ y _ (hr n x) (hr n y), pairing_eq_zpow b hF, zpow_mul, ← ho]
    rfl
  · have h₁ (x : T) (i : Fin 2) := coord_sub_repr_mem b hf (t := .ofMul x) (hr n x) i
    have h₂ := mul_mem_multiples (twistEquiv_sub_mem hζ (ho n)) (sub_mem
      (mul_mem (hmem x 0) (hmem y 1)) (mul_mem (hmem x 1) (hmem y 0)))
    have hi (j : ℤ) : (j : 𝔸ᶠ[ℤ, ℚ]) ∈ integralSubring := intCast_mem _ j
    have h₃ := mul_mem_multiples (sub_mem
      (add_mem (mul_mem_multiples (h₁ x 0) (hmem y 1)) (mul_mem_multiples (h₁ y 1)
        (hi (b.repr (r n x) 0))))
      (add_mem (mul_mem_multiples (h₁ x 1) (hmem y 0)) (mul_mem_multiples (h₁ y 0)
        (hi (b.repr (r n x) 1))))) (hi (o n))
    refine (congrArg (· ∈ multiples n) ?_).mp (add_mem h₂ h₃)
    simp only [d]
    push_cast
    ring

/-- The determinant form of `ℚ ⊗ Λ`. -/
def planeForm : LinearMap.BilinForm ℚ (ℚ ⊗[ℤ] Λ) :=
  ((b.baseChange ℚ).coord 0).smulRight ((b.baseChange ℚ).coord 1) -
    ((b.baseChange ℚ).coord 1).smulRight ((b.baseChange ℚ).coord 0)

theorem planeForm_apply (x y : ℚ ⊗[ℤ] Λ) : planeForm b x y =
    (b.baseChange ℚ).repr x 0 * (b.baseChange ℚ).repr y 1 -
      (b.baseChange ℚ).repr x 1 * (b.baseChange ℚ).repr y 0 :=
  rfl

theorem eq_zero_of_planeForm_eq_zero {y : ℚ ⊗[ℤ] Λ} (hy : ∀ x, planeForm b x y = 0) : y = 0 := by
  let B := b.baseChange ℚ
  have h₀ := hy (B 0)
  have h₁ := hy (B 1)
  rw [planeForm_apply] at h₀ h₁
  refine B.repr.injective (Finsupp.ext fun i => ?_)
  fin_cases i
  · simpa [B] using h₁
  · simpa [B] using h₀

/-- A square root of `-1` is antisymmetric for the determinant form. -/
theorem planeForm_apply_left {u : Module.End ℚ (ℚ ⊗[ℤ] Λ)} (hu : u * u = -1) (x y : ℚ ⊗[ℤ] Λ) :
    planeForm b (u x) y = -planeForm b x (u y) := by
  let B := b.baseChange ℚ
  let M := LinearMap.toMatrix B B u
  have hM : M * M = -1 := by
    rw [← LinearMap.toMatrix_mul, hu, map_neg, LinearMap.toMatrix_one]
  have e (i j : Fin 2) := congrFun (congrFun hM i) j
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at e
  have e00 : M 0 0 * M 0 0 + M 0 1 * M 1 0 = -1 := by simpa using e 0 0
  have e01 : M 0 0 * M 0 1 + M 0 1 * M 1 1 = 0 := by simpa using e 0 1
  have ht : M 0 0 + M 1 1 = 0 := by
    by_contra h
    have h1 : M 0 1 * (M 0 0 + M 1 1) = 0 := by linear_combination e01
    have h2 : M 0 1 = 0 := (mul_eq_zero.1 h1).resolve_right h
    rw [h2] at e00
    nlinarith [mul_self_nonneg (M 0 0)]
  have hr (x : ℚ ⊗[ℤ] Λ) (i : Fin 2) :
      B.repr (u x) i = M i 0 * B.repr x 0 + M i 1 * B.repr x 1 := by
    rw [← LinearMap.toMatrix_mulVec_repr B B u x]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, M]
  rw [planeForm_apply, planeForm_apply]
  change B.repr (u x) 0 * B.repr y 1 - B.repr (u x) 1 * B.repr y 0 =
    -(B.repr x 0 * B.repr (u y) 1 - B.repr x 1 * B.repr (u y) 0)
  rw [hr, hr, hr, hr]
  linear_combination (B.repr x 0 * B.repr y 1 - B.repr x 1 * B.repr y 0) * ht

theorem baseChange_smul {A V : Type*} [CommRing A] [Algebra ℚ A] [AddCommGroup V] [Module ℚ V]
    (q : ℚ) (B : LinearMap.BilinForm ℚ V) (x y : A ⊗[ℚ] V) :
    (q • B).baseChange A x y = q • B.baseChange A x y := by
  have h : (q • B).baseChange A = algebraMap ℚ A q • B.baseChange A := by
    ext
    simp [Algebra.smul_def]
  rw [h, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, Algebra.smul_def]

theorem baseChange_planeForm (x y : 𝔸ᶠ[ℤ, ℚ] ⊗[ℚ] (ℚ ⊗[ℤ] Λ)) :
    (planeForm b).baseChange 𝔸ᶠ[ℤ, ℚ] x y =
      (adelicBasis b).equivFun x 0 * (adelicBasis b).equivFun y 1 -
        (adelicBasis b).equivFun x 1 * (adelicBasis b).equivFun y 0 := by
  have h : (planeForm b).baseChange 𝔸ᶠ[ℤ, ℚ] =
      ((adelicBasis b).coord 0).smulRight ((adelicBasis b).coord 1) -
        ((adelicBasis b).coord 1).smulRight ((adelicBasis b).coord 0) := by
    refine (adelicBasis b).ext fun i => (adelicBasis b).ext fun j => ?_
    have hi (i : Fin 2) : adelicBasis b i = 1 ⊗ₜ b.baseChange ℚ i :=
      Module.Basis.baseChange_apply ..
    rw [hi i, hi j, LinearMap.BilinForm.baseChange_tmul, ← hi, ← hi]
    fin_cases i <;> fin_cases j <;> simp [planeForm_apply]
  rw [h]
  rfl

theorem equivFun_torsionEquiv (x : ℚ ⊗[ℤ] Additive T) :
    (adelicBasis b).equivFun (torsionEquiv b hf x) = coordEquiv b hf.isLimit x :=
  (adelicBasis b).equivFun.apply_symm_apply _

/-- **An alternating pairing is a multiple of the determinant form.** -/
theorem twistEquiv_bilinear (hF : ∀ x, F x x = 1)
    (hF' : ∀ (n : ℕ+) (x x' y y' : T), x.1 n = x'.1 n → y.1 n = y'.1 n →
      (F x y).1 n = (F x' y').1 n)
    {Q : ℚ ⊗[ℤ] Additive T →ₗ[ℚ] ℚ ⊗[ℤ] Additive T →ₗ[ℚ] AdelicTwist K}
    (hQ : ∀ x y : T, Q (1 ⊗ₜ .ofMul x) (1 ⊗ₜ .ofMul y) = 1 ⊗ₜ .ofMul (F x y))
    (x y : ℚ ⊗[ℤ] Additive T) :
    twistEquiv hζ (Q x y) = twistEquiv hζ (Q (1 ⊗ₜ f (b 0)) (1 ⊗ₜ f (b 1))) *
      (planeForm b).baseChange 𝔸ᶠ[ℤ, ℚ] (torsionEquiv b hf x) (torsionEquiv b hf y) := by
  rw [baseChange_planeForm, equivFun_torsionEquiv, equivFun_torsionEquiv]
  obtain ⟨q, t, rfl⟩ := WeilPairing.exists_eq_smul_tmul x
  obtain ⟨r, u, rfl⟩ := WeilPairing.exists_eq_smul_tmul y
  have h := twistEquiv_pairing hζ hf b hF hF' t.toMul u.toMul
  rw [← hQ, ← hQ] at h
  change twistEquiv hζ (Q (1 ⊗ₜ t) (1 ⊗ₜ u)) =
    twistEquiv hζ (Q (1 ⊗ₜ f (b 0)) (1 ⊗ₜ f (b 1))) * _ at h
  simp only [map_smul, LinearMap.smul_apply, coordEquiv_tmul, Pi.smul_apply, h, ofMul_toMul,
    Algebra.smul_def]
  ring

end ComplementaryLemmas.RationalHomology
