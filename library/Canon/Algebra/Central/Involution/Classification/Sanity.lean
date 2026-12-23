import Canon.Algebra.Central.Involution.Classification
import Canon.NumberTheory.ClassFieldTheory.GlobalInvariant
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.Central.Defs
import Mathlib.Algebra.Quaternion
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

open Module Quaternion

universe u

namespace InvolutionClassificationSanity

/-- The transpose is an involution of the `ℚ`-algebra `M₂(ℚ)`. Catches a definition
asking for an automorphism (`σ (a b) = σ a * σ b`) instead of an anti-automorphism.
Catalogue: nt-def-involution-of-an-algebra. -/
theorem transpose_algInvo : ∃ σ : AlgInvo ℚ (Matrix (Fin 2) (Fin 2) ℚ), ∀ x, σ x = x.transpose :=
  ⟨{ toFun := Matrix.transpose
     map_add' := Matrix.transpose_add
     map_smul' := fun c x => Matrix.transpose_smul c x
     map_mul_rev' := Matrix.transpose_mul
     involutive' := Matrix.transpose_transpose }, fun _ => rfl⟩

/-- The identity is an involution of every commutative `k`-algebra. Catches a
definition that excludes the trivial involution (`σ ≠ id`, or order exactly `2`).
Catalogue: nt-def-involution-of-an-algebra. -/
theorem id_algInvo (k A : Type*) [CommRing k] [CommRing A] [Algebra k A] :
    ∃ σ : AlgInvo k A, ∀ x, σ x = x :=
  ⟨{ toLinearMap := LinearMap.id
     map_mul_rev' := fun a b => mul_comm a b
     involutive' := fun _ => rfl }, fun _ => rfl⟩

/-- Non-instance: complex conjugation is not an involution of the `ℂ`-algebra `ℂ` (it is not
`ℂ`-linear). Catches a definition that drops `k`-linearity (an additive or `ℝ`-linear map).
Catalogue: nt-def-involution-of-an-algebra. -/
theorem conj_not_algInvo_complex : ¬ ∃ σ : AlgInvo ℂ ℂ, ∀ z, σ z = starRingEnd ℂ z := by
  rintro ⟨σ, hσ⟩
  have h1 : σ (Complex.I • 1) = Complex.I • σ 1 := map_smul σ.toLinearMap Complex.I 1
  rw [hσ, hσ] at h1
  norm_num [Complex.ext_iff] at h1

/-- Characterisation: every involution fixes `1`. Catches a definition that drops
involutivity (the zero map would qualify, and sends `1` to `0`).
Catalogue: nt-def-involution-of-an-algebra. -/
theorem algInvo_map_one {k B : Type*} [CommSemiring k] [Semiring B] [Algebra k B]
    (σ : AlgInvo k B) : σ 1 = 1 := by
  have h : σ (σ 1 * 1) = σ 1 * σ (σ 1) := σ.map_mul_rev' (σ 1) 1
  have h2 : σ (σ 1) = 1 := σ.involutive' 1
  rw [mul_one, h2, mul_one] at h
  exact h.symm

/-- Complex conjugation as an involution of the `ℝ`-algebra `ℂ`. -/
noncomputable def conjInvo : AlgInvo ℝ ℂ where
  toLinearMap := Complex.conjAe.toLinearMap
  map_mul_rev' a b := by
    show Complex.conjAe (a * b) = Complex.conjAe b * Complex.conjAe a
    rw [map_mul, mul_comm]
  involutive' z := by
    show Complex.conjAe (Complex.conjAe z) = z
    simp

/-- Complex conjugation, as an involution of the `ℝ`-algebra `ℂ`, is of the second kind
and not of the first kind. Catches the two kinds interchanged, in either definition.
Catalogue: nt-def-involution-of-an-algebra. -/
theorem conjInvo_isSecondKind : conjInvo.IsSecondKind ∧ ¬ conjInvo.IsFirstKind := by
  have hI : conjInvo Complex.I ≠ Complex.I := by
    show Complex.conjAe Complex.I ≠ Complex.I
    norm_num [Complex.ext_iff]
  have hmem : Complex.I ∈ Subalgebra.center ℝ ℂ := by simp [Subalgebra.center_eq_top]
  unfold AlgInvo.IsSecondKind AlgInvo.IsFirstKind IsInvolutionOfSecondKind IsInvolutionOfFirstKind
  exact ⟨⟨fun c => Complex.conjAe.commutes c, Complex.I, hmem, hI⟩, fun h => hI (h _ hmem)⟩

/-- Characterisation: every involution of the central `ℚ`-algebra `M₂(ℚ)` is of the first kind.
Catches a first kind that asks to move some central element.
Catalogue: nt-def-involution-of-an-algebra. -/
theorem matrix_algInvo_isFirstKind (σ : AlgInvo ℚ (Matrix (Fin 2) (Fin 2) ℚ)) :
    σ.IsFirstKind := by
  unfold AlgInvo.IsFirstKind IsInvolutionOfFirstKind
  intro z hz
  rw [Subalgebra.mem_center_iff] at hz
  have hz' : z ∈ Set.center (Matrix (Fin 2) (Fin 2) ℚ) := Semigroup.mem_center_iff.2 hz
  rw [Matrix.center_eq_range] at hz'
  obtain ⟨r, rfl⟩ := hz'
  show σ (Matrix.scalar (Fin 2) r) = Matrix.scalar (Fin 2) r
  rw [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal]
  show σ.toLinearMap (r • 1) = r • 1
  rw [map_smul]
  exact congrArg (r • ·) (algInvo_map_one σ)

/-- The unique involution of the zero `ℚ`-algebra `PUnit`. -/
def punitInvo : AlgInvo ℚ PUnit where
  toLinearMap := LinearMap.id
  map_mul_rev' _ _ := rfl
  involutive' _ := rfl

/-- Degenerate case: the involution of the zero algebra is of the first kind and not of the
second kind (there is no central element to move). Catches a first kind that asks to move some
central element, and a second kind that asks only to fix the centre.
Catalogue: nt-def-involution-of-an-algebra. -/
theorem punitInvo_isFirstKind : punitInvo.IsFirstKind ∧ ¬ punitInvo.IsSecondKind := by
  unfold AlgInvo.IsSecondKind AlgInvo.IsFirstKind IsInvolutionOfSecondKind IsInvolutionOfFirstKind
  exact ⟨fun _ _ => rfl, fun ⟨_, _, _, h⟩ => h rfl⟩

/-- Hamilton's quaternions are central over `ℝ`. -/
instance quaternion_isCentral : Algebra.IsCentral ℝ ℍ[ℝ] where
  out z hz := by
    rw [Subalgebra.mem_center_iff] at hz
    have e1 := (Quaternion.imJ_mul (⟨0, 1, 0, 0⟩ : ℍ[ℝ,-1,0,-1]) z).symm.trans
      ((congrArg (fun w : ℍ[ℝ] => w.imJ) (hz (⟨0, 1, 0, 0⟩ : ℍ[ℝ,-1,0,-1]))).trans
        (Quaternion.imJ_mul z (⟨0, 1, 0, 0⟩ : ℍ[ℝ,-1,0,-1])))
    have e2 := (Quaternion.imK_mul (⟨0, 1, 0, 0⟩ : ℍ[ℝ,-1,0,-1]) z).symm.trans
      ((congrArg (fun w : ℍ[ℝ] => w.imK) (hz (⟨0, 1, 0, 0⟩ : ℍ[ℝ,-1,0,-1]))).trans
        (Quaternion.imK_mul z (⟨0, 1, 0, 0⟩ : ℍ[ℝ,-1,0,-1])))
    have e3 := (Quaternion.imK_mul (⟨0, 0, 1, 0⟩ : ℍ[ℝ,-1,0,-1]) z).symm.trans
      ((congrArg (fun w : ℍ[ℝ] => w.imK) (hz (⟨0, 0, 1, 0⟩ : ℍ[ℝ,-1,0,-1]))).trans
        (Quaternion.imK_mul z (⟨0, 0, 1, 0⟩ : ℍ[ℝ,-1,0,-1])))
    norm_num at e1 e2 e3
    have hz' : algebraMap ℝ ℍ[ℝ] z.re = z := by
      apply Quaternion.ext
      · rfl
      · show (0 : ℝ) = z.imI
        linarith
      · show (0 : ℝ) = z.imJ
        linarith
      · show (0 : ℝ) = z.imK
        linarith
    exact Algebra.mem_bot.2 ⟨z.re, hz'⟩

/-- Hamilton's quaternions as a central simple `ℝ`-algebra. -/
noncomputable def quaternionCSA : CSA.{0, 0} ℝ := ⟨AlgCat.of ℝ ℍ[ℝ]⟩

/-- Test (real place): the class of Hamilton's quaternions in `Br(ℝ)` has invariant `1/2`.
The proof shows that `Mₙ(ℍ) ≃ₐ[ℝ] Mₘ(ℝ)` is impossible: it would give an injective `ℝ`-linear
map `ℍⁿ → ℝᵐ`, so `4n ≤ m`, while `4n² = m²`. Catches an invariant that does not detect the
nonsplit class (constant `0`), the branches swapped, and a wrong value such as `1/4`.
Catalogue: nt-def-hasse-invariant-3. -/
theorem archimedeanInvariant_quaternion :
    BrauerGroup.archimedeanInvariant (Quotient.mk _ quaternionCSA : BrauerGroup.{0, 0} ℝ) =
      QuotientAddGroup.mk (2⁻¹ : ℚ) := by
  rw [BrauerGroup.archimedeanInvariant, if_neg]
  intro h
  obtain ⟨n, m, hn, hm, ⟨e⟩⟩ := (Quotient.exact h : IsBrauerEquivalent quaternionCSA _)
  change Matrix (Fin n) (Fin n) ℍ[ℝ] ≃ₐ[ℝ] Matrix (Fin m) (Fin m) ℝ at e
  have hdim := e.toLinearEquiv.finrank_eq
  simp only [Module.finrank_matrix, Quaternion.finrank_eq_four, Module.finrank_self,
    Fintype.card_fin] at hdim
  let i0 : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
  let X : Matrix (Fin n) (Fin n) ℍ[ℝ] := e.symm (Matrix.single i0 i0 1)
  have heX : e X = Matrix.single i0 i0 1 := e.apply_symm_apply _
  obtain ⟨a, b, hab⟩ : ∃ a b, X a b ≠ 0 := by
    by_contra hcon
    have h0 : X = 0 := Matrix.ext fun i j => by_contra fun hij => hcon ⟨i, j, hij⟩
    have h1 := congrFun (congrFun heX i0) i0
    simp [h0] at h1
  let M : (Fin n → ℍ[ℝ]) → Matrix (Fin n) (Fin n) ℍ[ℝ] := fun q =>
    Matrix.of fun i c => if c = a then q i else 0
  have hMX : ∀ q i, (M q * X) i b = q i * X a b := by
    intro q i
    simp [M, Matrix.mul_apply]
  have hMadd : ∀ q q', M (q + q') = M q + M q' := by
    intro q q'
    refine Matrix.ext fun i c => ?_
    simp only [M, Matrix.of_apply, Matrix.add_apply, Pi.add_apply]
    split_ifs <;> simp
  have hMsmul : ∀ (s : ℝ) q, M (s • q) = s • M q := by
    intro s q
    refine Matrix.ext fun i c => ?_
    simp only [M, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply]
    split_ifs <;> simp
  let Ψ : (Fin n → ℍ[ℝ]) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun q r => e (M q * X) r i0
      map_add' := fun q q' => by
        funext r
        simp [hMadd, Matrix.add_mul]
      map_smul' := fun s q => by
        funext r
        simp [hMsmul] }
  have hinj : Function.Injective Ψ := by
    refine (injective_iff_map_eq_zero Ψ).2 fun q hq => ?_
    have hcol : ∀ r, e (M q * X) r i0 = 0 := fun r => congrFun hq r
    have hzero : e (M q * X) = 0 := by
      ext r c
      by_cases hc : c = i0
      · subst hc
        rw [Matrix.zero_apply]
        exact hcol r
      · rw [map_mul, heX, Matrix.zero_apply]
        simp [Matrix.mul_apply, Ne.symm hc]
    have hMq : M q * X = 0 := e.injective (by rw [hzero, map_zero])
    funext i
    have h1 := hMX q i
    rw [hMq, Matrix.zero_apply] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_right hab
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  simp [Module.finrank_pi_fintype, Quaternion.finrank_eq_four] at hle
  nlinarith [Nat.mul_le_mul hle hle, Nat.pos_of_ne_zero hn]

/-- Degenerate case: the trivial class `[K]` has invariant `0`, over any field. Catches the
branches swapped (the split class sent to `1/2`).
Catalogue: nt-def-hasse-invariant-3. -/
theorem archimedeanInvariant_trivial (K : Type u) [Field K] :
    BrauerGroup.archimedeanInvariant (Quotient.mk _ ⟨AlgCat.of K K⟩ : BrauerGroup.{u, u} K) =
      0 := by
  rw [BrauerGroup.archimedeanInvariant, if_pos rfl]

/-- Characterisation: every value has order dividing `2`, so the image lies in `½ℤ/ℤ`. Catches a
nonsplit value of order other than `2` (such as `1/4` or `1/3`).
Catalogue: nt-def-hasse-invariant-3. -/
theorem two_nsmul_archimedeanInvariant {K : Type u} [Field K] (x : BrauerGroup.{u, u} K) :
    2 • BrauerGroup.archimedeanInvariant x = 0 := by
  rw [BrauerGroup.archimedeanInvariant]
  split_ifs
  · exact smul_zero 2
  · rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact AddSubgroup.mem_zmultiples_iff.2 ⟨1, by norm_num⟩

end InvolutionClassificationSanity
