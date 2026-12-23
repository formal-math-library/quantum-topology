import Canon.Lemmas.ComplementaryLemmas.WeilPairing.Alternating
import Canon.Lemmas.ComplementaryLemmas.WeilPairing.Functoriality

/-!
# The pairings of line bundles are alternating

For a line bundle `L` on an abelian variety `A` with `φ_L : A → A^∨`, `φ_L(x) = t_x^*L ⊗ L⁻¹`, the
pairing `e(x, φ_L(y))` of the Tate modules of `A` is alternating.

## Main results

* `ComplementaryLemmas.WeilPairing.pointClass_comp_of_eq`: the line bundle given by `φ_L(x)`.
* `ComplementaryLemmas.WeilPairing.tatePairing_self`: the pairing of the adelic Tate modules is
  alternating.
* `ComplementaryLemmas.WeilPairing.isAlt_rationalPairing`: the rational pairing is alternating.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  AlgebraicGeometry.Scheme
open scoped TensorProduct

noncomputable section

namespace ComplementaryLemmas.WeilPairing

variable {K : Type u} [Field K] {A B : Over (Spec (CommRingCat.of K))} [GrpObj A]
  {P : RigidifiedLineBundle η[A] B} {φ : A ⟶ B} {c : A.left.LineClass}

/-- The line bundle given by `φ_L(x)` is `t_x^*L ⊗ L⁻¹`, up to the inverse image of `x^*L`. -/
theorem pointClass_comp_of_eq (hφ : LineClass.along μ[A] c =
      LineClass.along (A ◁ φ) (LineClass.mk P.bundle.1 P.bundle.2) *
        (LineClass.along (fst A A) c * LineClass.along (snd A A) c))
    {S : Over (Spec (CommRingCat.of K))} (x : S ⟶ A) (hx : LineClass.along x c = 1) :
    pointClass P (x ≫ φ) = LineClass.along (translate x) (LineClass.along (fst A S) c) /
      LineClass.along (fst A S) c := by
  have h := congrArg (LineClass.along (A ◁ x)) hφ
  rw [LineClass.along_mul, LineClass.along_mul, LineClass.along_along, LineClass.along_along,
    LineClass.along_along, LineClass.along_along, whiskerLeft_fst, whiskerLeft_snd,
    ← LineClass.along_along (snd A S), hx, LineClass.along_one, _root_.mul_one] at h
  have h₁ : A ◁ x ≫ μ[A] = translate x ≫ fst A S := by
    rw [mul_eq_mul, comp_mul, whiskerLeft_fst, whiskerLeft_snd, translate_fst]
  have h₂ : A ◁ x ≫ A ◁ φ = lift (fst A S) (snd A S ≫ x ≫ φ) := by
    ext1 <;> simp
  rw [LineClass.along_along, ← h₁, h, h₂, mul_div_cancel_right]
  rfl

variable [IsAbelianVariety A] [GrpObj B] [IsAbelianVariety B] [IsCommMonObj A] [IsCommMonObj B]
  (hP : IsDualAbelianVariety A B P) (hT : P.IsTensorLaw)

/-- **The pairing of a line bundle is alternating**: `e(x, φ_L(x)) = 1`. -/
theorem tatePairing_self [IsMonHom φ] (hφ : LineClass.along μ[A] c =
      LineClass.along (A ◁ φ) (LineClass.mk P.bundle.1 P.bundle.2) *
        (LineClass.along (fst A A) c * LineClass.along (snd A A) c)) (x : adelicTateModule A) :
    tatePairing hP hT x (adelicTateModule.map (IsMonHom.monoidHom φ (geometricPointOver K)) x) =
      1 := by
  refine Subtype.ext (funext fun n => ?_)
  have hx := adelicTateModule_pow_eq_one x n
  have hy : (x.1 n ≫ φ) ^ (n : ℕ) = 1 :=
    adelicTateModule_pow_eq_one (adelicTateModule.map (IsMonHom.monoidHom φ _) x) n
  have : Subsingleton (geometricPointOver K).left :=
    inferInstanceAs (Subsingleton (PrimeSpectrum (AlgebraicClosure K)))
  have h := pointClass_comp_of_eq hφ (x.1 n) (LineClass.eq_one_of_subsingleton _)
  have hc := along_power_pointClass hP hT hy
  change dualValue hP hT hx hy = 1
  rw [dualValue, value_congr rfl rfl hx hx h hc (by rw [← h, hc]), value_translate_div
    hasBaseFunctions_geometricPoint n.ne_zero (x.2.2 n n) hx, map_one]

/-- **The rational pairing of a line bundle is alternating.** -/
theorem isAlt_rationalPairing [IsMonHom φ] (hφ : LineClass.along μ[A] c =
      LineClass.along (A ◁ φ) (LineClass.mk P.bundle.1 P.bundle.2) *
        (LineClass.along (fst A A) c * LineClass.along (snd A A) c)) :
    ((rationalPairing hP hT).compl₂ (rationalAdelicTateModule.map (adelicTateModule.map
      (IsMonHom.monoidHom φ (geometricPointOver K))))).IsAlt := by
  let e := (rationalPairing hP hT).compl₂ (rationalAdelicTateModule.map (adelicTateModule.map
    (IsMonHom.monoidHom φ (geometricPointOver K))))
  let f : adelicTateModule A →* adelicTateModule B :=
    adelicTateModule.map (IsMonHom.monoidHom φ (geometricPointOver K))
  have he (x y : adelicTateModule A) : e (1 ⊗ₜ .ofMul x) (1 ⊗ₜ .ofMul y) =
      (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (tatePairing hP hT x (f y)) :=
    (rationalPairing_tmul_tmul hP hT 1 1 x (f y)).trans (by rw [_root_.one_mul])
  have h₀ (x : adelicTateModule A) : tatePairing hP hT x (f x) = 1 := tatePairing_self hP hT hφ x
  have h₁ (x y : adelicTateModule A) :
      tatePairing hP hT x (f y) * tatePairing hP hT y (f x) = 1 := by
    have h := h₀ (x * y)
    rwa [map_mul, map_mul, MonoidHom.mul_apply, map_mul, map_mul, h₀, h₀, _root_.one_mul,
      _root_.mul_one] at h
  have h : e + e.flip = 0 := rational_bilinear_ext fun x y => by
    change e (1 ⊗ₜ .ofMul x.toMul) (1 ⊗ₜ .ofMul y.toMul) +
      e (1 ⊗ₜ .ofMul y.toMul) (1 ⊗ₜ .ofMul x.toMul) = 0
    rw [he, he, ← TensorProduct.tmul_add, ← ofMul_mul, h₁, ofMul_one, TensorProduct.tmul_zero]
  intro x
  have hx : e x x + e x x = 0 := LinearMap.congr_fun₂ h x x
  rw [← two_smul ℚ] at hx
  exact (smul_eq_zero.1 hx).resolve_left two_ne_zero

end ComplementaryLemmas.WeilPairing
