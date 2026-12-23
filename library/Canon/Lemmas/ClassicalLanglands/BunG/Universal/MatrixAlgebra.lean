/-
Matrices of functions with bounded poles and vanishing minors.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Sections.Vanishing
import Canon.Lemmas.ClassicalLanglands.BunG.Universal.Coefficients
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Matrices of twisted functions with vanishing minors

On a two-chart curve the pairs of matrices `(G₀, G₁)` of functions with `G₀ = tᵐ G₁` on the
overlap whose minors of a given size vanish form an affine scheme of finite type over `k`: the
coordinates of the entries, cut by the coordinates of the minors.

* `ClassicalLanglands.Picard.TwoChartCurve.IsTwistedMatrix`: the relation on the overlap.
* `ClassicalLanglands.Picard.TwoChartCurve.exists_matrixAlgebra`: the scheme.
-/

noncomputable section

open scoped TensorProduct

universe u

namespace ClassicalLanglands.Picard.TwoChartCurve

variable {k : Type u} [Field k] (C : TwoChartCurve k)

/-- Two matrices of functions on the charts that differ on the overlap by the twist `m`. -/
def IsTwistedMatrix (m : ℤ) {a : ℕ} {R : Type u} [CommRing R] [Algebra k R]
    (G₀ : Matrix (Fin a) (Fin a) (R ⊗[k] C.A₀)) (G₁ : Matrix (Fin a) (Fin a) (R ⊗[k] C.A₁)) :
    Prop :=
  ∀ i j, C.res₀ R (G₀ i j) = ↑(C.coord R ^ m) * C.res₁ R (G₁ i j)

/-- A map of parameters applied to a tensor with functions is the map on the first factor. -/
theorem rTensor_eq_map {R R' B : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
    [CommRing B] [Algebra k B] (f : R →ₐ[k] R') (z : R ⊗[k] B) :
    f.toLinearMap.rTensor B z = Algebra.TensorProduct.map f (AlgHom.id k B) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul r b => simp
  | add u v hu hv => simp only [map_add, hu, hv]

/-- Twisted matrices with vanishing minors of size `N` are represented by an algebra of finite
type. -/
theorem exists_matrixAlgebra (m : ℤ) (a N : ℕ) :
    ∃ (P : Type u) (_ : CommRing P) (_ : Algebra k P) (_ : Algebra.FinitePresentation k P)
      (G₀ : Matrix (Fin a) (Fin a) (P ⊗[k] C.A₀)) (G₁ : Matrix (Fin a) (Fin a) (P ⊗[k] C.A₁)),
      C.IsTwistedMatrix m G₀ G₁ ∧
      (∀ f g : Fin N → Fin a, (G₀.submatrix f g).det = 0 ∧ (G₁.submatrix f g).det = 0) ∧
      ∀ (R : Type u) [CommRing R] [Algebra k R] (M₀ : Matrix (Fin a) (Fin a) (R ⊗[k] C.A₀))
        (M₁ : Matrix (Fin a) (Fin a) (R ⊗[k] C.A₁)), C.IsTwistedMatrix m M₀ M₁ →
        (∀ f g : Fin N → Fin a, (M₀.submatrix f g).det = 0 ∧ (M₁.submatrix f g).det = 0) →
        ∃! φ : P →ₐ[k] R, G₀.map (Algebra.TensorProduct.map φ (AlgHom.id k C.A₀)) = M₀ ∧
          G₁.map (Algebra.TensorProduct.map φ (AlgHom.id k C.A₁)) = M₁ := by
  classical
  obtain ⟨d, x, y, hxy⟩ := C.exists_twistCoefficients m
  let S := MvPolynomial (Fin a × Fin a × Fin d) k
  let E₀ : Matrix (Fin a) (Fin a) (S ⊗[k] C.A₀) := fun i j ↦ ∑ l, MvPolynomial.X (i, j, l) ⊗ₜ x l
  let E₁ : Matrix (Fin a) (Fin a) (S ⊗[k] C.A₁) := fun i j ↦ ∑ l, MvPolynomial.X (i, j, l) ⊗ₜ y l
  choose J₀ hJ₀fg hJ₀ using fun fg : (Fin N → Fin a) × (Fin N → Fin a) ↦
    Module.exists_vanishingIdeal (A := k) (W := C.A₀) (B := S) (E₀.submatrix fg.1 fg.2).det
  choose J₁ hJ₁fg hJ₁ using fun fg : (Fin N → Fin a) × (Fin N → Fin a) ↦
    Module.exists_vanishingIdeal (A := k) (W := C.A₁) (B := S) (E₁.submatrix fg.1 fg.2).det
  let J : Ideal S := ⨆ fg, J₀ fg ⊔ J₁ fg
  have hJ : J.FG := Submodule.fg_iSup _ fun fg ↦ Submodule.FG.sup (hJ₀fg fg) (hJ₁fg fg)
  have : Algebra.FinitePresentation k (S ⧸ J) := Algebra.FinitePresentation.quotient hJ
  let π : S →ₐ[k] S ⧸ J := Ideal.Quotient.mkₐ k J
  have hE₀ : ∀ (R : Type u) [CommRing R] [Algebra k R] (φ : S →ₐ[k] R) (i j : Fin a),
      Algebra.TensorProduct.map φ (AlgHom.id k C.A₀) (E₀ i j) =
        ∑ l, φ (MvPolynomial.X (i, j, l)) ⊗ₜ x l := fun R _ _ φ i j ↦ by simp [E₀]
  have hE₁ : ∀ (R : Type u) [CommRing R] [Algebra k R] (φ : S →ₐ[k] R) (i j : Fin a),
      Algebra.TensorProduct.map φ (AlgHom.id k C.A₁) (E₁ i j) =
        ∑ l, φ (MvPolynomial.X (i, j, l)) ⊗ₜ y l := fun R _ _ φ i j ↦ by simp [E₁]
  have hminor : ∀ (R : Type u) [CommRing R] [Algebra k R] (φ : S →ₐ[k] R),
      (∀ f g : Fin N → Fin a,
        ((E₀.map (Algebra.TensorProduct.map φ (AlgHom.id k C.A₀))).submatrix f g).det = 0 ∧
        ((E₁.map (Algebra.TensorProduct.map φ (AlgHom.id k C.A₁))).submatrix f g).det = 0) ↔
      ∀ z ∈ J, φ z = 0 := by
    intro R _ _ φ
    have hdet : ∀ {B : Type u} [CommRing B] [Algebra k B]
        (M : Matrix (Fin a) (Fin a) (S ⊗[k] B)) (f g : Fin N → Fin a),
        ((M.map (Algebra.TensorProduct.map φ (AlgHom.id k B))).submatrix f g).det =
          φ.toLinearMap.rTensor B (M.submatrix f g).det := fun M f g ↦ by
      rw [rTensor_eq_map, AlgHom.map_det]
      rfl
    simp only [hdet, fun f g ↦ hJ₀ (f, g) R φ, fun f g ↦ hJ₁ (f, g) R φ]
    refine ⟨fun h z hz ↦ ?_, fun h f g ↦ ⟨fun z hz ↦ h z ?_, fun z hz ↦ h z ?_⟩⟩
    · exact (iSup_le fun fg ↦ sup_le (fun z hz ↦ (h fg.1 fg.2).1 z hz)
        fun z hz ↦ (h fg.1 fg.2).2 z hz : J ≤ RingHom.ker φ.toRingHom) hz
    · exact Submodule.mem_iSup_of_mem (f, g) (Submodule.mem_sup_left hz)
    · exact Submodule.mem_iSup_of_mem (f, g) (Submodule.mem_sup_right hz)
  refine ⟨S ⧸ J, inferInstance, inferInstance, inferInstance,
    E₀.map (Algebra.TensorProduct.map π (AlgHom.id k C.A₀)),
    E₁.map (Algebra.TensorProduct.map π (AlgHom.id k C.A₁)), fun i j ↦ ?_,
    (hminor _ π).2 fun z hz ↦ Ideal.Quotient.eq_zero_iff_mem.2 hz, fun R _ _ M₀ M₁ hM hMN ↦ ?_⟩
  · simp only [Matrix.map_apply, hE₀, hE₁, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have h := congrArg (fun z ↦ (π (MvPolynomial.X (i, j, l)) ⊗ₜ[k] (1 : C.A)) * z)
      ((hxy (S ⧸ J)).1 l)
    simp only [Algebra.TensorProduct.map_tmul, C.coord_zpow, Algebra.TensorProduct.tmul_mul_tmul,
      AlgHom.coe_id, id_eq, mul_one, one_mul] at h ⊢
    exact h
  · choose r hr hru using fun ij : Fin a × Fin a ↦ (hxy R).2 _ _ (hM ij.1 ij.2)
    let φ : S →ₐ[k] R := MvPolynomial.aeval fun q ↦ r (q.1, q.2.1) q.2.2
    have h₀ : E₀.map (Algebra.TensorProduct.map φ (AlgHom.id k C.A₀)) = M₀ :=
      Matrix.ext fun i j ↦ by
        rw [Matrix.map_apply, hE₀, ← (hr (i, j)).1]
        exact Finset.sum_congr rfl fun l _ ↦
          congrArg (· ⊗ₜ[k] x l) (MvPolynomial.aeval_X _ (i, j, l))
    have h₁ : E₁.map (Algebra.TensorProduct.map φ (AlgHom.id k C.A₁)) = M₁ :=
      Matrix.ext fun i j ↦ by
        rw [Matrix.map_apply, hE₁, ← (hr (i, j)).2]
        exact Finset.sum_congr rfl fun l _ ↦
          congrArg (· ⊗ₜ[k] y l) (MvPolynomial.aeval_X _ (i, j, l))
    have hker : ∀ z ∈ J, φ z = 0 := (hminor R φ).1 fun f g ↦ by rw [h₀, h₁]; exact hMN f g
    have hmap : ∀ {B : Type u} [CommRing B] [Algebra k B] (ψ : (S ⧸ J) →ₐ[k] R)
        (M : Matrix (Fin a) (Fin a) (S ⊗[k] B)),
        (M.map (Algebra.TensorProduct.map π (AlgHom.id k B))).map
            (Algebra.TensorProduct.map ψ (AlgHom.id k B)) =
          M.map (Algebra.TensorProduct.map (ψ.comp π) (AlgHom.id k B)) := fun ψ M ↦
      Matrix.ext fun i j ↦ by
        rw [Matrix.map_apply, Matrix.map_apply, Matrix.map_apply, ← AlgHom.comp_apply,
          ← Algebra.TensorProduct.map_comp, AlgHom.comp_id]
    refine ⟨Ideal.Quotient.liftₐ J φ hker,
      ⟨(hmap _ E₀).trans (by rw [Ideal.Quotient.liftₐ_comp]; exact h₀),
        (hmap _ E₁).trans (by rw [Ideal.Quotient.liftₐ_comp]; exact h₁)⟩, fun ψ hψ ↦ ?_⟩
    refine Ideal.Quotient.algHom_ext k ?_
    rw [Ideal.Quotient.liftₐ_comp]
    refine MvPolynomial.algHom_ext fun q ↦ ?_
    obtain ⟨i, j, l⟩ := q
    have e := hru (i, j) (fun l ↦ ψ (π (MvPolynomial.X (i, j, l)))) ⟨by
      rw [← hψ.1, hmap, Matrix.map_apply, hE₀]; rfl, by
      rw [← hψ.2, hmap, Matrix.map_apply, hE₁]; rfl⟩
    simpa [φ, π] using congrFun e l

end ClassicalLanglands.Picard.TwoChartCurve
