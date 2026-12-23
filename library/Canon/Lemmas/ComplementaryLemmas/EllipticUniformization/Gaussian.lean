/-
The complex elliptic curve with complex multiplication by the Gaussian numbers.
-/
import Canon.Lemmas.ComplementaryLemmas.EllipticUniformization.Homology
import Canon.Lemmas.ComplementaryLemmas.NeronSeveri.EllipticMultiplication
import Canon.Lemmas.ComplementaryLemmas.RationalHomology.Faithful
import Mathlib.Algebra.QuadraticAlgebra.Basic

/-!
# Complex multiplication by the Gaussian numbers

The elliptic curve of the lattice `ℤ + ℤi` has the endomorphism `(x, y) ↦ (-x, iy)` with square
`-1`. So the Gaussian numbers `ℚ(i)` act on it up to isogeny, and on its rational homology.

* `ComplementaryLemmas.EllipticUniformization.gaussianAction`: the action of `ℚ(i)`.
* `ComplementaryLemmas.EllipticUniformization.rosati_gaussianAction`: the Rosati involution of the curve is
  the complex conjugation of `ℚ(i)`.
-/

open CategoryTheory AlgebraicGeometry
open ComplementaryLemmas.NeronSeveri ComplementaryLemmas.Homology ComplementaryLemmas.RationalHomology
open scoped TensorProduct

noncomputable section

namespace ComplementaryLemmas.EllipticUniformization

/-- The lattice `ℤ + ℤi`. -/
def gaussianPeriods : PeriodPair where
  ω₁ := 1
  ω₂ := Complex.I
  indep := Complex.coe_basisOneI ▸ Complex.basisOneI.linearIndependent

/-- The elliptic curve of `ℤ + ℤi` has the equation `y² = x³ + ax`. -/
theorem g₃_gaussianPeriods : gaussianPeriods.g₃ = 0 := by
  have hI (x : gaussianPeriods.lattice) : Complex.I * x ∈ gaussianPeriods.lattice := by
    obtain ⟨m, n, h⟩ := PeriodPair.mem_lattice.1 x.2
    refine PeriodPair.mem_lattice.2 ⟨-n, m, ?_⟩
    rw [← h]
    change ((-n : ℤ) : ℂ) * 1 + m * Complex.I = Complex.I * (m * 1 + n * Complex.I)
    push_cast
    linear_combination -n * Complex.I_mul_I
  let e : gaussianPeriods.lattice ≃ gaussianPeriods.lattice :=
    ⟨fun x => ⟨_, hI x⟩, fun x => ⟨_, neg_mem (hI x)⟩,
      fun x => Subtype.ext (by linear_combination -x.1 * Complex.I_mul_I),
      fun x => Subtype.ext (by linear_combination -x.1 * Complex.I_mul_I)⟩
  have h : gaussianPeriods.G 6 = -gaussianPeriods.G 6 := by
    refine (e.tsum_eq fun x => ((x : ℂ) ^ 6)⁻¹).symm.trans
      (.trans (tsum_congr fun x => ?_) tsum_neg)
    rw [← inv_neg, inv_inj]
    change (Complex.I * (x : ℂ)) ^ 6 = _
    linear_combination (Complex.I ^ 4 - Complex.I ^ 2 + 1) * (x : ℂ) ^ 6 * Complex.I_sq
  rw [PeriodPair.g₃, self_eq_neg.1 h, mul_zero]

/-- The elliptic curve of `ℤ + ℤi`. -/
abbrev gaussianCurve : IsogenyCategory ℂ ℚ := ellipticCurve ℚ (curve gaussianPeriods)

/-- The elliptic curve of `ℤ + ℤi` has an endomorphism with square `-1`. -/
theorem exists_mul_self_eq_neg_one : ∃ (u : End gaussianCurve)
    (f : HomGroup gaussianCurve.toOver gaussianCurve.toOver),
    u = (1 : ℚ) ⊗ₜ[ℤ] f ∧ u * u = -1 := by
  obtain ⟨α, hα, h⟩ := exists_complexMultiplication ℚ (curve gaussianPeriods) rfl rfl rfl
    (show -gaussianPeriods.g₃ / 4 = 0 by rw [g₃_gaussianPeriods, neg_zero, zero_div]) Complex.I_sq
  have e : HomGroup.mk (α ≫ α) = -HomGroup.mk (𝟙 gaussianCurve.toOver) := HomGroup.ext h
  exact ⟨_, .mk α, rfl,
    (congrArg₂ (· ⊗ₜ[ℤ] ·) (one_mul (1 : ℚ)) e).trans (TensorProduct.tmul_neg _ _)⟩

/-- The Gaussian numbers `ℚ(i)`, with the complex conjugation as involution. -/
abbrev GaussianNumbers : Type := QuadraticAlgebra ℚ (-1) 0

/-- Complex multiplication by `ℚ(i)` on the elliptic curve of `ℤ + ℤi`. -/
def gaussianAction : GaussianNumbers →ₐ[ℚ] End gaussianCurve :=
  QuadraticAlgebra.lift ⟨exists_mul_self_eq_neg_one.choose, by
    rw [exists_mul_self_eq_neg_one.choose_spec.choose_spec.2, zero_smul, add_zero, neg_smul,
      one_smul]⟩

/-- The action of `ℚ(i)` on the rational homology of the elliptic curve. -/
instance moduleHomology : Module GaussianNumbers (homology gaussianPeriods).H1 :=
  Module.compHom _ ((homology gaussianPeriods).endAction.comp gaussianAction).toRingHom

theorem smul_homology (l : GaussianNumbers) (x : (homology gaussianPeriods).H1) :
    l • x = (homology gaussianPeriods).endAction (gaussianAction l) x :=
  rfl

instance isScalarTower_homology :
    IsScalarTower ℚ GaussianNumbers (homology gaussianPeriods).H1 where
  smul_assoc q l x := by
    rw [smul_homology, smul_homology, map_smul, map_smul, LinearMap.smul_apply]

/-- The Rosati involution of the elliptic curve is the complex conjugation of `ℚ(i)`. -/
theorem rosati_gaussianAction {N : NeronSeveri gaussianCurve} {p : ℚ ⊗[ℤ] N.carrier}
    (hp : N.IsPolarization p) (l : GaussianNumbers) :
    N.rosati hp (gaussianAction l) = gaussianAction (star l) := by
  have := ComplementaryLemmas.isIso_homQ N hp
  let u := exists_mul_self_eq_neg_one.choose
  have hu : N.rosati hp u = -u := rosati_eq_neg (uniformization gaussianPeriods ℚ)
    (homologyBasis gaussianPeriods ℚ) hp exists_mul_self_eq_neg_one.choose_spec.choose_spec.2
  have h (l : GaussianNumbers) : gaussianAction l = l.re • 1 + l.im • u := rfl
  have h1 : N.rosati hp (l.re • 1 + l.im • u) = l.re • 1 + l.im • N.rosati hp u := by
    simp only [AlgebraicGeometry.NeronSeveri.rosati, AlgebraicGeometry.NeronSeveri.rosatiOf]
    rw [map_add, map_smul, map_smul, map_one, MulOpposite.unop_add, MulOpposite.unop_smul,
      MulOpposite.unop_smul, MulOpposite.unop_one, Preadditive.add_comp, Preadditive.comp_add,
      Linear.smul_comp, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, End.one_def,
      End.one_def, Category.id_comp, IsIso.hom_inv_id]
  rw [h, h, h1, hu]
  simp

/-- The Gaussian integers act on the elliptic curve itself. -/
theorem exists_gaussianAction_eq {l : GaussianNumbers}
    (hl : l ∈ Subring.closure {QuadraticAlgebra.omega}) :
    ∃ f : HomGroup gaussianCurve.toOver gaussianCurve.toOver,
      gaussianAction l = (1 : ℚ) ⊗ₜ[ℤ] f := by
  induction hl using Subring.closure_induction with
  | mem l hl =>
    obtain ⟨f, hf, -⟩ := exists_mul_self_eq_neg_one.choose_spec
    refine ⟨f, Eq.trans ?_ hf⟩
    obtain rfl := Set.mem_singleton_iff.1 hl
    change (0 : ℚ) • (1 : End gaussianCurve) + (1 : ℚ) • _ = _
    rw [zero_smul, one_smul, zero_add]
  | zero => exact ⟨0, (map_zero _).trans (TensorProduct.tmul_zero _ _).symm⟩
  | one => exact ⟨.mk (𝟙 _), map_one _⟩
  | add l m _ _ hl hm =>
    obtain ⟨f, hf⟩ := hl
    obtain ⟨g, hg⟩ := hm
    exact ⟨f + g, by rw [map_add, hf, hg]; exact (TensorProduct.tmul_add _ _ _).symm⟩
  | neg l _ hl =>
    obtain ⟨f, hf⟩ := hl
    exact ⟨-f, by rw [map_neg, hf]; exact (TensorProduct.tmul_neg _ _).symm⟩
  | mul l m _ _ hl hm =>
    obtain ⟨f, hf⟩ := hl
    obtain ⟨g, hg⟩ := hm
    exact ⟨.mk (g.hom ≫ f.hom), by
      rw [map_mul, hf, hg]
      exact congrArg (· ⊗ₜ[ℤ] _) (one_mul (1 : ℚ))⟩

end ComplementaryLemmas.EllipticUniformization

end
