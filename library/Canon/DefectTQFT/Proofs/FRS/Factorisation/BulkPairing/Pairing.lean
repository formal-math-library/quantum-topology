/-
The two-point function of bulk fields from the value on the round sphere.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.BulkPairing.Transport
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Resolution.Handle
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.SpherePairing
import Canon.Lemmas.FrobeniusSchur.Bantay

/-!
# The two-point function on the sphere is perfect

If the correlator of the round two-point sphere is the value of the fields through the copairings
of the coupons, over `dim i * dim j / D`, times the vector of the arc balls, these multiples are
the two-point function on the sphere, and they pair the fields perfectly.

## Main results

* `DefectTQFT.FRS.IsBulkPairing.ext`: the two-point function is unique.
* `DefectTQFT.FRS.exists_bulkPairing_of_value`: it exists, is perfect, and has these values.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj DGGPR
open DefectTQFT.RoundSphere DefectTQFT.RoundSheets DefectTQFT.FrobeniusNetwork

noncomputable section

universe v u

namespace DefectTQFT.FRS

section Unique

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} {A : C} [FrobeniusObj A] {i j i' j' : C}
  {Z : RTTheory k θ d} {e : i ≅ (i'ᘁ : C)} {e' : j ≅ (j'ᘁ : C)}

/-- The two-point function on the sphere is unique. -/
theorem IsBulkPairing.ext {P P' : bulkFields k A i j →ₗ[k] bulkFields k A i' j' →ₗ[k] k}
    (h : IsBulkPairing Z e e' P) (h' : IsBulkPairing Z e e' P') : P = P' := by
  refine LinearMap.ext fun φ => LinearMap.ext fun φ' => ?_
  obtain ⟨⟨S, v, w, hx, hne⟩, hall⟩ := h φ φ'
  exact smul_left_injective k hne ((hall S v w hx).symm.trans ((h' φ φ').2 S v w hx))

end Unique

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k} (Z : RTTheory k θ D)
  {A : C} [FrobeniusObj A] {i j i' j' : C} [Simple i] [Simple j] (e : i ≅ (i'ᘁ : C))
  (e' : j ≅ (j'ᘁ : C))

/-- **The two-point function on the sphere from its value on the round one.** -/
theorem exists_bulkPairing_of_value (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ)
    (hW : ∀ (W : WorldSheet k A) (Wd : Double W), ∃! x, IsCorrelator Z Wd x)
    (hA : TensorCat.IsSpecialSymmetricFrobenius k θ A) (hμΔ : Δ[A] ≫ μ[A] = 𝟙 A)
    (hvalue : let colour : Fin 2 → Bool → C :=
        ![fun b => bif b then i else i', fun b => bif b then j else j']
      let coupon : ∀ n, colour n true ⟶ (colour n false)ᘁ := fun
        | 0 => e.hom
        | 1 => e'.hom
      letI := handlePairing θ e
      letI := handlePairing θ e'
      ∀ (φ : bulkFields k A i j) (φ' : bulkFields k A i' j')
        (v : Z.obj (sphereDouble (poleFields φ φ') (poleFields_mem φ φ')).surface)
        (B : DecoratedCobordism DecoratedSurface.empty
          (sphereDouble (poleFields φ φ') (poleFields_mem φ φ')).surface) (c : k),
        IsCorrelator Z (sphereDouble (poleFields φ φ') (poleFields_mem φ φ')) v →
        IsArcBalls (Sum.elim (fun q => ((0 : Fin 2), spacePoint q))
          fun q => (1, spacePoint q)) colour coupon B →
        copairedValue (bareField A φ.1) (bareField A φ'.1) = c • 𝟙 (𝟙_ C) →
          v = (D * c / (TensorCat.ribbonScalarDim k θ i * TensorCat.ribbonScalarDim k θ j)) •
            fillingVector Z.map Z.unit B) :
    letI := handlePairing θ e
    letI := handlePairing θ e'
    ∃ P, IsBulkPairing Z e e' P ∧ P.IsPerfPair ∧
      ∀ (φ : bulkFields k A i j) (φ' : bulkFields k A i' j'),
        copairedValue (bareField A φ.1) (bareField A φ'.1) =
          (TensorCat.ribbonScalarDim k θ i * TensorCat.ribbonScalarDim k θ j / D * P φ φ') •
            𝟙 (𝟙_ C) := by
  let := handlePairing θ e
  let := handlePairing θ e'
  obtain ⟨_, _⟩ := hθ.1
  have := hθ.1.1
  set di := TensorCat.ribbonScalarDim k θ i
  set dj := TensorCat.ribbonScalarDim k θ j
  have hD0 : D ≠ 0 := fun h =>
    TensorCat.IsModular.premodularDim_ne_zero k hθ (by rw [← hD, h, zero_pow two_ne_zero])
  have hdi : di ≠ 0 := TensorCat.ribbonScalarDim_ne_zero k θ i
  have hdj : dj ≠ 0 := TensorCat.ribbonScalarDim_ne_zero k θ j
  obtain ⟨P, hP, hperf⟩ := exists_spherePairing k (U := i) (U' := i') (V := j) (V' := j') hA hμΔ
    (div_ne_zero (mul_ne_zero hdi hdj) hD0)
  refine ⟨P, isBulkPairing_of_sphereDouble Z hW e e' P fun φ φ' => ?_, hperf, hP⟩
  let colour : Fin 2 → Bool → C :=
    ![fun b => bif b then i else i', fun b => bif b then j else j']
  let coupon : ∀ n, colour n true ⟶ (colour n false)ᘁ := fun
    | 0 => e.hom
    | 1 => e'.hom
  have : ∀ n, Simple (colour n true) := fun n => by fin_cases n <;> assumption
  have : ∀ n, IsIso (coupon n) := fun n => by
    fin_cases n
    exacts [e.isIso_hom, e'.isIso_hom]
  obtain ⟨B, hB, hne⟩ := ArcBall.exists_isArcBalls_doubleSurface hθ hD Z coupon
  obtain ⟨v, hv, -⟩ := hW _ (sphereDouble (poleFields φ φ') (poleFields_mem φ φ'))
  refine ⟨v, B, hv, hB, hne, (hvalue φ φ' v B _ hv hB (hP φ φ')).trans (congrArg (· • _) ?_)⟩
  field_simp

end DefectTQFT.FRS

end
