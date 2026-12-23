import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.AlongCoordinates
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.ConstantCovectors

/-!
# Covectors relative to a curve

Let a module over the operators on the product of a smooth affine scheme and a smooth affine curve
have covectors that vanish along the curve.  As a module over the operators along the first factor,
on which the functions on the curve act, it has no other covectors.

## Main result

* `DerivedGeometry.CoordinateSystem.IsCharacteristic.of_sections`
-/

noncomputable section

universe u

open CategoryTheory TensorProduct
open scoped ModuleCat

namespace DerivedGeometry.CoordinateSystem

variable {k A B R K : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A]
  [Algebra.Smooth k A] [CommRing B] [Algebra k B] [Algebra.Smooth k B] [CommRing R]
  [Algebra k R] [Algebra.Smooth k R] [CommRing K] [IsNoetherianRing K] [Algebra k K] {n : ℕ}
  {a : CoordinateSystem k A (Fin n)} {c : CoordinateSystem k R (Fin (n + 1))} {f : A →ₐ[k] R}
  {g : B →ₐ[k] R} (hfg : Function.Bijective (Algebra.TensorProduct.productMap f g))
  {M : ModuleCat.{u} (differentialOperators k R)} {α : K →ₐ[k] End M}
  {N : ModuleCat.{u} (differentialOperators k A)} {β : K ⊗[k] B →ₐ[k] End N}
  -- the same group, with the operators along the first factor and the functions on the curve
  (Θ : N ≃+ M)
  (hΘ : ∀ r x, Θ (mulOperator (k := k) r • x) = mulOperator (k := k) (f r) • Θ x)
  (hΘ' : ∀ i x, Θ (a.derivOperator i • x) = c.derivOperator i.castSucc • Θ x)
  (hβ : ∀ s b x, Θ ((β (s ⊗ₜ b)).hom x) = mulOperator (k := k) (g b) • (α s).hom (Θ x))

attribute [local instance] TensorProduct.Algebra.module

include hfg hΘ hΘ' hβ

/-- **Covectors relative to a curve** are covectors that vanish along the curve. -/
theorem IsCharacteristic.of_sections
    (hα : ∀ (L : Type u) [Field L] (q : K ⊗[k] R →+* L) (η : Fin (n + 1) → L),
      c.IsCharacteristic α q η → η (Fin.last n) = 0)
    {L : Type u} [Field L] {q : (K ⊗[k] B) ⊗[k] A →+* L} {η : Fin n → L}
    (h : a.IsCharacteristic β q η) {q' : K ⊗[k] R →+* L}
    (hq : ∀ s r b, q' (s ⊗ₜ (f r * g b)) = q ((s ⊗ₜ b) ⊗ₜ r)) :
    c.IsCharacteristic α q' (Fin.snoc (α := fun _ => L) η 0) := by
  let _ := ModuleCat.actionModule α
  have := ModuleCat.isScalarTower_actionModule α
  have := ModuleCat.smulCommClass_actionModule α
  let _ := ModuleCat.actionModule β
  have := ModuleCat.isScalarTower_actionModule β
  have := ModuleCat.smulCommClass_actionModule β
  have : IsNoetherianRing (K ⊗[k] R) := Algebra.FiniteType.isNoetherianRing K _
  have : IsNoetherianRing (K ⊗[k] B) := Algebra.FiniteType.isNoetherianRing K _
  have : IsNoetherianRing ((K ⊗[k] B) ⊗[k] A) := Algebra.FiniteType.isNoetherianRing (K ⊗[k] B) _
  let Φ := c.differentialFrame.withCoefficients c.differentialFrame_coeff_algebraMap K
  let Ψ := a.differentialFrame.withCoefficients a.differentialFrame_coeff_algebraMap (K ⊗[k] B)
  -- the functions
  let e : A ⊗[k] B ≃ₐ[k] R := .ofBijective (Algebra.TensorProduct.productMap f g) hfg
  let φ : K ⊗[k] R ≃ₐ[k] (K ⊗[k] B) ⊗[k] A := (Algebra.TensorProduct.congr .refl
    (e.symm.trans (Algebra.TensorProduct.comm k A B))).trans
      (Algebra.TensorProduct.assoc k k k K B A).symm
  have hφ (s : K) (r : A) (b : B) : φ (s ⊗ₜ (f r * g b)) = (s ⊗ₜ b) ⊗ₜ r := by
    have h : e.symm (f r * g b) = r ⊗ₜ b := e.symm_apply_eq.2 rfl
    simp [φ, h]
  have ind {P : K ⊗[k] R → Prop} (h₀ : P 0) (h₁ : ∀ x y, P x → P y → P (x + y))
      (h₂ : ∀ s r b, P (s ⊗ₜ (f r * g b))) (x : K ⊗[k] R) : P x := by
    induction x with
    | zero => exact h₀
    | add x y hx hy => exact h₁ x y hx hy
    | tmul s r =>
      obtain ⟨z, rfl⟩ := hfg.2 r
      induction z with
      | zero => rwa [map_zero, tmul_zero]
      | add y z hy hz =>
        rw [map_add, tmul_add]
        exact h₁ _ _ hy hz
      | tmul r b => exact h₂ s r b
  have last {j : Fin (n + 1)} (hj : j ∉ Set.range Fin.castSucc) : j = Fin.last n := by
    by_contra h
    exact hj ⟨j.castPred h, j.castSucc_castPred h⟩
  have h₁ := DifferentialFrame.IsCharacteristic.of_surjective (Φ := Φ) (Ψ := Ψ) (M := M) (N := N)
    (Fin.castSucc_injective n) (ζ := Fin.snoc (α := fun _ => L) η 0) (η := η)
    (fun P hP j hj => ?_) (fun i => Fin.snoc_castSucc ..) (fun j hj => ?_)
    (π := Θ.symm.toAddMonoidHom) Θ.symm.surjective (φ := φ.toRingHom) (fun r x => ?_)
    (fun i x => ?_) h
  · have h₂ : q' = q.comp φ.toRingHom := RingHom.ext fun x => by
      induction x using ind with
      | h₀ => simp
      | h₁ x y hx hy => rw [map_add, map_add, hx, hy]
      | h₂ s r b => exact (hq s r b).trans (congrArg q (hφ s r b)).symm
    exact h₂ ▸ h₁
  · rw [last hj]
    exact DifferentialFrame.X_mem_of_isCharacteristic (M := M) (fun L _ q η => hα L q η) hP
  · rw [last hj]
    exact Fin.snoc_last ..
  · refine Θ.symm_apply_eq.2 ?_
    obtain ⟨y, rfl⟩ := Θ.surjective x
    refine Eq.trans ?_ (congrArg (fun z => Θ (Ψ.coeff (φ r) • z)) (Θ.symm_apply_apply y).symm)
    induction r using ind with
    | h₀ => simp
    | h₁ r r' hr hr' => simp only [map_add, add_smul, hr, hr']
    | h₂ s r b =>
      rw [hφ]
      refine (TensorProduct.Algebra.smul_def (R := k) s (mulOperator (f r * g b)) (Θ y)).trans
        (Eq.trans ?_ (congrArg Θ (TensorProduct.Algebra.smul_def (R := k) (s ⊗ₜ[k] b)
          (mulOperator r) y)).symm)
      refine Eq.trans ?_ (hβ s b _).symm
      rw [hΘ, mul_comm, map_mul, mul_smul]
      exact ((α s).hom.map_smul _ _)
  · refine Θ.symm_apply_eq.2 ?_
    obtain ⟨y, rfl⟩ := Θ.surjective x
    refine Eq.trans ?_ (congrArg (fun z => Θ (Ψ.op i • z)) (Θ.symm_apply_apply y).symm)
    refine (TensorProduct.Algebra.smul_def (R := k) (1 : K) (c.derivOperator i.castSucc)
      (Θ y)).trans (Eq.trans ?_ (congrArg Θ (TensorProduct.Algebra.smul_def (R := k)
        (1 : K ⊗[k] B) (a.derivOperator i) y)).symm)
    rw [one_smul, one_smul, hΘ']

end DerivedGeometry.CoordinateSystem

end
