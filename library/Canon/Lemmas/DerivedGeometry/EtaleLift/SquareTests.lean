import Canon.Lemmas.DerivedGeometry.EtaleLift.AdjoinVariables
import Canon.Lemmas.DerivedGeometry.EtaleLift.HomotopyTest
import Canon.Lemmas.DerivedGeometry.EtaleLift.SquareCells
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Derivation tests of standard smooth models are null

A derivation of positive degree kills the variables of degree zero, and when the Jacobian of an
extension by square cells is invertible in the target of the augmentation a homotopy shows that
it is null.

## Main results

* `CommDGAlgCat.IsDerivationInto.map_toAdjoinVariables`: variables do not change tests of
  positive degree.
* `DerivedGeometry.SquareExtension.exists_primitive`: tests of positive degree of a square
  extension are null.
-/

universe u

open CategoryTheory TrivSqZeroExt DerivedGeometry

namespace TrivSqZeroExt

variable {C T N : Type*} [CommRing C] [CommRing T] [AddCommGroup N] [Module T N] [Module Tᵐᵒᵖ N]
  [IsCentralScalar T N]

/-- A polynomial at a point with an infinitesimal part, to first order. -/
theorem eval₂_inl_add_inr {n : ℕ} (ρ : C →+* T) (a : Fin n → T) (w : Fin n → N)
    (p : MvPolynomial (Fin n) C) :
    MvPolynomial.eval₂ ((inlHom T N).comp ρ) (fun i => (inl (a i) + inr (w i) : TrivSqZeroExt T N))
        p =
      inl (MvPolynomial.eval₂ ρ a p) +
        inr (∑ i, MvPolynomial.eval₂ ρ a (MvPolynomial.pderiv i p) • w i) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    simp only [MvPolynomial.eval₂_add, hp, hq, map_add, add_smul, Finset.sum_add_distrib]
    ext <;> simp
  | mul_X p j hp =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, hp, MvPolynomial.pderiv_mul,
      MvPolynomial.eval₂_add, add_smul, Finset.sum_add_distrib]
    ext
    · simp
    · simp only [snd_mul, fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl, snd_inr, zero_add,
        op_smul_eq_smul, Finset.smul_sum, smul_smul]
      rw [add_comm]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]
      · rw [Finset.sum_eq_single j (fun i _ hi => by
          simp [MvPolynomial.pderiv_X_of_ne hi.symm]) fun h => absurd (Finset.mem_univ j) h]
        simp

end TrivSqZeroExt

namespace CommDGAlgCat

variable {k : Type u} [CommRing k]

/-- A derivation of nonzero degree that vanishes on `R` vanishes on `R[x]`. -/
theorem IsDerivationInto.map_toAdjoinVariables {R B : CommDGAlgCat.{u} k} {σ : Type}
    {F : adjoinVariables R σ ⟶ B} {T : Type u} [CommRing T] [Algebra k T]
    {ε : B.obj.carrier →ₐ[k] T} {N : Type u} [AddCommGroup N] [Module k N] [Module T N]
    {D : B.obj.carrier →ₗ[k] N} {j : ℤ}
    (hD : IsDerivationInto (toAdjoinVariables R σ ≫ F) ε D j) (hj : j ≠ 0) :
    IsDerivationInto F ε D j := by
  refine ⟨hD.eq_zero_of_ne, fun r => ?_, hD.leibniz⟩
  change VariableExtension R σ at r
  induction r using AddMonoidAlgebra.induction_linear with
  | zero => exact (congrArg D (map_zero F.hom.toAlgHom)).trans (map_zero D)
  | add p q hp hq =>
    exact (congrArg D (map_add F.hom.toAlgHom p q)).trans
      ((map_add D _ _).trans ((congrArg₂ (· + ·) hp hq).trans (add_zero 0)))
  | single e a =>
    have he : (AddMonoidAlgebra.single e a : VariableExtension R σ) =
        @HMul.hMul (VariableExtension R σ) (VariableExtension R σ) (VariableExtension R σ) _
          (AddMonoidAlgebra.single 0 a)
          (polynomialCycle R σ (MvPolynomial.monomial e 1)).1 := by
      refine Eq.trans ?_ (congrArg (fun t : VariableExtension R σ => AddMonoidAlgebra.single 0 a * t)
        (polynomialCycle_monomial R σ e 1)).symm
      rw [AddMonoidAlgebra.single_mul_single, zero_add, show ((1 : zeroCycles R).1) = 1 from rfl,
        mul_one]
    rw [he]
    refine (congrArg D (map_mul F.hom.toAlgHom _ _)).trans ((hD.leibniz _ _).trans ?_)
    rw [hD.eq_zero_of_ne 0 hj.symm _ (F.hom.map_mem (polynomialCycle R σ _).2.1),
      show D (F.hom.toAlgHom (AddMonoidAlgebra.single 0 a : VariableExtension R σ)) = 0 from
        hD.map_image a, smul_zero, smul_zero, add_zero]

end CommDGAlgCat

namespace DerivedGeometry.SquareExtension

open CommDGAlgCat

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R E : CommDGAlgCat.{u} k} {ι : R ⟶ E} {n : ℕ}
  {f : Fin n → MvPolynomial (Fin n) (zeroCycles R)} (P : SquareExtension ι f) {T : Type u}
  [CommRing T] [Algebra k T] {ε : E.obj.carrier →ₐ[k] T} {N : Type u} [AddCommGroup N]
  [Module k N] [Module T N] [IsScalarTower k T N] {j : ℤ}

/-- **Tests of positive degree of a square extension with invertible Jacobian are null.** -/
theorem exists_primitive {t : zeroCycles E} (ht : t * P.jacobian - 1 ∈ zeroBoundaries E)
    (hE : ∀ m : ℤ, m < 0 → ∀ x ∈ E.obj.deg m, x = 0)
    (hε₀ : ∀ m : ℤ, m ≠ 0 → ∀ x ∈ E.obj.deg m, ε x = 0) (hεd : ∀ x, ε (E.obj.d x) = 0)
    (hj : 0 < j) {D : E.obj.carrier →ₗ[k] N} (hD : IsDerivationInto ι ε D j)
    (hDd : ∀ x, D (E.obj.d x) = 0) :
    ∃ h : E.obj.carrier →ₗ[k] N, IsDerivationInto ι ε h (j - 1) ∧
      ∀ x, D x = h (E.obj.d x) := by
  classical
  let : Module Tᵐᵒᵖ N :=
    Module.compHom N ((RingEquiv.toOpposite T).symm : Tᵐᵒᵖ ≃+* T).toRingHom
  have : IsCentralScalar T N := ⟨fun _ _ => rfl⟩
  let Y := squareZeroShift k T N j
  let τ := testHom hε₀ hεd hD hDd
  have hD0 : IsDerivationInto ι ε (0 : E.obj.carrier →ₗ[k] N) j :=
    ⟨fun _ _ _ _ => rfl, fun _ => rfl, fun _ _ => by simp⟩
  let τ₀ := testHom hε₀ hεd hD0 fun _ => rfl
  have hR : ι ≫ τ₀ = ι ≫ τ :=
    ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun r => by
      show τ₀.hom.toAlgHom (ι.hom.toAlgHom r) = τ.hom.toAlgHom (ι.hom.toAlgHom r)
      rw [testHom_apply, testHom_apply, hD.map_image]
      rfl))
  let ρ : zeroCycles R →+* T :=
    ε.toRingHom.comp ((zeroCycles E).val.toRingHom.comp (zeroCyclesMap ι).toRingHom)
  let a : Fin n → T := fun i => ε (P.x i).1
  let J : Matrix (Fin n) (Fin n) T :=
    Matrix.of fun l i => MvPolynomial.eval₂ ρ a (MvPolynomial.pderiv i (f l))
  have hεB : ∀ z ∈ zeroBoundaries E, ε (z : zeroCycles E).1 = 0 := by
    rintro z ⟨y, -, hy⟩
    rw [← hy, hεd]
  have hJ : IsUnit J.det := by
    have h₁ : ε P.jacobian.1 = J.det := by
      show (ε.toRingHom.comp (zeroCycles E).val.toRingHom) P.jacobian = _
      rw [SquareExtension.jacobian, RingHom.map_det]
      congr 1
      ext l i
      show ε.toRingHom ((zeroCycles E).val.toRingHom (MvPolynomial.aeval P.x
        (MvPolynomial.pderiv i (MvPolynomial.map _ (f l))))) = MvPolynomial.eval₂ ρ a _
      rw [MvPolynomial.pderiv_map, MvPolynomial.aeval_eq_eval, MvPolynomial.eval_map]
      exact MvPolynomial.eval₂_comp_left
        (ε.toRingHom.comp (zeroCycles E).val.toRingHom) _ P.x _
    have h₂ := hεB _ ht
    rw [show (t * P.jacobian - 1).1 = t.1 * P.jacobian.1 - 1 from rfl, map_sub, map_mul, map_one,
      h₁, sub_eq_zero] at h₂
    exact IsUnit.of_mul_eq_one _ (by rwa [mul_comm] at h₂)
  let v : Fin n → N := fun l => D (P.y l).1
  let w : Fin n → N := fun i => ∑ l, J⁻¹ i l • -v l
  have hw : ∀ l, ∑ i, J l i • w i = -v l := fun l => by
    simp only [w, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul]
    rw [Finset.sum_eq_single l]
    · rw [← Matrix.mul_apply, Matrix.mul_nonsing_inv J hJ, Matrix.one_apply_eq, one_smul]
    · intro l' _ hl
      rw [← Matrix.mul_apply, Matrix.mul_nonsing_inv J hJ, Matrix.one_apply_ne hl.symm, zero_smul]
    · exact fun h => absurd (Finset.mem_univ l) h
  by_cases hj1 : j = 1
  swap
  · have hτ : τ₀ = τ := P.hom_ext hR
      (fun i => Subtype.ext (by
        show τ₀.hom.toAlgHom (P.x i).1 = τ.hom.toAlgHom (P.x i).1
        rw [testHom_apply, testHom_apply, hD.eq_zero_of_ne 0 (by omega) _ (P.x i).2.1]
        rfl))
      fun l => by
        rw [testHom_apply, testHom_apply, hD.eq_zero_of_ne 1 (fun h => hj1 h.symm) _ (P.y l).2]
        rfl
    refine ⟨0, ⟨fun _ _ _ _ => rfl, fun _ => rfl, fun _ _ => by simp⟩, fun x => ?_⟩
    have h : (inl (ε x) + inr ((0 : E.obj.carrier →ₗ[k] N) x) : TrivSqZeroExt T N) =
        inl (ε x) + inr (D x) :=
      (testHom_apply hε₀ hεd hD0 (fun _ => rfl) x).symm.trans
        ((congrArg (fun F : E ⟶ Y => F.hom.toAlgHom x) hτ).trans
          (testHom_apply hε₀ hεd hD hDd x))
    simpa using (congrArg TrivSqZeroExt.snd h).symm
  subst hj1
  let c := (PathForms.const Y).hom.toAlgHom
  have hinl : ∀ s : T, (inl s : TrivSqZeroExt T N) ∈ Y.obj.deg 0 :=
    fun s => ⟨fun h => absurd rfl h, fun _ => snd_inl N s⟩
  have hinr : ∀ m : N, (inr m : TrivSqZeroExt T N) ∈ Y.obj.deg 1 :=
    fun m => ⟨fun _ => fst_inr T m, fun h => absurd rfl h⟩
  have hmul : ∀ x y : TrivSqZeroExt T N, c (x * y : TrivSqZeroExt T N) = c x * c y :=
    fun x y => map_mul (PathForms.const Y).hom.toAlgHom x y
  have hdc : ∀ y : Y.obj.carrier, (PathForms.obj Y).obj.d (c y) = 0 := fun y =>
    ((PathForms.const Y).hom.map_d y).symm.trans (map_zero (PathForms.const Y).hom.toAlgHom)
  -- an infinitesimal part is a multiple of `dt`
  let θ₀ : TrivSqZeroExt T N → (PathForms.obj Y).obj.carrier := fun z =>
    c (inl z.fst : TrivSqZeroExt T N) + c (inr z.snd : TrivSqZeroExt T N) * PathForms.tau Y
  have hθmem : ∀ z, θ₀ z ∈ zeroCycles (PathForms.obj Y) := fun z => by
    refine ⟨add_mem ((PathForms.const Y).hom.map_mem (hinl _)) ?_, ?_⟩
    · simpa using SetLike.mul_mem_graded ((PathForms.const Y).hom.map_mem (hinr z.snd))
        (PathForms.tau_mem (S := Y))
    · show (PathForms.obj Y).obj.d _ = 0
      rw [map_add, (PathForms.obj Y).obj.d_mul _ ((PathForms.const Y).hom.map_mem (hinr _)),
        PathForms.d_tau]
      erw [hdc, hdc]
      simp
  have hττ : ∀ m m' : N, c (inr m : TrivSqZeroExt T N) * PathForms.tau Y *
      (c (inr m' : TrivSqZeroExt T N) * PathForms.tau Y) = 0 := fun m m' => by
    have h := (PathForms.obj Y).property (PathForms.tau_mem (S := Y))
      ((PathForms.const Y).hom.map_mem (hinr m'))
    rw [mul_assoc, ← mul_assoc (PathForms.tau Y), h, smul_mul_assoc, mul_assoc,
      PathForms.tau_mul_tau, mul_zero, smul_zero, mul_zero]
  let θ : TrivSqZeroExt T N →+* zeroCycles (PathForms.obj Y) :=
    { toFun := fun z => ⟨θ₀ z, hθmem z⟩
      map_one' := Subtype.ext (by
        show θ₀ 1 = 1
        simp only [θ₀, fst_one, snd_one, inl_one, inr_zero]
        erw [map_one (PathForms.const Y).hom.toAlgHom, map_zero (PathForms.const Y).hom.toAlgHom]
        rw [zero_mul, add_zero])
      map_mul' := fun x y => Subtype.ext (by
        show θ₀ (x * y) = θ₀ x * θ₀ y
        have hcomm : PathForms.tau Y * c (inl y.fst : TrivSqZeroExt T N) =
            c (inl y.fst : TrivSqZeroExt T N) * PathForms.tau Y := by
          simpa using (PathForms.obj Y).property (PathForms.tau_mem (S := Y))
            ((PathForms.const Y).hom.map_mem (hinl y.fst))
        have e : (inr (x * y).snd : TrivSqZeroExt T N) =
            inl x.fst * inr y.snd + inr x.snd * inl y.fst := by
          ext <;> simp
        simp only [θ₀, fst_mul, inl_mul, e]
        rw [hmul, show c (inl x.fst * inr y.snd + inr x.snd * inl y.fst : TrivSqZeroExt T N) =
          c (inl x.fst * inr y.snd : TrivSqZeroExt T N) +
            c (inr x.snd * inl y.fst : TrivSqZeroExt T N) from map_add _ _ _, hmul, hmul]
        simp only [add_mul, mul_add, hττ, add_zero]
        simp only [mul_assoc, hcomm]
        abel)
      map_zero' := Subtype.ext (by
        show θ₀ 0 = 0
        simp only [θ₀, fst_zero, snd_zero, inl_zero, inr_zero]
        erw [map_zero (PathForms.const Y).hom.toAlgHom]
        rw [zero_mul, add_zero])
      map_add' := fun x y => Subtype.ext (by
        show θ₀ (x + y) = θ₀ x + θ₀ y
        simp only [θ₀, fst_add, snd_add, inl_add, inr_add]
        erw [map_add (PathForms.const Y).hom.toAlgHom, map_add (PathForms.const Y).hom.toAlgHom]
        rw [add_mul]
        abel) }
  have hg : (zeroCyclesMap (ι ≫ τ ≫ PathForms.const Y)).toRingHom =
      θ.comp ((inlHom T N).comp ρ) := RingHom.ext fun z => Subtype.ext (by
    show c (τ.hom.toAlgHom (ι.hom.toAlgHom z.1)) = θ₀ (inl (ρ z))
    rw [testHom_apply, hD.map_image]
    simp only [θ₀, fst_inl, snd_inl, inr_zero]
    erw [map_zero (PathForms.const Y).hom.toAlgHom]
    rw [zero_mul, add_zero]
    exact congrArg c (by simp [ρ]; rfl))
  let A : Fin n → zeroCycles (PathForms.obj Y) := fun i => θ (inl (a i) + inr (w i))
  let b : Fin n → (PathForms.obj Y).obj.deg 1 := fun l =>
    ⟨c (inr (v l) : TrivSqZeroExt T N) * PathForms.coord Y, by
      simpa using SetLike.mul_mem_graded ((PathForms.const Y).hom.map_mem (hinr (v l)))
        (PathForms.coord_mem (S := Y))⟩
  have hb : ∀ l, (PathForms.obj Y).obj.d (b l).1 =
      (MvPolynomial.eval₂ (zeroCyclesMap (ι ≫ τ ≫ PathForms.const Y)).toRingHom A (f l)).1 :=
    fun l => by
      have hzero : MvPolynomial.eval₂ ρ a (f l) = 0 := by
        rw [← hεd (P.y l).1, P.d_y]
        exact (MvPolynomial.eval₂_comp_left (ε.toRingHom.comp (zeroCycles E).val.toRingHom)
          _ P.x (f l)).symm
      rw [hg, show MvPolynomial.eval₂ (θ.comp ((inlHom T N).comp ρ)) A (f l) =
          θ (MvPolynomial.eval₂ ((inlHom T N).comp ρ)
            (fun i => (inl (a i) + inr (w i) : TrivSqZeroExt T N)) (f l)) from
          (MvPolynomial.eval₂_comp_left θ _ _ _).symm,
        TrivSqZeroExt.eval₂_inl_add_inr, hzero, inl_zero, zero_add]
      show (PathForms.obj Y).obj.d _ = θ₀ (inr (∑ i, J l i • w i))
      rw [hw]
      simp only [θ₀, fst_inr, snd_inr, fst_neg, snd_neg, neg_zero, inl_zero, inr_neg]
      erw [map_zero (PathForms.const Y).hom.toAlgHom, map_neg (PathForms.const Y).hom.toAlgHom]
      rw [zero_add, (PathForms.obj Y).obj.d_mul _ ((PathForms.const Y).hom.map_mem (hinr _)),
        PathForms.d_coord]
      erw [hdc]
      simp
  obtain ⟨H, hH, hHx, hHy⟩ := P.exists_desc (ι ≫ τ ≫ PathForms.const Y) A b hb
  have hev : ∀ (e : Fin 2) (σ : E ⟶ Y), ι ≫ σ = ι ≫ τ →
      (∀ i, σ.hom.toAlgHom (P.x i).1 = (inl (a i) : TrivSqZeroExt T N)) →
      (∀ l, σ.hom.toAlgHom (P.y l).1 =
        if e = 1 then (inr (v l) : TrivSqZeroExt T N) else 0) →
      H ≫ PathForms.eval Y e = σ := fun e σ h₁ h₂ h₃ => by
    refine P.hom_ext ?_ (fun i => Subtype.ext ?_) fun l => ?_
    · rw [← Category.assoc, hH, h₁]
      refine ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun r => ?_))
      exact PathForms.eval_const (S := Y) e _
    · show (PathForms.eval Y e).hom.toAlgHom (zeroCyclesMap H (P.x i)).1 = _
      rw [hHx]
      refine Eq.trans ?_ (h₂ i).symm
      show (PathForms.eval Y e).hom.toAlgHom (θ₀ (inl (a i) + inr (w i))) = _
      simp only [θ₀, map_add, map_mul, PathForms.eval_tau, mul_zero, add_zero, c]
      simp
      exact PathForms.eval_const (S := Y) e _
    · show (PathForms.eval Y e).hom.toAlgHom (H.hom.toAlgHom (P.y l).1) = _
      rw [hHy, h₃]
      show (PathForms.eval Y e).hom.toAlgHom (_ * _) = _
      rw [map_mul]
      refine (congrArg₂ (· * ·) (PathForms.eval_const (S := Y) e _)
        (PathForms.eval_coord (S := Y) e)).trans ?_
      split_ifs
      · exact mul_one _
      · exact mul_zero _
  have hx : ∀ i, D (P.x i).1 = 0 := fun i => hD.eq_zero_of_ne 0 (by omega) _ (P.x i).2.1
  have hy : ∀ l, ε (P.y l).1 = 0 := fun l => hε₀ 1 one_ne_zero _ (P.y l).2
  have h1 : H ≫ PathForms.eval Y 1 = τ := hev 1 τ rfl
    (fun i => (testHom_apply hε₀ hεd hD hDd _).trans (by simp [hx, a]; rfl))
    (fun l => (testHom_apply hε₀ hεd hD hDd _).trans (by simp [hy, v]; rfl))
  have h0 : H ≫ PathForms.eval Y 0 = τ₀ := hev 0 τ₀ hR
    (fun i => (testHom_apply hε₀ hεd hD0 (fun _ => rfl) _).trans (by simp [a]; rfl))
    (fun l => (testHom_apply hε₀ hεd hD0 (fun _ => rfl) _).trans (by simp [hy]; rfl))
  exact exists_of_homotopy hE hε₀ hεd hD hDd H hH
    (fun x => (congrArg (fun G : E ⟶ Y => G.hom.toAlgHom x) h0).trans
      ((testHom_apply hε₀ hεd hD0 (fun _ => rfl) x).trans (by simp; rfl))) h1

end DerivedGeometry.SquareExtension
