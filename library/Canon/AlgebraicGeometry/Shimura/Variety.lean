import Canon.AlgebraicGeometry.Variety.Nonsingular
import Canon.AlgebraicGeometry.Group.Reductive.Semisimple
import Canon.AlgebraicGeometry.HodgeStructure.MumfordTate
import Canon.NumberTheory.Automorphic.ArithmeticSubgroup
import Canon.Geometry.Manifold.Complex.SymmetricDomain
import Mathlib.Algebra.DualNumber
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.Tactic.Group

noncomputable section

open CategoryTheory TensorProduct Module.Free LinearMap.GeneralLinearGroup
open LinearMap (GeneralLinearGroup)

local notation "𝔸f" => IsDedekindDomain.FiniteAdeleRing ℤ ℚ
local notation "conjℚ" => (AlgHom.restrictScalars ℚ Complex.conjAe.toAlgHom : ℂ →ₐ[ℚ] ℂ)

namespace LinearMap.GeneralLinearGroup

variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

open scoped Classical in
/-- `GL(A ⊗ V) ≅ GL_ι(A)`: matrices in the basis `1 ⊗ bᵢ`, `b` the chosen basis of `V`.
See more: Deligne, *Travaux de Shimura* (Sém. Bourbaki 389), 1.5, p. 127.
Catalogue: nt-def-axioms-of-a-shimura-datum. -/
def toMatrixGL (A : Type) [CommRing A] [Algebra ℚ A] :
    GeneralLinearGroup A (A ⊗[ℚ] V) ≃* GL (ChooseBasisIndex ℚ V) A :=
  (congrLinearEquiv (Algebra.TensorProduct.basis A (chooseBasis ℚ V)).equivFun).trans
    Matrix.GeneralLinearGroup.toLin.symm

/-- `GL(A ⊗ V)` carries the topology of `GL_ι(A)` (matrix entries and inverse entries).
See more: Deligne, *Travaux de Shimura* (Sém. Bourbaki 389), 1.5, p. 127.
Catalogue: nt-def-axioms-of-a-shimura-datum. -/
scoped instance (A : Type) [CommRing A] [Algebra ℚ A] [TopologicalSpace A] :
    TopologicalSpace (GeneralLinearGroup A (A ⊗[ℚ] V)) :=
  .induced (toMatrixGL A) inferInstance

/-- `GL(A ⊗ V)` is a topological group.
See more: Deligne, *Travaux de Shimura* (Sém. Bourbaki 389), 1.5, p. 127.
Catalogue: nt-def-axioms-of-a-shimura-datum. -/
scoped instance (A : Type) [CommRing A] [Algebra ℚ A] [TopologicalSpace A] [IsTopologicalRing A] :
    IsTopologicalGroup (GeneralLinearGroup A (A ⊗[ℚ] V)) :=
  Topology.IsInducing.topologicalGroup (toMatrixGL A) ⟨rfl⟩

open scoped Classical in
/-- `GL(A ⊗ V) → GL(B ⊗ V)` induced by `f : A → B` on matrix entries (`ḡ` for `f` conjugation).
See more: Deligne, *Travaux de Shimura* (Sém. Bourbaki 389), 1.5, p. 127.
Catalogue: nt-def-axioms-of-a-shimura-datum. -/
def glMap {A B : Type} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B] (f : A →ₐ[ℚ] B) :
    GeneralLinearGroup A (A ⊗[ℚ] V) →* GeneralLinearGroup B (B ⊗[ℚ] V) :=
  (toMatrixGL B).symm.toMonoidHom.comp
    ((Matrix.GeneralLinearGroup.map f.toRingHom).comp (toMatrixGL A).toMonoidHom)

section Product

variable {V₁ V₂ : Type} [AddCommGroup V₁] [Module ℚ V₁] [FiniteDimensional ℚ V₁]
  [AddCommGroup V₂] [Module ℚ V₂] [FiniteDimensional ℚ V₂]

/-- `(g₁, g₂) ↦ g₁ × g₂` on `A ⊗ (V₁ × V₂) ≅ (A ⊗ V₁) × (A ⊗ V₂)`.
See more: Deligne, *Travaux de Shimura* (Sém. Bourbaki 389), 1.13, p. 131.
Catalogue: nt-con-product-of-shimura-data. -/
def prodGL (A : Type) [CommRing A] [Algebra ℚ A] :
    GeneralLinearGroup A (A ⊗[ℚ] V₁) × GeneralLinearGroup A (A ⊗[ℚ] V₂) →*
      GeneralLinearGroup A (A ⊗[ℚ] (V₁ × V₂)) :=
  (congrLinearEquiv (TensorProduct.prodRight ℚ A A V₁ V₂).symm).toMonoidHom.comp
    (MonoidHom.mk' (fun g => ofLinearEquiv ((toLinearEquiv g.1).prodCongr (toLinearEquiv g.2)))
      fun _ _ => Units.ext (LinearMap.ext fun _ => rfl))

/-- The product `G₁ × G₂ ⊆ GL(V₁ × V₂)` together with its points `prodGL A (G₁(A) × G₂(A))`: `g`
preserves `V₁ × 0` and `0 × V₂` (the off-diagonal blocks `b_j^*(g(1 ⊗ (c_i, 0)))`,
`c_i^*(g(1 ⊗ (0, b_j)))` vanish) and its diagonal blocks satisfy the equations of `G₁` and `G₂`.
See more: Deligne, *Travaux de Shimura* (Sém. Bourbaki 389), 1.13, p. 131.
Catalogue: nt-con-product-of-shimura-data. -/
def AlgebraicSubgroup.prodWithPoints (G₁ : AlgebraicSubgroup ℚ V₁) (G₂ : AlgebraicSubgroup ℚ V₂) :
    {G : AlgebraicSubgroup ℚ (V₁ × V₂) // ∀ (A : Type) [CommRing A] [Algebra ℚ A],
      G.points A = ((G₁.points A).prod (G₂.points A)).map (prodGL A)} :=
  let b₁ := chooseBasis ℚ V₁
  let b₂ := chooseBasis ℚ V₂
  let P : (V₁ × V₂ →ₗ[ℚ] ℚ) → V₁ × V₂ →
      MvPolynomial (ChooseBasisIndex ℚ (V₁ × V₂) × ChooseBasisIndex ℚ (V₁ × V₂)) ℚ :=
    fun φ w => ∑ m, ∑ k, MvPolynomial.C (φ (chooseBasis ℚ (V₁ × V₂) m) *
      (chooseBasis ℚ (V₁ × V₂)).repr w k) * MvPolynomial.X (m, k)
  let S := Set.range (fun p : ChooseBasisIndex ℚ V₁ × ChooseBasisIndex ℚ V₂ =>
      P (b₂.coord p.2 ∘ₗ LinearMap.snd ℚ V₁ V₂) (b₁ p.1, 0)) ∪
    Set.range (fun p : ChooseBasisIndex ℚ V₁ × ChooseBasisIndex ℚ V₂ =>
      P (b₁.coord p.1 ∘ₗ LinearMap.fst ℚ V₁ V₂) (0, b₂ p.2)) ∪
    MvPolynomial.bind₁ (fun ij : ChooseBasisIndex ℚ V₁ × ChooseBasisIndex ℚ V₁ =>
      P (b₁.coord ij.1 ∘ₗ LinearMap.fst ℚ V₁ V₂) (b₁ ij.2, 0)) '' G₁.equations ∪
    MvPolynomial.bind₁ (fun ij : ChooseBasisIndex ℚ V₂ × ChooseBasisIndex ℚ V₂ =>
      P (b₂.coord ij.1 ∘ₗ LinearMap.snd ℚ V₁ V₂) (0, b₂ ij.2)) '' G₂.equations
  have key : ∀ (A : Type) [CommRing A] [Algebra ℚ A] (g : GeneralLinearGroup A (A ⊗[ℚ] (V₁ × V₂))),
      g ∈ zeroLocus (V₁ × V₂) S A ↔ g ∈ ((G₁.points A).prod (G₂.points A)).map (prodGL A) := by
    intro A _ _ g
    let sp := TensorProduct.prodRight ℚ A A V₁ V₂
    let B₁ := Algebra.TensorProduct.basis A b₁
    let B₂ := Algebra.TensorProduct.basis A b₂
    let ext : ∀ {W : Type} [AddCommGroup W] [Module ℚ W], (W →ₗ[ℚ] ℚ) → A ⊗[ℚ] W →ₗ[A] A :=
      fun φ => (TensorProduct.AlgebraTensorModule.rid ℚ A A).toLinearMap ∘ₗ φ.baseChange A
    have ext_tmul : ∀ {W : Type} [AddCommGroup W] [Module ℚ W] (φ : W →ₗ[ℚ] ℚ) (a : A) (w : W),
        ext φ (a ⊗ₜ w) = algebraMap ℚ A (φ w) * a := by
      intro W _ _ φ a w
      simp only [coe_comp, LinearEquiv.coe_coe, Function.comp_apply, baseChange_tmul,
          AlgebraTensorModule.rid_tmul, Algebra.smul_def, ext]
    have ext_coord : ∀ {W ι : Type} [AddCommGroup W] [Module ℚ W] (b : Module.Basis ι ℚ W) (j : ι)
        (y : A ⊗[ℚ] W), ext (b.coord j) y = (Algebra.TensorProduct.basis A b).repr y j := by
      intro W ι _ _ b j y
      induction y using TensorProduct.induction_on with
      | zero => simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply]
      | tmul a v => simp only [ext_tmul, Module.Basis.coord_apply, mul_comm,
          Algebra.TensorProduct.basis_repr_tmul, Finsupp.coe_smul, Pi.smul_apply,
              Finsupp.mapRange_apply, smul_eq_mul]
      | add x y hx hy => simp only [map_add, hx, hy, Finsupp.coe_add, Pi.add_apply]
    have ext_fst : ∀ (ψ : V₁ →ₗ[ℚ] ℚ) (y : A ⊗[ℚ] (V₁ × V₂)),
        ext (ψ ∘ₗ LinearMap.fst ℚ V₁ V₂) y = ext ψ (sp y).1 := by
      intro ψ y
      induction y using TensorProduct.induction_on with
      | zero => simp only [map_zero, Prod.fst_zero]
      | tmul a v => simp only [ext_tmul, coe_comp, coe_fst, Function.comp_apply, prodRight_tmul, sp]
      | add x y hx hy => simp only [map_add, hx, hy, Prod.fst_add]
    have ext_snd : ∀ (ψ : V₂ →ₗ[ℚ] ℚ) (y : A ⊗[ℚ] (V₁ × V₂)),
        ext (ψ ∘ₗ LinearMap.snd ℚ V₁ V₂) y = ext ψ (sp y).2 := by
      intro ψ y
      induction y using TensorProduct.induction_on with
      | zero => simp only [map_zero, Prod.snd_zero]
      | tmul a v => simp only [ext_tmul, coe_comp, coe_snd, Function.comp_apply, prodRight_tmul, sp]
      | add x y hx hy => simp only [map_add, hx, hy, Prod.snd_add]
    have aeval_P : ∀ (g : GeneralLinearGroup A (A ⊗[ℚ] (V₁ × V₂))) φ w,
        MvPolynomial.aeval (coord A g) (P φ w) = ext φ ((g : Module.End A _) (1 ⊗ₜ w)) := by
      intro g φ w
      let b := chooseBasis ℚ (V₁ × V₂)
      let B := Algebra.TensorProduct.basis A b
      have h1 : (1 : A) ⊗ₜ[ℚ] w = ∑ k, algebraMap ℚ A (b.repr w k) • B k := by
        calc (1 : A) ⊗ₜ[ℚ] w = 1 ⊗ₜ (∑ k, b.repr w k • b k) := by rw [b.sum_repr w]
          _ = _ := by
              simp only [TensorProduct.tmul_sum, TensorProduct.tmul_smul, algebraMap_smul, B,
                Algebra.TensorProduct.basis_apply]
      have h3 : ∀ k, (g : Module.End A (A ⊗[ℚ] (V₁ × V₂))) (algebraMap ℚ A (b.repr w k) • B k) =
          algebraMap ℚ A (b.repr w k) • ∑ m, coord A g (m, k) • B m := fun k => by
        rw [LinearMap.map_smul]
        exact congrArg _ (B.sum_repr _).symm
      rw [h1, map_sum (g : Module.End A (A ⊗[ℚ] (V₁ × V₂))), Finset.sum_congr rfl fun k _ => h3 k]
      simp only [Finset.smul_sum, map_sum, P, map_mul, MvPolynomial.aeval_C, map_smul,
        MvPolynomial.aeval_X, B, b, Algebra.TensorProduct.basis_apply, ext_tmul, smul_eq_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => ?_
      ring
    have hl : ∀ v : V₁, sp.symm ((1 : A) ⊗ₜ v, 0) = 1 ⊗ₜ (v, 0) := fun v =>
      sp.symm_apply_eq.2 (by simp only [prodRight_tmul, tmul_zero, sp])
    have hr : ∀ v : V₂, sp.symm (0, (1 : A) ⊗ₜ v) = 1 ⊗ₜ (0, v) := fun v =>
      sp.symm_apply_eq.2 (by simp only [prodRight_tmul, tmul_zero, sp])
    have hC : ∀ (g : GeneralLinearGroup A (A ⊗[ℚ] (V₁ × V₂))) x,
        (congrLinearEquiv sp g : Module.End A ((A ⊗[ℚ] V₁) × (A ⊗[ℚ] V₂))) x = sp ((g : Module.End
            A _) (sp.symm x)) :=
      fun _ _ => rfl
    have e₁ : ∀ g i j, MvPolynomial.aeval (coord A g) (P (b₂.coord j ∘ₗ LinearMap.snd ℚ V₁ V₂)
        (b₁ i, 0)) = B₂.repr ((congrLinearEquiv sp g : Module.End A ((A ⊗[ℚ] V₁) × (A ⊗[ℚ]
            V₂))) (B₁ i, 0)).2 j := by
      intro g i j
      rw [aeval_P, ext_snd, ext_coord, hC, Algebra.TensorProduct.basis_apply, hl]
    have e₂ : ∀ g i j, MvPolynomial.aeval (coord A g) (P (b₁.coord i ∘ₗ LinearMap.fst ℚ V₁ V₂)
        (0, b₂ j)) = B₁.repr ((congrLinearEquiv sp g : Module.End A ((A ⊗[ℚ] V₁) × (A ⊗[ℚ]
            V₂))) (0, B₂ j)).1 i := by
      intro g i j
      rw [aeval_P, ext_fst, ext_coord, hC, Algebra.TensorProduct.basis_apply, hr]
    have e₃ : ∀ g i j, MvPolynomial.aeval (coord A g) (P (b₁.coord i ∘ₗ LinearMap.fst ℚ V₁ V₂)
        (b₁ j, 0)) = B₁.repr ((congrLinearEquiv sp g : Module.End A ((A ⊗[ℚ] V₁) × (A ⊗[ℚ]
            V₂))) (B₁ j, 0)).1 i := by
      intro g i j
      rw [aeval_P, ext_fst, ext_coord, hC, Algebra.TensorProduct.basis_apply, hl]
    have e₄ : ∀ g i j, MvPolynomial.aeval (coord A g) (P (b₂.coord i ∘ₗ LinearMap.snd ℚ V₁ V₂)
        (0, b₂ j)) = B₂.repr ((congrLinearEquiv sp g : Module.End A ((A ⊗[ℚ] V₁) × (A ⊗[ℚ]
            V₂))) (0, B₂ j)).2 i := by
      intro g i j
      rw [aeval_P, ext_snd, ext_coord, hC, Algebra.TensorProduct.basis_apply, hr]
    have hprod : ∀ g₁ g₂ x, (congrLinearEquiv sp (prodGL A (g₁,
        g₂)) : Module.End A ((A ⊗[ℚ] V₁) × (A ⊗[ℚ] V₂))) x =
        ((g₁ : Module.End A _) x.1, (g₂ : Module.End A _) x.2) := by
      intro g₁ g₂ x
      simp only [prodGL, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp, MonoidHom.coe_coe,
          MonoidHom.mk'_apply, Function.comp_apply, congrLinearEquiv_apply, LinearEquiv.symm_symm,
              coe_ofLinearEquiv, LinearEquiv.trans_apply, coe_toLinearEquiv,
                  LinearEquiv.apply_symm_apply, LinearEquiv.prodCongr_apply, sp]
    have hblock : g ∈ zeroLocus (V₁ × V₂) (Set.range (fun p : ChooseBasisIndex ℚ V₁ ×
        ChooseBasisIndex ℚ V₂ => P (b₂.coord p.2 ∘ₗ LinearMap.snd ℚ V₁ V₂) (b₁ p.1, 0)) ∪
        Set.range (fun p : ChooseBasisIndex ℚ V₁ × ChooseBasisIndex ℚ V₂ =>
          P (b₁.coord p.1 ∘ₗ LinearMap.fst ℚ V₁ V₂) (0, b₂ p.2))) A →
        ∃ g₁ g₂, prodGL A (g₁, g₂) = g := by
      intro hg
      set u := congrLinearEquiv sp g
      have hg₁ : ∀ i j, B₂.repr ((u : Module.End A ((A ⊗[ℚ] V₁) × (A ⊗[ℚ] V₂))) (B₁ i,
          0)).2 j = 0 := fun i j =>
        (e₁ g i j).symm.trans (hg _ (Or.inl ⟨(i, j), rfl⟩))
      have hg₂ : ∀ i j, B₁.repr ((u : Module.End A ((A ⊗[ℚ] V₁) × (A ⊗[ℚ] V₂))) (0,
          B₂ j)).1 i = 0 := fun i j =>
        (e₂ g i j).symm.trans (hg _ (Or.inr ⟨(i, j), rfl⟩))
      have hL : ∀ x, ((u : Module.End A ((A ⊗[ℚ] V₁) × (A ⊗[ℚ] V₂))) (x, 0)).2 = 0 := by
        have : LinearMap.snd A _ _ ∘ₗ (u : Module.End A ((A ⊗[ℚ] V₁) × (A ⊗[ℚ]
            V₂))) ∘ₗ LinearMap.inl A _ _ = 0 :=
          B₁.ext fun i => B₂.repr.injective (Finsupp.ext fun j => by
              simpa only [coe_comp, coe_snd, coe_inl, Function.comp_apply, zero_apply, map_zero,
                  Finsupp.coe_zero, Pi.zero_apply] using hg₁ i j)
        exact fun x => LinearMap.congr_fun this x
      have hR : ∀ x, ((u : Module.End A ((A ⊗[ℚ] V₁) × (A ⊗[ℚ] V₂))) (0, x)).1 = 0 := by
        have : LinearMap.fst A _ _ ∘ₗ (u : Module.End A ((A ⊗[ℚ] V₁) × (A ⊗[ℚ]
            V₂))) ∘ₗ LinearMap.inr A _ _ = 0 :=
          B₂.ext fun j => B₁.repr.injective (Finsupp.ext fun i => by
              simpa only [coe_comp, coe_fst, coe_inr, Function.comp_apply, zero_apply, map_zero,
                  Finsupp.coe_zero, Pi.zero_apply] using hg₂ i j)
        exact fun x => LinearMap.congr_fun this x
      let g₁ : GeneralLinearGroup A (A ⊗[ℚ] V₁) :=
        { val := LinearMap.fst A _ _ ∘ₗ (u : Module.End A ((A ⊗[ℚ] V₁) × (A ⊗[ℚ] V₂))) ∘ₗ
            LinearMap.inl A _ _
          inv := LinearMap.fst A _ _ ∘ₗ (↑u⁻¹ : Module.End A ((A ⊗[ℚ] V₁) × (A ⊗[ℚ]
              V₂))) ∘ₗ LinearMap.inl A _ _
          val_inv := LinearMap.ext fun x => by
            simp only [Module.End.mul_apply, LinearMap.coe_comp, Function.comp_apply,
              LinearMap.inl_apply, LinearMap.fst_apply, Module.End.one_apply]
            set y := (↑u⁻¹ : Module.End A ((A ⊗[ℚ] V₁) × (A ⊗[ℚ] V₂))) (x, 0)
            have hy : (u : Module.End A ((A ⊗[ℚ] V₁) × (A ⊗[ℚ] V₂))) y = (x, 0) := by
              simp only [y, ← Module.End.mul_apply, Units.mul_inv, Module.End.one_apply]
            have hs : ((y.1, 0) : _ × _) = y - (0, y.2) := by
                ext <;> simp only [Prod.fst_sub, Prod.snd_sub, sub_zero, sub_self]
            rw [hs, map_sub, Prod.fst_sub, hR, sub_zero, hy]
          inv_val := LinearMap.ext fun x => by
            simp only [Module.End.mul_apply, LinearMap.coe_comp, Function.comp_apply,
              LinearMap.inl_apply, LinearMap.fst_apply, Module.End.one_apply]
            have hx : (((u : Module.End A ((A ⊗[ℚ] V₁) × (A ⊗[ℚ] V₂))) (x, 0)).1, (0 : A ⊗[ℚ] V₂)) =
                (u : Module.End A ((A ⊗[ℚ] V₁) × (A ⊗[ℚ] V₂))) (x, 0) := by ext <;> simp only [hL]
            rw [hx, ← Module.End.mul_apply, Units.inv_mul, Module.End.one_apply] }
      let g₂ : GeneralLinearGroup A (A ⊗[ℚ] V₂) :=
        { val := LinearMap.snd A _ _ ∘ₗ (u : Module.End A ((A ⊗[ℚ] V₁) × (A ⊗[ℚ] V₂))) ∘ₗ
            LinearMap.inr A _ _
          inv := LinearMap.snd A _ _ ∘ₗ (↑u⁻¹ : Module.End A ((A ⊗[ℚ] V₁) × (A ⊗[ℚ]
              V₂))) ∘ₗ LinearMap.inr A _ _
          val_inv := LinearMap.ext fun x => by
            simp only [Module.End.mul_apply, LinearMap.coe_comp, Function.comp_apply,
              LinearMap.inr_apply, LinearMap.snd_apply, Module.End.one_apply]
            set y := (↑u⁻¹ : Module.End A ((A ⊗[ℚ] V₁) × (A ⊗[ℚ] V₂))) (0, x)
            have hy : (u : Module.End A ((A ⊗[ℚ] V₁) × (A ⊗[ℚ] V₂))) y = (0, x) := by
              simp only [y, ← Module.End.mul_apply, Units.mul_inv, Module.End.one_apply]
            have hs : ((0, y.2) : _ × _) = y - (y.1, 0) := by
                ext <;> simp only [Prod.fst_sub, Prod.snd_sub, sub_zero, sub_self]
            rw [hs, map_sub, Prod.snd_sub, hL, sub_zero, hy]
          inv_val := LinearMap.ext fun x => by
            simp only [Module.End.mul_apply, LinearMap.coe_comp, Function.comp_apply,
              LinearMap.inr_apply, LinearMap.snd_apply, Module.End.one_apply]
            have hx : ((0 : A ⊗[ℚ] V₁), ((u : Module.End A ((A ⊗[ℚ] V₁) × (A ⊗[ℚ] V₂))) (0, x)).2) =
                (u : Module.End A ((A ⊗[ℚ] V₁) × (A ⊗[ℚ] V₂))) (0, x) := by ext <;> simp only [hR]
            rw [hx, ← Module.End.mul_apply, Units.inv_mul, Module.End.one_apply] }
      refine ⟨g₁, g₂, (congrLinearEquiv sp).injective (Units.ext (LinearMap.ext fun x => ?_))⟩
      change (congrLinearEquiv sp (prodGL A (g₁,
          g₂)) : Module.End A ((A ⊗[ℚ] V₁) × (A ⊗[ℚ] V₂))) x = (u : Module.End A ((A ⊗[ℚ] V₁) × (A
              ⊗[ℚ] V₂))) x
      rw [hprod]
      have hs : x = (x.1, 0) + (0, x.2) := by
        ext <;> simp only [Prod.fst_add, Prod.snd_add, add_zero, zero_add]
      conv_rhs => rw [hs, map_add]
      ext
      · simp only [coe_comp, coe_fst, coe_inl, Function.comp_apply, Prod.fst_add, hR, add_zero, g₁]
      · simp only [coe_comp, coe_snd, coe_inr, Function.comp_apply, Prod.snd_add, hL, zero_add, g₂]
    have hcoord₁ : ∀ g₁ g₂, (fun ij : ChooseBasisIndex ℚ V₁ × ChooseBasisIndex ℚ V₁ =>
        MvPolynomial.aeval (coord A (prodGL A (g₁, g₂)))
          (P (b₁.coord ij.1 ∘ₗ LinearMap.fst ℚ V₁ V₂) (b₁ ij.2, 0))) = coord A g₁ := by
      intro g₁ g₂
      funext ij
      rw [e₃, hprod]
      rfl
    have hcoord₂ : ∀ g₁ g₂, (fun ij : ChooseBasisIndex ℚ V₂ × ChooseBasisIndex ℚ V₂ =>
        MvPolynomial.aeval (coord A (prodGL A (g₁, g₂)))
          (P (b₂.coord ij.1 ∘ₗ LinearMap.snd ℚ V₁ V₂) (0, b₂ ij.2))) = coord A g₂ := by
      intro g₁ g₂
      funext ij
      rw [e₄, hprod]
      rfl
    constructor
    · intro hg
      obtain ⟨g₁, g₂, rfl⟩ := hblock fun f hf => hg f (Or.inl (Or.inl hf))
      refine ⟨(g₁, g₂), ⟨fun f hf => ?_, fun f hf => ?_⟩, rfl⟩
      · have := hg _ (Or.inl (Or.inr ⟨f, hf, rfl⟩))
        rwa [MvPolynomial.aeval_bind₁, hcoord₁] at this
      · have := hg _ (Or.inr ⟨f, hf, rfl⟩)
        rwa [MvPolynomial.aeval_bind₁, hcoord₂] at this
    · rintro ⟨⟨g₁, g₂⟩, ⟨hg₁, hg₂⟩, rfl⟩
      rintro f (((⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩) | ⟨f, hf, rfl⟩) | ⟨f, hf, rfl⟩)
      · rw [e₁, hprod]
        simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply]
      · rw [e₂, hprod]
        simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply]
      · rw [MvPolynomial.aeval_bind₁, hcoord₁]
        exact hg₁ f hf
      · rw [MvPolynomial.aeval_bind₁, hcoord₂]
        exact hg₂ f hf
  ⟨{ equations := S
     one_mem := fun A _ _ => (key A 1).2 (Subgroup.one_mem _)
     mul_mem := fun A _ _ _ _ hg hg' =>
       (key A _).2 (Subgroup.mul_mem _ ((key A _).1 hg) ((key A _).1 hg'))
     inv_mem := fun A _ _ _ hg => (key A _).2 (Subgroup.inv_mem _ ((key A _).1 hg)) },
    fun A _ _ => Subgroup.ext (key A)⟩

/-- The product `G₁ × G₂ ⊆ GL(V₁ × V₂)`, with `(G₁ × G₂)(A) = prodGL A (G₁(A) × G₂(A))`.
See more: Deligne, *Travaux de Shimura* (Sém. Bourbaki 389), 1.13, p. 131.
Catalogue: nt-con-product-of-shimura-data. -/
def AlgebraicSubgroup.prod (G₁ : AlgebraicSubgroup ℚ V₁) (G₂ : AlgebraicSubgroup ℚ V₂) :
    AlgebraicSubgroup ℚ (V₁ × V₂) :=
  (AlgebraicSubgroup.prodWithPoints G₁ G₂).1

end Product

end LinearMap.GeneralLinearGroup

namespace HodgeStructure

variable {V₁ V₂ : Type} [AddCommGroup V₁] [Module ℚ V₁] [AddCommGroup V₂] [Module ℚ V₂]

/-- The direct sum `(V₁ × V₂, (h₁, h₂))`: `(V₁ × V₂)^{p,q} = V₁^{p,q} × V₂^{p,q}` under
`ℂ ⊗ (V₁ × V₂) ≅ (ℂ ⊗ V₁) × (ℂ ⊗ V₂)`.
See more: Deligne, *Travaux de Shimura* (Sém. Bourbaki 389), 1.13, p. 131.
Catalogue: nt-con-product-of-shimura-data. -/
def prod (h₁ : HodgeStructure ℚ V₁) (h₂ : HodgeStructure ℚ V₂) : HodgeStructure ℚ (V₁ × V₂) where
  component pq := ((h₁.component pq).prod (h₂.component pq)).comap
    (TensorProduct.prodRight ℚ ℂ ℂ V₁ V₂).toLinearMap
  isInternal := by
    set e := TensorProduct.prodRight ℚ ℂ ℂ V₁ V₂
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    have i₁ := h₁.isInternal.submodule_iSupIndep
    have i₂ := h₂.isInternal.submodule_iSupIndep
    have t₁ := h₁.isInternal.submodule_iSup_eq_top
    have t₂ := h₂.isInternal.submodule_iSup_eq_top
    refine ⟨fun i => ?_, eq_top_iff.2 fun x _ => ?_⟩
    · rw [Submodule.disjoint_def]
      intro x hx hx'
      have hle : ⨆ (j : ℤ × ℤ) (_ : j ≠ i), ((h₁.component j).prod (h₂.component j)).comap
          e.toLinearMap ≤ ((⨆ (j : ℤ × ℤ) (_ : j ≠ i), h₁.component j).prod
            (⨆ (j : ℤ × ℤ) (_ : j ≠ i), h₂.component j)).comap e.toLinearMap :=
        iSup₂_le fun j hj => Submodule.comap_mono (Submodule.prod_mono
          (le_iSup₂_of_le j hj le_rfl) (le_iSup₂_of_le j hj le_rfl))
      obtain ⟨h1, h2⟩ := hx
      obtain ⟨h1', h2'⟩ := hle hx'
      have z₁ := (Submodule.disjoint_def.1 (i₁ i)) _ h1 h1'
      have z₂ := (Submodule.disjoint_def.1 (i₂ i)) _ h2 h2'
      exact e.injective (by rw [map_zero]; exact Prod.ext z₁ z₂)
    · have hs : ∀ (y : ℂ ⊗[ℚ] V₁ × ℂ ⊗[ℚ] V₂), y.1 ∈ ⨆ pq, h₁.component pq →
          y.2 ∈ ⨆ pq, h₂.component pq → e.symm y ∈ ⨆ pq, ((h₁.component pq).prod
            (h₂.component pq)).comap e.toLinearMap := by
        rintro ⟨y₁, y₂⟩ hy₁ hy₂
        have hsplit : e.symm (y₁, y₂) = e.symm (y₁, 0) + e.symm (0, y₂) := by
          rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
        rw [hsplit]
        refine add_mem ?_ ?_
        · refine Submodule.iSup_induction _ (motive := fun y => e.symm (y, 0) ∈ _) hy₁
            (fun pq y hy => Submodule.mem_iSup_of_mem pq (by
                simp only [Submodule.mem_comap, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
                    Submodule.mem_prod, hy, zero_mem, and_self]))
            (by rw [Prod.mk_zero_zero, map_zero]; exact zero_mem _)
            fun a b ha hb => ?_
          have : e.symm (a + b, 0) = e.symm (a, 0) + e.symm (b, 0) := by
            rw [← map_add, Prod.mk_add_mk, add_zero]
          rw [this]; exact add_mem ha hb
        · refine Submodule.iSup_induction _ (motive := fun y => e.symm (0, y) ∈ _) hy₂
            (fun pq y hy => Submodule.mem_iSup_of_mem pq (by
                simp only [Submodule.mem_comap, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
                    Submodule.mem_prod, zero_mem, hy, and_self]))
            (by rw [Prod.mk_zero_zero, map_zero]; exact zero_mem _)
            fun a b ha hb => ?_
          have : e.symm (0, a + b) = e.symm (0, a) + e.symm (0, b) := by
            rw [← map_add, Prod.mk_add_mk, add_zero]
          rw [this]; exact add_mem ha hb
      simpa only [LinearEquiv.symm_apply_apply] using hs (e x) (t₁ ▸ Submodule.mem_top) (t₂ ▸
          Submodule.mem_top)
  conj_mem p q x hx := by
    have hc : ∀ y : ℂ ⊗[ℚ] (V₁ × V₂), TensorProduct.prodRight ℚ ℂ ℂ V₁ V₂
        (TensorProduct.complexConj ℚ (V₁ × V₂) y) =
          (TensorProduct.complexConj ℚ V₁ (TensorProduct.prodRight ℚ ℂ ℂ V₁ V₂ y).1,
            TensorProduct.complexConj ℚ V₂ (TensorProduct.prodRight ℚ ℂ ℂ V₁ V₂ y).2) := by
      intro y
      induction y using TensorProduct.induction_on with
      | zero => simp only [map_zero]; rfl
      | tmul a v => simp only [complexConj, map_tmul, AlgEquiv.toLinearMap_apply,
          AlgEquiv.coe_restrictScalars, Complex.conjAe_coe, LinearMap.id_coe, id_eq, prodRight_tmul]
      | add y y' hy hy' => simp only [map_add, hy, hy', Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]
    obtain ⟨h1, h2⟩ := hx
    change _ ∈ _ ∧ _ ∈ _
    simp only [LinearEquiv.coe_coe, hc] at h1 h2 ⊢
    exact ⟨h₁.conj_mem p q _ h1, h₂.conj_mem p q _ h2⟩

end HodgeStructure

open LinearMap.GeneralLinearGroup

namespace ComplementaryLemmas.AlgebraicSubgroup

variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

/-- `G(f) : G(A) → G(B)` for a map `f : A → B` of `ℚ`-algebras, on matrix entries (the equations of
`G` have rational coefficients). -/
def pointsMap (G : AlgebraicSubgroup ℚ V) {A B : Type} [CommRing A] [Algebra ℚ A] [CommRing B]
    [Algebra ℚ B] (f : A →ₐ[ℚ] B) : G.points A →* G.points B :=
  ((glMap f).comp (G.points A).subtype).codRestrict (G.points B) fun g P hP => by
    have hc : ∀ (A : Type) [CommRing A] [Algebra ℚ A] (g : GeneralLinearGroup A (A ⊗[ℚ] V)) ij,
        coord A g ij = (toMatrixGL A g : Matrix _ _ A) ij.1 ij.2 := fun A _ _ g ij => by
      simp [coord, toMatrixGL, Matrix.GeneralLinearGroup.toLin, congrLinearEquiv]
    have hf : coord B (glMap f g.1) = fun ij => f (coord A g.1 ij) := by
      funext ij
      simp [hc, glMap]
    change MvPolynomial.aeval (coord B (glMap f g.1)) P = 0
    rw [hf, ← MvPolynomial.comp_aeval, AlgHom.comp_apply, g.2 P hP, map_zero]

/-- The functor of points `A ↦ G(A)` of an algebraic subgroup `G ⊆ GL(V)`. -/
def pointsFunctor (G : AlgebraicSubgroup ℚ V) : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} where
  obj A := GrpCat.of (G.points A)
  map f := GrpCat.ofHom (pointsMap G f.hom)
  map_id A := by
    ext g : 3
    simp [pointsMap, glMap]
  map_comp f g := by
    ext x : 3
    simp [pointsMap, glMap]
    rfl

open AlgebraicGeometry in
/-- The points of `G(A)` that come from the simply connected cover `G̃` of `G`: those which lie in
the image of `H(A) → G(A)` for every central isogeny `H → G` with `H` simply connected. A connected
semisimple group `G` has exactly one such `H → G` up to isomorphism, its simply connected cover, and
then this subgroup is the image of `G̃(A)` in `G(A)`.
See more: Deligne, *Travaux de Shimura* (Sém. Bourbaki 389), 2.1. -/
def simplyConnectedPoints (G : AlgebraicSubgroup ℚ V) (A : Type) [CommRing A] [Algebra ℚ A] :
    Subgroup (GeneralLinearGroup A (A ⊗[ℚ] V)) :=
  (⨅ (H : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}) (_ : (H ⋙ forget GrpCat).IsCorepresentable)
      (_ : AlgebraicGroup.IsSimplyConnected H) (φ : H ⟶ pointsFunctor G)
      (_ : AffineGroupScheme.IsCentralIsogeny φ), (φ.app (.of ℚ A)).hom.range).map
    (G.points A).subtype

end ComplementaryLemmas.AlgebraicSubgroup

namespace ShimuraDatum

variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

open scoped Classical in
/-- `Lie(G)_ℂ ⊆ End(V_ℂ)`: the `X` with `1 + εX ∈ G(ℂ[ε])`, `ε² = 0`, in the basis `1 ⊗ bᵢ`.
See more: Deligne, *Travaux de Shimura* (Sém. Bourbaki 389), 1.5, p. 127.
Catalogue: nt-def-axioms-of-a-shimura-datum. -/
def lieAlgebraC (G : AlgebraicSubgroup ℚ V) : Set (Module.End ℂ (ℂ ⊗[ℚ] V)) :=
  {X | ∀ f ∈ G.equations, MvPolynomial.eval₂ ((TrivSqZeroExt.inlHom ℂ ℂ).comp (algebraMap ℚ ℂ))
    (fun ij : ChooseBasisIndex ℚ V × ChooseBasisIndex ℚ V =>
      ((1 + (LinearMap.toMatrix (Algebra.TensorProduct.basis ℂ (chooseBasis ℚ V))
        (Algebra.TensorProduct.basis ℂ (chooseBasis ℚ V)) X).map
          (TrivSqZeroExt.inr : ℂ → DualNumber ℂ) :
          Matrix (ChooseBasisIndex ℚ V) (ChooseBasisIndex ℚ V) (DualNumber ℂ)) ij.1 ij.2)) f = 0}

/-- Deligne's conditions on `h : 𝕊 → G_ℝ` (`h_ℂ(𝕊(ℂ)) ⊆ G(ℂ)`): (1.5.1) the weight `h ∘ w` is
central; (1.5.2) `Ad ∘ h` on `Lie(G)_ℂ` is of type `(-1,1) + (0,0) + (1,-1)` (`h_ℂ(z₁, z₂)` acts by
`z₁/z₂`, `1`, `z₂/z₁`, library signs); (1.5.3) `ad h(i)` induces a Cartan involution of `G'`:
`{g ∈ G'(ℂ) | h(i) ḡ h(i)⁻¹ = g}` is compact, `G'(ℂ) = [G(ℂ), G(ℂ)]`.
See more: Deligne, *Travaux de Shimura* (Sém. Bourbaki 389), 1.5, p. 127.
Catalogue: nt-def-axioms-of-a-shimura-datum. -/
structure IsAdmissible (G : AlgebraicSubgroup ℚ V) (h : HodgeStructure ℚ V) : Prop where
  /-- `h` factors through `G_ℝ`. -/
  mapsTo : ∀ z, h.hodgeActionC z ∈ G.points ℂ
  /-- (1.5.1): `h(w(t))` is central. -/
  weight_central : ∀ (t : ℂˣ), ∀ g ∈ G.points ℂ,
    Commute (h.hodgeActionC (AlgebraicTorus.deligneTorusWeightC t)) g
  /-- (1.5.2): the Hodge decomposition of `Lie(G)_ℂ` under `Ad ∘ h`. -/
  adjoint_type : ∀ X ∈ lieAlgebraC G, ∃ u v w : Module.End ℂ (ℂ ⊗[ℚ] V), X = u + v + w ∧
    ∀ z : ℂˣ × ℂˣ, ↑(h.hodgeActionC z) * u = ((z.1 / z.2 : ℂˣ) : ℂ) • (u * ↑(h.hodgeActionC z)) ∧
      ↑(h.hodgeActionC z) * v = v * ↑(h.hodgeActionC z) ∧
      ↑(h.hodgeActionC z) * w = ((z.2 / z.1 : ℂˣ) : ℂ) • (w * ↑(h.hodgeActionC z))
  /-- (1.5.3): the twisted real form of `G'` by `ad h(i)` is compact. -/
  cartan_compact : IsCompact {u | u ∈ ⁅G.points ℂ, G.points ℂ⁆ ∧
    h.hodgeAction (Units.mk0 Complex.I Complex.I_ne_zero) * glMap conjℚ u =
      u * h.hodgeAction (Units.mk0 Complex.I Complex.I_ne_zero)}

/-- `G(ℝ) ⊆ G(ℂ)`: the points fixed by complex conjugation `g ↦ ḡ`.
See more: Deligne, *Travaux de Shimura* (Sém. Bourbaki 389), 1.5, continuation, p. 128.
Catalogue: nt-con-shimura-domain-hermitian-symmetric-domain-attached-to-g-h0. -/
def realPoints (G : AlgebraicSubgroup ℚ V) : Subgroup (GeneralLinearGroup ℂ (ℂ ⊗[ℚ] V)) :=
  G.points ℂ ⊓ MonoidHom.eqLocus (glMap conjℚ) (MonoidHom.id _)

/-- `K`: the centralizer of `h₀` (of `h₀(𝕊(ℂ))`) in `G(ℝ)`.
See more: Deligne, *Travaux de Shimura* (Sém. Bourbaki 389), 1.5, continuation, p. 128.
Catalogue: nt-con-shimura-domain-hermitian-symmetric-domain-attached-to-g-h0. -/
def centralizerReal (G : AlgebraicSubgroup ℚ V) (h : HodgeStructure ℚ V) :
    Subgroup (GeneralLinearGroup ℂ (ℂ ⊗[ℚ] V)) :=
  realPoints G ⊓ Subgroup.centralizer (Set.range h.hodgeActionC)

/-- The conjugate `g h₀ g⁻¹` of `h₀` on `ℂ`-points.
See more: Deligne, *Travaux de Shimura* (Sém. Bourbaki 389), 1.5, continuation, p. 128.
Catalogue: nt-con-shimura-domain-hermitian-symmetric-domain-attached-to-g-h0. -/
def conjHodge (h : HodgeStructure ℚ V) (g : GeneralLinearGroup ℂ (ℂ ⊗[ℚ] V)) :
    ℂˣ × ℂˣ →* GeneralLinearGroup ℂ (ℂ ⊗[ℚ] V) :=
  (MulAut.conj g).toMonoidHom.comp h.hodgeActionC

/-- The Shimura domain `X`: the `G(ℝ)`-conjugates of `h₀`.
See more: Deligne, *Travaux de Shimura* (Sém. Bourbaki 389), 1.5, continuation, p. 128.
Catalogue: nt-con-shimura-domain-hermitian-symmetric-domain-attached-to-g-h0. -/
def shimuraDomain (G : AlgebraicSubgroup ℚ V) (h : HodgeStructure ℚ V) :
    Set (ℂˣ × ℂˣ →* GeneralLinearGroup ℂ (ℂ ⊗[ℚ] V)) :=
  Set.range fun g : realPoints G => conjHodge h g

/-- `X ≅ G(ℝ)/K` carries the quotient topology of `G(ℝ)`.
See more: Deligne, *Travaux de Shimura* (Sém. Bourbaki 389), 1.5, continuation, p. 128.
Catalogue: nt-con-shimura-domain-hermitian-symmetric-domain-attached-to-g-h0. -/
instance (G : AlgebraicSubgroup ℚ V) (h : HodgeStructure ℚ V) :
    TopologicalSpace (shimuraDomain G h) :=
  .coinduced (fun g : realPoints G => ⟨conjHodge h g, g, rfl⟩) inferInstance

/-- `X⁺`: the connected component of `X` containing `h₀`.
See more: Deligne, *Travaux de Shimura* (Sém. Bourbaki 389), 1.5, continuation, p. 128.
Catalogue: nt-con-shimura-domain-hermitian-symmetric-domain-attached-to-g-h0. -/
def shimuraDomainPlus (G : AlgebraicSubgroup ℚ V) (h : HodgeStructure ℚ V) :
    Set (shimuraDomain G h) :=
  connectedComponent ⟨h.hodgeActionC, 1, MonoidHom.ext fun z => by
    simp only [conjHodge, OneMemClass.coe_one, map_one, MonoidHom.coe_comp, Function.comp_apply,
      MulEquiv.coe_toMonoidHom, MulAut.one_apply]⟩

section Product

variable {V₁ V₂ : Type} [AddCommGroup V₁] [Module ℚ V₁] [FiniteDimensional ℚ V₁]
  [AddCommGroup V₂] [Module ℚ V₂] [FiniteDimensional ℚ V₂]

/-- The product `(G₁ × G₂, (h₁, h₂))` on `V₁ × V₂`: `G(A) = G₁(A) × G₂(A)` block-diagonally and
`h_ℂ = h₁,ℂ × h₂,ℂ`; then `X = X₁ × X₂`.
See more: Deligne, *Travaux de Shimura* (Sém. Bourbaki 389), 1.13, p. 131.
Catalogue: nt-con-product-of-shimura-data. -/
structure ProductDatum (G₁ : AlgebraicSubgroup ℚ V₁) (h₁ : HodgeStructure ℚ V₁)
    (G₂ : AlgebraicSubgroup ℚ V₂) (h₂ : HodgeStructure ℚ V₂) where
  /-- The group `G₁ × G₂ ⊆ GL(V₁ × V₂)`. -/
  group : AlgebraicSubgroup ℚ (V₁ × V₂)
  /-- Its points are the block-diagonal `g₁ × g₂`. -/
  points_eq : ∀ (A : Type) [CommRing A] [Algebra ℚ A],
    group.points A = ((G₁.points A).prod (G₂.points A)).map (prodGL A)
  /-- The Hodge structure `h = (h₁, h₂)`. -/
  hodge : HodgeStructure ℚ (V₁ × V₂)
  /-- `h_ℂ = h₁,ℂ × h₂,ℂ`. -/
  hodgeActionC_eq : ∀ z, hodge.hodgeActionC z = prodGL ℂ (h₁.hodgeActionC z, h₂.hodgeActionC z)

/-- The product datum `(G₁ × G₂, (h₁, h₂))` of any `(G₁, h₁)`, `(G₂, h₂)`: `AlgebraicSubgroup.prod`
and `HodgeStructure.prod`.
See more: Deligne, *Travaux de Shimura* (Sém. Bourbaki 389), 1.13, p. 131.
Catalogue: nt-con-product-of-shimura-data. -/
def ProductDatum.mk' (G₁ : AlgebraicSubgroup ℚ V₁) (h₁ : HodgeStructure ℚ V₁)
    (G₂ : AlgebraicSubgroup ℚ V₂) (h₂ : HodgeStructure ℚ V₂) : ProductDatum G₁ h₁ G₂ h₂ where
  group := AlgebraicSubgroup.prod G₁ G₂
  points_eq A _ _ := (AlgebraicSubgroup.prodWithPoints G₁ G₂).2 A
  hodge := h₁.prod h₂
  hodgeActionC_eq z := by
    have hact : ∀ {W : Type} [AddCommGroup W] [Module ℚ W] (h : HodgeStructure ℚ W) (p q : ℤ)
        (x : ℂ ⊗[ℚ] W), x ∈ h.component (p, q) →
          (h.hodgeActionC z : Module.End ℂ (ℂ ⊗[ℚ] W)) x =
            ((z.1 : ℂ) ^ (-p) * (z.2 : ℂ) ^ (-q)) • x := by
      intro W _ _ h p q x hx
      set e := LinearEquiv.ofBijective (DirectSum.coeLinearMap h.component) h.isInternal
      have he : e.symm x = DirectSum.lof ℂ (ℤ × ℤ) (fun i => h.component i) (p, q) ⟨x, hx⟩ := by
        apply e.injective
        rw [LinearEquiv.apply_symm_apply]
        exact (DirectSum.coeLinearMap_of (A := h.component) (p, q) ⟨x, hx⟩).symm
      have hd : DFinsupp.mapRange.linearEquiv (fun pq : ℤ × ℤ => LinearEquiv.smulOfUnit
          (M := h.component pq) (z.1 ^ (-pq.1) * z.2 ^ (-pq.2))) (e.symm x) =
          DirectSum.lof ℂ (ℤ × ℤ) (fun i => h.component i) (p, q)
            ((z.1 ^ (-p) * z.2 ^ (-q) : ℂˣ) • ⟨x, hx⟩) := by
        rw [he]
        exact DFinsupp.mapRange_single (hf := fun _ => map_zero _)
      change e (DFinsupp.mapRange.linearEquiv _ (e.symm x)) = _
      rw [hd]
      refine (DirectSum.coeLinearMap_of (A := h.component) (p, q) _).trans ?_
      simp only [zpow_neg, SetLike.mk_smul_of_tower_mk, Units.smul_def, Units.val_mul,
          Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val]
    refine Units.ext (LinearMap.ext fun x => ?_)
    have hx : x ∈ ⨆ pq, (h₁.prod h₂).component pq := by
      rw [(h₁.prod h₂).isInternal.submodule_iSup_eq_top]; exact Submodule.mem_top
    refine Submodule.iSup_induction _ (motive := fun x =>
      ((h₁.prod h₂).hodgeActionC z : Module.End ℂ (ℂ ⊗[ℚ] (V₁ × V₂))) x =
        (prodGL ℂ (h₁.hodgeActionC z, h₂.hodgeActionC z) : Module.End ℂ _) x) hx ?_
      (by simp only [map_zero]) fun a b ha hb => by simp only [map_add, ha, hb]
    rintro ⟨p, q⟩ y hy
    rw [hact (h₁.prod h₂) p q y hy]
    obtain ⟨hy₁, hy₂⟩ := hy
    apply (TensorProduct.prodRight ℚ ℂ ℂ V₁ V₂).injective
    simp only [LinearEquiv.coe_coe] at hy₁ hy₂
    simp only [prodGL, map_smul]
    ext
    · simp only [zpow_neg, Prod.smul_fst, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
        MonoidHom.coe_coe, MonoidHom.mk'_apply, Function.comp_apply, congrLinearEquiv_apply,
            LinearEquiv.symm_symm, coe_ofLinearEquiv, LinearEquiv.trans_apply, coe_toLinearEquiv,
                LinearEquiv.prodCongr_apply, hact h₁ p q _ hy₁, LinearEquiv.apply_symm_apply]
    · simp only [zpow_neg, Prod.smul_snd, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
        MonoidHom.coe_coe, MonoidHom.mk'_apply, Function.comp_apply, congrLinearEquiv_apply,
            LinearEquiv.symm_symm, coe_ofLinearEquiv, LinearEquiv.trans_apply, coe_toLinearEquiv,
                LinearEquiv.prodCongr_apply, hact h₂ p q _ hy₂, LinearEquiv.apply_symm_apply]

end Product

/-- An object of type `(G, h₀, K)`: `H_ℚ` with a `G`-structure `l`, a Hodge structure `h` on
`H_ℚ` which, transported by `l`, is `G(ℝ)`-conjugate to `h₀`, and a class
`k ∈ K\Isom^perm(H ⊗ 𝔸_f, V ⊗ 𝔸_f)` (`K` acting by post-composition).
See more: Deligne, *Travaux de Shimura* (Sém. Bourbaki 389), 1.10, p. 130.
Catalogue: nt-def-objects-of-type-g-h0-k. -/
structure ObjectOfType (G : AlgebraicSubgroup ℚ V) (h₀ : HodgeStructure ℚ V)
    (K : Subgroup (GeneralLinearGroup 𝔸f (𝔸f ⊗[ℚ] V))) where
  /-- The vector space `H_ℚ`. -/
  space : ModuleCat.{0} ℚ
  /-- (a) The `G`-structure `l`. -/
  gStructure : G.HStructure space
  /-- (b) The Hodge structure `h`. -/
  hodge : HodgeStructure ℚ space
  /-- (b) `t⁻¹ h t ∈ X` for `t ∈ l`. -/
  conj_mem : ∀ t ∈ gStructure.isos,
    (congrLinearEquiv (t.baseChange ℚ ℂ V space)).symm.toMonoidHom.comp hodge.hodgeActionC ∈
      shimuraDomain G h₀
  /-- (c) The class `k`. -/
  level : Set (𝔸f ⊗[ℚ] space ≃ₗ[𝔸f] 𝔸f ⊗[ℚ] V)
  /-- (c) `k = K κ` for a permitted `κ`. -/
  level_eq : ∃ κ ∈ gStructure.permittedIsom 𝔸f,
    level = {κ' | ∃ k ∈ K, κ' = κ.trans (toLinearEquiv k)}

/-- `Sh_K(G,X)(ℂ) = G(ℚ)\X × G(𝔸_f)/K`: `(x, a) ~ (q x q⁻¹, q a k)`, `q ∈ G(ℚ)`, `k ∈ K`. This is
`Canon.AlgebraicGeometry.Shimura.Datum`'s `ComplexPoints` for the points-functor of `G` with `G(ℚ)`
acting on `X` by conjugation; that model takes `G` as a functor on `ℚ`-algebras, which an
`AlgebraicSubgroup` is not given as.
See more: Deligne, *Travaux de Shimura* (Sém. Bourbaki 389), 1.8, continuation, p. 129.
Catalogue: nt-con-shimura-variety-at-infinite-level. -/
def ShimuraPoints (G : AlgebraicSubgroup ℚ V) (h : HodgeStructure ℚ V)
    (K : Subgroup (GeneralLinearGroup 𝔸f (𝔸f ⊗[ℚ] V))) : Type :=
  Quot fun p p' : shimuraDomain G h × G.points 𝔸f => ∃ q ∈ G.points ℚ, ∃ k ∈ K,
    (p'.1 : ℂˣ × ℂˣ →* _) = (MulAut.conj (glMap (Algebra.ofId ℚ ℂ) q)).toMonoidHom.comp p.1 ∧
      (p'.2 : GeneralLinearGroup 𝔸f (𝔸f ⊗[ℚ] V)) = glMap (Algebra.ofId ℚ 𝔸f) q * p.2 * k

variable {G : AlgebraicSubgroup ℚ V} {h : HodgeStructure ℚ V}

/-- The transition map `Sh_{K'} → Sh_K` of (1.8.1), `K' ⊆ K`.
See more: Deligne, *Travaux de Shimura* (Sém. Bourbaki 389), 1.8, continuation, p. 129.
Catalogue: nt-con-shimura-variety-at-infinite-level. -/
def ShimuraPoints.map {K K' : Subgroup (GeneralLinearGroup 𝔸f (𝔸f ⊗[ℚ] V))} (hK : K' ≤ K) :
    ShimuraPoints G h K' → ShimuraPoints G h K :=
  Quot.lift (Quot.mk _) fun _ _ ⟨q, hq, k, hk, h₁, h₂⟩ => Quot.sound ⟨q, hq, k, hK hk, h₁, h₂⟩

/-- The action of `g ∈ G(𝔸_f)` on the pro-system: `T(g) : Sh_{gKg⁻¹} → Sh_K`, `[x, a] ↦ [x, ag]`.
See more: Deligne, *Travaux de Shimura* (Sém. Bourbaki 389), 1.8, continuation, p. 129.
Catalogue: nt-con-shimura-variety-at-infinite-level. -/
def ShimuraPoints.hecke (g : G.points 𝔸f) (K : Subgroup (GeneralLinearGroup 𝔸f (𝔸f ⊗[ℚ] V))) :
    ShimuraPoints G h (K.map (MulAut.conj (g : GeneralLinearGroup 𝔸f _)).toMonoidHom) →
      ShimuraPoints G h K :=
  Quot.lift (fun p => Quot.mk _ (p.1, p.2 * g)) fun _ _ ⟨q, hq, k, hk, h₁, h₂⟩ => by
    obtain ⟨k₀, hk₀, rfl⟩ := hk
    refine Quot.sound ⟨q, hq, k₀, hk₀, h₁, ?_⟩
    simp only [Subgroup.coe_mul, h₂, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    group

/-- The compact open subgroups `K ⊆ G(𝔸_f)` (open in `G(𝔸_f)`).
See more: Deligne, *Travaux de Shimura* (Sém. Bourbaki 389), 1.8, continuation, p. 129.
Catalogue: nt-con-shimura-variety-at-infinite-level. -/
def levels (G : AlgebraicSubgroup ℚ V) : Set (Subgroup (GeneralLinearGroup 𝔸f (𝔸f ⊗[ℚ] V))) :=
  {K | K ≤ G.points 𝔸f ∧ IsCompact (K : Set (GeneralLinearGroup 𝔸f (𝔸f ⊗[ℚ] V))) ∧
    IsOpen ((↑) ⁻¹' (K : Set (GeneralLinearGroup 𝔸f (𝔸f ⊗[ℚ] V))) : Set (G.points 𝔸f))}

/-- `M(G)` on `ℂ`-points: `lim_K Sh_K(G,X)(ℂ)`, compatible families over compact open `K`.
See more: Deligne, *Travaux de Shimura* (Sém. Bourbaki 389), 1.8, continuation, p. 129.
Catalogue: nt-con-shimura-variety-at-infinite-level. -/
def InfiniteLevel (G : AlgebraicSubgroup ℚ V) (h : HodgeStructure ℚ V) : Type :=
  {x : ∀ K : levels G, ShimuraPoints G h K.1 //
    ∀ K K' : levels G, ∀ hK : K'.1 ≤ K.1, ShimuraPoints.map hK (x K') = x K}

/-- The Hecke action of `g ∈ G(𝔸_f)` on `M(G)`: `(x · g)_K = T(g) x_{gKg⁻¹}` (a right action).
See more: Deligne, *Travaux de Shimura* (Sém. Bourbaki 389), 1.8, continuation, p. 129.
Catalogue: nt-con-shimura-variety-at-infinite-level. -/
def InfiniteLevel.hecke (g : G.points 𝔸f) (x : InfiniteLevel G h) : InfiniteLevel G h :=
  have hmem : ∀ K ∈ levels G,
      K.map (MulAut.conj (g : GeneralLinearGroup 𝔸f _)).toMonoidHom ∈ levels G := by
    intro K hK
    obtain ⟨hle, hc, ho⟩ := hK
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨k, hk, rfl⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      exact mul_mem (mul_mem g.2 (hle hk)) (inv_mem g.2)
    · rw [Subgroup.coe_map]
      exact hc.image ((continuous_const.mul continuous_id).mul continuous_const)
    · have hset : ((↑) ⁻¹' (K.map (MulAut.conj (g : GeneralLinearGroup 𝔸f _)).toMonoidHom :
          Set (GeneralLinearGroup 𝔸f (𝔸f ⊗[ℚ] V))) : Set (G.points 𝔸f)) =
          (fun y => g⁻¹ * y * g) ⁻¹' ((↑) ⁻¹' (K : Set (GeneralLinearGroup 𝔸f (𝔸f ⊗[ℚ] V)))) := by
        ext y
        simp only [MulEquiv.toMonoidHom_eq_coe, Subgroup.coe_map, MonoidHom.coe_coe,
          MulAut.conj_apply, Set.mem_preimage, Set.mem_image, SetLike.mem_coe, Subgroup.coe_mul,
          InvMemClass.coe_inv]
        constructor
        · rintro ⟨x, hx, hxy⟩
          rw [← hxy]
          convert hx using 1
          group
        · intro hy
          exact ⟨_, hy, by group⟩
      rw [hset]
      exact ho.preimage ((continuous_const.mul continuous_id).mul continuous_const)
  ⟨fun K => ShimuraPoints.hecke g K.1 (x.1 ⟨_, hmem _ K.2⟩), fun K K' hK => by
    beta_reduce
    rw [← x.2 ⟨_, hmem _ K.2⟩ ⟨_, hmem _ K'.2⟩ (Subgroup.map_mono hK)]
    generalize x.1 ⟨_, hmem _ K'.2⟩ = y
    induction y using Quot.ind
    rfl⟩

/-- The ambient group `P = G(ℝ) × G(𝔸_f)` of `π(G)`.
See more: Deligne, *Travaux de Shimura* (Sém. Bourbaki 389), Définition 2.3.
Catalogue: nt-def-component-group-of-a-shimura-datum. -/
abbrev adelicPoints (G : AlgebraicSubgroup ℚ V) :
    Subgroup (GeneralLinearGroup ℂ (ℂ ⊗[ℚ] V) × GeneralLinearGroup 𝔸f (𝔸f ⊗[ℚ] V)) :=
  (realPoints G).prod (G.points 𝔸f)

variable (G) in
/-- `N'`: the closure in `P = G(ℝ) × G(𝔸_f)` of the subgroup generated by the diagonal `G(ℚ)`, by
`G(ℝ)° × 1`, by `1 ×` the image of `G̃'(𝔸_f)`, where `G̃' → G'` is the simply connected cover, and by
the commutators of `P`. Under the hypotheses of Deligne's 2.1 these are the elements of `P` that fix
every connected component of `G(𝔸)/G(ℚ)`: by 2.2 the image of `G̃'(𝔸)` fixes them all, and the
quotient of `G(𝔸)` by it is commutative.
See more: Deligne, *Travaux de Shimura* (Sém. Bourbaki 389), Définition 2.3.
Catalogue: nt-def-component-group-of-a-shimura-datum. -/
def componentKernel (G' : AlgebraicSubgroup ℚ V) : Subgroup (adelicPoints G) :=
  ((((G.points ℚ).map ((glMap (Algebra.ofId ℚ ℂ)).prod (glMap (Algebra.ofId ℚ 𝔸f)))) ⊔
      ((Subgroup.connectedComponentOfOne (realPoints G)).map (realPoints G).subtype).prod ⊥ ⊔
      (⊥ : Subgroup (GeneralLinearGroup ℂ (ℂ ⊗[ℚ] V))).prod
        (ComplementaryLemmas.AlgebraicSubgroup.simplyConnectedPoints G' 𝔸f)).subgroupOf
    (adelicPoints G) ⊔ commutator (adelicPoints G)).topologicalClosure

open scoped commutatorElement in
/-- `N'` is normal: it contains `[P, P]`.
See more: Deligne, *Travaux de Shimura* (Sém. Bourbaki 389), Définition 2.3.
Catalogue: nt-def-component-group-of-a-shimura-datum. -/
instance componentKernel_normal (G' : AlgebraicSubgroup ℚ V) : (componentKernel G G').Normal := by
  unfold componentKernel
  refine @Subgroup.is_normal_topologicalClosure _ _ _ _ _ (⟨fun n hn g => ?_⟩ : Subgroup.Normal _)
  have e : g * n * g⁻¹ = ⁅g, n⁆ * n := by
    rw [commutatorElement_def]
    group
  rw [e]
  exact mul_mem (Subgroup.mem_sup_right (Subgroup.commutator_mem_commutator
    (Subgroup.mem_top g) (Subgroup.mem_top n))) hn

variable (G) in
/-- `π(G) = (G(ℝ) × G(𝔸_f))/N'`, the commutative quotient of `G(𝔸)` that acts faithfully on the
set of connected components of `G(𝔸)/G(ℚ)`; `G'` is the derived group of `G`,
`G'(ℂ) = [G(ℂ), G(ℂ)]`, and enters through its simply connected cover.
See more: Deligne, *Travaux de Shimura* (Sém. Bourbaki 389), Définition 2.3.
Catalogue: nt-def-component-group-of-a-shimura-datum. -/
def ComponentGroup (G' : AlgebraicSubgroup ℚ V) (_hG' : G'.points ℂ = ⁅G.points ℂ, G.points ℂ⁆) :
    Type :=
  adelicPoints G ⧸ componentKernel G G'

open scoped commutatorElement in
/-- `π(G)` is a commutative group.
See more: Deligne, *Travaux de Shimura* (Sém. Bourbaki 389), Définition 2.3.
Catalogue: nt-def-component-group-of-a-shimura-datum. -/
instance (G' : AlgebraicSubgroup ℚ V) (hG' : G'.points ℂ = ⁅G.points ℂ, G.points ℂ⁆) :
    CommGroup (ComponentGroup G G' hG') :=
  { QuotientGroup.Quotient.group (componentKernel G G') with
    mul_comm := fun a b => by
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective (s := componentKernel G G') a
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective (s := componentKernel G G') b
      change ((a * b : adelicPoints G) : adelicPoints G ⧸ componentKernel G G') = (b * a : _)
      rw [QuotientGroup.eq]
      have e : (a * b)⁻¹ * (b * a) = ⁅b⁻¹, a⁻¹⁆ := by
        rw [commutatorElement_def]
        group
      rw [e]
      exact Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_right
        (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))) }

/-- The projection `G(ℝ) × G(𝔸_f) → π(G)`.
See more: Deligne, *Travaux de Shimura* (Sém. Bourbaki 389), Définition 2.3.
Catalogue: nt-def-component-group-of-a-shimura-datum. -/
def ComponentGroup.mk (G' : AlgebraicSubgroup ℚ V) (hG' : G'.points ℂ = ⁅G.points ℂ, G.points ℂ⁆) :
    adelicPoints G →* ComponentGroup G G' hG' :=
  QuotientGroup.mk' (componentKernel G G')

/-- `G(𝔸_f) → π(G)`, `g ↦ [(1, g)]`.
See more: Deligne, *Travaux de Shimura* (Sém. Bourbaki 389), Définition 2.3.
Catalogue: nt-def-component-group-of-a-shimura-datum. -/
def ComponentGroup.ofFinite (G' : AlgebraicSubgroup ℚ V)
    (hG' : G'.points ℂ = ⁅G.points ℂ, G.points ℂ⁆) :
    G.points 𝔸f →* ComponentGroup G G' hG' :=
  (ComponentGroup.mk G' hG').comp (MonoidHom.codRestrict
    ((MonoidHom.inr _ _).comp (G.points 𝔸f).subtype) (adelicPoints G)
      fun g => ⟨(realPoints G).one_mem, g.2⟩)

end ShimuraDatum

open ComplexManifold TopologicalSpace in
/-- A locally symmetric variety `D(Γ)`, recorded by `D` and `Γ` (its `ℂ`-points are
`Γ\D = LocallySymmetricVariety.orbitSpace`): `D` a (bounded realization of a) hermitian symmetric
domain, `Γ ⊆ Hol(D)` torsion-free arithmetic, i.e. `φ(Γ' ∩ H(ℝ)°)` for an arithmetic `Γ' ⊆ H(ℚ)`
and `φ : H(ℝ)° → Hol(D)` with compact kernel, image of finite index in `Hol(D)`, and continuous
action on `D`. The canonical algebraic structure on `Γ\D` (Baily–Borel) is not recorded.
See more: Milne, *Introduction to Shimura varieties*, p. 39, prose, unnumbered.
See more: Clay Math. Proc. 4 (Harmonic analysis, the trace formula, and Shimura varieties), p. 293,
unnumbered.
Catalogue: nt-def-locally-symmetric-variety. -/
structure LocallySymmetricVariety (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] where
  /-- The domain `D ⊆ E`. -/
  domain : Set E
  /-- `D` is a bounded symmetric domain. -/
  isBounded : IsBoundedSymmetricDomain domain
  /-- The group `Γ`. -/
  group : Subgroup (Equiv.Perm (⟨domain, isBounded.1.isOpen⟩ : Opens E))
  /-- `Γ ⊆ Hol(D)`. -/
  le_hol : group ≤ holomorphicAutomorphismGroup E (⟨domain, isBounded.1.isOpen⟩ : Opens E)
  /-- `Γ` is torsion-free. -/
  torsionFree : ∀ γ ∈ group, IsOfFinOrder γ → γ = 1
  /-- `Γ` is arithmetic. -/
  arithmetic : ∃ (n : ℕ) (H : Matrix.GeneralLinearGroup.AlgebraicSubgroup n)
    (φ : Subgroup.connectedComponentOfOne (H.points ℝ) →*
      Equiv.Perm (⟨domain, isBounded.1.isOpen⟩ : Opens E)),
    φ.range ≤ holomorphicAutomorphismGroup E _ ∧
    φ.range.relIndex (holomorphicAutomorphismGroup E _) ≠ 0 ∧
    Continuous (fun p : Subgroup.connectedComponentOfOne (H.points ℝ) ×
      (⟨domain, isBounded.1.isOpen⟩ : Opens E) => φ p.1 p.2) ∧
    IsCompact (φ.ker : Set (Subgroup.connectedComponentOfOne (H.points ℝ))) ∧
    ∃ Γ : Subgroup (GL (Fin n) ℚ), Matrix.GeneralLinearGroup.IsArithmeticSubgroup (H.points ℚ) Γ ∧
      ∀ γ, γ ∈ group ↔ ∃ g, φ g = γ ∧ ∃ q ∈ Γ,
        Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) q = ((g : H.points ℝ) : GL (Fin n) ℝ)

open TopologicalSpace in
/-- `Γ\D`, the `ℂ`-points of the locally symmetric variety `D(Γ)`.
See more: Milne, *Introduction to Shimura varieties*, p. 39, prose, unnumbered.
Catalogue: nt-def-locally-symmetric-variety. -/
def LocallySymmetricVariety.orbitSpace {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (L : LocallySymmetricVariety E) : Type :=
  MulAction.orbitRel.Quotient L.group (⟨L.domain, L.isBounded.1.isOpen⟩ : Opens E)
