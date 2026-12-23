import Canon.Algebra.Lie.Bialgebra.QuasiPoisson
import Mathlib.Algebra.DualNumber
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Canon.Skein.PoissonLie.Dressing
import Canon.Lemmas.Lie.GL2StandardTwist
import Canon.Lemmas.Lie.LinearPoissonGroup
import Canon.Lemmas.GroupScheme.HeisenbergTangent
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

noncomputable section

open TensorProduct HopfAlgebra LaurentPolynomial

/-- On `ℚ ⊗ ℚ` the flip is the identity. -/
theorem rat_tmul_comm (x y : ℚ) : x ⊗ₜ[ℚ] y = y ⊗ₜ[ℚ] x := by
  have key : ∀ a b : ℚ, a ⊗ₜ[ℚ] b = (a * b) • ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) := by
    intro a b
    rw [mul_smul, ← TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul,
      mul_one, mul_one]
  rw [key x y, key y x, mul_comm]

/-- On `V = ℚ`, `r = ½ (1 ⊗ 1)` has symmetric part `P/2`.
Catalogue: qt-not-classical-r-matrix. -/
theorem hasFlipSymmetricPart_half : Module.End.HasFlipSymmetricPart ℚ ℚ
    ((1 / 2 : ℚ) • ((1 : Module.End ℚ ℚ) ⊗ₜ[ℚ] (1 : Module.End ℚ ℚ))) := by
  have h : (1 / 2 : ℚ) • ((1 : Module.End ℚ ℚ) ⊗ₜ[ℚ] (1 : Module.End ℚ ℚ)) +
      TensorProduct.comm ℚ _ _ ((1 / 2 : ℚ) • ((1 : Module.End ℚ ℚ) ⊗ₜ[ℚ] (1 : Module.End ℚ ℚ))) =
        (1 : Module.End ℚ ℚ) ⊗ₜ[ℚ] (1 : Module.End ℚ ℚ) := by
    rw [map_smul, TensorProduct.comm_tmul, ← add_smul]; norm_num
  unfold Module.End.HasFlipSymmetricPart
  rw [h]
  apply TensorProduct.ext'
  intro x y
  simp [rat_tmul_comm x y]

/-- On `V = ℚ`, `r = 1 ⊗ 1` (symmetric part `P`, not `P/2`) violates the convention.
Catalogue: qt-not-classical-r-matrix. -/
theorem not_hasFlipSymmetricPart_one : ¬ Module.End.HasFlipSymmetricPart ℚ ℚ
    ((1 : Module.End ℚ ℚ) ⊗ₜ[ℚ] (1 : Module.End ℚ ℚ)) := by
  intro h
  have h1 := LinearMap.congr_fun h ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ))
  simp only [map_add, TensorProduct.comm_tmul, LinearMap.add_apply, TensorProduct.lift.tmul,
    TensorProduct.mapBilinear_apply, TensorProduct.map_tmul, Module.End.one_apply,
    LinearEquiv.coe_coe] at h1
  have h2 := congrArg (TensorProduct.lid ℚ ℚ) h1
  rw [map_add, TensorProduct.lid_tmul] at h2
  norm_num at h2

section Abelian

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- `1 ⊗ 1` is a nondegenerate invariant symmetric element of the abelian Lie algebra `ℚ`.
Catalogue: qt-def-classical-twist-triangular-solution-of-the-classical-yang-ba. -/
theorem isInvariantPairing_one : LieAlgebra.IsInvariantPairing ℚ ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) := by
  refine ⟨by simp, fun x => by simp [Ring.lie_def], ?_, fun a => ⟨a • LinearMap.id, by simp⟩⟩
  intro ξ η h
  ext
  simpa using h

/-- Degenerate case: on the abelian `ℚ` with `c = 1 ⊗ 1`, `φ = 0` and `t = 0` is a classical twist.
Catalogue: qt-def-classical-twist-triangular-solution-of-the-classical-yang-ba. -/
theorem isClassicalTwist_zero : LieAlgebra.IsClassicalTwist ℚ ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) 0 :=
  ⟨isInvariantPairing_one, Submodule.zero_mem _, by
    simp [LieAlgebra.classicalYangBaxter, LieAlgebra.cartanTrivector]⟩

/-- Non-instance: the degenerate `c = 0` has no classical twist.
Catalogue: qt-def-classical-twist-triangular-solution-of-the-classical-yang-ba. -/
theorem not_isClassicalTwist_zero_pairing (t : ℚ ⊗[ℚ] ℚ) : ¬ LieAlgebra.IsClassicalTwist ℚ 0 t := by
  rintro ⟨⟨-, -, hinj, -⟩, -⟩
  have := @hinj LinearMap.id 0 (by simp)
  simpa using congrArg (fun f : Module.Dual ℚ ℚ => f 1) this

end Abelian

section Cartan

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- `φ = [c₁₂, c₁₃]` vanishes on a pure tensor `c = a ⊗ b` (`⁅a, a⁆ = 0`).
Catalogue: qt-con-quasi-poisson-group-g. -/
theorem cartanTrivector_tmul (a b : L) : LieAlgebra.cartanTrivector R (a ⊗ₜ[R] b) = 0 := by
  simp [LieAlgebra.cartanTrivector]

/-- `φ` of `c = a ⊗ b + b ⊗ a` is `⁅a, b⁆ ⊗ b ⊗ a + ⁅b, a⁆ ⊗ a ⊗ b`.
Catalogue: qt-con-quasi-poisson-group-g. -/
theorem cartanTrivector_symm (a b : L) :
    LieAlgebra.cartanTrivector R (a ⊗ₜ[R] b + b ⊗ₜ[R] a) =
      ⁅a, b⁆ ⊗ₜ[R] (b ⊗ₜ[R] a) + ⁅b, a⁆ ⊗ₜ[R] (a ⊗ₜ[R] b) := by
  simp [LieAlgebra.cartanTrivector, TensorProduct.add_tmul, TensorProduct.tmul_add]
  abel

end Cartan

section Groups

variable {R : Type*} [CommRing R]

/-- Conjugation on the abelian `𝔾_m` is trivial: `conj (T n) = 1 ⊗ T n`.
Catalogue: qt-con-quasi-poisson-g-variety-g-sts. -/
theorem conjCoaction_T (n : ℤ) : conjCoaction (R := R) (H := R[T;T⁻¹]) (T n) = 1 ⊗ₜ T n := by
  have h : (T n * T (-n) : R[T;T⁻¹]) = 1 := by rw [← T_add, add_neg_cancel, T_zero]
  simp [conjCoaction, comul_T, h]

/-- `π_STS` is skew: `{f, g} = -{g, f}`.
Catalogue: qt-con-quasi-poisson-g-variety-g-sts. -/
theorem stsBracket_skew (G : CategoryTheory.Grp (CommAlgCat R)ᵒᵖ)
    (c : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G) (f g : FunctionAlgebra R G) :
    stsBracket G c f g = -stsBracket G c g f := by
  induction c using TensorProduct.induction_on with
  | zero => simp [stsBracket]
  | tmul x y => simp [stsBracket, wedgeBracket]
  | add c d hc hd =>
    simp only [stsBracket, map_add, LinearMap.add_apply] at *
    rw [hc, hd]; abel

section Hopf

variable {H : Type*} [CommRing H] [HopfAlgebra R H]

/-- `Σ ε(x₁) F(x₂) = F(Σ ε(x₁) x₂)`. -/
theorem lift_counit_mul_apply (F : H →ₗ[R] R) (x : H ⊗[R] H) :
    TensorProduct.lift ((LinearMap.mul R R).compl₁₂ Coalgebra.counit F) x =
      F (TensorProduct.lid R H (Coalgebra.counit.rTensor H x)) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul p q => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- `Σ F(x₁) ε(x₂) = F(Σ x₁ ε(x₂))`. -/
theorem lift_mul_counit_apply (F : H →ₗ[R] R) (x : H ⊗[R] H) :
    TensorProduct.lift ((LinearMap.mul R R).compl₁₂ F Coalgebra.counit) x =
      F (TensorProduct.rid R H (Coalgebra.counit.lTensor H x)) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul p q => simp [mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- An `ε`-derivation `D` satisfies `D ∘ S = -D`. -/
theorem counitDeriv_antipode (D : H →ₗ[R] R)
    (hD : ∀ a b, D (a * b) = Coalgebra.counit a * D b + D a * Coalgebra.counit b) (a : H) :
    D (antipode R a) = -D a := by
  have h1 : D 1 = 0 := by simpa using hD 1 1
  have key : ∀ x : H ⊗[R] H, D (LinearMap.mul' R H x) =
      TensorProduct.lift ((LinearMap.mul R R).compl₁₂ Coalgebra.counit D) x +
        TensorProduct.lift ((LinearMap.mul R R).compl₁₂ D Coalgebra.counit) x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp [hD]
    | add x y hx hy => simp only [map_add, hx, hy]; abel
  have e1 : ∀ y : H ⊗[R] H,
      TensorProduct.lift ((LinearMap.mul R R).compl₁₂ Coalgebra.counit D)
        ((antipode R).rTensor H y) =
      TensorProduct.lift ((LinearMap.mul R R).compl₁₂ Coalgebra.counit D) y := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  have e2 : ∀ y : H ⊗[R] H,
      TensorProduct.lift ((LinearMap.mul R R).compl₁₂ D Coalgebra.counit)
        ((antipode R).rTensor H y) =
      TensorProduct.lift ((LinearMap.mul R R).compl₁₂ (D ∘ₗ antipode R) Coalgebra.counit) y := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  have := key ((antipode R).rTensor H (Coalgebra.comul a))
  rw [mul_antipode_rTensor_comul_apply, Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero,
    e1, e2, lift_counit_mul_apply, lift_mul_counit_apply, Coalgebra.rTensor_counit_comul,
    Coalgebra.lTensor_counit_comul] at this
  simp only [TensorProduct.lid_tmul, TensorProduct.rid_tmul, one_smul, LinearMap.comp_apply]
    at this
  linear_combination -this

/-- Through the conjugation coaction an `ε`-derivation `D` acts as `∂_D - ∂'_D`. -/
theorem coactionField_conjCoaction (D : H →ₗ[R] R)
    (hD : ∀ a b, D (a * b) = Coalgebra.counit a * D b + D a * Coalgebra.counit b) (f : H) :
    coactionField conjCoaction D f = coactionField Coalgebra.comul D f -
      coactionField ((TensorProduct.comm R H H).toLinearMap ∘ₗ Coalgebra.comul) D f := by
  have hS := counitDeriv_antipode D hD
  have key : ∀ x : H ⊗[R] H, TensorProduct.lid R H (D.rTensor H
      (TensorProduct.map (LinearMap.mul' R H ∘ₗ (antipode R).lTensor H) LinearMap.id
        ((TensorProduct.rightComm R H H H) ((Coalgebra.comul (R := R) (A := H)).rTensor H x)))) =
      coactionField Coalgebra.comul D (TensorProduct.rid R H (Coalgebra.counit.lTensor H x)) -
        TensorProduct.lid R H (D.rTensor H (TensorProduct.comm R H H x)) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]; abel
    | tmul a b =>
      have inner : ∀ y : H ⊗[R] H, TensorProduct.lid R H (D.rTensor H
          (TensorProduct.map (LinearMap.mul' R H ∘ₗ (antipode R).lTensor H) LinearMap.id
            ((TensorProduct.rightComm R H H H) (y ⊗ₜ b)))) =
          D (antipode R b) • TensorProduct.lid R H (Coalgebra.counit.rTensor H y) +
            Coalgebra.counit (R := R) b • TensorProduct.lid R H (D.rTensor H y) := by
        intro y
        induction y using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy, smul_add]; abel
        | tmul p q =>
          simp only [LinearMap.rTensor_tmul, TensorProduct.rightComm_tmul,
            TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.lTensor_tmul,
            LinearMap.mul'_apply, LinearMap.id_apply, TensorProduct.lid_tmul, hD,
            counit_antipode]
          module
      simp only [LinearMap.rTensor_tmul, inner, Coalgebra.rTensor_counit_comul,
        TensorProduct.lid_tmul, one_smul, hS, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
        map_smul, TensorProduct.comm_tmul]
      simp only [coactionField, LinearMap.mk₂_apply]
      module
  simp only [coactionField, LinearMap.mk₂_apply] at key ⊢
  rw [conjCoaction, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, key, Coalgebra.lTensor_counit_comul,
    TensorProduct.rid_tmul, one_smul]
  rfl

end Hopf

/-- `G_STS = π_{STS,φ} - a(t)` (`G` by conjugation) has `μ = id` as a multiplicative moment map,
for a classical twist `t` of `c` and `c` invariant under `Ad G` (`IsAdInvariant G c`, GJS's
`c ∈ Sym²(𝔤)^G`; the `𝔤`-invariance in `IsInvariantPairing` does not suffice for disconnected `G`
or in characteristic `p`). It pins the orientation of `stsBracket`: with the first leg
right-invariant the bivector of `-c` has the moment map for `r = t + c`, that is, the bivector of
`c` has the one for `t - c`.
Catalogue: qt-con-quasi-poisson-g-variety-g-sts. -/
theorem isMomentMapOfTensor_id_stsBracket (G : CategoryTheory.Grp (CommAlgCat R)ᵒᵖ)
    (ρ : FunctionAlgebra R G →ₐ[R] FunctionAlgebra R G ⊗[R] FunctionAlgebra R G)
    (hρ : ρ.toLinearMap = conjCoaction) (c t : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G)
    (ht : LieAlgebra.IsClassicalTwist R c t)
    (hAd : IsAdInvariant G c)
    (br : FunctionAlgebra R G →ₗ[R] FunctionAlgebra R G →ₗ[R] FunctionAlgebra R G)
    (hbr : ∀ f g, br f g = stsBracket G (-c) f g - TensorProduct.lift ((LinearMap.mul R _).compl₁₂
      ((coactionField ρ.toLinearMap ∘ₗ TangentLieAlgebra.toDual R G).flip f)
      ((coactionField ρ.toLinearMap ∘ₗ TangentLieAlgebra.toDual R G).flip g)) t) :
    IsMomentMapOfTensor ρ br (t + c) (AlgHom.id R _) := by
  obtain ⟨⟨hcs, -, -⟩, hts, -⟩ := ht
  have hA : ∀ X f, (coactionField ρ.toLinearMap ∘ₗ TangentLieAlgebra.toDual R G) X f =
      rightInvariantField G X f - leftInvariantField G X f := fun X f => by
    rw [LinearMap.comp_apply, hρ]
    exact coactionField_conjCoaction _ X.2 f
  refine ⟨by rw [hρ, AlgHom.toLinearMap_id, LinearMap.lTensor_id, LinearMap.comp_id,
    LinearMap.id_comp], fun h f => ?_⟩
  simp only [AlgHom.toLinearMap_id, LinearMap.id_comp, AlgHom.coe_id, id_eq]
  rw [hbr, map_add]
  have htw : ∀ x ∈ Submodule.span R {s | ∃ a b : TangentLieAlgebra R G, s = a ⊗ₜ b - b ⊗ₜ a},
      TensorProduct.lift ((LinearMap.mul R _).compl₁₂
        ((coactionField ρ.toLinearMap ∘ₗ TangentLieAlgebra.toDual R G).flip f)
          ((rightInvariantField G).flip h) +
        (LinearMap.mul R _).compl₁₂ ((leftInvariantField G).flip h)
          ((coactionField ρ.toLinearMap ∘ₗ TangentLieAlgebra.toDual R G).flip f)) x =
      -TensorProduct.lift ((LinearMap.mul R _).compl₁₂
        ((coactionField ρ.toLinearMap ∘ₗ TangentLieAlgebra.toDual R G).flip h)
        ((coactionField ρ.toLinearMap ∘ₗ TangentLieAlgebra.toDual R G).flip f)) x := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, b, rfl⟩ := hx
      simp only [map_sub, TensorProduct.lift.tmul, LinearMap.add_apply, LinearMap.compl₁₂_apply,
        LinearMap.flip_apply, LinearMap.mul_apply', hA, LinearMap.sub_apply]
      ring
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, neg_add]
    | smul a x _ hx => rw [map_smul, map_smul, hx, smul_neg]
  have hsym : ∀ x : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G,
      TensorProduct.lift ((LinearMap.mul R _).compl₁₂
        ((coactionField ρ.toLinearMap ∘ₗ TangentLieAlgebra.toDual R G).flip f)
          ((rightInvariantField G).flip h) +
        (LinearMap.mul R _).compl₁₂ ((leftInvariantField G).flip h)
          ((coactionField ρ.toLinearMap ∘ₗ TangentLieAlgebra.toDual R G).flip f)) x -
        stsBracket G (-TensorProduct.comm R _ _ x) h f =
      TensorProduct.lift ((LinearMap.mul R _).compl₁₂ ((rightInvariantField G).flip f)
        ((rightInvariantField G).flip h)) x -
      TensorProduct.lift ((LinearMap.mul R _).compl₁₂ ((leftInvariantField G).flip f)
        ((leftInvariantField G).flip h)) (TensorProduct.comm R _ _ x) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp [stsBracket]
    | tmul a b =>
      simp only [stsBracket, wedgeBracket, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
        LinearMap.add_apply, LinearMap.sub_apply, LinearMap.compl₁₂_apply, LinearMap.flip_apply,
        LinearMap.mul_apply', TensorProduct.comm_tmul, hA, map_sub, map_neg, LinearMap.neg_apply]
      ring
    | add x y hx hy =>
      simp only [stsBracket, map_add, neg_add, LinearMap.add_apply] at hx hy ⊢
      linear_combination hx + hy
  have hc := hsym c
  rw [hcs, hAd f h] at hc
  have htc := htw t hts
  linear_combination -hc - htc

/-- Instance: if `O(G)` is cocommutative (`G` abelian) then `∂ = ∂'`, so every `c` is
`Ad(G)`-invariant.
Catalogue: qt-def-classical-twist-triangular-solution-of-the-classical-yang-ba. -/
theorem isAdInvariant_of_comm_comul (G : CategoryTheory.Grp (CommAlgCat R)ᵒᵖ)
    (hG : (TensorProduct.comm R _ _).toLinearMap ∘ₗ Coalgebra.comul =
      (Coalgebra.comul : FunctionAlgebra R G →ₗ[R] FunctionAlgebra R G ⊗[R] FunctionAlgebra R G))
    (c : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G) : IsAdInvariant G c := by
  have h : leftInvariantField G = rightInvariantField G := by
    unfold leftInvariantField rightInvariantField
    rw [hG]
  intro f g
  rw [h]

variable {G : CategoryTheory.Grp (CommAlgCat R)ᵒᵖ} {A : Type*} [CommRing A] [Algebra R A]

/-- If the `𝔤`-action alone spans the vector fields, the variety is nondegenerate.
Catalogue: qt-def-nondegenerate-quasi-poisson-g-variety. -/
theorem isNondegenerate_of_action {φ} (X : QuasiPoissonGVariety G A φ)
    (h : ∀ D : Derivation R A A, (D : A →ₗ[R] A) ∈ Submodule.span A (Set.range X.action)) :
    X.IsNondegenerate :=
  fun D => Submodule.span_mono Set.subset_union_left (h D)

/-- If the Hamiltonian fields alone span the vector fields (symplectic), it is nondegenerate.
Catalogue: qt-def-nondegenerate-quasi-poisson-g-variety. -/
theorem isNondegenerate_of_bracket {φ} (X : QuasiPoissonGVariety G A φ)
    (h : ∀ D : Derivation R A A, (D : A →ₗ[R] A) ∈ Submodule.span A (Set.range X.bracket)) :
    X.IsNondegenerate :=
  fun D => Submodule.span_mono Set.subset_union_right (h D)

/-- With trivial dressing (`r = 0`) a moment map is a `G`-equivariant map whose pullbacks
Poisson-commute with everything (a moment map to `G` with zero Poisson structure).
Catalogue: qt-def-multiplicative-moment-map. -/
theorem isMomentMapOfTensor_zero_iff (ρ : A →ₐ[R] FunctionAlgebra R G ⊗[R] A)
    (br : A →ₗ[R] A →ₗ[R] A) (μ : FunctionAlgebra R G →ₐ[R] A) :
    IsMomentMapOfTensor ρ br 0 μ ↔
      (ρ.toLinearMap ∘ₗ μ.toLinearMap = μ.toLinearMap.lTensor _ ∘ₗ conjCoaction ∧
        ∀ h f, br (μ h) f = 0) := by
  simp [IsMomentMapOfTensor]

/-- For `r = x ⊗ y`: `{μ h, f} = a(x) f · μ(∂_y h) + μ(∂'_x h) · a(y) f`.
Catalogue: qt-def-multiplicative-moment-map. -/
theorem isMomentMapOfTensor_tmul_iff (ρ : A →ₐ[R] FunctionAlgebra R G ⊗[R] A)
    (br : A →ₗ[R] A →ₗ[R] A) (μ : FunctionAlgebra R G →ₐ[R] A) (x y : TangentLieAlgebra R G) :
    IsMomentMapOfTensor ρ br (x ⊗ₜ y) μ ↔
      (ρ.toLinearMap ∘ₗ μ.toLinearMap = μ.toLinearMap.lTensor _ ∘ₗ conjCoaction ∧ ∀ h f,
        br (μ h) f = coactionField ρ.toLinearMap (TangentLieAlgebra.toDual R G x) f *
            μ (rightInvariantField G y h) +
          μ (leftInvariantField G x h) *
            coactionField ρ.toLinearMap (TangentLieAlgebra.toDual R G y) f) := by
  simp [IsMomentMapOfTensor]

/-- With trivial dressing (`r = 0`) the moment map of a Hamiltonian variety is Poisson-central.
Catalogue: qt-def-hamiltonian-g-space-multiplicative. -/
theorem HamiltonianGPoissonVariety.bracket_moment_eq_zero {P : PoissonGroup R G}
    (X : HamiltonianGPoissonVariety A P 0) (h : FunctionAlgebra R G) (f : A) :
    X.bracket (X.moment h) f = 0 :=
  ((isMomentMapOfTensor_zero_iff _ _ _).1 X.isMomentMap).2 h f

/-- The moment map of a Hamiltonian variety is equivariant for conjugation on `G`.
Catalogue: qt-def-hamiltonian-g-space-multiplicative. -/
theorem HamiltonianGPoissonVariety.coaction_moment {P : PoissonGroup R G} {r}
    (X : HamiltonianGPoissonVariety A P r) (h : FunctionAlgebra R G) :
    X.coaction (X.moment h) = X.moment.toLinearMap.lTensor _ (conjCoaction h) :=
  LinearMap.congr_fun X.isMomentMap.1 h

/-- With `r = 0` fusion leaves the bivector unchanged.
Catalogue: qt-con-fusion-product-of-hamiltonian-poisson-g-spaces. -/
theorem fusionBracket_zero (ρ₁ ρ₂ : A →ₐ[R] FunctionAlgebra R G ⊗[R] A) (π : A →ₗ[R] A →ₗ[R] A) :
    fusionBracket ρ₁ ρ₂ π 0 = π := by
  ext f g
  simp [fusionBracket]

/-- For `r = x ⊗ y`: `{f, g}_fus = {f, g} - (a₁(x) f a₂(y) g - a₁(x) g a₂(y) f)`.
Catalogue: qt-con-fusion-product-of-hamiltonian-poisson-g-spaces. -/
theorem fusionBracket_tmul (ρ₁ ρ₂ : A →ₐ[R] FunctionAlgebra R G ⊗[R] A) (π : A →ₗ[R] A →ₗ[R] A)
    (x y : TangentLieAlgebra R G) (f g : A) :
    fusionBracket ρ₁ ρ₂ π (x ⊗ₜ y) f g = π f g -
      (coactionField ρ₁.toLinearMap (TangentLieAlgebra.toDual R G x) f *
          coactionField ρ₂.toLinearMap (TangentLieAlgebra.toDual R G y) g -
        coactionField ρ₁.toLinearMap (TangentLieAlgebra.toDual R G x) g *
          coactionField ρ₂.toLinearMap (TangentLieAlgebra.toDual R G y) f) := by
  simp [fusionBracket, wedgeBracket]

/-- Fusing with the trivial action on the second factor returns the first coaction.
Catalogue: qt-con-fusion-product-of-hamiltonian-poisson-g-spaces. -/
theorem fusionCoaction_includeRight {H : Type*} [CommRing H] [HopfAlgebra R H]
    (ρ₁ : A →ₐ[R] H ⊗[R] A) : fusionCoaction ρ₁ Algebra.TensorProduct.includeRight = ρ₁ := by
  ext f
  simp only [fusionCoaction, AlgHom.comp_apply]
  induction ρ₁ f using TensorProduct.induction_on with
  | zero => simp
  | tmul h a => simp [Algebra.TensorProduct.assoc_symm_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- For the trivial action every function on the fibre is invariant.
Catalogue: qt-def-hamiltonian-reduction. -/
theorem hamiltonianReductionRing_includeRight {H : Type*} [CommRing H] [HopfAlgebra R H]
    (μ : H →ₐ[R] A) (ξ : H →ₐ[R] R) :
    hamiltonianReductionRing Algebra.TensorProduct.includeRight μ ξ = ⊤ := by
  refine eq_top_iff.mpr fun y _ => ?_
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
  simp only [hamiltonianReductionRing, Subalgebra.mem_map]
  exact ⟨f, by simp, rfl⟩

/-- An empty fibre `μ⁻¹(ξ)` has the zero ring as reduction (the empty scheme).
Catalogue: qt-def-hamiltonian-reduction. -/
theorem subsingleton_hamiltonianReductionRing {H : Type*} [CommRing H] [HopfAlgebra R H]
    (ρ : A →ₐ[R] H ⊗[R] A) (μ : H →ₐ[R] A) (ξ : H →ₐ[R] R)
    (h : Ideal.map μ (RingHom.ker ξ) = ⊤) : Subsingleton (hamiltonianReductionRing ρ μ ξ) := by
  have : Subsingleton (A ⧸ Ideal.map μ (RingHom.ker ξ)) := Ideal.Quotient.subsingleton_iff.mpr h
  exact ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩

end Groups

section Trivial

variable {R : Type*} [CommRing R]

/-- The orbit comorphism of `GL₁` followed by `p ⊗ q ↦ p S(q)` is `T ↦ T²`. -/
theorem glOne_orbit_sq (n : ℤ) :
    (Ideal.Quotient.liftₐ (Ideal.span {(T 1 ⊗ₜ T 1 - 1 : R[T;T⁻¹] ⊗[R] R[T;T⁻¹])})
        (Algebra.TensorProduct.lift (AlgHom.id R R[T;T⁻¹]) (antipodeAlgHom R R[T;T⁻¹])
          fun _ _ => .all _ _) (fun a ha => by
            obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.mp ha
            rw [map_mul, map_sub, map_one, Algebra.TensorProduct.lift_tmul, AlgHom.id_apply,
              antipodeAlgHom_apply, antipode_T, ← T_add, add_neg_cancel, T_zero, sub_self,
              mul_zero])).comp
      ((Ideal.Quotient.mkₐ R _).comp
        ((Algebra.TensorProduct.map (AlgHom.id R _) (antipodeAlgHom R R[T;T⁻¹])).comp
          (Bialgebra.comulAlgHom R R[T;T⁻¹]))) (T n) = T (2 * n) := by
  simp only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, comul_T,
    Algebra.TensorProduct.map_tmul, AlgHom.id_apply, antipodeAlgHom_apply, antipode_T,
    Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.liftₐ_apply]
  erw [Ideal.Quotient.lift_mk]
  rw [AlgHom.coe_toRingHom, Algebra.TensorProduct.lift_tmul, AlgHom.id_apply,
    antipodeAlgHom_apply, antipode_T, neg_neg, ← T_add, two_mul]

variable {G : CategoryTheory.Grp (CommAlgCat R)ᵒᵖ} {A : Type*} [CommRing A] [Algebra R A]

variable (G A) in
/-- The trivial action of `G` on `Spec A`, coaction `f ↦ 1 ⊗ f`. -/
def trivialGVariety : GVariety G A where
  coaction := Algebra.TensorProduct.includeRight
  coassoc := by
    ext f
    simp [Algebra.TensorProduct.one_def]
  counit := by
    ext f
    simp

/-- The trivial action has zero infinitesimal action (`x(1) = 0` for an `ε`-derivation). -/
theorem trivialGVariety_action (x : TangentLieAlgebra R G) (f : A) :
    (trivialGVariety G A).action x f = 0 := by
  have h := x.2 1 1
  have h1 : TangentLieAlgebra.toDual R G x 1 = 0 := by
    have : TangentLieAlgebra.toDual R G x (1 * 1) =
        Coalgebra.counit (R := R) (1 : FunctionAlgebra R G) * TangentLieAlgebra.toDual R G x 1 +
          TangentLieAlgebra.toDual R G x 1 * Coalgebra.counit (R := R) (1 : FunctionAlgebra R G) :=
      h
    simp only [mul_one, Bialgebra.counit_one, one_mul] at this
    linear_combination -this
  simp [GVariety.action, coactionField, trivialGVariety, h1]

variable (G A) in
/-- The trivial action with the zero bracket, a quasi-Poisson `G_φ`-variety for every `φ`. -/
def trivialQuasiPoisson (φ) : QuasiPoissonGVariety G A φ where
  toGVariety := trivialGVariety G A
  bracket := 0
  bracket_self _ := rfl
  leibniz _ _ _ := by simp
  invariant f g := by
    have h0 : TensorProduct.lift (0 : A →ₗ[R] A →ₗ[R] A) = 0 :=
      TensorProduct.ext' fun _ _ => by simp
    simp [h0, TensorProduct.map_zero_right]
  jacobi f g h := by
    have h0 : coactionField (trivialGVariety G A).coaction.toLinearMap ∘ₗ
        TangentLieAlgebra.toDual R G = 0 :=
      LinearMap.ext fun x => LinearMap.ext fun f => trivialGVariety_action x f
    have hz : (LinearMap.mul R A).compl₁₂ ((0 : TangentLieAlgebra R G →ₗ[R] A →ₗ[R] A).flip f)
        (TensorProduct.lift ((LinearMap.mul R A).compl₁₂
          ((0 : TangentLieAlgebra R G →ₗ[R] A →ₗ[R] A).flip g)
          ((0 : TangentLieAlgebra R G →ₗ[R] A →ₗ[R] A).flip h))) = 0 := by
      ext; simp
    have hl : TensorProduct.lift (0 : TangentLieAlgebra R G →ₗ[R]
        TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G →ₗ[R] A) = 0 :=
      TensorProduct.ext' fun _ _ => by simp
    simp only [LinearMap.zero_apply, add_zero, trivectorBracket, h0, hz, hl, neg_zero]

/-- Instance: the point `Spec R` (trivial action, zero bracket) is nondegenerate, having no
nonzero derivation.
Catalogue: qt-def-nondegenerate-quasi-poisson-g-variety. -/
theorem trivialQuasiPoisson_isNondegenerate (φ) :
    (trivialQuasiPoisson G R φ).IsNondegenerate := by
  intro D
  have hD : (D : R →ₗ[R] R) = 0 := LinearMap.ext fun r => by
    simpa using D.map_algebraMap r
  rw [hD]
  exact Submodule.zero_mem _

/-- Non-instance: `𝔸¹ = Spec ℚ[X]` with the trivial action and zero bracket is degenerate:
`d/dX` is not in the span of the (zero) fields `a(x)` and `{f, -}`.
Catalogue: qt-def-nondegenerate-quasi-poisson-g-variety. -/
theorem not_trivialQuasiPoisson_isNondegenerate {G : CategoryTheory.Grp (CommAlgCat ℚ)ᵒᵖ} (φ) :
    ¬ (trivialQuasiPoisson G (Polynomial ℚ) φ).IsNondegenerate := by
  intro h
  have hle : Set.range (trivialGVariety G (Polynomial ℚ)).action ∪
      Set.range (0 : Polynomial ℚ →ₗ[ℚ] Polynomial ℚ →ₗ[ℚ] Polynomial ℚ) ⊆ {0} := by
    rintro _ (⟨x, rfl⟩ | ⟨f, rfl⟩)
    · exact LinearMap.ext fun f => trivialGVariety_action x f
    · rfl
  have h0 := Submodule.span_mono hle (h Polynomial.derivative')
  rw [Submodule.span_zero_singleton, Submodule.mem_bot] at h0
  simpa using LinearMap.congr_fun h0 Polynomial.X

end Trivial

namespace QuasiPoissonSanity

open CategoryTheory Opposite

/-- The multiplicative group `𝔾_m = Spec ℚ[T, T⁻¹]`. -/
abbrev Gm : Grp (CommAlgCat.{0} ℚ)ᵒᵖ := Grp.mk (op (CommAlgCat.of ℚ ℚ[T;T⁻¹]))

/-- `O(𝔾_m) = ℚ[T, T⁻¹]`. -/
abbrev O : Type := FunctionAlgebra ℚ Gm

/-- `Δ T^n = T^n ⊗ T^n` in `O(𝔾_m)`. -/
theorem comul_T' (n : ℤ) : Coalgebra.comul (R := ℚ) (A := O) (T n) = T n ⊗ₜ T n :=
  comul_T n

/-- `ε T^n = 1` in `O(𝔾_m)`. -/
theorem counit_T' (n : ℤ) : Coalgebra.counit (R := ℚ) (A := O) (T n) = 1 :=
  counit_T n

/-- `S T^n = T^(-n)` in `O(𝔾_m)`. -/
theorem antipode_T' (n : ℤ) : antipode ℚ (A := O) (T n) = T (-n) :=
  antipode_T n

/-- Induction on `O(𝔾_m)` over sums of monomials `c T^n`. -/
theorem O_induction {motive : O → Prop} (f : O)
    (add : ∀ p q, motive p → motive q → motive (p + q))
    (smul : ∀ (c : ℚ) (n : ℤ), motive (c • T n)) : motive f := by
  refine LaurentPolynomial.induction_on' (R := ℚ) f add fun n c => ?_
  have : (LaurentPolynomial.C c * T n : ℚ[T;T⁻¹]) = c • T n := by
    rw [← LaurentPolynomial.smul_eq_C_mul]
  rw [this]; exact smul c n

/-- Linear maps out of `O(𝔾_m)` agree if they agree on the monomials. -/
theorem O_lhom_ext {M : Type*} [AddCommGroup M] [Module ℚ M] {φ ψ : O →ₗ[ℚ] M}
    (h : ∀ n : ℤ, φ (T n) = ψ (T n)) : φ = ψ := by
  refine LinearMap.ext fun f => ?_
  induction f using O_induction with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | smul c n => rw [map_smul, map_smul, h]

/-- Instance: every `c ∈ Lie 𝔾_m ⊗ Lie 𝔾_m` is `Ad(𝔾_m)`-invariant (`O(𝔾_m)` is cocommutative).
Catalogue: qt-def-classical-twist-triangular-solution-of-the-classical-yang-ba. -/
theorem isAdInvariant_Gm (c : TangentLieAlgebra ℚ Gm ⊗[ℚ] TangentLieAlgebra ℚ Gm) :
    IsAdInvariant Gm c :=
  isAdInvariant_of_comm_comul Gm (O_lhom_ext fun n => by
    show TensorProduct.comm ℚ O O (Coalgebra.comul (T n)) = Coalgebra.comul (T n)
    erw [comul_T', TensorProduct.comm_tmul]) c

/-- The left regular action of `𝔾_m` on itself, coaction `Δ`. -/
def leftRegular : GVariety Gm O where
  coaction := Bialgebra.comulAlgHom ℚ O
  coassoc := (Coalgebra.coassoc_symm (R := ℚ) (A := O)).symm
  counit := LinearMap.ext fun f => by
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
      Bialgebra.comulAlgHom_apply, LinearEquiv.coe_coe, LinearMap.id_apply]
    erw [Coalgebra.rTensor_counit_comul]
    simp

/-- `f ↦ f'(1)`: `T n ↦ n`. -/
def derivOne : O →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (fun n : ℤ => (n : ℚ)) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

/-- `(T^n)'(1) = n`. -/
@[simp] theorem derivOne_T (n : ℤ) : derivOne (T n) = n := by
  show Finsupp.linearCombination ℚ (fun n : ℤ => (n : ℚ)) (Finsupp.single n 1) = n
  simp

/-- `f ↦ f'(1)` is an `ε`-derivation. -/
theorem derivOne_mul (a b : O) : derivOne (a * b) =
    Coalgebra.counit (R := ℚ) a * derivOne b + derivOne a * Coalgebra.counit (R := ℚ) b := by
  induction a using O_induction with
  | add p q hp hq => simp only [add_mul, map_add, hp, hq]; ring
  | smul c m =>
    induction b using O_induction with
    | add p q hp hq => simp only [mul_add, map_add, hp, hq]; ring
    | smul d n =>
      rw [smul_mul_smul_comm, ← T_add (R := ℚ)]
      simp only [map_smul, derivOne_T, counit_T', smul_eq_mul]
      push_cast; ring

/-- The tangent vector `x = T d/dT` at `1 ∈ 𝔾_m`, spanning `Lie 𝔾_m`. -/
def x : TangentLieAlgebra ℚ Gm := ⟨WithConv.toConv derivOne, derivOne_mul⟩

/-- `x` as a functional is `f ↦ f'(1)`. -/
@[simp] theorem toDual_x (f : O) : TangentLieAlgebra.toDual ℚ Gm x f = derivOne f := rfl

/-- A tangent vector at `1 ∈ 𝔾_m` is determined by its value on `T`. -/
theorem tangent_T (X : TangentLieAlgebra ℚ Gm) (n : ℤ) :
    TangentLieAlgebra.toDual ℚ Gm X (T n) = n * TangentLieAlgebra.toDual ℚ Gm X (T 1) := by
  have hD : ∀ a b : O, TangentLieAlgebra.toDual ℚ Gm X (a * b) =
      Coalgebra.counit (R := ℚ) a * TangentLieAlgebra.toDual ℚ Gm X b +
        TangentLieAlgebra.toDual ℚ Gm X a * Coalgebra.counit (R := ℚ) b := X.2
  induction n using Int.induction_on with
  | zero => have := hD 1 1; simp only [mul_one, Bialgebra.counit_one, one_mul] at this
            simp [T_zero]; linarith
  | succ k ih =>
    rw [T_add, hD, counit_T', counit_T', ih]; push_cast; ring
  | pred k ih =>
    have h := hD (T (-(k : ℤ) - 1)) (T 1)
    rw [← T_add, counit_T', counit_T', show -(k : ℤ) - 1 + 1 = -k by ring, ih] at h
    push_cast at h ⊢; linarith

/-- `Lie 𝔾_m = ℚ x`: `X = X(T) x`. -/
theorem tangent_eq (X : TangentLieAlgebra ℚ Gm) :
    X = TangentLieAlgebra.toDual ℚ Gm X (T 1) • x := by
  have hinj : Function.Injective (TangentLieAlgebra.toDual ℚ Gm) := by
    intro a b h
    exact Subtype.ext (congrArg WithConv.toConv h)
  apply hinj
  rw [map_smul]
  refine O_lhom_ext fun n => ?_
  rw [LinearMap.smul_apply, toDual_x, derivOne_T, tangent_T, smul_eq_mul, mul_comm]

/-- `r = -½ x ⊗ x`, symmetric part `c = -½ x ⊗ x`. -/
def rGm : TangentLieAlgebra ℚ Gm ⊗[ℚ] TangentLieAlgebra ℚ Gm := (-(1 / 2) : ℚ) • (x ⊗ₜ x)

/-- `ξ(X) = X(T)`, with `ξ(x) = 1`. -/
def evT : Module.Dual ℚ (TangentLieAlgebra ℚ Gm) :=
  LinearMap.applyₗ (T 1 : O) ∘ₗ TangentLieAlgebra.toDual ℚ Gm

/-- `evT X = X(T)`. -/
theorem evT_apply (X : TangentLieAlgebra ℚ Gm) :
    evT X = TangentLieAlgebra.toDual ℚ Gm X (T 1) := rfl

/-- `r₊ξ = -½ ξ(x) x`. -/
theorem rplus (ξ : Module.Dual ℚ (TangentLieAlgebra ℚ Gm)) :
    TensorProduct.lid ℚ _ (ξ.rTensor _ rGm) = (-(1 / 2) * ξ x) • x := by
  simp [rGm, mul_smul]

/-- `O(𝔾_m²) = ℚ[x^±, y^±]`, the monomial `x^a y^b` being `single (a, b) 1`. -/
abbrev A2 : Type := AddMonoidAlgebra ℚ (ℤ × ℤ)

/-- The log-canonical form `ω((a, b), (c, d)) = a d - b c`. -/
def omega (α β : ℤ × ℤ) : ℚ := ((α.1 * β.2 - α.2 * β.1 : ℤ) : ℚ)

/-- `ω` is additive in the second slot. -/
theorem omega_add_right (α β γ : ℤ × ℤ) : omega α (β + γ) = omega α β + omega α γ := by
  simp only [omega, Prod.fst_add, Prod.snd_add]; push_cast; ring

/-- `ω` is additive in the first slot. -/
theorem omega_add_left (α β γ : ℤ × ℤ) : omega (α + β) γ = omega α γ + omega β γ := by
  simp only [omega, Prod.fst_add, Prod.snd_add]; push_cast; ring

/-- `ω` is skew. -/
theorem omega_swap (α β : ℤ × ℤ) : omega β α = -omega α β := by
  simp only [omega]; push_cast; ring

/-- A linear map out of `A2` by its values on monomials. -/
def A2lift {M : Type*} [AddCommGroup M] [Module ℚ M] (v : ℤ × ℤ → M) : A2 →ₗ[ℚ] M :=
  Finsupp.linearCombination ℚ v ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

/-- `A2lift v` on a monomial. -/
theorem A2lift_single {M : Type*} [AddCommGroup M] [Module ℚ M] (v : ℤ × ℤ → M) (α : ℤ × ℤ)
    (a : ℚ) : A2lift v (AddMonoidAlgebra.single α a) = a • v α := by
  show Finsupp.linearCombination ℚ v (Finsupp.single α a) = _
  simp

/-- The log-canonical bracket `{x^α, x^β} = ω(α, β) x^(α + β)`. -/
def logBracket : A2 →ₗ[ℚ] A2 →ₗ[ℚ] A2 :=
  A2lift fun α => A2lift fun β => AddMonoidAlgebra.single (α + β) (omega α β)

/-- `{a x^α, b x^β} = ω(α, β) a b x^(α + β)`. -/
theorem logBracket_single (α β : ℤ × ℤ) (a b : ℚ) :
    logBracket (AddMonoidAlgebra.single α a) (AddMonoidAlgebra.single β b) =
      AddMonoidAlgebra.single (α + β) (omega α β * a * b) := by
  simp only [logBracket, A2lift_single, LinearMap.smul_apply, AddMonoidAlgebra.smul_single']
  congr 1; ring

/-- The log-canonical bracket is skew. -/
theorem logBracket_skew (f g : A2) : logBracket f g = -logBracket g f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq, neg_add]
  | single α a =>
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq, neg_add]
    | single β b =>
      rw [logBracket_single, logBracket_single, ← AddMonoidAlgebra.single_neg, add_comm β,
        omega_swap]
      congr 1; ring

/-- The log-canonical bracket is alternating. -/
theorem logBracket_self (f : A2) : logBracket f f = 0 := by
  have h := logBracket_skew f f
  have h2 : (2 : ℚ) • logBracket f f = 0 := by
    rw [two_smul]; nth_rewrite 1 [h]; exact neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- The log-canonical bracket is a derivation in its second argument. -/
theorem logBracket_leibniz (f g h : A2) :
    logBracket f (g * h) = logBracket f g * h + g * logBracket f h := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq, add_mul, mul_add]; abel
  | single α a =>
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq => simp only [map_add, add_mul, hp, hq]; abel
    | single β b =>
      induction h using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add p q hp hq => simp only [map_add, mul_add, hp, hq]; abel
      | single γ c =>
        simp only [AddMonoidAlgebra.single_mul_single, logBracket_single]
        rw [show α + (β + γ) = α + β + γ by abel, show β + (α + γ) = α + β + γ by abel,
          ← AddMonoidAlgebra.single_add, omega_add_right]
        congr 1; ring

/-- The Jacobi identity of the log-canonical bracket, in Leibniz form. -/
theorem logBracket_jacobi (f g h : A2) : logBracket f (logBracket g h) =
    logBracket (logBracket f g) h + logBracket g (logBracket f h) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]; abel
  | single α a =>
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]; abel
    | single β b =>
      induction h using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add p q hp hq => simp only [map_add, hp, hq]; abel
      | single γ c =>
        simp only [logBracket_single]
        rw [show α + (β + γ) = α + β + γ by abel, show β + (α + γ) = α + β + γ by abel,
          ← AddMonoidAlgebra.single_add, omega_add_right, omega_add_right,
          omega_add_left]
        congr 1
        have := omega_swap α β
        linear_combination (-(a * b * c * omega α γ)) * this

/-- Linear maps out of `O(𝔾_m²)` agree if they agree on the monomials. -/
theorem A2_lhom_ext {M : Type*} [AddCommGroup M] [Module ℚ M] {φ ψ : A2 →ₗ[ℚ] M}
    (h : ∀ α, φ (AddMonoidAlgebra.single α 1) = ψ (AddMonoidAlgebra.single α 1)) : φ = ψ := by
  refine LinearMap.ext fun f => ?_
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | single α a =>
    rw [show AddMonoidAlgebra.single α a = a • AddMonoidAlgebra.single α (1 : ℚ) by
      rw [AddMonoidAlgebra.smul_single', mul_one], map_smul, map_smul, h]

/-- The monomials of the scaling coaction, `x^a y^b ↦ T^a ⊗ x^a y^b`. -/
def scaleHom : Multiplicative (ℤ × ℤ) →* O ⊗[ℚ] A2 where
  toFun m := T m.toAdd.1 ⊗ₜ AddMonoidAlgebra.single m.toAdd 1
  map_one' := by
    simp only [toAdd_one, Prod.fst_zero, T_zero]
    rfl
  map_mul' m n := by
    simp only [toAdd_mul, Prod.fst_add, T_add, Algebra.TensorProduct.tmul_mul_tmul,
      AddMonoidAlgebra.single_mul_single, mul_one]

/-- The coaction of `𝔾_m` scaling the first coordinate of `𝔾_m²`: `t · (x, y) = (t x, y)`. -/
def scaleCoaction : A2 →ₐ[ℚ] O ⊗[ℚ] A2 := AddMonoidAlgebra.lift ℚ (O ⊗[ℚ] A2) (ℤ × ℤ) scaleHom

/-- `ρ (a x^α) = T^(α₁) ⊗ a x^α`. -/
theorem scaleCoaction_single (α : ℤ × ℤ) (a : ℚ) :
    scaleCoaction (AddMonoidAlgebra.single α a) = T α.1 ⊗ₜ AddMonoidAlgebra.single α a := by
  rw [scaleCoaction, AddMonoidAlgebra.lift_single]
  show a • (T α.1 ⊗ₜ AddMonoidAlgebra.single α 1) = _
  rw [← TensorProduct.tmul_smul, AddMonoidAlgebra.smul_single', mul_one]

/-- `𝔾_m` acting on `𝔾_m²` by scaling the first coordinate. -/
def scaleVariety : GVariety Gm A2 where
  coaction := scaleCoaction
  coassoc := A2_lhom_ext fun α => by
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
      scaleCoaction_single, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearEquiv.coe_coe]
    erw [comul_T']
    rfl
  counit := A2_lhom_ext fun α => by
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
      scaleCoaction_single, LinearMap.rTensor_tmul, LinearEquiv.coe_coe, LinearMap.id_apply]
    erw [counit_T']
    simp

/-- The log-canonical bracket is invariant under the scaling coaction. -/
theorem scaleCoaction_logBracket (f g : A2) : scaleCoaction (logBracket f g) =
    TensorProduct.map (LinearMap.mul' ℚ O) (TensorProduct.lift logBracket)
      (tensorTensorTensorComm ℚ _ _ _ _ (scaleCoaction f ⊗ₜ scaleCoaction g)) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq =>
    simp only [map_add, LinearMap.add_apply, TensorProduct.add_tmul, hp, hq]
  | single α a =>
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq => simp only [map_add, TensorProduct.tmul_add, hp, hq]
    | single β b =>
      simp only [logBracket_single, scaleCoaction_single, tensorTensorTensorComm_tmul,
        TensorProduct.map_tmul, LinearMap.mul'_apply, TensorProduct.lift.tmul, Prod.fst_add,
        T_add]

/-- The zero Poisson structure on `𝔾_m` (the only multiplicative one: `dim 𝔤 = 1`). -/
def zeroPoissonGm : PoissonGroup ℚ Gm where
  bracket := 0
  bracket_self _ := rfl
  jacobi _ _ _ := by simp
  leibniz _ _ _ := by simp
  comul_bracket _ _ := by
    have h0 : TensorProduct.lift (0 : O →ₗ[ℚ] O →ₗ[ℚ] O) = 0 :=
      TensorProduct.ext' fun _ _ => by simp
    simp [PoissonAlgebra.tensorBracket, h0, TensorProduct.map_zero_left,
      TensorProduct.map_zero_right]

/-- The log-canonical Poisson torus `(𝔾_m², {x, y} = x y)` with `𝔾_m` scaling `x`, a Poisson
`(𝔾_m, 0)`-variety. -/
def logPoisson : PoissonGVariety Gm A2 zeroPoissonGm where
  toGVariety := scaleVariety
  bracket := logBracket
  bracket_self := logBracket_self
  jacobi := logBracket_jacobi
  leibniz := logBracket_leibniz
  poissonAction f g := by
    have h0 : TensorProduct.lift zeroPoissonGm.bracket = 0 :=
      TensorProduct.ext' fun _ _ => by simp [zeroPoissonGm]
    rw [h0, TensorProduct.map_zero_left, add_zero]
    exact scaleCoaction_logBracket f g

/-- The monomials of the moment map, `T^n ↦ y^n`. -/
def momentHom : Multiplicative ℤ →* A2 where
  toFun n := AddMonoidAlgebra.single ((0 : ℤ), n.toAdd) 1
  map_one' := rfl
  map_mul' m n := by
    rw [AddMonoidAlgebra.single_mul_single, mul_one, Prod.mk_add_mk, add_zero, toAdd_mul]

/-- The moment map `μ : 𝔾_m² → 𝔾_m`, `(x, y) ↦ y`. -/
def momentGm : O →ₐ[ℚ] A2 := AddMonoidAlgebra.lift ℚ A2 ℤ momentHom

/-- `μ (T^n) = y^n`. -/
theorem momentGm_T (n : ℤ) : momentGm (T n) = AddMonoidAlgebra.single ((0 : ℤ), n) 1 := by
  show AddMonoidAlgebra.lift ℚ A2 ℤ momentHom (AddMonoidAlgebra.single n 1) = _
  rw [AddMonoidAlgebra.lift_single, one_smul]
  rfl

/-- Conjugation on the abelian `𝔾_m` is trivial. -/
theorem conjCoaction_Gm (n : ℤ) : conjCoaction (R := ℚ) (H := O) (T n) = 1 ⊗ₜ T n :=
  conjCoaction_T n

/-- `a(x) (b x^β) = β₁ b x^β`: `x` acts by `x ∂ₓ`. -/
theorem action_x_single (β : ℤ × ℤ) (b : ℚ) :
    coactionField scaleCoaction.toLinearMap (TangentLieAlgebra.toDual ℚ Gm x)
      (AddMonoidAlgebra.single β b) = AddMonoidAlgebra.single β ((β.1 : ℚ) * b) := by
  simp only [coactionField, LinearMap.mk₂_apply, AlgHom.toLinearMap_apply, scaleCoaction_single,
    LinearMap.rTensor_tmul, toDual_x, derivOne_T, TensorProduct.lid_tmul,
    AddMonoidAlgebra.smul_single']

/-- `∂_x T^n = n T^n`. -/
theorem rightField_x_T (n : ℤ) : rightInvariantField Gm x (T n) = (n : ℚ) • T n := by
  simp only [rightInvariantField, LinearMap.coe_comp, Function.comp_apply, coactionField,
    LinearMap.mk₂_apply]
  erw [comul_T']
  simp

/-- `∂'_x T^n = n T^n`. -/
theorem leftField_x_T (n : ℤ) : leftInvariantField Gm x (T n) = (n : ℚ) • T n := by
  simp only [leftInvariantField, LinearMap.coe_comp, Function.comp_apply, coactionField,
    LinearMap.mk₂_apply, LinearEquiv.coe_coe]
  erw [comul_T']
  simp

/-- Instance (moment map): on the log-canonical torus `μ = y` is a moment map for
`r = -½ x ⊗ x`: `{y, f} = -(x ∂ₓ f) y = -½ (a(x) f · μ(∂_x T) + μ(∂'_x T) · a(x) f)`.
Catalogue: qt-def-multiplicative-moment-map. -/
theorem isMomentMapOfTensor_logTorus :
    IsMomentMapOfTensor scaleCoaction logBracket rGm momentGm := by
  refine ⟨O_lhom_ext fun n => ?_, fun h f => ?_⟩
  · simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply]
    erw [conjCoaction_Gm]
    rw [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, momentGm_T, scaleCoaction_single,
      T_zero]
  · rw [rGm, map_smul, TensorProduct.lift.tmul]
    simp only [LinearMap.add_apply, LinearMap.compl₁₂_apply, LinearMap.coe_comp,
      Function.comp_apply, LinearMap.flip_apply, LinearMap.mul_apply', AlgHom.toLinearMap_apply]
    show logBracket (momentGm h) f = (-(1 / 2) : ℚ) • (coactionField scaleCoaction.toLinearMap
        (TangentLieAlgebra.toDual ℚ Gm x) f * momentGm (rightInvariantField Gm x h) +
      momentGm (leftInvariantField Gm x h) *
        coactionField scaleCoaction.toLinearMap (TangentLieAlgebra.toDual ℚ Gm x) f)
    induction h using O_induction with
    | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq, mul_add, add_mul]; module
    | smul c n =>
      induction f using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add p q hp hq => simp only [map_add, hp, hq, mul_add, add_mul]; module
      | single β b =>
        simp only [map_smul, rightField_x_T, leftField_x_T, momentGm_T,
          action_x_single, AddMonoidAlgebra.smul_single', AddMonoidAlgebra.single_mul_single,
          logBracket_single, smul_add]
        rw [add_comm ((0 : ℤ), n) β, ← AddMonoidAlgebra.single_add]
        congr 1
        simp only [omega]; push_cast; ring

/-- Non-instance (moment map): `μ = y` is not a moment map for `r = 0`, since
`{y, x} = -x y ≠ 0`.
Catalogue: qt-def-multiplicative-moment-map. -/
theorem not_isMomentMapOfTensor_logTorus_zero :
    ¬ IsMomentMapOfTensor scaleCoaction logBracket 0 momentGm := by
  intro h
  have := ((isMomentMapOfTensor_zero_iff _ _ _).1 h).2 (T 1)
    (AddMonoidAlgebra.single ((1 : ℤ), (0 : ℤ)) 1)
  rw [momentGm_T, logBracket_single] at this
  simp [omega] at this

/-- Instance (Hamiltonian): the log-canonical torus with `μ = y` is a Hamiltonian
`(𝔾_m, 0)`-Poisson variety for `r = -½ x ⊗ x`.
Catalogue: qt-def-hamiltonian-g-space-multiplicative. -/
theorem exists_hamiltonianGPoissonVariety_logTorus :
    ∃ X : HamiltonianGPoissonVariety A2 zeroPoissonGm rGm,
      X.toPoissonGVariety = logPoisson ∧ X.moment = momentGm :=
  ⟨{ toPoissonGVariety := logPoisson, moment := momentGm,
     isMomentMap := isMomentMapOfTensor_logTorus }, rfl, rfl⟩

/-- The monomials of `μ = x`, `T^n ↦ x^n`. -/
def momentXHom : Multiplicative ℤ →* A2 where
  toFun n := AddMonoidAlgebra.single (n.toAdd, (0 : ℤ)) 1
  map_one' := rfl
  map_mul' m n := by
    rw [AddMonoidAlgebra.single_mul_single, mul_one, Prod.mk_add_mk, add_zero, toAdd_mul]

/-- The map `μ : 𝔾_m² → 𝔾_m`, `(x, y) ↦ x`. -/
def momentX : O →ₐ[ℚ] A2 := AddMonoidAlgebra.lift ℚ A2 ℤ momentXHom

/-- `μ (T^n) = x^n`. -/
theorem momentX_T (n : ℤ) : momentX (T n) = AddMonoidAlgebra.single (n, (0 : ℤ)) 1 := by
  show AddMonoidAlgebra.lift ℚ A2 ℤ momentXHom (AddMonoidAlgebra.single n 1) = _
  rw [AddMonoidAlgebra.lift_single, one_smul]
  rfl

/-- Non-instance (Hamiltonian): `μ = x` is the moment map of no Hamiltonian structure on the
log-canonical torus: it is not equivariant, `ρ(x) = T ⊗ x ≠ 1 ⊗ x`.
Catalogue: qt-def-hamiltonian-g-space-multiplicative. -/
theorem not_exists_hamiltonianGPoissonVariety_moment_x :
    ¬ ∃ X : HamiltonianGPoissonVariety A2 zeroPoissonGm rGm,
      X.coaction = scaleCoaction ∧ X.moment = momentX := by
  rintro ⟨X, hc, hm⟩
  have h := LinearMap.congr_fun X.isMomentMap.1 (T 1)
  simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply, hc, hm] at h
  erw [conjCoaction_Gm] at h
  rw [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, momentX_T, scaleCoaction_single] at h
  have h' := congrArg (TensorProduct.lid ℚ A2 ∘ derivOne.rTensor A2) h
  have h1 : derivOne (1 : O) = 0 := by rw [← T_zero, derivOne_T]; simp
  simp only [Function.comp_apply, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, derivOne_T,
    h1, zero_smul] at h'
  simp at h'

/-- The logarithmic derivative `α ↦ x^(-α) D(x^α)` of a derivation of `𝔾_m²`, additive in `α`. -/
def logDeriv (D : Derivation ℚ A2 A2) : ℤ × ℤ →+ A2 where
  toFun α := AddMonoidAlgebra.single (-α) 1 * D (AddMonoidAlgebra.single α 1)
  map_zero' := by
    rw [neg_zero, ← AddMonoidAlgebra.one_def, one_mul, Derivation.map_one_eq_zero]
  map_add' α β := by
    have hs : ∀ γ δ : ℤ × ℤ, (AddMonoidAlgebra.single (γ + δ) 1 : A2) =
        AddMonoidAlgebra.single γ 1 * AddMonoidAlgebra.single δ 1 := fun γ δ => by
      rw [AddMonoidAlgebra.single_mul_single, mul_one]
    have hα : (AddMonoidAlgebra.single (-α) 1 * AddMonoidAlgebra.single α 1 : A2) = 1 := by
      rw [← hs, neg_add_cancel, ← AddMonoidAlgebra.one_def]
    have hβ : (AddMonoidAlgebra.single (-β) 1 * AddMonoidAlgebra.single β 1 : A2) = 1 := by
      rw [← hs, neg_add_cancel, ← AddMonoidAlgebra.one_def]
    rw [hs α β, neg_add, hs (-α) (-β), Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    linear_combination (AddMonoidAlgebra.single (-β) 1 * D (AddMonoidAlgebra.single β 1)) * hα +
      (AddMonoidAlgebra.single (-α) 1 * D (AddMonoidAlgebra.single α 1)) * hβ

/-- Derivations of `𝔾_m²` agree once they agree on `x` and `y`. -/
theorem derivation_ext_xy (D E : Derivation ℚ A2 A2)
    (hx : D (AddMonoidAlgebra.single (1, 0) 1) = E (AddMonoidAlgebra.single (1, 0) 1))
    (hy : D (AddMonoidAlgebra.single (0, 1) 1) = E (AddMonoidAlgebra.single (0, 1) 1)) :
    D = E := by
  have h1 : (logDeriv D).comp (AddMonoidHom.inl ℤ ℤ) = (logDeriv E).comp (AddMonoidHom.inl ℤ ℤ) :=
    AddMonoidHom.ext_int (by
      simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.inl_apply]
      show _ * D _ = _ * E _
      rw [hx])
  have h2 : (logDeriv D).comp (AddMonoidHom.inr ℤ ℤ) = (logDeriv E).comp (AddMonoidHom.inr ℤ ℤ) :=
    AddMonoidHom.ext_int (by
      simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.inr_apply]
      show _ * D _ = _ * E _
      rw [hy])
  have hl : ∀ α, logDeriv D α = logDeriv E α := by
    intro α
    have hα : α = AddMonoidHom.inl ℤ ℤ α.1 + AddMonoidHom.inr ℤ ℤ α.2 := by
      simp [AddMonoidHom.inl_apply, AddMonoidHom.inr_apply]
    rw [hα, map_add, map_add]
    exact congrArg₂ (· + ·) (DFunLike.congr_fun h1 α.1) (DFunLike.congr_fun h2 α.2)
  have key : ∀ (F : Derivation ℚ A2 A2) α, F (AddMonoidAlgebra.single α 1) =
      AddMonoidAlgebra.single α 1 * logDeriv F α := by
    intro F α
    rw [show logDeriv F α = AddMonoidAlgebra.single (-α) 1 * F (AddMonoidAlgebra.single α 1)
      from rfl, ← mul_assoc, AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one,
      ← AddMonoidAlgebra.one_def, one_mul]
  refine Derivation.ext fun f => LinearMap.congr_fun
    (A2_lhom_ext (φ := (D : A2 →ₗ[ℚ] A2)) (ψ := E) fun α => ?_) f
  show D _ = E _
  rw [key D, key E, hl]

/-- `{x, -}` as a derivation. -/
def hamDerivation (f : A2) : Derivation ℚ A2 A2 :=
  Derivation.mk' (logBracket f) fun a b => by
    rw [logBracket_leibniz, smul_eq_mul, smul_eq_mul, mul_comm (logBracket f a) b]
    ring

/-- The log-canonical bracket on `𝔾_m²` is nondegenerate for the scaling action: every derivation
is `a {x, -} + b {y, -}` (`x`, `y` being units, the Hamiltonian fields alone span).
Catalogue: qt-def-nondegenerate-quasi-poisson-g-variety. -/
theorem scaleVariety_isNondegenerate : scaleVariety.IsNondegenerate logBracket := by
  intro D
  have huv : logBracket (AddMonoidAlgebra.single (0, 1) 1) (AddMonoidAlgebra.single (1, 0) 1) =
      -AddMonoidAlgebra.single (1, 1) 1 := by
    rw [logBracket_single, ← AddMonoidAlgebra.single_neg]; simp [omega]
  have hvu : logBracket (AddMonoidAlgebra.single (1, 0) 1) (AddMonoidAlgebra.single (0, 1) 1) =
      AddMonoidAlgebra.single (1, 1) 1 := by
    rw [logBracket_single]; simp [omega]
  have hw : (AddMonoidAlgebra.single (-1, -1) 1 * AddMonoidAlgebra.single (1, 1) 1 : A2) = 1 := by
    rw [AddMonoidAlgebra.single_mul_single, mul_one, AddMonoidAlgebra.one_def]
    rfl
  have hE : D = (D (AddMonoidAlgebra.single (0, 1) 1) * AddMonoidAlgebra.single (-1, -1) 1) •
        hamDerivation (AddMonoidAlgebra.single (1, 0) 1) +
      (-(D (AddMonoidAlgebra.single (1, 0) 1) * AddMonoidAlgebra.single (-1, -1) 1)) •
        hamDerivation (AddMonoidAlgebra.single (0, 1) 1) := by
    apply derivation_ext_xy
    · simp only [Derivation.add_apply, Derivation.smul_apply, hamDerivation,
        Derivation.coe_mk', smul_eq_mul, logBracket_self, mul_zero, zero_add, huv]
      linear_combination (-D (AddMonoidAlgebra.single (1, 0) 1)) * hw
    · simp only [Derivation.add_apply, Derivation.smul_apply, hamDerivation,
        Derivation.coe_mk', smul_eq_mul, logBracket_self, mul_zero, add_zero, hvu]
      linear_combination (-D (AddMonoidAlgebra.single (0, 1) 1)) * hw
  rw [hE]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨_, rfl⟩)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨_, rfl⟩)))

/-- The cyclic Jacobiator of the log-canonical bracket vanishes. -/
theorem logBracket_cyclic (f g h : A2) :
    logBracket f (logBracket g h) + logBracket g (logBracket h f) +
      logBracket h (logBracket f g) = 0 := by
  rw [logBracket_jacobi f g h, logBracket_skew (logBracket f g) h, logBracket_skew f h,
    map_neg]
  abel

/-- The log-canonical torus as a quasi-Poisson `𝔾_m`-variety, `φ = [c₁₂, c₁₃]` for `c = x ⊗ x`
(zero, `𝔤` being abelian). -/
def logQuasiPoisson :
    QuasiPoissonGVariety Gm A2 (LieAlgebra.cartanTrivector ℚ (x ⊗ₜ x)) where
  toGVariety := scaleVariety
  bracket := logBracket
  bracket_self := logBracket_self
  leibniz := logBracket_leibniz
  invariant := scaleCoaction_logBracket
  jacobi f g h := by
    rw [cartanTrivector_tmul, logBracket_cyclic]
    simp [trivectorBracket]

/-- Instance (quasi-Poisson): the log-canonical torus is a nondegenerate quasi-Poisson
`𝔾_m`-variety.
Catalogue: qt-def-nondegenerate-quasi-poisson-g-variety. -/
theorem logQuasiPoisson_isNondegenerate : logQuasiPoisson.IsNondegenerate :=
  scaleVariety_isNondegenerate

/-- Instance (Poisson): the log-canonical torus is a nondegenerate Poisson `(𝔾_m, 0)`-variety, the
predicate applying to Poisson `G`-varieties as well.
Catalogue: qt-def-nondegenerate-quasi-poisson-g-variety. -/
theorem logPoisson_isNondegenerate : logPoisson.IsNondegenerate :=
  scaleVariety_isNondegenerate

/-- Instance (Hamiltonian), as a closed term: the log-canonical torus `Spec ℚ[x^±, y^±]`,
`{x, y} = x y`, with `𝔾_m` scaling `x` and moment map `μ = y`, a Hamiltonian
`(𝔾_m, 0)`-Poisson variety for `r = -½ x ⊗ x`; its bracket is nonzero and nondegenerate.
Catalogue: qt-def-hamiltonian-g-space-multiplicative. -/
def logTorusHamiltonian : HamiltonianGPoissonVariety A2 zeroPoissonGm rGm where
  toPoissonGVariety := logPoisson
  moment := momentGm
  isMomentMap := isMomentMapOfTensor_logTorus

/-- Agreement: a pair of subgroups `(G, G*)` of the double `D` is factorizable exactly when both
multiplication maps `Ψ₁ : G × G* → D`, `(g, h) ↦ g h`, and `Ψ₂ : G* × G → D`, `(h, g) ↦ h g`,
are bijective (the source's ⸢global diffeomorphisms⸣, at the level of groups of points).
Catalogue: qt-def-factorizable-poisson-lie-group. -/
theorem isFactorizable_iff_bijective_mul {D : Type*} [Group D] (G Gs : Subgroup D) :
    Subgroup.IsExactFactorization G Gs ↔
      Function.Bijective (fun p : G × Gs => (p.1 : D) * p.2) ∧
        Function.Bijective (fun p : Gs × G => (p.1 : D) * p.2) :=
  Iff.and (Subgroup.isComplement_iff_bijective G Gs) (Subgroup.isComplement_iff_bijective Gs G)

/-- Agreement: the dressing equivalence `Ψ₂⁻¹ ∘ Ψ₁` sends `(g, h)` to `(h', g')` exactly when
`g h = h' g'`, i.e. its components are the dressing actions `g ▷ h = h'`, `g ◁ h = g'` defined
by refactorising `g h` in the order `G* · G`.
Catalogue: qt-def-dressing-action. -/
theorem dressingEquiv_eq_iff_mul_eq {D : Type*} [Group D] {G Gs : Subgroup D}
    (hf : Subgroup.IsExactFactorization G Gs) (k : G) (y : Gs) (y' : Gs) (k' : G) :
    Subgroup.IsExactFactorization.dressingEquiv hf (k, y) = (y', k') ↔ (k : D) * y = y' * k' :=
  hf.dressingEquiv_eq_iff

end QuasiPoissonSanity

namespace QuasiPoissonSanity

/-- Test for `GVariety.action`: on the scaling `𝔾_m`-variety `𝔾_m²`, `a(x)` sends `x² y` to
`2 x² y`, a value that neither the zero map nor the identity map produces.
Catalogue: qt-def-nondegenerate-quasi-poisson-g-variety. -/
theorem action_scaleVariety_x :
    GVariety.action scaleVariety x (AddMonoidAlgebra.single ((2 : ℤ), (1 : ℤ)) (1 : ℚ)) =
      AddMonoidAlgebra.single ((2 : ℤ), (1 : ℤ)) (2 : ℚ) := by
  show coactionField scaleCoaction.toLinearMap (TangentLieAlgebra.toDual ℚ Gm x) _ = _
  rw [action_x_single]
  norm_num

/-- Test for `trivectorBracket`: for the action `a` of `𝔾_m` scaling `x` on `𝔾_m²` and
`φ = x ⊗ x ⊗ x`, `a(φ)(x, x², x y) = 1 · 2 · 1 · x⁴ y = 2 x⁴ y`, not the fallback `0` (nor the
`x⁴ y` that the identity in place of `a` would give).
Catalogue: qt-def-nondegenerate-quasi-poisson-g-variety. -/
theorem trivectorBracket_scaleVariety :
    trivectorBracket (GVariety.action scaleVariety) (x ⊗ₜ[ℚ] (x ⊗ₜ[ℚ] x))
        (AddMonoidAlgebra.single ((1 : ℤ), (0 : ℤ)) (1 : ℚ))
        (AddMonoidAlgebra.single ((2 : ℤ), (0 : ℤ)) (1 : ℚ))
        (AddMonoidAlgebra.single ((1 : ℤ), (1 : ℤ)) (1 : ℚ)) =
      AddMonoidAlgebra.single ((4 : ℤ), (1 : ℤ)) (2 : ℚ) := by
  have h : ∀ β : ℤ × ℤ, GVariety.action scaleVariety x (AddMonoidAlgebra.single β (1 : ℚ)) =
      AddMonoidAlgebra.single β (β.1 : ℚ) := fun β => by
    show coactionField scaleCoaction.toLinearMap (TangentLieAlgebra.toDual ℚ Gm x) _ = _
    rw [action_x_single, mul_one]
  simp only [trivectorBracket, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
    LinearMap.flip_apply, LinearMap.mul_apply']
  rw [h, h, h, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single]
  norm_num [Prod.mk_add_mk]

/-- The moment map of the two-point space `Spec (ℚ × ℚ)` (trivial `𝔾_m`-action), constant at
`e ∈ 𝔾_m`: `f ↦ (f(1), f(1))`. -/
def twoPointMoment : O →ₐ[ℚ] ℚ × ℚ :=
  (Algebra.ofId ℚ (ℚ × ℚ)).comp (Bialgebra.counitAlgHom ℚ O)

/-- The level set `μ⁻¹(e)` of `twoPointMoment` is everything: `μ(ker ε)` lies in the kernel of
every point `g` of `Spec (ℚ × ℚ)`. -/
theorem twoPointMoment_map_le (g : ℚ × ℚ →ₐ[ℚ] ℚ) :
    Ideal.map twoPointMoment (RingHom.ker (Bialgebra.counitAlgHom ℚ O)) ≤ RingHom.ker g := by
  rw [Ideal.map_le_iff_le_comap]
  intro a ha
  rw [RingHom.mem_ker] at ha
  rw [Ideal.mem_comap, RingHom.mem_ker]
  show g ((Algebra.ofId ℚ (ℚ × ℚ)) (Bialgebra.counitAlgHom ℚ O a)) = 0
  rw [ha, map_zero, map_zero]

/-- The point of `Spec O(μ⁻¹(e))^G` for the two-point space cut out by a point `g` of
`Spec (ℚ × ℚ)`. -/
def twoPointPoint (g : ℚ × ℚ →ₐ[ℚ] ℚ) :
    PrimeSpectrum (hamiltonianReductionRing
      (Algebra.TensorProduct.includeRight : ℚ × ℚ →ₐ[ℚ] O ⊗[ℚ] (ℚ × ℚ)) twoPointMoment
      (Bialgebra.counitAlgHom ℚ O)) :=
  ⟨RingHom.ker ((Ideal.Quotient.liftₐ _ g
      (fun _ ha => RingHom.mem_ker.mp (twoPointMoment_map_le g ha))).comp (Subalgebra.val _)),
    RingHom.ker_isPrime _⟩

/-- Test for `hamiltonianReduction`: the reduction at `ξ = e` of the two-point space
`Spec (ℚ × ℚ)` (trivial `𝔾_m`-action, moment map constant at `e`) has two distinct points, so it
is neither the empty scheme nor a one-point scheme.
Catalogue: qt-def-hamiltonian-reduction. -/
theorem hamiltonianReduction_twoPoint :
    ∃ p q : hamiltonianReduction
      (Algebra.TensorProduct.includeRight : ℚ × ℚ →ₐ[ℚ] O ⊗[ℚ] (ℚ × ℚ)) twoPointMoment
      (Bialgebra.counitAlgHom ℚ O), p ≠ q := by
  let e : hamiltonianReductionRing
      (Algebra.TensorProduct.includeRight : ℚ × ℚ →ₐ[ℚ] O ⊗[ℚ] (ℚ × ℚ)) twoPointMoment
      (Bialgebra.counitAlgHom ℚ O) :=
    ⟨Ideal.Quotient.mk _ ((1, 0) : ℚ × ℚ), by
      rw [hamiltonianReductionRing_includeRight]; exact Algebra.mem_top⟩
  have key : ∀ g : ℚ × ℚ →ₐ[ℚ] ℚ, e ∈ (twoPointPoint g).asIdeal ↔ g (1, 0) = 0 := fun g => by
    rw [twoPointPoint, RingHom.mem_ker]
    exact Iff.rfl
  show ∃ p q : PrimeSpectrum _, p ≠ q
  refine ⟨twoPointPoint (AlgHom.fst ℚ ℚ ℚ), twoPointPoint (AlgHom.snd ℚ ℚ ℚ), fun h => ?_⟩
  have h2 := (key (AlgHom.snd ℚ ℚ ℚ)).2 (by simp)
  rw [← h] at h2
  have h1 := (key (AlgHom.fst ℚ ℚ ℚ)).1 h2
  simp at h1

end QuasiPoissonSanity

section SpecAgreement

variable {R : Type*} [CommRing R] {H : Type*} [CommRing H] [HopfAlgebra R H]
  {A : Type*} [CommRing A] [Algebra R A]

/-- Agreement with `AlgebraicGeometry.Spec`: `X ∥_ξ G` is the affine scheme whose ring of global
functions is `O(μ⁻¹(ξ))^G` (Mathlib's `Scheme.ΓSpecIso`).
Catalogue: qt-def-hamiltonian-reduction. -/
theorem hamiltonianReduction_isoSpec (ρ : A →ₐ[R] H ⊗[R] A) (μ : H →ₐ[R] A) (ξ : H →ₐ[R] R) :
    Nonempty (hamiltonianReduction ρ μ ξ ≅
        AlgebraicGeometry.Spec ((hamiltonianReduction ρ μ ξ).presheaf.obj (Opposite.op ⊤))) ∧
      Nonempty ((hamiltonianReduction ρ μ ξ).presheaf.obj (Opposite.op ⊤) ≅
        CommRingCat.of (hamiltonianReductionRing ρ μ ξ)) := by
  exact ⟨⟨AlgebraicGeometry.Scheme.Spec.mapIso (AlgebraicGeometry.Scheme.ΓSpecIso _).op⟩,
    ⟨AlgebraicGeometry.Scheme.ΓSpecIso _⟩⟩

end SpecAgreement

section CommAgreement

variable {R : Type*} {L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Agreement with `TensorProduct.comm`: for `c = Σ aᵢ ⊗ bᵢ`, Mathlib's flip gives the source's
`c₂₁ = Σ bᵢ ⊗ aᵢ`, and `IsInvariantPairing` is Definition 2.1 with `c₂₁ = c` so written.
Catalogue: qt-def-classical-twist-triangular-solution-of-the-classical-yang-ba. -/
theorem isInvariantPairing_sum_iff {ι : Type*} (s : Finset ι) (a b : ι → L) :
    TensorProduct.comm R L L (∑ i ∈ s, a i ⊗ₜ[R] b i) = ∑ i ∈ s, b i ⊗ₜ[R] a i ∧
      (LieAlgebra.IsInvariantPairing R (∑ i ∈ s, a i ⊗ₜ[R] b i) ↔
        (∑ i ∈ s, b i ⊗ₜ[R] a i = ∑ i ∈ s, a i ⊗ₜ[R] b i) ∧
          (∀ y : L, ⁅y, ∑ i ∈ s, a i ⊗ₜ[R] b i⁆ = 0) ∧
          Function.Bijective fun ξ : Module.Dual R L =>
            TensorProduct.lid R L (ξ.rTensor L (∑ i ∈ s, a i ⊗ₜ[R] b i))) := by
  have h : TensorProduct.comm R L L (∑ i ∈ s, a i ⊗ₜ[R] b i) = ∑ i ∈ s, b i ⊗ₜ[R] a i := by
    rw [map_sum]; simp only [TensorProduct.comm_tmul]
  refine ⟨h, ?_⟩
  rw [LieAlgebra.IsInvariantPairing, h]

end CommAgreement

namespace QuasiPoissonSanity

section AdInvarianceHelpers

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {R : Type u} [CommRing R] (G : CategoryTheory.Grp (CommAlgCat.{u} R)ᵒᵖ)

/-- `ε (∂_X f) = X f`. -/
theorem counit_rightInvariantField (X : TangentLieAlgebra R G) (f : FunctionAlgebra R G) :
    Coalgebra.counit (R := R) (rightInvariantField G X f) = TangentLieAlgebra.toDual R G X f := by
  let 𝓕 := Coalgebra.Repr.arbitrary R f
  simp only [rightInvariantField, coactionField, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.mk₂_apply, ← 𝓕.eq, map_sum, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
    map_smul, smul_eq_mul]
  simpa only [map_sum, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.id_apply,
    LinearMap.mul_apply', mul_one]
    using congrArg (TensorProduct.lift ((LinearMap.mul R R).compl₁₂
      (TangentLieAlgebra.toDual R G X) LinearMap.id)) (Coalgebra.sum_tmul_counit_eq 𝓕)

/-- `ε (∂'_X f) = X f`. -/
theorem counit_leftInvariantField (X : TangentLieAlgebra R G) (f : FunctionAlgebra R G) :
    Coalgebra.counit (R := R) (leftInvariantField G X f) = TangentLieAlgebra.toDual R G X f := by
  let 𝓕 := Coalgebra.Repr.arbitrary R f
  simp only [leftInvariantField, coactionField, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.mk₂_apply, LinearEquiv.coe_coe, ← 𝓕.eq, map_sum, TensorProduct.comm_tmul,
    LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_smul, smul_eq_mul]
  simpa only [map_sum, map_smul, smul_eq_mul, mul_comm]
    using congrArg (TangentLieAlgebra.toDual R G X) (Coalgebra.sum_counit_smul 𝓕)

/-- `Y (∂_X f) = Σ X f₁ · Y f₂`. -/
theorem toDual_rightInvariantField (X Y : TangentLieAlgebra R G) (f : FunctionAlgebra R G) :
    TangentLieAlgebra.toDual R G Y (rightInvariantField G X f) =
      TensorProduct.lift ((LinearMap.mul R R).compl₁₂ (TangentLieAlgebra.toDual R G X)
        (TangentLieAlgebra.toDual R G Y)) (Coalgebra.comul f) := by
  let 𝓕 := Coalgebra.Repr.arbitrary R f
  simp only [rightInvariantField, coactionField, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.mk₂_apply, ← 𝓕.eq, map_sum, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
    map_smul, smul_eq_mul, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
    LinearMap.mul_apply']

/-- `Y (∂'_X f) = Σ Y f₁ · X f₂`. -/
theorem toDual_leftInvariantField (X Y : TangentLieAlgebra R G) (f : FunctionAlgebra R G) :
    TangentLieAlgebra.toDual R G Y (leftInvariantField G X f) =
      TensorProduct.lift ((LinearMap.mul R R).compl₁₂ (TangentLieAlgebra.toDual R G Y)
        (TangentLieAlgebra.toDual R G X)) (Coalgebra.comul f) := by
  let 𝓕 := Coalgebra.Repr.arbitrary R f
  simp only [leftInvariantField, coactionField, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.mk₂_apply, LinearEquiv.coe_coe, ← 𝓕.eq, map_sum, TensorProduct.comm_tmul,
    LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_smul, smul_eq_mul,
    TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.mul_apply']
  refine Finset.sum_congr rfl fun i _ => ?_
  exact mul_comm _ _

/-- The bracket of `Lie G` on functions: `⁅X, Y⁆ f = Σ X f₁ · Y f₂ - Σ Y f₁ · X f₂`. -/
theorem toDual_lie (X Y : TangentLieAlgebra R G) (f : FunctionAlgebra R G) :
    TangentLieAlgebra.toDual R G ⁅X, Y⁆ f =
      TensorProduct.lift ((LinearMap.mul R R).compl₁₂ (TangentLieAlgebra.toDual R G X)
        (TangentLieAlgebra.toDual R G Y)) (Coalgebra.comul f) -
      TensorProduct.lift ((LinearMap.mul R R).compl₁₂ (TangentLieAlgebra.toDual R G Y)
        (TangentLieAlgebra.toDual R G X)) (Coalgebra.comul f) := by
  let 𝓕 := Coalgebra.Repr.arbitrary R f
  show (⁅X.1, Y.1⁆ : WithConv (FunctionAlgebra R G →ₗ[R] R)).ofConv f = _
  rw [Ring.lie_def, WithConv.ofConv_sub, LinearMap.sub_apply, 𝓕.convMul_apply,
    𝓕.convMul_apply, ← 𝓕.eq]
  simp only [map_sum, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.mul_apply']
  rfl

/-- Over a field, `t ∈ Lie G ⊗ Lie G` is zero once `Σ tᵃᵇ a f · b h = 0` for all `f, h`. -/
theorem tensor_eq_zero_of_pair {K : Type u} [Field K]
    (G : CategoryTheory.Grp (CommAlgCat.{u} K)ᵒᵖ)
    (t : TangentLieAlgebra K G ⊗[K] TangentLieAlgebra K G)
    (ht : ∀ f h : FunctionAlgebra K G, TensorProduct.lift ((LinearMap.mul K K).compl₁₂
      ((TangentLieAlgebra.toDual K G).flip f) ((TangentLieAlgebra.toDual K G).flip h)) t = 0) :
    t = 0 := by
  have hinj : Function.Injective (TangentLieAlgebra.toDual K G) := fun a b hab =>
    Subtype.ext (congrArg WithConv.toConv hab)
  have hsec : ∀ h : FunctionAlgebra K G, TensorProduct.rid K _
      (((TangentLieAlgebra.toDual K G).flip h).lTensor _ t) = 0 := by
    intro h
    apply hinj
    rw [map_zero]
    refine LinearMap.ext fun f => ?_
    have key : ∀ s : TangentLieAlgebra K G ⊗[K] TangentLieAlgebra K G,
        TangentLieAlgebra.toDual K G (TensorProduct.rid K _
          (((TangentLieAlgebra.toDual K G).flip h).lTensor _ s)) f =
        TensorProduct.lift ((LinearMap.mul K K).compl₁₂
          ((TangentLieAlgebra.toDual K G).flip f) ((TangentLieAlgebra.toDual K G).flip h)) s := by
      intro s
      induction s using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul, LinearMap.smul_apply,
          smul_eq_mul, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.flip_apply,
          LinearMap.mul_apply']
        exact mul_comm _ _
      | add p q hp hq => rw [map_add, map_add, map_add, LinearMap.add_apply, hp, hq, map_add]
    rw [key, ht, LinearMap.zero_apply]
  let b := Module.Free.chooseBasis K (TangentLieAlgebra K G)
  let e := TensorProduct.equivFinsuppOfBasisLeft (N := TangentLieAlgebra K G) b
  apply e.injective
  rw [map_zero]
  ext i : 1
  apply hinj
  rw [Finsupp.zero_apply, map_zero]
  refine LinearMap.ext fun h => ?_
  have key2 : ∀ s : TangentLieAlgebra K G ⊗[K] TangentLieAlgebra K G,
      TangentLieAlgebra.toDual K G (e s i) h = b.coord i
        (TensorProduct.rid K _ (((TangentLieAlgebra.toDual K G).flip h).lTensor _ s)) := by
    intro s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul m n =>
      simp only [e, TensorProduct.equivFinsuppOfBasisLeft_apply_tmul, Finsupp.mapRange_apply,
        map_smul, LinearMap.smul_apply, smul_eq_mul, LinearMap.lTensor_tmul,
        TensorProduct.rid_tmul, Module.Basis.coord_apply, LinearMap.flip_apply]
      exact mul_comm _ _
    | add p q hp hq =>
      rw [map_add, Finsupp.add_apply, map_add, LinearMap.add_apply, hp, hq, map_add, map_add,
        map_add]
  rw [key2, hsec, map_zero, LinearMap.zero_apply]

/-- `x(T) = 1`: the spanning tangent vector of `𝔾_m` is not zero. -/
theorem evT_x : evT x = 1 := by
  rw [evT_apply, toDual_x, derivOne_T]; norm_num

/-- `Lie 𝔾_m` is abelian: `⁅X, Y⁆ = 0`. -/
theorem lie_tangent_Gm (X Y : TangentLieAlgebra ℚ Gm) : ⁅X, Y⁆ = 0 := by
  rw [tangent_eq X, tangent_eq Y, smul_lie, lie_smul, lie_self, smul_zero, smul_zero]

/-- Every tangent vector of `𝔾_m` kills every `c ∈ Lie 𝔾_m ⊗ Lie 𝔾_m`. -/
theorem lie_tensor_Gm (X : TangentLieAlgebra ℚ Gm)
    (c : TangentLieAlgebra ℚ Gm ⊗[ℚ] TangentLieAlgebra ℚ Gm) : ⁅X, c⁆ = 0 := by
  induction c using TensorProduct.induction_on with
  | zero => exact lie_zero X
  | tmul a b =>
    rw [TensorProduct.LieModule.lie_tmul_right, lie_tangent_Gm, lie_tangent_Gm,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]
  | add p q hp hq => rw [lie_add, hp, hq, add_zero]

end AdInvarianceHelpers

section AdInvarianceRows

universe u

/-- `Ad(G)`-invariance implies `𝔤`-invariance over any field: if `c` satisfies `IsAdInvariant`,
then `⁅x, c⁆ = 0` for every `x ∈ Lie G` (differentiate the invariance at the unit). The converse
needs `G` connected in characteristic 0 and is not proved here.
Catalogue: qt-def-classical-twist-triangular-solution-of-the-classical-yang-ba. -/
theorem lie_eq_zero_of_isAdInvariant {K : Type u} [Field K]
    (G : CategoryTheory.Grp (CommAlgCat.{u} K)ᵒᵖ)
    (c : TangentLieAlgebra K G ⊗[K] TangentLieAlgebra K G) (h : HopfAlgebra.IsAdInvariant G c)
    (x : TangentLieAlgebra K G) : ⁅x, c⁆ = 0 := by
  apply tensor_eq_zero_of_pair G
  intro f g
  have hx : ∀ a b : FunctionAlgebra K G, TangentLieAlgebra.toDual K G x (a * b) =
      Coalgebra.counit (R := K) a * TangentLieAlgebra.toDual K G x b +
        TangentLieAlgebra.toDual K G x a * Coalgebra.counit (R := K) b := x.2
  have key : ∀ s : TangentLieAlgebra K G ⊗[K] TangentLieAlgebra K G,
      TangentLieAlgebra.toDual K G x (TensorProduct.lift ((LinearMap.mul K _).compl₁₂
          ((rightInvariantField G).flip f) ((rightInvariantField G).flip g)) s) -
        TangentLieAlgebra.toDual K G x (TensorProduct.lift ((LinearMap.mul K _).compl₁₂
          ((leftInvariantField G).flip f) ((leftInvariantField G).flip g)) s) =
      -TensorProduct.lift ((LinearMap.mul K K).compl₁₂ ((TangentLieAlgebra.toDual K G).flip f)
        ((TangentLieAlgebra.toDual K G).flip g)) ⁅x, s⁆ := by
    intro s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.flip_apply,
        LinearMap.mul_apply', hx, counit_rightInvariantField, counit_leftInvariantField,
        toDual_rightInvariantField, toDual_leftInvariantField,
        TensorProduct.LieModule.lie_tmul_right, map_add, toDual_lie]
      ring
    | add p q hp hq =>
      simp only [map_add, lie_add]
      linear_combination hp + hq
  have h0 := key c
  rw [h f g, sub_self] at h0
  linear_combination h0

/-- Instance: `c = -½ x ⊗ x`, the symmetric part of the `r`-matrix of `𝔾_m`, is a nondegenerate
invariant symmetric element of `Lie 𝔾_m`, and it is also `Ad(𝔾_m)`-invariant.
Catalogue: qt-def-classical-twist-triangular-solution-of-the-classical-yang-ba. -/
theorem isInvariantPairing_rGm : LieAlgebra.IsInvariantPairing ℚ rGm ∧ IsAdInvariant Gm rGm := by
  refine ⟨⟨by simp [rGm], fun X => lie_tensor_Gm X rGm, ?_, ?_⟩, isAdInvariant_Gm rGm⟩
  · intro ξ η h
    simp only [rplus] at h
    have h1 := congrArg evT h
    rw [map_smul, map_smul, evT_x, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h1
    have hx : ξ x = η x := by linarith
    refine LinearMap.ext fun X => ?_
    rw [tangent_eq X, map_smul, map_smul, hx]
  · intro Y
    refine ⟨(-2 * evT Y) • evT, ?_⟩
    simp only [rplus, LinearMap.smul_apply, evT_x, smul_eq_mul, mul_one]
    rw [show -(1 / 2) * (-2 * evT Y) = evT Y by ring, evT_apply, ← tangent_eq Y]

end AdInvarianceRows

end QuasiPoissonSanity

section InvariantFields

universe u

namespace HopfAlgebra

variable {R : Type u} [CommRing R]

variable (G : CategoryTheory.Grp (CommAlgCat.{u} R)ᵒᵖ)

/-- The right-invariant field `∂_X` is a derivation of `O(G)`:
`∂_X (f * g) = ∂_X f * g + f * ∂_X g`, since `X` is an `ε`-derivation and `Δ` is multiplicative.

See more: ganev-jordan-safronov, §2.1, unnumbered (second bullet).
Catalogue: qt-con-quasi-poisson-g-variety-g-sts. -/
theorem rightInvariantField_leibniz (X : TangentLieAlgebra R G) (f g : FunctionAlgebra R G) :
    rightInvariantField G X (f * g) =
      rightInvariantField G X f * g + f * rightInvariantField G X g := by
  have hD : ∀ a b : FunctionAlgebra R G, TangentLieAlgebra.toDual R G X (a * b) =
      Coalgebra.counit a * TangentLieAlgebra.toDual R G X b +
        TangentLieAlgebra.toDual R G X a * Coalgebra.counit b := X.2
  have key : ∀ x y : FunctionAlgebra R G ⊗[R] FunctionAlgebra R G,
      TensorProduct.lid R _ ((TangentLieAlgebra.toDual R G X).rTensor _ (x * y)) =
        TensorProduct.lid R _ ((Coalgebra.counit (R := R)).rTensor _ x) *
            TensorProduct.lid R _ ((TangentLieAlgebra.toDual R G X).rTensor _ y) +
          TensorProduct.lid R _ ((TangentLieAlgebra.toDual R G X).rTensor _ x) *
            TensorProduct.lid R _ ((Coalgebra.counit (R := R)).rTensor _ y) := by
    intro x y
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x x' hx hx' => simp only [add_mul, map_add, hx, hx']; ring
    | tmul h a =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y y' hy hy' => simp only [mul_add, map_add, hy, hy']; ring
      | tmul k b =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.rTensor_tmul,
          TensorProduct.lid_tmul, hD, smul_mul_smul_comm, add_smul]
  simp only [rightInvariantField, coactionField, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.mk₂_apply, Bialgebra.comul_mul, key, Coalgebra.rTensor_counit_comul,
    TensorProduct.lid_tmul, one_smul]
  ring

/-- The left-invariant field `∂'_X` is a derivation of `O(G)`:
`∂'_X (f * g) = ∂'_X f * g + f * ∂'_X g`.

See more: ganev-jordan-safronov, §2.1, unnumbered (second bullet).
Catalogue: qt-con-quasi-poisson-g-variety-g-sts. -/
theorem leftInvariantField_leibniz (X : TangentLieAlgebra R G) (f g : FunctionAlgebra R G) :
    leftInvariantField G X (f * g) =
      leftInvariantField G X f * g + f * leftInvariantField G X g := by
  have hD : ∀ a b : FunctionAlgebra R G, TangentLieAlgebra.toDual R G X (a * b) =
      Coalgebra.counit a * TangentLieAlgebra.toDual R G X b +
        TangentLieAlgebra.toDual R G X a * Coalgebra.counit b := X.2
  have key : ∀ x y : FunctionAlgebra R G ⊗[R] FunctionAlgebra R G,
      TensorProduct.rid R _ ((TangentLieAlgebra.toDual R G X).lTensor _ (x * y)) =
        TensorProduct.rid R _ ((Coalgebra.counit (R := R)).lTensor _ x) *
            TensorProduct.rid R _ ((TangentLieAlgebra.toDual R G X).lTensor _ y) +
          TensorProduct.rid R _ ((TangentLieAlgebra.toDual R G X).lTensor _ x) *
            TensorProduct.rid R _ ((Coalgebra.counit (R := R)).lTensor _ y) := by
    intro x y
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x x' hx hx' => simp only [add_mul, map_add, hx, hx']; ring
    | tmul a h =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y y' hy hy' => simp only [mul_add, map_add, hy, hy']; ring
      | tmul b k =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.lTensor_tmul,
          TensorProduct.rid_tmul, hD, smul_mul_smul_comm, add_smul]
  have hcomm : ∀ x : FunctionAlgebra R G ⊗[R] FunctionAlgebra R G,
      TensorProduct.lid R _ ((TangentLieAlgebra.toDual R G X).rTensor _
        (TensorProduct.comm R _ _ x)) =
        TensorProduct.rid R _ ((TangentLieAlgebra.toDual R G X).lTensor _ x) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  simp only [leftInvariantField, coactionField, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.mk₂_apply, LinearEquiv.coe_coe, hcomm, Bialgebra.comul_mul, key,
    Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul, one_smul]
  ring

/-- `∂_X` commutes with the coproduct on the first factor: `Δ ∘ ∂_X = (∂_X ⊗ id) ∘ Δ`
(`Σ X(h₁) h₂ ⊗ h₃` both ways, by coassociativity): the field of left translations is invariant
under right translations.

See more: ganev-jordan-safronov, §2.1, unnumbered (second bullet).
Catalogue: qt-con-quasi-poisson-g-variety-g-sts. -/
theorem comul_rightInvariantField (X : TangentLieAlgebra R G) (f : FunctionAlgebra R G) :
    Coalgebra.comul (R := R) (rightInvariantField G X f) =
      (rightInvariantField G X).rTensor _ (Coalgebra.comul f) := by
  set D := TangentLieAlgebra.toDual R G X
  have hl : ∀ y : FunctionAlgebra R G ⊗[R] FunctionAlgebra R G,
      Coalgebra.comul (R := R) (TensorProduct.lid R _ (D.rTensor _ y)) =
        TensorProduct.lid R _ (D.rTensor _ ((Coalgebra.comul (R := R)).lTensor _ y)) := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  have hr : ∀ z : FunctionAlgebra R G ⊗[R] (FunctionAlgebra R G ⊗[R] FunctionAlgebra R G),
      ((TensorProduct.lid R _).toLinearMap ∘ₗ D.rTensor _).rTensor _
          ((TensorProduct.assoc R _ _ _).symm z) =
        TensorProduct.lid R _ (D.rTensor _ z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a w =>
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul b c => simp [TensorProduct.smul_tmul']
      | add w w' hw hw' => simp only [TensorProduct.tmul_add, map_add, hw, hw']
    | add x y hx hy => simp only [map_add, hx, hy]
  have hfield : rightInvariantField G X =
      ((TensorProduct.lid R _).toLinearMap ∘ₗ D.rTensor _) ∘ₗ Coalgebra.comul (R := R) := by
    ext h
    rfl
  have e1 : (((TensorProduct.lid R _).toLinearMap ∘ₗ D.rTensor _) ∘ₗ
      Coalgebra.comul (R := R)).rTensor (FunctionAlgebra R G) (Coalgebra.comul (R := R) f) =
      ((TensorProduct.lid R _).toLinearMap ∘ₗ D.rTensor _).rTensor _
        ((Coalgebra.comul (R := R)).rTensor _ (Coalgebra.comul (R := R) f)) := by
    rw [LinearMap.rTensor_comp]
    rfl
  rw [hfield, e1, ← Coalgebra.coassoc_symm_apply, hr]
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, hl]

/-- `∂'_X` commutes with the coproduct on the second factor: `Δ ∘ ∂'_X = (id ⊗ ∂'_X) ∘ Δ`
(`Σ h₁ ⊗ h₂ X(h₃)` both ways, by coassociativity): the field of right translations is invariant
under left translations.

See more: ganev-jordan-safronov, §2.1, unnumbered (second bullet).
Catalogue: qt-con-quasi-poisson-g-variety-g-sts. -/
theorem comul_leftInvariantField (X : TangentLieAlgebra R G) (f : FunctionAlgebra R G) :
    Coalgebra.comul (R := R) (leftInvariantField G X f) =
      (leftInvariantField G X).lTensor _ (Coalgebra.comul f) := by
  set D := TangentLieAlgebra.toDual R G X
  have hcomm : ∀ x : FunctionAlgebra R G ⊗[R] FunctionAlgebra R G,
      TensorProduct.lid R _ (D.rTensor _ (TensorProduct.comm R _ _ x)) =
        TensorProduct.rid R _ (D.lTensor _ x) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  have hl : ∀ y : FunctionAlgebra R G ⊗[R] FunctionAlgebra R G,
      Coalgebra.comul (R := R) (TensorProduct.rid R _ (D.lTensor _ y)) =
        TensorProduct.rid R _ (D.lTensor _ ((Coalgebra.comul (R := R)).rTensor _ y)) := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  have hr : ∀ z : FunctionAlgebra R G ⊗[R] (FunctionAlgebra R G ⊗[R] FunctionAlgebra R G),
      ((TensorProduct.rid R _).toLinearMap ∘ₗ D.lTensor _).lTensor _ z =
        TensorProduct.rid R _ (D.lTensor _ ((TensorProduct.assoc R _ _ _).symm z)) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a w =>
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul b c => simp [TensorProduct.tmul_smul]
      | add w w' hw hw' => simp only [TensorProduct.tmul_add, map_add, hw, hw']
    | add x y hx hy => simp only [map_add, hx, hy]
  have hfield : leftInvariantField G X =
      ((TensorProduct.rid R _).toLinearMap ∘ₗ D.lTensor _) ∘ₗ Coalgebra.comul (R := R) := by
    ext h
    exact hcomm _
  have e1 : (((TensorProduct.rid R _).toLinearMap ∘ₗ D.lTensor _) ∘ₗ
      Coalgebra.comul (R := R)).lTensor (FunctionAlgebra R G) (Coalgebra.comul (R := R) f) =
      ((TensorProduct.rid R _).toLinearMap ∘ₗ D.lTensor _).lTensor _
        ((Coalgebra.comul (R := R)).lTensor _ (Coalgebra.comul (R := R) f)) := by
    rw [LinearMap.lTensor_comp]
    rfl
  rw [hfield, e1, hr, Coalgebra.coassoc_symm_apply]
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, hl]

/-- `π_STS` is a biderivation: `{f, -}` obeys the Leibniz rule.
Catalogue: qt-con-quasi-poisson-g-variety-g-sts. -/
theorem stsBracket_leibniz (c : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G)
    (f g h : FunctionAlgebra R G) :
    stsBracket G c f (g * h) = stsBracket G c f g * h + g * stsBracket G c f h := by
  induction c using TensorProduct.induction_on with
  | zero => simp [stsBracket]
  | tmul x y =>
    simp only [stsBracket, wedgeBracket, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
      LinearMap.sub_apply, LinearMap.flip_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
      leftInvariantField_leibniz, rightInvariantField_leibniz]
    ring
  | add c d hc hd =>
    simp only [stsBracket, map_add, LinearMap.add_apply] at *
    rw [hc, hd]; ring

end HopfAlgebra

end InvariantFields

namespace QuasiPoissonSanity

section FieldRows

/-- The Leibniz rule for `∂_x` at `T · T²`: `∂_x T · T² + T · ∂_x T² = 3 T³`, through
`rightInvariantField_leibniz` (a rule `∂(f g) = ∂f · ∂g` would give `2 T³`).
Catalogue: qt-con-quasi-poisson-g-variety-g-sts. -/
theorem rightInvariantField_leibniz_T :
    rightInvariantField Gm x (T 1) * id (α := O) (T 2) +
        id (α := O) (T 1) * rightInvariantField Gm x (T 2) =
      ((3 : ℚ) • T 3 : ℚ[T;T⁻¹]) := by
  simp only [id_eq]
  rw [← rightInvariantField_leibniz]
  erw [← T_add]
  rw [rightField_x_T]
  norm_num

/-- The Leibniz rule for `∂'_x` at `T · T²`: `∂'_x T · T² + T · ∂'_x T² = 3 T³`, through
`leftInvariantField_leibniz`.
Catalogue: qt-con-quasi-poisson-g-variety-g-sts. -/
theorem leftInvariantField_leibniz_T :
    leftInvariantField Gm x (T 1) * id (α := O) (T 2) +
        id (α := O) (T 1) * leftInvariantField Gm x (T 2) =
      ((3 : ℚ) • T 3 : ℚ[T;T⁻¹]) := by
  simp only [id_eq]
  rw [← leftInvariantField_leibniz]
  erw [← T_add]
  rw [leftField_x_T]
  norm_num

/-- Non-example: the Leibniz rule needs a tangent vector. The counit `ε` is no `ε`-derivation, and
its field `f ↦ Σ ε(f₁) f₂` is the identity, which fails the rule at `1 · 1`.
Catalogue: qt-con-quasi-poisson-g-variety-g-sts. -/
theorem not_leibniz_coactionField_counit :
    coactionField (Coalgebra.comul (R := ℚ) (A := O)) Coalgebra.counit (1 * 1) ≠
      coactionField (Coalgebra.comul (R := ℚ) (A := O)) Coalgebra.counit 1 * 1 +
        1 * coactionField (Coalgebra.comul (R := ℚ) (A := O)) Coalgebra.counit 1 := by
  simp only [coactionField, LinearMap.mk₂_apply, Coalgebra.rTensor_counit_comul,
    TensorProduct.lid_tmul, one_smul, mul_one]
  intro h
  have h2 : (1 : O) = 0 := by linear_combination -h
  exact one_ne_zero (α := ℚ[T;T⁻¹]) h2

/-- The coproduct of `∂_x T²`, through `comul_rightInvariantField`:
`Δ (∂_x T²) = (∂_x ⊗ id)(T² ⊗ T²) = 2 T² ⊗ T²`.
Catalogue: qt-con-quasi-poisson-g-variety-g-sts. -/
theorem comul_rightInvariantField_T :
    Coalgebra.comul (R := ℚ) (A := O) (rightInvariantField Gm x (T 2)) =
      (2 : ℚ) • (T 2 ⊗ₜ[ℚ] T 2) := by
  erw [comul_rightInvariantField Gm x (T 2), comul_T']
  rw [LinearMap.rTensor_tmul, rightField_x_T, TensorProduct.smul_tmul']
  norm_num

/-- The coproduct of `∂'_x T²`, through `comul_leftInvariantField`:
`Δ (∂'_x T²) = (id ⊗ ∂'_x)(T² ⊗ T²) = 2 T² ⊗ T²`.
Catalogue: qt-con-quasi-poisson-g-variety-g-sts. -/
theorem comul_leftInvariantField_T :
    Coalgebra.comul (R := ℚ) (A := O) (leftInvariantField Gm x (T 2)) =
      (2 : ℚ) • (T 2 ⊗ₜ[ℚ] T 2) := by
  erw [comul_leftInvariantField Gm x (T 2), comul_T']
  rw [LinearMap.lTensor_tmul, leftField_x_T, TensorProduct.tmul_smul]
  norm_num

end FieldRows

section FieldOrientation

universe u

variable {R : Type u} [CommRing R] (G : CategoryTheory.Grp (CommAlgCat.{u} R)ᵒᵖ)

/-- The side of `comul_rightInvariantField`, conditionally (no model with ∂_X ≠ ∂'_X is given
here): if `∂_X` commuted with `Δ` on the SECOND factor, `Δ ∘ ∂_X = (id ⊗ ∂_X) ∘ Δ`, then `∂_X` would
be `∂'_X` (apply `id ⊗ ε`). So that misreading fails wherever the two fields of `X` differ.
Catalogue: qt-con-quasi-poisson-g-variety-g-sts. -/
theorem rightInvariantField_eq_left_of_comul_lTensor (X : TangentLieAlgebra R G)
    (h : ∀ f : FunctionAlgebra R G, Coalgebra.comul (R := R) (rightInvariantField G X f) =
      (rightInvariantField G X).lTensor _ (Coalgebra.comul f)) (f : FunctionAlgebra R G) :
    rightInvariantField G X f = leftInvariantField G X f := by
  have e := congrArg (fun y => TensorProduct.rid R _ ((Coalgebra.counit (R := R)).lTensor _ y))
    (h f)
  simp only [Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul, one_smul] at e
  rw [e]
  have key : ∀ y : FunctionAlgebra R G ⊗[R] FunctionAlgebra R G,
      TensorProduct.rid R _ ((Coalgebra.counit (R := R)).lTensor _
        ((rightInvariantField G X).lTensor _ y)) =
      TensorProduct.lid R _ ((TangentLieAlgebra.toDual R G X).rTensor _
        (TensorProduct.comm R _ _ y)) := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, TensorProduct.comm_tmul,
        LinearMap.rTensor_tmul, TensorProduct.lid_tmul, counit_rightInvariantField]
    | add y y' hy hy' => simp only [map_add, hy, hy']
  rw [key]
  rfl

/-- The side of `comul_leftInvariantField`, conditionally (no model with ∂_X ≠ ∂'_X is given
here): if `∂'_X` commuted with `Δ` on the FIRST factor, `Δ ∘ ∂'_X = (∂'_X ⊗ id) ∘ Δ`, then `∂'_X`
would be `∂_X` (apply `ε ⊗ id`).
Catalogue: qt-con-quasi-poisson-g-variety-g-sts. -/
theorem leftInvariantField_eq_right_of_comul_rTensor (X : TangentLieAlgebra R G)
    (h : ∀ f : FunctionAlgebra R G, Coalgebra.comul (R := R) (leftInvariantField G X f) =
      (leftInvariantField G X).rTensor _ (Coalgebra.comul f)) (f : FunctionAlgebra R G) :
    leftInvariantField G X f = rightInvariantField G X f := by
  have e := congrArg (fun y => TensorProduct.lid R _ ((Coalgebra.counit (R := R)).rTensor _ y))
    (h f)
  simp only [Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul] at e
  rw [e]
  have key : ∀ y : FunctionAlgebra R G ⊗[R] FunctionAlgebra R G,
      TensorProduct.lid R _ ((Coalgebra.counit (R := R)).rTensor _
        ((leftInvariantField G X).rTensor _ y)) =
      TensorProduct.lid R _ ((TangentLieAlgebra.toDual R G X).rTensor _ y) := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, counit_leftInvariantField]
    | add y y' hy hy' => simp only [map_add, hy, hy']
  rw [key]
  rfl

end FieldOrientation

end QuasiPoissonSanity

section CoactionFieldUnfold

variable {R : Type*} [CommRing R] {H : Type*} [AddCommGroup H] [Module R H]
  {A : Type*} [AddCommGroup A] [Module R A]

/-- `coactionField` is `lid ∘ (D ⊗ id) ∘ ρ` by its definition: `D·f = (D ⊗ id)(ρ f)` read into
`A` through `R ⊗ A ≅ A`.
Catalogue: qt-def-multiplicative-moment-map. -/
theorem coactionField_eq_lid_rTensor (ρ : A →ₗ[R] H ⊗[R] A) (D : Module.Dual R H) (f : A) :
    coactionField ρ D f = TensorProduct.lid R A (D.rTensor A (ρ f)) :=
  rfl

end CoactionFieldUnfold

section ReductionTranslation

variable {R : Type*} [CommRing R] {H : Type*} [CommRing H] [HopfAlgebra R H]

/-- Characterisation (orbit of a free action): a group acting on itself by translation, with the
moment map constant at `e`, reduces at `e` to a point. The fibre is the whole group and the only
translation-invariant functions on it are the constants, so `O(μ⁻¹(e))^G` is the image of the
ground ring. Catches a reduction that forgets to take invariants.
Catalogue: qt-def-hamiltonian-reduction. -/
theorem hamiltonianReductionRing_comul :
    hamiltonianReductionRing (Bialgebra.comulAlgHom R H)
      ((Algebra.ofId R H).comp (Bialgebra.counitAlgHom R H)) (Bialgebra.counitAlgHom R H) = ⊥ := by
  refine eq_bot_iff.mpr fun y hy => ?_
  simp only [hamiltonianReductionRing, Subalgebra.mem_map] at hy
  obtain ⟨f, hf, rfl⟩ := hy
  have hI : ∀ a ∈ Ideal.map ((Algebra.ofId R H).comp (Bialgebra.counitAlgHom R H))
      (RingHom.ker (Bialgebra.counitAlgHom R H)), Bialgebra.counitAlgHom R H a = 0 := by
    intro a ha
    have hle : Ideal.map ((Algebra.ofId R H).comp (Bialgebra.counitAlgHom R H))
        (RingHom.ker (Bialgebra.counitAlgHom R H)) ≤ RingHom.ker (Bialgebra.counitAlgHom R H) := by
      rw [Ideal.map_le_iff_le_comap]
      intro b hb
      rw [RingHom.mem_ker] at hb
      rw [Ideal.mem_comap, RingHom.mem_ker]
      show Bialgebra.counitAlgHom R H (Algebra.ofId R H (Bialgebra.counitAlgHom R H b)) = 0
      rw [hb, map_zero, map_zero]
    exact RingHom.mem_ker.mp (hle ha)
  have key := congrArg (fun z => TensorProduct.rid R H
    ((Ideal.Quotient.liftₐ _ (Bialgebra.counitAlgHom R H) hI).toLinearMap.lTensor H z))
    (AlgHom.mem_equalizer _ _ f |>.mp hf)
  have hl : ∀ z : H ⊗[R] H,
      (Ideal.Quotient.liftₐ _ (Bialgebra.counitAlgHom R H) hI).toLinearMap.lTensor H
        (Algebra.TensorProduct.map (AlgHom.id R H) (Ideal.Quotient.mkₐ R _) z) =
      (Coalgebra.counit (R := R) (A := H)).lTensor H z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, LinearMap.lTensor_tmul,
        AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.liftₐ_apply]
      rfl
    | add z z' hz hz' => simp only [map_add, hz, hz']
  have hf' : f = Bialgebra.counitAlgHom R H f • (1 : H) := by
    simp only [AlgHom.comp_apply, hl, Bialgebra.comulAlgHom_apply,
      Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul, one_smul,
      Algebra.TensorProduct.includeRight_apply, LinearMap.lTensor_tmul,
      AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.liftₐ_apply] at key
    exact key
  rw [hf', map_smul, map_one]
  exact Algebra.mem_bot.mpr ⟨_, Algebra.algebraMap_eq_smul_one _⟩

end ReductionTranslation

section ReductionTranslationPoint

universe u

variable {R H : Type u} [CommRing R] [CommRing H] [HopfAlgebra R H]

/-- Test for `hamiltonianReduction` (orbit of a free action): a group acting on itself by
translation, with the moment map constant at `e`, reduces at `e` to the point `Spec R`.  The
invariant functions on the fibre, which is the whole group, are the constants, and the reduction
is the spectrum of the ground ring.  A reduction that keeps every function on the fibre would
give the group itself.
Catalogue: qt-def-hamiltonian-reduction. -/
theorem hamiltonianReduction_comul :
    hamiltonianReductionRing (Bialgebra.comulAlgHom R H)
        ((Algebra.ofId R H).comp (Bialgebra.counitAlgHom R H)) (Bialgebra.counitAlgHom R H) = ⊥ ∧
      Nonempty (hamiltonianReduction (Bialgebra.comulAlgHom R H)
          ((Algebra.ofId R H).comp (Bialgebra.counitAlgHom R H)) (Bialgebra.counitAlgHom R H) ≅
        AlgebraicGeometry.Spec (CommRingCat.of R)) := by
  refine ⟨hamiltonianReductionRing_comul, ?_⟩
  have hI : ∀ a ∈ Ideal.map ((Algebra.ofId R H).comp (Bialgebra.counitAlgHom R H))
      (RingHom.ker (Bialgebra.counitAlgHom R H)), Bialgebra.counitAlgHom R H a = 0 := by
    intro a ha
    have hle : Ideal.map ((Algebra.ofId R H).comp (Bialgebra.counitAlgHom R H))
        (RingHom.ker (Bialgebra.counitAlgHom R H)) ≤ RingHom.ker (Bialgebra.counitAlgHom R H) := by
      rw [Ideal.map_le_iff_le_comap]
      intro b hb
      rw [RingHom.mem_ker] at hb
      rw [Ideal.mem_comap, RingHom.mem_ker]
      show Bialgebra.counitAlgHom R H (Algebra.ofId R H (Bialgebra.counitAlgHom R H b)) = 0
      rw [hb, map_zero, map_zero]
    exact RingHom.mem_ker.mp (hle ha)
  have hinj : Function.Injective (algebraMap R (H ⧸ Ideal.map
      ((Algebra.ofId R H).comp (Bialgebra.counitAlgHom R H))
      (RingHom.ker (Bialgebra.counitAlgHom R H)))) := by
    intro a b hab
    have h := congrArg (Ideal.Quotient.liftₐ _ (Bialgebra.counitAlgHom R H) hI) hab
    simpa only [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] using h
  have e : hamiltonianReductionRing (Bialgebra.comulAlgHom R H)
      ((Algebra.ofId R H).comp (Bialgebra.counitAlgHom R H)) (Bialgebra.counitAlgHom R H) ≃ₐ[R] R :=
    (Subalgebra.equivOfEq _ _ hamiltonianReductionRing_comul).trans
      (Algebra.botEquivOfInjective hinj)
  exact ⟨AlgebraicGeometry.Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.symm.op⟩

end ReductionTranslationPoint

namespace QuasiPoissonSanity

/-- The sum of the coefficients, `x^a y^b ↦ 1`: evaluation of a function on `𝔾_m²` at `(1, 1)`. -/
def evalOne : A2 →ₐ[ℚ] ℚ := AddMonoidAlgebra.lift ℚ ℚ (ℤ × ℤ) 1

/-- The ideal of the fibre `μ⁻¹(e) = {y = 1}` of the moment map `(x, y) ↦ y`. -/
abbrev fibreIdeal : Ideal A2 := Ideal.map momentGm (RingHom.ker (Bialgebra.counitAlgHom ℚ O))

/-- On the fibre `y = 1` the monomial `x^a y^b` is `x^a`. -/
theorem mk_single_eq (a b : ℤ) :
    Ideal.Quotient.mk fibreIdeal (AddMonoidAlgebra.single (a, b) (1 : ℚ)) =
      Ideal.Quotient.mk fibreIdeal (AddMonoidAlgebra.single (a, (0 : ℤ)) (1 : ℚ)) := by
  rw [Ideal.Quotient.eq]
  have h : (T b - 1 : O) ∈ RingHom.ker (Bialgebra.counitAlgHom ℚ O) := by
    rw [RingHom.mem_ker, map_sub, map_one]
    show Coalgebra.counit (R := ℚ) (A := O) (T b) - 1 = 0
    rw [counit_T', sub_self]
  have h2 := Ideal.mul_mem_left fibreIdeal (AddMonoidAlgebra.single (a, (0 : ℤ)) (1 : ℚ))
    (Ideal.mem_map_of_mem momentGm h)
  rw [map_sub, map_one, momentGm_T, mul_sub, mul_one, AddMonoidAlgebra.single_mul_single] at h2
  simpa using h2

/-- Test for `hamiltonianReductionRing` on the source's kind of datum: for the log-canonical
torus `(𝔾_m², {x, y} = x y)` with `𝔾_m` scaling `x` and moment map `(x, y) ↦ y`
(`logTorusHamiltonian`), the invariant functions on the fibre `μ⁻¹(e) = {y = 1}` are the constants:
`𝔾_m` acts on the fibre `𝔾_m` by translation.
Catalogue: qt-def-hamiltonian-reduction. -/
theorem hamiltonianReductionRing_logTorus :
    hamiltonianReductionRing scaleCoaction momentGm (Bialgebra.counitAlgHom ℚ O) = ⊥ := by
  refine eq_bot_iff.mpr fun y hy => ?_
  simp only [hamiltonianReductionRing, Subalgebra.mem_map] at hy
  obtain ⟨f, hf, rfl⟩ := hy
  let σ : O →ₐ[ℚ] A2 ⧸ fibreIdeal :=
    (Ideal.Quotient.mkₐ ℚ fibreIdeal).comp (momentX.comp (antipodeAlgHom ℚ O))
  let θ : O ⊗[ℚ] (A2 ⧸ fibreIdeal) →ₐ[ℚ] A2 ⧸ fibreIdeal :=
    Algebra.TensorProduct.lift σ (AlgHom.id ℚ _) (fun _ _ => Commute.all _ _)
  have hθ : (θ.comp ((Algebra.TensorProduct.map (AlgHom.id ℚ O)
      (Ideal.Quotient.mkₐ ℚ fibreIdeal)).comp scaleCoaction)).toLinearMap =
        ((Algebra.ofId ℚ (A2 ⧸ fibreIdeal)).comp evalOne).toLinearMap := by
    refine A2_lhom_ext fun α => ?_
    obtain ⟨a, b⟩ := α
    simp only [AlgHom.toLinearMap_apply, AlgHom.comp_apply, scaleCoaction_single,
      Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, θ, Algebra.TensorProduct.lift_tmul, σ]
    have h1 : antipodeAlgHom ℚ O (T a) = T (-a) := antipode_T' a
    have h2 : evalOne (AddMonoidAlgebra.single (a, b) (1 : ℚ)) = 1 := by
      rw [evalOne, AddMonoidAlgebra.lift_single, one_smul]
      rfl
    rw [h1, momentX_T, h2, map_one, Ideal.Quotient.mkₐ_eq_mk, mk_single_eq a b, ← map_mul,
      AddMonoidAlgebra.single_mul_single]
    simp only [Prod.mk_add_mk, neg_add_cancel, add_zero, mul_one]
    rfl
  have key := congrArg θ ((AlgHom.mem_equalizer _ _ f).mp hf)
  have h3 := LinearMap.congr_fun hθ f
  simp only [AlgHom.toLinearMap_apply, AlgHom.comp_apply] at h3 key
  rw [h3, Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.lift_tmul, map_one,
    one_mul] at key
  exact Algebra.mem_bot.mpr ⟨evalOne f, key⟩

/-- The fibre `μ⁻¹(e)` of the log-canonical torus is not empty: it contains the point `(1, 1)`. -/
theorem fibreIdeal_le_ker_evalOne : fibreIdeal ≤ RingHom.ker evalOne := by
  rw [Ideal.map_le_iff_le_comap]
  intro h hh
  rw [Ideal.mem_comap, RingHom.mem_ker]
  have key : (evalOne.comp momentGm).toLinearMap = (Bialgebra.counitAlgHom ℚ O).toLinearMap :=
    O_lhom_ext fun n => by
      simp only [AlgHom.toLinearMap_apply, AlgHom.comp_apply, momentGm_T]
      rw [evalOne, AddMonoidAlgebra.lift_single, one_smul]
      exact (counit_T' n).symm
  have h1 : evalOne (momentGm h) = Bialgebra.counitAlgHom ℚ O h := LinearMap.congr_fun key h
  rw [h1]
  exact hh

/-- Test for `hamiltonianReduction` on the source's kind of datum: the Hamiltonian reduction at
`e` of the log-canonical torus `(𝔾_m², {x, y} = x y)`, with `𝔾_m` scaling `x` and moment map
`(x, y) ↦ y`, is one rational point `Spec ℚ`.
Catalogue: qt-def-hamiltonian-reduction. -/
theorem hamiltonianReduction_logTorus :
    Nonempty (hamiltonianReduction scaleCoaction momentGm (Bialgebra.counitAlgHom ℚ O) ≅
      AlgebraicGeometry.Spec (CommRingCat.of ℚ)) := by
  have : Nontrivial (A2 ⧸ fibreIdeal) :=
    Ideal.Quotient.nontrivial_iff.mpr fun h => by
      have h1 : (1 : A2) ∈ RingHom.ker evalOne := fibreIdeal_le_ker_evalOne (h ▸ Submodule.mem_top)
      rw [RingHom.mem_ker, map_one] at h1
      exact one_ne_zero h1
  have e : hamiltonianReductionRing scaleCoaction momentGm (Bialgebra.counitAlgHom ℚ O) ≃ₐ[ℚ] ℚ :=
    (Subalgebra.equivOfEq _ _ hamiltonianReductionRing_logTorus).trans
      (Algebra.botEquiv ℚ (A2 ⧸ fibreIdeal))
  exact ⟨AlgebraicGeometry.Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.symm.op⟩

/-- The monomials of the rational point `2` of `𝔾_m`, `T^n ↦ 2^n`. -/
def evalTwoHom : Multiplicative ℤ →* ℚ where
  toFun n := (2 : ℚ) ^ n.toAdd
  map_one' := by simp
  map_mul' m n := by rw [toAdd_mul, zpow_add₀ two_ne_zero]

/-- The rational point `2` of `𝔾_m`, `f ↦ f(2)`: the moment map `Spec ℚ → 𝔾_m` of the one-point
space with value `2`. -/
def evalTwo : O →ₐ[ℚ] ℚ := AddMonoidAlgebra.lift ℚ ℚ ℤ evalTwoHom

/-- `T^n` takes the value `2^n` at the point `2`. -/
theorem evalTwo_T (n : ℤ) : evalTwo (T n) = 2 ^ n := by
  show AddMonoidAlgebra.lift ℚ ℚ ℤ evalTwoHom (AddMonoidAlgebra.single n 1) = _
  rw [AddMonoidAlgebra.lift_single, one_smul]
  rfl

/-- The fibre over `e` of the moment map with value `2` is empty: its ideal contains
`μ(T - 1) = 1`. -/
theorem map_evalTwo_ker_counit :
    Ideal.map evalTwo (RingHom.ker (Bialgebra.counitAlgHom ℚ O)) = ⊤ := by
  have h : (T 1 - 1 : O) ∈ RingHom.ker (Bialgebra.counitAlgHom ℚ O) := by
    rw [RingHom.mem_ker, map_sub, map_one]
    show Coalgebra.counit (R := ℚ) (A := O) (T 1) - 1 = 0
    rw [counit_T', sub_self]
  have h2 := Ideal.mem_map_of_mem evalTwo h
  rw [map_sub, map_one, evalTwo_T] at h2
  exact Ideal.eq_top_of_isUnit_mem _ h2 (by norm_num)

/-- Non-instance (empty fibre): for the one-point space with trivial `𝔾_m`-action and moment map
of value `2`, no point lies over `e`, so the ring of the reduction at `e` is the zero ring: in it
`1 = 0`. Catches a reduction that does not restrict to the fibre `μ⁻¹(ξ)` (for example, all of `X`, whose
invariant ring `ℚ` is not zero).
Catalogue: qt-def-hamiltonian-reduction. -/
theorem hamiltonianReductionRing_evalTwo :
    (1 : hamiltonianReductionRing (Algebra.TensorProduct.includeRight : ℚ →ₐ[ℚ] O ⊗[ℚ] ℚ)
      evalTwo (Bialgebra.counitAlgHom ℚ O)) = 0 :=
  (subsingleton_hamiltonianReductionRing _ _ _ map_evalTwo_ker_counit).elim _ _

/-- Non-instance (empty fibre): the Hamiltonian reduction at `e` of the one-point space with
moment map of value `2 ≠ e` is the empty scheme.
Catalogue: qt-def-hamiltonian-reduction. -/
theorem isEmpty_hamiltonianReduction_evalTwo :
    IsEmpty (hamiltonianReduction (Algebra.TensorProduct.includeRight : ℚ →ₐ[ℚ] O ⊗[ℚ] ℚ)
      evalTwo (Bialgebra.counitAlgHom ℚ O)) := by
  have := subsingleton_hamiltonianReductionRing
    (Algebra.TensorProduct.includeRight : ℚ →ₐ[ℚ] O ⊗[ℚ] ℚ) evalTwo (Bialgebra.counitAlgHom ℚ O)
    map_evalTwo_ker_counit
  show IsEmpty (PrimeSpectrum _)
  infer_instance

/-- The fibre over the point `2` of the moment map with value `2` is the whole one-point space:
its ideal `μ(ker ξ)` is zero. -/
theorem map_evalTwo_ker_evalTwo : Ideal.map evalTwo (RingHom.ker evalTwo) = ⊥ := by
  rw [eq_bot_iff, Ideal.map_le_iff_le_comap]
  exact fun x hx => Ideal.mem_comap.2 ((Ideal.mem_bot).2 (RingHom.mem_ker.1 hx))

/-- The fibre that is reduced is the one over `ξ`: the one-point space with trivial
`𝔾_m`-action and moment map of value `2`, reduced at the point `ξ = 2` of `𝔾_m`, is the point
`Spec ℚ`, while its reduction at `e` is empty (`isEmpty_hamiltonianReduction_evalTwo`).
Catalogue: qt-def-hamiltonian-reduction. -/
theorem hamiltonianReduction_evalTwo_evalTwo :
    Nonempty (hamiltonianReduction (Algebra.TensorProduct.includeRight : ℚ →ₐ[ℚ] O ⊗[ℚ] ℚ)
      evalTwo evalTwo ≅ AlgebraicGeometry.Spec (CommRingCat.of ℚ)) := by
  have e : hamiltonianReductionRing (Algebra.TensorProduct.includeRight : ℚ →ₐ[ℚ] O ⊗[ℚ] ℚ)
      evalTwo evalTwo ≃ₐ[ℚ] ℚ :=
    ((Subalgebra.equivOfEq _ _ (hamiltonianReductionRing_includeRight evalTwo evalTwo)).trans
      Subalgebra.topEquiv).trans
      ((Ideal.quotientEquivAlgOfEq ℚ map_evalTwo_ker_evalTwo).trans (AlgEquiv.quotientBot ℚ ℚ))
  exact ⟨AlgebraicGeometry.Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.symm.op⟩

/-- The fibre is the scheme-theoretic one: the fat point `Spec ℚ[ε]`, `ε² = 0`, with the trivial
group acting, reduced at the only point of the group, is the fat point itself, so the ring of
the reduction is not reduced: it holds the nilpotent `ε`.
Catalogue: qt-def-hamiltonian-reduction. -/
theorem not_isReduced_hamiltonianReductionRing_dualNumber :
    ¬ IsReduced (hamiltonianReductionRing
      (Algebra.TensorProduct.includeRight : DualNumber ℚ →ₐ[ℚ] ℚ ⊗[ℚ] DualNumber ℚ)
      (Algebra.ofId ℚ (DualNumber ℚ)) (AlgHom.id ℚ ℚ)) := by
  intro hred
  have hI : Ideal.map (Algebra.ofId ℚ (DualNumber ℚ)) (RingHom.ker (AlgHom.id ℚ ℚ)) = ⊥ := by
    rw [eq_bot_iff, Ideal.map_le_iff_le_comap]
    intro x hx
    have hx0 : x = 0 := hx
    rw [hx0]
    exact Ideal.zero_mem _
  have hmem : Ideal.Quotient.mkₐ ℚ
      (Ideal.map (Algebra.ofId ℚ (DualNumber ℚ)) (RingHom.ker (AlgHom.id ℚ ℚ))) DualNumber.eps ∈
      hamiltonianReductionRing
        (Algebra.TensorProduct.includeRight : DualNumber ℚ →ₐ[ℚ] ℚ ⊗[ℚ] DualNumber ℚ)
        (Algebra.ofId ℚ (DualNumber ℚ)) (AlgHom.id ℚ ℚ) := by
    rw [hamiltonianReductionRing_includeRight]
    exact Algebra.mem_top
  have hsq : (⟨_, hmem⟩ : hamiltonianReductionRing
      (Algebra.TensorProduct.includeRight : DualNumber ℚ →ₐ[ℚ] ℚ ⊗[ℚ] DualNumber ℚ)
      (Algebra.ofId ℚ (DualNumber ℚ)) (AlgHom.id ℚ ℚ)) ^ 2 = 0 := by
    apply Subtype.ext
    show Ideal.Quotient.mkₐ ℚ _ DualNumber.eps ^ 2 = 0
    rw [← map_pow, pow_two, DualNumber.eps_mul_eps, map_zero]
  have h0 := hred.eq_zero _ ⟨2, hsq⟩
  have h1 : Ideal.Quotient.mk
      (Ideal.map (Algebra.ofId ℚ (DualNumber ℚ)) (RingHom.ker (AlgHom.id ℚ ℚ))) DualNumber.eps =
      0 := congrArg Subtype.val h0
  rw [Ideal.Quotient.eq_zero_iff_mem, hI, Ideal.mem_bot] at h1
  have h2 := congrArg TrivSqZeroExt.snd h1
  simp at h2

/-- The same for the scheme: the reduction of the fat point by the trivial group is not a reduced
scheme. Catches a reduction that takes the reduced fibre, which is always reduced.
Catalogue: qt-def-hamiltonian-reduction. -/
theorem not_isReduced_hamiltonianReduction_dualNumber :
    ¬ AlgebraicGeometry.IsReduced (hamiltonianReduction
      (Algebra.TensorProduct.includeRight : DualNumber ℚ →ₐ[ℚ] ℚ ⊗[ℚ] DualNumber ℚ)
      (Algebra.ofId ℚ (DualNumber ℚ)) (AlgHom.id ℚ ℚ)) := fun h =>
  not_isReduced_hamiltonianReductionRing_dualNumber
    ((AlgebraicGeometry.affine_isReduced_iff _).mp h)

end QuasiPoissonSanity

namespace CartanTrivectorSanity

section Laws

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- `φ = [c₁₂, c₁₃]` changes sign when its last two legs are exchanged, for every `c`.
Catalogue: qt-con-quasi-poisson-group-g. -/
theorem swap_two_three_cartanTrivector (c : L ⊗[R] L) :
    (TensorProduct.comm R L L).toLinearMap.lTensor L (LieAlgebra.cartanTrivector R c) =
      -LieAlgebra.cartanTrivector R c := by
  have key : (TensorProduct.comm R L L).toLinearMap.lTensor L ∘ₗ
      ((LieModule.toModuleHom R L L : L ⊗[R] L →ₗ[R] L).rTensor (L ⊗[R] L) ∘ₗ
        (TensorProduct.tensorTensorTensorComm R L L L L).toLinearMap) =
      -(((LieModule.toModuleHom R L L : L ⊗[R] L →ₗ[R] L).rTensor (L ⊗[R] L) ∘ₗ
        (TensorProduct.tensorTensorTensorComm R L L L L).toLinearMap) ∘ₗ
          (TensorProduct.comm R (L ⊗[R] L) (L ⊗[R] L)).toLinearMap) := by
    refine TensorProduct.ext_fourfold' fun a b e f => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.neg_apply,
      TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.comm_tmul,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LieModuleHom.coe_toLinearMap,
      LieModule.toModuleHom_apply]
    rw [← lie_skew a e, TensorProduct.neg_tmul]
  have h := LinearMap.congr_fun key (c ⊗ₜ[R] c)
  simpa [LieAlgebra.cartanTrivector] using h

/-- `φ` is invariant when `c` is: `⁅x, φ⁆ = 0` for every `x`.
Catalogue: qt-con-quasi-poisson-group-g. -/
theorem lie_cartanTrivector (c : L ⊗[R] L) (hinv : ∀ x : L, ⁅x, c⁆ = 0) (x : L) :
    ⁅x, LieAlgebra.cartanTrivector R c⁆ = 0 := by
  have key : LieModule.toEnd R L (L ⊗[R] (L ⊗[R] L)) x ∘ₗ
      ((LieModule.toModuleHom R L L : L ⊗[R] L →ₗ[R] L).rTensor (L ⊗[R] L) ∘ₗ
        (TensorProduct.tensorTensorTensorComm R L L L L).toLinearMap) =
      ((LieModule.toModuleHom R L L : L ⊗[R] L →ₗ[R] L).rTensor (L ⊗[R] L) ∘ₗ
        (TensorProduct.tensorTensorTensorComm R L L L L).toLinearMap) ∘ₗ
          LieModule.toEnd R L ((L ⊗[R] L) ⊗[R] (L ⊗[R] L)) x := by
    refine TensorProduct.ext_fourfold' fun a b e f => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LieModule.toEnd_apply_apply,
      TensorProduct.LieModule.lie_tmul_right, TensorProduct.add_tmul, TensorProduct.tmul_add,
      map_add, TensorProduct.tensorTensorTensorComm_tmul, LinearMap.rTensor_tmul,
      LieModuleHom.coe_toLinearMap, LieModule.toModuleHom_apply]
    rw [leibniz_lie x a e, TensorProduct.add_tmul]
    abel
  have h := LinearMap.congr_fun key (c ⊗ₜ[R] c)
  simp only [LinearMap.comp_apply, LieModule.toEnd_apply_apply,
    TensorProduct.LieModule.lie_tmul_right, hinv, TensorProduct.zero_tmul,
    TensorProduct.tmul_zero, add_zero, map_zero] at h
  exact h

/-- `[c₁₂, c₂₃]` as a linear map in `c ⊗ c`: `(a ⊗ b) ⊗ (e ⊗ f) ↦ a ⊗ ⁅b, e⁆ ⊗ f`. -/
def c12c23 (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] :
    (L ⊗[R] L) ⊗[R] (L ⊗[R] L) →ₗ[R] L ⊗[R] (L ⊗[R] L) :=
  ((LieModule.toModuleHom R L L : L ⊗[R] L →ₗ[R] L).rTensor L).lTensor L ∘ₗ
    (TensorProduct.assoc R L L L).symm.toLinearMap.lTensor L ∘ₗ
      (TensorProduct.assoc R L L (L ⊗[R] L)).toLinearMap

/-- `[c₁₂, c₂₃]` on pure tensors. -/
theorem c12c23_tmul (a b e f : L) :
    c12c23 R L ((a ⊗ₜ[R] b) ⊗ₜ[R] (e ⊗ₜ[R] f)) = a ⊗ₜ[R] (⁅b, e⁆ ⊗ₜ[R] f) := by
  simp [c12c23]

/-- The bracket of the first leg of the first tensor with the second tensor,
`(a ⊗ b) ⊗ v ↦ ⁅a, v⁆ ⊗ b`, reassociated. -/
def legBracket (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] :
    (L ⊗[R] L) ⊗[R] (L ⊗[R] L) →ₗ[R] L ⊗[R] (L ⊗[R] L) :=
  (TensorProduct.assoc R L L L).toLinearMap ∘ₗ
    (LieModule.toModuleHom R L (L ⊗[R] L) : L ⊗[R] (L ⊗[R] L) →ₗ[R] L ⊗[R] L).rTensor L ∘ₗ
      (TensorProduct.rightComm R L L (L ⊗[R] L)).toLinearMap

/-- `legBracket` kills `u ⊗ c` when `c` is invariant. -/
theorem legBracket_tmul_invariant (c : L ⊗[R] L) (hinv : ∀ x : L, ⁅x, c⁆ = 0) (u : L ⊗[R] L) :
    legBracket R L (u ⊗ₜ[R] c) = 0 := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [legBracket, hinv]
  | add u v hu hv => rw [TensorProduct.add_tmul, map_add, hu, hv, add_zero]

/-- The legs and the sign: for an invariant `c`, `[c₁₂, c₁₃] = -[c₁₂, c₂₃]`
(because `[c₁₂, c₁₃ + c₂₃] = 0`), so taking `[c₁₂, c₂₃]` for `φ` is a sign error.
Catalogue: qt-con-quasi-poisson-group-g. -/
theorem cartanTrivector_eq_neg_c12c23 (c : L ⊗[R] L) (hinv : ∀ x : L, ⁅x, c⁆ = 0) :
    LieAlgebra.cartanTrivector R c = -c12c23 R L (c ⊗ₜ[R] c) := by
  have key : ((LieModule.toModuleHom R L L : L ⊗[R] L →ₗ[R] L).rTensor (L ⊗[R] L) ∘ₗ
        (TensorProduct.tensorTensorTensorComm R L L L L).toLinearMap) + c12c23 R L =
      -(legBracket R L ∘ₗ (TensorProduct.comm R (L ⊗[R] L) (L ⊗[R] L)).toLinearMap) := by
    refine TensorProduct.ext_fourfold' fun a b e f => ?_
    simp only [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, c12c23_tmul, legBracket, TensorProduct.comm_tmul,
      TensorProduct.rightComm_tmul, TensorProduct.tensorTensorTensorComm_tmul,
      LinearMap.rTensor_tmul, LieModuleHom.coe_toLinearMap, LieModule.toModuleHom_apply,
      TensorProduct.LieModule.lie_tmul_right, TensorProduct.add_tmul, map_add,
      TensorProduct.assoc_tmul]
    rw [← lie_skew e a, ← lie_skew e b, TensorProduct.neg_tmul, TensorProduct.neg_tmul,
      TensorProduct.tmul_neg, neg_add, neg_neg, neg_neg]
  have h := LinearMap.congr_fun key (c ⊗ₜ[R] c)
  simp only [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.comm_tmul, legBracket_tmul_invariant c hinv, neg_zero] at h
  exact eq_neg_of_add_eq_zero_left h

/-- For a symmetric invariant `c`, `φ` changes sign when its first two legs are exchanged. With
`swap_two_three_cartanTrivector` and `lie_cartanTrivector` this is the source's `φ ∈ ∧³(𝔤)^G`.
Catalogue: qt-con-quasi-poisson-group-g. -/
theorem swap_one_two_cartanTrivector (c : L ⊗[R] L) (hsymm : TensorProduct.comm R L L c = c)
    (hinv : ∀ x : L, ⁅x, c⁆ = 0) :
    TensorProduct.leftComm R L L L (LieAlgebra.cartanTrivector R c) =
      -LieAlgebra.cartanTrivector R c := by
  have key : (TensorProduct.leftComm R L L L).toLinearMap ∘ₗ
      ((LieModule.toModuleHom R L L : L ⊗[R] L →ₗ[R] L).rTensor (L ⊗[R] L) ∘ₗ
        (TensorProduct.tensorTensorTensorComm R L L L L).toLinearMap) =
      c12c23 R L ∘ₗ (TensorProduct.comm R L L).toLinearMap.rTensor (L ⊗[R] L) := by
    refine TensorProduct.ext_fourfold' fun a b e f => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, c12c23_tmul,
      TensorProduct.tensorTensorTensorComm_tmul, LinearMap.rTensor_tmul,
      LieModuleHom.coe_toLinearMap, LieModule.toModuleHom_apply, TensorProduct.leftComm_tmul,
      TensorProduct.comm_tmul]
  have h := LinearMap.congr_fun key (c ⊗ₜ[R] c)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.rTensor_tmul, hsymm] at h
  rw [← neg_eq_iff_eq_neg.mpr (cartanTrivector_eq_neg_c12c23 c hinv)] at h
  exact h

end Laws

section GL2

attribute [local instance 100] LieRing.ofAssociativeRing

/-- `𝔤𝔩₂(ℚ)`, the Lie algebra of the connected reductive group `GL₂`: the `2 × 2` matrices with the
commutator. -/
abbrev gl2 : Type := Matrix (Fin 2) (Fin 2) ℚ

/-- The elementary matrix `E_{ij}`. -/
abbrev E (i j : Fin 2) : gl2 := Matrix.single i j 1

/-- `⁅E_{ij}, E_{kl}⁆ = δ_{jk} E_{il} - δ_{li} E_{kj}`. -/
theorem lie_E (i j k l : Fin 2) :
    (⁅E i j, E k l⁆ : gl2) = (if j = k then E i l else 0) - (if l = i then E k j else 0) := by
  rw [Ring.lie_def]
  split_ifs with h1 h2 h2 <;>
    simp [Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne, h1, h2]

/-- The Casimir element of the trace form of `𝔤𝔩₂`: `c = Σ_{ij} E_{ij} ⊗ E_{ji}`. -/
def cTr : gl2 ⊗[ℚ] gl2 :=
  E 0 0 ⊗ₜ E 0 0 + E 1 1 ⊗ₜ E 1 1 + E 0 1 ⊗ₜ E 1 0 + E 1 0 ⊗ₜ E 0 1

/-- The Casimir element is symmetric. -/
theorem comm_cTr : TensorProduct.comm ℚ gl2 gl2 cTr = cTr := by
  simp only [cTr, map_add, TensorProduct.comm_tmul]
  abel

/-- The Casimir element is invariant under each elementary matrix. -/
theorem lie_E_cTr (i j : Fin 2) : ⁅E i j, cTr⁆ = 0 := by
  rw [cTr]
  simp only [lie_add, TensorProduct.LieModule.lie_tmul_right, lie_E]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq, if_true, if_false, sub_zero,
      zero_sub, sub_tmul, tmul_sub, tmul_neg, neg_tmul, tmul_zero, zero_tmul] <;>
    abel

/-- The Casimir element is `𝔤𝔩₂`-invariant. -/
theorem lie_cTr (x : gl2) : ⁅x, cTr⁆ = 0 := by
  rw [← (Matrix.stdBasis ℚ (Fin 2) (Fin 2)).sum_repr x]
  simp only [sum_lie, smul_lie, Fintype.sum_prod_type, Matrix.stdBasis_eq_single, lie_E_cTr,
    smul_zero, Finset.sum_const_zero]

/-- `c♯ξ = Σ_{ij} ξ(E_{ij}) E_{ji}`. -/
theorem sharp_cTr (ξ : Module.Dual ℚ gl2) :
    TensorProduct.lid ℚ gl2 (ξ.rTensor gl2 cTr) =
      ξ (E 0 0) • E 0 0 + ξ (E 1 1) • E 1 1 + ξ (E 0 1) • E 1 0 + ξ (E 1 0) • E 0 1 := by
  simp [cTr]

/-- The datum of the source on `GL₂`: the Casimir element of the trace form is a nondegenerate
invariant symmetric element of `𝔤𝔩₂ ⊗ 𝔤𝔩₂`.
Catalogue: qt-con-quasi-poisson-group-g. -/
theorem isInvariantPairing_cTr : LieAlgebra.IsInvariantPairing ℚ cTr := by
  refine ⟨comm_cTr, lie_cTr, fun ξ η h => ?_, fun X => ?_⟩
  · beta_reduce at h
    rw [sharp_cTr, sharp_cTr] at h
    refine (Matrix.stdBasis ℚ (Fin 2) (Fin 2)).ext fun p => ?_
    rw [Matrix.stdBasis_eq_single]
    obtain ⟨i, j⟩ := p
    have := congrFun (congrFun h j) i
    fin_cases i <;> fin_cases j <;> simpa [Matrix.single_apply] using this
  · refine ⟨X 0 0 • Matrix.entryLinearMap ℚ ℚ (0 : Fin 2) (0 : Fin 2) +
      X 1 1 • Matrix.entryLinearMap ℚ ℚ (1 : Fin 2) (1 : Fin 2) +
      X 1 0 • Matrix.entryLinearMap ℚ ℚ (0 : Fin 2) (1 : Fin 2) +
      X 0 1 • Matrix.entryLinearMap ℚ ℚ (1 : Fin 2) (0 : Fin 2), ?_⟩
    beta_reduce
    rw [sharp_cTr]
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- The value of `φ = [c₁₂, c₁₃]` at the Casimir element of `𝔤𝔩₂`, with `e = E₀₁`, `f = E₁₀`,
`h = E₀₀ - E₁₁`: the totally antisymmetric tensor
`h ⊗ f ⊗ e - h ⊗ e ⊗ f - e ⊗ f ⊗ h + e ⊗ h ⊗ f + f ⊗ e ⊗ h - f ⊗ h ⊗ e`, which lies in `∧³ 𝔰𝔩₂`.
Catalogue: qt-con-quasi-poisson-group-g. -/
theorem cartanTrivector_cTr :
    LieAlgebra.cartanTrivector ℚ cTr =
      (E 0 0 - E 1 1) ⊗ₜ (E 1 0 ⊗ₜ E 0 1) - (E 0 0 - E 1 1) ⊗ₜ (E 0 1 ⊗ₜ E 1 0)
        - E 0 1 ⊗ₜ (E 1 0 ⊗ₜ (E 0 0 - E 1 1)) + E 0 1 ⊗ₜ ((E 0 0 - E 1 1) ⊗ₜ E 1 0)
        + E 1 0 ⊗ₜ (E 0 1 ⊗ₜ (E 0 0 - E 1 1)) - E 1 0 ⊗ₜ ((E 0 0 - E 1 1) ⊗ₜ E 0 1) := by
  simp only [LieAlgebra.cartanTrivector, cTr, tmul_add, add_tmul, map_add, LinearMap.comp_apply,
    LinearEquiv.coe_coe, TensorProduct.tensorTensorTensorComm_tmul, LinearMap.rTensor_tmul,
    LieModuleHom.coe_toLinearMap, LieModule.toModuleHom_apply, lie_E]
  simp only [Fin.isValue, Fin.reduceEq, if_true, if_false, sub_zero, zero_sub, sub_self,
    zero_tmul, sub_tmul, tmul_sub, neg_tmul]
  abel

/-- The coefficient of `E_{ij} ⊗ E_{kl} ⊗ E_{mn}` in a tensor of `𝔤𝔩₂ ⊗ 𝔤𝔩₂ ⊗ 𝔤𝔩₂`. -/
def coeff3 (i j k l m n : Fin 2) : gl2 ⊗[ℚ] (gl2 ⊗[ℚ] gl2) →ₗ[ℚ] ℚ :=
  LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map (Matrix.entryLinearMap ℚ ℚ i j)
    (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map (Matrix.entryLinearMap ℚ ℚ k l)
      (Matrix.entryLinearMap ℚ ℚ m n))

/-- The coefficient functional on pure tensors. -/
theorem coeff3_tmul (i j k l m n : Fin 2) (x y z : gl2) :
    coeff3 i j k l m n (x ⊗ₜ (y ⊗ₜ z)) = x i j * (y k l * z m n) := by
  simp [coeff3]

/-- A nonzero value on a nonabelian Lie algebra, which fixes the sign and the legs: in `φ` of the
Casimir element of `𝔤𝔩₂` the coefficient of `E₀₁ ⊗ E₁₀ ⊗ E₀₀` is `-1` (it is `+1` for
`[c₁₂, c₂₃]` or `[c₁₃, c₁₂]`, and `0` for `Σ ⁅aᵢ, bᵢ⁆ ⊗ c`).
Catalogue: qt-con-quasi-poisson-group-g. -/
theorem coeff3_cartanTrivector_cTr :
    coeff3 0 1 1 0 0 0 (LieAlgebra.cartanTrivector ℚ cTr) = -1 := by
  rw [cartanTrivector_cTr]
  simp [coeff3_tmul]

/-- Invariance of `c` cannot be dropped: `c = e ⊗ f + f ⊗ e` (`e = E₀₁`, `f = E₁₀`) is symmetric
but not invariant, and its `φ = h ⊗ f ⊗ e - h ⊗ e ⊗ f` is not antisymmetric in the first two legs:
exchanging them does not give `-φ`.
Catalogue: qt-con-quasi-poisson-group-g. -/
theorem swap_one_two_cartanTrivector_ne :
    TensorProduct.leftComm ℚ gl2 gl2 gl2
        (LieAlgebra.cartanTrivector ℚ (E 0 1 ⊗ₜ[ℚ] E 1 0 + E 1 0 ⊗ₜ[ℚ] E 0 1)) ≠
      -LieAlgebra.cartanTrivector ℚ (E 0 1 ⊗ₜ[ℚ] E 1 0 + E 1 0 ⊗ₜ[ℚ] E 0 1) := by
  intro h
  have h2 := congrArg (coeff3 0 0 0 1 1 0) h
  simp only [LieAlgebra.cartanTrivector, tmul_add, add_tmul, map_add, LinearMap.comp_apply,
    LinearEquiv.coe_coe, TensorProduct.tensorTensorTensorComm_tmul, LinearMap.rTensor_tmul,
    LieModuleHom.coe_toLinearMap, LieModule.toModuleHom_apply, lie_E] at h2
  simp [coeff3_tmul] at h2

end GL2

end CartanTrivectorSanity

namespace CartanTrivectorSanity

section ClassicalTwist

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- `[u₁₂, v₁₃]` as a linear map in `u ⊗ v`: `(a ⊗ b) ⊗ (e ⊗ f) ↦ ⁅a, e⁆ ⊗ b ⊗ f`. -/
def c12c13 (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] :
    (L ⊗[R] L) ⊗[R] (L ⊗[R] L) →ₗ[R] L ⊗[R] (L ⊗[R] L) :=
  (LieModule.toModuleHom R L L : L ⊗[R] L →ₗ[R] L).rTensor (L ⊗[R] L) ∘ₗ
    (TensorProduct.tensorTensorTensorComm R L L L L).toLinearMap

/-- `[u₁₂, v₁₃]` on pure tensors. -/
theorem c12c13_tmul (a b e f : L) :
    c12c13 R L ((a ⊗ₜ[R] b) ⊗ₜ[R] (e ⊗ₜ[R] f)) = ⁅a, e⁆ ⊗ₜ[R] (b ⊗ₜ[R] f) := by
  simp [c12c13]

/-- `[u₁₃, v₂₃]` as a linear map in `u ⊗ v`: `(a ⊗ b) ⊗ (e ⊗ f) ↦ a ⊗ e ⊗ ⁅b, f⁆`. -/
def c13c23 (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] :
    (L ⊗[R] L) ⊗[R] (L ⊗[R] L) →ₗ[R] L ⊗[R] (L ⊗[R] L) :=
  (TensorProduct.assoc R L L L).toLinearMap ∘ₗ
    (LieModule.toModuleHom R L L : L ⊗[R] L →ₗ[R] L).lTensor (L ⊗[R] L) ∘ₗ
      (TensorProduct.tensorTensorTensorComm R L L L L).toLinearMap

/-- `[u₁₃, v₂₃]` on pure tensors. -/
theorem c13c23_tmul (a b e f : L) :
    c13c23 R L ((a ⊗ₜ[R] b) ⊗ₜ[R] (e ⊗ₜ[R] f)) = a ⊗ₜ[R] (e ⊗ₜ[R] ⁅b, f⁆) := by
  simp [c13c23]

/-- The second leg of the first tensor bracketed with the second tensor,
`(a ⊗ b) ⊗ v ↦ a ⊗ ⁅b, v⁆`. -/
def legBracket₂ (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] :
    (L ⊗[R] L) ⊗[R] (L ⊗[R] L) →ₗ[R] L ⊗[R] (L ⊗[R] L) :=
  (LieModule.toModuleHom R L (L ⊗[R] L) : L ⊗[R] (L ⊗[R] L) →ₗ[R] L ⊗[R] L).lTensor L ∘ₗ
    (TensorProduct.assoc R L L (L ⊗[R] L)).toLinearMap

/-- `legBracket₂` kills `u ⊗ c` when `c` is invariant. -/
theorem legBracket₂_tmul_invariant (c : L ⊗[R] L) (hinv : ∀ x : L, ⁅x, c⁆ = 0) (u : L ⊗[R] L) :
    legBracket₂ R L (u ⊗ₜ[R] c) = 0 := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [legBracket₂, hinv]
  | add u v hu hv => rw [TensorProduct.add_tmul, map_add, hu, hv, add_zero]

/-- `[u₁₂, v₂₃] + [u₁₃, v₂₃]` brackets the second leg of `u` with `v`. -/
theorem c12c23_add_c13c23 : c12c23 R L + c13c23 R L = legBracket₂ R L := by
  refine TensorProduct.ext_fourfold' fun a b e f => ?_
  simp only [LinearMap.add_apply, c12c23_tmul, c13c23_tmul, legBracket₂, LinearMap.comp_apply,
    LinearEquiv.coe_coe, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul,
    LieModuleHom.coe_toLinearMap, LieModule.toModuleHom_apply,
    TensorProduct.LieModule.lie_tmul_right, TensorProduct.tmul_add]

/-- `[u₁₂, v₁₃] + [u₁₂, v₂₃]` is minus the bracket of the first leg of `v` with `u`. -/
theorem c12c13_add_c12c23 : c12c13 R L + c12c23 R L =
    -(legBracket R L ∘ₗ (TensorProduct.comm R (L ⊗[R] L) (L ⊗[R] L)).toLinearMap) := by
  refine TensorProduct.ext_fourfold' fun a b e f => ?_
  simp only [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, c12c23_tmul, c12c13_tmul, legBracket, TensorProduct.comm_tmul,
    TensorProduct.rightComm_tmul, LinearMap.rTensor_tmul, LieModuleHom.coe_toLinearMap,
    LieModule.toModuleHom_apply, TensorProduct.LieModule.lie_tmul_right, TensorProduct.add_tmul,
    map_add, TensorProduct.assoc_tmul]
  rw [← lie_skew e a, ← lie_skew e b, TensorProduct.neg_tmul, TensorProduct.neg_tmul,
    TensorProduct.tmul_neg, neg_add, neg_neg, neg_neg]

/-- `[u₁₂, v₁₃] - [v₁₃, u₃₂]` brackets the first leg of `u` with `v`, the second leg of `u`
placed in the middle. -/
theorem c12c13_sub_c13c23_flip : c12c13 R L -
      c13c23 R L ∘ₗ (TensorProduct.comm R (L ⊗[R] L) (L ⊗[R] L)).toLinearMap ∘ₗ
        (TensorProduct.comm R L L).toLinearMap.rTensor (L ⊗[R] L) =
    (TensorProduct.comm R L L).toLinearMap.lTensor L ∘ₗ legBracket R L := by
  refine TensorProduct.ext_fourfold' fun a b e f => ?_
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, c13c23_tmul,
    c12c13_tmul, legBracket, TensorProduct.comm_tmul, TensorProduct.rightComm_tmul,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LieModuleHom.coe_toLinearMap,
    LieModule.toModuleHom_apply, TensorProduct.LieModule.lie_tmul_right, TensorProduct.add_tmul,
    map_add, TensorProduct.assoc_tmul]
  rw [← lie_skew a f, TensorProduct.tmul_neg, TensorProduct.tmul_neg, sub_eq_add_neg]

/-- The classical Yang–Baxter expression of `r = t + c`, for `c` invariant and `t` negated by the
flip: the cross terms cancel and `c` contributes `φ = [c₁₂, c₁₃]`, so that
`CYB(t + c) = CYB(t) + φ`. -/
theorem classicalYangBaxter_add_cartanTrivector (t c : L ⊗[R] L) (hinv : ∀ x : L, ⁅x, c⁆ = 0)
    (hanti : TensorProduct.comm R L L t = -t) :
    LieAlgebra.classicalYangBaxter R (t + c) =
      LieAlgebra.classicalYangBaxter R t + LieAlgebra.cartanTrivector R c := by
  have h1 := fun u : L ⊗[R] L => LinearMap.congr_fun (c12c23_add_c13c23 (R := R) (L := L))
    (u ⊗ₜ[R] c)
  have h2 := LinearMap.congr_fun (c12c13_add_c12c23 (R := R) (L := L)) (c ⊗ₜ[R] t)
  have h3 := LinearMap.congr_fun (c12c13_sub_c13c23_flip (R := R) (L := L)) (t ⊗ₜ[R] c)
  simp only [LinearMap.add_apply, legBracket₂_tmul_invariant c hinv] at h1
  simp only [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.comm_tmul, legBracket_tmul_invariant c hinv, neg_zero] at h2
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.rTensor_tmul, TensorProduct.comm_tmul, legBracket_tmul_invariant c hinv, map_zero,
    hanti, TensorProduct.tmul_neg, map_neg, sub_neg_eq_add] at h3
  have h1t := h1 t
  have h1c := h1 c
  have hcyb : ∀ r : L ⊗[R] L, LieAlgebra.classicalYangBaxter R r =
      c12c13 R L (r ⊗ₜ[R] r) + c12c23 R L (r ⊗ₜ[R] r) + c13c23 R L (r ⊗ₜ[R] r) := fun _ => rfl
  have hφ : LieAlgebra.cartanTrivector R c = c12c13 R L (c ⊗ₜ[R] c) := rfl
  rw [hcyb, hcyb, hφ]
  simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add]
  linear_combination (norm := abel) h1t + h1c + h2 + h3

/-- The flip negates every tensor of `∧²`, the span of the `a ⊗ b - b ⊗ a`. -/
theorem comm_eq_neg_of_mem_span {M : Type*} [AddCommGroup M] [Module R M] {t : M ⊗[R] M}
    (ht : t ∈ Submodule.span R {s : M ⊗[R] M | ∃ a b : M, s = a ⊗ₜ b - b ⊗ₜ a}) :
    TensorProduct.comm R M M t = -t := by
  induction ht using Submodule.span_induction with
  | mem s hs => obtain ⟨a, b, rfl⟩ := hs; simp
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, neg_add]
  | smul a x _ hx => rw [map_smul, hx, smul_neg]

/-- The equivalence of the source: for a nondegenerate invariant symmetric `c` and `t ∈ ∧²`, the
tensor `t` is a classical twist if and only if `r = t + c` solves the classical Yang–Baxter
equation `[r₁₂, r₁₃] + [r₁₂, r₂₃] + [r₁₃, r₂₃] = 0`. This fixes the sign and the normalisation of
the twist equation `½[t, t] = -φ`. -/
theorem isClassicalTwist_iff_isClassicalYangBaxter {c t : L ⊗[R] L}
    (hc : LieAlgebra.IsInvariantPairing R c)
    (ht : t ∈ Submodule.span R {s : L ⊗[R] L | ∃ a b : L, s = a ⊗ₜ b - b ⊗ₜ a}) :
    LieAlgebra.IsClassicalTwist R c t ↔ LieAlgebra.IsClassicalYangBaxter R (t + c) := by
  rw [LieAlgebra.IsClassicalYangBaxter,
    classicalYangBaxter_add_cartanTrivector t c hc.2.1 (comm_eq_neg_of_mem_span ht)]
  exact ⟨fun h => by rw [h.2.2, neg_add_cancel], fun h => ⟨hc, ht, eq_neg_of_add_eq_zero_left h⟩⟩

/-- The twist equation is quadratic in `t`: `-t` is a classical twist exactly when `t` is. -/
theorem isClassicalTwist_neg_iff {c t : L ⊗[R] L} :
    LieAlgebra.IsClassicalTwist R c (-t) ↔ LieAlgebra.IsClassicalTwist R c t := by
  have h : LieAlgebra.classicalYangBaxter R (-t) = LieAlgebra.classicalYangBaxter R t := by
    simp only [LieAlgebra.classicalYangBaxter, neg_tmul, tmul_neg, neg_neg]
  simp only [LieAlgebra.IsClassicalTwist, h, Submodule.neg_mem_iff]

end ClassicalTwist

section GL2Twist

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Half the Casimir element of the trace form of `𝔤𝔩₂`, `c = ½ Σ_{ij} E_{ij} ⊗ E_{ji}`, is a
nondegenerate invariant symmetric element: the symmetric part of the standard `r`-matrix. -/
theorem isInvariantPairing_half_cTr : LieAlgebra.IsInvariantPairing ℚ ((1 / 2 : ℚ) • cTr) := by
  refine ⟨by rw [map_smul, comm_cTr], fun x => by rw [lie_smul, lie_cTr, smul_zero], ?_⟩
  have h : (fun ξ : Module.Dual ℚ gl2 =>
      TensorProduct.lid ℚ gl2 (ξ.rTensor gl2 ((1 / 2 : ℚ) • cTr))) =
      (fun x : gl2 => (1 / 2 : ℚ) • x) ∘ fun ξ : Module.Dual ℚ gl2 =>
        TensorProduct.lid ℚ gl2 (ξ.rTensor gl2 cTr) := by
    funext ξ
    simp only [Function.comp_apply, map_smul]
  rw [h]
  exact (MulAction.bijective₀ (by norm_num : (1 / 2 : ℚ) ≠ 0)).comp isInvariantPairing_cTr.2.2

/-- The example of the source at `𝔤𝔩₂`: for `c = ½ Σ_{ij} E_{ij} ⊗ E_{ji}` the antisymmetric tensor
`t = ½ (E₁₀ ⊗ E₀₁ - E₀₁ ⊗ E₁₀)` is a classical twist. Its `r`-matrix is
`t + c = ½ (E₀₀ ⊗ E₀₀ + E₁₁ ⊗ E₁₁) + E₁₀ ⊗ E₀₁`, the standard one. -/
theorem isClassicalTwist_gl2 : LieAlgebra.IsClassicalTwist ℚ ((1 / 2 : ℚ) • cTr)
    ((1 / 2 : ℚ) • (E 1 0 ⊗ₜ[ℚ] E 0 1 - E 0 1 ⊗ₜ[ℚ] E 1 0)) :=
  ⟨isInvariantPairing_half_cTr, Submodule.smul_mem _ _ (Submodule.subset_span ⟨E 1 0, E 0 1, rfl⟩),
    LieAlgebra.GL2.classicalYangBaxter_twist⟩

/-- The standard `r`-matrix of `𝔤𝔩₂`, `r = ½ (E₀₀ ⊗ E₀₀ + E₁₁ ⊗ E₁₁) + E₁₀ ⊗ E₀₁`, solves the
classical Yang–Baxter equation: this is `isClassicalTwist_gl2` read through
`isClassicalTwist_iff_isClassicalYangBaxter`. -/
theorem isClassicalYangBaxter_gl2 : LieAlgebra.IsClassicalYangBaxter ℚ
    ((1 / 2 : ℚ) • (E 0 0 ⊗ₜ[ℚ] E 0 0 + E 1 1 ⊗ₜ[ℚ] E 1 1) + E 1 0 ⊗ₜ[ℚ] E 0 1) := by
  have h := (isClassicalTwist_iff_isClassicalYangBaxter isInvariantPairing_half_cTr
    isClassicalTwist_gl2.2.1).mp isClassicalTwist_gl2
  have e : (1 / 2 : ℚ) • (E 1 0 ⊗ₜ[ℚ] E 0 1 - E 0 1 ⊗ₜ[ℚ] E 1 0) + (1 / 2 : ℚ) • cTr =
      (1 / 2 : ℚ) • (E 0 0 ⊗ₜ[ℚ] E 0 0 + E 1 1 ⊗ₜ[ℚ] E 1 1) + E 1 0 ⊗ₜ[ℚ] E 0 1 := by
    rw [cTr]
    module
  rwa [e] at h

/-- Non-instance: on the nonabelian `𝔤𝔩₂` the trivector `φ` is not zero, and `t = 0` is not a
classical twist (`c` alone does not solve the classical Yang–Baxter equation). -/
theorem not_isClassicalTwist_gl2_zero :
    ¬ LieAlgebra.IsClassicalTwist ℚ ((1 / 2 : ℚ) • cTr) 0 := by
  rintro ⟨-, -, h⟩
  have h0 : LieAlgebra.classicalYangBaxter ℚ (0 : gl2 ⊗[ℚ] gl2) = 0 := by
    simp [LieAlgebra.classicalYangBaxter]
  rw [h0, zero_eq_neg] at h
  exact LieAlgebra.GL2.bracketOneTwoOneThree_casimir_ne_zero h

/-- Non-instance, the normalisation: `2t = E₁₀ ⊗ E₀₁ - E₀₁ ⊗ E₁₀` is antisymmetric but is not a
classical twist for `c = ½ Σ_{ij} E_{ij} ⊗ E_{ji}`, since the equation is quadratic in `t`. -/
theorem not_isClassicalTwist_gl2_two_smul :
    ¬ LieAlgebra.IsClassicalTwist ℚ ((1 / 2 : ℚ) • cTr) (E 1 0 ⊗ₜ[ℚ] E 0 1 - E 0 1 ⊗ₜ[ℚ] E 1 0) := by
  rintro ⟨-, -, h⟩
  have e : E 1 0 ⊗ₜ[ℚ] E 0 1 - E 0 1 ⊗ₜ[ℚ] E 1 0 = (2 : ℚ) • LieAlgebra.GL2.twist := by
    rw [LieAlgebra.GL2.twist, smul_smul]
    norm_num
  have h4 : LieAlgebra.classicalYangBaxter ℚ ((2 : ℚ) • LieAlgebra.GL2.twist) =
      (4 : ℚ) • LieAlgebra.classicalYangBaxter ℚ LieAlgebra.GL2.twist := by
    rw [LieAlgebra.GL2.classicalYangBaxter_eq, LieAlgebra.GL2.classicalYangBaxter_eq,
      TensorProduct.smul_tmul_smul, map_smul]
    norm_num
  rw [e, h4, LieAlgebra.GL2.classicalYangBaxter_twist] at h
  refine LieAlgebra.GL2.bracketOneTwoOneThree_casimir_ne_zero ?_
  have h' : (3 : ℚ) • LieAlgebra.GL2.bracketOneTwoOneThree
      (LieAlgebra.GL2.casimir ⊗ₜ[ℚ] LieAlgebra.GL2.casimir) = 0 := by
    have h'' : LieAlgebra.cartanTrivector ℚ ((1 / 2 : ℚ) • cTr) =
      LieAlgebra.GL2.bracketOneTwoOneThree
        (LieAlgebra.GL2.casimir ⊗ₜ[ℚ] LieAlgebra.GL2.casimir) := rfl
    rw [h''] at h
    linear_combination (norm := module) -h
  exact (smul_eq_zero_iff_right (by norm_num)).mp h'

end GL2Twist

section AbelianTwist

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- Non-instance, the clause `t ∈ ∧²`: on the abelian `ℚ` with `c = 1 ⊗ 1` both sides of the twist
equation vanish for every `t`, but the symmetric tensor `t = 1 ⊗ 1` is not in `∧²` and is not a
classical twist. -/
theorem not_isClassicalTwist_one_tmul_one :
    ¬ LieAlgebra.IsClassicalTwist ℚ ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) := by
  rintro ⟨-, h, -⟩
  have h2 := congrArg (TensorProduct.lid ℚ ℚ) (comm_eq_neg_of_mem_span h)
  simp only [TensorProduct.comm_tmul, map_neg, TensorProduct.lid_tmul, smul_eq_mul, mul_one] at h2
  norm_num at h2

end AbelianTwist

end CartanTrivectorSanity

section Heisenberg

open HeisenbergGroup

/-- On the Heisenberg group, a group that is not commutative, the right-invariant field of `∂_x`
sends the corner coordinate `z` to `y`. -/
theorem rightInvariantField_heisenberg_X_two :
    rightInvariantField (grp ℚ) (tangent ℚ 0) (X ℚ 2) = X ℚ 1 := by
  show rightField (derivAt ℚ 0) (X ℚ 2) = X ℚ 1
  rw [rightField_derivAt_X_two]
  simp

/-- On the Heisenberg group the left-invariant field of `∂_x` kills the corner coordinate `z`,
which its right-invariant field sends to `y`: the two fields of one tangent vector differ. -/
theorem leftInvariantField_heisenberg_X_two :
    leftInvariantField (grp ℚ) (tangent ℚ 0) (X ℚ 2) = 0 := by
  show leftField (derivAt ℚ 0) (X ℚ 2) = 0
  rw [leftField_derivAt_X_two]
  simp

/-- Non-instance on a group that is not commutative: in the Heisenberg group `Ad(g) ∂_x` is
`∂_x` plus a multiple of the central `∂_z`, so `∂_x ⊗ ∂_z` is not `Ad`-invariant. -/
theorem not_isAdInvariant_heisenberg :
    ¬ IsAdInvariant (grp ℚ) (tangent ℚ 0 ⊗ₜ[ℚ] tangent ℚ 2) := by
  intro h
  have h2 := h (X ℚ 2) (X ℚ 2)
  simp only [TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.flip_apply,
    LinearMap.mul_apply'] at h2
  rw [rightInvariantField_heisenberg_X_two, leftInvariantField_heisenberg_X_two, zero_mul] at h2
  have h3 : rightInvariantField (grp ℚ) (tangent ℚ 2) (X ℚ 2) = 1 := by
    show rightField (derivAt ℚ 2) (X ℚ 2) = 1
    rw [rightField_derivAt_X_two]
    simp
  rw [h3, mul_one] at h2
  exact MvPolynomial.X_ne_zero (1 : Fin 3) h2

/-- Instance on a group that is not commutative: the direction `∂_z` of the centre of the
Heisenberg group is fixed by `Ad`, so `∂_z ⊗ ∂_z` is `Ad`-invariant. -/
theorem isAdInvariant_heisenberg_center :
    IsAdInvariant (grp ℚ) (tangent ℚ 2 ⊗ₜ[ℚ] tangent ℚ 2) := by
  intro f h
  have hz : ∀ g, rightInvariantField (grp ℚ) (tangent ℚ 2) g =
      leftInvariantField (grp ℚ) (tangent ℚ 2) g :=
    fun g => LinearMap.congr_fun (rightField_derivAt_two ℚ) g
  simp only [TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.flip_apply,
    LinearMap.mul_apply', hz]

/-- On the Heisenberg group the right-invariant field of `∂_y` kills the corner coordinate `z`:
left translation by `(0, t, 0)` does not move `z`. -/
theorem rightInvariantField_heisenberg_tangent_one_X_two :
    rightInvariantField (grp ℚ) (tangent ℚ 1) (X ℚ 2) = 0 := by
  show rightField (derivAt ℚ 1) (X ℚ 2) = 0
  rw [rightField_derivAt_X_two]
  simp

/-- On the Heisenberg group the left-invariant field of `∂_y` sends the corner coordinate `z` to
`x`: right translation by `(0, t, 0)` moves `z` to `z + t x`, by the law
`(x, y, z) (x', y', z') = (x + x', y + y', z + z' + x y')`. -/
theorem leftInvariantField_heisenberg_tangent_one_X_two :
    leftInvariantField (grp ℚ) (tangent ℚ 1) (X ℚ 2) = X ℚ 0 := by
  show leftField (derivAt ℚ 1) (X ℚ 2) = X ℚ 0
  rw [leftField_derivAt_X_two]
  simp

/-- On the Heisenberg group the two invariant fields of `∂_x` differ by `y ∂_z`, the field of the
central direction with the coordinate `y` as coefficient: `Ad(g) ∂_x = ∂_x + y(g) ∂_z`. -/
theorem rightInvariantField_heisenberg_tangent_zero (f : FunctionAlgebra ℚ (grp ℚ)) :
    rightInvariantField (grp ℚ) (tangent ℚ 0) f =
      leftInvariantField (grp ℚ) (tangent ℚ 0) f +
        id (α := FunctionAlgebra ℚ (grp ℚ)) (X ℚ 1) * rightInvariantField (grp ℚ) (tangent ℚ 2) f := by
  have key : rightField (derivAt ℚ 0) =
      leftField (derivAt ℚ 0) + LinearMap.mulLeft ℚ (X ℚ 1) ∘ₗ rightField (derivAt ℚ 2) := by
    refine linearMap_ext_of_leibniz ℚ (rightField_mul (derivAt_mul ℚ 0)) (fun a b => ?_)
      fun i => ?_
    · simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
        leftField_mul (derivAt_mul ℚ 0), rightField_mul (derivAt_mul ℚ 2)]
      ring
    · have h0 : rightField (derivAt ℚ 0) (X ℚ 0) = (leftField (derivAt ℚ 0) +
          LinearMap.mulLeft ℚ (X ℚ 1) ∘ₗ rightField (derivAt ℚ 2)) (X ℚ 0) := by
        simp [rightField_derivAt_X_zero, leftField_derivAt_X_zero]
      have h1 : rightField (derivAt ℚ 0) (X ℚ 1) = (leftField (derivAt ℚ 0) +
          LinearMap.mulLeft ℚ (X ℚ 1) ∘ₗ rightField (derivAt ℚ 2)) (X ℚ 1) := by
        simp [rightField_derivAt_X_one, leftField_derivAt_X_one]
      have h2 : rightField (derivAt ℚ 0) (X ℚ 2) = (leftField (derivAt ℚ 0) +
          LinearMap.mulLeft ℚ (X ℚ 1) ∘ₗ rightField (derivAt ℚ 2)) (X ℚ 2) := by
        simp [rightField_derivAt_X_two, leftField_derivAt_X_two]
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
  exact LinearMap.congr_fun key f

/-- Non-instance that is antisymmetric: on the Heisenberg group `∂_x ⊗ ∂_y - ∂_y ⊗ ∂_x` is not
`Ad`-invariant, since `Ad(g)` adds multiples of the central `∂_z` to `∂_x` and to `∂_y`. On the
pair `(z, y)` its right-invariant bivector field takes the value `y` and its left-invariant one
the value `0`. -/
theorem not_isAdInvariant_heisenberg_wedge :
    ¬ IsAdInvariant (grp ℚ)
      (tangent ℚ 0 ⊗ₜ[ℚ] tangent ℚ 1 - tangent ℚ 1 ⊗ₜ[ℚ] tangent ℚ 0) := by
  intro h
  have h2 := h (X ℚ 2) (X ℚ 1)
  have r01 : rightInvariantField (grp ℚ) (tangent ℚ 0) (X ℚ 1) = 0 := by
    show rightField (derivAt ℚ 0) (X ℚ 1) = 0
    rw [rightField_derivAt_X_one]
    simp
  have r11 : rightInvariantField (grp ℚ) (tangent ℚ 1) (X ℚ 1) = 1 := by
    show rightField (derivAt ℚ 1) (X ℚ 1) = 1
    rw [rightField_derivAt_X_one]
    simp
  have l01 : leftInvariantField (grp ℚ) (tangent ℚ 0) (X ℚ 1) = 0 := by
    show leftField (derivAt ℚ 0) (X ℚ 1) = 0
    rw [leftField_derivAt_X_one]
    simp
  have l02 : leftInvariantField (grp ℚ) (tangent ℚ 0) (X ℚ 2) = 0 := by
    show leftField (derivAt ℚ 0) (X ℚ 2) = 0
    rw [leftField_derivAt_X_two]
    simp
  have r02 : rightInvariantField (grp ℚ) (tangent ℚ 0) (X ℚ 2) = X ℚ 1 := by
    show rightField (derivAt ℚ 0) (X ℚ 2) = X ℚ 1
    rw [rightField_derivAt_X_two]
    simp
  simp only [map_sub, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.flip_apply,
    LinearMap.mul_apply', r01, r11, l01, l02, r02,
    rightInvariantField_heisenberg_tangent_one_X_two, mul_one, mul_zero, zero_mul, sub_zero]
    at h2
  exact MvPolynomial.X_ne_zero (1 : Fin 3) h2

/-- Instance that is antisymmetric and whose two terms are not invariant: on the Heisenberg group
`∂_x ⊗ ∂_z - ∂_z ⊗ ∂_x` is `Ad`-invariant, because `Ad(g) ∂_x - ∂_x` is a multiple of the central
`∂_z` and `∂_z ⊗ ∂_z - ∂_z ⊗ ∂_z = 0`. -/
theorem isAdInvariant_heisenberg_wedge_center :
    IsAdInvariant (grp ℚ)
      (tangent ℚ 0 ⊗ₜ[ℚ] tangent ℚ 2 - tangent ℚ 2 ⊗ₜ[ℚ] tangent ℚ 0) := by
  intro f h
  have hz : ∀ g, leftInvariantField (grp ℚ) (tangent ℚ 2) g =
      rightInvariantField (grp ℚ) (tangent ℚ 2) g :=
    fun g => (LinearMap.congr_fun (rightField_derivAt_two ℚ) g).symm
  simp only [map_sub, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.flip_apply,
    LinearMap.mul_apply', hz, rightInvariantField_heisenberg_tangent_zero]
  ring

/-- A value of `π_{STS,φ}` for a symmetric `c` on a noncommutative group, which fixes the two
fields and their order: on the Heisenberg group and for `c = ∂_x ⊗ ∂_y + ∂_y ⊗ ∂_x` the bracket of
`z` and `x` is `∂_x^R z · ∂_y^L x - ∂_x^R x · ∂_y^L z + ∂_y^R z · ∂_x^L x - ∂_y^R x · ∂_x^L z`,
that is `-x`; the opposite order of the two fields gives `x`. -/
theorem stsBracket_heisenberg :
    stsBracket (grp ℚ) (tangent ℚ 0 ⊗ₜ[ℚ] tangent ℚ 1 + tangent ℚ 1 ⊗ₜ[ℚ] tangent ℚ 0)
      (X ℚ 2) (X ℚ 0) = -X ℚ 0 := by
  have h1 : leftInvariantField (grp ℚ) (tangent ℚ 1) (X ℚ 2) = X ℚ 0 := by
    show leftField (derivAt ℚ 1) (X ℚ 2) = X ℚ 0
    rw [leftField_derivAt_X_two]
    simp
  have h2 : rightInvariantField (grp ℚ) (tangent ℚ 0) (X ℚ 0) = 1 := by
    show rightField (derivAt ℚ 0) (X ℚ 0) = 1
    rw [rightField_derivAt_X_zero]
    simp
  have h3 : leftInvariantField (grp ℚ) (tangent ℚ 1) (X ℚ 0) = 0 := by
    show leftField (derivAt ℚ 1) (X ℚ 0) = 0
    rw [leftField_derivAt_X_zero]
    simp
  have h4 : rightInvariantField (grp ℚ) (tangent ℚ 1) (X ℚ 0) = 0 := by
    show rightField (derivAt ℚ 1) (X ℚ 0) = 0
    rw [rightField_derivAt_X_zero]
    simp
  have h5 : rightInvariantField (grp ℚ) (tangent ℚ 1) (X ℚ 2) = 0 := by
    show rightField (derivAt ℚ 1) (X ℚ 2) = 0
    rw [rightField_derivAt_X_two]
    simp
  simp only [stsBracket, map_add, LinearMap.add_apply, wedgeBracket, TensorProduct.lift.tmul,
    LinearMap.mk₂_apply, LinearMap.sub_apply, LinearMap.compl₁₂_apply, LinearMap.flip_apply,
    LinearMap.mul_apply', h1, h2, h3, h4, h5, mul_zero, zero_mul, one_mul, sub_zero, zero_sub,
    add_zero]

end Heisenberg

namespace HopfAlgebra.ConjugationSanity

open WithConv

section ConjugationAction

universe u

variable {R : Type u} [CommRing R] {H : Type u} [CommRing H] [HopfAlgebra R H]

/-- Conjugation as a formula on points: `conjCoaction` is the algebra map `i₁ i₂ i₁⁻¹` in the group
of points of `G` with values in `O(G) ⊗ O(G)`, with `i₁`, `i₂` the two tautological points.
Catalogue: qt-con-quasi-poisson-g-variety-g-sts. -/
theorem conjCoaction_eq_conv_points :
    (conjCoaction : H →ₗ[R] H ⊗[R] H) =
      (toConv (Algebra.TensorProduct.includeLeft : H →ₐ[R] H ⊗[R] H) *
        toConv (Algebra.TensorProduct.includeRight : H →ₐ[R] H ⊗[R] H) *
        toConv ((Algebra.TensorProduct.includeLeft : H →ₐ[R] H ⊗[R] H).comp
          (antipodeAlgHom R H))).ofConv.toLinearMap := by
  have key : ∀ t : (H ⊗[R] H) ⊗[R] H,
      (TensorProduct.map (LinearMap.mul' R H ∘ₗ (antipode R).lTensor H) LinearMap.id)
        ((TensorProduct.rightComm R H H H) t) =
      Algebra.TensorProduct.lmul' R (Algebra.TensorProduct.map
        ((Algebra.TensorProduct.lmul' R).comp (Algebra.TensorProduct.map
          (Algebra.TensorProduct.includeLeft : H →ₐ[R] H ⊗[R] H)
          (Algebra.TensorProduct.includeRight : H →ₐ[R] H ⊗[R] H)))
        ((Algebra.TensorProduct.includeLeft : H →ₐ[R] H ⊗[R] H).comp
          (antipodeAlgHom R H)) t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul ab c =>
      induction ab using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.zero_tmul, map_zero]
      | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
      | tmul a b => simp [Algebra.TensorProduct.tmul_mul_tmul]
  ext f
  simp only [conjCoaction, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, key,
    AlgHom.convMul_def, WithConv.ofConv_toConv, AlgHom.toLinearMap_apply,
    AlgHom.coe_comp, Bialgebra.comulAlgHom_apply]
  congr 1
  induction Coalgebra.comul (R := R) f using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b =>
    simp only [LinearMap.rTensor_tmul, Algebra.TensorProduct.map_tmul, AlgHom.coe_comp,
      Function.comp_apply, Bialgebra.comulAlgHom_apply]

/-- The point of the antipode is the inverse in the monoid of points. -/
theorem toConv_comp_antipode {B : Type u} [CommRing B] [Algebra R B] (x : H →ₐ[R] B) :
    toConv (x.comp (antipodeAlgHom R H)) * toConv x = 1 ∧
      toConv x * toConv (x.comp (antipodeAlgHom R H)) = 1 := by
  have h1 : x.comp (1 : WithConv (H →ₐ[R] H)).ofConv = (1 : WithConv (H →ₐ[R] B)).ofConv := by
    ext f
    simp [AlgHom.convOne_apply]
  constructor <;> apply WithConv.ofConv_injective
  · have h := AlgHom.comp_convMul_distrib x (toConv (antipodeAlgHom R H))
      (toConv (AlgHom.id R H))
    rw [AlgHom.antipode_id_cancel, h1] at h
    simpa using h.symm
  · have h := AlgHom.comp_convMul_distrib x (toConv (AlgHom.id R H))
      (toConv (antipodeAlgHom R H))
    rw [show toConv (AlgHom.id R H) * toConv (antipodeAlgHom R H) = 1 from
      mul_inv_cancel (toConv (AlgHom.id R H)), h1] at h
    simpa using h.symm

/-- The conjugation action as an algebra map. -/
def conjPoint : H →ₐ[R] H ⊗[R] H :=
  (toConv (Algebra.TensorProduct.includeLeft : H →ₐ[R] H ⊗[R] H) *
    toConv (Algebra.TensorProduct.includeRight : H →ₐ[R] H ⊗[R] H) *
    toConv ((Algebra.TensorProduct.includeLeft : H →ₐ[R] H ⊗[R] H).comp
      (antipodeAlgHom R H))).ofConv

theorem conjPoint_toLinearMap :
    (conjPoint : H →ₐ[R] H ⊗[R] H).toLinearMap = conjCoaction :=
  conjCoaction_eq_conv_points.symm

/-- A point of `G × G` sends conjugation to `a b a⁻¹`. -/
theorem comp_conjPoint {B : Type u} [CommRing B] [Algebra R B] (φ : H ⊗[R] H →ₐ[R] B) :
    φ.comp conjPoint = (toConv (φ.comp Algebra.TensorProduct.includeLeft) *
        toConv (φ.comp Algebra.TensorProduct.includeRight) *
        toConv ((φ.comp Algebra.TensorProduct.includeLeft).comp (antipodeAlgHom R H))).ofConv := by
  rw [conjPoint, AlgHom.comp_convMul_distrib, ofConv_toConv, AlgHom.comp_convMul_distrib,
    ofConv_toConv, ofConv_toConv, AlgHom.comp_assoc]

/-- `a b c (a b)⁻¹ = a (b c b⁻¹) a⁻¹` in a monoid. -/
theorem mul_conj_mul {M : Type*} [Monoid M] (a b c a' b' ab' : M) (ha : a * a' = 1)
    (hb : b * b' = 1) (hab : ab' * (a * b) = 1) : a * b * c * ab' = a * (b * c * b') * a' := by
  calc a * b * c * ab' = a * b * c * (ab' * (a * (b * b') * a')) := by
        rw [hb, mul_one, ha, mul_one]
    _ = a * b * c * ((ab' * (a * b)) * b' * a') := by simp only [mul_assoc]
    _ = a * (b * c * b') * a' := by rw [hab, one_mul]; simp only [mul_assoc]

/-- Conjugation is an action: `(Δ ⊗ id) ∘ ρ = (id ⊗ ρ) ∘ ρ`, the law `(g g')·h = g·(g'·h)`.
Catalogue: qt-con-quasi-poisson-g-variety-g-sts. -/
theorem conjCoaction_coassoc :
    (TensorProduct.assoc R H H H).toLinearMap ∘ₗ
        (Coalgebra.comul (R := R) (A := H)).rTensor H ∘ₗ conjCoaction =
      (conjCoaction : H →ₗ[R] H ⊗[R] H).lTensor H ∘ₗ conjCoaction := by
  let φL : H ⊗[R] H →ₐ[R] H ⊗[R] (H ⊗[R] H) :=
    (Algebra.TensorProduct.assoc R R R H H H).toAlgHom.comp
      (Algebra.TensorProduct.map (Bialgebra.comulAlgHom R H) (AlgHom.id R H))
  let φR : H ⊗[R] H →ₐ[R] H ⊗[R] (H ⊗[R] H) :=
    Algebra.TensorProduct.map (AlgHom.id R H) conjPoint
  let j₁ : H →ₐ[R] H ⊗[R] (H ⊗[R] H) := Algebra.TensorProduct.includeLeft
  let j₂ : H →ₐ[R] H ⊗[R] (H ⊗[R] H) :=
    Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeLeft
  let j₃ : H →ₐ[R] H ⊗[R] (H ⊗[R] H) :=
    Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeRight
  have hL : (TensorProduct.assoc R H H H).toLinearMap ∘ₗ
      (Coalgebra.comul (R := R) (A := H)).rTensor H = φL.toLinearMap :=
    TensorProduct.ext' fun _ _ => rfl
  have hR : (conjCoaction : H →ₗ[R] H ⊗[R] H).lTensor H = φR.toLinearMap := by
    rw [← conjPoint_toLinearMap]
    exact TensorProduct.ext' fun _ _ => rfl
  have hL₁ : toConv (φL.comp Algebra.TensorProduct.includeLeft) = toConv j₁ * toConv j₂ := by
    have key : ∀ t : H ⊗[R] H, Algebra.TensorProduct.assoc R R R H H H (t ⊗ₜ (1 : H)) =
        Algebra.TensorProduct.lmul' R (Algebra.TensorProduct.map j₁ j₂ t) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.zero_tmul, map_zero]
      | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
      | tmul a b => simp [j₁, j₂, Algebra.TensorProduct.tmul_mul_tmul]
    apply WithConv.ofConv_injective
    ext f
    exact key (Coalgebra.comul f)
  have hL₂ : φL.comp Algebra.TensorProduct.includeRight = j₃ := by
    ext f
    simp [φL, j₃, Algebra.TensorProduct.one_def]
  have hR₁ : φR.comp Algebra.TensorProduct.includeLeft = j₁ := by
    ext f
    simp [φR, j₁]
  have hR₂ : φR.comp Algebra.TensorProduct.includeRight =
      Algebra.TensorProduct.includeRight.comp conjPoint := by
    ext f
    simp [φR]
  have hR₂' : toConv (φR.comp Algebra.TensorProduct.includeRight) =
      toConv j₂ * toConv j₃ * toConv (j₂.comp (antipodeAlgHom R H)) := by
    rw [hR₂]
    exact congrArg toConv (comp_conjPoint _)
  have e : φL.comp conjPoint = φR.comp conjPoint := by
    rw [comp_conjPoint, comp_conjPoint, hL₁, hL₂, hR₂', hR₁]
    congr 1
    refine mul_conj_mul (M := WithConv (H →ₐ[R] H ⊗[R] (H ⊗[R] H))) _ _ _ _ _ _
      (toConv_comp_antipode j₁).2 (toConv_comp_antipode j₂).2 ?_
    rw [← hL₁]
    exact (toConv_comp_antipode _).1
  rw [hR, ← LinearMap.comp_assoc, hL, ← conjPoint_toLinearMap, ← AlgHom.comp_toLinearMap,
    ← AlgHom.comp_toLinearMap, e]

/-- The unit acts trivially: `(ε ⊗ id) ∘ ρ = id`.
Catalogue: qt-con-quasi-poisson-g-variety-g-sts. -/
theorem conjCoaction_counit :
    (TensorProduct.lid R H).toLinearMap ∘ₗ (Coalgebra.counit (R := R) (A := H)).rTensor H ∘ₗ
      conjCoaction = LinearMap.id := by
  let φ : H ⊗[R] H →ₐ[R] H := Algebra.TensorProduct.lift
    ((Algebra.ofId R H).comp (Bialgebra.counitAlgHom R H)) (AlgHom.id R H)
    (fun _ _ => .all _ _)
  have h1 : toConv (φ.comp Algebra.TensorProduct.includeLeft) = 1 := by
    apply WithConv.ofConv_injective
    ext x
    simp [φ, AlgHom.convOne_apply]
  have h2 : φ.comp Algebra.TensorProduct.includeRight = AlgHom.id R H := by
    ext x
    simp [φ]
  have h3 : toConv ((φ.comp Algebra.TensorProduct.includeLeft).comp (antipodeAlgHom R H)) = 1 := by
    have h := (toConv_comp_antipode (φ.comp Algebra.TensorProduct.includeLeft)).2
    rwa [h1, one_mul] at h
  have hφ : φ.comp (conjPoint : H →ₐ[R] H ⊗[R] H) = AlgHom.id R H := by
    rw [comp_conjPoint, h1, h2, h3]
    simp
  have hl : (TensorProduct.lid R H).toLinearMap ∘ₗ
      (Coalgebra.counit (R := R) (A := H)).rTensor H = φ.toLinearMap :=
    TensorProduct.ext' fun a b => by simp [φ, Algebra.smul_def]
  rw [← LinearMap.comp_assoc, hl, ← conjPoint_toLinearMap, ← AlgHom.comp_toLinearMap, hφ]
  rfl

/-- So `G` with the conjugation action is a `G`-variety.
Catalogue: qt-con-quasi-poisson-g-variety-g-sts. -/
theorem exists_gVariety_conjugation (G : CategoryTheory.Grp (CommAlgCat.{u} R)ᵒᵖ) :
    ∃ X : GVariety G (FunctionAlgebra R G), X.coaction.toLinearMap = conjCoaction := by
  refine ⟨⟨conjPoint, ?_, ?_⟩, conjPoint_toLinearMap⟩
  · rw [conjPoint_toLinearMap, ← conjCoaction_coassoc, ← LinearMap.comp_assoc,
      ← LinearMap.comp_assoc]
    ext f
    simp
  · rw [conjPoint_toLinearMap]
    exact conjCoaction_counit

end ConjugationAction

section HeisenbergConjugation

open HeisenbergGroup

/-- On the noncommutative Heisenberg group `g h g⁻¹` has the corner entry `z' + x y' - y x'`, so
conjugation moves `z`.
Catalogue: qt-con-quasi-poisson-g-variety-g-sts. -/
theorem conjCoaction_heisenberg :
    conjCoaction (R := ℚ) (H := CoordRing ℚ) (X ℚ 2) =
      1 ⊗ₜ[ℚ] X ℚ 2 + X ℚ 0 ⊗ₜ[ℚ] X ℚ 1 - X ℚ 1 ⊗ₜ[ℚ] X ℚ 0 := by
  have h1 : Coalgebra.comul (R := ℚ) (1 : CoordRing ℚ) = 1 ⊗ₜ[ℚ] 1 := Bialgebra.comul_one
  simp only [conjCoaction, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    comul_X_two, map_add, LinearMap.rTensor_tmul, h1, comul_X_zero, TensorProduct.add_tmul,
    TensorProduct.rightComm_tmul, TensorProduct.map_tmul, LinearMap.lTensor_tmul,
    LinearMap.mul'_apply, LinearMap.id_apply, antipode_X_one, antipode_X_two, antipode_one,
    mul_one, one_mul, mul_neg, TensorProduct.neg_tmul]
  abel

end HeisenbergConjugation

end HopfAlgebra.ConjugationSanity

/-! ### Invariance and the Jacobi identity of the bracket on the group -/

namespace HopfAlgebra.StsSanity

open QuasiPoissonSanity CartanTrivectorSanity

universe u

variable {R : Type u} [CommRing R] {G : CategoryTheory.Grp (CommAlgCat.{u} R)ᵒᵖ}

/-- An endomorphism commuting with `Δ` on the first factor is fixed by its counit. -/
theorem eq_of_comul_rTensor (P : FunctionAlgebra R G →ₗ[R] FunctionAlgebra R G)
    (h : ∀ f, Coalgebra.comul (R := R) (P f) = P.rTensor _ (Coalgebra.comul f))
    (f : FunctionAlgebra R G) :
    P f = TensorProduct.lid R _ ((Coalgebra.counit ∘ₗ P).rTensor _ (Coalgebra.comul
        (R := R) f)) := by
  rw [LinearMap.rTensor_comp, LinearMap.comp_apply, ← h, Coalgebra.rTensor_counit_comul,
    TensorProduct.lid_tmul, one_smul]

/-- An endomorphism commuting with `Δ` on the second factor is fixed by its counit. -/
theorem eq_of_comul_lTensor (P : FunctionAlgebra R G →ₗ[R] FunctionAlgebra R G)
    (h : ∀ f, Coalgebra.comul (R := R) (P f) = P.lTensor _ (Coalgebra.comul f))
    (f : FunctionAlgebra R G) :
    P f = TensorProduct.rid R _ ((Coalgebra.counit ∘ₗ P).lTensor _ (Coalgebra.comul
        (R := R) f)) := by
  rw [LinearMap.lTensor_comp, LinearMap.comp_apply, ← h, Coalgebra.lTensor_counit_comul,
    TensorProduct.rid_tmul, one_smul]

/-- The right-invariant fields commute with the left-invariant ones. -/
theorem rightField_leftField (X Y : TangentLieAlgebra R G) (f : FunctionAlgebra R G) :
    (rightInvariantField G) X ((leftInvariantField G) Y f) = (leftInvariantField G) Y
        ((rightInvariantField G) X f) := by
  have key : ∀ y : FunctionAlgebra R G ⊗[R] FunctionAlgebra R G,
      TensorProduct.lid R _ ((TangentLieAlgebra.toDual R G Y).rTensor _
        (TensorProduct.comm R _ _ (((rightInvariantField G) X).rTensor _ y))) =
      (rightInvariantField G) X (TensorProduct.lid R _ ((TangentLieAlgebra.toDual R G Y).rTensor _
        (TensorProduct.comm R _ _ y))) := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add y z hy hz => simp only [map_add, hy, hz]
  show _ = TensorProduct.lid R _ ((TangentLieAlgebra.toDual R G Y).rTensor _
    (TensorProduct.comm R _ _ (Coalgebra.comul ((rightInvariantField G) X f))))
  rw [comul_rightInvariantField, key]
  rfl

/-- `R_[X,Y] = [R_Y, R_X]`. -/
theorem rightField_lie (X Y : TangentLieAlgebra R G) (f : FunctionAlgebra R G) :
    (rightInvariantField G) ⁅X, Y⁆ f = (rightInvariantField G) Y ((rightInvariantField G) X f) -
        (rightInvariantField G) X ((rightInvariantField G) Y f) := by
  have h : ∀ a, Coalgebra.comul (R := R) (((rightInvariantField G) Y ∘ₗ (rightInvariantField G) X -
      (rightInvariantField G) X ∘ₗ (rightInvariantField G) Y) a) =
      ((rightInvariantField G) Y ∘ₗ (rightInvariantField G) X - (rightInvariantField G) X ∘ₗ
          (rightInvariantField G) Y).rTensor _ (Coalgebra.comul a) := fun a => by
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub, comul_rightInvariantField,
      LinearMap.rTensor_sub, LinearMap.rTensor_comp]
  have e : (Coalgebra.counit (R := R)) ∘ₗ ((rightInvariantField G) Y ∘ₗ (rightInvariantField G) X -
      (rightInvariantField G) X ∘ₗ (rightInvariantField G) Y) =
      TangentLieAlgebra.toDual R G ⁅X, Y⁆ := by
    ext a
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, map_sub, counit_rightInvariantField,
      toDual_rightInvariantField, toDual_lie]
  have := eq_of_comul_rTensor _ h f
  rw [e] at this
  exact this.symm

/-- `L_[X,Y] = [L_X, L_Y]`. -/
theorem leftField_lie (X Y : TangentLieAlgebra R G) (f : FunctionAlgebra R G) :
    (leftInvariantField G) ⁅X, Y⁆ f = (leftInvariantField G) X ((leftInvariantField G) Y f) -
        (leftInvariantField G) Y ((leftInvariantField G) X f) := by
  have h : ∀ a, Coalgebra.comul (R := R) (((leftInvariantField G) X ∘ₗ (leftInvariantField G) Y -
      (leftInvariantField G) Y ∘ₗ (leftInvariantField G) X) a) =
      ((leftInvariantField G) X ∘ₗ (leftInvariantField G) Y - (leftInvariantField G) Y ∘ₗ
          (leftInvariantField G) X).lTensor _ (Coalgebra.comul a) := fun a => by
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub, comul_leftInvariantField,
      LinearMap.lTensor_sub, LinearMap.lTensor_comp]
  have e : (Coalgebra.counit (R := R)) ∘ₗ ((leftInvariantField G) X ∘ₗ (leftInvariantField G) Y -
      (leftInvariantField G) Y ∘ₗ (leftInvariantField G) X) =
      TangentLieAlgebra.toDual R G ⁅X, Y⁆ := by
    ext a
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, map_sub, counit_leftInvariantField,
      toDual_leftInvariantField, toDual_lie]
  have := eq_of_comul_lTensor _ h f
  rw [e] at this
  refine Eq.trans ?_ this.symm
  show TensorProduct.lid R _ ((TangentLieAlgebra.toDual R G ⁅X, Y⁆).rTensor _
    (TensorProduct.comm R _ _ (Coalgebra.comul (R := R) f))) = _
  induction Coalgebra.comul (R := R) f using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add y z hy hz => simp only [map_add, hy, hz]

/-- The field of the conjugation action: `R_X - L_X`. -/
abbrev conjField : TangentLieAlgebra R G →ₗ[R] FunctionAlgebra R G →ₗ[R] FunctionAlgebra R G :=
  coactionField conjCoaction ∘ₗ TangentLieAlgebra.toDual R G

theorem conjField_apply (X : TangentLieAlgebra R G) (f : FunctionAlgebra R G) :
    conjField X f = (rightInvariantField G) X f - (leftInvariantField G) X f := by
  rw [conjField, LinearMap.comp_apply]
  exact coactionField_conjCoaction _ X.2 f

/-- Conjugation moves the bracket of `c` to that of `-⁅X, c⁆`. -/
theorem conjField_stsBracket (X : TangentLieAlgebra R G)
    (c : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G) (f g : FunctionAlgebra R G) :
    conjField X (stsBracket G c f g) = stsBracket G c (conjField X f) g +
      stsBracket G c f (conjField X g) - stsBracket G ⁅X, c⁆ f g := by
  induction c using TensorProduct.induction_on with
  | zero => simp [stsBracket]
  | tmul a b =>
    simp only [stsBracket, TensorProduct.LieModule.lie_tmul_right, map_add, wedgeBracket,
      TensorProduct.lift.tmul, LinearMap.mk₂_apply, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.flip_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply', conjField_apply,
      map_sub, rightInvariantField_leibniz, leftInvariantField_leibniz, rightField_lie,
      leftField_lie, rightField_leftField]
    ring
  | add c d hc hd =>
    simp only [stsBracket, lie_add, map_add, LinearMap.add_apply] at hc hd ⊢
    linear_combination hc + hd

/-- Invariance: conjugation is by derivations of the bracket of an invariant `c`. -/
theorem conjField_stsBracket_of_invariant (X : TangentLieAlgebra R G)
    (c : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G)
        (hc : ∀ Y : TangentLieAlgebra R G, ⁅Y, c⁆ = 0)
    (f g : FunctionAlgebra R G) :
    conjField X (stsBracket G c f g) =
      stsBracket G c (conjField X f) g + stsBracket G c f (conjField X g) := by
  have h := conjField_stsBracket X c f g
  rw [hc] at h
  simpa [stsBracket] using h

/-- Three fields evaluated on a tensor of three vectors. -/
def tri (α β γ : TangentLieAlgebra R G →ₗ[R] FunctionAlgebra R G →ₗ[R] FunctionAlgebra R G)
    (φ : TangentLieAlgebra R G ⊗[R] (TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G))
    (f g h : FunctionAlgebra R G) : FunctionAlgebra R G :=
  TensorProduct.lift ((LinearMap.mul R _).compl₁₂ (α.flip f)
    (TensorProduct.lift ((LinearMap.mul R _).compl₁₂ (β.flip g) (γ.flip h)))) φ

section Tri

variable {α β γ : TangentLieAlgebra R G →ₗ[R] FunctionAlgebra R G →ₗ[R] FunctionAlgebra R G}
  {φ : TangentLieAlgebra R G ⊗[R] (TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G)}

/-- An alternating tensor changes sign when the first two fields and functions are exchanged. -/
theorem tri_swap₁₂ (h₁ : TensorProduct.leftComm R _ _ _ φ = -φ) (f g h : FunctionAlgebra R G) :
    tri α β γ φ f g h = -tri β α γ φ g f h := by
  have key : ∀ x, tri α β γ (TensorProduct.leftComm R _ _ _ x) f g h = tri β α γ x g f h := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp [tri]
    | tmul a w =>
      induction w using TensorProduct.induction_on with
      | zero => simp [tri]
      | tmul b e => simp [tri]; ring
      | add w w' hw hw' =>
        simp only [tri, TensorProduct.tmul_add, map_add] at hw hw' ⊢
        rw [hw, hw']
    | add x y hx hy => simp only [tri, map_add] at hx hy ⊢; rw [hx, hy]
  have := key φ
  rw [h₁] at this
  simp only [tri, map_neg] at this ⊢
  exact neg_eq_iff_eq_neg.1 this

/-- The same for the last two. -/
theorem tri_swap₂₃ (h₂ : (TensorProduct.comm R _ _).toLinearMap.lTensor _ φ = -φ)
    (f g h : FunctionAlgebra R G) : tri α β γ φ f g h = -tri α γ β φ f h g := by
  have key : ∀ x, tri α β γ ((TensorProduct.comm R _ _).toLinearMap.lTensor _ x) f g h =
      tri α γ β x f h g := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp [tri]
    | tmul a w =>
      induction w using TensorProduct.induction_on with
      | zero => simp [tri]
      | tmul b e => simp [tri]; ring
      | add w w' hw hw' =>
        simp only [tri, TensorProduct.tmul_add, map_add] at hw hw' ⊢
        rw [hw, hw']
    | add x y hx hy => simp only [tri, map_add] at hx hy ⊢; rw [hx, hy]
  have := key φ
  rw [h₂] at this
  simp only [tri, map_neg] at this ⊢
  exact neg_eq_iff_eq_neg.1 this

end Tri

/-- `[c₁₂, c'₁₃]`. -/
abbrev legs (c c' : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G) :
    TangentLieAlgebra R G ⊗[R] (TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G) :=
  ((LieModule.toModuleHom R (TangentLieAlgebra R G) (TangentLieAlgebra R G) :
      TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G →ₗ[R] TangentLieAlgebra R G).rTensor _ ∘ₗ
    (TensorProduct.tensorTensorTensorComm R _ _ _ _).toLinearMap) (c ⊗ₜ c')

variable (f g h : FunctionAlgebra R G)

/-- The cyclic sum of `{f, {g, h}'}`. -/
abbrev jacobiator (c c' : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G) : FunctionAlgebra R G :=
  stsBracket G c f (stsBracket G c' g h) + stsBracket G c g (stsBracket G c' h f) +
    stsBracket G c h (stsBracket G c' f g)

/-- Second derivatives cancel: only brackets of fields are left in the symmetrised Jacobiator. -/
theorem jacobiator_add_swap (c c' : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G) :
    jacobiator f g h c c' + jacobiator f g h c' c =
      (tri (rightInvariantField G) (leftInvariantField G) (leftInvariantField G)
          (legs c c' + legs c' c) g f h + tri (rightInvariantField G) (leftInvariantField G)
          (leftInvariantField G) (legs c c' + legs c' c) h g f +
        tri (rightInvariantField G) (leftInvariantField G) (leftInvariantField G)
            (legs c c' + legs c' c) f h g) +
      (tri (leftInvariantField G) (rightInvariantField G) (rightInvariantField G) (legs
          (TensorProduct.comm R _ _ c) (TensorProduct.comm R _ _ c') +
          legs (TensorProduct.comm R _ _ c') (TensorProduct.comm R _ _ c)) h f g +
        tri (leftInvariantField G) (rightInvariantField G) (rightInvariantField G) (legs
            (TensorProduct.comm R _ _ c) (TensorProduct.comm R _ _ c') +
          legs (TensorProduct.comm R _ _ c') (TensorProduct.comm R _ _ c)) f g h +
        tri (leftInvariantField G) (rightInvariantField G) (rightInvariantField G) (legs
            (TensorProduct.comm R _ _ c) (TensorProduct.comm R _ _ c') +
          legs (TensorProduct.comm R _ _ c') (TensorProduct.comm R _ _ c)) g h f) := by
  induction c using TensorProduct.induction_on with
  | zero => simp [jacobiator, legs, stsBracket, tri]
  | tmul a b =>
    induction c' using TensorProduct.induction_on with
    | zero => simp [jacobiator, legs, stsBracket, tri]
    | tmul a' b' =>
      simp only [jacobiator, legs, tri, stsBracket, wedgeBracket, TensorProduct.comm_tmul,
        LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.tensorTensorTensorComm_tmul,
        LinearMap.rTensor_tmul, LieModuleHom.coe_toLinearMap, LieModule.toModuleHom_apply,
        map_add, TensorProduct.lift.tmul, LinearMap.mk₂_apply, LinearMap.sub_apply,
            LinearMap.add_apply,
        LinearMap.flip_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply', map_sub,
        rightInvariantField_leibniz, leftInvariantField_leibniz, rightField_lie, leftField_lie,
        rightField_leftField]
      ring
    | add x y hx hy =>
      simp only [jacobiator, legs, tri, stsBracket, TensorProduct.tmul_add, TensorProduct.add_tmul,
        map_add, LinearMap.add_apply] at hx hy ⊢
      linear_combination hx + hy
  | add x y hx hy =>
    simp only [jacobiator, legs, tri, stsBracket, TensorProduct.tmul_add, TensorProduct.add_tmul,
      map_add, LinearMap.add_apply] at hx hy ⊢
    linear_combination hx + hy

/-- For `c` invariant under `Ad G` the trivector is the same by right- and left-invariant
fields. -/
theorem tri_rightField_eq_leftField
    (c : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G) (hAd : IsAdInvariant G c) :
    tri (rightInvariantField G) (rightInvariantField G) (rightInvariantField G)
        (LieAlgebra.cartanTrivector R c) f g h =
      tri (leftInvariantField G) (leftInvariantField G) (leftInvariantField G)
          (LieAlgebra.cartanTrivector R c) f g h := by
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset c
  have hc : ∀ u v : FunctionAlgebra R G,
      ∑ i ∈ S, (rightInvariantField G) i.1 u * (rightInvariantField G) i.2 v = ∑ i ∈ S,
          (leftInvariantField G) i.1 u * (leftInvariantField G) i.2 v := fun u v => by
    simpa [hS, map_sum] using hAd u v
  have hφ : LieAlgebra.cartanTrivector R c = ∑ i ∈ S, ∑ j ∈ S, ⁅i.1, j.1⁆ ⊗ₜ[R]
      (i.2 ⊗ₜ[R] j.2) := by
    simp only [LieAlgebra.cartanTrivector, hS, TensorProduct.sum_tmul, TensorProduct.tmul_sum,
      map_sum]
    rw [Finset.sum_comm]
    simp [LieModule.toModuleHom_apply]
  have swap : ∑ i ∈ S, ∑ j ∈ S, (leftInvariantField G) i.1 ((leftInvariantField G) j.1 f) *
      (leftInvariantField G) i.2 g * (leftInvariantField G) j.2 h =
      ∑ i ∈ S, ∑ j ∈ S, (rightInvariantField G) j.1 ((rightInvariantField G) i.1 f) *
          (rightInvariantField G) i.2 g * (rightInvariantField G) j.2 h := by
    calc _ = ∑ j ∈ S, (∑ i ∈ S, (leftInvariantField G) i.1 ((leftInvariantField G) j.1 f) *
        (leftInvariantField G) i.2 g) * (leftInvariantField G) j.2 h := by
          rw [Finset.sum_comm]; simp only [Finset.sum_mul]
      _ = ∑ j ∈ S, (∑ i ∈ S, (rightInvariantField G) i.1 ((leftInvariantField G) j.1 f) *
          (rightInvariantField G) i.2 g) * (leftInvariantField G) j.2 h := by simp only [hc]
      _ = ∑ i ∈ S, (∑ j ∈ S, (leftInvariantField G) j.1 ((rightInvariantField G) i.1 f) *
          (leftInvariantField G) j.2 h) * (rightInvariantField G) i.2 g := by
          simp only [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [rightField_leftField]; ring
      _ = ∑ i ∈ S, (∑ j ∈ S, (rightInvariantField G) j.1 ((rightInvariantField G) i.1 f) *
          (rightInvariantField G) j.2 h) * (rightInvariantField G) i.2 g := by simp only [← hc]
      _ = _ := by
          simp only [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have swap' : ∑ i ∈ S, ∑ j ∈ S, (leftInvariantField G) j.1 ((leftInvariantField G) i.1 f) *
      (leftInvariantField G) i.2 g * (leftInvariantField G) j.2 h =
      ∑ i ∈ S, ∑ j ∈ S, (rightInvariantField G) i.1 ((rightInvariantField G) j.1 f) *
          (rightInvariantField G) i.2 g * (rightInvariantField G) j.2 h := by
    calc _ = ∑ i ∈ S, (∑ j ∈ S, (leftInvariantField G) j.1 ((leftInvariantField G) i.1 f) *
        (leftInvariantField G) j.2 h) * (leftInvariantField G) i.2 g := by
          simp only [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i ∈ S, (∑ j ∈ S, (rightInvariantField G) j.1 ((leftInvariantField G) i.1 f) *
          (rightInvariantField G) j.2 h) * (leftInvariantField G) i.2 g := by simp only [hc]
      _ = ∑ j ∈ S, (∑ i ∈ S, (leftInvariantField G) i.1 ((rightInvariantField G) j.1 f) *
          (leftInvariantField G) i.2 g) * (rightInvariantField G) j.2 h := by
          simp only [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [rightField_leftField]; ring
      _ = ∑ j ∈ S, (∑ i ∈ S, (rightInvariantField G) i.1 ((rightInvariantField G) j.1 f) *
          (rightInvariantField G) i.2 g) * (rightInvariantField G) j.2 h := by simp only [← hc]
      _ = _ := by
          simp only [Finset.sum_mul]
          exact Finset.sum_comm
  simp only [hφ, tri, map_sum, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
    LinearMap.flip_apply, LinearMap.mul_apply', rightField_lie, leftField_lie, sub_mul,
    ← mul_assoc, Finset.sum_sub_distrib]
  rw [swap, swap']

/-- The Jacobi identity up to `φ`: for a symmetric invariant `c` and `φ = [c₁₂, c₁₃]` the bracket
satisfies the quasi-Poisson equation for the conjugation action. -/
theorem stsBracket_jacobi (h2 : IsUnit (2 : R))
    (c : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G)
    (hsymm : TensorProduct.comm R _ _ c = c)
    (hinv : ∀ X : TangentLieAlgebra R G, ⁅X, c⁆ = 0) (hAd : IsAdInvariant G c) :
    stsBracket G c f (stsBracket G c g h) + stsBracket G c g (stsBracket G c h f) +
        stsBracket G c h (stsBracket G c f g) =
      -trivectorBracket conjField (LieAlgebra.cartanTrivector R c) f g h := by
  set φ := LieAlgebra.cartanTrivector R c with hφ
  have s₁ : TensorProduct.leftComm R _ _ _ φ = -φ := swap_one_two_cartanTrivector c hsymm hinv
  have s₂ : (TensorProduct.comm R _ _).toLinearMap.lTensor _ φ = -φ :=
    swap_two_three_cartanTrivector c
  have hA : trivectorBracket conjField φ f g h =
      tri (rightInvariantField G) (rightInvariantField G) (rightInvariantField G) φ f g h - tri
          (rightInvariantField G) (rightInvariantField G) (leftInvariantField G) φ f g h - tri
          (rightInvariantField G) (leftInvariantField G) (rightInvariantField G) φ f g h -
        tri (leftInvariantField G) (rightInvariantField G) (rightInvariantField G) φ f g h + tri
            (rightInvariantField G) (leftInvariantField G) (leftInvariantField G) φ f g h + tri
            (leftInvariantField G) (rightInvariantField G) (leftInvariantField G) φ f g h +
        tri (leftInvariantField G) (leftInvariantField G) (rightInvariantField G) φ f g h - tri
            (leftInvariantField G) (leftInvariantField G) (leftInvariantField G) φ f g h := by
    clear_value φ
    clear hφ s₁ s₂
    induction φ using TensorProduct.induction_on with
    | zero => simp [trivectorBracket, tri]
    | tmul a w =>
      induction w using TensorProduct.induction_on with
      | zero => simp [trivectorBracket, tri]
      | tmul b e =>
        simp only [trivectorBracket, tri, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
          LinearMap.flip_apply, LinearMap.mul_apply', conjField_apply]
        ring
      | add w w' hw hw' =>
        simp only [trivectorBracket, tri, TensorProduct.tmul_add, map_add] at hw hw' ⊢
        linear_combination hw + hw'
    | add x y hx hy =>
      simp only [trivectorBracket, tri, map_add] at hx hy ⊢
      linear_combination hx + hy
  have hJ := jacobiator_add_swap f g h c c
  have hl : legs c c = φ := rfl
  rw [hsymm, hl] at hJ
  simp only [tri, map_add] at hJ
  simp only [← tri.eq_def] at hJ
  have e := tri_rightField_eq_leftField f g h c hAd
  rw [← hφ] at e
  have p1 : tri (rightInvariantField G) (leftInvariantField G) (leftInvariantField G) φ g f h = -tri
      (leftInvariantField G) (rightInvariantField G) (leftInvariantField G) φ f g h := tri_swap₁₂ s₁
      _ _ _
  have p2 : tri (rightInvariantField G) (leftInvariantField G) (leftInvariantField G) φ h g f = -tri
      (leftInvariantField G) (leftInvariantField G) (rightInvariantField G) φ f g h := by
    rw [tri_swap₁₂ s₁, tri_swap₂₃ s₂, tri_swap₁₂ s₁]; ring
  have p3 : tri (rightInvariantField G) (leftInvariantField G) (leftInvariantField G) φ f h g = -tri
      (rightInvariantField G) (leftInvariantField G) (leftInvariantField G) φ f g h := tri_swap₂₃ s₂
      _ _ _
  have p4 : tri (leftInvariantField G) (rightInvariantField G) (rightInvariantField G) φ h f g = tri
      (rightInvariantField G) (rightInvariantField G) (leftInvariantField G) φ f g h := by
    rw [tri_swap₁₂ s₁, tri_swap₂₃ s₂]; ring
  have p5 : tri (leftInvariantField G) (rightInvariantField G) (rightInvariantField G) φ g h f = tri
      (rightInvariantField G) (leftInvariantField G) (rightInvariantField G) φ f g h := by
    rw [tri_swap₂₃ s₂, tri_swap₁₂ s₁]; ring
  rw [hA, e]
  refine (show IsUnit (2 : FunctionAlgebra R G) by
    simpa only [map_ofNat] using h2.map (algebraMap R (FunctionAlgebra R G))).mul_left_cancel ?_
  simp only [jacobiator] at hJ
  linear_combination hJ + (2 : FunctionAlgebra R G) * (p1 + p2 + p3 + p4 + p5)

end HopfAlgebra.StsSanity

namespace HopfAlgebra.PoissonActionSanity

universe u v

variable {R : Type u} [CommRing R] {G : CategoryTheory.Grp (CommAlgCat.{u} R)ᵒᵖ}

/-- A Poisson group is a Poisson variety over itself, acting by left translations. -/
def selfVariety (P : PoissonGroup R G) : PoissonGVariety G (FunctionAlgebra R G) P where
  coaction := Bialgebra.comulAlgHom R (FunctionAlgebra R G)
  coassoc := by
    ext f
    simp
  counit := by
    ext f
    simp
  toPoissonAlgebra := P.toPoissonAlgebra
  poissonAction f g := by
    rw [Bialgebra.comulAlgHom_apply, Bialgebra.comulAlgHom_apply, Bialgebra.comulAlgHom_apply,
      P.comul_bracket]
    rfl

/-- Left translations of a Poisson group with nonzero bracket do not preserve the zero bracket:
the group term of the Poisson action is then missing. -/
theorem bracket_eq_zero_of_selfVariety_zero {P : PoissonGroup R G}
    (X : PoissonGVariety G (FunctionAlgebra R G) P)
    (hρ : X.coaction = Bialgebra.comulAlgHom R (FunctionAlgebra R G)) (hX : X.bracket = 0)
    (a b : FunctionAlgebra R G) :
    TensorProduct.map (TensorProduct.lift P.bracket) (LinearMap.mul' R (FunctionAlgebra R G))
      (tensorTensorTensorComm R _ _ _ _
        (Coalgebra.comul (R := R) a ⊗ₜ[R] Coalgebra.comul (R := R) b)) = 0 := by
  have h := X.poissonAction a b
  have h0 : TensorProduct.lift (0 : FunctionAlgebra R G →ₗ[R] FunctionAlgebra R G →ₗ[R]
      FunctionAlgebra R G) = 0 := TensorProduct.ext' fun _ _ => by simp
  rw [hρ, hX, h0, TensorProduct.map_zero_right, zero_add] at h
  simpa using h.symm

/-- The plane under addition with `{u, v} = u`, acting on itself by translations: the bracket of
the variety is the nonzero bracket of the group. -/
theorem exists_poissonGVariety_plane :
    ∃ X : PoissonGVariety LinearPoissonGroup.group
        (FunctionAlgebra ℚ LinearPoissonGroup.group) LinearPoissonGroup.poisson,
      X.coaction = Bialgebra.comulAlgHom ℚ (FunctionAlgebra ℚ LinearPoissonGroup.group) ∧
        X.bracket LinearPoissonGroup.u LinearPoissonGroup.v = LinearPoissonGroup.u ∧
          LinearPoissonGroup.u ≠ 0 :=
  ⟨selfVariety LinearPoissonGroup.poisson, rfl, LinearPoissonGroup.poisson_bracket_u_v⟩

/-- Translations of the plane are not a Poisson action on the zero bracket when the group has
`{u, v} = u`. -/
theorem not_exists_poissonGVariety_plane_zero :
    ¬ ∃ X : PoissonGVariety LinearPoissonGroup.group
        (FunctionAlgebra ℚ LinearPoissonGroup.group) LinearPoissonGroup.poisson,
      X.coaction = Bialgebra.comulAlgHom ℚ (FunctionAlgebra ℚ LinearPoissonGroup.group) ∧
        X.bracket = 0 := by
  rintro ⟨X, hρ, hX⟩
  exact LinearPoissonGroup.groupTerm_ne_zero
    (bracket_eq_zero_of_selfVariety_zero X hρ hX LinearPoissonGroup.u LinearPoissonGroup.v)

/-- Proposition 2.6 of Ganev–Jordan–Safronov: a moment map carries every bracket on the group
for which the identity is a moment map to the bracket of the variety. -/
theorem bracket_moment_moment {A : Type v} [CommRing A] [Algebra R A] {P : PoissonGroup R G}
    {r : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G}
    (X : HamiltonianGPoissonVariety A P r) (ρ : FunctionAlgebra R G →ₐ[R]
      FunctionAlgebra R G ⊗[R] FunctionAlgebra R G) (hρ : ρ.toLinearMap = conjCoaction)
    (π : FunctionAlgebra R G →ₗ[R] FunctionAlgebra R G →ₗ[R] FunctionAlgebra R G)
    (hπ : IsMomentMapOfTensor ρ π r (AlgHom.id R _)) (h h' : FunctionAlgebra R G) :
    X.bracket (X.moment h) (X.moment h') = X.moment (π h h') := by
  have e : ∀ x : TangentLieAlgebra R G,
      coactionField X.coaction.toLinearMap (TangentLieAlgebra.toDual R G x) (X.moment h') =
        X.moment (coactionField ρ.toLinearMap (TangentLieAlgebra.toDual R G x) h') := fun x => by
    simp only [coactionField, LinearMap.mk₂_apply, hρ]
    have hm : X.coaction (X.moment h') = X.moment.toLinearMap.lTensor _ (conjCoaction h') :=
      LinearMap.congr_fun X.isMomentMap.1 h'
    rw [AlgHom.toLinearMap_apply, hm]
    induction conjCoaction (R := R) h' using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | tmul p q => simp
  rw [X.isMomentMap.2, show π h h' = π (AlgHom.id R _ h) h' from rfl, hπ.2]
  exact LinearMap.congr_fun
    (show TensorProduct.lift _ = X.moment.toLinearMap ∘ₗ TensorProduct.lift _ from
      TensorProduct.ext' fun x y => by simp [e]) r

end HopfAlgebra.PoissonActionSanity

/-! ### The axioms of the actions -/

namespace QuasiPoissonSanity

section Axioms

open CategoryTheory Opposite

/-- The group `μ₂`, with functions `ℚ[ℤˣ]`. -/
abbrev Mu2 : Grp (CommAlgCat.{0} ℚ)ᵒᵖ := Grp.mk (op (CommAlgCat.of ℚ (MonoidAlgebra ℚ ℤˣ)))

/-- The function `s` on `μ₂` with value `-1` at `-1`. -/
def sMu2 : FunctionAlgebra ℚ Mu2 := MonoidAlgebra.of ℚ ℤˣ (-1)

/-- The value at `-1`. -/
def atNeg : FunctionAlgebra ℚ Mu2 →ₐ[ℚ] ℚ :=
  MonoidAlgebra.lift ℚ ℚ ℤˣ ((Int.castRingHom ℚ).toMonoidHom.comp (Units.coeHom ℤ))

theorem atNeg_sMu2 : atNeg sMu2 = -1 := 
  (MonoidAlgebra.lift_of _ _).trans (by simp)

theorem counit_sMu2 : Coalgebra.counit (R := ℚ) sMu2 = 1 := 
  (MonoidAlgebra.counit_single (R := ℚ) (A := ℚ) (-1 : ℤˣ) 1).trans (by simp)

theorem comul_sMu2 : Coalgebra.comul (R := ℚ) sMu2 = sMu2 ⊗ₜ sMu2 := 
  (MonoidAlgebra.comul_single (R := ℚ) (A := ℚ) (-1 : ℤˣ) 1).trans (by simp; rfl)

/-- Non-instance: `-1 ↦ (t ↦ t + 1)` is no action of `μ₂` on the line, its square not being the
identity. -/
theorem not_exists_gVariety_shift :
    ¬ ∃ V : GVariety Mu2 (Polynomial ℚ),
      V.coaction Polynomial.X = 1 ⊗ₜ Polynomial.X + ((1 / 2 : ℚ) • (1 - sMu2)) ⊗ₜ 1 := by
  rintro ⟨V, hV⟩
  have h := LinearMap.congr_fun V.coassoc Polynomial.X
  simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply, hV,
    LinearEquiv.coe_coe, map_add, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
    map_smul, map_sub, map_one, Algebra.TensorProduct.one_def,
    TensorProduct.tmul_add, TensorProduct.assoc_symm_tmul] at h
  have h' := congrArg ((Algebra.TensorProduct.lmul' ℚ).comp (Algebra.TensorProduct.map
    ((Algebra.TensorProduct.lmul' ℚ).comp (Algebra.TensorProduct.map atNeg atNeg))
    (Polynomial.aeval (0 : ℚ)))) h
  simp [atNeg_sMu2, TensorProduct.tmul_sub, TensorProduct.sub_tmul, ← TensorProduct.smul_tmul']
    at h'
  erw [comul_sMu2] at h'
  simp [atNeg_sMu2] at h'
  norm_num at h'

/-- Non-instance: the collapse of the line onto its origin is no action, the unit of `μ₂` not
acting as the identity. -/
theorem not_exists_gVariety_collapse :
    ¬ ∃ V : GVariety Mu2 (Polynomial ℚ), V.coaction Polynomial.X = 0 := by
  rintro ⟨V, hV⟩
  have h := LinearMap.congr_fun V.counit Polynomial.X
  simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply, hV, map_zero,
    LinearMap.id_coe, id_eq] at h
  exact Polynomial.X_ne_zero h.symm

open HeisenbergGroup in
/-- Value: on the Heisenberg group, for any bracket with the identity as moment map and
`r = ∂_x ⊗ ∂_x`, the bracket of the corner coordinate `z` with itself is `y²`. -/
theorem bracket_X_two_of_momentMap
    (ρ : FunctionAlgebra ℚ (grp ℚ) →ₐ[ℚ] FunctionAlgebra ℚ (grp ℚ) ⊗[ℚ] FunctionAlgebra ℚ (grp ℚ))
    (br : FunctionAlgebra ℚ (grp ℚ) →ₗ[ℚ] FunctionAlgebra ℚ (grp ℚ) →ₗ[ℚ] FunctionAlgebra ℚ (grp ℚ))
    (h : IsMomentMapOfTensor ρ br (tangent ℚ 0 ⊗ₜ tangent ℚ 0) (AlgHom.id ℚ _)) :
    br (X ℚ 2) (X ℚ 2) = X ℚ 1 * X ℚ 1 := by
  have hρ : ρ.toLinearMap = conjCoaction := by
    have h1 := h.1
    rwa [AlgHom.toLinearMap_id, LinearMap.lTensor_id, LinearMap.comp_id, LinearMap.id_comp] at h1
  have hA : ∀ f, coactionField conjCoaction (TangentLieAlgebra.toDual ℚ (grp ℚ) (tangent ℚ 0)) f =
      rightInvariantField (grp ℚ) (tangent ℚ 0) f - leftInvariantField (grp ℚ) (tangent ℚ 0) f :=
    fun f => coactionField_conjCoaction _ (tangent ℚ 0).2 f
  have hb := h.2 (X ℚ 2) (X ℚ 2)
  simp only [AlgHom.toLinearMap_id, LinearMap.id_comp, AlgHom.coe_id, id_eq,
    TensorProduct.lift.tmul, LinearMap.add_apply, LinearMap.compl₁₂_apply, LinearMap.flip_apply,
    LinearMap.mul_apply', LinearMap.comp_apply, hρ] at hb
  rw [hb, hA, rightInvariantField_heisenberg_X_two, leftInvariantField_heisenberg_X_two]
  ring

end Axioms

end QuasiPoissonSanity
