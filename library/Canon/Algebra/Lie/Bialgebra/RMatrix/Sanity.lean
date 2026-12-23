import Canon.Algebra.Lie.Bialgebra.RMatrix
import Canon.Lemmas.Lie.ClassicalRMatrix.TensorOperator
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

noncomputable section

universe u

open TensorProduct

namespace RMatrixSanity

variable {R : Type u} {A : Type*} [CommRing R] [AddCommGroup A] [Module R A] [Coalgebra R A]

theorem sum_counit_mul {ι : Type*} {c : A} (𝓒 : Coalgebra.Repr R c ι) (F : A →ₗ[R] R) :
    ∑ i ∈ 𝓒.index, Coalgebra.counit (R := R) (𝓒.left i) * F (𝓒.right i) = F c := by
  simpa only [map_sum, map_smul, smul_eq_mul] using congrArg F (Coalgebra.sum_counit_smul 𝓒)

theorem sum_mul_counit {ι : Type*} {c : A} (𝓒 : Coalgebra.Repr R c ι) (F : A →ₗ[R] R) :
    ∑ i ∈ 𝓒.index, F (𝓒.left i) * Coalgebra.counit (R := R) (𝓒.right i) = F c := by
  simpa only [map_sum, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.id_apply,
    LinearMap.mul_apply', mul_one]
    using congrArg (TensorProduct.lift ((LinearMap.mul R R).compl₁₂ F LinearMap.id))
      (Coalgebra.sum_tmul_counit_eq 𝓒)

end RMatrixSanity

namespace HopfAlgebra

variable {R : Type u} [CommRing R] {G : CategoryTheory.Grp (CommAlgCat.{u} R)ᵒᵖ}

/-- The Sklyanin bracket of `Y ⊗ Z` in Sweedler notation,
`{a, b} = Σ Y(a₂) Z(b₂) a₁ b₁ - Σ Y(a₁) Z(b₁) a₂ b₂`. -/
theorem sklyaninBracket_tmul_apply {ι κ : Type*} (Y Z : TangentLieAlgebra R G)
    {a b : FunctionAlgebra R G} (𝓐 : Coalgebra.Repr R a ι) (𝓑 : Coalgebra.Repr R b κ) :
    sklyaninBracket R G (Y ⊗ₜ Z) a b = ∑ i ∈ 𝓐.index, ∑ j ∈ 𝓑.index,
      ((TangentLieAlgebra.toDual R G Y (𝓐.right i) * TangentLieAlgebra.toDual R G Z (𝓑.right j)) •
          (𝓐.left i * 𝓑.left j) -
        (TangentLieAlgebra.toDual R G Y (𝓐.left i) * TangentLieAlgebra.toDual R G Z (𝓑.left j)) •
          (𝓐.right i * 𝓑.right j)) := by
  simp only [sklyaninBracket, LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.lcurry_apply,
    LinearMap.sub_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
    ← 𝓐.eq, ← 𝓑.eq, TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum,
    TensorProduct.tensorTensorTensorComm_tmul, LinearMap.mul'_apply,
    TensorProduct.dualDistrib_apply, TensorProduct.rid_tmul, TensorProduct.lid_tmul,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_comm

/-- `⁅X, Y⁆ = X * Y - Y * X` in the convolution algebra, in Sweedler notation. -/
theorem toDual_lie {ι : Type*} (X Y : TangentLieAlgebra R G) {c : FunctionAlgebra R G}
    (𝓒 : Coalgebra.Repr R c ι) :
    TangentLieAlgebra.toDual R G ⁅X, Y⁆ c =
      ∑ i ∈ 𝓒.index, TangentLieAlgebra.toDual R G X (𝓒.left i) *
          TangentLieAlgebra.toDual R G Y (𝓒.right i) -
        ∑ i ∈ 𝓒.index, TangentLieAlgebra.toDual R G Y (𝓒.left i) *
          TangentLieAlgebra.toDual R G X (𝓒.right i) :=
  (show TangentLieAlgebra.toDual R G ⁅X, Y⁆ c = (X.1 * Y.1) c - (Y.1 * X.1) c from rfl).trans
    (by rw [𝓒.convMul_apply, 𝓒.convMul_apply]; rfl)

/-- Sign convention (characterisation, Drinfeld §4): the tangent cocommutator of the Sklyanin
bracket of `r` is the coboundary `dr`: `X {a, b} = ⟨⁅X, r⁆, a ⊗ b⟩` for `X ∈ 𝔤`.
Catalogue: qt-con-sklyanin-bracket. -/
theorem toDual_sklyaninBracket (r : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G)
    (X : TangentLieAlgebra R G) (a b : FunctionAlgebra R G) :
    TangentLieAlgebra.toDual R G X (sklyaninBracket R G r a b) =
      TensorProduct.dualDistrib R _ _ (TensorProduct.map (TangentLieAlgebra.toDual R G)
        (TangentLieAlgebra.toDual R G) ⁅X, r⁆) (a ⊗ₜ b) := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | add r₁ r₂ h₁ h₂ =>
    simp only [map_add, LinearMap.add_apply, lie_add, h₁, h₂]
  | tmul Y Z =>
    let 𝓐 := Coalgebra.Repr.arbitrary R a
    let 𝓑 := Coalgebra.Repr.arbitrary R b
    have hX : ∀ c d, TangentLieAlgebra.toDual R G X (c * d) =
        Coalgebra.counit (R := R) c * TangentLieAlgebra.toDual R G X d +
          TangentLieAlgebra.toDual R G X c * Coalgebra.counit (R := R) d := X.2
    rw [sklyaninBracket_tmul_apply Y Z 𝓐 𝓑, LieModule.lie_tmul_right, map_add,
      TensorProduct.map_tmul, TensorProduct.map_tmul, map_add, LinearMap.add_apply,
      TensorProduct.dualDistrib_apply, TensorProduct.dualDistrib_apply, toDual_lie X Y 𝓐,
      toDual_lie X Z 𝓑]
    simp only [map_sum, map_sub, map_smul, smul_eq_mul, hX]
    trans ∑ i ∈ 𝓐.index, ∑ j ∈ 𝓑.index,
      ((TangentLieAlgebra.toDual R G X (𝓐.left i) * TangentLieAlgebra.toDual R G Y (𝓐.right i)) *
          (Coalgebra.counit (R := R) (𝓑.left j) * TangentLieAlgebra.toDual R G Z (𝓑.right j)) -
        (TangentLieAlgebra.toDual R G Y (𝓐.left i) * TangentLieAlgebra.toDual R G X (𝓐.right i)) *
          (TangentLieAlgebra.toDual R G Z (𝓑.left j) * Coalgebra.counit (R := R) (𝓑.right j)) +
        (Coalgebra.counit (R := R) (𝓐.left i) * TangentLieAlgebra.toDual R G Y (𝓐.right i)) *
          (TangentLieAlgebra.toDual R G X (𝓑.left j) * TangentLieAlgebra.toDual R G Z (𝓑.right j)) -
        (TangentLieAlgebra.toDual R G Y (𝓐.left i) * Coalgebra.counit (R := R) (𝓐.right i)) *
          (TangentLieAlgebra.toDual R G Z (𝓑.left j) * TangentLieAlgebra.toDual R G X (𝓑.right j)))
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    · simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul_sum,
        RMatrixSanity.sum_counit_mul, RMatrixSanity.sum_mul_counit]
      ring

/-- Characterisation: the Sklyanin bivector vanishes at the identity, `ε {a, b} = 0` (the left-
and right-invariant fields agree at `e`), as the bracket of every Poisson group must.
Catalogue: qt-con-sklyanin-bracket. -/
theorem counit_sklyaninBracket (r : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G)
    (a b : FunctionAlgebra R G) :
    Coalgebra.counit (R := R) (sklyaninBracket R G r a b) = 0 := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | add r₁ r₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂, add_zero]
  | tmul Y Z =>
    let 𝓐 := Coalgebra.Repr.arbitrary R a
    let 𝓑 := Coalgebra.Repr.arbitrary R b
    rw [sklyaninBracket_tmul_apply Y Z 𝓐 𝓑]
    simp only [map_sum, map_sub, map_smul, smul_eq_mul, Bialgebra.counit_mul]
    trans ∑ i ∈ 𝓐.index, ∑ j ∈ 𝓑.index,
      ((Coalgebra.counit (R := R) (𝓐.left i) * TangentLieAlgebra.toDual R G Y (𝓐.right i)) *
          (Coalgebra.counit (R := R) (𝓑.left j) * TangentLieAlgebra.toDual R G Z (𝓑.right j)) -
        (TangentLieAlgebra.toDual R G Y (𝓐.left i) * Coalgebra.counit (R := R) (𝓐.right i)) *
          (TangentLieAlgebra.toDual R G Z (𝓑.left j) * Coalgebra.counit (R := R) (𝓑.right j)))
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    · simp only [Finset.sum_sub_distrib, ← Finset.sum_mul_sum, RMatrixSanity.sum_counit_mul,
        RMatrixSanity.sum_mul_counit, sub_self]

/-- Flipping `r` and the arguments, `{b, a}_{τ r} = {a, b}_r` (`Fun(G)` is commutative). -/
theorem sklyaninBracket_comm_apply (r : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G)
    (a b : FunctionAlgebra R G) :
    sklyaninBracket R G (TensorProduct.comm R _ _ r) b a = sklyaninBracket R G r a b := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | add r₁ r₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | tmul Y Z =>
    rw [TensorProduct.comm_tmul, sklyaninBracket_tmul_apply Z Y (Coalgebra.Repr.arbitrary R b)
      (Coalgebra.Repr.arbitrary R a), sklyaninBracket_tmul_apply Y Z
      (Coalgebra.Repr.arbitrary R a) (Coalgebra.Repr.arbitrary R b), Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Algebra.smul_def, map_mul]
    ring

/-- Characterisation: for skew `r` (`τ r = -r`) the Sklyanin bracket is antisymmetric,
`{b, a} = -{a, b}`; the mixed form `r^{μν}(∂_μ φ ∂'_ν ψ - ∂'_μ φ ∂_ν ψ)` would be symmetric.
Catalogue: qt-con-sklyanin-bracket. -/
theorem sklyaninBracket_swap (r : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G)
    (hr : TensorProduct.comm R _ _ r = -r) (a b : FunctionAlgebra R G) :
    sklyaninBracket R G r b a = -sklyaninBracket R G r a b := by
  have h := sklyaninBracket_comm_apply r a b
  rw [hr, map_neg, LinearMap.neg_apply, LinearMap.neg_apply] at h
  rw [← h, neg_neg]

end HopfAlgebra

namespace PoissonGroup

variable {R : Type u} [CommRing R] {G : CategoryTheory.Grp (CommAlgCat.{u} R)ᵒᵖ}

/-- Degenerate case `r = 0`: the Poisson–Lie group of the coboundary bialgebra `(B, 0)` has zero
bracket, and `B` has zero cocommutator.
Catalogue: qt-con-poisson-bracket-on-a-poisson-lie-group-from-a-coboundary-bia. -/
theorem isSklyanin_zero_iff (P : PoissonGroup R G)
    (B : LieBialgebra R (HopfAlgebra.TangentLieAlgebra R G)) :
    P.IsSklyanin B 0 ↔ B.cobracket = 0 ∧ P.bracket = 0 := by
  have h0 : LieAlgebra.coboundaryCobracket R
      (0 : HopfAlgebra.TangentLieAlgebra R G ⊗[R] HopfAlgebra.TangentLieAlgebra R G) = 0 :=
    LinearMap.ext fun x => by simp
  simp [IsSklyanin, LieBialgebra.IsCoboundary, h0]

end PoissonGroup

namespace RMatrixSanity

/-- The underlying module `ℚ²` of the two-dimensional non-abelian Lie algebra. -/
def Aff : Type := ℚ × ℚ

namespace Aff

instance : AddCommGroup Aff := inferInstanceAs (AddCommGroup (ℚ × ℚ))
instance : Module ℚ Aff := inferInstanceAs (Module ℚ (ℚ × ℚ))

/-- First coordinate. -/
def fst (a : Aff) : ℚ := @Prod.fst ℚ ℚ a
/-- Second coordinate. -/
def snd (a : Aff) : ℚ := @Prod.snd ℚ ℚ a

theorem ext {a b : Aff} (h₁ : a.fst = b.fst) (h₂ : a.snd = b.snd) : a = b := Prod.ext h₁ h₂

@[simp] theorem fst_add (a b : Aff) : (a + b).fst = a.fst + b.fst := rfl
@[simp] theorem snd_add (a b : Aff) : (a + b).snd = a.snd + b.snd := rfl
@[simp] theorem fst_smul (t : ℚ) (a : Aff) : (t • a).fst = t * a.fst := rfl
@[simp] theorem snd_smul (t : ℚ) (a : Aff) : (t • a).snd = t * a.snd := rfl
@[simp] theorem fst_zero : (0 : Aff).fst = 0 := rfl
@[simp] theorem snd_zero : (0 : Aff).snd = 0 := rfl
@[simp] theorem fst_neg (a : Aff) : (-a).fst = -a.fst := rfl
@[simp] theorem snd_neg (a : Aff) : (-a).snd = -a.snd := rfl

/-- The bracket `⁅(a₁, a₂), (b₁, b₂)⁆ = (0, a₁ b₂ - a₂ b₁)`. -/
instance : Bracket Aff Aff := ⟨fun a b => ((0, a.fst * b.snd - a.snd * b.fst) : ℚ × ℚ)⟩

@[simp] theorem fst_lie (a b : Aff) : (⁅a, b⁆ : Aff).fst = 0 := rfl
@[simp] theorem snd_lie (a b : Aff) : (⁅a, b⁆ : Aff).snd = a.fst * b.snd - a.snd * b.fst := rfl

instance : LieRing Aff :=
  { (inferInstance : AddCommGroup Aff), (inferInstance : Bracket Aff Aff) with
    add_lie := fun _ _ _ => ext (by simp) (by simp; ring)
    lie_add := fun _ _ _ => ext (by simp) (by simp; ring)
    lie_self := fun _ => ext (by simp) (by simp; ring)
    leibniz_lie := fun _ _ _ => ext (by simp) (by simp; ring) }

instance : LieAlgebra ℚ Aff :=
  { (inferInstance : Module ℚ Aff) with
    lie_smul := fun _ _ _ => ext (by simp) (by simp; ring) }

/-- `x = (1, 0)`. -/
def x : Aff := ((1, 0) : ℚ × ℚ)
/-- `y = (0, 1)`. -/
def y : Aff := ((0, 1) : ℚ × ℚ)

@[simp] theorem fst_x : x.fst = 1 := rfl
@[simp] theorem snd_x : x.snd = 0 := rfl
@[simp] theorem fst_y : y.fst = 0 := rfl
@[simp] theorem snd_y : y.snd = 1 := rfl

theorem lie_x_y : ⁅x, y⁆ = y := ext (by simp) (by simp)
theorem lie_y_x : ⁅y, x⁆ = -y := ext (by simp) (by simp)

/-- The coordinate functional `a ↦ a₁`. -/
def fstL : Aff →ₗ[ℚ] ℚ where
  toFun := fst
  map_add' := fst_add
  map_smul' t a := by simp
@[simp] theorem fstL_apply (a : Aff) : fstL a = a.fst := rfl
/-- The coordinate functional `a ↦ a₂`. -/
def sndL : Aff →ₗ[ℚ] ℚ where
  toFun := snd
  map_add' := snd_add
  map_smul' t a := by simp
@[simp] theorem sndL_apply (a : Aff) : sndL a = a.snd := rfl

end Aff

open Aff

/-- `u x ∈ Aff[u]`. -/
def ux : Polynomial ℚ ⊗[ℚ] Aff := (Polynomial.X : Polynomial ℚ) ⊗ₜ x
/-- `x ∈ Aff[u]` (constant). -/
def cx : Polynomial ℚ ⊗[ℚ] Aff := (1 : Polynomial ℚ) ⊗ₜ x
/-- `y ∈ Aff[u]` (constant). -/
def cy : Polynomial ℚ ⊗[ℚ] Aff := (1 : Polynomial ℚ) ⊗ₜ y

/-- The functional `p ⊗ a ↦ (coefficient of uⁿ in p) · ℓ(a)` on `Aff[u]`. -/
def coeffL (n : ℕ) (ℓ : Aff →ₗ[ℚ] ℚ) : Polynomial ℚ ⊗[ℚ] Aff →ₗ[ℚ] ℚ :=
  TensorProduct.lift ((LinearMap.mul ℚ ℚ).compl₁₂ (Polynomial.lcoeff ℚ n) ℓ)

@[simp] theorem coeffL_tmul (n : ℕ) (ℓ : Aff →ₗ[ℚ] ℚ) (p : Polynomial ℚ) (a : Aff) :
    coeffL n ℓ (p ⊗ₜ a) = p.coeff n * ℓ a := rfl

end RMatrixSanity

namespace LieAlgebra

open RMatrixSanity RMatrixSanity.Aff

/-- Instance: the polynomial `r(u, v) = (u - v) x ⊗ x` solves the CYBE with spectral parameter, the
CYBE of `𝔞𝔣𝔣(1)[u]` (`x` commutes with itself).
Catalogue: qt-def-classical-yang-baxter-equation-with-spectral-parameter. -/
theorem isClassicalYangBaxter_polynomial_sub :
    IsClassicalYangBaxter ℚ (ux ⊗ₜ[ℚ] cx - cx ⊗ₜ[ℚ] ux) := by
  simp [IsClassicalYangBaxter, classicalYangBaxter, LieModule.toModuleHom_apply, ux, cx,
    ExtendScalars.bracket_tmul, TensorProduct.tmul_sub, TensorProduct.sub_tmul]

/-- Instance (agreement with the constant case): the Jordanian `x ∧ y`, constant in `u, v`, solves
the CYBE with spectral parameter in `𝔞𝔣𝔣(1)[u]`.
Catalogue: qt-def-classical-yang-baxter-equation-with-spectral-parameter. -/
theorem isClassicalYangBaxter_polynomial_jordanian :
    IsClassicalYangBaxter ℚ (cx ⊗ₜ[ℚ] cy - cy ⊗ₜ[ℚ] cx) := by
  simp [IsClassicalYangBaxter, classicalYangBaxter, LieModule.toModuleHom_apply, cx, cy,
    ExtendScalars.bracket_tmul, lie_x_y, lie_y_x, TensorProduct.tmul_sub, TensorProduct.sub_tmul,
    TensorProduct.neg_tmul, TensorProduct.tmul_neg]
  abel

/-- Instance: `r(u, v) = u x ⊗ x` solves the equation, although it is not skew.
Catalogue: qt-def-classical-yang-baxter-equation-with-spectral-parameter. -/
theorem isClassicalYangBaxter_polynomial_tmul : IsClassicalYangBaxter ℚ (ux ⊗ₜ[ℚ] cx) := by
  simp [IsClassicalYangBaxter, classicalYangBaxter, LieModule.toModuleHom_apply, ux, cx,
    ExtendScalars.bracket_tmul]

/-- `r(u, v) = u x ⊗ x` is not skew: `r₂₁(v, u) = v x ⊗ x`. -/
theorem comm_tmul_ne_neg :
    TensorProduct.comm ℚ (Polynomial ℚ ⊗[ℚ] Aff) (Polynomial ℚ ⊗[ℚ] Aff) (ux ⊗ₜ[ℚ] cx) ≠
      -(ux ⊗ₜ[ℚ] cx) := by
  intro h
  have h' : TensorProduct.comm ℚ (Polynomial ℚ ⊗[ℚ] Aff) (Polynomial ℚ ⊗[ℚ] Aff) (ux ⊗ₜ[ℚ] cx) +
      ux ⊗ₜ[ℚ] cx = 0 := by
    rw [h]
    exact neg_add_cancel (ux ⊗ₜ[ℚ] cx)
  have key := congrArg
    (TensorProduct.lift ((LinearMap.mul ℚ ℚ).compl₁₂ (coeffL 1 fstL) (coeffL 0 fstL))) h'
  simp [ux, cx] at key

/-- Non-instance: `r(u, v) = u x ⊗ y - v y ⊗ x` is skew but violates the equation: its
Yang–Baxter expression has coefficient `1` on `u₁ x ⊗ y ⊗ u₃ y`. The spectral dependence matters:
the constant `x ∧ y` is a solution.
Catalogue: qt-def-classical-yang-baxter-equation-with-spectral-parameter. -/
theorem not_isClassicalYangBaxter_polynomial_twist :
    ¬ IsClassicalYangBaxter ℚ (ux ⊗ₜ[ℚ] cy - cy ⊗ₜ[ℚ] ux) := by
  intro h
  let F : (Polynomial ℚ ⊗[ℚ] Aff) ⊗[ℚ] ((Polynomial ℚ ⊗[ℚ] Aff) ⊗[ℚ] (Polynomial ℚ ⊗[ℚ] Aff))
      →ₗ[ℚ] ℚ :=
    TensorProduct.lift ((LinearMap.mul ℚ ℚ).compl₁₂ (coeffL 1 fstL)
      (TensorProduct.lift ((LinearMap.mul ℚ ℚ).compl₁₂ (coeffL 0 sndL) (coeffL 1 sndL))))
  have key : F (classicalYangBaxter ℚ (ux ⊗ₜ[ℚ] cy - cy ⊗ₜ[ℚ] ux)) ≠ 0 := by
    norm_num [F, classicalYangBaxter, LieModule.toModuleHom_apply, ux, cy,
      ExtendScalars.bracket_tmul, lie_x_y, lie_y_x, TensorProduct.tmul_sub,
      TensorProduct.sub_tmul]
  rw [IsClassicalYangBaxter] at h
  rw [h, map_zero] at key
  exact key rfl

end LieAlgebra

namespace RMatrixSanity

section Rational

variable {K : Type*} [Field K]

theorem renameFractionRing_algebraMap {σ τ : Type*} (f : σ ↪ τ) (p : MvPolynomial σ K) :
    MvPolynomial.renameFractionRing K f (algebraMap _ _ p) =
      algebraMap _ (FractionRing (MvPolynomial τ K)) (MvPolynomial.rename f p) := by
  unfold MvPolynomial.renameFractionRing IsFractionRing.liftAlgHom
  rw [IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  rfl

/-- `p ↦ p(uᵢ) ∈ K(u₀, …, u_{n-1})`. -/
abbrev ev {n : ℕ} (i : Fin n) : Polynomial K →ₐ[K] FractionRing (MvPolynomial (Fin n) K) :=
  Polynomial.aeval (algebraMap (MvPolynomial (Fin n) K) _ (MvPolynomial.X i))

/-- `1 / (u - v) ∈ K(u, v)`. -/
def invSub : FractionRing (MvPolynomial (Fin 2) K) :=
  (algebraMap (MvPolynomial (Fin 2) K) _ (MvPolynomial.X 0 - MvPolynomial.X 1))⁻¹

/-- `K[X] ≃ K[u]`, polynomials in the one variable `()`. -/
abbrev U : Polynomial K ≃ₐ[K] MvPolynomial Unit K :=
  (MvPolynomial.uniqueAlgEquiv K Unit).symm

theorem productMap₂_injective :
    Function.Injective (Algebra.TensorProduct.productMap (ev (K := K) (n := 2) 0) (ev 1)) := by
  let e : Unit ⊕ Unit → Fin 2 := Sum.elim (fun _ => 0) (fun _ => 1)
  have he : Function.Injective e := by
    rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) h <;> simp_all [e]
  let ψ : Polynomial K ⊗[K] Polynomial K ≃ₐ[K] MvPolynomial (Unit ⊕ Unit) K :=
    (Algebra.TensorProduct.congr U U).trans (MvPolynomial.tensorEquivSum K Unit Unit K)
  have h : Algebra.TensorProduct.productMap (ev (K := K) (n := 2) 0) (ev 1) =
      (IsScalarTower.toAlgHom K (MvPolynomial (Fin 2) K) _).comp
        ((MvPolynomial.rename e).comp ψ.toAlgHom) := by
    ext <;> simp [ψ, e]
  rw [h]
  exact (IsFractionRing.injective _ _).comp
    ((MvPolynomial.rename_injective e he).comp ψ.injective)

theorem productMap₃_injective :
    Function.Injective (Algebra.TensorProduct.productMap (ev (K := K) (n := 3) 0)
      (Algebra.TensorProduct.productMap (ev 1) (ev 2))) := by
  let e : Unit ⊕ (Unit ⊕ Unit) → Fin 3 :=
    Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 2))
  have he : Function.Injective e := by
    rintro (⟨⟩ | ⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩ | ⟨⟩) h <;> simp_all [e]
  let ψ : Polynomial K ⊗[K] (Polynomial K ⊗[K] Polynomial K) ≃ₐ[K]
      MvPolynomial (Unit ⊕ (Unit ⊕ Unit)) K :=
    (Algebra.TensorProduct.congr U ((Algebra.TensorProduct.congr U U).trans
      (MvPolynomial.tensorEquivSum K Unit Unit K))).trans
      (MvPolynomial.tensorEquivSum K Unit (Unit ⊕ Unit) K)
  have h : Algebra.TensorProduct.productMap (ev (K := K) (n := 3) 0)
      (Algebra.TensorProduct.productMap (ev 1) (ev 2)) =
      (IsScalarTower.toAlgHom K (MvPolynomial (Fin 3) K) _).comp
        ((MvPolynomial.rename e).comp ψ.toAlgHom) := by
    ext <;> simp [ψ, e]
  rw [h]
  exact (IsFractionRing.injective _ _).comp
    ((MvPolynomial.rename_injective e he).comp ψ.injective)

variable {a : Type*} [LieRing a] [LieAlgebra K a]

local notation "P" => Polynomial K
local notation "F₃" => FractionRing (MvPolynomial (Fin 3) K)

/-- The embedding `a[u]^⊗3 → K(u₁, u₂, u₃) ⊗ a^⊗3`,
`(p ⊗ x) ⊗ (q ⊗ y) ⊗ (s ⊗ z) ↦ p(u₁) q(u₂) s(u₃) ⊗ x ⊗ y ⊗ z`. -/
def ι₃ : (P ⊗[K] a) ⊗[K] ((P ⊗[K] a) ⊗[K] (P ⊗[K] a)) →ₗ[K] F₃ ⊗[K] (a ⊗[K] (a ⊗[K] a)) :=
  (Algebra.TensorProduct.productMap (ev 0)
      (Algebra.TensorProduct.productMap (ev 1) (ev 2))).toLinearMap.rTensor _ ∘ₗ
    (TensorProduct.tensorTensorTensorComm K P a (P ⊗[K] P) (a ⊗[K] a)).toLinearMap ∘ₗ
    ((TensorProduct.tensorTensorTensorComm K P a P a).toLinearMap.lTensor _)

theorem ι₃_tmul (p q s : P) (x y z : a) :
    ι₃ ((p ⊗ₜ[K] x) ⊗ₜ[K] ((q ⊗ₜ[K] y) ⊗ₜ[K] (s ⊗ₜ[K] z))) =
      (ev 0 p * (ev 1 q * ev 2 s)) ⊗ₜ[K] (x ⊗ₜ[K] (y ⊗ₜ[K] z)) := by
  simp [ι₃]

theorem ι₃_injective : Function.Injective (ι₃ (K := K) (a := a)) := by
  unfold ι₃
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe]
  exact (Module.Flat.rTensor_preserves_injective_linearMap _ productMap₃_injective).comp
    ((LinearEquiv.injective _).comp
      (Module.Flat.lTensor_preserves_injective_linearMap _ (LinearEquiv.injective _)))

theorem spectralOfPolynomial_tmul (p q : P) (x y : a) :
    LieAlgebra.spectralOfPolynomial K ((p ⊗ₜ[K] x) ⊗ₜ[K] (q ⊗ₜ[K] y)) =
      (ev 0 p * ev 1 q) ⊗ₜ[K] (x ⊗ₜ[K] y) := by
  simp [LieAlgebra.spectralOfPolynomial]

theorem spectralOfPolynomial_injective :
    Function.Injective (LieAlgebra.spectralOfPolynomial K (a := a)) := by
  unfold LieAlgebra.spectralOfPolynomial
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe]
  exact (Module.Flat.rTensor_preserves_injective_linearMap _ productMap₂_injective).comp
    (LinearEquiv.injective _)

/-- A substitution `(u, v) ↦ (u_{f 0}, u_{f 1})` on the coefficients. -/
abbrev sub (f : Fin 2 ↪ Fin 3) :
    FractionRing (MvPolynomial (Fin 2) K) ⊗[K] (a ⊗[K] a) →ₗ[K] F₃ ⊗[K] (a ⊗[K] a) :=
  (MvPolynomial.renameFractionRing K f).toLinearMap.rTensor (a ⊗[K] a)

theorem ι₃_comp_term₁ :
    ι₃ ∘ₗ ((LieModule.toModuleHom K (P ⊗[K] a) (P ⊗[K] a) :
        (P ⊗[K] a) ⊗[K] (P ⊗[K] a) →ₗ[K] P ⊗[K] a).rTensor ((P ⊗[K] a) ⊗[K] (P ⊗[K] a)) ∘ₗ
      (TensorProduct.tensorTensorTensorComm K (P ⊗[K] a) (P ⊗[K] a) (P ⊗[K] a)
        (P ⊗[K] a)).toLinearMap) =
    TensorProduct.map (LinearMap.mul' K F₃)
        ((LieModule.toModuleHom K a a : a ⊗[K] a →ₗ[K] a).rTensor (a ⊗[K] a) ∘ₗ
          (TensorProduct.tensorTensorTensorComm K a a a a).toLinearMap) ∘ₗ
      (TensorProduct.tensorTensorTensorComm K F₃ (a ⊗[K] a) F₃ (a ⊗[K] a)).toLinearMap ∘ₗ
      TensorProduct.map (sub ⟨![0, 1], by decide⟩ ∘ₗ LieAlgebra.spectralOfPolynomial K)
        (sub ⟨![0, 2], by decide⟩ ∘ₗ LieAlgebra.spectralOfPolynomial K) := by
  ext p x q y p' x' q' y'
  simp [ι₃_tmul, spectralOfPolynomial_tmul, LieModule.toModuleHom_apply,
    LieAlgebra.ExtendScalars.bracket_tmul, renameFractionRing_algebraMap]
  congr 1
  ring

theorem ι₃_comp_term₂ :
    ι₃ ∘ₗ (((LieModule.toModuleHom K (P ⊗[K] a) (P ⊗[K] a) :
        (P ⊗[K] a) ⊗[K] (P ⊗[K] a) →ₗ[K] P ⊗[K] a).rTensor (P ⊗[K] a)).lTensor (P ⊗[K] a) ∘ₗ
      (TensorProduct.assoc K (P ⊗[K] a) (P ⊗[K] a) (P ⊗[K] a)).symm.toLinearMap.lTensor
        (P ⊗[K] a) ∘ₗ
      (TensorProduct.assoc K (P ⊗[K] a) (P ⊗[K] a) ((P ⊗[K] a) ⊗[K] (P ⊗[K] a))).toLinearMap) =
    TensorProduct.map (LinearMap.mul' K F₃)
        (((LieModule.toModuleHom K a a : a ⊗[K] a →ₗ[K] a).rTensor a).lTensor a ∘ₗ
          (TensorProduct.assoc K a a a).symm.toLinearMap.lTensor a ∘ₗ
          (TensorProduct.assoc K a a (a ⊗[K] a)).toLinearMap) ∘ₗ
      (TensorProduct.tensorTensorTensorComm K F₃ (a ⊗[K] a) F₃ (a ⊗[K] a)).toLinearMap ∘ₗ
      TensorProduct.map (sub ⟨![0, 1], by decide⟩ ∘ₗ LieAlgebra.spectralOfPolynomial K)
        (sub ⟨![1, 2], by decide⟩ ∘ₗ LieAlgebra.spectralOfPolynomial K) := by
  ext p x q y p' x' q' y'
  simp [ι₃_tmul, spectralOfPolynomial_tmul, LieModule.toModuleHom_apply,
    LieAlgebra.ExtendScalars.bracket_tmul, renameFractionRing_algebraMap]
  congr 1
  ring

theorem ι₃_comp_term₃ :
    ι₃ ∘ₗ ((TensorProduct.assoc K (P ⊗[K] a) (P ⊗[K] a) (P ⊗[K] a)).toLinearMap ∘ₗ
      (LieModule.toModuleHom K (P ⊗[K] a) (P ⊗[K] a) :
        (P ⊗[K] a) ⊗[K] (P ⊗[K] a) →ₗ[K] P ⊗[K] a).lTensor ((P ⊗[K] a) ⊗[K] (P ⊗[K] a)) ∘ₗ
      (TensorProduct.tensorTensorTensorComm K (P ⊗[K] a) (P ⊗[K] a) (P ⊗[K] a)
        (P ⊗[K] a)).toLinearMap) =
    TensorProduct.map (LinearMap.mul' K F₃)
        ((TensorProduct.assoc K a a a).toLinearMap ∘ₗ
          (LieModule.toModuleHom K a a : a ⊗[K] a →ₗ[K] a).lTensor (a ⊗[K] a) ∘ₗ
          (TensorProduct.tensorTensorTensorComm K a a a a).toLinearMap) ∘ₗ
      (TensorProduct.tensorTensorTensorComm K F₃ (a ⊗[K] a) F₃ (a ⊗[K] a)).toLinearMap ∘ₗ
      TensorProduct.map (sub ⟨![0, 2], by decide⟩ ∘ₗ LieAlgebra.spectralOfPolynomial K)
        (sub ⟨![1, 2], by decide⟩ ∘ₗ LieAlgebra.spectralOfPolynomial K) := by
  ext p x q y p' x' q' y'
  simp [ι₃_tmul, spectralOfPolynomial_tmul, LieModule.toModuleHom_apply,
    LieAlgebra.ExtendScalars.bracket_tmul, renameFractionRing_algebraMap]
  congr 1
  ring

/-- `ι₃` carries the polynomial Yang–Baxter expression in `a[u]^⊗3` to the left-hand side
of the equation for the embedded rational function. -/
theorem ι₃_classicalYangBaxter (r : (P ⊗[K] a) ⊗[K] (P ⊗[K] a)) :
    ι₃ (LieAlgebra.classicalYangBaxter K r) =
      LieAlgebra.spectralClassicalYangBaxter K (LieAlgebra.spectralOfPolynomial K r) := by
  unfold LieAlgebra.classicalYangBaxter LieAlgebra.spectralClassicalYangBaxter
  simp only [LinearMap.add_apply, map_add]
  rw [← LinearMap.comp_apply (f := ι₃), ← LinearMap.comp_apply (f := ι₃),
    ← LinearMap.comp_apply (f := ι₃), ι₃_comp_term₁, ι₃_comp_term₂, ι₃_comp_term₃]
  rfl

/-- The flip of `a[u] ⊗ a[u]` is the flip of `a ⊗ a` together with `u ↔ v`. -/
theorem spectralOfPolynomial_comm (r : (P ⊗[K] a) ⊗[K] (P ⊗[K] a)) :
    LieAlgebra.spectralOfPolynomial K (TensorProduct.comm K _ _ r) =
      TensorProduct.map (MvPolynomial.renameFractionRing K ⟨![1, 0], by decide⟩).toLinearMap
        (TensorProduct.comm K a a).toLinearMap (LieAlgebra.spectralOfPolynomial K r) := by
  have h : LieAlgebra.spectralOfPolynomial K ∘ₗ
      (TensorProduct.comm K (P ⊗[K] a) (P ⊗[K] a)).toLinearMap =
      TensorProduct.map (MvPolynomial.renameFractionRing K ⟨![1, 0], by decide⟩).toLinearMap
        (TensorProduct.comm K a a).toLinearMap ∘ₗ LieAlgebra.spectralOfPolynomial K := by
    ext p x q y
    simp [spectralOfPolynomial_tmul, renameFractionRing_algebraMap, mul_comm]
  exact LinearMap.congr_fun h r

end Rational

end RMatrixSanity

namespace LieAlgebra

open RMatrixSanity RMatrixSanity.Aff

/-- Agreement: a polynomial `r(u, v) ∈ a[u] ⊗ a[u]` solves the CYBE with spectral parameter as a
rational function exactly when it solves the CYBE of the Lie algebra `a[u]` (over any field `K`, any
Lie algebra `a`).
Catalogue: qt-def-classical-yang-baxter-equation-with-spectral-parameter. -/
theorem isSpectralClassicalYangBaxter_spectralOfPolynomial_iff {K : Type*} [Field K] {a : Type*}
    [LieRing a] [LieAlgebra K a] (r : (Polynomial K ⊗[K] a) ⊗[K] (Polynomial K ⊗[K] a)) :
    IsSpectralClassicalYangBaxter K (spectralOfPolynomial K r) ↔ IsClassicalYangBaxter K r := by
  unfold IsSpectralClassicalYangBaxter IsClassicalYangBaxter
  rw [← ι₃_classicalYangBaxter, ← map_zero ι₃]
  exact ι₃_injective.eq_iff

/-- Agreement: a polynomial `r(u, v) ∈ a[u] ⊗ a[u]` is unitary as a rational function exactly when
it is skew. -/
theorem isSpectralUnitary_spectralOfPolynomial_iff {K : Type*} [Field K] {a : Type*}
    [LieRing a] [LieAlgebra K a] (r : (Polynomial K ⊗[K] a) ⊗[K] (Polynomial K ⊗[K] a)) :
    ComplementaryLemmas.IsSpectralUnitary K (spectralOfPolynomial K r) ↔
      TensorProduct.comm K _ _ r = -r := by
  unfold ComplementaryLemmas.IsSpectralUnitary
  rw [← spectralOfPolynomial_comm, ← map_neg]
  exact spectralOfPolynomial_injective.eq_iff

/-- Instance: `f(u, v) x ⊗ x` solves the CYBE with spectral parameter for every rational function
`f`, the constant `1` and the function `1 / (u - v)` with a pole at `u = v` among them: every
bracket is `⁅x, x⁆ = 0`.
Catalogue: qt-def-classical-yang-baxter-equation-with-spectral-parameter. -/
theorem isSpectralClassicalYangBaxter_tmul_self {K : Type*} [Field K] {a : Type*} [LieRing a]
    [LieAlgebra K a] (f : FractionRing (MvPolynomial (Fin 2) K)) (x : a) :
    IsSpectralClassicalYangBaxter K (f ⊗ₜ[K] (x ⊗ₜ[K] x)) := by
  simp [IsSpectralClassicalYangBaxter, spectralClassicalYangBaxter, LieModule.toModuleHom_apply]

/-- Instance (non-polynomial): `r(u, v) = x ⊗ x / (u - v)` is unitary, since exchanging `u` and `v`
negates `1 / (u - v)`. -/
theorem isSpectralUnitary_invSub {K : Type*} [Field K] {a : Type*} [LieRing a]
    [LieAlgebra K a] (x : a) :
    ComplementaryLemmas.IsSpectralUnitary K (invSub (K := K) ⊗ₜ[K] (x ⊗ₜ[K] x)) := by
  simp only [ComplementaryLemmas.IsSpectralUnitary, TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
    LinearEquiv.coe_coe, TensorProduct.comm_tmul, invSub, map_inv₀, renameFractionRing_algebraMap,
    map_sub, MvPolynomial.rename_X, Function.Embedding.coeFn_mk, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rw [← TensorProduct.neg_tmul, ← inv_neg, neg_sub]

/-- Non-instance (through the agreement): `u x ⊗ y - v y ⊗ x ∈ 𝔞𝔣𝔣(1)[u] ⊗ 𝔞𝔣𝔣(1)[u]`, read as a
rational function, violates the equation.
Catalogue: qt-def-classical-yang-baxter-equation-with-spectral-parameter. -/
theorem not_isSpectralClassicalYangBaxter_twist :
    ¬ IsSpectralClassicalYangBaxter ℚ (spectralOfPolynomial ℚ (ux ⊗ₜ[ℚ] cy - cy ⊗ₜ[ℚ] ux)) := by
  rw [isSpectralClassicalYangBaxter_spectralOfPolynomial_iff]
  exact not_isClassicalYangBaxter_polynomial_twist

/-- Instance: `u x ⊗ x`, read as a rational function, solves the equation and is not unitary: the
equation does not contain unitarity. -/
theorem isSpectralClassicalYangBaxter_not_isSpectralUnitary :
    IsSpectralClassicalYangBaxter ℚ (spectralOfPolynomial ℚ (ux ⊗ₜ[ℚ] cx)) ∧
      ¬ ComplementaryLemmas.IsSpectralUnitary ℚ (spectralOfPolynomial ℚ (ux ⊗ₜ[ℚ] cx)) := by
  rw [isSpectralClassicalYangBaxter_spectralOfPolynomial_iff,
    isSpectralUnitary_spectralOfPolynomial_iff]
  exact ⟨isClassicalYangBaxter_polynomial_tmul, comm_tmul_ne_neg⟩

end LieAlgebra

namespace LieAlgebra

/-- Degenerate case: in an abelian Lie algebra, with `n₊ = n₋ = 0` and `𝔥 = g`, the r-element is
`½ t`.
Catalogue: qt-con-quasitriangular-r-element-for-a-finite-dimensional-kac-moody. -/
theorem kacMoodyRMatrix_bot_top {K : Type u} {g : Type*} [Field K] [CharZero K] [LieRing g]
    [LieAlgebra K g] [FiniteDimensional K g] (B : LinearMap.BilinForm K g) (hB : B.Nondegenerate)
    (h : AdditionalLemmas.IsTriangularDecomposition B ⊥ ⊤ ⊥) :
    kacMoodyRMatrix B hB ⊥ ⊤ ⊥ h = (2 : K)⁻¹ • B.casimirTensor hB := by
  have hp : (⊥ : LieSubalgebra K g).toSubmodule.subtype ∘ₗ
      (⊥ : LieSubalgebra K g).toSubmodule.projectionOnto _ h.isCompl_nPlus = 0 :=
    LinearMap.ext fun v => (LieSubalgebra.mem_bot _).1
      ((⊥ : LieSubalgebra K g).toSubmodule.projectionOnto _ h.isCompl_nPlus v).2
  simp only [kacMoodyRMatrix, hp, sub_zero, TensorProduct.map_zero_left, TensorProduct.map_id,
    LinearMap.zero_apply, LinearMap.id_apply, zero_add]

end LieAlgebra

namespace RMatrixSanity

/-- `casimirTensor B = Σ bᵢ ⊗ bᵢ*` for any basis `b` (basis independence of the sum over
`Module.finBasis`). -/
theorem casimirTensor_eq_sum_basis {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Fintype ι] [DecidableEq ι] {B : LinearMap.BilinForm K V}
    (hB : B.Nondegenerate) (b : Module.Basis ι K V) :
    B.casimirTensor hB = ∑ i, b i ⊗ₜ[K] B.dualBasis hB b i := by
  let b' := Module.finBasis K V
  have h2 : ∀ i, B.dualBasis hB b i = ∑ j, b.repr (b' j) i • B.dualBasis hB b' j := by
    intro i
    conv_lhs => rw [← (B.dualBasis hB b').sum_repr (B.dualBasis hB b i)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [LinearMap.BilinForm.dualBasis_repr_apply]
    congr 1
    conv_lhs => rw [← b.sum_repr (b' j)]
    simp only [map_sum, map_smul, LinearMap.BilinForm.apply_dualBasis_left, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  calc B.casimirTensor hB = ∑ j, b' j ⊗ₜ[K] B.dualBasis hB b' j := rfl
    _ = ∑ j, ∑ i, b i ⊗ₜ[K] (b.repr (b' j) i • B.dualBasis hB b' j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        conv_lhs => rw [← b.sum_repr (b' j)]
        simp only [TensorProduct.sum_tmul, TensorProduct.smul_tmul]
    _ = ∑ i, b i ⊗ₜ[K] B.dualBasis hB b i := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [h2 i, TensorProduct.tmul_sum]

/-- The abelian Lie algebra structure (zero bracket) on `ℚ³`, local to this file. -/
local instance abelianLieRing : LieRing (Fin 3 → ℚ) :=
  { (inferInstance : AddCommGroup (Fin 3 → ℚ)) with
    bracket := fun _ _ => 0
    add_lie := fun _ _ _ => (add_zero 0).symm
    lie_add := fun _ _ _ => (add_zero 0).symm
    lie_self := fun _ => rfl
    leibniz_lie := fun _ _ _ => (add_zero 0).symm }

/-- The abelian Lie algebra `ℚ³` over `ℚ`. -/
local instance abelianLieAlgebra : LieAlgebra ℚ (Fin 3 → ℚ) :=
  { (inferInstance : Module ℚ (Fin 3 → ℚ)) with
    lie_smul := fun _ _ _ => (smul_zero _).symm }

/-- The standard basis vector `eᵢ` of `ℚ³`. -/
def e (i : Fin 3) : Fin 3 → ℚ := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] i

theorem e_self (i : Fin 3) : e i i = 1 := by
  fin_cases i <;> simp [e]

/-- The scalar product `3(v₀w₂ + v₂w₀) + 2v₁w₁` on `ℚ³`. -/
def form3 : LinearMap.BilinForm ℚ (Fin 3 → ℚ) :=
  (3 : ℚ) • ((LinearMap.mul ℚ ℚ).compl₁₂ (LinearMap.proj 0) (LinearMap.proj 2) +
      (LinearMap.mul ℚ ℚ).compl₁₂ (LinearMap.proj 2) (LinearMap.proj 0)) +
    (2 : ℚ) • (LinearMap.mul ℚ ℚ).compl₁₂ (LinearMap.proj 1) (LinearMap.proj 1)

theorem form3_apply (v w : Fin 3 → ℚ) :
    form3 v w = 3 * (v 0 * w 2 + v 2 * w 0) + 2 * (v 1 * w 1) := by
  simp [form3]
  ring

theorem form3_nondegenerate : form3.Nondegenerate := by
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩
  · have h₀ := hv (e 0)
    have h₁ := hv (e 1)
    have h₂ := hv (e 2)
    simp [form3_apply, e] at h₀ h₁ h₂
    funext i
    fin_cases i <;> simp [h₀, h₁, h₂]
  · have h₀ := hv (e 0)
    have h₁ := hv (e 1)
    have h₂ := hv (e 2)
    simp [form3_apply, e] at h₀ h₁ h₂
    funext i
    fin_cases i <;> simp [h₀, h₁, h₂]

/-- The line `ℚeᵢ` as a Lie subalgebra of the abelian `ℚ³`. -/
def line (i : Fin 3) : LieSubalgebra ℚ (Fin 3 → ℚ) :=
  { toSubmodule := ℚ ∙ e i
    lie_mem' := fun _ _ => (ℚ ∙ e i).zero_mem }

theorem isCompl_line (i j k : Fin 3) (hj : e j i = 0) (hk : e k i = 0)
    (hv : ∀ v : Fin 3 → ℚ, v = v i • e i + (v j • e j + v k • e k)) :
    IsCompl (line i).toSubmodule ((line j).toSubmodule ⊔ (line k).toSubmodule) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro w hw hw'
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hw
    obtain ⟨z₁, hz₁, z₂, hz₂, hz⟩ := Submodule.mem_sup.1 hw'
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hz₁
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz₂
    have := congrFun hz i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hj, hk, e_self] at this
    have ha : a = 0 := by linarith
    rw [ha, zero_smul]
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    rw [hv v]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
      (Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))

theorem isCompl_line₀ :
    IsCompl (line 0).toSubmodule ((line 1).toSubmodule ⊔ (line 2).toSubmodule) :=
  isCompl_line 0 1 2 (by simp [e]) (by simp [e])
    (fun v => funext fun l => by fin_cases l <;> simp [e])

theorem isCompl_line₂ :
    IsCompl (line 2).toSubmodule ((line 1).toSubmodule ⊔ (line 0).toSubmodule) :=
  isCompl_line 2 1 0 (by simp [e]) (by simp [e])
    (fun v => funext fun l => by fin_cases l <;> simp [e])

theorem casimirTensor_form3 : form3.casimirTensor form3_nondegenerate =
    (3 : ℚ)⁻¹ • (e 2 ⊗ₜ[ℚ] e 0) + (2 : ℚ)⁻¹ • (e 1 ⊗ₜ[ℚ] e 1) + (3 : ℚ)⁻¹ • (e 0 ⊗ₜ[ℚ] e 2) := by
  let b := Pi.basisFun ℚ (Fin 3)
  let D := form3.dualBasis form3_nondegenerate b
  have hb : ∀ i, b i = e i := fun i => funext fun j => by
    fin_cases i <;> fin_cases j <;> simp [b, e]
  have hD : ∀ k, e k = ∑ j, form3 (e k) (e j) • D j := fun k => by
    conv_lhs => rw [← D.sum_repr (e k)]
    simp only [D, LinearMap.BilinForm.dualBasis_repr_apply, hb]
  have d₀ : D 0 = (3 : ℚ)⁻¹ • e 2 := by
    rw [hD 2]; simp [Fin.sum_univ_three, form3_apply, e]
  have d₁ : D 1 = (2 : ℚ)⁻¹ • e 1 := by
    rw [hD 1]; simp [Fin.sum_univ_three, form3_apply, e]
  have d₂ : D 2 = (3 : ℚ)⁻¹ • e 0 := by
    rw [hD 0]; simp [Fin.sum_univ_three, form3_apply, e]
  rw [casimirTensor_eq_sum_basis form3_nondegenerate b, Fin.sum_univ_three]
  simp only [hb, show ∀ i, form3.dualBasis form3_nondegenerate b i = D i from fun _ => rfl,
    d₀, d₁, d₂, TensorProduct.tmul_smul]
  abel

/-- The lines `ℚe₀`, `ℚe₁`, `ℚe₂` of the abelian `ℚ³` are a triangular decomposition for
`B = 3(v₀w₂ + v₂w₀) + 2v₁w₁`. -/
theorem isTriangularDecomposition_form3 :
    AdditionalLemmas.IsTriangularDecomposition form3 (line 0) (line 1) (line 2) where
  isSymm := ⟨fun v w => by
    simp only [form3_apply]
    ring⟩
  lieInvariant _ _ _ := by
    change form3 0 _ = -form3 _ 0
    rw [map_zero, map_zero, neg_zero, LinearMap.zero_apply]
  isCompl_nPlus := isCompl_line₀
  isCompl_nMinus := isCompl_line₂
  lie_cartan _ _ _ _ := rfl
  lie_nPlus _ _ _ _ := (line 0).zero_mem
  lie_nMinus _ _ _ _ := (line 2).zero_mem
  form_nPlus x hx y hy := by
    obtain ⟨c, hc, p, hp, rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hc
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.1 hp
    simp [form3_apply, e]
  form_nMinus x hx y hy := by
    obtain ⟨c, hc, p, hp, rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hc
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.1 hp
    simp [form3_apply, e]

/-- Test (the `sl₂`-shaped example `r = e ⊗ f + ¼ h ⊗ h`, on the abelian `ℚ³` with
`B = 3(v₀w₂ + v₂w₀) + 2v₁w₁`, `n₊ = ℚe₀`, `𝔥 = ℚe₁`, `n₋ = ℚe₂`): `t = ⅓ e₂⊗e₀ + ½ e₁⊗e₁ + ⅓ e₀⊗e₂`
and `r = t₊₋ + ½ t₀ = ⅓ e₀ ⊗ e₂ + ¼ e₁ ⊗ e₁` (not `t₋₊`, and the inverse of `B`, halved on `𝔥`).
Catalogue: qt-con-quasitriangular-r-element-for-a-finite-dimensional-kac-moody. -/
theorem _root_.LieAlgebra.kacMoodyRMatrix_form3 :
    LieAlgebra.kacMoodyRMatrix form3 form3_nondegenerate (line 0) (line 1) (line 2)
      isTriangularDecomposition_form3 =
        (3 : ℚ)⁻¹ • (e 0 ⊗ₜ[ℚ] e 2) + (4 : ℚ)⁻¹ • (e 1 ⊗ₜ[ℚ] e 1) := by
  have mem : ∀ i, e i ∈ (line i).toSubmodule := fun i => Submodule.mem_span_singleton_self _
  have p₀ := Submodule.projectionOnto_apply_of_mem_left isCompl_line₀ (mem 0)
  have p₁ : (line 0).toSubmodule.projectionOnto _ isCompl_line₀ (e 1) = 0 :=
    (Submodule.projectionOnto_apply_eq_zero_iff isCompl_line₀).2
      (Submodule.mem_sup_left (mem 1))
  have p₂ : (line 0).toSubmodule.projectionOnto _ isCompl_line₀ (e 2) = 0 :=
    (Submodule.projectionOnto_apply_eq_zero_iff isCompl_line₀).2
      (Submodule.mem_sup_right (mem 2))
  have m₂ := Submodule.projectionOnto_apply_of_mem_left isCompl_line₂ (mem 2)
  have m₁ : (line 2).toSubmodule.projectionOnto _ isCompl_line₂ (e 1) = 0 :=
    (Submodule.projectionOnto_apply_eq_zero_iff isCompl_line₂).2
      (Submodule.mem_sup_left (mem 1))
  have m₀ : (line 2).toSubmodule.projectionOnto _ isCompl_line₂ (e 0) = 0 :=
    (Submodule.projectionOnto_apply_eq_zero_iff isCompl_line₂).2
      (Submodule.mem_sup_right (mem 0))
  simp only [LieAlgebra.kacMoodyRMatrix, casimirTensor_form3, map_add, map_smul,
    TensorProduct.map_tmul, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
    Submodule.subtype_apply,
    p₀, p₁, p₂, m₀, m₁, m₂, ZeroMemClass.coe_zero, sub_zero, sub_self,
    TensorProduct.tmul_zero, smul_zero, add_zero, zero_add]
  module

end RMatrixSanity

namespace LieAlgebra

open RMatrixSanity RMatrixSanity.Aff

/-- Value: the left-hand side of (10) of `r(u, v) = u x ⊗ y - v y ⊗ x ∈ 𝔞𝔣𝔣(1)[u] ⊗ 𝔞𝔣𝔣(1)[u]`,
read as a rational function, is nonzero (its term `u₁ x ⊗ y ⊗ u₃ y` has coefficient `1`); this
rules out the zero map as the value of `spectralClassicalYangBaxter`.
Catalogue: qt-def-classical-yang-baxter-equation-with-spectral-parameter. -/
theorem spectralClassicalYangBaxter_twist_ne_zero :
    spectralClassicalYangBaxter ℚ (spectralOfPolynomial ℚ (ux ⊗ₜ[ℚ] cy - cy ⊗ₜ[ℚ] ux)) ≠ 0 := by
  intro h
  rw [← ι₃_classicalYangBaxter, ← map_zero (ι₃ (K := ℚ) (a := Aff))] at h
  have h₀ := ι₃_injective h
  let F : (Polynomial ℚ ⊗[ℚ] Aff) ⊗[ℚ] ((Polynomial ℚ ⊗[ℚ] Aff) ⊗[ℚ] (Polynomial ℚ ⊗[ℚ] Aff))
      →ₗ[ℚ] ℚ :=
    TensorProduct.lift ((LinearMap.mul ℚ ℚ).compl₁₂ (coeffL 1 fstL)
      (TensorProduct.lift ((LinearMap.mul ℚ ℚ).compl₁₂ (coeffL 0 sndL) (coeffL 1 sndL))))
  have key : F (classicalYangBaxter ℚ (ux ⊗ₜ[ℚ] cy - cy ⊗ₜ[ℚ] ux)) ≠ 0 := by
    norm_num [F, classicalYangBaxter, LieModule.toModuleHom_apply, ux, cy,
      ExtendScalars.bracket_tmul, lie_x_y, lie_y_x, TensorProduct.tmul_sub,
      TensorProduct.sub_tmul]
  rw [h₀, map_zero] at key
  exact key rfl

end LieAlgebra

namespace RMatrixSanity

section KacMoody

universe v

open AdditionalLemmas LieAlgebra LieAlgebra.BelavinDrinfeld

variable {K : Type u} {g : Type v} [Field K] [CharZero K] [LieRing g] [LieAlgebra K g]
  [FiniteDimensional K g] {B : LinearMap.BilinForm K g} (hB : B.Nondegenerate)
  {nPlus cartan nMinus : LieSubalgebra K g}

omit [CharZero K] in
/-- The operator of the image of the Casimir tensor under two maps. -/
theorem tensorOperator_map_casimirTensor (hs : B.IsSymm) {f f' k : g →ₗ[K] g}
    (hf : ∀ a x, B (f a) x = B a (f' x)) :
    B.tensorOperator (TensorProduct.map f k (B.casimirTensor hB)) = k ∘ₗ f' := by
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.BilinForm.casimirTensor, map_sum, TensorProduct.map_tmul,
    LinearMap.sum_apply, LinearMap.BilinForm.tensorOperator_tmul, hf, LinearMap.comp_apply]
  conv_rhs => rw [← (B.dualBasis hB (Module.finBasis K g)).sum_repr (f' x), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, LinearMap.BilinForm.dualBasis_repr_apply, hs.eq]

omit [CharZero K] [FiniteDimensional K g] in
/-- The two projections of a decomposition. -/
theorem projections_apply (h : IsTriangularDecomposition B nPlus cartan nMinus) {p c m : g}
    (hp : p ∈ nPlus) (hc : c ∈ cartan) (hm : m ∈ nMinus) :
    (nPlus.toSubmodule.projectionOnto _ h.isCompl_nPlus (p + c + m) : g) = p ∧
      (nMinus.toSubmodule.projectionOnto _ h.isCompl_nMinus (p + c + m) : g) = m := by
  constructor
  · rw [add_assoc, map_add, Submodule.projectionOnto_apply_of_mem_right h.isCompl_nPlus
      (Submodule.add_mem_sup hc hm), add_zero]
    exact congrArg Subtype.val (Submodule.projectionOnto_apply_left h.isCompl_nPlus ⟨p, hp⟩)
  · rw [map_add, Submodule.projectionOnto_apply_of_mem_right h.isCompl_nMinus
      (add_comm c p ▸ Submodule.add_mem_sup hc hp), zero_add]
    exact congrArg Subtype.val (Submodule.projectionOnto_apply_left h.isCompl_nMinus ⟨m, hm⟩)

omit [CharZero K] [FiniteDimensional K g] in
/-- The form pairs `n₊` with `n₋` and `𝔥` with itself. -/
theorem form_add (h : IsTriangularDecomposition B nPlus cartan nMinus) {p c m p' c' m' : g}
    (hp : p ∈ nPlus) (hc : c ∈ cartan) (hm : m ∈ nMinus) (hp' : p' ∈ nPlus) (hc' : c' ∈ cartan)
    (hm' : m' ∈ nMinus) : B (p + c + m) (p' + c' + m') = B p m' + B c c' + B m p' := by
  have e1 : B p p' = 0 := h.form_nPlus p hp p' (Submodule.mem_sup_right hp')
  have e2 : B p c' = 0 := h.form_nPlus p hp c' (Submodule.mem_sup_left hc')
  have e3 : B c p' = 0 := (h.isSymm.eq _ _).symm.trans
    (h.form_nPlus p' hp' c (Submodule.mem_sup_left hc))
  have e4 : B c m' = 0 := (h.isSymm.eq _ _).symm.trans
    (h.form_nMinus m' hm' c (Submodule.mem_sup_left hc))
  have e5 : B m c' = 0 := h.form_nMinus m hm c' (Submodule.mem_sup_left hc')
  have e6 : B m m' = 0 := h.form_nMinus m hm m' (Submodule.mem_sup_right hm')
  simp only [map_add, LinearMap.add_apply, e1, e2, e3, e4, e5, e6]
  ring

omit [CharZero K] [FiniteDimensional K g] in
/-- Every element is the sum of its three components. -/
theorem exists_components (h : IsTriangularDecomposition B nPlus cartan nMinus) (x : g) :
    ∃ p ∈ nPlus, ∃ c ∈ cartan, ∃ m ∈ nMinus, p + c + m = x := by
  obtain ⟨p, hp, y, hy, rfl⟩ := Submodule.mem_sup.1
    (h.isCompl_nPlus.codisjoint.eq_top ▸ Submodule.mem_top : x ∈ nPlus.toSubmodule ⊔ _)
  obtain ⟨c, hc, m, hm, rfl⟩ := Submodule.mem_sup.1 hy
  exact ⟨p, hp, c, hc, m, hm, add_assoc p c m⟩

omit [CharZero K] in
/-- The operator of the r-element is `1` on `n₋`, `½` on `𝔥` and `0` on `n₊`. -/
theorem tensorOperator_kacMoodyRMatrix (h : IsTriangularDecomposition B nPlus cartan nMinus)
    {p c m : g} (hp : p ∈ nPlus) (hc : c ∈ cartan) (hm : m ∈ nMinus) :
    B.tensorOperator (kacMoodyRMatrix B hB nPlus cartan nMinus h) (p + c + m) =
      (2 : K)⁻¹ • c + m := by
  let πp : g →ₗ[K] g :=
    nPlus.toSubmodule.subtype ∘ₗ nPlus.toSubmodule.projectionOnto _ h.isCompl_nPlus
  let πm : g →ₗ[K] g :=
    nMinus.toSubmodule.subtype ∘ₗ nMinus.toSubmodule.projectionOnto _ h.isCompl_nMinus
  let π₀ : g →ₗ[K] g := LinearMap.id - πp - πm
  have hv {p c m : g} (hp : p ∈ nPlus) (hc : c ∈ cartan) (hm : m ∈ nMinus) :
      πp (p + c + m) = p ∧ πm (p + c + m) = m ∧ π₀ (p + c + m) = c := by
    obtain ⟨h₁, h₂⟩ := projections_apply h hp hc hm
    refine ⟨h₁, h₂, ?_⟩
    change p + c + m - πp (p + c + m) - πm (p + c + m) = c
    rw [show πp (p + c + m) = p from h₁, show πm (p + c + m) = m from h₂]
    module
  have hadj (a x : g) : B (πp a) x = B a (πm x) ∧ B (π₀ a) x = B a (π₀ x) := by
    obtain ⟨p, hp, c, hc, m, hm, rfl⟩ := exists_components h a
    obtain ⟨p', hp', c', hc', m', hm', rfl⟩ := exists_components h x
    obtain ⟨h₁, -, h₂⟩ := hv hp hc hm
    obtain ⟨-, h₃, h₄⟩ := hv hp' hc' hm'
    have e₁ := form_add h hp cartan.zero_mem nMinus.zero_mem hp' hc' hm'
    have e₂ := form_add h hp hc hm nPlus.zero_mem cartan.zero_mem hm'
    have e₃ := form_add h nPlus.zero_mem hc nMinus.zero_mem hp' hc' hm'
    have e₄ := form_add h hp hc hm nPlus.zero_mem hc' nMinus.zero_mem
    simp only [add_zero, zero_add, map_zero, LinearMap.zero_apply] at e₁ e₂ e₃ e₄
    rw [h₁, h₂, h₃, h₄, e₁, e₂, e₃, e₄]
    exact ⟨rfl, rfl⟩
  have hop : B.tensorOperator (kacMoodyRMatrix B hB nPlus cartan nMinus h) =
      πm ∘ₗ πm + (2 : K)⁻¹ • π₀ ∘ₗ π₀ := by
    change B.tensorOperator (TensorProduct.map πp πm (B.casimirTensor hB) +
      (2 : K)⁻¹ • TensorProduct.map π₀ π₀ (B.casimirTensor hB)) = _
    rw [map_add, map_smul,
      tensorOperator_map_casimirTensor hB h.isSymm fun a x => (hadj a x).1,
      tensorOperator_map_casimirTensor hB h.isSymm fun a x => (hadj a x).2]
  obtain ⟨-, h₁, h₂⟩ := hv hp hc hm
  have h₃ := (hv nPlus.zero_mem cartan.zero_mem hm).2.1
  have h₄ := (hv nPlus.zero_mem hc nMinus.zero_mem).2.2
  simp only [zero_add, add_zero] at h₃ h₄
  rw [hop]
  change πm (πm (p + c + m)) + (2 : K)⁻¹ • π₀ (π₀ (p + c + m)) = _
  rw [h₁, h₂, h₃, h₄, add_comm]

/-- **The r-element solves the classical Yang–Baxter equation**, and it adds up with its flip to
the Casimir tensor. -/
theorem isClassicalYangBaxter_kacMoodyRMatrix
    (h : IsTriangularDecomposition B nPlus cartan nMinus) :
    IsClassicalYangBaxter K (kacMoodyRMatrix B hB nPlus cartan nMinus h) ∧
      kacMoodyRMatrix B hB nPlus cartan nMinus h +
        TensorProduct.comm K g g (kacMoodyRMatrix B hB nPlus cartan nMinus h) =
          casimirTensor B := by
  rw [isClassicalYangBaxter_and_iff hB h.isSymm h.lieInvariant]
  refine ⟨fun x y => ?_, fun x y => ?_⟩ <;>
    obtain ⟨p, hp, c, hc, m, hm, rfl⟩ := exists_components h x <;>
    obtain ⟨p', hp', c', hc', m', hm', rfl⟩ := exists_components h y <;>
    rw [tensorOperator_kacMoodyRMatrix hB h hp hc hm,
      tensorOperator_kacMoodyRMatrix hB h hp' hc' hm']
  · have hcc : ⁅c, c'⁆ = 0 := h.lie_cartan c hc c' hc'
    have hpc : ⁅p, c'⁆ ∈ nPlus := lie_skew p c' ▸ neg_mem (h.lie_nPlus c' hc' p hp)
    have hmc : ⁅m, c'⁆ ∈ nMinus := lie_skew m c' ▸ neg_mem (h.lie_nMinus c' hc' m hm)
    have key := tensorOperator_kacMoodyRMatrix hB h
      (p := -(2 : K)⁻¹ • ⁅c, p'⁆ + -(2 : K)⁻¹ • ⁅p, c'⁆ + -⁅p, p'⁆) (c := 0)
      (m := ⁅m, m'⁆ + (2 : K)⁻¹ • ⁅m, c'⁆ + (2 : K)⁻¹ • ⁅c, m'⁆)
      (add_mem (add_mem (nPlus.smul_mem _ (h.lie_nPlus c hc p' hp')) (nPlus.smul_mem _ hpc))
        (neg_mem (nPlus.lie_mem hp hp'))) cartan.zero_mem
      (add_mem (add_mem (nMinus.lie_mem hm hm') (nMinus.smul_mem _ hmc))
        (nMinus.smul_mem _ (h.lie_nMinus c hc m' hm')))
    rw [smul_zero, zero_add] at key
    refine Eq.trans ?_ (key.symm.trans (congrArg _ ?_))
    · simp only [lie_add, add_lie, lie_smul, smul_lie, hcc, smul_zero]
      module
    · simp only [lie_add, add_lie, lie_smul, smul_lie, hcc, smul_zero]
      module
  · have e₁ := form_add h nPlus.zero_mem (cartan.smul_mem (2 : K)⁻¹ hc) hm hp' hc' hm'
    have e₂ := form_add h hp hc hm nPlus.zero_mem (cartan.smul_mem (2 : K)⁻¹ hc') hm'
    rw [zero_add] at e₁ e₂
    rw [e₁, e₂, form_add h hp hc hm hp' hc' hm']
    simp only [map_zero, map_smul, LinearMap.zero_apply, LinearMap.smul_apply, smul_eq_mul]
    ring

end KacMoody

section SlTwo

open LieAlgebra AdditionalLemmas

/-- The Lie algebra `sl₂(ℚ)` in the coordinates of `e`, `h` and `f`. -/
def Sl2 : Type := Fin 3 → ℚ

namespace Sl2

local instance : AddCommGroup Sl2 := inferInstanceAs (AddCommGroup (Fin 3 → ℚ))

local instance : Module ℚ Sl2 := inferInstanceAs (Module ℚ (Fin 3 → ℚ))

local instance : FiniteDimensional ℚ Sl2 := inferInstanceAs (FiniteDimensional ℚ (Fin 3 → ℚ))

theorem add_coord (x y : Sl2) (i : Fin 3) : (x + y) i = x i + y i := rfl

theorem smul_coord (c : ℚ) (y : Sl2) (i : Fin 3) : (c • y) i = c * y i := rfl

theorem zero_coord (i : Fin 3) : (0 : Sl2) i = 0 := rfl

@[local ext]
theorem ext {x y : Sl2} (h₀ : x 0 = y 0) (h₁ : x 1 = y 1) (h₂ : x 2 = y 2) : x = y := by
  funext i
  fin_cases i <;> assumption

/-- The element `a e + b h + c f`. -/
def mk (a b c : ℚ) : Sl2 := ![a, b, c]

theorem mk_zero (a b c : ℚ) : mk a b c 0 = a := rfl

theorem mk_one (a b c : ℚ) : mk a b c 1 = b := rfl

theorem mk_two (a b c : ℚ) : mk a b c 2 = c := rfl

local instance : LieRing Sl2 where
  bracket x y :=
    mk (2 * (x 1 * y 0 - x 0 * y 1)) (x 0 * y 2 - x 2 * y 0) (-2 * (x 1 * y 2 - x 2 * y 1))
  add_lie x y z := by
    ext <;> simp only [mk_zero, mk_one, mk_two, add_coord] <;> ring
  lie_add x y z := by
    ext <;> simp only [mk_zero, mk_one, mk_two, add_coord] <;> ring
  lie_self x := by
    ext <;> simp only [mk_zero, mk_one, mk_two, zero_coord] <;> ring
  leibniz_lie x y z := by
    ext <;> simp only [mk_zero, mk_one, mk_two, add_coord] <;> ring

theorem lie_eq (x y : Sl2) : ⁅x, y⁆ =
    mk (2 * (x 1 * y 0 - x 0 * y 1)) (x 0 * y 2 - x 2 * y 0) (-2 * (x 1 * y 2 - x 2 * y 1)) :=
  rfl

local instance : LieAlgebra ℚ Sl2 where
  lie_smul c x y := by
    ext <;> simp only [lie_eq, mk_zero, mk_one, mk_two, smul_coord] <;> ring

/-- The relations of `sl₂`: `[h, e] = 2 e`, `[h, f] = -2 f` and `[e, f] = h`. -/
theorem relations : ⁅mk 0 1 0, mk 1 0 0⁆ = (2 : ℚ) • mk 1 0 0 ∧
    ⁅mk 0 1 0, mk 0 0 1⁆ = (-2 : ℚ) • mk 0 0 1 ∧ ⁅mk 1 0 0, mk 0 0 1⁆ = mk 0 1 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> ext <;>
    simp only [lie_eq, mk_zero, mk_one, mk_two, smul_coord] <;> norm_num

/-- The line of the coordinate `i`. -/
def line (i : Fin 3) : LieSubalgebra ℚ Sl2 where
  carrier := {x | ∀ j, j ≠ i → x j = 0}
  add_mem' hx hy j hj := by rw [add_coord, hx j hj, hy j hj, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' c x hx j hj := by rw [smul_coord, hx j hj, mul_zero]
  lie_mem' {x y} hx hy j hj := by
    rw [lie_eq]
    fin_cases i <;> fin_cases j <;> simp_all [mk]

theorem mk_mem_line (a : ℚ) : mk a 0 0 ∈ line 0 ∧ mk 0 a 0 ∈ line 1 ∧ mk 0 0 a ∈ line 2 := by
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩ <;> fin_cases j <;> simp_all [mk]

theorem eq_add (x : Sl2) : x = mk (x 0) 0 0 + mk 0 (x 1) 0 + mk 0 0 (x 2) := by
  ext <;> simp only [add_coord, mk_zero, mk_one, mk_two] <;> ring

/-- The symmetric form with `B(e, f) = 1` and `B(h, h) = t`, which for `t = 2` is the trace form of
the matrices of size two. -/
def form (t : ℚ) : LinearMap.BilinForm ℚ Sl2 :=
  LinearMap.mk₂ ℚ (fun x y => x 0 * y 2 + t * (x 1 * y 1) + x 2 * y 0)
    (fun _ _ _ => by simp only [add_coord]; ring)
    (fun _ _ _ => by simp only [smul_coord, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [add_coord]; ring)
    (fun _ _ _ => by simp only [smul_coord, smul_eq_mul]; ring)

theorem form_apply (t : ℚ) (x y : Sl2) : form t x y = x 0 * y 2 + t * (x 1 * y 1) + x 2 * y 0 :=
  rfl

theorem form_isSymm (t : ℚ) : (form t).IsSymm :=
  ⟨fun x y => by simp only [form_apply]; ring⟩

theorem form_nondegenerate {t : ℚ} (ht : t ≠ 0) : (form t).Nondegenerate := by
  have key (x : Sl2) (hx : ∀ y, form t x y = 0) : x = 0 := by
    have h₀ := hx (mk 0 0 1)
    have h₁ := hx (mk 0 1 0)
    have h₂ := hx (mk 1 0 0)
    simp only [form_apply, mk_zero, mk_one, mk_two, mul_one, mul_zero, add_zero, zero_add,
      mul_eq_zero, ht, false_or] at h₀ h₁ h₂
    exact ext h₀ h₁ h₂
  exact ⟨key, fun x hx => key x fun y => ((form_isSymm t).eq y x).symm.trans (hx y)⟩

theorem isCompl_line {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    IsCompl (line i).toSubmodule ((line j).toSubmodule ⊔ (line k).toSubmodule) := by
  have hm (x : Sl2) (l : Fin 3) : (Pi.single l (x l) : Fin 3 → ℚ) ∈ (line l).toSubmodule :=
    fun m hm => Pi.single_eq_of_ne hm _
  refine ⟨Submodule.disjoint_def.2 fun x hx hx' => ?_, codisjoint_iff.2 (eq_top_iff.2 fun x _ => ?_)⟩
  · obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx'
    have h₀ (l : Fin 3) : (y + z) l = 0 := by
      rcases eq_or_ne l i with rfl | hl
      · rw [add_coord, hy _ hij, hz _ hik, add_zero]
      · exact hx l hl
    exact ext (h₀ 0) (h₀ 1) (h₀ 2)
  · have hx : x = (Pi.single i (x i) : Fin 3 → ℚ) +
        ((Pi.single j (x j) : Fin 3 → ℚ) + (Pi.single k (x k) : Fin 3 → ℚ)) := by
      funext l
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp_all
    rw [hx]
    exact Submodule.add_mem_sup (hm x i) (Submodule.add_mem_sup (hm x j) (hm x k))

/-- `sl₂ = ℚ e ⊕ ℚ h ⊕ ℚ f` is a triangular decomposition for the trace form. -/
theorem isTriangularDecomposition :
    IsTriangularDecomposition (form 2) (line 0) (line 1) (line 2) where
  isSymm := form_isSymm 2
  lieInvariant x y z := by
    simp only [form_apply, lie_eq, mk_zero, mk_one, mk_two]
    ring
  isCompl_nPlus := isCompl_line (by decide) (by decide) (by decide)
  isCompl_nMinus := isCompl_line (by decide) (by decide) (by decide)
  lie_cartan x hx y hy := by
    have h₁ := hx 0 (by decide)
    have h₂ := hx 2 (by decide)
    have h₃ := hy 0 (by decide)
    have h₄ := hy 2 (by decide)
    ext <;> simp only [lie_eq, mk_zero, mk_one, mk_two, zero_coord, h₁, h₂, h₃, h₄] <;> ring
  lie_nPlus x hx y hy := by
    have h₁ := hx 0 (by decide)
    have h₂ := hx 2 (by decide)
    have h₃ := hy 1 (by decide)
    have h₄ := hy 2 (by decide)
    intro j hj
    fin_cases j
    · exact (hj rfl).elim
    · change x 0 * y 2 - x 2 * y 0 = 0
      rw [h₁, h₂]
      ring
    · change -2 * (x 1 * y 2 - x 2 * y 1) = 0
      rw [h₂, h₄]
      ring
  lie_nMinus x hx y hy := by
    have h₁ := hx 0 (by decide)
    have h₂ := hx 2 (by decide)
    have h₃ := hy 0 (by decide)
    have h₄ := hy 1 (by decide)
    intro j hj
    fin_cases j
    · change 2 * (x 1 * y 0 - x 0 * y 1) = 0
      rw [h₁, h₃]
      ring
    · change x 0 * y 2 - x 2 * y 0 = 0
      rw [h₁, h₂]
      ring
    · exact (hj rfl).elim
  form_nPlus x hx y hy := by
    obtain ⟨c, hc, p, hp, rfl⟩ := Submodule.mem_sup.1 hy
    rw [form_apply, add_coord, add_coord, hx 1 (by decide), hx 2 (by decide), hc 2 (by decide),
      hp 2 (by decide)]
    ring
  form_nMinus x hx y hy := by
    obtain ⟨c, hc, m, hm, rfl⟩ := Submodule.mem_sup.1 hy
    rw [form_apply, add_coord, add_coord, add_coord, hx 0 (by decide), hx 1 (by decide),
      hc 0 (by decide), hm 0 (by decide)]
    ring

/-- **The standard r-matrix of `sl₂`**: for the trace form the r-element is `e ⊗ f + ¼ h ⊗ h`.
Catalogue: qt-con-quasitriangular-r-element-for-a-finite-dimensional-kac-moody. -/
theorem kacMoodyRMatrix_sl2 :
    kacMoodyRMatrix (form 2) (form_nondegenerate two_ne_zero) (line 0) (line 1) (line 2)
        isTriangularDecomposition =
      mk 1 0 0 ⊗ₜ mk 0 0 1 + (4 : ℚ)⁻¹ • mk 0 1 0 ⊗ₜ mk 0 1 0 := by
  have hB := form_nondegenerate (two_ne_zero (α := ℚ))
  have hbij : Function.Bijective (form 2) := (LinearMap.BilinForm.toDual (form 2) hB).bijective
  refine (LinearMap.BilinForm.tensorOperator_bijective hbij).injective (LinearMap.ext fun x => ?_)
  have h := tensorOperator_kacMoodyRMatrix hB isTriangularDecomposition
    (mk_mem_line (x 0)).1 (mk_mem_line (x 1)).2.1 (mk_mem_line (x 2)).2.2
  rw [← eq_add] at h
  rw [h, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.BilinForm.tensorOperator_tmul, LinearMap.BilinForm.tensorOperator_tmul]
  ext <;> simp only [form_apply, add_coord, smul_coord, mk_zero, mk_one, mk_two] <;> ring

/-- A symmetric nondegenerate form that is not invariant, such as the one with
`B(e, f) = B(h, h) = 1`, has no triangular decomposition.
Catalogue: qt-con-quasitriangular-r-element-for-a-finite-dimensional-kac-moody. -/
theorem not_isTriangularDecomposition (nPlus cartan nMinus : LieSubalgebra ℚ Sl2) :
    ¬ IsTriangularDecomposition (form 1) nPlus cartan nMinus := fun h => by
  have h' := h.lieInvariant (mk 1 0 0) (mk 0 1 0) (mk 0 0 1)
  simp only [form_apply, lie_eq, mk_zero, mk_one, mk_two] at h'
  norm_num at h'

end Sl2

end SlTwo

end RMatrixSanity
