import Canon.AlgebraicTopology.TQFT.FiniteGauge.Quinn
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

universe u

open CategoryTheory Set Bicategory Simplicial AlgebraicTopology

noncomputable section

namespace ClosedOrientedManifold

variable {n : ℕ} {Y₀ Y₁ : ClosedOrientedManifold.{u} n}

/-- Test (Juhász Ex. 1.12): `Q_α(W)` is the identity when `χ(W, Σ₀) = 0`. Catches the
absolute `χ(W)` in place of `χ(W, Σ₀)` and the outgoing end in place of the incoming.
Catalogue: qt-con-quinn-s-finite-total-homotopy-tqft-euler-characteristic-tqft. -/
theorem quinnMap_eq_id_of_relativeEulerChar_eq_zero (α : ℝ) (W : Cobordism Y₀ Y₁)
    (h : relativeEulerChar (range W.inclIn) = 0) :
    W.toClass.quinnMap α = LinearMap.id := by
  simp [CobordismClass.quinnMap, Cobordism.toClass, h]

/-- Characterisation (`|e^{iαχ}| = 1`): `Q_α(W)` is unitary on `ℂ`. Catches a real exponent
`e^{αχ}`.
Catalogue: qt-con-quinn-s-finite-total-homotopy-tqft-euler-characteristic-tqft. -/
theorem norm_quinnMap (α : ℝ) (f : CobordismClass Y₀ Y₁) (z : ℂ) :
    ‖f.quinnMap α z‖ = ‖z‖ := by
  induction f using Quot.ind with
  | mk W =>
    have := Complex.norm_exp_ofReal_mul_I (α * relativeEulerChar (range W.inclIn))
    push_cast at this
    simp [CobordismClass.quinnMap, this]

/-- Unfolding: on the class of a cobordism `W`, `Q_α` is the scalar `e^{iα e(W, Σ₀)}`. -/
theorem quinnMap_toClass (α : ℝ) (W : Cobordism Y₀ Y₁) :
    W.toClass.quinnMap α =
      Complex.exp (α * relativeEulerChar (range W.inclIn) * Complex.I) • LinearMap.id :=
  rfl

/-- Scalar law at `α = 0`: `Q_0(W)` is the identity on every cobordism — at this parameter the
theory is the trivial rank-one TQFT `F₁` of Juhász Cor. 1.11, so a `QuinnTQFT 0 S` would be the
degenerate theory, never a nondegenerate inhabitant.
Catalogue: qt-con-quinn-s-finite-total-homotopy-tqft-euler-characteristic-tqft. -/
theorem quinnMap_zero (W : Cobordism Y₀ Y₁) : W.toClass.quinnMap 0 = LinearMap.id := by
  rw [quinnMap_toClass]
  simp

/-- Scalar law at `α = π`: `Q_π(W) = (-1)^{e(W, Σ₀)}`, a sign.
Catches a real exponent `e^{αχ}` and the absolute `χ(W)` once a surface has `χ` odd.
Catalogue: qt-con-quinn-s-finite-total-homotopy-tqft-euler-characteristic-tqft. -/
theorem quinnMap_pi (W : Cobordism Y₀ Y₁) :
    W.toClass.quinnMap Real.pi =
      ((-1 : ℂ) ^ relativeEulerChar (range W.inclIn)) • LinearMap.id := by
  have h : ((Real.pi : ℂ) * relativeEulerChar (range W.inclIn) * Complex.I) =
      (relativeEulerChar (range W.inclIn) : ℂ) * (Real.pi * Complex.I) := by ring
  rw [quinnMap_toClass, h, Complex.exp_int_mul, Complex.exp_pi_mul_I]

/-- Periodicity (the notion's characterisation 4): `Q_{α + 2π} = Q_α`, since `e(W, Σ₀) ∈ ℤ`.
Catalogue: qt-con-quinn-s-finite-total-homotopy-tqft-euler-characteristic-tqft. -/
theorem quinnMap_add_two_pi (α : ℝ) (W : Cobordism Y₀ Y₁) :
    W.toClass.quinnMap (α + 2 * Real.pi) = W.toClass.quinnMap α := by
  have h : (((α + 2 * Real.pi : ℝ) : ℂ) * relativeEulerChar (range W.inclIn) * Complex.I) =
      (α : ℂ) * relativeEulerChar (range W.inclIn) * Complex.I +
        (relativeEulerChar (range W.inclIn) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [quinnMap_toClass, quinnMap_toClass, h, Complex.exp_add,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

variable {C : OrientedBordismCategory.{u} n} {S : DisjointUnionMonoidal C} {α : ℝ}

/-- Characterisation (functoriality of `Q_α`): in any `QuinnTQFT`, the scalar of a composite is
the product of the scalars. Catches `QuinnTQFT` with `Q_α(W)` the identity (the trivial TQFT).
Catalogue: qt-con-quinn-s-finite-total-homotopy-tqft-euler-characteristic-tqft. -/
theorem QuinnTQFT.quinnMap_comp (Q : QuinnTQFT α S) {Y₀ Y₁ Y₂ : S.Cob} (f : Y₀ ⟶ Y₁)
    (g : Y₁ ⟶ Y₂) :
    CobordismClass.quinnMap α (Y₀ := Y₀) (Y₁ := Y₂) (f ≫ g) =
      CobordismClass.quinnMap α (Y₀ := Y₁) (Y₁ := Y₂) g ∘ₗ
        CobordismClass.quinnMap α (Y₀ := Y₀) (Y₁ := Y₁) f := by
  have h : (Q.iso Y₀).inv ≫ Q.toFunctor.map (f ≫ g) ≫ (Q.iso Y₂).hom =
      ((Q.iso Y₀).inv ≫ Q.toFunctor.map f ≫ (Q.iso Y₁).hom) ≫
        ((Q.iso Y₁).inv ≫ Q.toFunctor.map g ≫ (Q.iso Y₂).hom) := by
    simp
  rw [Q.map_eq (f ≫ g), Q.map_eq f, Q.map_eq g] at h
  simpa using congrArg ModuleCat.Hom.hom h

/-- Characterisation (`Q_α(Σ × I) = id`): in any `QuinnTQFT` the scalar of an identity is `1`.
Catches the trivial TQFT in place of Quinn's scalars.
Catalogue: qt-con-quinn-s-finite-total-homotopy-tqft-euler-characteristic-tqft. -/
theorem QuinnTQFT.quinnMap_id (Q : QuinnTQFT α S) (Y : S.Cob) :
    CobordismClass.quinnMap α (Y₀ := Y) (Y₁ := Y) (𝟙 Y) = LinearMap.id := by
  have h1 : (Q.iso Y).inv ≫ Q.toFunctor.map (𝟙 Y) ≫ (Q.iso Y).hom = 𝟙 _ := by simp
  exact congrArg ModuleCat.Hom.hom ((Q.map_eq (𝟙 Y)).symm.trans h1)

end ClosedOrientedManifold

namespace SSet.BaseChange

attribute [local instance] SSet.homCategoryQCat

/-- Helper (bicategory algebra): the adjunct of `ν` under `homEquiv₂`, whiskered by the left
adjoint and followed by the counit, is `ν`. -/
private theorem homEquiv₂_leftUnitor_whiskerRight_counit {B : Type*} [Bicategory B] {a b : B}
    {l : b ⟶ a} {r : a ⟶ b} (adj : Bicategory.Adjunction l r) {g : a ⟶ b} (ν : g ≫ l ⟶ 𝟙 a) :
    (adj.homEquiv₂ ν ≫ (λ_ r).hom) ▷ l ≫ adj.counit = ν := by
  conv_rhs => rw [← adj.homEquiv₂.symm_apply_apply ν]
  rw [Adjunction.homEquiv₂_symm_apply, comp_whiskerRight, Category.assoc]
  congr 1
  rw [leftUnitor_whiskerRight, Category.assoc, ← leftUnitor_naturality, unitors_equal]

variable {C X : SSet.{u}} {q : C ⟶ X} [InnerFibration q] (D : BaseChange q)

/-- Characterisation (HA Rem. 6.1.6.25 with HL Rem. 4.1.12): `f^* Nm_f` followed by the counit of
`f^* ⊣ f_*` is `ν_f` at level 2 (built from `μ_δ` at level 1). Catches `ν_f` taken at the least
admissible level.
Catalogue: qt-con-iterating-the-norm-map-construction-to-finite-2-groupoids. -/
theorem iteratedNormMap_whiskerRight_counit {x y : X _⦋0⦌} (f : Edge x y)
    (hf : D.IsWeaklyNAmbidextrous 2 f) {fStar : fiberQCat q x ⟶ fiberQCat q y}
    (A : Bicategory.Adjunction (D.adj f).pull fStar) :
    D.iteratedNormMap f hf A ▷ (D.adj f).pull ≫ A.counit =
      (D.counitAux ((2 : ℤ) + 1).toNat f).get hf.2 :=
  homEquiv₂_leftUnitor_whiskerRight_counit A _

/-- Agreement with `SSet.BaseChange.normMap`: when 2 is the least level at which `f` is weakly
ambidextrous, the iterated norm map is the norm map of the earlier module.
Catalogue: qt-con-iterating-the-norm-map-construction-to-finite-2-groupoids. -/
theorem iteratedNormMap_eq_normMap {x y : X _⦋0⦌} (f : Edge x y)
    (hf : D.IsWeaklyNAmbidextrous 2 f) (hmin : ∀ k < 3, D.counitAux k f = none)
    {fStar : fiberQCat q x ⟶ fiberQCat q y} (A : Bicategory.Adjunction (D.adj f).pull fStar) :
    D.iteratedNormMap f hf A = D.normMap f ⟨2, hf⟩ A := by
  have key : ∀ (k k' : ℕ), k = k' → ∀ (hk : (D.counitAux k f).isSome)
      (hk' : (D.counitAux k' f).isSome), (D.counitAux k f).get hk = (D.counitAux k' f).get hk' := by
    rintro k _ rfl _ _; rfl
  have hfind : ∀ h : ∃ k, (D.counitAux k f).isSome, Nat.find h = ((2 : ℤ) + 1).toNat := fun h =>
    (Nat.find_eq_iff h).2 ⟨hf.2, fun m hm => by simp [hmin m (by omega)]⟩
  have hnu : D.nu f ⟨2, hf⟩ = (D.counitAux ((2 : ℤ) + 1).toNat f).get hf.2 :=
    key _ _ (hfind _) _ _
  unfold iteratedNormMap BaseChange.normMap
  rw [hnu]

end SSet.BaseChange

