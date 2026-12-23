/-
Tests for the composite of symmetric monoidal homomorphism data: its values, the chaotic
bicategory of a monoid, the double delooping of `ℤ/4`, the skeletal 2-category on `ℤ/2` with
varying 1-cells, the thin bicategories of ordered
commutative monoids, and braided functors between symmetric monoidal categories.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricComposite
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricIdentity
import Canon.CategoryTheory.Bicategory.Transformation
import Canon.Lemmas.Bicategory.ChaoticShift
import Canon.Lemmas.Bicategory.ChaoticSymmetricHomData
import Canon.Lemmas.Bicategory.CounitUnique
import Canon.Lemmas.Bicategory.DeloopFourExt
import Canon.Lemmas.Bicategory.ThinSymmetric
import Canon.Lemmas.Bicategory.LocallyDiscreteMonoidal
import Canon.Lemmas.Bicategory.TensorComparisonModels
import Mathlib.Algebra.Order.Monoid.Prod

namespace SymBicatComp.Sanity

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃ u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

section CompositeValues

variable {X : SymmetricMonoidalBicat.{w₁, v₁, u₁}} {Y : SymmetricMonoidalBicat.{w₂, v₂, u₂}}
  {Z : SymmetricMonoidalBicat.{w₃, v₃, u₃}} (H : SymmetricMonoidalHomomorphismData X.str Y.str)
  (K : SymmetricMonoidalHomomorphismData Y.str Z.str)

/-- The underlying homomorphism of the composite data is the composite of the underlying
homomorphisms, `H` first and `K` second. -/
theorem compData_toPseudofunctor :
    (compositeData H K).toPseudofunctor = H.toPseudofunctor.comp K.toPseudofunctor :=
  rfl

/-- The comparison `χ` of the composite data is `compChi`. -/
theorem compData_χ :
    (compositeData H K).χ = compChi H.χ K.χ :=
  rfl

/-- The unit comparison `ι` of the composite data is `ι_K` followed by `K(ι_H)`. -/
theorem compData_ι_hom : (compositeData H K).ι.hom = K.ι.hom ≫ K.map H.ι.hom :=
  rfl

/-- The adjoint inverse of the unit comparison of the composite data is `K(ι•_H)` followed by
`ι•_K`. -/
theorem compData_ι_inv : (compositeData H K).ι.inv = K.map H.ι.inv ≫ K.ι.inv :=
  rfl

/-- The unit comparison of the composite data is `MonoidalHomomorphismData.compUnit`. -/
theorem compData_ι_eq_compUnit :
    (compositeData H K).ι =
      H.toMonoidalHomomorphismData.compUnit K.toMonoidalHomomorphismData :=
  rfl

/-- The cell `ω` of the composite data is `MonoidalHomomorphismData.compAssoc`. -/
theorem compData_ω_eq_compAssoc :
    (compositeData H K).ω =
      H.toMonoidalHomomorphismData.compAssoc K.toMonoidalHomomorphismData :=
  rfl

/-- The cell `γ` of the composite data is `MonoidalHomomorphismData.compLeftUnit`. -/
theorem compData_γ_eq_compLeftUnit :
    (compositeData H K).γ =
      H.toMonoidalHomomorphismData.compLeftUnit K.toMonoidalHomomorphismData :=
  rfl

/-- The cell `δ` of the composite data is `MonoidalHomomorphismData.compRightUnit`. -/
theorem compData_δ_eq_compRightUnit :
    (compositeData H K).δ =
      H.toMonoidalHomomorphismData.compRightUnit K.toMonoidalHomomorphismData :=
  rfl

/-- The pasted cells are modifications for `χ_{KH}`: the associativity cell `ω` of the composite
and its two unit cells are natural with respect to the naturality cells of `compChi`. -/
theorem compData_cells_natural :
    TensorComparison.AssocCellNatural (compChi H.χ K.χ).hom (compositeData H K).ω ∧
      TensorComparison.LeftUnitCellNatural (compChi H.χ K.χ).hom (compositeData H K).ι.hom
        (compositeData H K).γ ∧
      TensorComparison.RightUnitCellNatural (compChi H.χ K.χ).hom (compositeData H K).ι.hom
        (compositeData H K).δ :=
  ⟨(compositeData H K).ω_naturality, (compositeData H K).γ_naturality,
    (compositeData H K).δ_naturality⟩

/-- The cell `u` of the composite data is `BraidedMonoidalHomomorphismData.compBraid`. -/
theorem compData_u_eq_compBraid :
    (compositeData H K).u =
      H.toBraidedMonoidalHomomorphismData.compBraid K.toBraidedMonoidalHomomorphismData :=
  rfl

end CompositeValues

section Chaotic

open ChaoticSymmetric

/-- In the chaotic bicategory of a monoid the composite data send the 1-cell `x` to
`h₂(h(x))`: the first argument is applied first. -/
theorem chaotic_compData_map {M : Type} [Monoid M] (h h₂ : M → M) (c i c₂ i₂ : M)
    (t : M → M → M) (a b : M) {X Y : MonoidalSingleObj (ChaoticMonoid M)} (f : X ⟶ Y) :
    elt ((compositeData (symDataOf h c i t a b t a b) (symDataOf h₂ c₂ i₂ t a b t a b)).map f) =
      h₂ (h (elt f)) :=
  rfl

/-- In the chaotic bicategory of a monoid the comparison `χ` of the composite data has
component `c₂ · h₂(c)`. -/
theorem chaotic_compData_χ_app {M : Type} [Monoid M] (h h₂ : M → M) (c i c₂ i₂ : M)
    (t : M → M → M) (a b : M) (X Y : MonoidalSingleObj (ChaoticMonoid M)) :
    elt ((compositeData (symDataOf h c i t a b t a b) (symDataOf h₂ c₂ i₂ t a b t a b)).χ.hom.app
      (X, Y)) = c₂ * h₂ c :=
  rfl

/-- In the chaotic bicategory of a monoid the unit comparison `ι` of the composite data is
the product `i₂ · h₂(i)`: first `ι_K`, then the image under `K` of `ι_H`. -/
theorem chaotic_compData_ι {M : Type} [Monoid M] (h h₂ : M → M) (c i c₂ i₂ : M)
    (t : M → M → M) (a b : M) :
    elt (compositeData (symDataOf h c i t a b t a b) (symDataOf h₂ c₂ i₂ t a b t a b)).ι.hom =
      i₂ * h₂ i :=
  rfl

/-- In the chaotic bicategory of a monoid the adjoint inverses of `ι_H` and `ι_K` are `1`, and
that of the unit comparison of the composite data is `h₂(1)`: the image under `K` of `ι•_H`,
then `ι•_K`. -/
theorem chaotic_compData_ι_inv {M : Type} [Monoid M] (h h₂ : M → M) (c i c₂ i₂ : M)
    (t : M → M → M) (a b : M) :
    elt (compositeData (symDataOf h c i t a b t a b) (symDataOf h₂ c₂ i₂ t a b t a b)).ι.inv =
      h₂ 1 :=
  mul_one _

/-- The natural numbers with the product `x ⋆ y = x + y + 1` and the element `0` in the place of
a unit, which is not neutral: `0 ⋆ 0 = 1`. In the chaotic bicategory of `Shift` the composite of
two identity 1-cells is not an identity 1-cell. -/
structure Shift where
  /-- The underlying natural number. -/
  as : ℕ

instance : Mul Shift := ⟨fun x y => ⟨x.as + y.as + 1⟩⟩

instance : One Shift := ⟨⟨0⟩⟩

/-- A composite of strict homomorphisms need not be strict (Remark 2.6 of the thesis). In the
chaotic bicategory of `Shift` the identity data of any symmetric monoidal structure are strict,
and their composite with themselves is not: its unit comparison `ι` is the composite of two
identity 1-cells, which is not an identity 1-cell there. -/
theorem chaotic_compData_symId_not_isStrict (t : Shift → Shift → Shift) (a b : Shift) :
    (SymBicatId.symId (sm t a b)).IsStrict ∧
      ¬ (compositeData (SymBicatId.symId (sm t a b)) (SymBicatId.symId (sm t a b))).IsStrict := by
  refine ⟨SymBicatId.law_symId_isStrict, fun hs => ?_⟩
  have e : (1 : Shift) * 1 = 1 := congrArg elt hs.ι_hom
  exact absurd (congrArg Shift.as e) (by decide)

end Chaotic

section Deloop

open DeloopFour

/-- In the double delooping of `ℤ/4` the composite of the data on multiplication by `k` with
the data on multiplication by `k₂` multiplies 2-cells by `k` and then by `k₂`. -/
theorem deloop_compData_map₂ (p m y p' m' y' p'' m'' y'' k w g d v k₂ w₂ g₂ d₂ v₂ : ZMod 4)
    (h : 2 * v = 2 * (k * (p + y) + p' + y')) (h₂ : 2 * v₂ = 2 * (k₂ * (p' + y') + p'' + y''))
    {f f' : (pt : Deloop) ⟶ pt} (η : f ⟶ f') :
    val ((compositeData (syllepticData p m y p' m' y' k w g d v h)
      (syllepticData p' m' y' p'' m'' y'' k₂ w₂ g₂ d₂ v₂ h₂)).map₂ η) = k₂ * (k * val η) :=
  rfl

/-- The cells of `χ` and `ι` of a composite of two members of `homData` are zero. -/
theorem deloop_compMonoidal_χ_ι (k w g d k₂ w₂ g₂ d₂ : ZMod 4) :
    val ((compMonoidal (homData k w g d) (homData k₂ w₂ g₂ d₂)).χ.hom.naturality
        (𝟙 (pt, pt))).hom = 0 ∧
      val ((compMonoidal (homData k w g d) (homData k₂ w₂ g₂ d₂)).χ.inv.naturality
        (𝟙 (pt, pt))).hom = 0 ∧
      val ((compMonoidal (homData k w g d) (homData k₂ w₂ g₂ d₂)).χ.unit.hom.as.app
        (pt, pt)) = 0 ∧
      val ((compMonoidal (homData k w g d) (homData k₂ w₂ g₂ d₂)).χ.counit.hom.as.app
        (pt, pt)) = 0 ∧
      val (compMonoidal (homData k w g d) (homData k₂ w₂ g₂ d₂)).ι.unit.hom = 0 ∧
      val (compMonoidal (homData k w g d) (homData k₂ w₂ g₂ d₂)).ι.counit.hom = 0 :=
  have core : ∀ k k₂ : ZMod 4,
      val ((compMonoidal (homData k 0 0 0) (homData k₂ 0 0 0)).χ.hom.naturality
          (𝟙 (pt, pt))).hom = 0 ∧
        val ((compMonoidal (homData k 0 0 0) (homData k₂ 0 0 0)).χ.inv.naturality
          (𝟙 (pt, pt))).hom = 0 ∧
        val ((compMonoidal (homData k 0 0 0) (homData k₂ 0 0 0)).χ.unit.hom.as.app
          (pt, pt)) = 0 ∧
        val ((compMonoidal (homData k 0 0 0) (homData k₂ 0 0 0)).χ.counit.hom.as.app
          (pt, pt)) = 0 ∧
        val (compMonoidal (homData k 0 0 0) (homData k₂ 0 0 0)).ι.unit.hom = 0 ∧
        val (compMonoidal (homData k 0 0 0) (homData k₂ 0 0 0)).ι.counit.hom = 0 := by
    decide +kernel
  core k k₂

/-- The cell `ω` of a composite of two members of `homData` is `k₂ω + ω₂`. -/
theorem deloop_compMonoidal_ω (k w g d k₂ w₂ g₂ d₂ : ZMod 4) :
    val ((compMonoidal (homData k w g d) (homData k₂ w₂ g₂ d₂)).ω pt pt pt).hom = k₂ * w + w₂ :=
  have core : ∀ k₂ w w₂ : ZMod 4,
      val ((compMonoidal (homData 0 w 0 0) (homData k₂ w₂ 0 0)).ω pt pt pt).hom =
        k₂ * w + w₂ := by
    decide +kernel
  core k₂ w w₂

/-- The cell `γ` of a composite of two members of `homData` is `k₂γ + γ₂`. -/
theorem deloop_compMonoidal_γ (k w g d k₂ w₂ g₂ d₂ : ZMod 4) :
    val ((compMonoidal (homData k w g d) (homData k₂ w₂ g₂ d₂)).γ pt).hom = k₂ * g + g₂ :=
  have core : ∀ k₂ g g₂ : ZMod 4,
      val ((compMonoidal (homData 0 0 g 0) (homData k₂ 0 g₂ 0)).γ pt).hom = k₂ * g + g₂ := by
    decide +kernel
  core k₂ g g₂

/-- The cell `δ` of a composite of two members of `homData` is `k₂δ + δ₂`. -/
theorem deloop_compMonoidal_δ (k w g d k₂ w₂ g₂ d₂ : ZMod 4) :
    val ((compMonoidal (homData k w g d) (homData k₂ w₂ g₂ d₂)).δ pt).hom = k₂ * d + d₂ :=
  have core : ∀ k₂ d d₂ : ZMod 4,
      val ((compMonoidal (homData 0 0 0 d) (homData k₂ 0 0 d₂)).δ pt).hom = k₂ * d + d₂ := by
    decide +kernel
  core k₂ d d₂

/-- The composite of two members of `homData` is the member on the product of the two
multipliers, each cell of the first being multiplied by `k₂` and added to that of the
second. -/
theorem deloop_compMonoidal_eq (k w g d k₂ w₂ g₂ d₂ : ZMod 4) :
    compMonoidal (homData k w g d) (homData k₂ w₂ g₂ d₂) =
      homData (k₂ * k) (k₂ * w + w₂) (k₂ * g + g₂) (k₂ * d + d₂) := by
  have hc := deloop_compMonoidal_χ_ι k w g d k₂ w₂ g₂ d₂
  have hh := homData_χ_ι_val (k₂ * k) (k₂ * w + w₂) (k₂ * g + g₂) (k₂ * d + d₂)
  refine monoidalHomomorphismData_ext _ _ (scale_comp k k₂) ?_ ?_ ?_ ?_
    (hc.2.2.2.2.1.trans hh.2.2.2.2.1.symm) (hc.2.2.2.2.2.trans hh.2.2.2.2.2.symm) ?_ ?_ ?_
  · rintro ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩
    exact hc.1.trans hh.1.symm
  · rintro ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩
    exact hc.2.1.trans hh.2.1.symm
  · rintro ⟨⟨⟩, ⟨⟩⟩
    exact hc.2.2.1.trans hh.2.2.1.symm
  · rintro ⟨⟨⟩, ⟨⟩⟩
    exact hc.2.2.2.1.trans hh.2.2.2.1.symm
  · rintro ⟨⟩ ⟨⟩ ⟨⟩
    exact deloop_compMonoidal_ω k w g d k₂ w₂ g₂ d₂
  · rintro ⟨⟩
    exact deloop_compMonoidal_γ k w g d k₂ w₂ g₂ d₂
  · rintro ⟨⟩
    exact deloop_compMonoidal_δ k w g d k₂ w₂ g₂ d₂

/-- The cell `u` of a composite of two members of `braidedData` is `k₂u + u₂`. -/
theorem deloop_compBraid (p m y p' m' y' p'' m'' y'' k w g d v k₂ w₂ g₂ d₂ v₂ : ZMod 4) :
    val (((braidedData p m y p' m' y' k w g d v).compBraid
      (braidedData p' m' y' p'' m'' y'' k₂ w₂ g₂ d₂ v₂) pt pt).hom) = k₂ * v + v₂ :=
  have core : ∀ k₂ v v₂ : ZMod 4,
      val (((braidedData 0 0 0 0 0 0 0 0 0 0 v).compBraid
        (braidedData 0 0 0 0 0 0 k₂ 0 0 0 v₂) pt pt).hom) = k₂ * v + v₂ := by
    decide +kernel
  core k₂ v v₂

/-- The composite computed in the double delooping of `ℤ/4`, where homomorphism data are
determined by the values of their 2-cells: the composite of the data `(k; ω, γ, δ, u)` and
`(k₂; ω₂, γ₂, δ₂, u₂)` is the data `(k₂k; k₂ω + ω₂, k₂γ + γ₂, k₂δ + δ₂, k₂u + u₂)`, whatever
the structure cells of the three bicategories. -/
theorem deloop_compData_eq (p m y p' m' y' p'' m'' y'' k w g d v k₂ w₂ g₂ d₂ v₂ : ZMod 4)
    (h : 2 * v = 2 * (k * (p + y) + p' + y')) (h₂ : 2 * v₂ = 2 * (k₂ * (p' + y') + p'' + y'')) :
    compositeData (syllepticData p m y p' m' y' k w g d v h)
        (syllepticData p' m' y' p'' m'' y'' k₂ w₂ g₂ d₂ v₂ h₂) =
      syllepticData p m y p'' m'' y'' (k₂ * k) (k₂ * w + w₂) (k₂ * g + g₂) (k₂ * d + d₂)
        (k₂ * v + v₂) (sha1_comp h h₂) := by
  refine syllepticMonoidalHomomorphismData_ext _ _ (braidedMonoidalHomomorphismData_ext _ _
    (deloop_compMonoidal_eq k w g d k₂ w₂ g₂ d₂) ?_)
  rintro ⟨⟩ ⟨⟩
  exact deloop_compBraid p m y p' m' y' p'' m'' y'' k w g d v k₂ w₂ g₂ d₂ v₂

/-- The cell `ω` of a composite in the double delooping of `ℤ/4`: the second homomorphism
multiplies the cell of the first by `k₂`, and its own cell is added, `ω = k₂ω + ω₂`. -/
theorem deloop_compData_ω (p m y p' m' y' p'' m'' y'' k w g d v k₂ w₂ g₂ d₂ v₂ : ZMod 4)
    (h : 2 * v = 2 * (k * (p + y) + p' + y')) (h₂ : 2 * v₂ = 2 * (k₂ * (p' + y') + p'' + y'')) :
    val ((compositeData (syllepticData p m y p' m' y' k w g d v h)
      (syllepticData p' m' y' p'' m'' y'' k₂ w₂ g₂ d₂ v₂ h₂)).ω pt pt pt).hom = k₂ * w + w₂ := by
  rw [deloop_compData_eq]
  rfl

/-- The cell `γ` of a composite in the double delooping of `ℤ/4` is `k₂γ + γ₂`. -/
theorem deloop_compData_γ (p m y p' m' y' p'' m'' y'' k w g d v k₂ w₂ g₂ d₂ v₂ : ZMod 4)
    (h : 2 * v = 2 * (k * (p + y) + p' + y')) (h₂ : 2 * v₂ = 2 * (k₂ * (p' + y') + p'' + y'')) :
    val ((compositeData (syllepticData p m y p' m' y' k w g d v h)
      (syllepticData p' m' y' p'' m'' y'' k₂ w₂ g₂ d₂ v₂ h₂)).γ pt).hom = k₂ * g + g₂ := by
  rw [deloop_compData_eq]
  rfl

/-- The cell `δ` of a composite in the double delooping of `ℤ/4` is `k₂δ + δ₂`. -/
theorem deloop_compData_δ (p m y p' m' y' p'' m'' y'' k w g d v k₂ w₂ g₂ d₂ v₂ : ZMod 4)
    (h : 2 * v = 2 * (k * (p + y) + p' + y')) (h₂ : 2 * v₂ = 2 * (k₂ * (p' + y') + p'' + y'')) :
    val ((compositeData (syllepticData p m y p' m' y' k w g d v h)
      (syllepticData p' m' y' p'' m'' y'' k₂ w₂ g₂ d₂ v₂ h₂)).δ pt).hom = k₂ * d + d₂ := by
  rw [deloop_compData_eq]
  rfl

/-- The cell `u` of a composite in the double delooping of `ℤ/4` is `k₂u + u₂`. -/
theorem deloop_compData_u (p m y p' m' y' p'' m'' y'' k w g d v k₂ w₂ g₂ d₂ v₂ : ZMod 4)
    (h : 2 * v = 2 * (k * (p + y) + p' + y')) (h₂ : 2 * v₂ = 2 * (k₂ * (p' + y') + p'' + y'')) :
    val ((compositeData (syllepticData p m y p' m' y' k w g d v h)
      (syllepticData p' m' y' p'' m'' y'' k₂ w₂ g₂ d₂ v₂ h₂)).u pt pt).hom = k₂ * v + v₂ := by
  rw [deloop_compData_eq]
  rfl

/-- The order of composition, read on endomorphism data of one structure `(π, μ, S)` of the
double delooping of `ℤ/4`: the cell `ω` of the composite is `k₂ω + ω₂`, the multiplier `k₂` of
the second argument acting on the cell of the first. For the data `(1; ω = 1)` followed by the
data `(2; ω = 0)` this is `2 · 1 + 0 = 2`, and in the other order `1 · 0 + 1 = 1`. -/
theorem deloop_compData_order (p m y k w g d v k₂ w₂ g₂ d₂ v₂ : ZMod 4)
    (h : 2 * v = 2 * (k * (p + y) + p + y)) (h₂ : 2 * v₂ = 2 * (k₂ * (p + y) + p + y)) :
    val ((compositeData (syllepticData p m y p m y k w g d v h)
      (syllepticData p m y p m y k₂ w₂ g₂ d₂ v₂ h₂)).ω pt pt pt).hom = k₂ * w + w₂ :=
  deloop_compData_ω p m y p m y p m y k w g d v k₂ w₂ g₂ d₂ v₂ h h₂

/-- Composition preserves (HTA1) in the double delooping of `ℤ/4`, where 2-cells are not unique
and (HTA1) is the linear equation `ω = kπ - π′`: if two data satisfy it, so does their
composite. -/
theorem deloop_compData_hta1 (p m y p' m' y' p'' m'' y'' k w g d v k₂ w₂ g₂ d₂ v₂ : ZMod 4)
    (h : 2 * v = 2 * (k * (p + y) + p' + y')) (h₂ : 2 * v₂ = 2 * (k₂ * (p' + y') + p'' + y''))
    (h₁ : (homData k w g d).HTA1 (monoidal p m) (monoidal p' m'))
    (h₁' : (homData k₂ w₂ g₂ d₂).HTA1 (monoidal p' m') (monoidal p'' m'')) :
    (compositeData (syllepticData p m y p' m' y' k w g d v h)
      (syllepticData p' m' y' p'' m'' y'' k₂ w₂ g₂ d₂ v₂ h₂)).toMonoidalHomomorphismData.HTA1
        (monoidal p m) (monoidal p'' m'') := by
  rw [deloop_compData_eq]
  refine (hta1_iff p m p'' m'' _ _ _ _).2 ?_
  rw [(hta1_iff p m p' m' k w g d).1 h₁, (hta1_iff p' m' p'' m'' k₂ w₂ g₂ d₂).1 h₁']
  ring

/-- Composition preserves (HTA2) in the double delooping of `ℤ/4`, where (HTA2) is the linear
equation `γ + δ = ω - kμ + μ′`. -/
theorem deloop_compData_hta2 (p m y p' m' y' p'' m'' y'' k w g d v k₂ w₂ g₂ d₂ v₂ : ZMod 4)
    (h : 2 * v = 2 * (k * (p + y) + p' + y')) (h₂ : 2 * v₂ = 2 * (k₂ * (p' + y') + p'' + y''))
    (h₁ : (homData k w g d).HTA2 (monoidal p m) (monoidal p' m'))
    (h₁' : (homData k₂ w₂ g₂ d₂).HTA2 (monoidal p' m') (monoidal p'' m'')) :
    (compositeData (syllepticData p m y p' m' y' k w g d v h)
      (syllepticData p' m' y' p'' m'' y'' k₂ w₂ g₂ d₂ v₂ h₂)).toMonoidalHomomorphismData.HTA2
        (monoidal p m) (monoidal p'' m'') := by
  rw [deloop_compData_eq]
  refine (hta2_iff p m p'' m'' _ _ _ _).2 ?_
  have e := (hta2_iff p m p' m' k w g d).1 h₁
  have e' := (hta2_iff p' m' p'' m'' k₂ w₂ g₂ d₂).1 h₁'
  calc k₂ * g + g₂ + (k₂ * d + d₂) = k₂ * (g + d) + (g₂ + d₂) := by ring
    _ = k₂ * w + w₂ - k₂ * k * m + m'' := by rw [e, e']; ring

/-- Composition preserves (BHA1) in the double delooping of `ℤ/4`, where (BHA1) is the linear
equation `u = kR - R′ - ω`. -/
theorem deloop_compData_bha1 (p m y p' m' y' p'' m'' y'' k w g d v k₂ w₂ g₂ d₂ v₂ : ZMod 4)
    (h : 2 * v = 2 * (k * (p + y) + p' + y')) (h₂ : 2 * v₂ = 2 * (k₂ * (p' + y') + p'' + y''))
    (h₁ : (braidedData p m y p' m' y' k w g d v).BHA1)
    (h₁' : (braidedData p' m' y' p'' m'' y'' k₂ w₂ g₂ d₂ v₂).BHA1) :
    (compositeData (syllepticData p m y p' m' y' k w g d v h)
      (syllepticData p' m' y' p'' m'' y'' k₂ w₂ g₂ d₂ v₂
        h₂)).toBraidedMonoidalHomomorphismData.BHA1 := by
  rw [deloop_compData_eq]
  refine (bha1_iff p m y p'' m'' y'' _ _ _ _ _).2 ?_
  rw [(bha1_iff p m y p' m' y' k w g d v).1 h₁,
    (bha1_iff p' m' y' p'' m'' y'' k₂ w₂ g₂ d₂ v₂).1 h₁']
  ring

/-- Composition preserves (BHA2) in the double delooping of `ℤ/4`, where (BHA2) is the linear
equation `u = kS - S′ + ω`. -/
theorem deloop_compData_bha2 (p m y p' m' y' p'' m'' y'' k w g d v k₂ w₂ g₂ d₂ v₂ : ZMod 4)
    (h : 2 * v = 2 * (k * (p + y) + p' + y')) (h₂ : 2 * v₂ = 2 * (k₂ * (p' + y') + p'' + y''))
    (h₁ : (braidedData p m y p' m' y' k w g d v).BHA2)
    (h₁' : (braidedData p' m' y' p'' m'' y'' k₂ w₂ g₂ d₂ v₂).BHA2) :
    (compositeData (syllepticData p m y p' m' y' k w g d v h)
      (syllepticData p' m' y' p'' m'' y'' k₂ w₂ g₂ d₂ v₂
        h₂)).toBraidedMonoidalHomomorphismData.BHA2 := by
  rw [deloop_compData_eq]
  refine (bha2_iff p m y p'' m'' y'' _ _ _ _ _).2 ?_
  rw [(bha2_iff p m y p' m' y' k w g d v).1 h₁,
    (bha2_iff p' m' y' p'' m'' y'' k₂ w₂ g₂ d₂ v₂).1 h₁']
  ring

/-- Composition is associative on the nose in the double delooping of `ℤ/4`. -/
theorem deloop_compData_assoc
    (p m y p' m' y' p'' m'' y'' p₃ m₃ y₃ k w g d v k₂ w₂ g₂ d₂ v₂ k₃ w₃ g₃ d₃ v₃ : ZMod 4)
    (h : 2 * v = 2 * (k * (p + y) + p' + y')) (h₂ : 2 * v₂ = 2 * (k₂ * (p' + y') + p'' + y''))
    (h₃ : 2 * v₃ = 2 * (k₃ * (p'' + y'') + p₃ + y₃)) :
    compositeData (compositeData (syllepticData p m y p' m' y' k w g d v h)
        (syllepticData p' m' y' p'' m'' y'' k₂ w₂ g₂ d₂ v₂ h₂))
        (syllepticData p'' m'' y'' p₃ m₃ y₃ k₃ w₃ g₃ d₃ v₃ h₃) =
      compositeData (syllepticData p m y p' m' y' k w g d v h)
        (compositeData (syllepticData p' m' y' p'' m'' y'' k₂ w₂ g₂ d₂ v₂ h₂)
          (syllepticData p'' m'' y'' p₃ m₃ y₃ k₃ w₃ g₃ d₃ v₃ h₃)) := by
  rw [deloop_compData_eq, deloop_compData_eq, deloop_compData_eq,
    deloop_compData_eq]
  congr 1 <;> ring

end Deloop

section Thin

variable {P Q R : Type u} [AddCommMonoid P] [PartialOrder P] [IsOrderedAddMonoid P]
  [AddCommMonoid Q] [PartialOrder Q] [IsOrderedAddMonoid Q]
  [AddCommMonoid R] [PartialOrder R] [IsOrderedAddMonoid R]

/-- In the thin bicategories of ordered commutative monoids, whose objects are the elements of
the monoid, the composite of the data of `f` and of `g` sends the object `x` to `g (f x)`: the
first argument is applied first. -/
theorem thin_compData_obj (f : P →+o Q) (g : Q →+o R) (x : P) :
    ((compositeData (ThinModel.syllepticData f) (ThinModel.syllepticData g)).obj ⟨x⟩).as = g (f x) :=
  rfl

/-- In the thin bicategories of ordered commutative monoids the composite of the data of `f`
and of `g` and the data of the composite map `g ∘ f` are joined by transformation data, subject
to (MBTA1)–(MBTA3), whose components are equivalences. -/
theorem thin_compData_equivalent_comp (f : P →+o Q) (g : Q →+o R) :
    ∃ θ : BraidedMonoidalTransformationData
        (compositeData (ThinModel.syllepticData f)
          (ThinModel.syllepticData g)).toBraidedMonoidalHomomorphismData
        (ThinModel.syllepticData (g.comp f)).toBraidedMonoidalHomomorphismData,
      θ.IsBraidedMonoidalTransformation ∧ θ.toStrongTrans.IsPseudonaturalEquivalence :=
  ThinModel.exists_transData_isPseudonaturalEquivalence _ _ fun _ => rfl

/-- In the thin bicategories the identity data are a left unit for composition, up to
transformation data, subject to (MBTA1)–(MBTA3), whose components are equivalences. -/
theorem thin_compData_symId_left (f : P →+o Q) :
    ∃ θ : BraidedMonoidalTransformationData
        (compositeData (SymBicatId.symId (ThinModel.symmetric P))
          (ThinModel.syllepticData f)).toBraidedMonoidalHomomorphismData
        (ThinModel.syllepticData f).toBraidedMonoidalHomomorphismData,
      θ.IsBraidedMonoidalTransformation ∧ θ.toStrongTrans.IsPseudonaturalEquivalence :=
  ThinModel.exists_transData_isPseudonaturalEquivalence _ _ fun _ => rfl

/-- In the thin bicategories the identity data are a right unit for composition, up to
transformation data, subject to (MBTA1)–(MBTA3), whose components are equivalences. -/
theorem thin_compData_symId_right (f : P →+o Q) :
    ∃ θ : BraidedMonoidalTransformationData
        (compositeData (ThinModel.syllepticData f)
          (SymBicatId.symId (ThinModel.symmetric Q))).toBraidedMonoidalHomomorphismData
        (ThinModel.syllepticData f).toBraidedMonoidalHomomorphismData,
      θ.IsBraidedMonoidalTransformation ∧ θ.toStrongTrans.IsPseudonaturalEquivalence :=
  ThinModel.exists_transData_isPseudonaturalEquivalence _ _ fun _ => rfl

/-- In the thin bicategories the composite data satisfy the axioms (HTA1), (HTA2), (BHA1),
(BHA2) of a symmetric monoidal homomorphism. -/
theorem thin_compData_axioms (f : P →+o Q) (g : Q →+o R) :
    (compositeData (ThinModel.syllepticData f)
        (ThinModel.syllepticData g)).toMonoidalHomomorphismData.HTA1 (ThinModel.monoidal P)
        (ThinModel.monoidal R) ∧
      (compositeData (ThinModel.syllepticData f)
        (ThinModel.syllepticData g)).toMonoidalHomomorphismData.HTA2 (ThinModel.monoidal P)
        (ThinModel.monoidal R) ∧
      (compositeData (ThinModel.syllepticData f)
        (ThinModel.syllepticData g)).toBraidedMonoidalHomomorphismData.BHA1 ∧
      (compositeData (ThinModel.syllepticData f)
        (ThinModel.syllepticData g)).toBraidedMonoidalHomomorphismData.BHA2 :=
  ⟨fun _ _ _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _,
    fun _ _ _ => Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _⟩

/-- The map `(x, y) ↦ (x, 0)` of the lexicographic product `ℕ ×ₗ ℕ`, monotone and additive. -/
def killSnd : ℕ ×ₗ ℕ →+o ℕ ×ₗ ℕ where
  toFun x := toLex ((ofLex x).1, 0)
  map_zero' := rfl
  map_add' _ _ := rfl
  monotone' a b h := by
    rcases Prod.Lex.le_iff.1 h with h1 | h1
    · exact Prod.Lex.le_iff.2 (Or.inl h1)
    · exact Prod.Lex.le_iff.2 (Or.inr ⟨h1.1, le_rfl⟩)

/-- The shear `(x, y) ↦ (x, x + y)` of the lexicographic product `ℕ ×ₗ ℕ`, monotone and
additive. -/
def shear : ℕ ×ₗ ℕ →+o ℕ ×ₗ ℕ where
  toFun x := toLex ((ofLex x).1, (ofLex x).1 + (ofLex x).2)
  map_zero' := rfl
  map_add' a b := by
    apply congrArg toLex
    refine Prod.ext rfl ?_
    change (ofLex a).1 + (ofLex b).1 + ((ofLex a).2 + (ofLex b).2) =
      (ofLex a).1 + (ofLex a).2 + ((ofLex b).1 + (ofLex b).2)
    omega
  monotone' a b h := by
    rcases Prod.Lex.le_iff.1 h with h1 | h1
    · exact Prod.Lex.le_iff.2 (Or.inl h1)
    · refine Prod.Lex.le_iff.2 (Or.inr ⟨h1.1, ?_⟩)
      have e : (ofLex a).1 = (ofLex b).1 := h1.1
      have l : (ofLex a).2 ≤ (ofLex b).2 := h1.2
      change (ofLex a).1 + (ofLex a).2 ≤ (ofLex b).1 + (ofLex b).2
      omega

/-- The order of composition matters: the composite of `killSnd` then `shear` sends `(1, 0)`
to `(1, 1)`, the composite of `shear` then `killSnd` sends it to `(1, 0)`, and no transformation
between the two composites has equivalences as components. -/
theorem thin_compData_order
    (θ : BraidedMonoidalTransformationData
      (compositeData (ThinModel.syllepticData killSnd)
        (ThinModel.syllepticData shear)).toBraidedMonoidalHomomorphismData
      (compositeData (ThinModel.syllepticData shear)
        (ThinModel.syllepticData killSnd)).toBraidedMonoidalHomomorphismData) :
    ¬ θ.toStrongTrans.IsPseudonaturalEquivalence := fun h => by
  obtain ⟨e, -⟩ := h ⟨toLex (1, 0)⟩
  have h1 : toLex ((1 : ℕ), (1 : ℕ)) = toLex ((1 : ℕ), (0 : ℕ)) := ThinModel.eq_of_equivalence e
  exact absurd h1 (by decide)

end Thin

section Category

open MonoidalCategory Functor.LaxMonoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [SymmetricCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [SymmetricCategory D]
  {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E] [SymmetricCategory E]
  (F : C ⥤ D) [F.Braided] (G : D ⥤ E) [G.Braided]

/-- For braided functors `F : C ⥤ D` and `G : D ⥤ E` between symmetric monoidal categories,
the composite of the data of `F` and of `G` is `F ⋙ G` on objects. -/
theorem category_compData_obj (X : C) :
    ((compositeData (LocallyDiscrete.syllepticMonoidalHomomorphismData F)
      (LocallyDiscrete.syllepticMonoidalHomomorphismData G)).obj ⟨X⟩).as = (F ⋙ G).obj X :=
  rfl

/-- The composite of the data of braided functors `F` and `G` is `F ⋙ G` on morphisms. -/
theorem category_compData_map {X Y : C} (f : X ⟶ Y) :
    ((compositeData (LocallyDiscrete.syllepticMonoidalHomomorphismData F)
      (LocallyDiscrete.syllepticMonoidalHomomorphismData G)).map
        (X := ⟨X⟩) (Y := ⟨Y⟩) ⟨f⟩).as = (F ⋙ G).map f :=
  rfl

/-- The comparison `χ` of the composite of the data of braided functors `F` and `G` is the
tensorator of `F ⋙ G`. -/
theorem category_compData_χ (X Y : C) :
    ((compositeData (LocallyDiscrete.syllepticMonoidalHomomorphismData F)
      (LocallyDiscrete.syllepticMonoidalHomomorphismData G)).χ.hom.app (⟨X⟩, ⟨Y⟩)).as =
        μ (F ⋙ G) X Y :=
  rfl

/-- The unit comparison `ι` of the composite of the data of braided functors `F` and `G` is
the unit of `F ⋙ G`. -/
theorem category_compData_ι :
    (compositeData (LocallyDiscrete.syllepticMonoidalHomomorphismData F)
      (LocallyDiscrete.syllepticMonoidalHomomorphismData G)).ι.hom.as = ε (F ⋙ G) :=
  rfl

end Category

end SymBicatComp.Sanity
