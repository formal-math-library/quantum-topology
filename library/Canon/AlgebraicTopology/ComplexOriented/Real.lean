import Canon.AlgebraicTopology.Spectrum.Equivariant.MahowaldInvariant
import Canon.Topology.Instances.ProjectiveSpace
import Mathlib.CategoryTheory.Action.Basic
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Topology.Category.TopCat.Basic

universe u v u' v'

open CategoryTheory MonoidalCategory
open scoped LinearAlgebra.Projectivization PowerSeries

noncomputable section

/-- The category of pointed `C₂`-spaces: `C₂`-spaces (`Action TopCat C₂`) under the one-point
space with trivial action, i.e. with a `C₂`-fixed basepoint.
See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one, §5.2.1.
Catalogue: ht-con-cp-n-and-cp-as-pointed-c2-spaces-under-complex-conjugation. -/
abbrev PointedC2Space :=
  Under (Action.trivial (V := TopCat.{0}) (G := Multiplicative (ZMod 2)) (TopCat.of PUnit))

/-- The pointed `C₂`-space `(X, x₀)`, the generator of `C₂` acting by the involution `c`, `c x₀ = x₀`.
See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one, §5.2.1.
Catalogue: ht-con-cp-n-and-cp-as-pointed-c2-spaces-under-complex-conjugation. -/
def PointedC2Space.ofInvolution (X : Type) [TopologicalSpace X] (c : C(X, X))
    (hc : ∀ x, c (c x) = x) (x₀ : X) (h₀ : c x₀ = x₀) : PointedC2Space :=
  have key : ∀ k : Multiplicative (ZMod 2), k = 1 ∨ k = Multiplicative.ofAdd 1 := by decide
  have h1 : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
  have h2 : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 := by decide
  Under.mk (Y := Action.mk (TopCat.of X)
    { toFun := fun g => TopCat.ofHom (if g = 1 then ContinuousMap.id X else c)
      map_one' := by rw [if_pos rfl]; rfl
      map_mul' := fun g h => by
        rcases key g with rfl | rfl <;> rcases key h with rfl | rfl <;>
          refine TopCat.ext fun x => ?_ <;> simp [h1, h2, hc, End.mul_def] })
    (Action.Hom.mk (TopCat.ofHom (ContinuousMap.const _ x₀)) fun g => TopCat.ext fun _ => by
      show x₀ = (if g = 1 then ContinuousMap.id X else c) x₀
      rcases key g with rfl | rfl
      · rw [if_pos rfl]; rfl
      · rw [if_neg h1, h₀])

/-- Complex projective space `CPⁿ`: the complex lines in `ℂⁿ⁺¹`, with the quotient topology of
`ℂⁿ⁺¹ ∖ 0` (`Projectivization.quotientTopologicalSpace`).
See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one, §5.2.1.
Catalogue: ht-con-cp-n-and-cp-as-pointed-c2-spaces-under-complex-conjugation. -/
abbrev ComplexProjectiveSpaceC2 (n : ℕ) : Type := ℙ ℂ (Fin (n + 1) → ℂ)

namespace ComplexProjectiveSpaceC2

/-- Complex conjugation `[z₀ : ⋯ : zₙ] ↦ [z̄₀ : ⋯ : z̄ₙ]` on `CPⁿ`; its fixed points are `RPⁿ`.
See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one, §5.2.1.
Catalogue: ht-con-cp-n-and-cp-as-pointed-c2-spaces-under-complex-conjugation. -/
def conj (n : ℕ) : C(ComplexProjectiveSpaceC2 n, ComplexProjectiveSpaceC2 n) where
  toFun := Projectivization.map
    (⟨⟨fun v i => starRingEnd ℂ (v i), fun v w => by ext; simp⟩, fun a v => by ext; simp⟩ :
      (Fin (n + 1) → ℂ) →ₛₗ[starRingEnd ℂ] (Fin (n + 1) → ℂ))
    fun v w h => funext fun i => (starRingEnd ℂ).injective (congrFun h i)
  continuous_toFun := by
    refine Continuous.quotient_map' ?_ _
    exact (continuous_pi fun i => Complex.continuous_conj.comp
      ((continuous_apply i).comp continuous_subtype_val)).subtype_mk _

/-- The standard inclusion `CPⁿ ⊆ CP∞`, `[z₀ : ⋯ : zₙ] ↦ [z₀ : ⋯ : zₙ : 0 : ⋯]`.
See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one, §5.2.1.
Catalogue: ht-con-cp-n-and-cp-as-pointed-c2-spaces-under-complex-conjugation. -/
def incl (n : ℕ) : ComplexProjectiveSpaceC2 n → ℙ ℂ (ℕ →₀ ℂ) :=
  Projectivization.map ((Finsupp.lmapDomain ℂ ℂ Fin.val).comp
    (Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin (n + 1))).symm.toLinearMap)
    (show Function.Injective ((Finsupp.lmapDomain ℂ ℂ Fin.val).comp
      (Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin (n + 1))).symm.toLinearMap) from
      (Finsupp.mapDomain_injective Fin.val_injective).comp (LinearEquiv.injective _))

end ComplexProjectiveSpaceC2

/-- `CP∞ = ℙ ℂ ℂ^(∞)`, with the colimit (final) topology of the inclusions `CPⁿ ⊆ CP∞`.
See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one, §5.2.1.
Catalogue: ht-con-cp-n-and-cp-as-pointed-c2-spaces-under-complex-conjugation. -/
def ComplexProjectiveInfinity : Type := ℙ ℂ (ℕ →₀ ℂ)

namespace ComplexProjectiveInfinity

/-- The colimit topology: `U ⊆ CP∞` is open iff every `U ∩ CPⁿ` is open in `CPⁿ`.
See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one, §5.2.1.
Catalogue: ht-con-cp-n-and-cp-as-pointed-c2-spaces-under-complex-conjugation. -/
instance : TopologicalSpace ComplexProjectiveInfinity :=
  ⨆ n, TopologicalSpace.coinduced (ComplexProjectiveSpaceC2.incl n) inferInstance

/-- Complex conjugation of homogeneous coordinates on `CP∞`; its fixed points are `RP∞`.
See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one, §5.2.1.
Catalogue: ht-con-cp-n-and-cp-as-pointed-c2-spaces-under-complex-conjugation. -/
def conj : C(ComplexProjectiveInfinity, ComplexProjectiveInfinity) where
  toFun := Projectivization.map
    (⟨⟨fun v => v.mapRange (starRingEnd ℂ) (map_zero _), fun v w => by ext; simp⟩,
      fun a v => by ext; simp⟩ : (ℕ →₀ ℂ) →ₛₗ[starRingEnd ℂ] (ℕ →₀ ℂ))
    fun v w h => Finsupp.ext fun k => (starRingEnd ℂ).injective (by simpa using DFunLike.congr_fun h k)
  continuous_toFun := continuous_iSup_dom.2 fun n => continuous_coinduced_dom.2 <| by
    refine ((⟨ComplexProjectiveSpaceC2.incl n, continuous_iSup_rng continuous_coinduced_rng⟩ :
      C(ComplexProjectiveSpaceC2 n, ComplexProjectiveInfinity)).continuous.comp
        (ComplexProjectiveSpaceC2.conj n).continuous).congr fun x => ?_
    induction x using Projectivization.ind with | h v hv => ?_
    refine (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).2 ⟨1, ?_⟩
    rw [one_smul]
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      Finsupp.lmapDomain_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← Finsupp.mapDomain_mapRange _ _ _ _ (map_add _)]
    congr 1; ext i; simp

/-- `CP∞` as a pointed `C₂`-space: conjugation, basepoint `CP⁰ = [1 : 0 : ⋯]`.
See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one, §5.2.1.
Catalogue: ht-con-cp-n-and-cp-as-pointed-c2-spaces-under-complex-conjugation. -/
def pointed : PointedC2Space :=
  PointedC2Space.ofInvolution ComplexProjectiveInfinity conj
    (Projectivization.ind (K := ℂ) (V := ℕ →₀ ℂ) fun v hv =>
      (Projectivization.mk_eq_mk_iff ℂ _ _ _ hv).2 ⟨1, by ext k; simp⟩)
    (Projectivization.mk ℂ (Finsupp.single 0 1) (by simp))
    ((Projectivization.mk_eq_mk_iff ℂ _ _ _ _).2 ⟨1, by simp⟩)

end ComplexProjectiveInfinity

namespace ComplexProjectiveSpaceC2

/-- `CPⁿ` as a pointed `C₂`-space: conjugation, basepoint `CP⁰ = [1 : 0 : ⋯ : 0]`.
See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one, §5.2.1.
Catalogue: ht-con-cp-n-and-cp-as-pointed-c2-spaces-under-complex-conjugation. -/
def pointed (n : ℕ) : PointedC2Space :=
  PointedC2Space.ofInvolution (ComplexProjectiveSpaceC2 n) (conj n)
    (Projectivization.ind fun v hv =>
      (Projectivization.mk_eq_mk_iff ℂ _ _ _ hv).2 ⟨1, by ext i; simp⟩)
    (Projectivization.mk ℂ (Pi.single 0 1) (by simp))
    ((Projectivization.mk_eq_mk_iff ℂ _ _ _ _).2 ⟨1, by
      ext i
      rcases eq_or_ne i 0 with rfl | h
      · simp
      · simp [h]⟩)

/-- The inclusion `CPⁿ ⊆ CP∞` as a map of pointed `C₂`-spaces.
See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one, §5.2.1.
Catalogue: ht-con-cp-n-and-cp-as-pointed-c2-spaces-under-complex-conjugation. -/
def toInfinity (n : ℕ) : pointed n ⟶ ComplexProjectiveInfinity.pointed :=
  have key : ∀ k : Multiplicative (ZMod 2), k = 1 ∨ k = Multiplicative.ofAdd 1 := by decide
  have h1 : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
  Under.homMk (Action.Hom.mk (TopCat.ofHom
      (⟨incl n, continuous_iSup_rng continuous_coinduced_rng⟩ :
        C(ComplexProjectiveSpaceC2 n, ComplexProjectiveInfinity))) fun g => by
    refine TopCat.ext fun x => ?_
    show incl n ((if g = 1 then ContinuousMap.id _ else conj n) x) =
      (if g = 1 then ContinuousMap.id _ else ComplexProjectiveInfinity.conj) (incl n x)
    rcases key g with rfl | rfl
    · rw [if_pos rfl, if_pos rfl]; rfl
    rw [if_neg h1, if_neg h1]
    induction x using Projectivization.ind with | h v hv => ?_
    refine (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).2 ⟨1, ?_⟩
    rw [one_smul]
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      Finsupp.lmapDomain_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← Finsupp.mapDomain_mapRange _ _ _ _ (map_add _)]
    congr 1; ext i; simp)
    (Action.Hom.ext (TopCat.ext fun _ => (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).2 ⟨1, by simp⟩))

end ComplexProjectiveSpaceC2

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [HasShift C (ℤ × ℤ)]

/-- A *real orientation* (Araki) of a `C₂`-equivariant homotopy commutative ring spectrum `E` (a
commutative monoid object of the equivariant stable category `C`, shifted by `RO(C₂) = ℤ × ℤ`, `ρ₂ =
(1, 1)`): a class `x̄ ∈ Ẽ^{ρ₂}_{C₂}(CP∞) = [S(CP∞), E⟦ρ₂⟧]` whose restriction along `CP¹ ⊆ CP∞` is
the unit `1 ∈ E⁰_{C₂}(pt)` under `Ẽ^{ρ₂}(CP¹) ≅ Ẽ^{ρ₂}(S^{ρ₂}) ≅ E⁰(pt)`; `S` is the reduced
suspension spectrum and `θ : S(CP¹) ≅ S^{ρ₂}` the identification `CP¹ ≅ S^{ρ₂}` of (5.3).
See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one, Definition 5.4.
Catalogue: ht-def-complex-orientation-real-c2-equivariant-analogue. -/
structure RealOrientation (S : PointedC2Space ⥤ C)
    (θ : S.obj (ComplexProjectiveSpaceC2.pointed 1) ≅ (𝟙_ C)⟦((1, 1) : ℤ × ℤ)⟧) (E : C) [MonObj E]
    [IsCommMonObj E] where
  /-- The class `x̄ : S(CP∞) → E⟦ρ₂⟧`. -/
  cls : S.obj ComplexProjectiveInfinity.pointed ⟶ E⟦((1, 1) : ℤ × ℤ)⟧
  /-- `x̄|CP¹ = 1`. -/
  restrict_cls : S.map (ComplexProjectiveSpaceC2.toInfinity 1) ≫ cls =
    θ.hom ≫ (MonObj.one : 𝟙_ C ⟶ E)⟦((1, 1) : ℤ × ℤ)⟧'

variable [Preadditive C] {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [Preadditive D]
  [HasShift D ℤ] {S : PointedC2Space ⥤ C}
  {θ : S.obj (ComplexProjectiveSpaceC2.pointed 1) ≅ (𝟙_ C)⟦((1, 1) : ℤ × ℤ)⟧} {E : C} [MonObj E]
  [IsCommMonObj E]

/-- The *MO Euler class* `a = Φ^{C₂}(x̄) : Φ^{C₂}S(CP∞) → Φ^{C₂}(E)⟦ρ₂⟧ ≅ MO⟦1⟧` of a real
orientation, `Φ^{C₂}` regrading `a + bσ ↦ a`; for `E = MU_ℝ` (Example 5.5), `ψ : Φ^{C₂}MU_ℝ ≃ MO`
and `Φ^{C₂}S(CP∞) ≃ S(RP∞) = S(MO(1))` it is the inclusion `a : RP∞ = MO(1) → ΣMO`.
See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one, §5.2.2.
Catalogue: ht-con-euler-class-of-the-tautological-line-bundle-unoriented-cobor. -/
def RealOrientation.moEulerClass (x : RealOrientation S θ E)
    (Φ : SphereFunctor (R := ℤ × ℤ) (D := PullbackShift D (AddMonoidHom.fst ℤ ℤ)) (𝟙_ C) (𝟙_ D))
    {MO : D} (ψ : (show D from Φ.functor.obj E) ≅ MO) :
    (show D from Φ.functor.obj (S.obj ComplexProjectiveInfinity.pointed)) ⟶ MO⟦(1 : ℤ)⟧ :=
  (show Φ.functor.obj (S.obj ComplexProjectiveInfinity.pointed) ⟶
      (Φ.functor.obj E)⟦((1, 1) : ℤ × ℤ)⟧ from
    Φ.functor.map x.cls ≫
      (Φ.functor.commShiftIso (self := Φ.commShift) ((1, 1) : ℤ × ℤ)).hom.app E) ≫
    (pullbackShiftIso D (AddMonoidHom.fst ℤ ℤ) ((1, 1) : ℤ × ℤ) 1 rfl).hom.app _ ≫
      (shiftFunctor D (1 : ℤ)).map ψ.hom

/-- The *`HZ/2` Euler class* `e ∈ H¹(RP∞; ℤ/2)` of the tautological line bundle: the image
`u_*(a)` of the MO Euler class under the Thom class `u : MO → HZ/2`.
See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one, §5.2.2.
Catalogue: ht-con-the-hz-2-euler-class-e-and-the-logarithm-a-relating-it-to-a. -/
def RealOrientation.eulerClassModTwo (x : RealOrientation S θ E)
    (Φ : SphereFunctor (R := ℤ × ℤ) (D := PullbackShift D (AddMonoidHom.fst ℤ ℤ)) (𝟙_ C) (𝟙_ D))
    {MO HZ : D} (ψ : (show D from Φ.functor.obj E) ≅ MO) (u : MO ⟶ HZ) :
    (show D from Φ.functor.obj (S.obj ComplexProjectiveInfinity.pointed)) ⟶ HZ⟦(1 : ℤ)⟧ :=
  x.moEulerClass Φ ψ ≫ u⟦(1 : ℤ)⟧'

end CategoryTheory

namespace PowerSeries

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- *Quillen's logarithm* `ℓ ∈ R⟦X⟧`, `R = π_*(HZ/2 ∧ MO)`: the power series with `e = ℓ(a)`,
i.e. `φ(ℓ) = e`, where `φ : R⟦X⟧ ≃ A = (HZ/2 ∧ MO)^*(RP∞)` is the identification `X ↦ a`.
See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one, §5.2.2.
Catalogue: ht-con-the-hz-2-euler-class-e-and-the-logarithm-a-relating-it-to-a. -/
def quillenLogarithm (φ : R⟦X⟧ ≃ₐ[R] A) (e : A) : R⟦X⟧ := φ.symm e

/-- The coefficient `αₙ ∈ π_*(HZ/2 ∧ MO)` of `a^{n+1}` in `e = ℓ(a) = a + Σ αₙ a^{n+1}`.
See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one, §5.2.2.
Catalogue: ht-con-the-hz-2-euler-class-e-and-the-logarithm-a-relating-it-to-a. -/
def quillenCoeff (φ : R⟦X⟧ ≃ₐ[R] A) (e : A) (n : ℕ) : R := coeff (n + 1) (quillenLogarithm φ e)

end PowerSeries
