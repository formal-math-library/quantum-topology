import Canon.Algebra.Homology.TensorProduct
import Canon.CategoryTheory.Monoidal.Tannakian.FiberFunctor
import Canon.GradedObject.ModuleCat
import Mathlib.Algebra.Homology.DerivedCategory.Linear
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.CategoryTheory.Triangulated.TStructure.Heart
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
import Mathlib.CategoryTheory.Monoidal.Linear

universe w u v₁ u₁

open CategoryTheory Limits MonoidalCategory Pretriangulated Opposite Functor.LaxMonoidal

namespace CategoryTheory

namespace Triangulated.TStructure

variable {H : Type u₁} [Category.{v₁} H] [Preadditive H] [HasZeroObject H] [HasShift H ℤ]
  [∀ n : ℤ, (shiftFunctor H n).Additive] [Pretriangulated H]

/-- A t-structure is *left-complete* when `H ≃ lim_n H^{≥ -n}`, read through Milnor homotopy
limits: (a) every `X` is the homotopy limit of its tower `τ^{≥ -n} X`, i.e. the canonical
`X → ∏ τ^{≥ -n} X` and `1 - shift` extend to a distinguished triangle; (b) for every tower
`Yₙ ∈ H^{≥ -n}` with `τ^{≥ -n} Yₙ₊₁ ≅ Yₙ`, every homotopy limit `L` has `τ^{≥ -n} L ≅ Yₙ`.
See more: Arinkin, Gaitsgory, Kazhdan, Raskin, Rozenblyum, Varshavsky, arXiv:2010.01906, §1.7.1
(p. 30).
Catalogue: rt-def-setup-gentle-tannakian-categories. -/
def IsLeftComplete (t : TStructure H) : Prop :=
  (∀ X : H, ∃ (P : Fan fun n : ℕ => (t.truncGE (-(n : ℤ))).obj X) (hP : IsLimit P)
    (δ : P.pt ⟶ X⟦(1 : ℤ)⟧),
    Triangle.mk (Fan.IsLimit.lift hP fun n => (t.truncGEπ (-(n : ℤ))).app X)
      (Fan.IsLimit.lift hP fun n => P.proj n - P.proj (n + 1) ≫
        (t.natTransTruncGEOfLE (-((n + 1 : ℕ) : ℤ)) (-(n : ℤ)) (by omega)).app X) δ
      ∈ distTriang H) ∧
  ∀ (Y : ℕ → H) (p : ∀ n, Y (n + 1) ⟶ Y n), (∀ n : ℕ, t.ge (-(n : ℤ)) (Y n)) →
    (∀ n : ℕ, IsIso ((t.truncGE (-(n : ℤ))).map (p n))) →
    ∀ (P : Fan Y) (hP : IsLimit P) (L : H) (ℓ : L ⟶ P.pt) (δ : P.pt ⟶ L⟦(1 : ℤ)⟧),
      Triangle.mk ℓ (Fan.IsLimit.lift hP fun n => P.proj n - P.proj (n + 1) ≫ p n) δ
        ∈ distTriang H →
      ∀ n : ℕ, IsIso ((t.truncGE (-(n : ℤ))).map (ℓ ≫ P.proj n))

end Triangulated.TStructure

/-- An object `X` of a preadditive category is *compact* if `Hom(X, -)` (with values in abelian
groups) preserves all coproducts indexed by `Type v₁`. This is `H_c` for the homotopy category of
a cocomplete DG category.
See more: Arinkin, Gaitsgory, Kazhdan, Raskin, Rozenblyum, Varshavsky, arXiv:2010.01906, §1.7.2
(p. 31).
Catalogue: rt-def-gentle-tannakian-category. -/
def Preadditive.IsCompactObject {C : Type u₁} [Category.{v₁} C] [Preadditive C] (X : C) : Prop :=
  ∀ J : Type v₁, PreservesColimitsOfShape (Discrete J) (preadditiveCoyoneda.obj (op X))

variable (e : Type u) [Field e] [HasDerivedCategory.{w} (ModuleCat.{u} e)]

/-- Cohomology in all degrees, from `Vect_e` to graded vector spaces. -/
noncomputable abbrev _root_.ComplementaryLemmas.gradedCohomology :
    DerivedCategory (ModuleCat.{u} e) ⥤ GradedObject ℤ (ModuleCat.{u} e) :=
  Functor.pi' (DerivedCategory.homologyFunctor (ModuleCat.{u} e))

variable [MonoidalCategory (DerivedCategory (ModuleCat.{u} e))]
  [SymmetricCategory (DerivedCategory (ModuleCat.{u} e))]

/-- The symmetric monoidal structure given on `Vect_e`, the derived category of vector spaces, is
the *usual tensor product* of complexes: cohomology takes it to the tensor product of graded vector
spaces (`H(X) ⊗ H(Y) ≅ H(X ⊗ Y)`, the Künneth formula) and its symmetry to
`x ⊗ y ↦ (-1) ^ (p * q) • y ⊗ x`. As cohomology is an equivalence, this determines the structure. -/
def _root_.ComplementaryLemmas.IsUsualTensorProduct : Prop :=
  ∃ _ : (ComplementaryLemmas.gradedCohomology e).Monoidal, ∀ X Y : DerivedCategory (ModuleCat.{u} e),
    μ (ComplementaryLemmas.gradedCohomology e) X Y ≫ (ComplementaryLemmas.gradedCohomology e).map (β_ X Y).hom =
      (GradedObject.Monoidal.koszulBraiding _ _).hom ≫ μ (ComplementaryLemmas.gradedCohomology e) Y X

variable (H : Type u₁) [Category.{v₁} H] [Preadditive H] [HasZeroObject H] [HasShift H ℤ]
  [∀ n : ℤ, (shiftFunctor H n).Additive] [Pretriangulated H] [Linear e H]
  [MonoidalCategory H] [SymmetricCategory H]

/-- The *setup for gentle Tannakian categories*: a symmetric monoidal `e`-linear (DG) category `H`
(with coproducts, its `⊗` additive, `e`-linear and coproduct-preserving in each variable) with a
t-structure `t`, left-complete, and a conservative, t-exact, `e`-linear, exact, symmetric monoidal,
coproduct-preserving functor `oblv_H : H → Vect_e`, for the usual tensor product on `Vect_e`.
See more: Arinkin, Gaitsgory, Kazhdan, Raskin, Rozenblyum, Varshavsky, arXiv:2010.01906, §1.7.1
(p. 30).
Catalogue: rt-def-setup-gentle-tannakian-categories. -/
structure GentleTannakianSetup [MonoidalPreadditive H] [MonoidalLinear e H] [HasCoproducts.{v₁} H]
    (t : Triangulated.TStructure H) where
  /-- `Vect_e` carries the usual tensor product of complexes. -/
  isUsualTensorProduct : ComplementaryLemmas.IsUsualTensorProduct e
  /-- The fibre functor `oblv_H`. -/
  oblv : H ⥤ DerivedCategory (ModuleCat.{u} e)
  /-- Symmetric monoidality. -/
  [braided : oblv.Braided]
  /-- Additivity. -/
  [additive : oblv.Additive]
  /-- `e`-linearity. -/
  [linear : oblv.Linear e]
  /-- Compatibility with shifts. -/
  [commShift : oblv.CommShift ℤ]
  /-- Exactness. -/
  [isTriangulated : oblv.IsTriangulated]
  /-- Conservativity. -/
  [reflectsIsomorphisms : oblv.ReflectsIsomorphisms]
  /-- Right t-exactness. -/
  le_obj (n : ℤ) (X : H) : t.le n X → DerivedCategory.TStructure.t.le n (oblv.obj X)
  /-- Left t-exactness. -/
  ge_obj (n : ℤ) (X : H) : t.ge n X → DerivedCategory.TStructure.t.ge n (oblv.obj X)
  /-- `H` is left-complete in its t-structure. -/
  isLeftComplete : t.IsLeftComplete
  /-- `oblv_H` commutes with colimits (footnote 11: all functors are continuous), read as:
  it preserves coproducts. -/
  preservesCoproducts : ∀ J : Type v₁, PreservesColimitsOfShape (Discrete J) oblv
  /-- `⊗_H` commutes with colimits in each variable (§0.9.4), read as: `X ⊗ -` preserves
  coproducts (`H` is symmetric, so `- ⊗ X` does too). -/
  tensorLeft_preservesCoproducts : ∀ (J : Type v₁) (X : H),
    PreservesColimitsOfShape (Discrete J) (tensorLeft X)

attribute [instance] GentleTannakianSetup.braided GentleTannakianSetup.additive
  GentleTannakianSetup.linear GentleTannakianSetup.commShift GentleTannakianSetup.isTriangulated
  GentleTannakianSetup.reflectsIsomorphisms

variable {e H} [MonoidalPreadditive H] [MonoidalLinear e H] [HasCoproducts.{v₁} H]
  {t : Triangulated.TStructure H}

/-- A setup `(H, oblv_H)` is a *gentle Tannakian category* if (i) in the heart, compact objects,
objects with `oblv_H` compact, and dualizable objects coincide; (ii) `Hom(1_H, -)` has finite
cohomological amplitude, with finite-dimensional cohomologies `Hom(1_H, h[i])` for `h` compact in
the heart; (iii) colimits of compact objects of the heart exhaust it.
See more: Arinkin, Gaitsgory, Kazhdan, Raskin, Rozenblyum, Varshavsky, arXiv:2010.01906, §1.7.2
(p. 31).
Catalogue: rt-def-gentle-tannakian-category. -/
structure GentleTannakianSetup.IsGentle (S : GentleTannakianSetup e H t) : Prop where
  /-- (i) In the heart, compact iff `oblv_H`-compact. -/
  isCompactObject_iff_oblv (X : H) : t.heart X →
    (Preadditive.IsCompactObject X ↔ Preadditive.IsCompactObject (S.oblv.obj X))
  /-- (i) In the heart, compact iff dualizable. -/
  isCompactObject_iff_dualizable (X : H) : t.heart X →
    (Preadditive.IsCompactObject X ↔ Nonempty (HasRightDual X))
  /-- (ii) `Hom(1_H, -)` has amplitude in `[-n, n]`. -/
  amplitude : ∃ n : ℕ,
    (∀ X : H, t.le 0 X → ∀ i : ℤ, (n : ℤ) < i → Subsingleton (𝟙_ H ⟶ X⟦i⟧)) ∧
    (∀ X : H, t.ge 0 X → ∀ i : ℤ, i < -(n : ℤ) → Subsingleton (𝟙_ H ⟶ X⟦i⟧))
  /-- (ii) Finite-dimensional cohomologies on compact objects of the heart. -/
  finiteDimensional (X : H) : t.heart X → Preadditive.IsCompactObject X →
    ∀ i : ℤ, FiniteDimensional e (𝟙_ H ⟶ X⟦i⟧)
  /-- (iii) Whatever is closed under colimits in the heart and contains its compact objects is all
  of it. -/
  generates (P : ObjectProperty t.heart.FullSubcategory) [P.IsClosedUnderIsomorphisms] :
    (∀ (J : Type v₁) [SmallCategory J], P.IsClosedUnderColimitsOfShape J) →
    (∀ X : t.heart.FullSubcategory, Preadditive.IsCompactObject X.obj → P X) → ∀ X, P X

end CategoryTheory

/-- A graded `A`-module `M = ⨁ ℳ n` is *`a`-adically complete*, for `a` homogeneous of degree `d`,
if it satisfies Lemma 3.2.8 (c): in each degree `n`, the map `∏_{i ≥ 0} M → ∏_{i ≥ 0} M`,
`(mᵢ) ↦ (mᵢ - a mᵢ₊₁)`, with `mᵢ` of degree `n - i d`, is bijective (equivalently, `lim` and
`lim¹` of `M ← M ← ⋯` along `a` vanish). These `M` form `(A-mod)^{Gm}_{<a>}`.
See more: Arinkin, Gaitsgory, arXiv:1201.6343, §3.2.9 (p. 25).
Catalogue: rt-def-category-adically-complete-graded-modules. -/
def Module.IsGradedAdicComplete {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (ℳ : ℤ → AddSubgroup M) (d : ℤ) (a : A) : Prop :=
  ∀ (n : ℤ) (t : ℕ → M), (∀ i : ℕ, t i ∈ ℳ (n - i * d)) →
    ∃! m : ℕ → M, (∀ i : ℕ, m i ∈ ℳ (n - i * d)) ∧ ∀ i : ℕ, m i - a • m (i + 1) = t i
