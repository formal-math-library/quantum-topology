import Canon.AlgebraicTopology.SimplicialObject.Bar
import Canon.RingTheory.Derivation.Bimodule
import Mathlib.Algebra.Category.AlgCat.Basic
import Mathlib.Algebra.Category.AlgCat.TensorAlgebra
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.AlgebraicTopology.ModelCategory.CategoryWithCofibrations
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
import Mathlib.CategoryTheory.MorphismProperty.Retract
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.TensorProduct.Maps
/-!
# Simplicial algebras, derivations and differentials

Free maps and cofibrant resolutions of simplicial algebras, derivations and noncommutative
differentials of an algebra, and the derived functors that such a resolution gives.
-/

universe u

open CategoryTheory Opposite Simplicial HomotopicalAlgebra TensorProduct

namespace CategoryTheory.SimplicialObject

variable {A : Type u} [CommRing A] {C : Type*} [Category* C]

/-- The maps of simplicial objects that are quasi-isomorphisms on the alternating face map complexes
of the underlying simplicial `A`-modules along `U : C ⥤ ModuleCat A`. The weak equivalences of
Quillen's model structures.
See more: Rezk, Notes on the Hopkins–Miller theorem, §18.3, unnumbered.
See more: Rezk, Notes on the Hopkins–Miller theorem, §20.1, unnumbered.
Catalogue: ht-def-quillen-model-structure-on-simplicial-algebras. -/
def quasiIsoVia (U : C ⥤ ModuleCat.{u} A) : MorphismProperty (SimplicialObject C) :=
  (HomologicalComplex.quasiIso (ModuleCat.{u} A) (ComplexShape.down ℕ)).inverseImage
    ((whiskering C (ModuleCat.{u} A)).obj U ⋙ AlgebraicTopology.alternatingFaceMapComplex _)

variable {FC : C → C → Type*} {CC : C → Type*} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)]
  [ConcreteCategory C FC]

/-- `f : X ⟶ Y` makes `Y` free over `X` on `B ⊆ Y`: each `g : X ⟶ T` and function `B → T` extend
uniquely to `k : Y ⟶ T`. In `AlgCat A`: `X⟨B⟩ ≅ Y`; in `CommAlgCat A`: `X[B] ≅ Y`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §18.3, unnumbered.
See more: Rezk, Notes on the Hopkins–Miller theorem, §20.1, unnumbered.
Catalogue: ht-def-quillen-model-structure-on-simplicial-algebras. -/
def IsFreeOn {X Y : C} (f : X ⟶ Y) (B : Set (ToType Y)) : Prop :=
  ∀ (T : C) (g : X ⟶ T) (h : B → ToType T), ∃! k : Y ⟶ T, f ≫ k = g ∧ ∀ b : B, k b.1 = h b

/-- Free maps `f : R• ⟶ S•`: there are sets `Xₙ ⊆ Sₙ`, closed under the degeneracies of `S•`, with
`Sₙ` free over `Rₙ` on `Xₙ` via `fₙ` for every `n`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §18.3, unnumbered.
See more: Rezk, Notes on the Hopkins–Miller theorem, §20.1, unnumbered.
Catalogue: ht-def-quillen-model-structure-on-simplicial-algebras. -/
def freeMaps : MorphismProperty (SimplicialObject C) := fun _ Y f =>
  ∃ B : ∀ n : ℕ, Set (ToType (Y _⦋n⦌)),
    (∀ (n : ℕ) (i : Fin (n + 1)), ∀ y ∈ B n, Y.σ i y ∈ B (n + 1)) ∧
      ∀ n : ℕ, IsFreeOn (f.app (op ⦋n⦌)) (B n)

end CategoryTheory.SimplicialObject

namespace AlgCat.modelCategoryQuillen

variable (A : Type u) [CommRing A]

/-- Quillen's model structure on simplicial associative `A`-algebras: weak equivalences.
See more: Rezk, Notes on the Hopkins–Miller theorem, §18.3, unnumbered.
Catalogue: ht-def-quillen-model-structure-on-simplicial-algebras. -/
scoped instance categoryWithWeakEquivalences :
    CategoryWithWeakEquivalences (SimplicialObject (AlgCat.{u} A)) :=
  ⟨SimplicialObject.quasiIsoVia (forget₂ (AlgCat.{u} A) (ModuleCat.{u} A))⟩

/-- Quillen's model structure on simplicial associative `A`-algebras: cofibrations, the retracts
of free maps.
See more: Rezk, Notes on the Hopkins–Miller theorem, §18.3, unnumbered.
Catalogue: ht-def-quillen-model-structure-on-simplicial-algebras. -/
scoped instance categoryWithCofibrations :
    CategoryWithCofibrations (SimplicialObject (AlgCat.{u} A)) :=
  ⟨MorphismProperty.retracts SimplicialObject.freeMaps⟩

/-- Quillen's model structure on simplicial associative `A`-algebras: the fibrations are the maps
with the right lifting property against the trivial cofibrations.
See more: Rezk, Notes on the Hopkins–Miller theorem, §18.3, unnumbered.
Catalogue: ht-def-quillen-model-structure-on-simplicial-algebras. -/
scoped instance categoryWithFibrations :
    CategoryWithFibrations (SimplicialObject (AlgCat.{u} A)) :=
  ⟨(trivialCofibrations _).rlp⟩

end AlgCat.modelCategoryQuillen

namespace CommAlgCat.modelCategoryQuillen

variable (A : Type u) [CommRing A]

/-- Quillen's model structure on simplicial commutative `A`-algebras: weak equivalences.
See more: Rezk, Notes on the Hopkins–Miller theorem, §20.1, unnumbered.
Catalogue: ht-con-model-category-structure-on-simplicial-commutative-rings-qui. -/
scoped instance categoryWithWeakEquivalences :
    CategoryWithWeakEquivalences (SimplicialObject (CommAlgCat.{u} A)) :=
  ⟨SimplicialObject.quasiIsoVia
    (forget₂ (CommAlgCat.{u} A) (AlgCat.{u} A) ⋙ forget₂ (AlgCat.{u} A) (ModuleCat.{u} A))⟩

/-- Quillen's model structure on simplicial commutative `A`-algebras: cofibrations, the retracts
of free maps (degreewise polynomial extensions).
See more: Rezk, Notes on the Hopkins–Miller theorem, §20.1, unnumbered.
Catalogue: ht-con-model-category-structure-on-simplicial-commutative-rings-qui. -/
scoped instance categoryWithCofibrations :
    CategoryWithCofibrations (SimplicialObject (CommAlgCat.{u} A)) :=
  ⟨MorphismProperty.retracts SimplicialObject.freeMaps⟩

/-- Quillen's model structure on simplicial commutative `A`-algebras: the fibrations are the maps
with the right lifting property against the trivial cofibrations.
See more: Rezk, Notes on the Hopkins–Miller theorem, §20.1, unnumbered.
Catalogue: ht-con-model-category-structure-on-simplicial-commutative-rings-qui. -/
scoped instance categoryWithFibrations :
    CategoryWithFibrations (SimplicialObject (CommAlgCat.{u} A)) :=
  ⟨(trivialCofibrations _).rlp⟩

end CommAlgCat.modelCategoryQuillen

namespace Algebra

variable {A : Type u} [CommRing A] {P Q : Type u} [Ring P] [Algebra A P] [Ring Q] [Algebra A Q]

/-- The map `I_{P/A} → I_{Q/A}` induced by `g : P → Q`, the restriction of `g ⊗ gᵒᵖ`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §19.1, unnumbered.
Catalogue: ht-con-the-derived-bimodule-of-differentials-d-r-a. -/
noncomputable def noncommKaehlerMap (g : P →ₐ[A] Q) :
    noncommKaehler A P →ₗ[A] noncommKaehler A Q where
  toFun m := ⟨Algebra.TensorProduct.map g (AlgHom.op g) m.1, by
    let _ : Module (P ⊗[A] Pᵐᵒᵖ) P := TensorProduct.Algebra.module
    let _ : Module (Q ⊗[A] Qᵐᵒᵖ) Q := TensorProduct.Algebra.module
    have key (y : P ⊗[A] Pᵐᵒᵖ) : LinearMap.toSpanSingleton (Q ⊗[A] Qᵐᵒᵖ) Q 1
        (Algebra.TensorProduct.map g (AlgHom.op g) y) =
          g (LinearMap.toSpanSingleton (P ⊗[A] Pᵐᵒᵖ) P 1 y) := by
      induction y using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul a b => simp only [TensorProduct.map_tmul, AlgHom.op_apply_apply,
          LinearMap.toSpanSingleton_apply, TensorProduct.Algebra.smul_def,
          MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, one_mul, smul_eq_mul, map_mul]
      | add x y hx hy => simp only [map_add, hx, hy]
    have hm := m.2
    simp only [noncommKaehler, LinearMap.mem_ker] at hm ⊢
    rw [key, hm, map_zero]⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' c m := Subtype.ext (map_smul (Algebra.TensorProduct.map g (AlgHom.op g)) c m.1)

end Algebra

namespace AlgCat

variable {A : Type u} [CommRing A]

/-- The unit `A → P•` of a simplicial `A`-algebra, from the constant (initial) simplicial algebra.
See more: Rezk, Notes on the Hopkins–Miller theorem, §18.3, unnumbered.
Catalogue: ht-def-cofibrant-resolution. -/
def simplicialUnit (P : SimplicialObject (AlgCat.{u} A)) :
    (SimplicialObject.const _).obj (AlgCat.of A A) ⟶ P where
  app n := ofHom (Algebra.ofId A (P.obj n))
  naturality _ _ _ := hom_ext _ (Subsingleton.elim (α := A →ₐ[A] _) _ _)

open modelCategoryQuillen in
/-- A cofibrant resolution `A → P• → R•` of a simplicial `A`-algebra: `A → P•` a cofibration and
`P• → R•` a weak equivalence, in Quillen's model structure.
See more: Rezk, Notes on the Hopkins–Miller theorem, §18.3, unnumbered.
Catalogue: ht-def-cofibrant-resolution. -/
structure CofibrantResolution (R : SimplicialObject (AlgCat.{u} A)) where
  /-- The resolving simplicial algebra `P•`. -/
  P : SimplicialObject (AlgCat.{u} A)
  /-- The map `f : P• → R•`. -/
  π : P ⟶ R
  /-- `i : A → P•` is a cofibration. -/
  cofibration_unit : Cofibration (simplicialUnit P)
  /-- `f` is a weak equivalence. -/
  weakEquivalence_π : WeakEquivalence π

/-- The augmentation `B(R)• → R` of a comonadic bar resolution of an `A`-algebra `R`, as a map to
the constant simplicial algebra: the augmentation of `B` followed by `B₋₁ ≅ R`. For the comonads
of `AlgCat.adj A` and `AlgCat.tensorAlgebraAdj A` these are the resolutions `F^{•+1}(R) → R` and
`T^{•+1}(R) → R`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §18.3, unnumbered.
Catalogue: ht-def-cofibrant-resolution. -/
def barResolutionAugmentation {G : Comonad (AlgCat.{u} A)} {R : AlgCat.{u} A}
    (B : G.BarResolution R) : B.toAugmented.left ⟶ (SimplicialObject.const _).obj R :=
  B.toAugmented.hom ≫ (SimplicialObject.const _).map B.isoRight.hom

variable {R : Type u} [Ring R] [Algebra A R] (M : Type u) [AddCommGroup M]
  [Module (R ⊗[A] Rᵐᵒᵖ) M] [Module A M] [IsScalarTower A (R ⊗[A] Rᵐᵒᵖ) M]
  {M' : Type u} [AddCommGroup M'] [Module (R ⊗[A] Rᵐᵒᵖ) M'] [Module A M']
  [IsScalarTower A (R ⊗[A] Rᵐᵒᵖ) M']

/-- `Der_A(P, M)` for an `R`-bimodule `M`, a `P`-bimodule along `π : P → R`: the `A`-linear
`d : P → M` with `d (a b) = π(a) d(b) + d(a) π(b)`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §18.3, unnumbered.
Catalogue: ht-def-derived-functors-of-associative-algebra-derivations. -/
def derivationsAlong {P : Type u} [Ring P] [Algebra A P] (π : P →ₐ[A] R) :
    Submodule A (P →ₗ[A] M) where
  carrier := {d | ∀ a b, d (a * b) =
    (π a ⊗ₜ[A] (1 : Rᵐᵒᵖ)) • d b + ((1 : R) ⊗ₜ[A] MulOpposite.op (π b)) • d a}
  add_mem' {d e} hd he a b := by
    simp only [LinearMap.add_apply, hd a b, he a b, smul_add]
    abel
  zero_mem' a b := by simp only [LinearMap.zero_apply, smul_zero, add_zero]
  smul_mem' c d hd a b := by simp only [LinearMap.smul_apply, hd a b, smul_add, smul_comm c]

variable {M} in
/-- `Der_A(P, f) : Der_A(P, M) → Der_A(P, M')`, postcomposition with an `Rᵉ`-linear `f : M → M'`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §18.3, unnumbered.
Catalogue: ht-def-derived-functors-of-associative-algebra-derivations. -/
def derivationsAlongMap {P : Type u} [Ring P] [Algebra A P] (π : P →ₐ[A] R)
    (f : M →ₗ[R ⊗[A] Rᵐᵒᵖ] M') : derivationsAlong M π →ₗ[A] derivationsAlong M' π :=
  (LinearMap.llcomp A P M M' (f.restrictScalars A)).restrict fun d hd a b => by
    simp only [LinearMap.llcomp_apply, LinearMap.coe_restrictScalars,
      hd a b, map_add, map_smul]

/-- The cosimplicial `A`-module `[n] ↦ Der_A(Pₙ, M)` of `π : P• → R`, by precomposition.
See more: Rezk, Notes on the Hopkins–Miller theorem, §18.3, unnumbered.
Catalogue: ht-def-derived-functors-of-associative-algebra-derivations. -/
def derivationsCosimplicial (P : SimplicialObject (AlgCat.{u} A))
    (π : P ⟶ (SimplicialObject.const _).obj (AlgCat.of A R)) :
    CosimplicialObject (ModuleCat.{u} A) where
  obj n := ModuleCat.of A (derivationsAlong (R := R) M (π.app (op n)).hom)
  map {n m} f := ModuleCat.ofHom <| (LinearMap.lcomp A M (P.map f.op).hom.toLinearMap).restrict
    fun d hd a b => by
      have hπ : P.map f.op ≫ π.app (op n) = π.app (op m) :=
        (π.naturality f.op).trans (Category.comp_id _)
      simp only [LinearMap.lcomp_apply, AlgHom.toLinearMap_apply, map_mul, hd _ _, ← hπ]
      rfl
  map_id n := by
    ext
    simp only [Functor.const_obj_obj, op_id, CategoryTheory.Functor.map_id, hom_id,
      AlgHom.toLinearMap_id, ConcreteCategory.hom_ofHom, LinearMap.coe_restrict_apply,
      LinearMap.lcomp_apply, LinearMap.id_coe, id_eq, ModuleCat.hom_id]
  map_comp f g := by
    ext
    simp only [Functor.const_obj_obj, op_comp, Functor.map_comp, hom_comp, AlgHom.comp_toLinearMap,
      ConcreteCategory.hom_ofHom, LinearMap.coe_restrict_apply, LinearMap.lcomp_apply,
      LinearMap.coe_comp, AlgHom.coe_toLinearMap, Function.comp_apply, ModuleCat.hom_comp]
    rfl

variable {M} in
/-- The map of cosimplicial `A`-modules `Der_A(P•, M) → Der_A(P•, M')` of an `Rᵉ`-linear
`f : M → M'`, postcomposition in each degree.
See more: Rezk, Notes on the Hopkins–Miller theorem, §18.3, unnumbered.
Catalogue: ht-def-derived-functors-of-associative-algebra-derivations. -/
def derivationsCosimplicialMap (P : SimplicialObject (AlgCat.{u} A))
    (π : P ⟶ (SimplicialObject.const _).obj (AlgCat.of A R)) (f : M →ₗ[R ⊗[A] Rᵐᵒᵖ] M') :
    derivationsCosimplicial M P π ⟶ derivationsCosimplicial M' P π where
  app n := ModuleCat.ofHom (derivationsAlongMap (R := R) (π.app (op n)).hom f)
  naturality _ _ _ := rfl

variable (A R) in
/-- An `Rᵉ`-module is an `A`-module by restriction of scalars along `A → Rᵉ`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §18.3, unnumbered.
Catalogue: ht-def-derived-functors-of-associative-algebra-derivations. -/
abbrev envModule (N : ModuleCat.{u} (R ⊗[A] Rᵐᵒᵖ)) : Module A N :=
  Module.compHom N (algebraMap A (R ⊗[A] Rᵐᵒᵖ))

/-- The restricted `A`-action of an `Rᵉ`-module is compatible with its `Rᵉ`-action.
See more: Rezk, Notes on the Hopkins–Miller theorem, §18.3, unnumbered.
Catalogue: ht-def-derived-functors-of-associative-algebra-derivations. -/
theorem isScalarTower_envModule (N : ModuleCat.{u} (R ⊗[A] Rᵐᵒᵖ)) :
    letI := envModule A R N
    IsScalarTower A (R ⊗[A] Rᵐᵒᵖ) N :=
  letI := envModule A R N
  ⟨fun a b n => by
    change (a • b) • n = (algebraMap A (R ⊗[A] Rᵐᵒᵖ) a) • b • n
    rw [← mul_smul, ← Algebra.smul_def]⟩

/-- `Der_A(P•, -)` along `π : P• → R` as a functor from `Rᵉ`-modules (`A`-modules by restriction
of scalars) to cosimplicial `A`-modules, acting by postcomposition.
See more: Rezk, Notes on the Hopkins–Miller theorem, §18.3, unnumbered.
Catalogue: ht-def-derived-functors-of-associative-algebra-derivations. -/
def derivationsCosimplicialFunctor (P : SimplicialObject (AlgCat.{u} A))
    (π : P ⟶ (SimplicialObject.const _).obj (AlgCat.of A R)) :
    ModuleCat.{u} (R ⊗[A] Rᵐᵒᵖ) ⥤ CosimplicialObject (ModuleCat.{u} A) :=
  letI (N : ModuleCat.{u} (R ⊗[A] Rᵐᵒᵖ)) := envModule A R N
  haveI := isScalarTower_envModule (A := A) (R := R)
  { obj N := derivationsCosimplicial N P π
    map f := derivationsCosimplicialMap P π f.hom
    map_id _ := rfl
    map_comp _ _ := rfl }

/-- The cochain complex functor `M ↦ Der_A(P•, M)` (alternating coface complex) of `π : P• → R`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §18.3, unnumbered.
Catalogue: ht-def-derived-functors-of-associative-algebra-derivations. -/
noncomputable def derivationsComplex (P : SimplicialObject (AlgCat.{u} A))
    (π : P ⟶ (SimplicialObject.const _).obj (AlgCat.of A R)) :
    ModuleCat.{u} (R ⊗[A] Rᵐᵒᵖ) ⥤ CochainComplex (ModuleCat.{u} A) ℕ :=
  derivationsCosimplicialFunctor P π ⋙ AlgebraicTopology.alternatingCofaceMapComplex _

/-- `Der^s_A(R, -) = H^s(Der_A(P•, -))` for a cofibrant resolution `P• → R` of the `A`-algebra `R`,
a functor from `R`-bimodules (`Rᵉ`-modules) to `A`-modules.
See more: Rezk, Notes on the Hopkins–Miller theorem, §18.3, unnumbered.
Catalogue: ht-def-derived-functors-of-associative-algebra-derivations. -/
noncomputable def derivedDerivations
    (Q : CofibrantResolution ((SimplicialObject.const _).obj (AlgCat.of A R))) (s : ℕ) :
    ModuleCat.{u} (R ⊗[A] Rᵐᵒᵖ) ⥤ ModuleCat.{u} A :=
  derivationsComplex Q.P Q.π ⋙ HomologicalComplex.homologyFunctor _ _ s

variable {P Q : Type u} [Ring P] [Algebra A P] [Ring Q] [Algebra A Q]

variable (A R) in
/-- `Rᵉ ⊗[A] I_{P/A}`, an `Rᵉ`-module through the left factor.
See more: Rezk, Notes on the Hopkins–Miller theorem, §19.1, unnumbered.
Catalogue: ht-con-the-derived-bimodule-of-differentials-d-r-a. -/
abbrev differentialsTensor (P : Type u) [Ring P] [Algebra A P] : Type u :=
  (R ⊗[A] Rᵐᵒᵖ) ⊗[A] Algebra.noncommKaehler A P

/-- The relations `πᵉ(x) ⊗ m = 1 ⊗ x m` presenting `Rᵉ ⊗_{Pᵉ} I_{P/A}` from `Rᵉ ⊗[A] I_{P/A}`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §19.1, unnumbered.
Catalogue: ht-con-the-derived-bimodule-of-differentials-d-r-a. -/
noncomputable def differentialsRel (π : P →ₐ[A] R) :
    Submodule (R ⊗[A] Rᵐᵒᵖ) (differentialsTensor A R P) :=
  Submodule.span _ (Set.range (α := differentialsTensor A R P)
    fun p : (P ⊗[A] Pᵐᵒᵖ) × Algebra.noncommKaehler A P =>
      Algebra.TensorProduct.map π (AlgHom.op π) p.1 ⊗ₜ[A] p.2 - 1 ⊗ₜ[A] (p.1 • p.2))

/-- Quotients of `Rᵉ ⊗[A] I_{P/A}` by `Rᵉ`-submodules: `Submodule.hasQuotient`, its ring and
module instances pinned (instance search does not unify the two additive structures of `Rᵉ`).
See more: Rezk, Notes on the Hopkins–Miller theorem, §19.1, unnumbered.
Catalogue: ht-con-the-derived-bimodule-of-differentials-d-r-a. -/
noncomputable instance instHasQuotientDifferentialsTensor :
    HasQuotient (differentialsTensor A R P)
      (Submodule (R ⊗[A] Rᵐᵒᵖ) (differentialsTensor A R P)) :=
  @Submodule.hasQuotient _ _ Algebra.TensorProduct.instRing TensorProduct.addCommGroup
    TensorProduct.leftModule

/-- The additive group of `Rᵉ ⊗_{Pᵉ} I_{P/A}`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §19.1, unnumbered.
Catalogue: ht-con-the-derived-bimodule-of-differentials-d-r-a. -/
noncomputable instance instAddCommGroupDifferentials (π : P →ₐ[A] R) :
    AddCommGroup (differentialsTensor A R P ⧸ differentialsRel π) :=
  Submodule.Quotient.addCommGroup _

/-- The `Rᵉ`-module `Rᵉ ⊗_{Pᵉ} I_{P/A}`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §19.1, unnumbered.
Catalogue: ht-con-the-derived-bimodule-of-differentials-d-r-a. -/
noncomputable instance instModuleDifferentials (π : P →ₐ[A] R) :
    Module (R ⊗[A] Rᵐᵒᵖ) (differentialsTensor A R P ⧸ differentialsRel π) :=
  Submodule.Quotient.module _

/-- `Rᵉ ⊗_{Pᵉ} I_{P/A}` as an `Rᵉ`-module, for `π : P → R`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §19.1, unnumbered.
Catalogue: ht-con-the-derived-bimodule-of-differentials-d-r-a. -/
noncomputable def differentials (π : P →ₐ[A] R) : ModuleCat.{u} (R ⊗[A] Rᵐᵒᵖ) :=
  ModuleCat.of _ (differentialsTensor A R P ⧸ differentialsRel π)

/-- `Rᵉ ⊗ I(g) : Rᵉ ⊗[A] I_{P/A} → Rᵉ ⊗[A] I_{Q/A}` for `g : P → Q`, the base change of
`Algebra.noncommKaehlerMap g` (`LinearMap.lTensor` as an `Rᵉ`-linear map).
See more: Rezk, Notes on the Hopkins–Miller theorem, §19.1, unnumbered.
Catalogue: ht-con-the-derived-bimodule-of-differentials-d-r-a. -/
noncomputable def differentialsTensorMap (g : P →ₐ[A] Q) :
    differentialsTensor A R P →ₗ[R ⊗[A] Rᵐᵒᵖ] differentialsTensor A R Q :=
  (Algebra.noncommKaehlerMap g).baseChange _

/-- The map `Rᵉ ⊗_{Pᵉ} I_{P/A} → Rᵉ ⊗_{Qᵉ} I_{Q/A}` induced by `g : P → Q` over `R`
(`πQ ∘ g = πP`): `Submodule.mapQ` of `differentialsTensorMap g`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §19.1, unnumbered.
Catalogue: ht-con-the-derived-bimodule-of-differentials-d-r-a. -/
noncomputable def differentialsMap {πP : P →ₐ[A] R} {πQ : Q →ₐ[A] R} (g : P →ₐ[A] Q)
    (h : πQ.comp g = πP) : differentials πP ⟶ differentials πQ :=
  ModuleCat.ofHom <| @Submodule.mapQ _ _ Algebra.TensorProduct.instRing TensorProduct.addCommGroup
    TensorProduct.leftModule (differentialsRel πP) _ _ Algebra.TensorProduct.instRing
    TensorProduct.addCommGroup TensorProduct.leftModule (RingHom.id _) (differentialsRel πQ)
    (differentialsTensorMap g) <| Submodule.span_le.2 <| by
      rintro _ ⟨⟨x, m⟩, rfl⟩
      refine Submodule.subset_span ⟨(Algebra.TensorProduct.map g (AlgHom.op g) x,
        Algebra.noncommKaehlerMap g m), ?_⟩
      have h1 : Algebra.TensorProduct.map πQ (AlgHom.op πQ) (Algebra.TensorProduct.map g
          (AlgHom.op g) x) = Algebra.TensorProduct.map πP (AlgHom.op πP) x := by
        rw [← h, ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp]
        rfl
      have h2 : Algebra.TensorProduct.map g (AlgHom.op g) x • Algebra.noncommKaehlerMap g m =
          Algebra.noncommKaehlerMap g (x • m) :=
        Subtype.ext (map_mul (Algebra.TensorProduct.map g (AlgHom.op g)) x m.1).symm
      simp only [differentialsTensorMap, map_sub, LinearMap.baseChange_tmul, h1, h2]

/-- The simplicial `Rᵉ`-module `[n] ↦ Rᵉ ⊗_{Pₙᵉ} I_{Pₙ/A}` of `π : P• → R`, with the maps
`differentialsMap` of the structure maps of `P•`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §19.1, unnumbered.
Catalogue: ht-con-the-derived-bimodule-of-differentials-d-r-a. -/
noncomputable def differentialsSimplicial (P : SimplicialObject (AlgCat.{u} A))
    (π : P ⟶ (SimplicialObject.const _).obj (AlgCat.of A R)) :
    SimplicialObject (ModuleCat.{u} (R ⊗[A] Rᵐᵒᵖ)) where
  obj n := differentials (R := R) (π.app n).hom
  map {n m} f := differentialsMap (P.map f).hom
    (congrArg Hom.hom (show P.map f ≫ π.app m = π.app n from
      (π.naturality f).trans (Category.comp_id _)))
  map_id n := by
    ext x
    induction x using Submodule.Quotient.induction_on with | _ y => ?_
    induction y using TensorProduct.induction_on with
    | zero => exact (map_zero _).trans (map_zero _).symm
    | tmul r m =>
      change Submodule.Quotient.mk (r ⊗ₜ Algebra.noncommKaehlerMap _ m) =
        Submodule.Quotient.mk (r ⊗ₜ m)
      congr 2
      refine Subtype.ext ?_
      change Algebra.TensorProduct.map (P.map (𝟙 n)).hom (AlgHom.op (P.map (𝟙 n)).hom) m.1 = m.1
      rw [P.map_id, hom_id, show AlgHom.op (AlgHom.id A (P.obj n)) = AlgHom.id A (P.obj n)ᵐᵒᵖ
        from rfl, Algebra.TensorProduct.map_id]
      rfl
    | add y z hy hz => exact (map_add _ _ _).trans ((congrArg₂ (· + ·) hy hz).trans
        (map_add _ _ _).symm)
  map_comp f g := by
    ext x
    induction x using Submodule.Quotient.induction_on with | _ y => ?_
    induction y using TensorProduct.induction_on with
    | zero => exact (map_zero _).trans (map_zero _).symm
    | tmul r m =>
      change Submodule.Quotient.mk (r ⊗ₜ Algebra.noncommKaehlerMap _ m) =
        Submodule.Quotient.mk (r ⊗ₜ Algebra.noncommKaehlerMap _ (Algebra.noncommKaehlerMap _ m))
      congr 2
      refine Subtype.ext ?_
      change Algebra.TensorProduct.map (P.map (f ≫ g)).hom (AlgHom.op (P.map (f ≫ g)).hom) m.1 =
        Algebra.TensorProduct.map (P.map g).hom (AlgHom.op (P.map g).hom)
          (Algebra.TensorProduct.map (P.map f).hom (AlgHom.op (P.map f).hom) m.1)
      rw [P.map_comp, hom_comp, ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp]
      rfl
    | add y z hy hz => exact (map_add _ _ _).trans ((congrArg₂ (· + ·) hy hz).trans
        (map_add _ _ _).symm)

/-- `D_{R/A} = Rᵉ ⊗_{P•ᵉ} I_{P•/A}` for a cofibrant resolution `P• → R`: the alternating face map
complex of the simplicial `Rᵉ`-module `differentialsSimplicial`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §19.1, unnumbered.
Catalogue: ht-con-the-derived-bimodule-of-differentials-d-r-a. -/
noncomputable def derivedDifferentials
    (Q : CofibrantResolution ((SimplicialObject.const _).obj (AlgCat.of A R))) :
    ChainComplex (ModuleCat.{u} (R ⊗[A] Rᵐᵒᵖ)) ℕ :=
  (AlgebraicTopology.alternatingFaceMapComplex _).obj (differentialsSimplicial Q.P Q.π)

end AlgCat
