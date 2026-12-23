import Mathlib.Algebra.Category.FGModuleCat.Basic
import Canon.CategoryTheory.Linear.DivisionSemisimple
import Canon.CategoryTheory.Linear.FiniteSemisimple
import Canon.CategoryTheory.Linear.FiniteSemisimple.Sanity
import Canon.Lemmas.CategoryTheory.Linear.DivisionSemisimpleFinite
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Field.Opposite
import Mathlib.Algebra.Quaternion
import Mathlib.Analysis.Quaternion
import Mathlib.CategoryTheory.ObjectProperty.Equivalence
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Tests for semisimple linear categories

* Examples: the category `Vec_D` of a division algebra of finite dimension, in particular the
  finite-dimensional vector spaces, and over the real numbers the categories of the complex
  numbers and of the quaternions; the direct sum of the categories of finitely many division
  algebras; with no block at all, the category of the zero vector spaces.
* Properties: semisimplicity passes along linear equivalences; a semisimple category has
  finite-dimensional spaces of morphisms and a zero object, and its monomorphisms split.
* Non-examples: the category of all vector spaces, and the finite-dimensional modules over the
  dual numbers, an algebra of finite dimension that is not a division algebra.
* The cited source's notion: a direct sum of finitely many copies of the finite-dimensional
  vector spaces is semisimple, and over an algebraically closed field every semisimple
  category is one.
* The notion through simple objects: a semisimple category is finite semisimple
  (`CategoryTheory.Linear.IsFiniteSemisimple`); the categories `Vec_D` satisfy both notions and
  the category of all vector spaces fails both.
* The class of finite semisimple categories: a semisimple category belongs to the class
  `CategoryTheory.IsFiniteSemisimpleCategory`, which the same notion through simple objects
  defines; the categories `Vec_D` belong to it and the category of all vector spaces does not.
-/

namespace CategoryTheory.Linear.IsSemisimpleSanity

universe w v u v' u'

open scoped ModuleCat DualNumber

open MulOpposite

variable (k : Type w) [Field k]

/-! ### Examples -/

/-- A family of functors indexed by `Fin 1` whose only member is an equivalence assembles
to an equivalence onto the product category. -/
theorem isEquivalence_pi'_fin_one {C : Type u} [Category.{v} C] {B : Fin 1 → Type u'}
    [∀ i, Category.{v'} (B i)] (F : ∀ i, C ⥤ B i) [(F 0).IsEquivalence] :
    (Functor.pi' F).IsEquivalence where
  faithful := ⟨fun {X Y} f g h => (F 0).map_injective (congrFun h 0)⟩
  full := ⟨fun {X Y} f => ⟨(F 0).preimage (f 0), by
    funext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact (F 0).map_preimage (f 0)⟩⟩
  essSurj := ⟨fun Y => ⟨(F 0).objPreimage (Y 0), ⟨Pi.isoMk fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact (F 0).objObjPreimageIso (Y 0)⟩⟩⟩

/-- The category `Vec_D` of a division algebra `D` of finite dimension is semisimple, with the
single block `D`. -/
theorem isSemisimple_finDimRightModuleCat (D : Type w) [DivisionRing D] [Algebra k D]
    [Module.Finite k D] : Linear.IsSemisimple k (FinDimRightModuleCat k D) :=
  ⟨1, fun _ => D, fun _ => inferInstance, fun _ => inferInstance, fun _ => inferInstance,
    fun _ => 𝟭 _, fun _ => inferInstance, fun _ => inferInstance, isEquivalence_pi'_fin_one _⟩

/-- The category `Vec = Vec_k` of the finite-dimensional vector spaces over a field is
semisimple. -/
theorem isSemisimple_vec : Linear.IsSemisimple k (FinDimRightModuleCat k k) :=
  isSemisimple_finDimRightModuleCat k k

/-- Over the real numbers the finite-dimensional complex vector spaces and the finite-dimensional
right modules over the quaternions form semisimple categories whose block is not the ground
field. -/
theorem isSemisimple_complex_quaternion :
    Linear.IsSemisimple ℝ (FinDimRightModuleCat ℝ ℂ) ∧
      Linear.IsSemisimple ℝ (FinDimRightModuleCat ℝ (Quaternion ℝ)) :=
  ⟨isSemisimple_finDimRightModuleCat ℝ ℂ, isSemisimple_finDimRightModuleCat ℝ (Quaternion ℝ)⟩

/-- The direct sum `Vec_{D_1} ⊕ ⋯ ⊕ Vec_{D_n}`: an object is a family of objects of the
categories `Vec_{D_i}` and a morphism is a family of morphisms. -/
structure Blocks {n : ℕ} (D : Fin n → Type w) [∀ i, Ring (D i)] [∀ i, Algebra k (D i)] where
  /-- The components of the object. -/
  obj : ∀ i, FinDimRightModuleCat k (D i)

namespace Blocks

variable {k} {n : ℕ} {D : Fin n → Type w} [∀ i, Ring (D i)] [∀ i, Algebra k (D i)]

/-- The morphisms of the direct sum are the families of morphisms of the blocks, composed
block by block. -/
instance category : Category (Blocks k D) where
  Hom X Y := ∀ i, X.obj i ⟶ Y.obj i
  id X := fun i => 𝟙 (X.obj i)
  comp f g := fun i => f i ≫ g i

/-- Morphisms of the direct sum are added block by block. -/
instance preadditive : Preadditive (Blocks k D) where
  homGroup X Y := inferInstanceAs (AddCommGroup (∀ i, X.obj i ⟶ Y.obj i))
  add_comp _ _ _ f f' g := funext fun i => Preadditive.add_comp _ _ _ (f i) (f' i) (g i)
  comp_add _ _ _ f g g' := funext fun i => Preadditive.comp_add _ _ _ (f i) (g i) (g' i)

/-- Scalars act on the morphisms of the direct sum block by block. -/
instance linear : Linear k (Blocks k D) where
  homModule X Y := inferInstanceAs (Module k (∀ i, X.obj i ⟶ Y.obj i))
  smul_comp _ _ _ c f g := funext fun i => Linear.smul_comp _ _ _ c (f i) (g i)
  comp_smul _ _ _ f c g := funext fun i => Linear.comp_smul _ _ _ (f i) c (g i)

/-- The projection of the direct sum onto its `i`-th block. -/
def proj (i : Fin n) : Blocks k D ⥤ FinDimRightModuleCat k (D i) where
  obj X := X.obj i
  map f := f i

/-- The projections of the direct sum are additive. -/
instance proj_additive (i : Fin n) : (proj (k := k) (D := D) i).Additive where

/-- The projections of the direct sum are linear. -/
instance proj_linear (i : Fin n) : (proj (k := k) (D := D) i).Linear k where

end Blocks

/-- The direct sum `Vec_{D_1} ⊕ ⋯ ⊕ Vec_{D_n}` of the categories of finitely many division
algebras of finite dimension is semisimple. -/
theorem isSemisimple_blocks {n : ℕ} (D : Fin n → Type w) [∀ i, DivisionRing (D i)]
    [∀ i, Algebra k (D i)] [∀ i, Module.Finite k (D i)] : Linear.IsSemisimple k (Blocks k D) :=
  ⟨n, D, inferInstance, inferInstance, inferInstance, Blocks.proj, inferInstance, inferInstance,
    { faithful := ⟨fun h => h⟩
      full := ⟨fun f => ⟨f, rfl⟩⟩
      essSurj := ⟨fun Y => ⟨⟨Y⟩, ⟨Iso.refl _⟩⟩⟩ }⟩

/-- The category of the zero vector spaces. -/
abbrev ZeroVec : Type _ :=
  ObjectProperty.FullSubcategory fun M : ModuleCat.{w} k => Subsingleton M

/-- The case of no block: the category of the zero vector spaces, which is equivalent to the
category with one object and one morphism, is semisimple. -/
theorem isSemisimple_zeroVec : Linear.IsSemisimple k (ZeroVec k) := by
  refine ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, ?_⟩
  exact
    { faithful := ⟨fun {_ Y} _ _ _ => by
        have := Y.property
        apply ObjectProperty.hom_ext
        apply ModuleCat.hom_ext
        exact LinearMap.ext fun x => Subsingleton.elim _ _⟩
      full := ⟨fun _ => ⟨0, funext fun i => i.elim0⟩⟩
      essSurj := ⟨fun _ => ⟨⟨ModuleCat.of k PUnit, inferInstanceAs (Subsingleton PUnit)⟩,
        ⟨Pi.isoMk fun i => i.elim0⟩⟩⟩ }

/-! ### Properties -/

/-- Semisimplicity is invariant under linear equivalences: a category that is equivalent to a
semisimple category by a linear functor is semisimple. -/
theorem of_equivalence {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    {C' : Type u'} [Category.{v'} C'] [Preadditive C'] [Linear k C'] (G : C ⥤ C') [G.Additive]
    [G.Linear k] [G.IsEquivalence] (h : Linear.IsSemisimple k C') : Linear.IsSemisimple k C := by
  obtain ⟨n, D, _, _, hfin, F, hadd, hlin, heq⟩ := h
  have := hadd
  have := hlin
  refine ⟨n, D, _, _, hfin, fun i => G ⋙ F i, fun i => inferInstance, fun i => inferInstance, ?_⟩
  change (G ⋙ Functor.pi' F).IsEquivalence
  infer_instance

/-- In a semisimple category the spaces of morphisms are finite-dimensional. -/
theorem finite_hom {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    (h : Linear.IsSemisimple k C) (X Y : C) : Module.Finite k (X ⟶ Y) :=
  IsSemisimple.finite_hom h X Y

/-- A semisimple category has a zero object: the object that corresponds to the family of the
zero modules. -/
theorem exists_isZero {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    (h : Linear.IsSemisimple k C) : ∃ Z : C, Limits.IsZero Z :=
  IsSemisimple.exists_isZero h

/-- In a semisimple category every monomorphism splits. -/
theorem exists_retraction_of_mono {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    (h : Linear.IsSemisimple k C) {X Y : C} (f : X ⟶ Y) [Mono f] : ∃ g : Y ⟶ X, f ≫ g = 𝟙 X :=
  IsSemisimple.exists_retraction_of_mono h f

/-! ### Non-examples -/

/-- The linear maps from the line to a vector space of infinite dimension do not form a
finite-dimensional space. -/
theorem not_finite_hom_moduleCat :
    ¬ Module.Finite k (ModuleCat.of k k ⟶ ModuleCat.of k (ℕ →₀ k)) := fun hfin => by
  let ev : (ModuleCat.of k k ⟶ ModuleCat.of k (ℕ →₀ k)) →ₗ[k] (ℕ →₀ k) :=
    { toFun := fun f => f.hom 1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hsurj : Function.Surjective ev := fun v =>
    ⟨ModuleCat.ofHom (LinearMap.toSpanSingleton k (ℕ →₀ k) v), by
      simp [ev]⟩
  have hF : Module.Finite k (ℕ →₀ k) := Module.Finite.of_surjective ev hsurj
  have : Finite ℕ := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := k) (ι := ℕ))
  exact not_finite ℕ

/-- The category of all vector spaces over a field is not semisimple: it has spaces of morphisms
of infinite dimension. -/
theorem not_isSemisimple_moduleCat : ¬ Linear.IsSemisimple k (ModuleCat.{w} k) := fun h =>
  not_finite_hom_moduleCat k (finite_hom k h _ _)

/-- A `k`-algebra of finite dimension, as a right module over itself, is
finite-dimensional over `k`. -/
theorem finite_self (A : Type w) [Ring A] [Algebra k A] [Module.Finite k A] :
    @Module.Finite k (ModuleCat.of Aᵐᵒᵖ A) _ _
      (ModuleCat.moduleOfAlgebraModule (ModuleCat.of Aᵐᵒᵖ A)) := by
  have heq : (ModuleCat.moduleOfAlgebraModule (ModuleCat.of Aᵐᵒᵖ A) : Module k A) =
      Algebra.toModule :=
    Module.ext' _ _ fun c a => by
      change op (algebraMap k A c) • a = c • a
      rw [op_smul_eq_mul, Algebra.smul_def, Algebra.commutes]
  change @Module.Finite k A _ _ (ModuleCat.moduleOfAlgebraModule (ModuleCat.of Aᵐᵒᵖ A))
  rw [heq]
  infer_instance

/-- The dual numbers over a field have finite dimension. -/
theorem finite_dualNumber : Module.Finite k (DualNumber k) :=
  inferInstanceAs (Module.Finite k (k × k))

/-- The regular right module of an algebra of finite dimension, an object of its
category `Vec`. -/
abbrev regular (A : Type w) [Ring A] [Algebra k A] [Module.Finite k A] :
    FinDimRightModuleCat k A :=
  ⟨ModuleCat.of Aᵐᵒᵖ A, finite_self k A⟩

variable {k}

/-- A submodule of an object of `Vec_A`, as an object of `Vec_A`. -/
def sub {A : Type w} [Ring A] [Algebra k A] (X : FinDimRightModuleCat k A)
    (p : Submodule Aᵐᵒᵖ X.obj) : FinDimRightModuleCat k A :=
  ⟨ModuleCat.of Aᵐᵒᵖ p, by
    have hX : Module.Finite k X.obj := X.property
    exact Module.Finite.of_injective (p.subtype.restrictScalars k) (Submodule.injective_subtype _)⟩

/-- The inclusion of a submodule, a morphism of `Vec_A`. -/
def subι {A : Type w} [Ring A] [Algebra k A] (X : FinDimRightModuleCat k A)
    (p : Submodule Aᵐᵒᵖ X.obj) : sub X p ⟶ X :=
  ObjectProperty.homMk (ModuleCat.ofHom p.subtype)

/-- The inclusion of a submodule is a monomorphism of `Vec_A`. -/
theorem mono_subι {A : Type w} [Ring A] [Algebra k A] (X : FinDimRightModuleCat k A)
    (p : Submodule Aᵐᵒᵖ X.obj) : Mono (subι X p) :=
  ⟨fun {Z} g h hgh => by
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun z => Subtype.ext ?_
    exact congrArg (fun t => t.hom.hom z) hgh⟩

variable (k)

/-- The finite-dimensional modules over the dual numbers `k[ε]`, an algebra of finite dimension
that is not a division algebra, do not form a semisimple category: the inclusion of the ideal
generated by `ε` in `k[ε]` is a monomorphism that does not split. -/
theorem not_isSemisimple_dualNumber :
    ¬ Linear.IsSemisimple k (FinDimRightModuleCat k (DualNumber k)) := fun h => by
  have := finite_dualNumber k
  let p : Submodule (DualNumber k)ᵐᵒᵖ (regular k (DualNumber k)).obj :=
    Submodule.span _ {(DualNumber.eps : DualNumber k)}
  have := mono_subι (regular k (DualNumber k)) p
  obtain ⟨g, hg⟩ := exists_retraction_of_mono k h (subι (regular k (DualNumber k)) p)
  have hann : ∀ y : DualNumber k, y ∈ p → y * (DualNumber.eps : DualNumber k) = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx => rw [Set.mem_singleton_iff.1 hx]; exact DualNumber.eps_mul_eps
    | zero => exact zero_mul _
    | add x y _ _ hx hy => rw [add_mul, hx, hy, add_zero]
    | smul a x _ hx =>
      change (x * a.unop) * _ = 0
      rw [mul_assoc, mul_comm a.unop, ← mul_assoc, hx, zero_mul]
  let e : p := ⟨(DualNumber.eps : DualNumber k), Submodule.subset_span rfl⟩
  have h1 : g.hom.hom (DualNumber.eps : DualNumber k) = e :=
    congrArg (fun t => t.hom.hom e) hg
  have h2 : g.hom.hom (DualNumber.eps : DualNumber k) =
      op (DualNumber.eps : DualNumber k) • g.hom.hom (1 : DualNumber k) := by
    have h := g.hom.hom.map_smul (op (DualNumber.eps : DualNumber k)) (1 : DualNumber k)
    have h' : op (DualNumber.eps : DualNumber k) • (1 : DualNumber k) = DualNumber.eps :=
      one_mul _
    rw [← h, h']
  have h3 : (DualNumber.eps : DualNumber k) = 0 := by
    have h4 := congrArg (Subtype.val : p → DualNumber k) (h1.symm.trans h2)
    exact h4.trans (hann _ (g.hom.hom (1 : DualNumber k)).2)
  have h5 := congrArg TrivSqZeroExt.snd h3
  simp at h5

/-! ### The split case and algebraically closed fields -/

/-- When the structure map `k → D` is bijective, restriction of scalars is a `k`-linear
equivalence from `Vec_D` to the category of finite-dimensional `k`-vector spaces. -/
theorem exists_equivalence_fgModuleCat (D : Type w) [Ring D] [Algebra k D]
    (hb : Function.Bijective (algebraMap k D)) :
    ∃ (E : FinDimRightModuleCat k D ≌ FGModuleCat.{w} k) (_ : E.functor.Additive)
      (_ : E.inverse.Additive), E.functor.Linear k ∧ E.inverse.Linear k := by
  have hb' : Function.Bijective (Algebra.ofId k Dᵐᵒᵖ) := op_bijective.comp hb
  let e : k ≃ₐ[k] Dᵐᵒᵖ := AlgEquiv.ofBijective (Algebra.ofId k Dᵐᵒᵖ) hb'
  let Φ : ModuleCat.{w} Dᵐᵒᵖ ≌ ModuleCat.{w} k :=
    ModuleCat.restrictScalarsEquivalenceOfRingEquiv e.toRingEquiv
  have hΦ : Φ.functor.Linear k := ModuleCat.Algebra.restrictScalarsEquivalenceOfRingEquiv_linear e
  let P : ObjectProperty (ModuleCat.{w} Dᵐᵒᵖ) := fun M => Module.Finite k M
  have h : (ModuleCat.isFG k).inverseImage Φ.functor = P := by
    funext M
    apply propext
    let ψ : (ModuleCat.restrictScalars e.toRingEquiv.toRingHom).obj M ≃ₗ[k] M :=
      { toFun := fun m => m
        invFun := fun m => m
        map_add' := fun _ _ => rfl
        map_smul' := fun c m => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact ⟨fun hM => by
      have : Module.Finite k ((ModuleCat.restrictScalars e.toRingEquiv.toRingHom).obj M) := hM
      exact Module.Finite.equiv ψ, fun hM => by
      have : Module.Finite k M := hM
      exact Module.Finite.equiv ψ.symm⟩
  have hQ : (ModuleCat.isFG k).IsClosedUnderIsomorphisms := ⟨fun {M N} i hM => by
    have : Module.Finite k M := hM
    exact Module.Finite.of_surjective i.hom.hom fun y => ⟨i.inv.hom y, by simp⟩⟩
  have hadd : (Φ.congrFullSubcategory h).functor.Additive := ⟨fun {X Y f g} => by
    apply ObjectProperty.hom_ext
    exact Φ.functor.map_add⟩
  have hlin : (Φ.congrFullSubcategory h).functor.Linear k := ⟨fun {X Y} f c => by
    apply ObjectProperty.hom_ext
    exact Φ.functor.map_smul c f.hom⟩
  exact ⟨Φ.congrFullSubcategory h, hadd, inferInstance, hlin, inferInstance⟩

/-- A category that is equivalent, by a linear equivalence, to a direct sum of finitely many
copies of the category of finite-dimensional vector spaces is
semisimple: all the blocks are the ground field. -/
theorem isSemisimple_of_equivalence_vec_pi {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] (h : (∃ (n : ℕ) (F : Fin n → C ⥤ FGModuleCat.{w} k) (_ : ∀ i, (F i).Additive),
      (∀ i, (F i).Linear k) ∧ (Functor.pi' F).IsEquivalence)) :
    Linear.IsSemisimple k C := by
  obtain ⟨n, F, hadd, hlin, heq⟩ := h
  obtain ⟨E, hE₁, hE₂, hE₃, hE₄⟩ :=
    exists_equivalence_fgModuleCat k k Function.bijective_id
  refine ⟨n, fun _ => k, fun _ => inferInstance, fun _ => inferInstance, fun _ => inferInstance,
    fun i => F i ⋙ E.inverse, fun i => inferInstance, fun i => inferInstance, ?_⟩
  change (Functor.pi' F ⋙ Functor.pi fun _ => E.inverse).IsEquivalence
  infer_instance

/-- Over an algebraically closed field every block is `Vec`, and the notion is the one of the
cited source: a linear category is semisimple exactly when it is equivalent, by a linear
equivalence, to a direct sum of finitely many copies of the category of finite-dimensional
vector spaces. -/
theorem isSemisimple_iff_equivalence_vec_pi [IsAlgClosed k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] : Linear.IsSemisimple k C ↔
      (∃ (n : ℕ) (F : Fin n → C ⥤ FGModuleCat.{w} k) (_ : ∀ i, (F i).Additive),
      (∀ i, (F i).Linear k) ∧ (Functor.pi' F).IsEquivalence) := by
  refine ⟨?_, isSemisimple_of_equivalence_vec_pi k⟩
  rintro ⟨n, D, _, _, hfin, F, hadd, hlin, heq⟩
  have hb : ∀ i, Function.Bijective (algebraMap k (D i)) := fun i =>
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  choose E hE₁ hE₂ hE₃ hE₄ using fun i => exists_equivalence_fgModuleCat k (D i) (hb i)
  refine ⟨n, fun i => F i ⋙ (E i).functor, fun i => inferInstance, fun i => inferInstance, ?_⟩
  change (Functor.pi' F ⋙ Functor.pi fun i => (E i).functor).IsEquivalence
  infer_instance

/-! ### The notion through simple objects -/

/-- A semisimple category is finite semisimple in the sense of simple objects
(`CategoryTheory.Linear.IsFiniteSemisimple`): it has finite direct sums, its idempotents split,
each of its objects is a direct sum of finitely many simple objects, nonzero morphisms between
simple objects compose to nonzero morphisms, its spaces of morphisms are finite-dimensional,
and its simple objects fall into finitely many isomorphism classes, at most one for each of
the division algebras. -/
theorem isFiniteSemisimple_of_isSemisimple {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] (h : Linear.IsSemisimple k C) : Linear.IsFiniteSemisimple k C :=
  IsSemisimple.isFiniteSemisimple h

/-- The category `Vec_D` of a division algebra of finite dimension satisfies both notions: it
is semisimple, and finite semisimple in the sense of simple objects. -/
theorem isSemisimple_and_isFiniteSemisimple_finDimRightModuleCat (D : Type w) [DivisionRing D]
    [Algebra k D] [Module.Finite k D] :
    Linear.IsSemisimple k (FinDimRightModuleCat k D) ∧
      Linear.IsFiniteSemisimple k (FinDimRightModuleCat k D) :=
  ⟨isSemisimple_finDimRightModuleCat k D,
    isFiniteSemisimple_of_isSemisimple k (isSemisimple_finDimRightModuleCat k D)⟩

/-- The category of all vector spaces over a field fails both notions: it is neither semisimple
nor finite semisimple in the sense of simple objects. -/
theorem not_isSemisimple_and_not_isFiniteSemisimple_moduleCat :
    ¬ Linear.IsSemisimple k (ModuleCat.{w} k) ∧ ¬ Linear.IsFiniteSemisimple k (ModuleCat.{w} k) :=
  ⟨not_isSemisimple_moduleCat k, fun h => not_finite_hom_moduleCat k (h.2.1 _ _)⟩

/-! ### The class of finite semisimple categories -/

/-- A semisimple category belongs to the class `CategoryTheory.IsFiniteSemisimpleCategory` of
the finite semisimple categories: every object is a direct sum of finitely many simple objects,
the spaces of morphisms are finite-dimensional, and the simple objects fall into finitely many
isomorphism classes. -/
theorem isFiniteSemisimpleCategory_of_isSemisimple {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] (h : Linear.IsSemisimple k C) : IsFiniteSemisimpleCategory C k :=
  (isFiniteSemisimple_iff_isFiniteSemisimpleCategory k).1 (isFiniteSemisimple_of_isSemisimple k h)

/-- The category `Vec_D` of a division algebra of finite dimension is semisimple and belongs to
the class `CategoryTheory.IsFiniteSemisimpleCategory`. -/
theorem isSemisimple_and_isFiniteSemisimpleCategory_finDimRightModuleCat (D : Type w)
    [DivisionRing D] [Algebra k D] [Module.Finite k D] :
    Linear.IsSemisimple k (FinDimRightModuleCat k D) ∧
      IsFiniteSemisimpleCategory (FinDimRightModuleCat k D) k :=
  ⟨isSemisimple_finDimRightModuleCat k D,
    isFiniteSemisimpleCategory_of_isSemisimple k (isSemisimple_finDimRightModuleCat k D)⟩

/-- The category of all vector spaces over a field is not semisimple and does not belong to the
class `CategoryTheory.IsFiniteSemisimpleCategory`. -/
theorem not_isSemisimple_and_not_isFiniteSemisimpleCategory_moduleCat :
    ¬ Linear.IsSemisimple k (ModuleCat.{w} k) ∧ ¬ IsFiniteSemisimpleCategory (ModuleCat.{w} k) k :=
  ⟨not_isSemisimple_moduleCat k, fun h => not_finite_hom_moduleCat k (h.finiteDimensional_hom _ _)⟩

end CategoryTheory.Linear.IsSemisimpleSanity
