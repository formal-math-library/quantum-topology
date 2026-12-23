import Canon.Algebra.Homology.DerivedCategory.Basic
import Canon.Algebra.Homology.HModelStructure
import Canon.Algebra.Module.GradedModule.TensorHom
import Mathlib.CategoryTheory.GradedObject
import Mathlib.CategoryTheory.Triangulated.SpectralObject

universe v u v' u'

open CategoryTheory Limits Opposite

namespace HomotopyCategory

variable (C : Type u) [Category.{v} C] [Preadditive C]

/-- The objects of `K(S)`: classes in the homotopy category whose underlying cochain complex is
bounded, i.e. has `M^i = 0` for `|i| ≫ 0`. (Not closed under isomorphism, as Mathlib's `plus`.)
See more: Khovanov, A functor-valued invariant of tangles, §2.6.b, unnumbered.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §7, unnumbered (p. 81).
See more: Rouquier, 2-Kac-Moody algebras, §2.1, unnumbered.
Catalogue: qt-con-homotopy-category-of-an-additive-category. -/
def bounded : ObjectProperty (HomotopyCategory C (ComplexShape.up ℤ)) :=
  fun K ↦ CochainComplex.bounded C K.as

/-- `K(S)`: bounded complexes over `S`, with morphisms taken modulo null-homotopic maps of the
form `h d_M + d_N h`. Here it is the full subcategory of bounded objects of the homotopy
category of complexes indexed by `ComplexShape.up ℤ`.
See more: Khovanov, A functor-valued invariant of tangles, §2.6.b, unnumbered.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §7, unnumbered (p. 81).
See more: Rouquier, 2-Kac-Moody algebras, §2.1, unnumbered.
Catalogue: qt-con-homotopy-category-of-an-additive-category. -/
abbrev Bounded : Type _ := (bounded C).FullSubcategory

end HomotopyCategory

namespace CochainComplex

variable {V : Type u} [Category.{v} V] [HasZeroMorphisms V] {D : Type u'} [Category.{v'} D]
  (gr : V ⥤ GradedObject ℤ D)

/-- BGS's condition `C↑`: the degree-`j` part `C_i^j` of the `i`-th term vanishes for `i ≫ 0` and
for `i + j ≪ 0`; `gr` takes an object (a graded `Tλ`-module) to its family of graded pieces.
The differential raises `i` (`C^i ⟶ C^{i+1}`), as in the source's resolution
`⋯ → T(-2n) → ⋯ → T(-2) → T`, which lies in `C↑` with `T(-2n)` in degree `-n`.
See more: Webster, Knot invariants and higher representation theory, p. 59, prose before Thm 5.28.
Catalogue: qt-def-the-category-c-t-of-bounded-complexes-of-graded-modules. -/
def boundedUp : ObjectProperty (CochainComplex V ℤ) :=
  fun K ↦ ∃ a b : ℤ, ∀ i j : ℤ, (b < i ∨ i + j < a) → IsZero ((gr.obj (K.X i)) j)

/-- The category `C↑(Tλ)` of complexes of graded modules satisfying `boundedUp`.
See more: Webster, Knot invariants and higher representation theory, p. 59, prose before Thm 5.28.
Catalogue: qt-def-the-category-c-t-of-bounded-complexes-of-graded-modules. -/
abbrev BoundedUp : Type _ := (boundedUp gr).FullSubcategory

end CochainComplex

namespace GradedModule

variable (R : Type u) [CommRing R]

/-- The dual `M*` of a graded module, `(M*)_j = Hom(M_{-j}, R)` (`GradedModule.Dual`), and the
dual map `f* : N* ⟶ M*`, `φ ↦ φ ∘ f`, of a degree-preserving `f : M ⟶ N`.
See more: Khovanov, A categorification of the Jones polynomial, §7.3, unnumbered.
Catalogue: qt-def-graded-dual-module. -/
noncomputable def dualFunctor :
    (GradedObject ℤ (ModuleCat.{u} R))ᵒᵖ ⥤ GradedObject ℤ (ModuleCat.{u} R) where
  obj M j := ModuleCat.of R (Dual R (fun k ↦ (M.unop k : Type u)) j)
  map {M N} f j := ModuleCat.ofHom (LinearMap.pi fun p ↦ (f.unop p.1).hom.dualMap ∘ₗ
    LinearMap.proj (R := R) (φ := fun p : {i : ℤ // i + j = 0} ↦ Module.Dual R (M.unop p.1)) p)
  map_id _ := GradedObject.hom_ext _ _ fun _ ↦ by ext φ p x; rfl
  map_comp _ _ := GradedObject.hom_ext _ _ fun _ ↦ by ext φ p x; rfl

/-- The dual map is precomposition: `f*(φ) = φ ∘ f` on each graded piece.
See more: Khovanov, A categorification of the Jones polynomial, §7.3, unnumbered.
Catalogue: qt-def-graded-dual-module. -/
@[simp]
lemma dualFunctor_map_hom_apply {M N : (GradedObject ℤ (ModuleCat.{u} R))ᵒᵖ} (f : M ⟶ N)
    (j : ℤ) (φ : (((dualFunctor R).obj M) j : Type u)) (p : {i : ℤ // i + j = 0}) :
    ((dualFunctor R).map f j).hom φ p = (f.unop p.1).hom.dualMap (φ p) := rfl

end GradedModule

namespace CochainComplex

variable {R : Type u} [CommRing R]

/-- The dual `C*` of a cochain complex of graded modules: `(C*)^i = (C^{-i})*`, with
differential `(d*)^i` the dual map of `d^{-i-1}`, no sign.
See more: Khovanov, A categorification of the Jones polynomial, §7.3, unnumbered.
Catalogue: qt-def-dual-cochain-complex. -/
noncomputable def gradedDual (K : CochainComplex (GradedObject ℤ (ModuleCat.{u} R)) ℤ) :
    CochainComplex (GradedObject ℤ (ModuleCat.{u} R)) ℤ where
  X i := (GradedModule.dualFunctor R).obj (op (K.X (-i)))
  d i j := (GradedModule.dualFunctor R).map (K.d (-j) (-i)).op
  shape i j hij := by
    rw [K.shape (-j) (-i) (by simp only [ComplexShape.up_Rel] at hij ⊢; omega)]
    exact GradedObject.hom_ext _ _ fun _ ↦ by
      ext φ; funext p; ext x
      simp only [op_zero, GradedModule.dualFunctor_map_hom_apply, unop_zero,
        GradedObject.zero_apply, ModuleCat.hom_zero, LinearMap.dualMap_apply,
        LinearMap.zero_apply, map_zero]
      rfl
  d_comp_d' i j k _ _ := by
    rw [← Functor.map_comp, ← op_comp, K.d_comp_d]
    exact GradedObject.hom_ext _ _ fun _ ↦ by
      ext φ; funext p; ext x
      simp only [op_zero, GradedModule.dualFunctor_map_hom_apply, unop_zero,
        GradedObject.zero_apply, ModuleCat.hom_zero, LinearMap.dualMap_apply,
        LinearMap.zero_apply, map_zero]
      rfl

end CochainComplex

namespace HomologicalComplex

variable {V : Type u} [Category.{v} V] [Preadditive V] [HasZeroObject V] [HasBinaryBiproducts V]
  {α : Type u'} {c : ComplexShape α}

/-- A core decomposition `M ≅ Core(M) ⊕ Ct(M)`: `Ct(M)` is contractible and `Core(M)` has no
nonzero contractible direct summand. Existence and uniqueness up to isomorphism of `Core(M)` are
Khovanov's Proposition 18 (catalogued separately).
See more: Khovanov, A functor-valued invariant of tangles, §5.1, unnumbered (after Prop 18).
Catalogue: qt-def-core-of-a-complex. -/
structure CoreDecomposition (M : HomologicalComplex V c) where
  /-- The core `Core(M)`. -/
  core : HomologicalComplex V c
  /-- The contractible complement `Ct(M)`. -/
  contractiblePart : HomologicalComplex V c
  /-- The decomposition `M ≅ Core(M) ⊕ Ct(M)`. -/
  iso : M ≅ core ⊞ contractiblePart
  /-- `Ct(M)` is contractible. -/
  isContractible_contractiblePart : contractiblePart.IsContractible
  /-- Every contractible direct summand of `Core(M)` is zero. -/
  isZero_of_summand : ∀ (N : HomologicalComplex V c) (i : N ⟶ core) (p : core ⟶ N),
    i ≫ p = 𝟙 N → N.IsContractible → IsZero N

end HomologicalComplex

namespace CategoryTheory.Triangulated.SpectralObject

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (X : SpectralObject C ℤ)

/-- The term `C_n = F(n-1, n)[-n]` of the complex of a `ℤ`-complex `F`, read in the homotopy
category as the spectral object `X` (`X.ω₁` on `n - 1 ⟶ n` is `F(n-1, n)`).
See more: Lurie, Higher Algebra, Remark 1.2.2.3.
Catalogue: qt-con-chain-complex-in-the-homotopy-category-associated-to-a-z-com. -/
noncomputable def complexX (n : ℤ) : C :=
  (X.ω₁.obj (ComposableArrows.mk₁ (homOfLE (show n - 1 ≤ n by omega))))⟦-n⟧

/-- The differential `d_n : C_n ⟶ C_{n-1}`: the boundary map
`δ : F(n-1, n) ⟶ F(n-2, n-1)[1]` shifted by `-n`, with `[1][-n] ≅ [-(n-1)]`.
See more: Lurie, Higher Algebra, Remark 1.2.2.3.
Catalogue: qt-con-chain-complex-in-the-homotopy-category-associated-to-a-z-com. -/
noncomputable def complexD (n : ℤ) : X.complexX n ⟶ X.complexX (n - 1) :=
  (X.δ (homOfLE (show n - 1 - 1 ≤ n - 1 by omega)) (homOfLE (show n - 1 ≤ n by omega)))⟦-n⟧' ≫
    (shiftFunctorAdd' C 1 (-n) (-(n - 1)) (by omega)).inv.app _

end CategoryTheory.Triangulated.SpectralObject
