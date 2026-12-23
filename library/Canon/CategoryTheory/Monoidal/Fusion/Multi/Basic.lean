import Canon.CategoryTheory.Monoidal.Fusion.Grothendieck
import Canon.CategoryTheory.Monoidal.Functor.Strong
import Canon.TensorCat.Component
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Center
import Mathlib.CategoryTheory.Monoidal.Bimod
import Mathlib.CategoryTheory.Monoidal.Internal.Module
import Mathlib.RingTheory.SimpleModule.Basic

universe w v u v' u'

namespace CategoryTheory

open MonoidalCategory Limits

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace MonoidalCategory

variable (C) in
/-- A monoidal category is indecomposable if it is nonzero and is not monoidally equivalent to a
product `C₁ × C₂` (the direct sum, with componentwise tensor product) of two nonzero ones.
For multi-fusion `C` we read the notion in the source as
`IsMultifusionCategory k C ∧ IsIndecomposable C`; here `C₁`, `C₂` range over all monoidal
categories, wider than the nonzero multi-fusion `C₁`, `C₂` of p. 7, and the equivalence need not
be `k`-linear. For multi-fusion `C`, indecomposability gives the condition over multi-fusion
factors and `k`-linear equivalences by specialising the quantifier.
Our convention, not printed by ENO: the zero category is not indecomposable.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2.4, unnumbered, p. 7.
See more: Freed–Teleman, Gapped boundary theories in three dimensions, p. 48, prose.
Catalogue: qt-def-indecomposable-multi-fusion-category. -/
def IsIndecomposable : Prop :=
  (∃ X : C, ¬ IsZero X) ∧ ∀ (C₁ C₂ : Type u) [Category.{v} C₁] [Category.{v} C₂]
    [MonoidalCategory C₁] [MonoidalCategory C₂], Nonempty (MonoidalEquivalence C (C₁ × C₂)) →
      (∀ X : C₁, IsZero X) ∨ ∀ X : C₂, IsZero X

section

variable [Preadditive C] [Linear k C]

open Classical in
/-- The scalar of `t ∈ End(𝟙)` on the unit summand `𝟙_p`: the unique `c ∈ k` with
`p ∘ t = c • p` (so `t` acts on `𝟙_p` by `c`), and `0` when there is no unique such `c`.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2.4, unnumbered, p. 7.
Catalogue: qt-def-global-dimension-of-an-off-diagonal-component. -/
noncomputable def unitComponentScalar (p t : 𝟙_ C ⟶ 𝟙_ C) : k :=
  if h : ∃! c : k, p ≫ t = c • p then h.exists.choose else 0

/-- Auxiliary: the formula `Tr_V(g) · Tr_{V*}((g⁻¹)*)` for any `p, q ∈ End(𝟙)` and `g : V** ≅ V`,
the first trace read at `p`, the second at `q` (left duals; cf. `squaredNorm`); it is `0` when `p`
or `q` has no scalar there. The printed `|V|²` is `componentSquaredNormOfPrimitive`.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2.4, unnumbered, p. 7 (auxiliary; the
printed notion is `componentSquaredNormOfPrimitive`).
Catalogue: qt-def-global-dimension-of-an-off-diagonal-component. -/
noncomputable def componentSquaredNorm [LeftRigidCategory C] (p q : 𝟙_ C ⟶ 𝟙_ C) (x : C)
    (h : Nonempty ((ᘁ(ᘁx)) ≅ x)) : k :=
  unitComponentScalar k p (η_ (ᘁ(ᘁx)) (ᘁx) ≫ h.some.hom ▷ (ᘁx) ≫ ε_ (ᘁx) x) *
    unitComponentScalar k q
      (η_ (ᘁ(ᘁ(ᘁx))) (ᘁ(ᘁx)) ≫ leftAdjointMate h.some.inv ▷ (ᘁ(ᘁx)) ≫ ε_ (ᘁ(ᘁx)) (ᘁx))

/-- The squared norm `|V|² = Tr_V(g) · Tr_{V*}((g⁻¹)*)` of `V ∈ C_{pq}` for `g : V** ≅ V`, where
`p`, `q` are primitive idempotents of `End(𝟙)` (the unit summands `𝟙_i`, `𝟙_j` of the print) and
`V ∈ C_{pq}`; the first trace is read in `End(𝟙_p) = k`, the second in `End(𝟙_q) = k` (left duals).
For rigid `C` and `End V = k`, agreement with the printed right-dual formula is
`MultiBasicFurtherChecks.componentSquaredNorm_eq_rightDualFormula` (see `componentGlobalDim`).
Simplicity of V (printed) is not bound here; users carry it. Nor is `End(𝟙_p) = k` bound: where a
trace has no unique scalar at `p` or `q`, the value is the fallback `0`.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2.4, unnumbered, p. 7.
Catalogue: qt-def-global-dimension-of-an-off-diagonal-component. -/
noncomputable def componentSquaredNormOfPrimitive [LeftRigidCategory C] (p q : 𝟙_ C ⟶ 𝟙_ C)
    (_hp : p ≠ 0 ∧ p ≫ p = p ∧ ∀ e : 𝟙_ C ⟶ 𝟙_ C, e ≫ e = e → p ≫ e = p ∨ p ≫ e = 0)
    (_hq : q ≠ 0 ∧ q ≫ q = q ∧ ∀ e : 𝟙_ C ⟶ 𝟙_ C, e ≫ e = e → q ≫ e = q ∨ q ≫ e = 0)
    (x : C) (_hx : TensorCat.componentSubcategory p q x) (h : Nonempty ((ᘁ(ᘁx)) ≅ x)) : k :=
  componentSquaredNorm k p q x h

open Classical in
/-- Auxiliary: the sum `Σ_{V ∈ Irr(C_{pq})} |V|²` for any `p, q ∈ End(𝟙)`; a simple `V` with no
isomorphism `V** ≅ V` (read with left duals, `ᘁᘁV ≅ V`) contributes `0`. Each `|V|²` is
`componentSquaredNorm`, built from left duals; a trace with no unique scalar at `p` or `q` gives
the fallback `0`. If infinitely many classes give a nonzero term, `∑ᶠ` returns `0`.
The printed `dim C_{pq}` is `componentGlobalDimOfPrimitive`. Each summand uses the chosen
isomorphism `ᘁᘁV ≅ V`. For nonzero `V` with `End V = k` the value does not depend on that choice
(`MonoidalCategory.componentSquaredNorm_eq_of_iso`). In a rigid category `ᘁᘁV ≅ V` exists iff
`V ≅ Vᘁᘁ` does (`MultiBasicFurtherChecks.nonempty_leftDual_leftDual_iso_iff`).
Agreement for every g, when `End V = k`:
`MultiBasicFurtherChecks.componentSquaredNorm_eq_rightDualFormula`; representative:
`componentSquaredNorm_congr_iso`; dual: `componentSquaredNorm_rightDual`.
The sum in the printed right-dual form, for rigid `C` with `End V = k` for simple `V`:
`MultiBasicFurtherChecks.componentGlobalDim_eq_sum_rightDualFormula`.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2.4, unnumbered, p. 7 (auxiliary; the
printed notion is `componentGlobalDimOfPrimitive`).
Catalogue: qt-def-global-dimension-of-an-off-diagonal-component. -/
noncomputable def componentGlobalDim [LeftRigidCategory C] (p q : 𝟙_ C ⟶ 𝟙_ C) : k :=
  ∑ᶠ (V : SimpleClass C) (_ : TensorCat.componentSubcategory p q V.1.out),
    if h : Nonempty ((ᘁ(ᘁV.1.out)) ≅ V.1.out) then componentSquaredNorm k p q V.1.out h else 0

/-- The global dimension `dim C_{pq} = Σ_{V ∈ Irr(C_{pq})} |V|²` of a (possibly off-diagonal)
component, for primitive idempotents `p`, `q` of `End(𝟙)` (the unit summands `𝟙_i`, `𝟙_j`); a
simple `V` with no isomorphism `V** ≅ V` (read with left duals, `ᘁᘁV ≅ V`) contributes `0`.
Each `|V|²` is built from left duals; a trace with no unique scalar at `p` or `q` gives the
fallback `0`. If infinitely many classes give a nonzero term, `∑ᶠ` returns `0`.
This realises the component dimension `dim C_{pq}` only; the total dimension
`dim C = Σ_{X ∈ O(C)} |X|²` over all simple objects of `C` is not declared here.
Agreement for every g, when `End V = k`:
`MultiBasicFurtherChecks.componentSquaredNorm_eq_rightDualFormula`;
representative: `componentSquaredNorm_congr_iso`; dual: `componentSquaredNorm_rightDual`.
The sum in the printed right-dual form, for rigid `C` with `End V = k` for simple `V`:
`MultiBasicFurtherChecks.componentGlobalDim_eq_sum_rightDualFormula`.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2.4, unnumbered, p. 7.
Catalogue: qt-def-global-dimension-of-an-off-diagonal-component. -/
noncomputable def componentGlobalDimOfPrimitive [LeftRigidCategory C] (p q : 𝟙_ C ⟶ 𝟙_ C)
    (_hp : p ≠ 0 ∧ p ≫ p = p ∧ ∀ e : 𝟙_ C ⟶ 𝟙_ C, e ≫ e = e → p ≫ e = p ∨ p ≫ e = 0)
    (_hq : q ≠ 0 ∧ q ≫ q = q ∧ ∀ e : 𝟙_ C ⟶ 𝟙_ C, e ≫ e = e → q ≫ e = q ∨ q ≫ e = 0) : k :=
  componentGlobalDim k p q

end

variable (C) (D : Type u') [Category.{v'} D] [MonoidalCategory D]

/-- The indecomposable multi-fusion category `D` is a quotient category of the indecomposable
multi-fusion category `C`: some tensor functor `F : C ⥤ D` (strong monoidal, additive,
`k`-linear, faithful and exact) has every object of `D` a subobject of some `F(X)`. By our
convention the zero category is not indecomposable, hence no quotient of itself.
See more: Etingof–Nikshych–Ostrik, On fusion categories, Remark 2.34.
Catalogue: qt-def-quotient-category. -/
def IsQuotientCategory [Abelian C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RigidCategory C] [IsMultifusionCategory k C] [Abelian D] [Linear k D] [MonoidalPreadditive D]
    [MonoidalLinear k D] [RigidCategory D] [IsMultifusionCategory k D] : Prop :=
  IsIndecomposable C ∧ IsIndecomposable D ∧
  ∃ (F : C ⥤ D) (_ : F.Monoidal) (_ : F.Additive) (_ : F.Linear k) (_ : F.Faithful)
    (_ : PreservesFiniteLimits F) (_ : PreservesFiniteColimits F),
      ∀ Y : D, ∃ (X : C) (f : Y ⟶ F.obj X), Mono f

end MonoidalCategory

/-- A functor `F : C ⥤ D` is *surjective* (*dominant*) if every simple object of `D` is a
subobject of `F(T)` for some `T` (for tensor functors between multi-fusion categories).
See more: Etingof–Nikshych–Ostrik, On fusion categories, §5.7, prose.
Catalogue: qt-def-surjective-dominant-tensor-functor. -/
def Functor.IsDominant {D : Type u'} [Category.{v'} D] [HasZeroMorphisms D] (F : C ⥤ D) : Prop :=
  ∀ Y : D, Simple Y → ∃ (X : C) (f : Y ⟶ F.obj X), Mono f

variable (C) in
/-- The induction functor `C ⥤ Z(C)`, defined as the left adjoint of the forgetful functor
`Z(C) ⥤ C`: `Hom_{Z(C)}(I(V), X) = Hom_C(V, X)`. Its existence (true for fusion `C`) is a
standing assumption.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §5.8, unnumbered.
See more: Kirillov–Balsam, Turaev–Viro invariants as an extended TQFT, Theorem 2.3, prose.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §9.2, unnumbered.
Catalogue: qt-def-induction-functor-to-the-drinfeld-center. -/
noncomputable def Center.induction [(Center.forget C).IsRightAdjoint] : C ⥤ Center C :=
  (Center.forget C).leftAdjoint

section Plumbing

/-- `X ⊗ −` and `− ⊗ X` are isomorphic on `k`-modules, so `− ⊗ X` preserves colimits; this is
what `Bimod.monBicategory` needs to tensor bimodules over `k`-algebras (plumbing).
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2.5, unnumbered, p. 7.
Plumbing for `AlgCat.Bimodules` (qt-def-fiber-functor-2). -/
instance _root_.ModuleCat.preservesColimitsOfSize_tensorRight_ofTensorLeft (X : ModuleCat.{w} k) :
    PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
  preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight X)

end Plumbing

/-- `A-bimod`: bimodules over a `k`-algebra `A` in `Vec_k`, monoidal under `⊗_A` (the endomorphism
category of `A` in Mathlib's bicategory of monoids, bimodules and intertwiners).
Width: all k-central A-A-bimodules, not necessarily finite-dimensional; X ⊗ Y = X ⊗_A Y.
ENO p. 7 uses R-bimod and does not define it there.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2.5, unnumbered, p. 7.
Catalogue: qt-def-fiber-functor-2. -/
abbrev _root_.AlgCat.Bimodules (A : Type w) [Ring A] [Algebra k A] : Type _ :=
  @EndMonoidal _ Bimod.monBicategory (ModuleCat.MonModuleEquivalenceAlgebra.inverse.obj
    (AlgCat.of k A))

variable (C) [Preadditive C] [Linear k C]

/-- A *fiber functor* `C ⥤ R-bimod` for a finite-dimensional semisimple `k`-algebra `R`: an exact
faithful tensor functor, `k`-linear on underlying vector spaces. For `R = k` see `FiberFunctor`.
C not assumed multi-fusion, k any field; the functor is monoidal (unit included) and `k`-linear
on underlying vector spaces.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2.5, unnumbered, p. 7.
Catalogue: qt-def-fiber-functor-2. -/
structure BimodFiberFunctor (R : Type w) [Ring R] [Algebra k R] [FiniteDimensional k R]
    [IsSemisimpleRing R] where
  /-- The underlying functor to `R`-bimodules. -/
  toFunctor : C ⥤ AlgCat.Bimodules k R
  [monoidal : toFunctor.Monoidal]
  [faithful : toFunctor.Faithful]
  [preservesFiniteLimits : PreservesFiniteLimits toFunctor]
  [preservesFiniteColimits : PreservesFiniteColimits toFunctor]
  [additive : (toFunctor ⋙ Bimod.forget _).Additive]
  [linear : (toFunctor ⋙ Bimod.forget _).Linear k]

attribute [instance] BimodFiberFunctor.monoidal BimodFiberFunctor.faithful
  BimodFiberFunctor.preservesFiniteLimits BimodFiberFunctor.preservesFiniteColimits
  BimodFiberFunctor.additive BimodFiberFunctor.linear

variable {k C} {R : Type w} [Ring R] [Algebra k R] [FiniteDimensional k R] [IsSemisimpleRing R]

/-- The `k`-algebra `A = End_k(F)` of natural endomorphisms of the composite of a fiber functor
`F` with the forgetful functor `R-bimod ⥤ Vec_k` (multiplication `a * b = b ≫ a`).
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2.5, unnumbered, p. 7 (setup for
Theorem 2.20).
Catalogue: qt-con-endomorphism-algebra-of-a-fiber-functor. -/
abbrev BimodFiberFunctor.EndAlgebra (F : BimodFiberFunctor k C R) : Type _ :=
  End (F.toFunctor ⋙ Bimod.forget _)

end CategoryTheory
