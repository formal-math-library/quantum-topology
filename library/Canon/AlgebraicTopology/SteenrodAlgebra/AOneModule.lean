import Canon.AlgebraicTopology.SteenrodAlgebra.Margolis
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.Tactic.FinCases

open CategoryTheory MonoidalCategory Opposite

universe u v w w'

namespace SteenrodAlgebra

namespace AOneGenerators

variable {A : Type w} [Ring A] [Algebra (ZMod 2) A] (g : AOneGenerators A)

/-- A *cell diagram* of a graded `A(1)`-module `M` with grading `𝓜`. It consists of a homogeneous
`𝔽₂`-basis `(eᵢ)_{i ∈ ι}` of `M`, where `eᵢ` is drawn at height `degree i`, and on which `Sq¹` and
`Sq²` send every basis element to a basis element or to `0`. `sq1Edge i = some j` means
`Sq¹ eᵢ = eⱼ`, drawn as a straight edge; `sq2Edge i = some j` means `Sq² eᵢ = eⱼ`, drawn as a
curved edge. `none` means that the operation kills `eᵢ`. Any two `𝔽₂`-module structures on `M`
agree, so the basis is compatible with the `A`-action.
See more: Freed–Hopkins, Reflection positivity and invertible topological phases, §D.1, p. 120, prose.
Catalogue: qt-not-cell-diagram-of-a-module-over-the-steenrod-algebra. -/
structure CellDiagram (ι : Type w') (M : Type v) [AddCommGroup M] [Module A M]
    [Module (ZMod 2) M] (𝓜 : ℤ → AddSubgroup M) where
  /-- The chosen basis; its elements are the nodes of the diagram. -/
  basis : Module.Basis ι (ZMod 2) M
  /-- The height at which each node is drawn. -/
  degree : ι → ℤ
  /-- The basis is homogeneous: `eᵢ` has degree `degree i`. -/
  basis_mem (i : ι) : basis i ∈ 𝓜 (degree i)
  /-- The straight edges: the basis element `Sq¹ eᵢ`, if nonzero. -/
  sq1Edge : ι → Option ι
  /-- The curved edges: the basis element `Sq² eᵢ`, if nonzero. -/
  sq2Edge : ι → Option ι
  /-- `Sq¹ eᵢ` is `e_{sq1Edge i}`, or `0` if there is no straight edge out of `i`. -/
  sq1_smul (i : ι) : g.sq1 • basis i = (sq1Edge i).elim 0 basis
  /-- `Sq² eᵢ` is `e_{sq2Edge i}`, or `0` if there is no curved edge out of `i`. -/
  sq2_smul (i : ι) : g.sq2 • basis i = (sq2Edge i).elim 0 basis
  /-- A straight edge goes up by one. -/
  degree_sq1Edge (i j : ι) : sq1Edge i = some j → degree j = degree i + 1
  /-- A curved edge goes up by two. -/
  degree_sq2Edge (i j : ι) : sq2Edge i = some j → degree j = degree i + 2

/-- An `A(1)`-module `M` *has no free submodules* if `b(x) = Sq²Sq²Sq²(x) = 0` for every `x ∈ M`.
This is condition (ii) of Lemma D.8. Condition (i) says that every free `A(1)`-submodule of `M` is
zero. It needs `A(1)` as a ring, which the library does not have; its equivalence with (ii) is
Lemma D.8 (`qt-lem-equivalent-characterizations-of-having-no-free-submodules`).
See more: Freed–Hopkins, Reflection positivity and invertible topological phases, Definition D.9.
Catalogue: qt-def-a1-module-with-no-free-submodules. -/
def HasNoFreeSubmodules (M : Type v) [AddCommGroup M] [Module A M] : Prop :=
  ∀ x : M, g.bOperator M x = 0

end AOneGenerators

/-- The underlying `𝔽₂`-vector space `𝔽₂⁵` of the Joker. Its basis vector `eᵢ` is the cell of
degree `i`.
See more: Freed–Hopkins, Reflection positivity and invertible topological phases, p. 121, prose.
Catalogue: qt-def-joker-spectrum. -/
abbrev Joker : Type := Fin 5 → ZMod 2

namespace Joker

/-- The `A(1)`-action on the *Joker* `A(1)/A(1)Sq³`, which has cells `e₀, …, e₄`. `Sq¹` sends
`e₀ ↦ e₁` and `e₃ ↦ e₄`; `Sq²` sends `e₀ ↦ e₂`, `e₁ ↦ e₃` and `e₂ ↦ e₄`; every other cell goes to
`0`. In `A(1)/A(1)Sq³` these are `1, Sq¹, Sq², Sq²Sq¹, Sq²Sq²`.
See more: Freed–Hopkins, Reflection positivity and invertible topological phases, p. 121, prose.
Catalogue: qt-def-joker-spectrum. -/
def action : AOneGenerators (Module.End (ZMod 2) Joker) where
  sq1 := LinearMap.pi
    (![0, LinearMap.proj 0, 0, 0, LinearMap.proj 3] : Fin 5 → Joker →ₗ[ZMod 2] ZMod 2)
  sq2 := LinearMap.pi
    (![0, 0, LinearMap.proj 0, LinearMap.proj 1, LinearMap.proj 2] :
      Fin 5 → Joker →ₗ[ZMod 2] ZMod 2)
  sq1_mul_sq1 := LinearMap.ext fun v => funext fun j => by
    fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Module.End.mul_apply, LinearMap.pi_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, LinearMap.coe_proj, Function.eval, LinearMap.zero_apply, Pi.zero_apply]
  sq2_mul_sq2 := LinearMap.ext fun v => funext fun j => by
    fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Module.End.mul_apply, LinearMap.pi_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, LinearMap.coe_proj, Function.eval, LinearMap.zero_apply]
  sq1_sq2_sq1_sq2 := LinearMap.ext fun v => funext fun j => by
    fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Module.End.mul_apply, LinearMap.pi_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, LinearMap.coe_proj, Function.eval, LinearMap.zero_apply]

/-- The grading of the Joker: the degree-`n` part is spanned by the cell `eᵢ` with `i = n`. It is
zero outside degrees `0, …, 4`.
See more: Freed–Hopkins, Reflection positivity and invertible topological phases, p. 121, prose.
Catalogue: qt-def-joker-spectrum. -/
def grading (n : ℤ) : AddSubgroup Joker where
  carrier := {v | ∀ j : Fin 5, ((j : ℕ) : ℤ) ≠ n → v j = 0}
  add_mem' := fun ha hb j hj => by simp only [Pi.add_apply, ha j hj, hb j hj, add_zero]
  zero_mem' := fun _ _ => rfl
  neg_mem' := fun ha j hj => by simp only [Pi.neg_apply, ha j hj, neg_zero]

end Joker

/-- The input from stable homotopy theory for `ko`-module computations at the prime 2. It has a
monoidal category `C` of (2-completed) spectra with the smash product `⊗`; mod 2 cohomology
`H^*(−; 𝔽₂)`, a contravariant functor to modules over the Steenrod algebra `A`, with its grading;
the homotopy groups `πₙ`, `n ∈ ℤ`; and the connective real K-theory spectrum `ko`. The one law
recorded for `ko` is Stong's computation `H^*(ko) ≅ A//A(1) = A/(A Sq¹ + A Sq²)`, an isomorphism of
graded modules. These notions are catalogued (`ht-con-connective-real-k-theory-spectrum`,
`ht-con-adams-spectral-sequence`) but not formalized in this library.
See more: Freed–Hopkins, Reflection positivity and invertible topological phases, p. 121-122, prose.
Catalogue: qt-def-the-spectra-groups-ms-x-and-mj-x. -/
structure KoSetting (C : Type u) [Category.{v} C] [MonoidalCategory C] {A : Type w} [Ring A]
    [Algebra (ZMod 2) A] (g : AOneGenerators A) where
  /-- The operations of degree `n` in the Steenrod algebra `A`. -/
  operations : ℤ → AddSubgroup A
  /-- `A` is a graded ring. -/
  gradedRing : GradedRing operations
  /-- `Sq¹` has degree `1`. -/
  sq1_mem : g.sq1 ∈ operations 1
  /-- `Sq²` has degree `2`. -/
  sq2_mem : g.sq2 ∈ operations 2
  /-- Mod 2 cohomology `H^*(X; 𝔽₂)` as a module over the Steenrod algebra. -/
  cohomology : Cᵒᵖ ⥤ ModuleCat.{w} A
  /-- The degree-`n` part `Hⁿ(X; 𝔽₂)`. -/
  grading (X : C) : ℤ → AddSubgroup (cohomology.obj (op X))
  /-- The (2-completed) homotopy groups `πₙ`. -/
  homotopy : ℤ → C ⥤ AddCommGrpCat.{w}
  /-- The connective real K-theory spectrum `ko`. -/
  ko : C
  /-- `H^*(ko; 𝔽₂) ≅ A ⊗_{A(1)} 𝔽₂ = A/(A Sq¹ + A Sq²)`. -/
  koCohomology : cohomology.obj (op ko) ≃ₗ[A] A ⧸ Submodule.span A {g.sq1, g.sq2}
  /-- The isomorphism preserves degrees: `Hⁿ(ko; 𝔽₂)` consists of the classes of the operations of
  degree `n`. -/
  mem_grading_ko_iff (n : ℤ) (x : cohomology.obj (op ko)) :
    x ∈ grading ko n ↔ ∃ a ∈ operations n, koCohomology x = Submodule.Quotient.mk a

namespace KoSetting

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : Type w} [Ring A]
  [Algebra (ZMod 2) A] {g : AOneGenerators A} (S : KoSetting C g)

/-- A *Joker spectrum* `J`: a spectrum with an isomorphism of graded `A(1)`-modules between its
mod 2 cohomology and the Joker. Adams named the module; the spectrum is also called `J`. `J` is
data, not a chosen object, because several spectra realise the Joker.
See more: Freed–Hopkins, Reflection positivity and invertible topological phases, p. 121, prose.
Catalogue: qt-def-joker-spectrum. -/
structure JokerSpectrum where
  /-- The spectrum `J`. -/
  obj : C
  /-- The identification `H^*(J; 𝔽₂) ≅ Joker`. -/
  iso : S.cohomology.obj (op obj) ≃+ Joker
  /-- It commutes with `Sq¹`. -/
  map_sq1 (x : S.cohomology.obj (op obj)) : iso (g.sq1 • x) = Joker.action.sq1 • iso x
  /-- It commutes with `Sq²`. -/
  map_sq2 (x : S.cohomology.obj (op obj)) : iso (g.sq2 • x) = Joker.action.sq2 • iso x
  /-- It preserves degrees. -/
  mem_grading_iff (n : ℤ) (x : S.cohomology.obj (op obj)) :
    x ∈ S.grading obj n ↔ iso x ∈ Joker.grading n

/-- `MS(X)_n = πₙ(ko ∧ X)`, the abutment of the Adams spectral sequence
`Ext_{A(1)}^{s,t}(H^*X, 𝔽₂) ⇒ π_{t-s}(ko ∧ X)`. It is defined for every `X`; the source takes
`X` connective of finite type, completed at 2.
See more: Freed–Hopkins, Reflection positivity and invertible topological phases, p. 121-122, prose.
Catalogue: qt-def-the-spectra-groups-ms-x-and-mj-x. -/
def ms (X : C) (n : ℤ) : AddCommGrpCat.{w} :=
  (S.homotopy n).obj (S.ko ⊗ X)

/-- `MJ(X)_n = πₙ(ko ∧ J ∧ X)` for a Joker spectrum `J`, the abutment of the Adams spectral
sequence `Ext_{A(1)}^{s,t}(J ⊗ H^*X, 𝔽₂) ⇒ π_{t-s}(ko ∧ J ∧ X)`.
See more: Freed–Hopkins, Reflection positivity and invertible topological phases, p. 121-122, prose.
Catalogue: qt-def-the-spectra-groups-ms-x-and-mj-x. -/
def mj (J : S.JokerSpectrum) (X : C) (n : ℤ) : AddCommGrpCat.{w} :=
  (S.homotopy n).obj ((S.ko ⊗ J.obj) ⊗ X)

end KoSetting

end SteenrodAlgebra
