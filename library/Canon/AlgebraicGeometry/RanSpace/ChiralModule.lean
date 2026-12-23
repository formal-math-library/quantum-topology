import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Triangulated.TStructure.Basic
import Mathlib.RingTheory.FilteredAlgebra.Basic
import Mathlib.Topology.Defs.Basic
import Canon.Topology.Algebra.Module.LinearlyCompact

universe v u

open CategoryTheory Limits Opposite Triangulated

namespace ModuleCat

variable (R : Type u) [Ring R] [TopologicalSpace R]

/-- A module `M` over a topological ring `R` is *discrete* if the annihilator `{r | r • m = 0}` of
every `m ∈ M` is open. For `R = A_x^as`, the algebra of modes at `x` of a unital chiral algebra
`A`, these are the unital chiral `A`-modules at `x`, with action map `j^*(A) ⊗ M → i_*(M)` the
action of modes `R × M → M` (BD §3.6). An alias: the predicate of `DiscreteModuleCat R`, whose
full subcategory it cuts out (`(isDiscrete R).FullSubcategory = DiscreteModuleCat R` by `rfl`).
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §D.2.1, unnumbered.
Catalogue: rt-def-chiral-module. -/
abbrev isDiscrete : ObjectProperty (ModuleCat.{v} R) :=
  fun M => ∀ m : M, IsOpen {r : R | r • m = 0}

end ModuleCat

/-- The category `A-mod^ch_x` of unital chiral `A`-modules at `x` (abelian level): discrete modules
over the algebra of modes `R = A_x^as`, with all `R`-linear maps: Canon's `DiscreteModuleCat R`.
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §D.2.1, unnumbered.
Catalogue: rt-def-chiral-module. -/
abbrev ChiralModuleCat (R : Type u) [Ring R] [TopologicalSpace R] [IsTopologicalRing R] :
    Type _ :=
  DiscreteModuleCat.{u, v} R

/-- The forgetful functor `oblv_A : A-mod^ch_x → Vect`: the underlying `k`-module.
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §D.2.1, unnumbered.
Catalogue: rt-def-chiral-module. -/
noncomputable def ChiralModuleCat.oblv (k : Type u) [CommRing k] (R : Type u) [Ring R]
    [Algebra k R] [TopologicalSpace R] [IsTopologicalRing R] :
    ChiralModuleCat.{v} R ⥤ ModuleCat.{v} k :=
  ObjectProperty.ι _ ⋙ ModuleCat.restrictScalars (algebraMap k R)

namespace WAlgebra

/-- The objects of `W_κ–mod♥`, the heart of `W_κ–modfact`: discrete modules over the topological
associative algebra `W_κ^as` (the vertex modules for `W_κ`, BD §3.6). An alias of
`ModuleCat.isDiscrete`, the predicate of `DiscreteModuleCat`.
See more: Raskin, W-algebras and Whittaker categories, §4.12, unnumbered.
Catalogue: rt-def-abelian-category-w-mod-discrete-w-modules. -/
abbrev isHeartModule (Was : Type u) [Ring Was] [TopologicalSpace Was] :
    ObjectProperty (ModuleCat.{v} Was) :=
  ModuleCat.isDiscrete Was

/-- The abelian category `W_κ–mod♥` of discrete `W_κ^as`-modules: Canon's `DiscreteModuleCat`.
See more: Raskin, W-algebras and Whittaker categories, §4.12, unnumbered.
Catalogue: rt-def-abelian-category-w-mod-discrete-w-modules. -/
abbrev ModHeart (Was : Type u) [Ring Was] [TopologicalSpace Was] [IsTopologicalRing Was] :
    Type _ :=
  DiscreteModuleCat.{u, v} Was

end WAlgebra

/-- A `ℤ`-indexed family `F_• V` of subspaces is a *filtration bounded from below*: it is
increasing and `F_i V = 0` for all `i ≪ 0`.
See more: Raskin, W-algebras and Whittaker categories, §A.4, unnumbered.
Catalogue: rt-def-bounded-below-filtration. -/
def Submodule.IsBoundedBelowFiltration {k V : Type*} [Semiring k] [AddCommMonoid V] [Module k V]
    (F : ℤ → Submodule k V) : Prop :=
  IsFiltration F (fun n => F (n - 1)) ∧ ∃ n : ℤ, ∀ i ≤ n, F i = ⊥

namespace CategoryTheory.Functor

/-- The pro-object `⸣lim⸣_i F i ∈ Pro(C)` of a diagram `F : I ⥤ C`, as the functor it
corepresents: `X ↦ colim_{i} Hom(F i, X)`.
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §D.2.5, unnumbered.
Catalogue: rt-con-pro-projective-generator. -/
noncomputable def proLim {I : Type u} [SmallCategory I] {C : Type*} [Category.{u} C]
    (F : I ⥤ C) : C ⥤ Type u :=
  colimit (F.op ⋙ coyoneda)

/-- An *upgrade* of `Ψ : C → V` through `oblv : 𝒲 → V`: a functor `C → 𝒲` with
`oblv ∘ Ψ' ≅ Ψ`; for `Ψ : ĝ_κ–mod → Vect` and `oblv : W_κ–modfact → Vect` this is
`Ψ : ĝ_κ–mod → W_κ–modfact`.
See more: Raskin, W-algebras and Whittaker categories, §4.12, unnumbered.
Catalogue: rt-con-upgraded-functor-factorization-modules-w. -/
structure Upgrade {C 𝒲 V : Type*} [Category C] [Category 𝒲] [Category V] (Ψ : C ⥤ V)
    (oblv : 𝒲 ⥤ V) where
  /-- The upgraded functor. -/
  functor : C ⥤ 𝒲
  /-- Its composite with `oblv` is `Ψ`. -/
  iso : functor ⋙ oblv ≅ Ψ

end CategoryTheory.Functor

namespace ChiralAlgebra

variable {𝒜 𝒰 : Type u} [Category.{v} 𝒜] [Category.{v} 𝒰] (j : 𝒜 ⥤ 𝒰)

/-- A pair `(A', e : j^*A' → j^*A)` is a modification of `A` at `x` when `e` is an isomorphism.
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §D.2.4, unnumbered.
Catalogue: rt-def-category-modifications-chiral-algebra-point. -/
def isModification (A : 𝒜) : ObjectProperty (CostructuredArrow j (j.obj A)) :=
  fun M => IsIso M.hom

/-- `Modif(A)`: unital chiral algebras `A'` on `X` with `A'|_{X-x} ≃ A|_{X-x}`; morphisms are maps
`A' → A''` compatible with the identifications.
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §D.2.4, unnumbered.
Catalogue: rt-def-category-modifications-chiral-algebra-point. -/
abbrev Modif (A : 𝒜) : Type _ := (isModification j A).FullSubcategory

variable {D V : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [Category V] [Preadditive V]
  [HasZeroObject V] [HasShift V ℤ] [∀ n : ℤ, (shiftFunctor V n).Additive] [Pretriangulated V]

/-- `Modif^conn(A) ⊂ Modif(A)`: modifications whose underlying `D`-module (`u`) is connective for
`t`, i.e. in `D^{≤ 0}`.
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §D.2.9, (D.4).
Catalogue: rt-def-connective-modifications-chiral-algebra. -/
def modifConn (u : 𝒜 ⥤ D) (t : TStructure D) (A : 𝒜) : ObjectProperty (Modif j A) :=
  fun M => t.le 0 (u.obj M.obj.left)

/-- `Modif^{conn,≥-m}(A)`: connective modifications with fibre `A'_x ∈ Vect^{≥-m,≤0}`.
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §D.2.10, unnumbered.
Catalogue: rt-def-modifications-bounded-below-eventually-coconnective-modifica. -/
def modifConnGE (u : 𝒜 ⥤ D) (t : TStructure D) (fib : 𝒜 ⥤ V) (tV : TStructure V) (A : 𝒜)
    (m : ℤ) : ObjectProperty (Modif j A) :=
  modifConn j u t A ⊓ fun M => tV.ge (-m) (fib.obj M.obj.left) ∧ tV.le 0 (fib.obj M.obj.left)

/-- `Modif^{conn,ev-c}(A) = colim_m Modif^{conn,≥-m}(A)`: connective modifications with `A'_x`
eventually coconnective.
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §D.2.10, unnumbered.
Catalogue: rt-def-modifications-bounded-below-eventually-coconnective-modifica. -/
def modifConnEvC (u : 𝒜 ⥤ D) (t : TStructure D) (fib : 𝒜 ⥤ V) (tV : TStructure V) (A : 𝒜) :
    ObjectProperty (Modif j A) :=
  ⨆ m : ℤ, modifConnGE j u t fib tV A m

/-- The chiral universal envelope `U^ch`, defined as the left adjoint of the forgetful functor
`forget : 𝒜 ⥤ ℒ` (a parameter, assumed to be a right adjoint).
See more: Gaitsgory, The contractibility of the space of rational maps, §5.3.2.
Catalogue: rt-def-chiral-universal-envelope. -/
noncomputable def universalEnvelope {ℒ : Type*} [Category ℒ] (forget : 𝒜 ⥤ ℒ)
    [forget.IsRightAdjoint] : ℒ ⥤ 𝒜 :=
  forget.leftAdjoint

/-- The fibres `A'_x ∈ A-mod^ch_x` (`ℳ`, forgetful functor `oblv`) of the modifications, with the
vacuum vectors `1_{A',x} ∈ oblv(A'_x)`: a point of `lim oblv(A'_x) = Hom(k, oblv(P_{A,x}))`, the
canonical vector `1_{P,x}`. `ℳ` may be large (`A-mod^ch_x = ChiralModuleCat R` lives in
`Type (u + 1)`); only its morphisms are `u`-small.
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §D.2.5, unnumbered.
Catalogue: rt-con-pro-projective-generator. -/
structure VacuumFibers {𝒜 𝒰 : Type u} [SmallCategory 𝒜] [SmallCategory 𝒰] (j : 𝒜 ⥤ 𝒰) (A : 𝒜)
    (k : Type u) [CommRing k] (ℳ : Type*) [Category.{u} ℳ] (oblv : ℳ ⥤ ModuleCat.{u} k) where
  /-- `A' ↦ A'_x`, through `A-mod^ch_x ≃ A'-mod^ch_x`. -/
  fiber : Modif j A ⥤ ℳ
  /-- The vacuum vectors, compatible along `Modif(A)`. -/
  vacuum : (fiber ⋙ oblv ⋙ forget (ModuleCat.{u} k)).sections

/-- The pro-projective generator `P_{A,x} = ⸢lim⸣_{A' ∈ Modif(A)} A'_x ∈ Pro(A-mod^ch_x)`.
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §D.2.5, unnumbered.
Catalogue: rt-con-pro-projective-generator. -/
noncomputable def VacuumFibers.proProjectiveGenerator {𝒜 𝒰 : Type u} [SmallCategory 𝒜]
    [SmallCategory 𝒰] {j : 𝒜 ⥤ 𝒰} {A : 𝒜} {k : Type u} [CommRing k] {ℳ : Type*}
    [Category.{u} ℳ] {oblv : ℳ ⥤ ModuleCat.{u} k} (Φ : VacuumFibers j A k ℳ oblv) : ℳ ⥤ Type u :=
  Φ.fiber.proLim

end ChiralAlgebra

namespace LieStarAlgebra

variable {ℒ 𝒰 : Type u} [Category.{v} ℒ] [Category.{v} 𝒰] (j : ℒ ⥤ 𝒰)

/-- `Modif(L)`: Lie-* algebras `L'` on `X` with `L'|_{X-x} ≃ L|_{X-x}` (`j` the restriction).
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §D.3.1, unnumbered.
Catalogue: rt-def-modifications-lie-algebra-point. -/
abbrev Modif (L : ℒ) : Type _ := ChiralAlgebra.Modif j L

/-- `Modif^conn(L) ⊂ Modif(L)`: modifications with connective underlying `D`-module (an alias of
`ChiralAlgebra.modifConn`).
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §D.3.1, unnumbered.
Catalogue: rt-def-modifications-lie-algebra-point. -/
abbrev modifConn {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] (u : ℒ ⥤ D) (t : TStructure D)
    (L : ℒ) : ObjectProperty (Modif j L) :=
  ChiralAlgebra.modifConn j u t L

end LieStarAlgebra
