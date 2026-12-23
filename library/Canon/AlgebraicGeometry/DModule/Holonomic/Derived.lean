import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Preadditive.LeftExact
import Mathlib.CategoryTheory.Sites.Spaces

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace

universe w w' v u

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- `D^b_P(C)`: the objects `K` of `D(C)` that are bounded for the canonical t-structure
(`K.IsGE a`, `K.IsLE b` for some `a`, `b`) and whose cohomology objects `H^i(K)`, `i ∈ ℤ`, all lie
in `P`. For `C = M(D_λ)` and `P` the coherent modules this is Miličić's `D^b_coh(D_λ)`.
See more: Miličić, *Localization and representation theory of reductive Lie groups*, p. 41, prose,
unnumbered.
Catalogue: rt-con-bounded-complexes-d-modules-coherent-cohomology-d-coh. -/
def boundedWith (P : ObjectProperty C) : ObjectProperty (DerivedCategory C) := fun K =>
  TStructure.t.bounded K ∧ ∀ i : ℤ, P ((homologyFunctor C i).obj K)

variable (P : ObjectProperty C) [P.ContainsZero] [P.IsClosedUnderIsomorphisms]
  [P.IsClosedUnderKernels] [P.IsClosedUnderCokernels] [P.IsClosedUnderFiniteProducts]
  [HasDerivedCategory.{w'} P.FullSubcategory]

/-- Miličić's `Ψ_λ : D^b(M_coh(D_λ)) ⥤ D^b_coh(D_λ)`, for `P` containing `0` and closed under
isomorphisms, kernels, cokernels and finite products (here: `P` coherent, which is closed under
these in `M(D_λ)` but not under subobjects): the functor induced on derived categories by the
exact inclusion `P ⥤ C`, restricted to bounded complexes; it lands in `D^b_P(C)` since `H^i`
commutes with the inclusion. It commutes with the shifts (`mapDerivedCategory` is triangulated).
See more: Miličić, *Localization and representation theory of reductive Lie groups*, p. 41, prose,
unnumbered.
Catalogue: rt-con-comparison-functor-db-d-coh. -/
def boundedComparison : Bounded P.FullSubcategory ⥤ (boundedWith P).FullSubcategory :=
  have := fun {X Y : P.FullSubcategory} (f : X ⟶ Y) ↦ P.preservesKernels_ι f
  have := fun {X Y : P.FullSubcategory} (f : X ⟶ Y) ↦ P.preservesCokernels_ι f
  have : PreservesFiniteLimits P.ι := Functor.preservesFiniteLimits_of_preservesKernels _
  have : PreservesFiniteColimits P.ι := Functor.preservesFiniteColimits_of_preservesCokernels _
  (boundedWith P).lift (Bounded.ι ⋙ P.ι.mapDerivedCategory) fun K => by
    let L := (Q (C := P.FullSubcategory)).objPreimage K.obj
    have e (i : ℤ) : (homologyFunctor C i).obj (P.ι.mapDerivedCategory.obj K.obj) ≅
        P.ι.obj ((homologyFunctor _ i).obj K.obj) :=
      (homologyFunctor C i).mapIso (P.ι.mapDerivedCategory.mapIso
          (Q.objObjPreimageIso K.obj).symm ≪≫ P.ι.mapDerivedCategoryFactors.app L) ≪≫
        (homologyFunctorFactors C i).app ((P.ι.mapHomologicalComplex _).obj L) ≪≫
        (L.sc i).mapHomologyIso P.ι ≪≫ P.ι.mapIso ((homologyFunctorFactors _ i).app L).symm ≪≫
        P.ι.mapIso ((homologyFunctor _ i).mapIso (Q.objObjPreimageIso K.obj))
    have hZ (i : ℤ) (h : IsZero ((homologyFunctor _ i).obj K.obj)) :
        IsZero ((homologyFunctor C i).obj (P.ι.mapDerivedCategory.obj K.obj)) :=
      (P.ι.map_isZero h).of_iso (e i)
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := K.property
    exact ⟨⟨⟨a, (isGE_iff _ a).2 fun i hi => hZ i ((isGE_iff _ a).1 ha i hi)⟩,
      ⟨b, (isLE_iff _ b).2 fun i hi => hZ i ((isLE_iff _ b).1 hb i hi)⟩⟩,
      fun i => P.prop_of_iso (e _).symm ((homologyFunctor _ _).obj K.obj).property⟩

end DerivedCategory

namespace SheafOfModules

variable {X : TopCat.{u}} (𝒜 : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

/-- The holonomic `𝒜`-modules (`𝒜 = D_λ`), as data with the laws the construction of `D^b_hol`
uses: a thick subcategory of `M(𝒜)` (closed under kernels, cokernels and extensions: the
source's Serre class inside `M_qc`, read in `M(𝒜)`) consisting of coherent (locally finitely
presented) modules. It is not asked to be closed under subobjects: in `M(𝒜)` that would force
every subsheaf of a holonomic module to be coherent, and `j_!(𝒪_U) ⊂ 𝒪_X` is not. The defining
condition (`dim Ch(V) ≤ dim X`) is not available in the imports.
See more: Miličić, *Localization and representation theory of reductive Lie groups*, §6, unnumbered
(p. 65, prose before Lemma 6.1).
Catalogue: rt-con-bounded-derived-category-d-b-hol-complexes-holonomic-cohomol. -/
structure HolonomicClass where
  /-- The holonomic modules. -/
  hol : ObjectProperty (SheafOfModules.{u} 𝒜)
  /-- The zero module is holonomic. -/
  containsZero : hol.ContainsZero
  /-- Holonomic modules are closed under isomorphisms. -/
  isClosedUnderIsomorphisms : hol.IsClosedUnderIsomorphisms
  /-- Holonomic modules are closed under kernels. -/
  isClosedUnderKernels : hol.IsClosedUnderKernels
  /-- Holonomic modules are closed under cokernels. -/
  isClosedUnderCokernels : hol.IsClosedUnderCokernels
  /-- Holonomic modules are closed under extensions. -/
  isClosedUnderExtensions : hol.IsClosedUnderExtensions
  /-- Holonomic modules are coherent. -/
  le_coherent : hol ≤ isFinitePresentation 𝒜

variable [HasDerivedCategory.{w} (SheafOfModules.{u} 𝒜)]

/-- Miličić's `D^b_coh(D_λ)`: the bounded complexes of `𝒜`-modules (with `𝒜 = D_λ`) whose
cohomology sheaves are coherent (locally finitely presented), a full subcategory of `D(M(𝒜))`.
See more: Miličić, *Localization and representation theory of reductive Lie groups*, p. 41, prose,
unnumbered.
Catalogue: rt-con-bounded-complexes-d-modules-coherent-cohomology-d-coh. -/
def derivedBoundedCoh : ObjectProperty (DerivedCategory (SheafOfModules.{u} 𝒜)) :=
  DerivedCategory.boundedWith (isFinitePresentation 𝒜)

variable {𝒜} in
/-- Miličić's `D^b_hol(D_λ)`: the bounded complexes of `𝒜`-modules with holonomic cohomology.
See more: Miličić, *Localization and representation theory of reductive Lie groups*, §6, unnumbered
(p. 65, prose before Lemma 6.1).
Catalogue: rt-con-bounded-derived-category-d-b-hol-complexes-holonomic-cohomol. -/
def HolonomicClass.derivedBounded (H : HolonomicClass 𝒜) :
    ObjectProperty (DerivedCategory (SheafOfModules.{u} 𝒜)) :=
  DerivedCategory.boundedWith H.hol

end SheafOfModules

namespace CategoryTheory.Functor

variable {C₁ : Type*} {C₂ : Type*} [Category C₁] [Category C₂]

/-- `𝔻₂ ∘ F ∘ 𝔻₁ : C₁ ⥤ C₂` for contravariant `𝔻ᵢ : Cᵢᵒᵖ ⥤ Cᵢ`, `K ↦ 𝔻₂(F(𝔻₁ K))`. For
`φ : Y → X`, `φ_! = dualConj 𝔻_Y 𝔻_X φ_*` and `φ^* = dualConj 𝔻_X 𝔻_Y φ^!`.
See more: Bernstein, *Algebraic theory of D-modules*, §9, unnumbered.
Catalogue: rt-con-functors-holonomic-d-modules. -/
def dualConj (𝔻₁ : C₁ᵒᵖ ⥤ C₁) (𝔻₂ : C₂ᵒᵖ ⥤ C₂) (F : C₁ ⥤ C₂) : C₁ ⥤ C₂ :=
  opOp C₁ ⋙ 𝔻₁.op ⋙ F.op ⋙ 𝔻₂

/-- The conjugate `𝔻₂ ∘ F ∘ 𝔻₁` inside `P₁ ⥤ P₂` (`Pᵢ` the holonomic complexes), when `𝔻₁`,
`𝔻₂` preserve `Pᵢ` and `F` maps `P₁` to `P₂` (Main theorem A): `dualConj` of the restrictions.
Bernstein's `φ_! : D_hol(D_Y) ⥤ D_hol(D_X)` for `F = φ_*`; `φ^* : D_hol(D_X) ⥤ D_hol(D_Y)` for
`F = φ^!` (with `𝔻_X`, `𝔻_Y` in the roles of `𝔻₁`, `𝔻₂`).
See more: Bernstein, *Algebraic theory of D-modules*, §9, unnumbered.
Catalogue: rt-con-functors-holonomic-d-modules. -/
def dualConjLift (P₁ : ObjectProperty C₁) (P₂ : ObjectProperty C₂) (𝔻₁ : C₁ᵒᵖ ⥤ C₁)
    (𝔻₂ : C₂ᵒᵖ ⥤ C₂) (F : C₁ ⥤ C₂) (h₁ : ∀ K, P₁ K → P₁ (𝔻₁.obj (op K)))
    (hF : ∀ K, P₁ K → P₂ (F.obj K)) (h₂ : ∀ K, P₂ K → P₂ (𝔻₂.obj (op K))) :
    P₁.FullSubcategory ⥤ P₂.FullSubcategory :=
  dualConj (P₁.lift (P₁.ι.op ⋙ 𝔻₁) fun K => h₁ _ K.unop.property)
    (P₂.lift (P₂.ι.op ⋙ 𝔻₂) fun K => h₂ _ K.unop.property)
    (P₂.lift (P₁.ι ⋙ F) fun K => hF _ K.property)

end CategoryTheory.Functor
