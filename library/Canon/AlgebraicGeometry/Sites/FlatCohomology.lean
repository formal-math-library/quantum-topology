import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.AlgebraicGeometry.Sites.Etale
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Sites.Monoidal
import Mathlib.CategoryTheory.Sites.Over
import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
import Mathlib.FieldTheory.IntermediateField.Basic

universe w w' v u

open CategoryTheory Limits MonoidalCategory Opposite

attribute [local instance] Sheaf.monoidalCategory

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Type w} [CommRing R]
  [HasSheafify J (ModuleCat.{w} R)] [(J.W (A := ModuleCat.{w} R)).IsMonoidal]

/-- A sheaf `P` of `R`-modules on a site is *flat* if the functor `- ⊗ P` on sheaves of
`R`-modules is exact, i.e. preserves finite limits and finite colimits.
See more: Milne, Arithmetic duality theorems, p. 230, prose.
Catalogue: nt-def-flat-sheaf. -/
def IsFlat (P : Sheaf J (ModuleCat.{w} R)) : Prop :=
  PreservesFiniteLimits (tensorRight P) ∧ PreservesFiniteColimits (tensorRight P)

section DerivedTensor

variable [(curriedTensor (Sheaf J (ModuleCat.{w} R))).Additive]
  [∀ X : Sheaf J (ModuleCat.{w} R), ((curriedTensor (Sheaf J (ModuleCat.{w} R))).obj X).Additive]
  [HasDerivedCategory (Sheaf J (ModuleCat.{w} R))]

/-- A flat resolution of a complex `A` of sheaves: a bounded-above complex `P` of flat sheaves
with a quasi-isomorphism `P ⟶ A` (Milne's `P(A^•) → A^•`).
See more: Milne, Arithmetic duality theorems, pp. 230–231, prose.
Catalogue: nt-con-derived-tensor-product. -/
structure FlatResolution (A : CochainComplex (Sheaf J (ModuleCat.{w} R)) ℤ) where
  /-- The resolving complex. -/
  P : CochainComplex (Sheaf J (ModuleCat.{w} R)) ℤ
  /-- The resolution map. -/
  π : P ⟶ A
  /-- The resolution map is a quasi-isomorphism. -/
  quasiIso : QuasiIso π
  /-- Each component is a flat sheaf. -/
  flat (n : ℤ) : (P.X n).IsFlat
  /-- The resolving complex is bounded above. -/
  boundedAbove : ∃ n : ℤ, P.IsStrictlyLE n

/-- The derived tensor product `A ⊗^L B ∈ D(X)` computed by a flat resolution `P → A`: the
image of the total tensor complex `P ⊗ B` in the derived category.
See more: Milne, Arithmetic duality theorems, pp. 230–231, prose.
Catalogue: nt-con-derived-tensor-product. -/
noncomputable def derivedTensor {A : CochainComplex (Sheaf J (ModuleCat.{w} R)) ℤ}
    (F : FlatResolution A) (B : CochainComplex (Sheaf J (ModuleCat.{w} R)) ℤ)
    [HomologicalComplex.HasTensor F.P B] : DerivedCategory (Sheaf J (ModuleCat.{w} R)) :=
  DerivedCategory.Q.obj (HomologicalComplex.tensorObj F.P B)

end DerivedTensor

/-- The Ext group `Ext^r_{m}(F, G)` computed in the abelian category of sheaves of
`ℤ/mℤ`-modules on a site (for Milne, the small étale site `Y_et`).
See more: Milne, Arithmetic duality theorems, §7, p. 209, prose.
Original citation: Milne, Lectures on Étale Cohomology, §14.
See more: Stacks Project, Tag 06XQ; Colliot-Thélène, Skorobogatov, The Brauer–Grothendieck group.
Catalogue: nt-not-ext-group-in-the-category-of-z-mz-module-sheaves. -/
abbrev ExtMod {m : ℕ} [HasSheafify J (ModuleCat.{w} (ZMod m))]
    [HasExt.{w'} (Sheaf J (ModuleCat.{w} (ZMod m)))]
    (F G : Sheaf J (ModuleCat.{w} (ZMod m))) (r : ℕ) : Type w' :=
  Abelian.Ext F G r

/-- The sheaf `Ext^r_{J}(F, F')` on a coarser topology `K` on the same category. It is the
`K`-sheafification of the presheaf `V ↦ Ext^r_{V}(F|_V, F'|_V)`, realised as
`V ↦ Ext^r(F ⊗ ℤ[V], F')`, with `ℤ[V]` the free sheaf on `V` (so `F ⊗ ℤ[V] = j_! j^* F`).
Milne's case is `J` the flat and `K` the big étale topology on schemes over `Y`.
See more: Milne, Arithmetic duality theorems, §4, p. 192, prose ('Duality for Exts of tori').
Catalogue: nt-def-the-ext-sheaf-on-the-big-flat-site-and-the-morphism-of-sites. -/
noncomputable def extSheaf {R : Type v} [CommRing R] [HasSheafify J (ModuleCat.{v} R)]
    [(J.W (A := ModuleCat.{v} R)).IsMonoidal] [HasExt.{w'} (Sheaf J (ModuleCat.{v} R))]
    (K : GrothendieckTopology C) [HasSheafify K AddCommGrpCat.{w'}]
    (F F' : Sheaf J (ModuleCat.{v} R)) (r : ℕ) : Sheaf K AddCommGrpCat.{w'} :=
  (presheafToSheaf K _).obj ((yoneda ⋙ (Functor.whiskeringRight _ _ _).obj (ModuleCat.free R) ⋙
    presheafToSheaf J _ ⋙ tensorLeft F).op ⋙ (Abelian.extFunctor r).flip.obj F')

end CategoryTheory.Sheaf

namespace AlgebraicGeometry.Scheme

/-- The morphism of sites `f : X_fl → X_Et` given by the identity functor of schemes over `X`,
through its direct image `f_*`. An fppf sheaf is an étale sheaf with the same sections, because
étale covers are fppf covers.
See more: Milne, Arithmetic duality theorems, §III.1, unnumbered, prose (before Corollary 1.6).
Catalogue: nt-not-f-xfl-xet-the-morphism-of-sites-given-by-the-identity-map. -/
def flatToEtale (X : Scheme.{u}) (A : Type w) [Category.{w'} A] :
    Sheaf (fppfTopology.over X) A ⥤ Sheaf (etaleTopology.over X) A :=
  ObjectProperty.ιOfLE fun _ hF => Presheaf.IsSheaf.of_le (fun Y _ hS =>
    (grothendieckTopology_monotone (P := @Etale) (Q := @Flat ⊓ @LocallyOfFinitePresentation)
      (fun _ _ f hf => ⟨(Etale.iff_flat_and_formallyUnramified (f := f)).1 hf |>.1,
        (Etale.iff_flat_and_formallyUnramified (f := f)).1 hf |>.2.2⟩) Y.left hS)) hF

variable (K : Type u) [Field K]

/-- `Ȟ^r(L/K, F)`: the `r`-th cohomology of the Čech complex
`F(L) → F(L ⊗_K L) → F(L ⊗_K L ⊗_K L) → ⋯` of a sheaf `F` on `(Spec K)_fl` for the
cover `Spec L → Spec K` of a finite extension `L/K`.
See more: Milne, Arithmetic duality theorems, p. 272, display (6.0.1).
Catalogue: nt-def-ech-cohomology. -/
noncomputable def cechCohomologyOfExtension (L : Type u) [Field L] [Algebra K L]
    [FiniteDimensional K L] (F : Sheaf (fppfTopology.over (Spec (.of K))) AddCommGrpCat.{u})
    (r : ℕ) : AddCommGrpCat.{u} :=
  ((cechComplexFunctor (fun _ : Unit => Over.mk (Spec.map (CommRingCat.ofHom
    (algebraMap K L))))).obj F.obj).homology r

/-- `Ȟ^r(K, F) = lim→_L Ȟ^r(L/K, F)`, the colimit over the finite extensions `L ⊆ K^a` of `K`
inside an algebraic closure `K^a`, along the maps induced by `Spec L' → Spec L` for `L ⊆ L'`.
See more: Milne, Arithmetic duality theorems, p. 272, display (6.0.1).
Catalogue: nt-def-ech-cohomology. -/
noncomputable def cechCohomology (Ka : Type u) [Field Ka] [Algebra K Ka] [IsAlgClosure K Ka]
    (F : Sheaf (fppfTopology.over (Spec (.of K))) AddCommGrpCat.{u}) (r : ℕ) :
    AddCommGrpCat.{u} :=
  let E : {L : IntermediateField K Ka // FiniteDimensional K L}ᵒᵖ ⥤ Over (Spec (.of K)) :=
    { obj L := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K L.unop.1)))
      map h := Over.homMk (Spec.map (CommRingCat.ofHom
        (IntermediateField.inclusion (leOfHom h.unop)).toRingHom))
        (by dsimp; rw [← Spec.map_comp]; rfl)
      map_id _ := Over.OverMorphism.ext (Spec.map_id _)
      map_comp _ _ := by ext1; simp only [Over.comp_left, Over.homMk_left, ← Spec.map_comp]; rfl }
  colimit (E ⋙ (Limits.FormalCoproduct.incl.{0} _) ⋙ Limits.FormalCoproduct.cechFunctor ⋙
    (Functor.whiskeringRight _ _ _).obj ((Limits.FormalCoproduct.evalOp _ _).obj F.obj).rightOp ⋙
    (Functor.opUnopEquiv _ _).inverse ⋙ (AlgebraicTopology.alternatingCofaceMapComplex _).op ⋙
    (HomologicalComplex.homologyFunctor _ _ r).op).unop

end AlgebraicGeometry.Scheme
