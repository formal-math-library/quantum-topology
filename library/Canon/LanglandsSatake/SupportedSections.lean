import Canon.ClassicalLanglands.DModule.DirectImage
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Submodule
import Mathlib.Topology.Sets.Closeds
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Sections supported in a closed subset

For a sheaf of modules `M` on a space and a closed subset `Z`, the sections of `M` over `U` that
vanish on `U \ Z` form a subsheaf of modules. Its right derived functor is computed with
K-injective resolutions of complexes.

## Main definitions

* `LanglandsSatake.supportedSections`: the functor `Γ_Z`.
* `LanglandsSatake.supportedSectionsι`: the inclusion `Γ_Z ⟶ 𝟭`.
* `LanglandsSatake.derivedSupportedSections`: the functor `RΓ_Z` of derived categories.
-/

noncomputable section

universe w u

open CategoryTheory TopologicalSpace Opposite ClassicalLanglands

namespace LanglandsSatake

variable {T : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}

/-- The part of an open subset outside a closed subset. -/
def openAway (Z : Closeds T) (U : Opens T) : Opens T :=
  U ⊓ Z.compl

lemma openAway_le (Z : Closeds T) (U : Opens T) : openAway Z U ≤ U :=
  inf_le_left

lemma openAway_mono (Z : Closeds T) {U V : Opens T} (h : U ≤ V) :
    openAway Z U ≤ openAway Z V :=
  inf_le_inf_right _ h

/-- Restrictions along two routes between the same open subsets agree. -/
lemma map_map_eq (M : SheafOfModules.{u} R) {U V W V' : (Opens T)ᵒᵖ} (f : U ⟶ V) (g : V ⟶ W)
    (f' : U ⟶ V') (g' : V' ⟶ W) (s : M.val.presheaf.obj U) :
    M.val.presheaf.map g (M.val.presheaf.map f s) =
      M.val.presheaf.map g' (M.val.presheaf.map f' s) := by
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
    ← Functor.map_comp, Subsingleton.elim (f ≫ g) (f' ≫ g')]

/-- The sections of `M` over `U` that restrict to zero on `U \ Z`, as a submodule of the sections. -/
def supportedSubmodule (Z : Closeds T) (M : SheafOfModules.{u} R) : M.val.Submodule where
  obj U := LinearMap.ker (M.val.restrictₛₗ (homOfLE (openAway_le Z U.unop)).op)
  map {U V} f s hs := by
    change M.val.presheaf.map (homOfLE (openAway_le Z V.unop)).op (M.val.presheaf.map f s) = 0
    refine (map_map_eq M f _ (homOfLE (openAway_le Z U.unop)).op
      (homOfLE (openAway_mono Z f.unop.le)).op s).trans ?_
    exact (congrArg (M.val.presheaf.map _) hs).trans (map_zero _)

/-- A section is supported in `Z` when its restriction to the part outside `Z` vanishes. -/
lemma mem_supportedSubmodule {Z : Closeds T} {M : SheafOfModules.{u} R} {U : (Opens T)ᵒᵖ}
    {s : M.val.obj U} :
    s ∈ (supportedSubmodule Z M).obj U ↔
      M.val.presheaf.map (homOfLE (openAway_le Z U.unop)).op s = 0 :=
  Iff.rfl

/-- Gluing sections supported in `Z` gives a section supported in `Z`. -/
theorem isSheaf_supportedSubmodule (Z : Closeds T) (M : SheafOfModules.{u} R) :
    Presheaf.IsSheaf (Opens.grothendieckTopology T)
      (supportedSubmodule Z M).toPresheafOfModules.presheaf := by
  let F : TopCat.Sheaf AddCommGrpCat.{u} T := ⟨M.val.presheaf, M.isSheaf⟩
  change TopCat.Presheaf.IsSheaf _
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hsf
  obtain ⟨s, hs, hs'⟩ := F.existsUnique_gluing U (fun i => (sf i).1) fun i j =>
    congrArg Subtype.val (hsf i j)
  have hmem : M.val.presheaf.map (homOfLE (openAway_le Z (iSup U))).op s = 0 := by
    refine F.eq_of_locally_eq' (fun i => openAway Z (U i)) _
      (fun i => homOfLE (openAway_mono Z (le_iSup U i))) ?_ _ _ fun i => ?_
    · intro x hx
      obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hx.1
      exact Opens.mem_iSup.2 ⟨i, hi, hx.2⟩
    · refine ((map_map_eq M _ _ (Opens.leSupr U i).op (homOfLE (openAway_le Z (U i))).op s).trans
        ((congrArg (M.val.presheaf.map _) (hs i)).trans (sf i).2)).trans (map_zero _).symm
  exact ⟨⟨s, hmem⟩, fun i => Subtype.ext (hs i),
    fun t ht => Subtype.ext (hs' t.1 fun i => congrArg Subtype.val (ht i))⟩

/-- The sheaf of the sections of `M` supported in `Z`. -/
def supportedSheaf (Z : Closeds T) (M : SheafOfModules.{u} R) : SheafOfModules.{u} R where
  val := (supportedSubmodule Z M).toPresheafOfModules
  isSheaf := isSheaf_supportedSubmodule Z M

/-- A map of sheaves of modules preserves the sections supported in a closed subset. -/
lemma app_mem_supportedSubmodule (Z : Closeds T) {M N : SheafOfModules.{u} R} (φ : M ⟶ N)
    {U : (Opens T)ᵒᵖ} {s : M.val.obj U} (hs : s ∈ (supportedSubmodule Z M).obj U) :
    φ.val.app U s ∈ (supportedSubmodule Z N).obj U := by
  let f := (homOfLE (openAway_le Z U.unop)).op
  have hs' : (M.val.map f s : M.val.obj (op (openAway Z U.unop))) = 0 := hs
  change (N.val.map f (φ.val.app U s) : N.val.obj (op (openAway Z U.unop))) = 0
  refine (PresheafOfModules.naturality_apply φ.val f s).symm.trans ?_
  exact (congrArg (φ.val.app (op (openAway Z U.unop))) hs').trans (map_zero _)

/-- The map that a map of sheaves of modules induces on the sections supported in `Z`. -/
def supportedSheafMap (Z : Closeds T) {M N : SheafOfModules.{u} R} (φ : M ⟶ N) :
    supportedSheaf Z M ⟶ supportedSheaf Z N where
  val :=
    { app := fun U => ModuleCat.ofHom ((φ.val.app U).hom.restrict
        fun _ hs => app_mem_supportedSubmodule Z φ hs)
      naturality := fun {U V} f => by
        ext s
        exact Subtype.ext (PresheafOfModules.naturality_apply φ.val f s.1) }

/-- The functor `Γ_Z` of sections supported in a closed subset `Z`: the sections over an open
subset `U` that vanish on `U \ Z`.

Original citation: Hotta, Takeuchi, Tanisaki, D-Modules, Perverse Sheaves, and Representation Theory.
See more: Mustață, D-modules and singularities (lecture notes, 2023), Section 6.6, before Example 6.62;
Ducros, Étale cohomology of schemes and analytic spaces, arXiv:1101.0683
Convention: stated for modules over any sheaf of rings on a topological space. -/
def supportedSections (Z : Closeds T) (R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}) :
    SheafOfModules.{u} R ⥤ SheafOfModules.{u} R where
  obj M := supportedSheaf Z M
  map φ := supportedSheafMap Z φ

instance (Z : Closeds T) : (supportedSections Z R).Additive where
  map_add := rfl

/-- The inclusion of the sections supported in `Z` in all sections. -/
def supportedSectionsι (Z : Closeds T) : supportedSections Z R ⟶ 𝟭 _ where
  app M := ⟨(supportedSubmodule Z M).ι⟩

/-- The right derived functor `RΓ_Z` of the sections supported in `Z`: the supported sections of
a K-injective resolution.

Original citation: Hotta, Takeuchi, Tanisaki, D-Modules, Perverse Sheaves, and Representation Theory.
See more: Mustaţă, D-modules and singularities (lecture notes, Winter 2023), Section 6.6; Stacks
Project, chapter More Étale Cohomology
Convention: stated for unbounded complexes of modules over any sheaf of rings on a topological space. -/
def derivedSupportedSections (Z : Closeds T) (R : Sheaf (Opens.grothendieckTopology T) RingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} R)] :
    DerivedCategory (SheafOfModules.{u} R) ⥤ DerivedCategory (SheafOfModules.{u} R) :=
  haveI := isLeftAdjoint_Qh_sheafOfModules R
  DerivedCategory.Qh.rightAdjoint ⋙
    (supportedSections Z R).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh

end LanglandsSatake

end
