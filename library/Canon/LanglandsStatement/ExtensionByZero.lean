import Mathlib.Algebra.Category.ModuleCat.Presheaf.Submodule
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.Topology.LocallyClosed
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Extension by zero of a sheaf of modules on a locally closed subset

For a sheaf of modules `M` over a sheaf of rings on a space and an open `U`, the sections of `M`
that vanish near every point outside `U` form the extension by zero `j_! j^* M`. For a locally
closed `Z`, the quotient of this sheaf for the coborder of `Z` by the one for the complement of
the closure of `Z` is the extension by zero of the restriction of `M` to `Z`. It is covariant
for the inclusion of an open piece and for restriction to a closed piece.

## Main definitions

* `LanglandsStatement.sectionsSupportedIn`: `j_! j^* M` as a subsheaf of `M`.
* `LanglandsStatement.extendByZero`: the functor `M ↦ M_Z`.
* `LanglandsStatement.extendByZeroTrans`: its maps in `Z`.
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

namespace LanglandsStatement

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}

/-- Restriction of sections of a sheaf of modules to a smaller open, as an additive map. -/
def restrictSection (M : SheafOfModules.{u} R) {V W : Opens X} (h : V ≤ W) :
    M.val.obj (op W) →+ M.val.obj (op V) :=
  (M.val.presheaf.map (homOfLE h).op).hom

/-- Restriction of sections in two steps is restriction in one step. -/
theorem restrictSection_restrictSection (M : SheafOfModules.{u} R) {V V' W : Opens X}
    (h : V' ≤ V) (h' : V ≤ W) (s : M.val.obj (op W)) :
    restrictSection M h (restrictSection M h' s) = restrictSection M (h.trans h') s :=
  (ConcreteCategory.congr_hom
    (M.val.presheaf.map_comp (homOfLE h').op (homOfLE h).op) s).symm

/-- The submodule presheaf of the sections that vanish on a neighbourhood of each point of their
domain outside `U`. -/
def supportedInSubmodule (M : SheafOfModules.{u} R) (U : Opens X) : M.val.Submodule where
  obj W :=
    { carrier := {s | ∀ x ∈ W.unop, x ∉ U →
        ∃ (V : Opens X) (h : V ≤ W.unop), x ∈ V ∧ restrictSection M h s = 0}
      zero_mem' := fun x hx _ => ⟨W.unop, le_rfl, hx, (restrictSection M _).map_zero⟩
      add_mem' := by
        obtain ⟨W⟩ := W
        intro s t hs ht x hx hxU
        obtain ⟨V, hV, hxV, hsV⟩ := hs x hx hxU
        obtain ⟨V', hV', hxV', htV⟩ := ht x hx hxU
        refine ⟨V ⊓ V', inf_le_left.trans hV, ⟨hxV, hxV'⟩, ?_⟩
        refine ((restrictSection M _).map_add s t).trans ?_
        rw [← restrictSection_restrictSection M (inf_le_left : V ⊓ V' ≤ V) hV, hsV, map_zero,
          zero_add, ← restrictSection_restrictSection M (inf_le_right : V ⊓ V' ≤ V') hV']
        exact (congrArg (restrictSection M _) htV).trans (map_zero _)
      smul_mem' := by
        obtain ⟨W⟩ := W
        intro r s hs x hx hxU
        obtain ⟨V, hV, hxV, hsV⟩ := hs x hx hxU
        refine ⟨V, hV, hxV, (PresheafOfModules.map_smul M.val (homOfLE hV).op r s).trans ?_⟩
        change R.obj.map (homOfLE hV).op r •
          (show M.val.obj (op V) from restrictSection M hV s) = 0
        rw [hsV, smul_zero] }
  map {W W'} f := by
    obtain ⟨W⟩ := W
    obtain ⟨W'⟩ := W'
    intro s hs x hx hxU
    obtain ⟨V, hV, hxV, hsV⟩ := hs x (leOfHom f.unop hx) hxU
    refine ⟨V ⊓ W', inf_le_right, ⟨hxV, hx⟩, ?_⟩
    refine (restrictSection_restrictSection M inf_le_right (leOfHom f.unop) s).trans ?_
    rw [← restrictSection_restrictSection M (inf_le_left : V ⊓ W' ≤ V) hV, hsV, map_zero]

/-- The sections vanishing near every point outside an open form a sheaf. -/
theorem isSheaf_supportedInSubmodule (M : SheafOfModules.{u} R) (U : Opens X) :
    Presheaf.IsSheaf (Opens.grothendieckTopology X)
      (supportedInSubmodule M U).toPresheafOfModules.presheaf := by
  refine (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).2 ?_
  intro ι W sf hsf
  have hM := (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing M.val.presheaf).1 M.isSheaf
  obtain ⟨s, hs, huniq⟩ := hM W (fun i => (sf i).1) (fun i j => congrArg Subtype.val (hsf i j))
  have hmem : s ∈ (supportedInSubmodule M U).obj (op (iSup W)) := by
    intro x hx hxU
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hx
    obtain ⟨V, hV, hxV, hsV⟩ := (sf i).2 x hi hxU
    refine ⟨V, hV.trans (le_iSup W i), hxV, ?_⟩
    refine ((restrictSection_restrictSection M hV (le_iSup W i) s).symm).trans ?_
    exact (congrArg (restrictSection M hV) (hs i)).trans hsV
  refine ⟨⟨s, hmem⟩, fun i => Subtype.ext (hs i), ?_⟩
  intro t ht
  exact Subtype.ext (huniq t.1 fun i => congrArg Subtype.val (ht i))

/-- The extension by zero `j_! j^* M` of the restriction of a sheaf of modules to an open `U`,
realised as the subsheaf of the sections that vanish near every point outside `U`.

See more: standard textbooks -/
def sectionsSupportedIn (M : SheafOfModules.{u} R) (U : Opens X) : SheafOfModules.{u} R where
  val := (supportedInSubmodule M U).toPresheafOfModules
  isSheaf := isSheaf_supportedInSubmodule M U

/-- The inclusion of the sections supported in an open into all sections. -/
def sectionsSupportedInι (M : SheafOfModules.{u} R) (U : Opens X) :
    sectionsSupportedIn M U ⟶ M :=
  ⟨(supportedInSubmodule M U).ι⟩

/-- A larger open supports more sections. -/
def sectionsSupportedInOfLE (M : SheafOfModules.{u} R) {U U' : Opens X} (h : U ≤ U') :
    sectionsSupportedIn M U ⟶ sectionsSupportedIn M U' :=
  ⟨PresheafOfModules.Submodule.homOfLE (N₁ := supportedInSubmodule M U)
    (N₂ := supportedInSubmodule M U') fun _ _ hs x hx hxU => hs x hx fun hxU' => hxU (h hxU')⟩

/-- A map of sheaves of modules preserves the sections supported in an open. -/
def sectionsSupportedInMap {M N : SheafOfModules.{u} R} (f : M ⟶ N) (U : Opens X) :
    sectionsSupportedIn M U ⟶ sectionsSupportedIn N U :=
  ⟨PresheafOfModules.homMk
    { app := fun W => AddCommGrpCat.ofHom
        (((f.val.app W).hom.restrict (p := (supportedInSubmodule M U).obj W)
          (q := (supportedInSubmodule N U).obj W) fun s hs x hx hxU => by
            obtain ⟨V, hV, hxV, hsV⟩ := hs x hx hxU
            refine ⟨V, hV, hxV, ?_⟩
            refine (PresheafOfModules.naturality_apply f.val (homOfLE hV).op s).symm.trans ?_
            exact (congrArg _ hsV).trans (map_zero _)).toAddMonoidHom)
      naturality := fun W W' g => by
        ext s
        exact Subtype.ext (PresheafOfModules.naturality_apply f.val g s.1) }
    (fun W r s => Subtype.ext ((f.val.app W).hom.map_smul r s.1))⟩

/-- The sections supported in an open, as a functor in the sheaf. -/
def sectionsSupportedInFunctor (U : Opens X) : SheafOfModules.{u} R ⥤ SheafOfModules.{u} R where
  obj M := sectionsSupportedIn M U
  map f := sectionsSupportedInMap f U

/-- The natural inclusion for a pair of opens. -/
def sectionsSupportedInTrans {U U' : Opens X} (h : U ≤ U') :
    sectionsSupportedInFunctor (R := R) U ⟶ sectionsSupportedInFunctor U' where
  app M := sectionsSupportedInOfLE M h

/-- The open coborder of a locally closed subset. -/
def coborderOpens {Z : Set X} (hZ : IsLocallyClosed Z) : Opens X :=
  ⟨coborder Z, hZ.isOpen_coborder⟩

/-- The open complement of the closure of a subset. -/
def exteriorOpens (Z : Set X) : Opens X :=
  ⟨(closure Z)ᶜ, isClosed_closure.isOpen_compl⟩

/-- The complement of the closure lies in the coborder. -/
theorem exteriorOpens_le {Z : Set X} (hZ : IsLocallyClosed Z) :
    exteriorOpens Z ≤ coborderOpens hZ := fun x hx => by
  change x ∈ coborder Z
  rw [coborder_eq_union_closure_compl]
  exact Or.inr hx

/-- The extension by zero `M ↦ M_Z` of the restriction of sheaves of modules to a locally closed
subset `Z`: the quotient of the sections supported in the coborder of `Z` by those supported off
the closure of `Z`.

See more: standard textbooks -/
def extendByZero {Z : Set X} (hZ : IsLocallyClosed Z) :
    SheafOfModules.{u} R ⥤ SheafOfModules.{u} R where
  obj M := cokernel (sectionsSupportedInOfLE M (exteriorOpens_le hZ))
  map {M N} f := cokernel.map _ _ (sectionsSupportedInMap f _) (sectionsSupportedInMap f _)
    ((sectionsSupportedInTrans (exteriorOpens_le hZ)).naturality f).symm
  map_id M := by
    refine coequalizer.hom_ext ?_
    exact (cokernel.π_desc _ _ _).trans
      ((congrArg (· ≫ cokernel.π _) ((sectionsSupportedInFunctor _).map_id M)).trans
        ((Category.id_comp _).trans (Category.comp_id _).symm))
  map_comp f g := by
    refine coequalizer.hom_ext ?_
    simp only [cokernel.map, cokernel.π_desc, cokernel.π_desc_assoc, Category.assoc]
    exact congrArg (· ≫ cokernel.π _) ((sectionsSupportedInFunctor _).map_comp f g) |>.trans
      (Category.assoc _ _ _)

/-- A sheaf of modules is the sheaf of its sections supported in an open that is everything. -/
def toSectionsSupportedIn (M : SheafOfModules.{u} R) {U : Opens X} (h : ∀ x, x ∈ U) :
    M ⟶ sectionsSupportedIn M U :=
  ⟨PresheafOfModules.homMk
    { app := fun W => AddCommGrpCat.ofHom
        ((LinearMap.id (R := R.obj.obj W) (M := M.val.obj W)).codRestrict
          ((supportedInSubmodule M U).obj W)
          fun _ x _ hxU => absurd (h x) hxU).toAddMonoidHom }
    (fun _ r s => Subtype.ext rfl)⟩

/-- The restriction `M ⟶ M_Z` to a closed subset. -/
def restrictToClosed (M : SheafOfModules.{u} R) {Z : Set X} (hZ : IsClosed Z) :
    M ⟶ (extendByZero hZ.isLocallyClosed).obj M :=
  toSectionsSupportedIn M (U := coborderOpens hZ.isLocallyClosed)
      (fun x => by simp [coborderOpens, coborder_eq_univ_iff.2 hZ]) ≫ cokernel.π _

/-- The map `M_Z ⟶ M_{Z'}` when the coborder and the exterior of `Z` lie in those of `Z'`: this
covers the inclusion of `Z` as the open piece of its closure and the restriction to a closed
piece. -/
def extendByZeroTrans {Z Z' : Set X} (hZ : IsLocallyClosed Z) (hZ' : IsLocallyClosed Z')
    (hc : coborder Z ⊆ coborder Z') (he : closure Z' ⊆ closure Z) :
    extendByZero (R := R) hZ ⟶ extendByZero hZ' where
  app M := cokernel.map _ _
    (sectionsSupportedInOfLE M (U := exteriorOpens Z) (U' := exteriorOpens Z')
      (Set.compl_subset_compl.2 he))
    (sectionsSupportedInOfLE M (U := coborderOpens hZ) (U' := coborderOpens hZ') hc) rfl
  naturality M N f := by
    refine coequalizer.hom_ext ?_
    dsimp only [extendByZero]
    simp only [cokernel.map, cokernel.π_desc, cokernel.π_desc_assoc, Category.assoc]
    rw [← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ cokernel.π _)
      ((sectionsSupportedInTrans (U := coborderOpens hZ) (U' := coborderOpens hZ') hc).naturality f)

end LanglandsStatement
