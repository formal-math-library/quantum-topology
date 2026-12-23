import Canon.LanglandsStatement.ExtensionByZero
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.Stalks

/-!
# Extension by zero from an open piece of a closed subset

For a closed subset `Z'` and a part `Z` of it whose complement in `Z'` is closed, a sheaf of
modules has a natural map `M_Z ⟶ M_{Z'}`. It is obtained by presenting `M_Z` with the sections
supported in an open that meets `Z'` only in `Z`.

## Main definitions

* `LanglandsStatement.extendByZeroOpen`: the map `M_Z ⟶ M_{Z'}`.
-/

universe u

open CategoryTheory Limits TopologicalSpace SheafOfModules

noncomputable section

namespace LanglandsStatement

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} {Z Z' : Set X}
  (hZ : IsLocallyClosed Z) (hZ' : IsClosed Z') (hopen : IsClosed (Z' \ Z))

/-- The part of the coborder of `Z` that avoids the rest of `Z'`. -/
def trimmedCoborder : Opens X :=
  coborderOpens hZ ⊓ ⟨(Z' \ Z)ᶜ, hopen.isOpen_compl⟩

/-- The trimmed coborder without `Z`. -/
def trimmedExterior : Opens X :=
  trimmedCoborder hZ hopen ⊓ exteriorOpens Z

theorem trimmedExterior_le : trimmedExterior hZ hopen ≤ trimmedCoborder hZ hopen :=
  inf_le_left

include hZ' in
theorem trimmedExterior_le_exteriorOpens :
    trimmedExterior hZ hopen ≤ exteriorOpens Z' := fun x hx hx' => by
  have h' : x ∈ Z' := by rwa [hZ'.closure_eq] at hx'
  exact hx.2 (subset_closure (by_contra fun h => hx.1.2 ⟨h', h⟩))

/-- The presentation of `M_Z` by the trimmed coborder maps to `M_Z`. -/
def trimmedComparison (M : SheafOfModules.{u} R) :
    cokernel (sectionsSupportedInOfLE M (trimmedExterior_le hZ hopen)) ⟶
      (extendByZero hZ).obj M :=
  cokernel.map _ _ (sectionsSupportedInOfLE M inf_le_right)
    (sectionsSupportedInOfLE M inf_le_left) rfl

/-- The presentation by the trimmed coborder is one of `M_Z`. -/
theorem isIso_trimmedComparison (M : SheafOfModules.{u} R) :
    IsIso (trimmedComparison hZ hopen M) := by
  refine isIso_of_stalkAb _ fun x => ?_
  by_cases hx : x ∈ Z
  · have hxU : x ∈ trimmedCoborder hZ hopen := ⟨subset_coborder hx, fun h => h.2 hx⟩
    have hxW : x ∉ trimmedExterior hZ hopen := fun h => h.2 (subset_closure hx)
    have := isIso_stalkAb_supportedQuotientπ M (trimmedExterior_le hZ hopen) hxW
    have := isIso_stalkAb_extendByZeroπ hZ M hx
    have := isIso_stalkAb_sectionsSupportedInι M hxU
    have := isIso_stalkAb_sectionsSupportedInι M (U := coborderOpens hZ) (subset_coborder hx)
    have hle : trimmedCoborder hZ hopen ≤ coborderOpens hZ := inf_le_left
    have : IsIso ((stalkAb R x).map (sectionsSupportedInOfLE M hle)) :=
      IsIso.of_isIso_fac_right (((stalkAb R x).map_comp _ _).symm.trans
        (congrArg (stalkAb R x).map (sectionsSupportedInOfLE_ι M hle)))
    refine IsIso.of_isIso_fac_left
      (f := (stalkAb R x).map (cokernel.π (sectionsSupportedInOfLE M (trimmedExterior_le hZ hopen))))
      (h := (stalkAb R x).map (sectionsSupportedInOfLE M hle) ≫
        (stalkAb R x).map (extendByZeroπ hZ M)) ?_
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (stalkAb R x).map (cokernel.π_desc _ _ _)
  · have h1 := isZero_stalkAb_supportedQuotient M (trimmedExterior_le hZ hopen) (x := x) fun h =>
      (⟨h, fun hc => hx ((mem_iff_mem_coborder_not_mem_exterior hZ).2 ⟨h.1, fun he => he hc⟩)⟩ :
        x ∈ trimmedExterior hZ hopen)
    exact isIso_of_source_target_iso_zero _ h1.isoZero
      (isZero_stalkAb_extendByZero hZ M hx).isoZero

attribute [local instance] isIso_trimmedComparison

/-- The presentation of `M_Z` maps to `M_{Z'}`. -/
def trimmedToClosed (M : SheafOfModules.{u} R) :
    cokernel (sectionsSupportedInOfLE M (trimmedExterior_le hZ hopen)) ⟶
      (extendByZero hZ'.isLocallyClosed).obj M :=
  cokernel.map _ _ (sectionsSupportedInOfLE M (trimmedExterior_le_exteriorOpens hZ hZ' hopen))
    (sectionsSupportedInOfLE M (U' := coborderOpens hZ'.isLocallyClosed) fun x _ => by
      simp [coborderOpens, coborder_eq_univ_iff.2 hZ']) rfl

theorem trimmedComparison_naturality {M N : SheafOfModules.{u} R} (f : M ⟶ N) :
    trimmedComparison hZ hopen M ≫ (extendByZero hZ).map f =
      cokernel.map _ _ (sectionsSupportedInMap f _) (sectionsSupportedInMap f _) rfl ≫
        trimmedComparison hZ hopen N := by
  refine coequalizer.hom_ext ?_
  dsimp only [trimmedComparison, extendByZero]
  simp only [cokernel.map, cokernel.π_desc, cokernel.π_desc_assoc, Category.assoc]
  rfl

theorem trimmedToClosed_naturality {M N : SheafOfModules.{u} R} (f : M ⟶ N) :
    trimmedToClosed hZ hZ' hopen M ≫ (extendByZero hZ'.isLocallyClosed).map f =
      cokernel.map _ _ (sectionsSupportedInMap f _) (sectionsSupportedInMap f _) rfl ≫
        trimmedToClosed hZ hZ' hopen N := by
  refine coequalizer.hom_ext ?_
  dsimp only [trimmedToClosed, extendByZero]
  simp only [cokernel.map, cokernel.π_desc, cokernel.π_desc_assoc, Category.assoc]
  rfl

/-- The natural map `M_Z ⟶ M_{Z'}` for a closed `Z'` and a locally closed `Z` whose complement
in `Z'` is closed: on the stalks it is the identity at the points of `Z ∩ Z'` and zero elsewhere.

See more: standard textbooks -/
def extendByZeroOpen : extendByZero (R := R) hZ ⟶ extendByZero hZ'.isLocallyClosed where
  app M := inv (trimmedComparison hZ hopen M) ≫ trimmedToClosed hZ hZ' hopen M
  naturality M N f := by
    rw [← cancel_epi (trimmedComparison hZ hopen M), ← Category.assoc,
      trimmedComparison_naturality, Category.assoc, IsIso.hom_inv_id_assoc, Category.assoc,
      IsIso.hom_inv_id_assoc, trimmedToClosed_naturality]

end LanglandsStatement
