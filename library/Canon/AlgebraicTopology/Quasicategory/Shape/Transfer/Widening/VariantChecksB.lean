import Canon.AlgebraicTopology.Quasicategory.Presentable.Categories
import Canon.AlgebraicTopology.Quasicategory.Shape.LocallyConstant
import Canon.AlgebraicTopology.Quasicategory.Shape.Exodromy
import Canon.AlgebraicTopology.Quasicategory.Shape.ExitPath
import Canon.AlgebraicTopology.SimplicialComplex.Basic
import Canon.Topology.Sheaves.Characteristic
import Canon.AlgebraicTopology.Quasicategory.Shape.Transfer
import Mathlib.CategoryTheory.Limits.Over
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
import Mathlib.Topology.Sets.Compacts
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import Mathlib.Topology.Instances.RatLemmas

universe u v w

namespace TransferVariantChecks

open CategoryTheory Limits TopologicalSpace Opposite

section KSheafOld

variable {X : Type u} [TopologicalSpace X] [T2Space X]

variable {C : Type v} [Category.{w} C]

/-- Not the library's main version. The cocone `F(K') → F(K)` over the compacts `K'` containing
a neighbourhood of `K`, with no locally compact binder. -/
def Compacts.nbhdCoconeOld (F : (Compacts X)ᵒᵖ ⥤ C) (K : Compacts X) :
    Cocone ((Monotone.functor (f := fun K' : {K' : Compacts X // (K : Set X) ⊆ interior K'} =>
      K'.1) (Subtype.mono_coe _)).op ⋙ F) where
  pt := F.obj (op K)
  ι := { app := fun K' => F.map (homOfLE (K'.unop.2.trans interior_subset : K ≤ K'.unop.1)).op
         naturality := fun _ _ _ => by
           exact (F.map_comp _ _).symm.trans (Category.comp_id _).symm }

/-- Not the library's main version. A `C`-valued K-sheaf: `F(∅)` is terminal,
`F(K ∪ K') → F(K) ×_{F(K ∩ K')} F(K')` is a pullback, and `colim_{K' ⊇ nbhd K} F(K') → F(K)`
is a colimit. There is no local compactness hypothesis on `X`. -/
structure IsKSheafOld (F : (Compacts X)ᵒᵖ ⥤ C) : Prop where
  isTerminal_bot : Nonempty (IsTerminal (F.obj (op ⊥)))
  isPullback (K K' : Compacts X) :
    IsPullback (F.map (homOfLE (le_sup_left : K ≤ K ⊔ K')).op) (F.map (homOfLE le_sup_right).op)
      (F.map (homOfLE (inf_le_left : K ⊓ K' ≤ K)).op) (F.map (homOfLE inf_le_right).op)
  isColimit (K : Compacts X) : Nonempty (IsColimit (Compacts.nbhdCoconeOld F K))

variable (X C) in
/-- Not the library's main version. `Shv_K(X; C)`: the full subcategory of the presheaves
`(Compacts X)ᵒᵖ ⥤ C` spanned by the K-sheaves (`IsKSheafOld`). There is no local compactness
hypothesis on `X`. -/
abbrev KSheafOld : Type _ := ObjectProperty.FullSubcategory (IsKSheafOld (X := X) (C := C))

end KSheafOld

section SupportOld

variable {X : TopCat.{u}} {C : Type v} [Category.{w} C]

/-- Not the library's main version. The open set `U - K`, for a compact `K` of the
Hausdorff space `X`; it is open because `K` is closed. -/
def diffCompactOld [T2Space X] (U : Opens X) (K : Compacts X) : Opens X :=
  ⟨U \ K, U.isOpen.sdiff K.isCompact.isClosed⟩

variable [T2Space X] [HasZeroMorphisms C] [HasKernels C]

/-- Not the library's main version. `Γ_K(U; F) = F(U) ×_{F(U - K)} 0`, the kernel of
the restriction `F(U) → F(U - K)`. -/
noncomputable abbrev sectionsSupportedInOld (F : X.Presheaf C) (U : Opens X) (K : Compacts X) :
    C :=
  kernel (F.map (homOfLE (show diffCompactOld U K ≤ U from Set.sdiff_subset)).op)

/-- Not the library's main version. The diagram `K ↦ Γ_K(U; F)` over the compacts
`K ⊆ U`; an inclusion `K ⊆ K'` induces the map of kernels coming from the restriction
`F(U - K) → F(U - K')`. -/
noncomputable def supportedSectionsDiagramOld (F : X.Presheaf C) (U : Opens X) :
    {K : Compacts X // (K : Set X) ⊆ U} ⥤ C where
  obj K := sectionsSupportedInOld F U K.1
  map {K K'} h := kernel.map _ _ (𝟙 _) (F.map (homOfLE
      (show diffCompactOld U K'.1 ≤ diffCompactOld U K.1 from
        Set.sdiff_subset_sdiff_right (leOfHom h))).op)
    (by rw [Category.id_comp, ← F.map_comp]; rfl)
  map_id _ := equalizer.hom_ext (by
    simp only [homOfLE_leOfHom, homOfLE_refl, op_id, CategoryTheory.Functor.map_id, kernel.map_id,
      equalizer_as_kernel, Category.id_comp])
  map_comp _ _ := equalizer.hom_ext (by
    simp only [homOfLE_leOfHom, equalizer_as_kernel, kernel.lift_ι, Category.comp_id,
      Category.assoc])

/-- Not the library's main version. `Γ_c(U; F) = colim_{K ⊆ U} Γ_K(X; F)`, the
compactly supported sections over `U`. -/
noncomputable def compactlySupportedSectionsOld [HasColimitsOfSize.{u, u} C] (F : X.Presheaf C)
    (U : Opens X) : C :=
  colimit (TopCat.Presheaf.compactsInclusion (le_top : U ≤ ⊤) ⋙ supportedSectionsDiagramOld F ⊤)

/-- Not the library's main version. The functor `Γ_c(•; F) : U(X) → C`: an inclusion
`U ⊆ U'` enlarges the index poset of the colimit, giving the induced map of colimits. -/
noncomputable def compactlySupportedSectionsFunctorOld [HasColimitsOfSize.{u, u} C]
    (F : X.Presheaf C) : Opens X ⥤ C where
  obj U := compactlySupportedSectionsOld F U
  map {_ U'} h :=
    colimit.pre (TopCat.Presheaf.compactsInclusion (le_top : U' ≤ ⊤) ⋙
      supportedSectionsDiagramOld F ⊤) (TopCat.Presheaf.compactsInclusion (leOfHom h))
  map_id _ := colimit.hom_ext fun _ => (colimit.ι_pre _ _ _).trans (Category.comp_id _).symm
  map_comp {_ U' U''} f g := colimit.hom_ext fun j => (colimit.ι_pre _ _ j).trans
    ((colimit.ι_pre_assoc
      (TopCat.Presheaf.compactsInclusion (le_top : U' ≤ ⊤) ⋙ supportedSectionsDiagramOld F ⊤)
      (TopCat.Presheaf.compactsInclusion (leOfHom f)) j _).trans (colimit.ι_pre
        (TopCat.Presheaf.compactsInclusion (le_top : U'' ≤ ⊤) ⋙ supportedSectionsDiagramOld F ⊤)
        (TopCat.Presheaf.compactsInclusion (leOfHom g)) _)).symm

end SupportOld

/-- As it stood:
The presheaf of `A`-valued functions on compacts, `K ↦ (K → A)`, with restriction maps. -/
def compactsFun (X A : Type) [TopologicalSpace X] : (Compacts X)ᵒᵖ ⥤ Type where
  obj K := ↥(K.unop : Set X) → A
  map h := TypeCat.ofHom fun f x => f ⟨x.1, leOfHom h.unop x.2⟩

/-- As it stood:
Non-instance: a constant functor at a two-element set is not a K-sheaf (`F(∅)` not final). -/
theorem not_isKSheaf_const_bool_old (X : Type) [TopologicalSpace X] [T2Space X] :
    ¬ IsKSheafOld ((Functor.const (Compacts X)ᵒᵖ).obj Bool) := by
  rintro ⟨⟨t⟩, -, -⟩
  have e := (t.uniqueUpToIso Types.isTerminalPUnit).toEquiv
  have h : (true : Bool) = false := e.injective (Subsingleton.elim _ _)
  cases h

/-- As it stood:
Non-instance (fails condition (iii) only): `K ↦ (K → Bool)` on `ℚ` is not a K-sheaf. Compacts
of `ℚ` have empty interior, so the index of (iii) at `{0}` is empty and `F({0}) = Bool` would have
to be initial. -/
theorem not_isKSheaf_compactsFun_rat_old : ¬ IsKSheafOld (compactsFun ℚ Bool) := by
  rintro ⟨-, -, h⟩
  obtain ⟨hc⟩ := h ⟨{0}, isCompact_singleton⟩
  have hE : IsEmpty {K' : Compacts ℚ // (({0} : Set ℚ)) ⊆ interior K'} :=
    ⟨fun K' => by
      have := K'.2 (Set.mem_singleton 0)
      rw [Rat.interior_compact_eq_empty K'.1.isCompact] at this
      exact this⟩
  let c : Cocone ((Monotone.functor (f := fun K' : {K' : Compacts ℚ //
      (({0} : Set ℚ)) ⊆ interior K'} => K'.1) (Subtype.mono_coe _)).op ⋙
        compactsFun ℚ Bool) :=
    { pt := PEmpty
      ι := { app := fun j => (hE.false j.unop).elim
             naturality := fun j => (hE.false j.unop).elim } }
  exact (hc.desc c (fun _ => true)).elim

section Support

variable {C : Type*} [Category C] [HasZeroMorphisms C] [HasKernels C]

/-- As it stood:
Degenerate case: sections supported in `∅` vanish, `Γ_∅(U; F) = 0`. -/
theorem isZero_sectionsSupportedIn_bot_old {X : TopCat.{u}} [T2Space X] (F : X.Presheaf C)
    (U : Opens X) : IsZero (sectionsSupportedInOld F U ⊥) := by
  have h : diffCompactOld U ⊥ = U :=
    Opens.ext (by simp [diffCompactOld])
  have : IsIso (F.map (homOfLE
      (show diffCompactOld U ⊥ ≤ U from Set.sdiff_subset)).op) := by
    rw [show homOfLE _ = eqToHom h from Subsingleton.elim _ _]; infer_instance
  exact isZero_kernel_of_mono _

/-- As it stood:
Degenerate case: `Γ_c(∅; F) = 0`, as the only compact in `∅` is `∅` and `Γ_∅(X; F) =
0`. -/
theorem isZero_compactlySupportedSections_bot_old {X : TopCat.{u}} [T2Space X]
    [HasColimitsOfSize.{u, u} C] (F : X.Presheaf C) :
    IsZero (compactlySupportedSectionsOld F ⊥) := by
  rw [IsZero.iff_id_eq_zero]
  refine colimit.hom_ext fun j => ?_
  have hj : j.1 = ⊥ := Compacts.ext
    ((Set.subset_empty_iff.1 (j.2.trans Opens.coe_bot.subset)).trans Compacts.coe_bot.symm)
  have hz : IsZero (sectionsSupportedInOld F ⊤ j.1) := by
    rw [hj]; exact isZero_sectionsSupportedIn_bot_old F ⊤
  exact hz.eq_of_src _ _

/-- As it stood:
`Γ_c(•; F)` sends `U ⊆ U'` to the map of colimits that is the identity on each `Γ_K(X;
F)`. -/
theorem ι_compactlySupportedSectionsFunctor_map_old {X : TopCat.{u}} [T2Space X]
    [HasColimitsOfSize.{u, u} C] (F : X.Presheaf C) {U U' : Opens X} (h : U ≤ U')
    (K : {K : Compacts X // (K : Set X) ⊆ U}) :
    colimit.ι (TopCat.Presheaf.compactsInclusion (le_top : U ≤ ⊤) ⋙
        supportedSectionsDiagramOld F ⊤) K ≫
      (compactlySupportedSectionsFunctorOld F).map (homOfLE h) =
    colimit.ι (TopCat.Presheaf.compactsInclusion (le_top : U' ≤ ⊤) ⋙
      supportedSectionsDiagramOld F ⊤) ⟨K.1, K.2.trans h⟩ :=
  colimit.ι_pre (TopCat.Presheaf.compactsInclusion (le_top : U' ≤ ⊤) ⋙
    supportedSectionsDiagramOld F ⊤) (TopCat.Presheaf.compactsInclusion h) K

end Support

end TransferVariantChecks
