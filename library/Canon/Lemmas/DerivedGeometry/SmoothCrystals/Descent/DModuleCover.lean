import Canon.Lemmas.ClassicalLanglands.DModule.Grothendieck
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Descent.DModuleOpenImmersion
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# Quasi-coherent D-modules on an affine open cover

Restriction of quasi-coherent D-modules along an open immersion is exact, and so is direct image
along an affine one, so both keep quasi-isomorphisms. Restriction to a cover detects zero objects,
isomorphisms and quasi-isomorphisms, and restricting a direct image to another open keeps what
vanishes there. These are the conditions under which the derived category is glued from those of
the members of the cover.

## Main results

* `ClassicalLanglands.quasiIso_of_restrict_cover`: quasi-isomorphisms are local on a cover;
* `ClassicalLanglands.acyclic_of_restrict_cover`: so is acyclicity;
* `ClassicalLanglands.acyclic_restrict_pushforward`: restricting a direct image keeps acyclicity.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry

namespace ClassicalLanglands

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [CommRing k] {Y : Over (Spec (CommRingCat.of k))}

/-- A sheaf of D-modules whose sections vanish on the members of a basis is zero. -/
theorem isZero_of_sections_eq_zero {M : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    (h : ∀ x : Y.left, ∀ U : Y.left.Opens, x ∈ U →
      ∃ W : Y.left.Opens, x ∈ W ∧ W ≤ U ∧ ∀ s : M.val.obj (op W), s = 0) : IsZero M := by
  refine (IsZero.iff_id_eq_zero M).2 (SheafOfModules.hom_ext <| PresheafOfModules.hom_ext
    fun U => ModuleCat.hom_ext <| LinearMap.ext fun (s : M.val.obj U) => ?_)
  choose W hxW hWU hW using fun x : U.unop => h x.1 U.unop x.2
  exact TopCat.Sheaf.eq_of_locally_eq' (⟨M.val.presheaf, M.isSheaf⟩ : TopCat.Sheaf Ab Y.left)
    W U.unop (fun x => homOfLE (hWU x)) (fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxW _⟩) s 0
    fun x => (hW x _).trans (hW x _).symm

/-- A zero sheaf of D-modules has only zero sections. -/
theorem sections_eq_zero_of_isZero {M : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    (h : IsZero M) {W : Y.left.Opens} (s : M.val.obj (op W)) : s = 0 :=
  congr((($((IsZero.iff_id_eq_zero M).1 h)).val.app (op W)) s)

section OpenImmersion

variable {V : Over (Spec (CommRingCat.of k))} (j : V ⟶ Y) [IsOpenImmersion j.left]

/-- A D-module restricts to zero along an open immersion exactly when its sections over the opens
inside the image vanish. -/
theorem isZero_restrictDModules_iff (M : SheafOfModules.{u} (differentialOperatorSheaf Y)) :
    IsZero ((restrictDModules j).obj M) ↔
      ∀ W : Y.left.Opens, W ≤ j.left.opensRange → ∀ s : M.val.obj (op W), s = 0 := by
  refine ⟨fun h W hW s => ?_, fun h => isZero_of_sections_eq_zero fun x U hx =>
    ⟨U, hx, le_rfl, fun s => h _ (j.left.image_le_opensRange U) s⟩⟩
  obtain ⟨W', rfl⟩ : ∃ W', W = j.left ''ᵁ W' :=
    ⟨j.left ⁻¹ᵁ W, by rw [j.left.image_preimage_eq_opensRange_inf, inf_eq_right.2 hW]⟩
  exact sections_eq_zero_of_isZero h (W := W') s

instance additive_restrictQuasicoherentDModules :
    (restrictQuasicoherentDModules j).Additive where
  map_add := rfl

instance preservesFiniteLimits_restrictQuasicoherentDModules :
    PreservesFiniteLimits (restrictQuasicoherentDModules j) :=
  ⟨fun J _ _ =>
    haveI : PreservesLimitsOfShape J
        (restrictQuasicoherentDModules j ⋙ (isQuasicoherentDModule V).ι) :=
      inferInstanceAs (PreservesLimitsOfShape J
        ((isQuasicoherentDModule Y).ι ⋙ restrictDModules j))
    preservesLimitsOfShape_of_reflects_of_preserves _ (isQuasicoherentDModule V).ι⟩

instance preservesFiniteColimits_restrictQuasicoherentDModules :
    PreservesFiniteColimits (restrictQuasicoherentDModules j) :=
  ⟨fun J _ _ =>
    haveI : PreservesColimitsOfShape J
        (restrictQuasicoherentDModules j ⋙ (isQuasicoherentDModule V).ι) :=
      inferInstanceAs (PreservesColimitsOfShape J
        ((isQuasicoherentDModule Y).ι ⋙ restrictDModules j))
    preservesColimitsOfShape_of_reflects_of_preserves _ (isQuasicoherentDModule V).ι⟩

/-- A quasi-coherent D-module restricts to zero exactly when its sections over the opens inside
the image vanish. -/
theorem isZero_restrictQuasicoherentDModules_iff (M : DModule Y) :
    IsZero ((restrictQuasicoherentDModules j).obj M) ↔
      ∀ W : Y.left.Opens, W ≤ j.left.opensRange → ∀ s : M.obj.val.obj (op W), s = 0 :=
  ⟨fun h => (isZero_restrictDModules_iff j M.obj).1
      ((isQuasicoherentDModule V).ι.map_isZero h),
    fun h => IsZero.of_full_of_faithful_of_isZero (isQuasicoherentDModule V).ι _
      ((isZero_restrictDModules_iff j M.obj).2 h)⟩

variable [QuasiCompact j.left]

instance additive_pushforwardQuasicoherentDModules :
    (pushforwardQuasicoherentDModules j).Additive where
  map_add := rfl

instance preservesFiniteLimits_pushforwardQuasicoherentDModules :
    PreservesFiniteLimits (pushforwardQuasicoherentDModules j) :=
  haveI := (restrictQuasicoherentDModulesAdjunction j).rightAdjoint_preservesLimits.{0, 0}
  PreservesLimitsOfSize.preservesFiniteLimits _

variable [IsAffineHom j.left]

/-- Direct image along an affine open immersion keeps epimorphisms of quasi-coherent
D-modules. -/
instance preservesEpimorphisms_pushforwardQuasicoherentDModules :
    (pushforwardQuasicoherentDModules j).PreservesEpimorphisms where
  preserves {M N} φ _ := by
    let ψ := (pushforwardQuasicoherentDModules j).map φ
    have : Epi φ.hom := inferInstanceAs (Epi ((isQuasicoherentDModule V).ι.map φ))
    have : Epi (cokernel.π ψ).hom :=
      inferInstanceAs (Epi ((isQuasicoherentDModule Y).ι.map (cokernel.π ψ)))
    refine Preadditive.epi_of_isZero_cokernel ψ
      (IsZero.of_full_of_faithful_of_isZero (isQuasicoherentDModule Y).ι _
        (isZero_of_sections_eq_zero fun x U hx => ?_))
    obtain ⟨W, hW, hxW, hWU⟩ := exists_isAffineOpen_mem_and_subset hx
    refine ⟨W, hxW, hWU, fun s => ?_⟩
    obtain ⟨t, rfl⟩ := app_surjective_of_epi hW (cokernel.π ψ).hom
      ((pushforwardQuasicoherentDModules j).obj N).property (cokernel ψ).property s
    obtain ⟨r, rfl⟩ := app_surjective_of_epi (hW.preimage j.left) φ.hom M.property N.property t
    exact congr((($(cokernel.condition ψ)).hom.val.app (op W)) r)

instance preservesFiniteColimits_pushforwardQuasicoherentDModules :
    PreservesFiniteColimits (pushforwardQuasicoherentDModules j) :=
  haveI : (pushforwardQuasicoherentDModules j).PreservesHomology :=
    Functor.preservesHomology_of_preservesEpis_and_kernels _
  Functor.preservesFiniteColimits_of_preservesHomology _

end OpenImmersion

section Cover

variable {ι : Type*} {V : ι → Over (Spec (CommRingCat.of k))} (j : ∀ i, V i ⟶ Y)
  [∀ i, IsOpenImmersion (j i).left]

/-- Restriction to a cover detects zero quasi-coherent D-modules. -/
theorem isZero_of_restrict_cover (hj : ∀ x : Y.left, ∃ i, x ∈ (j i).left.opensRange) {M : DModule Y}
    (h : ∀ i, IsZero ((restrictQuasicoherentDModules (j i)).obj M)) : IsZero M :=
  IsZero.of_full_of_faithful_of_isZero (isQuasicoherentDModule Y).ι _
    (isZero_of_sections_eq_zero fun x U hx => by
      obtain ⟨i, hi⟩ := hj x
      exact ⟨U ⊓ (j i).left.opensRange, ⟨hx, hi⟩, inf_le_left,
        (isZero_restrictQuasicoherentDModules_iff (j i) M).1 (h i) _ inf_le_right⟩)

/-- Restriction to a cover detects isomorphisms of quasi-coherent D-modules. -/
theorem isIso_of_restrict_cover (hj : ∀ x : Y.left, ∃ i, x ∈ (j i).left.opensRange)
    {M N : DModule Y} (φ : M ⟶ N)
    (h : ∀ i, IsIso ((restrictQuasicoherentDModules (j i)).map φ)) : IsIso φ := by
  have : Mono φ := Preadditive.mono_of_isZero_kernel φ <| isZero_of_restrict_cover j hj fun i =>
    (isZero_kernel_of_mono ((restrictQuasicoherentDModules (j i)).map φ)).of_iso
      (PreservesKernel.iso (restrictQuasicoherentDModules (j i)) φ)
  have : Epi φ := Preadditive.epi_of_isZero_cokernel φ <| isZero_of_restrict_cover j hj fun i =>
    (isZero_cokernel_of_epi ((restrictQuasicoherentDModules (j i)).map φ)).of_iso
      (PreservesCokernel.iso (restrictQuasicoherentDModules (j i)) φ)
  exact isIso_of_mono_of_epi φ

/-- A map of complexes of quasi-coherent D-modules is a quasi-isomorphism if its restrictions to
the members of a cover are. -/
theorem quasiIso_of_restrict_cover (hj : ∀ x : Y.left, ∃ i, x ∈ (j i).left.opensRange)
    {K L : CochainComplex (DModule Y) ℤ} (φ : K ⟶ L)
    (h : ∀ i, QuasiIso
      (((restrictQuasicoherentDModules (j i)).mapHomologicalComplex _).map φ)) : QuasiIso φ := by
  refine ⟨fun n => ?_⟩
  rw [quasiIsoAt_iff_isIso_homologyMap]
  refine isIso_of_restrict_cover j hj _ fun i => ?_
  exact (NatIso.isIso_map_iff
    (((HomologicalComplex.shortComplexFunctor (DModule Y) (ComplexShape.up ℤ) n).isoWhiskerLeft
      (ShortComplex.homologyFunctorIso (restrictQuasicoherentDModules (j i)))).symm) φ).2
    (show IsIso (HomologicalComplex.homologyMap
      (((restrictQuasicoherentDModules (j i)).mapHomologicalComplex _).map φ) n) from
        (quasiIsoAt_iff_isIso_homologyMap _ n).1 ((h i).quasiIsoAt n))

/-- A complex of quasi-coherent D-modules is acyclic if its restrictions to the members of a cover
are. -/
theorem acyclic_of_restrict_cover (hj : ∀ x : Y.left, ∃ i, x ∈ (j i).left.opensRange)
    {K : CochainComplex (DModule Y) ℤ}
    (h : ∀ i, (((restrictQuasicoherentDModules (j i)).mapHomologicalComplex _).obj K).Acyclic) :
    K.Acyclic := fun n => by
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  refine isZero_of_restrict_cover j hj fun i => ?_
  exact ((h i n).isZero_homology).of_iso
    ((K.sc n).mapHomologyIso (restrictQuasicoherentDModules (j i))).symm

end Cover

section Exchange

variable {V V' : Over (Spec (CommRingCat.of k))} (i : V ⟶ Y) (j : V' ⟶ Y)
  [IsOpenImmersion i.left] [IsOpenImmersion j.left] [QuasiCompact i.left]

/-- If a D-module vanishes on an open, so does the direct image of its restriction to another. -/
theorem isZero_restrict_pushforward {M : DModule Y}
    (h : IsZero ((restrictQuasicoherentDModules j).obj M)) :
    IsZero ((restrictQuasicoherentDModules j).obj
      ((pushforwardQuasicoherentDModules i).obj ((restrictQuasicoherentDModules i).obj M))) :=
  (isZero_restrictQuasicoherentDModules_iff j _).2 fun W hW s =>
    (isZero_restrictQuasicoherentDModules_iff j M).1 h _
      ((i.left.image_preimage_le W).trans hW) s

/-- If a complex of D-modules is acyclic on an open, so is the direct image of its restriction to
another affine one. -/
theorem acyclic_restrict_pushforward [IsAffineHom i.left] {K : CochainComplex (DModule Y) ℤ}
    (h : (((restrictQuasicoherentDModules j).mapHomologicalComplex _).obj K).Acyclic) :
    (((restrictQuasicoherentDModules i ⋙ pushforwardQuasicoherentDModules i ⋙
      restrictQuasicoherentDModules j).mapHomologicalComplex _).obj K).Acyclic := fun n => by
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  refine (isZero_restrict_pushforward i j ?_).of_iso
    ((K.sc n).mapHomologyIso (restrictQuasicoherentDModules i ⋙
      pushforwardQuasicoherentDModules i ⋙ restrictQuasicoherentDModules j))
  exact (h n).isZero_homology.of_iso
    ((K.sc n).mapHomologyIso (restrictQuasicoherentDModules j)).symm

end Exchange

end ClassicalLanglands
