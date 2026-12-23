import Canon.Lemmas.ClassicalLanglands.Coherent.Cohomology.Affine
import Canon.Lemmas.ClassicalLanglands.Coherent.Cohomology.Pushforward
import Canon.Lemmas.ClassicalLanglands.SixOperations.FlasqueDirectImage
import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings

/-!
# Modules adapted to direct image along a morphism of schemes

Let `R'` be a sheaf of rings on a scheme `X` under `O_X`, for example the differential operators.
For `g : X ⟶ Y` the modules over `R'` whose underlying `O_X`-module has no higher cohomology on
the preimages of the affine opens form a class adapted to direct image: extensions of
quasi-coherent modules from suitable affine opens are in it, and for affine `g` all quasi-coherent
modules are. So the derived direct image of such modules is the direct image in each degree.

## Main results

* `ClassicalLanglands.isAcyclicClass_pushforward_preimages`: the adapted class.
* `ClassicalLanglands.hasAcyclicPreimages_of_isAffineHom`: membership for affine morphisms.
* `ClassicalLanglands.hasAcyclicSections_of_isQuasicoherent`: quasi-coherent modules belong to it.
-/

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry

namespace ClassicalLanglands

variable {X Y : Scheme.{u}} {R' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  (ι : X.ringCatSheaf ⟶ R')

/-- The underlying `O_X`-module of a module over `R'`. -/
noncomputable abbrev toModules : SheafOfModules.{u} R' ⥤ X.Modules :=
  SheafOfModules.restrictScalars.{u} ι

instance toModules_additive : (toModules ι).Additive where

/-- The underlying `O_X`-module has no higher cohomology on any affine open. -/
def HasAcyclicSections : ObjectProperty (SheafOfModules.{u} R') :=
  fun M ↦ ∀ U : X.Opens, IsAffineOpen U →
    Scheme.Modules.IsAcyclicOn ((toModules ι).obj M) U

/-- A module quasi-coherent over `O_X` has no higher cohomology on affine opens. -/
theorem hasAcyclicSections_of_isQuasicoherent {M : SheafOfModules.{u} R'}
    (h : ((toModules ι).obj M).IsQuasicoherent) :
    HasAcyclicSections ι M :=
  fun _ hU ↦ Scheme.Modules.isAcyclicOn_of_isAffineOpen hU

/-- Restriction of scalars to `O_X` keeps short exact sequences short exact. -/
theorem shortExact_map_restrictScalars {S : ShortComplex (SheafOfModules.{u} R')}
    (hS : S.ShortExact) :
    (S.map (toModules ι)).ShortExact := by
  let G := toModules ι
  let F : X.Modules ⥤ TopCat.Sheaf AddCommGrpCat.{u} X := Scheme.Modules.toAbSheaf
  have : F.Faithful := inferInstanceAs (SheafOfModules.toSheaf.{u} X.ringCatSheaf).Faithful
  have : F.ReflectsIsomorphisms := reflectsIsomorphisms_of_reflectsMonomorphisms_of_reflectsEpimorphisms F
  have hS' : ((S.map G).map F).ShortExact :=
    show (S.map (SheafOfModules.toSheaf R')).ShortExact from shortExact_map_toSheaf hS
  have := hS'.mono_f
  have := hS'.epi_g
  have hm : Mono (G.map S.f) := F.mono_of_mono_map (inferInstanceAs (Mono ((S.map G).map F).f))
  have : PreservesFiniteLimits (G ⋙ F) :=
    inferInstanceAs (PreservesFiniteLimits (SheafOfModules.toSheaf.{u} R'))
  have : PreservesFiniteLimits G := ⟨fun J _ _ ↦ ⟨fun {K} ↦
    have : ReflectsLimitsOfShape J F := reflectsLimitsOfShape_of_reflectsIsomorphisms
    preservesLimit_of_reflects_of_preserves G F⟩⟩
  have := hS.mono_f
  exact
    { exact := hS.exact.map_of_mono_of_preservesKernel _ inferInstance inferInstance
      mono_f := hm
      epi_g := F.epi_of_epi_map (inferInstanceAs (Epi ((S.map G).map F).g)) }

/-- The underlying `O_X`-module has no higher cohomology on the preimages of affine opens. -/
def HasAcyclicPreimages (g : X ⟶ Y) : ObjectProperty (SheafOfModules.{u} R') :=
  fun M ↦ ∀ V : Y.Opens, IsAffineOpen V →
    Scheme.Modules.IsAcyclicOn ((toModules ι).obj M) (g ⁻¹ᵁ V)

/-- For affine morphisms, no higher cohomology on affine opens is enough. -/
theorem hasAcyclicPreimages_of_isAffineHom {g : X ⟶ Y} [IsAffineHom g]
    {M : SheafOfModules.{u} R'} (h : HasAcyclicSections ι M) : HasAcyclicPreimages ι g M :=
  fun _ hV ↦ h _ (hV.preimage g)

/-- The modules with no higher cohomology on preimages of affine opens are adapted to direct
image. -/
theorem isAcyclicClass_pushforward_preimages (g : X ⟶ Y)
    {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
    (φ : R ⟶ ((Opens.map g.base).sheafPushforwardContinuous RingCat.{u}
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R') :
    (SheafOfModules.pushforward.{u} φ).IsAcyclicClass (HasAcyclicPreimages ι g) where
  of_isZero {M} hM U _ := Scheme.Modules.IsFlasque.isAcyclicOn (M := (toModules ι).obj M)
    (fun _ _ h ↦ (isAcyclicClass_pushforward φ).of_isZero hM h) (g ⁻¹ᵁ U)
  of_injective I _ U _ := Scheme.Modules.IsFlasque.isAcyclicOn (M := (toModules ι).obj I)
    (fun _ _ h ↦ (isAcyclicClass_pushforward φ).of_injective I h) (g ⁻¹ᵁ U)
  of_iso {M N} e h U hU n α := by
    let e' := (toModules ι).mapIso e
    rw [← Abelian.Ext.comp_mk₀_id α, ← e'.inv_hom_id, ← Abelian.Ext.mk₀_comp_mk₀,
      ← Abelian.Ext.comp_assoc_of_second_deg_zero, h U hU n (α.comp _ _), Abelian.Ext.zero_comp]
  biprod {M N} hM hN U hU n α := by
    let G := toModules ι
    rw [← Abelian.Ext.comp_mk₀_id α]
    have h : 𝟙 (G.obj (M ⊞ N)) =
        G.map biprod.fst ≫ G.map biprod.inl + G.map biprod.snd ≫ G.map biprod.inr := by
      rw [← G.map_comp, ← G.map_comp, ← G.map_add, biprod.total, G.map_id]
    erw [h]
    rw [Abelian.Ext.mk₀_add, Abelian.Ext.comp_add, ← Abelian.Ext.mk₀_comp_mk₀,
      ← Abelian.Ext.mk₀_comp_mk₀, ← Abelian.Ext.comp_assoc_of_second_deg_zero,
      ← Abelian.Ext.comp_assoc_of_second_deg_zero, hM U hU n (α.comp _ _),
      hN U hU n (α.comp _ _), Abelian.Ext.zero_comp, Abelian.Ext.zero_comp, add_zero]
  epi_map {S} hS h := by
    refine (SheafOfModules.toSheaf R).epi_of_epi_map ?_
    let g' := (SheafOfModules.toSheaf R).map ((SheafOfModules.pushforward φ).map S.g)
    have hloc : TopCat.Presheaf.IsLocallySurjective g'.hom := by
      refine (TopCat.Presheaf.isLocallySurjective_iff _).2 fun V s x hx ↦ ?_
      obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWV⟩ :=
        Y.isBasis_affineOpens.exists_subset_of_mem_open hx V.isOpen
      obtain ⟨t, ht⟩ := Scheme.Modules.app_surjective_of_openCohomology_eq_zero
        (shortExact_map_restrictScalars ι hS) (h W hW 0)
        (((SheafOfModules.toSheaf R).obj _).obj.map (homOfLE hWV).op s)
      exact ⟨W, hWV, ⟨t, ht⟩, hxW⟩
    exact (Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u} g').1 hloc
  of_shortExact {S} hS h₁ h₂ U hU :=
    Scheme.Modules.isAcyclicOn_of_shortExact (shortExact_map_restrictScalars ι hS) (h₁ U hU)
      (h₂ U hU)

end ClassicalLanglands
