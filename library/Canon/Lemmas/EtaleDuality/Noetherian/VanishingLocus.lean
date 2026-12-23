import Canon.Lemmas.ComplementaryLemmas.EtalePush.Basic
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Sites.AffineEtale

/-!
# The vanishing locus of a section of an étale sheaf

Let `F` be a sheaf of modules on the small étale site of a scheme `X`. A section of `F` over an
étale scheme `V` vanishes on an open subset of `V`.

## Main definitions

* `EtaleDuality.vanishingLocus t`: the largest open subset where the section `t` vanishes.
* `EtaleDuality.vanishingSections F v`: the sections that vanish near a point `v`.

## Main results

* `EtaleDuality.map_eq_zero_iff`: the inverse image of `t` along `W ⟶ V` vanishes if and only if `W`
  lies over the vanishing locus.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry Scheme

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace EtaleDuality

variable {X : Scheme.{u}}

/-- The open subscheme of an étale scheme, as an étale scheme. -/
def openSubscheme (V : X.Etale) (U : V.left.Opens) : X.Etale :=
  Etale.mk (U.ι ≫ V.hom)

/-- The inclusion of an open subscheme of an étale scheme. -/
def openInclusion (V : X.Etale) (U : V.left.Opens) : openSubscheme V U ⟶ V :=
  MorphismProperty.Over.homMk U.ι rfl

/-- A morphism of étale schemes factors through an open subscheme that contains its image. -/
theorem exists_comp_openInclusion {V W : X.Etale} {U : V.left.Opens} (f : W ⟶ V)
    (h : ∀ w, f.left w ∈ U) : ∃ g : W ⟶ openSubscheme V U, g ≫ openInclusion V U = f := by
  have h' : Set.range f.left ⊆ Set.range U.ι := by
    rintro _ ⟨w, rfl⟩
    rw [Opens.range_ι]
    exact h w
  refine ⟨MorphismProperty.Over.homMk (IsOpenImmersion.lift U.ι f.left h') ?_,
    MorphismProperty.Over.Hom.ext (IsOpenImmersion.lift_fac U.ι f.left h')⟩
  exact (IsOpenImmersion.lift_fac_assoc U.ι f.left h' V.hom).trans (MorphismProperty.Over.w f)

/-- The inverse image of a sieve along a morphism of étale schemes is a covering, if its image lies
in the images of the members of the sieve. -/
theorem pullback_mem {V W : X.Etale} {S : Sieve V} (f : W ⟶ V)
    (h : ∀ w, ∃ (Z : X.Etale) (g : Z ⟶ V), S g ∧ f.left w ∈ Set.range g.left) :
    S.pullback f ∈ X.smallEtaleTopology W := by
  let U : V.left.Opens :=
    ⟨{v | ∃ (Z : X.Etale) (g : Z ⟶ V), S g ∧ v ∈ Set.range g.left},
      isOpen_iff_forall_mem_open.2 fun v ⟨Z, g, hg, hv⟩ ↦
        ⟨_, fun v' hv' ↦ ⟨Z, g, hg, hv'⟩, g.left.isOpenMap.isOpen_range, hv⟩⟩
  obtain ⟨f', rfl⟩ := exists_comp_openInclusion (U := U) f h
  rw [Sieve.pullback_comp]
  refine GrothendieckTopology.pullback_stable _ f' (ComplementaryLemmas.mem_smallEtaleTopology_iff _ |>.2
    fun v ↦ ?_)
  obtain ⟨Z, g, hg, z, hz⟩ : U.ι v ∈ U := v.2
  obtain ⟨g', rfl⟩ := exists_comp_openInclusion (U := U) g fun z ↦ ⟨Z, g, hg, z, rfl⟩
  exact ⟨Z, g', hg, z, U.ι.isOpenEmbedding.injective hz⟩

variable {R : Type u} [Ring R] {F : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)} {V W : X.Etale}

/-- The open subset of an étale scheme where a section of a sheaf vanishes. -/
def vanishingLocus (t : F.obj.obj (op V)) : V.left.Opens where
  carrier := {v | ∃ (W : X.Etale) (f : W ⟶ V), F.obj.map f.op t = 0 ∧ v ∈ Set.range f.left}
  is_open' := isOpen_iff_forall_mem_open.2 fun _ ⟨W, f, hf, hv⟩ ↦
    ⟨_, fun _ hv' ↦ ⟨W, f, hf, hv'⟩, f.left.isOpenMap.isOpen_range, hv⟩

/-- A section of a sheaf is zero, if it is zero on a covering. -/
theorem eq_zero_of_mem {t : F.obj.obj (op V)} {S : Sieve V} (hS : S ∈ X.smallEtaleTopology V)
    (h : ∀ ⦃W : X.Etale⦄ (f : W ⟶ V), S f → F.obj.map f.op t = 0) : t = 0 :=
  ((isSheaf_iff_isSheaf_of_type _ _).1 ((sheafCompose X.smallEtaleTopology
    (forget (ModuleCat.{u} R))).obj F).2 S hS).isSeparatedFor.ext
      fun _ f hf ↦ (h f hf).trans (map_zero (F.obj.map f.op).hom).symm

/-- The inverse image of a section vanishes if and only if its base lies over the vanishing locus of
the section. -/
theorem map_eq_zero_iff {t : F.obj.obj (op V)} (f : W ⟶ V) :
    F.obj.map f.op t = 0 ↔ ∀ w, f.left w ∈ vanishingLocus t := by
  refine ⟨fun h w ↦ ⟨W, f, h, w, rfl⟩, fun h ↦ ?_⟩
  let S : Sieve V :=
    { arrows Z g := F.obj.map g.op t = 0
      downward_closed {Y Z g} hg k := by
        rw [op_comp, F.obj.map_comp, ModuleCat.comp_apply, hg, map_zero] }
  refine eq_zero_of_mem (pullback_mem (S := S) f h) fun Z g hg ↦ ?_
  have h' : F.obj.map (g ≫ f).op t = 0 := hg
  rwa [op_comp, F.obj.map_comp, ModuleCat.comp_apply] at h'

/-- A section vanishes if it vanishes near all points. -/
theorem eq_zero_of_forall_mem {t : F.obj.obj (op V)} (h : ∀ v, v ∈ vanishingLocus t) : t = 0 := by
  have := (map_eq_zero_iff (𝟙 V)).2 fun v ↦ h _
  rwa [op_id, F.obj.map_id, ModuleCat.id_apply] at this

/-- The vanishing locus of an inverse image of a section is the inverse image of the vanishing
locus. -/
theorem mem_vanishingLocus_map {t : F.obj.obj (op V)} (f : W ⟶ V) {w : W.left} :
    w ∈ vanishingLocus (F.obj.map f.op t) ↔ f.left w ∈ vanishingLocus t := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨Z, g, hg, z, rfl⟩
    refine ⟨Z, g ≫ f, ?_, z, rfl⟩
    rwa [op_comp, F.obj.map_comp, ModuleCat.comp_apply]
  · let U : W.left.Opens := f.left ⁻¹ᵁ vanishingLocus t
    refine ⟨openSubscheme W U, openInclusion W U, ?_, ⟨w, h⟩, rfl⟩
    rw [← ModuleCat.comp_apply, ← F.obj.map_comp, ← op_comp]
    exact (map_eq_zero_iff _).2 fun w ↦ w.2

/-- The sections that vanish near a point. -/
def vanishingSections (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} R))
    (v : V.left) : Submodule R (F.obj.obj (op V)) where
  carrier := {t | v ∈ vanishingLocus t}
  zero_mem' := ⟨V, 𝟙 V, map_zero _, v, rfl⟩
  smul_mem' c t := fun ⟨W, f, hf, hv⟩ ↦ ⟨W, f, by rw [map_smul, hf, smul_zero], hv⟩
  add_mem' {t t'} ht ht' := by
    let U : V.left.Opens := vanishingLocus t ⊓ vanishingLocus t'
    refine ⟨openSubscheme V U, openInclusion V U, ?_, ⟨v, ht, ht'⟩, rfl⟩
    have h : ∀ w, (openInclusion V U).left w ∈ U := fun w ↦ w.2
    rw [map_add, (map_eq_zero_iff _).2 fun w ↦ (h w).1, (map_eq_zero_iff _).2 fun w ↦ (h w).2,
      add_zero]

end EtaleDuality
