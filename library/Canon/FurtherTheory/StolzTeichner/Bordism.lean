/-
Super Euclidean bordisms.
-/
import Canon.Lemmas.FurtherTheory.StolzTeichner.Embedding
import Canon.Lemmas.FurtherTheory.StolzTeichner.GermIsometry
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Super Euclidean bordisms

The objects of the bordism category of super Euclidean surfaces are collars: families of surfaces
with a core, in charts the line `z = z̄`, that separates two sides.  A bordism is a family of
surfaces to which neighbourhoods of the cores of two collars are mapped; its core is what remains
when the outer sides of the collars are taken away.  The morphisms are germs, along the cores, of
isometries.

## Main definitions

* `FurtherTheory.Collar S`: collars over `S`, with their maps `Collar.Map`.
* `FurtherTheory.Bordism Y₀ Y₁`: bordisms from `Y₀` to `Y₁`, with their maps `Bordism.Map`.
* `FurtherTheory.Bordism.refl`: the identity bordism of a collar.
* `FurtherTheory.Bordism.IsGluing`, `FurtherTheory.Bordism.Map.IsUnion`: a bordism is glued from two
  others, or their disjoint union.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace FurtherTheory

open CSManifold

/-- An object of the super Euclidean bordism category over the parameter space `S`: a family of
super Euclidean surfaces with a submanifold of dimension `1|1` relative to `S`, the core, which is
proper over `S` and on which `z = z̄` in every chart, and with a decomposition of the rest into two
open sides, both of which have the whole core in their closures. In a chart the core is, as a space,
an open subset of the product of the parameters and the line `z = z̄`
(`FurtherTheory.Collar.isOpenEmbedding_position`), and its functions are those of this line: the
morphisms to the core are the morphisms to the surfaces that have values in it and pull `z - z̄`
back to zero (`FurtherTheory.Collar.existsUnique_comp_eq`). Over each morphism to its parameter
space a collar has a pullback (`FurtherTheory.Collar.exists_pullback`).

See more: stolz-teichner-supersymmetric-field-theories p.32
See more: stolz-teichner-supersymmetric-field-theories p.27
See more: stolz-teichner-supersymmetric-field-theories p.46
See more: stolz-teichner-supersymmetric-field-theories p.21
Convention: the sides are open and have the core in their closures, as on p.21, which p.32 repeats for families. -/
structure Collar (S : CSManifold.{u}) : Type (u + 1) extends EuclideanFamily S where
  /-- The core. -/
  core : CSManifold.{u}
  /-- The inclusion of the core. -/
  incl : Hom core total
  isEmbedding_incl : incl.IsEmbedding
  evenDim_core : core.evenDim = S.evenDim + 1
  oddDim_core : core.oddDim = S.oddDim + 1
  z_eq_zbar : ∀ c ∈ atlas, incl.pullback c.domain c.coords.z = incl.pullback c.domain c.coords.zbar
  isProperMap_core : IsProperMap (proj.comp incl)
  /-- The positive side. -/
  plus : Opens total.space
  /-- The negative side. -/
  minus : Opens total.space
  disjoint_sides : Disjoint (plus : Set total.space) minus
  compl_core : (range incl)ᶜ = (plus : Set total.space) ∪ minus
  core_subset_closure : range incl ⊆ closure (plus : Set total.space) ∩ closure minus

variable {S'' S' S : CSManifold.{u}}

namespace Collar

/-- The morphism `φ`, defined near the core of the collar `Y'`, is a map to the collar `Y` over the
morphism `f` of parameter spaces: an isometry over `f` that restricts to a morphism of the cores and
sends each side to the side of the same name. -/
def IsMap (f : Hom S' S) (Y' : Collar S') (Y : Collar S) (φ : LocalHom Y'.total Y.total) : Prop :=
  EuclideanFamily.IsIsometry f Y'.toEuclideanFamily Y.toEuclideanFamily φ ∧
    (∃ (h : ∀ y, Y'.incl y ∈ φ.domain) (g : Hom Y'.core Y.core),
      φ.map.comp (Y'.incl.lift h) = Y.incl.comp g) ∧
    φ.image Y'.plus ⊆ Y.plus ∧ φ.image Y'.minus ⊆ Y.minus

theorem IsMap.comp {f : Hom S' S} {g : Hom S'' S'} {Y'' : Collar S''} {Y' : Collar S'}
    {Y : Collar S} {ψ : LocalHom Y'.total Y.total} {φ : LocalHom Y''.total Y'.total}
    (hψ : IsMap f Y' Y ψ) (hφ : IsMap g Y'' Y' φ) : IsMap (f.comp g) Y'' Y (ψ.comp φ) := by
  obtain ⟨iψ, ⟨h, k, e⟩, pψ, mψ⟩ := hψ
  obtain ⟨iφ, ⟨h', k', e'⟩, pφ, mφ⟩ := hφ
  have h₁ : ∀ t, φ.map.comp (Y''.incl.lift h') t ∈ ψ.domain := e' ▸ fun t => h (k' t)
  refine ⟨iψ.comp iφ, ⟨fun y => LocalHom.mem_domain_comp.2 ⟨h' y, h₁ y⟩, k.comp k', ?_⟩,
    (ψ.image_comp φ _).subset.trans ((ψ.image_mono pφ).trans pψ),
    (ψ.image_comp φ _).subset.trans ((ψ.image_mono mφ).trans mψ)⟩
  rw [LocalHom.comp_map_comp_lift ψ φ _ _ h' h₁, Hom.lift_congr e' _ fun t => h (k' t),
    ← Hom.lift_comp _ h, ← Hom.comp_assoc, e, Hom.comp_assoc]

theorem isMap_id (Y : Collar S) : IsMap (.id S) Y Y (.ofHom (.id Y.total)) :=
  ⟨Y.isIsometry_id, ⟨fun _ => trivial, .id _, incl_comp_lift _ _⟩,
    (LocalHom.image_ofHom_id _).subset, (LocalHom.image_ofHom_id _).subset⟩

theorem isMap_flip (Y : Collar S) : IsMap S.flip Y Y (.ofHom Y.total.flip) :=
  ⟨Y.toEuclideanFamily.flip.isIsometry, ⟨fun _ => trivial, Y.core.flip,
    (congrArg Y.total.flip.comp (incl_comp_lift Y.incl (U := ⊤) fun _ => trivial)).trans
      (comp_flip _).symm⟩, by rintro _ ⟨x, hx, rfl⟩; exact hx, by rintro _ ⟨x, hx, rfl⟩; exact hx⟩

/-- A morphism of collars of families over a morphism `f : S' → S` of parameter spaces: the germ
along the core of a morphism over `f` of families of surfaces that is defined near the core and
sends the core to the core and each side to the side of the same name.  Like all morphisms of
families it need be neither injective nor surjective.  The morphisms that are invertible on the
fibres are the cartesian ones (`FurtherTheory.Collar.Map.isFibrewise_iff_existsUnique`).  Every
morphism to the parameter space of a collar has a cartesian one over it
(`FurtherTheory.Collar.exists_pullback`), and a morphism over the identity that is bijective on the
cores is invertible (`FurtherTheory.Collar.Map.exists_inverse`).

See more: stolz-teichner-supersymmetric-field-theories p.32
See more: stolz-teichner-supersymmetric-field-theories p.21
See more: stolz-teichner-supersymmetric-field-theories p.26
Convention: the morphisms are those of p.32, germs of morphisms of families that send core and sides to their counterparts; by p.26 a morphism of families need be neither injective nor surjective. -/
@[ext]
structure Map (f : Hom S' S) (Y' : Collar S') (Y : Collar S) where
  /-- The germ. -/
  germ : Germ (range Y'.incl) (range Y.incl)
  exists_isMap : ∃ φ, germ = Quot.mk _ φ ∧ IsMap f Y' Y φ.1

/-- The composite of two maps of collars. -/
def Map.comp {f : Hom S' S} {g : Hom S'' S'} {Y'' : Collar S''} {Y' : Collar S'} {Y : Collar S}
    (ψ : Map f Y' Y) (φ : Map g Y'' Y') : Map (f.comp g) Y'' Y where
  germ := ψ.germ.comp φ.germ
  exists_isMap := by
    obtain ⟨χ, e, hχ⟩ := ψ.exists_isMap
    obtain ⟨ω, e', hω⟩ := φ.exists_isMap
    exact ⟨_, congrArg₂ Germ.comp e e', hχ.comp hω⟩

/-- The identity of a collar. -/
def Map.id (Y : Collar S) : Map (.id S) Y Y :=
  ⟨.id _, _, rfl, Y.isMap_id⟩

/-- The flip of a collar, which changes the sign of odd functions. -/
def flip (Y : Collar S) : Map S.flip Y Y :=
  ⟨.flip _, _, rfl, Y.isMap_flip⟩

/-- A map of collars is fibrewise invertible: it maps the core over each parameter bijectively to
the core over the image of the parameter. -/
def Map.IsFibrewise {f : Hom S' S} {Y' : Collar S'} {Y : Collar S} (φ : Map f Y' Y) : Prop :=
  φ.germ.IsFibrewise Y'.proj Y.proj f

/-- The maps `φ` of `Y` and `φ'` of `Y'` to the collar `Y''` make it their disjoint union: so is the
core. -/
def Map.IsUnion {Y Y' Y'' : Collar S} (φ : Map (.id S) Y Y'') (φ' : Map (.id S) Y' Y'') : Prop :=
  Function.Bijective (Sum.elim φ.germ.toFun φ'.germ.toFun)

theorem disjoint_plus_core (Y : Collar S) :
    Disjoint (Y.plus : Set Y.total.space) (range Y.incl) :=
  (disjoint_compl_left_iff_subset.2 subset_rfl).mono_left (Y.compl_core ▸ subset_union_left)

/-- If an open set does not meet the image of the positive side, it does not meet that of the
core. -/
theorem disjoint_image_core (Y : Collar S) {M : CSManifold.{u}} (φ : LocalHom Y.total M)
    {O : Set M.space} (hO : IsOpen O) (h : Disjoint (φ.image Y.plus) O) :
    Disjoint (φ.image (range Y.incl)) O := by
  rw [disjoint_left]
  rintro _ ⟨y, hy, rfl⟩ hyO
  obtain ⟨_, ⟨x, hx, rfl⟩, hxp⟩ := mem_closure_iff.1 (Y.core_subset_closure hy).1 _
    (φ.domain.2.isOpenMap_subtype_val _ (hO.preimage φ.map.toContinuousMap.continuous))
    ⟨y, hyO, rfl⟩
  exact disjoint_left.1 h ⟨x, hxp, rfl⟩ hx

/-- If an isometry sends the point `a` to the image of a point `y` of the core, then it sends points
near `a` to the images of points of the positive side near `y`. -/
theorem exists_mem_plus (Y : Collar S) {Z : EuclideanFamily S} {φ : LocalHom Y.total Z.total}
    (h : EuclideanFamily.IsIsometry (.id S) Y.toEuclideanFamily Z φ) {y a : φ.domain}
    (hy : y.1 ∈ range Y.incl) (e : φ.map a = φ.map y) {A B : Set φ.domain} (hA : IsOpen A)
    (hB : IsOpen B) (ha : a ∈ A) (hb : y ∈ B) :
    ∃ x ∈ B, x.1 ∈ Y.plus ∧ ∃ z ∈ A, φ.map z = φ.map x := by
  have hN : IsOpen (φ.map ⁻¹' (φ.map '' A) ∩ B) :=
    ((h.isOpenMap _ hA).preimage φ.map.toContinuousMap.continuous).inter hB
  obtain ⟨_, ⟨x, ⟨⟨z, hz, hzx⟩, hxB⟩, rfl⟩, hxp⟩ := mem_closure_iff.1
    (Y.core_subset_closure hy).1 _ (φ.domain.2.isOpenMap_subtype_val _ hN)
    ⟨y, ⟨⟨a, ha, e⟩, hb⟩, rfl⟩
  exact ⟨x, hxB, hxp, z, hz, hzx⟩

/-- An isometry that is injective on the positive side sends no point of the core to its image. -/
theorem disjoint_image_plus (Y : Collar S) {Z : EuclideanFamily S} {φ : LocalHom Y.total Z.total}
    (h : EuclideanFamily.IsIsometry (.id S) Y.toEuclideanFamily Z φ)
    (hφ : InjOn φ.map (Subtype.val ⁻¹' (Y.plus : Set Y.total.space))) :
    Disjoint (φ.image (range Y.incl)) (φ.image Y.plus) := by
  rw [disjoint_left]
  rintro _ ⟨y, hy, rfl⟩ ⟨a, ha, e⟩
  have hne : a ≠ y := by
    rintro rfl
    exact disjoint_left.1 Y.disjoint_plus_core ha hy
  obtain ⟨A, B, hA, hB, haA, hyB, hAB⟩ := t2_separation hne
  obtain ⟨x, hxB, hxp, z, hz, hzx⟩ := Y.exists_mem_plus h hy e
    (hA.inter (Y.plus.2.preimage continuous_subtype_val)) hB ⟨haA, ha⟩ hyB
  exact disjoint_left.1 hAB hz.1 (hφ hz.2 hxp hzx ▸ hxB)

end Collar

/-- What remains of the surface `M` of a bordism without the outer sides of its two collars, which
are mapped to it by `i₀` and `i₁`. -/
def Bordism.remainder {Y₀ Y₁ : Collar S} {M : CSManifold.{u}} (i₀ : LocalHom Y₀.total M)
    (i₁ : LocalHom Y₁.total M) : Set M.space :=
  (i₀.image Y₀.plus ∪ i₁.image Y₁.minus)ᶜ

/-- A super Euclidean bordism over `S` from the collar `Y₀` to the collar `Y₁`: a family of surfaces
and isometries to it, `source` and `target`, of neighbourhoods of the cores of the two collars.
Each embeds the positive side in the complement of what `target` makes of the core and the negative
side.  The core of the bordism is what remains without the positive side of `Y₀` and the negative
side of `Y₁`.  It is proper over `S`, and its boundary consists of the cores of the collars: with
the outer sides of any neighbourhoods of these it contains a neighbourhood of itself.  This last law
holds exactly when the pieces are open from which the source glues composites
(`FurtherTheory.Bordism.exists_eq_iff_isOpen`). Two bordisms with a common collar can be glued
(`FurtherTheory.Bordism.exists_gluing`).

See more: stolz-teichner-supersymmetric-field-theories p.32
See more: stolz-teichner-supersymmetric-field-theories p.21
See more: stolz-teichner-supersymmetric-field-theories p.36
See more: stolz-teichner-supersymmetric-field-theories p.22
Convention: `source` and `target` are embeddings on the positive sides, as on p.21, and isometries on both sides, as on p.36; the core is an ordinary bordism between the cores of the collars, as on p.22, and has no other boundary, since otherwise two bordisms need not have the composite that p.22 constructs. -/
structure Bordism (Y₀ Y₁ : Collar S) : Type (u + 1) where
  /-- The family of surfaces. -/
  surface : EuclideanFamily S
  /-- The map of a neighbourhood of the incoming core. -/
  source : LocalHom Y₀.total surface.total
  /-- The map of a neighbourhood of the outgoing core. -/
  target : LocalHom Y₁.total surface.total
  isIsometry_source : EuclideanFamily.IsIsometry (.id S) Y₀.toEuclideanFamily surface source
  isIsometry_target : EuclideanFamily.IsIsometry (.id S) Y₁.toEuclideanFamily surface target
  core_subset_source : range Y₀.incl ⊆ source.domain
  core_subset_target : range Y₁.incl ⊆ target.domain
  injOn_source : InjOn source.map (Subtype.val ⁻¹' (Y₀.plus : Set Y₀.total.space))
  injOn_target : InjOn target.map (Subtype.val ⁻¹' (Y₁.plus : Set Y₁.total.space))
  disjoint_source : Disjoint (source.image Y₀.plus) (target.image (Y₁.minus ∪ range Y₁.incl))
  disjoint_target : Disjoint (target.image Y₁.plus) (target.image (Y₁.minus ∪ range Y₁.incl))
  isProperMap_core : IsProperMap fun x : Bordism.remainder source target => surface.proj x.1
  isThickening : ∀ (V₀ : Opens Y₀.total.space) (V₁ : Opens Y₁.total.space), range Y₀.incl ⊆ V₀ →
    range Y₁.incl ⊆ V₁ → Bordism.remainder source target ⊆ interior
      (Bordism.remainder source target ∪ source.image (V₀ ∩ Y₀.plus) ∪ target.image (V₁ ∩ Y₁.minus))

namespace Bordism

variable {Y₀'' Y₁'' : Collar S''} {Y₀' Y₁' : Collar S'} {Y₀ Y₁ Y₂ : Collar S}

/-- The core of a bordism: the surfaces without the outer sides of the collars. -/
def core (B : Bordism Y₀ Y₁) : Set B.surface.total.space :=
  remainder B.source B.target

theorem isOpen_image_minus (B : Bordism Y₀ Y₁) : IsOpen (B.target.image Y₁.minus) :=
  B.isIsometry_target.isOpenMap _ (Y₁.minus.2.preimage continuous_subtype_val)

theorem image_source_core_subset (B : Bordism Y₀ Y₁) : B.source.image (range Y₀.incl) ⊆ B.core := by
  refine disjoint_compl_right_iff_subset.1 ?_
  rw [core, remainder, compl_compl, disjoint_union_right]
  exact ⟨Y₀.disjoint_image_plus B.isIsometry_source B.injOn_source,
    Y₀.disjoint_image_core B.source B.isOpen_image_minus
      (B.disjoint_source.mono_right (B.target.image_mono subset_union_left))⟩

theorem image_target_core_subset (B : Bordism Y₀ Y₁) : B.target.image (range Y₁.incl) ⊆ B.core := by
  refine disjoint_compl_right_iff_subset.1 ?_
  rw [core, remainder, compl_compl, disjoint_union_right]
  exact ⟨(B.disjoint_source.mono_right (B.target.image_mono subset_union_right)).symm,
    Y₁.disjoint_image_core B.target B.isOpen_image_minus
      (B.disjoint_target.mono_right (B.target.image_mono subset_union_left))⟩

/-- The germ of the map of the incoming collar. -/
def incoming (B : Bordism Y₀ Y₁) : Germ (range Y₀.incl) B.core :=
  Quot.mk _ ⟨B.source, B.core_subset_source, B.image_source_core_subset⟩

/-- The germ of the map of the outgoing collar. -/
def outgoing (B : Bordism Y₀ Y₁) : Germ (range Y₁.incl) B.core :=
  Quot.mk _ ⟨B.target, B.core_subset_target, B.image_target_core_subset⟩

theorem remainder_id (Y : Collar S) :
    remainder (.ofHom (.id Y.total)) (.ofHom (.id Y.total)) = range Y.incl := by
  rw [remainder, LocalHom.image_ofHom_id, LocalHom.image_ofHom_id, ← Y.compl_core, compl_compl]

/-- The identity bordism of a collar: the collar itself with the identity isometries.  It is the
unit of gluing: what is glued from it and a bordism, on either side, is this bordism up to an
isometry that is the identity on the collars
(`FurtherTheory.Bordism.exists_isGluing_refl_left_iff`,
`FurtherTheory.Bordism.exists_isGluing_refl_right_iff`).

See more: stolz-teichner-supersymmetric-field-theories p.22 -/
def refl (Y : Collar S) : Bordism Y Y where
  surface := Y.toEuclideanFamily
  source := .ofHom (.id Y.total)
  target := .ofHom (.id Y.total)
  isIsometry_source := Y.isIsometry_id
  isIsometry_target := Y.isIsometry_id
  core_subset_source := fun _ _ => trivial
  core_subset_target := fun _ _ => trivial
  injOn_source := Subtype.val_injective.injOn
  injOn_target := Subtype.val_injective.injOn
  disjoint_source := by
    rw [LocalHom.image_ofHom_id, LocalHom.image_ofHom_id, disjoint_union_right]
    exact ⟨Y.disjoint_sides, Y.disjoint_plus_core⟩
  disjoint_target := by
    rw [LocalHom.image_ofHom_id, LocalHom.image_ofHom_id, disjoint_union_right]
    exact ⟨Y.disjoint_sides, Y.disjoint_plus_core⟩
  isProperMap_core := by
    rw [remainder_id]
    let e := Y.isEmbedding_incl.1.toHomeomorph
    refine (congrArg IsProperMap (funext fun x => ?_)).mp
      (Y.isProperMap_core.comp e.symm.isProperMap)
    exact congrArg (fun x : range Y.incl => Y.proj x.1) (e.apply_symm_apply x)
  isThickening V₀ V₁ h₀ h₁ := by
    rw [remainder_id, LocalHom.image_ofHom_id, LocalHom.image_ofHom_id]
    refine (subset_inter h₀ h₁).trans (interior_maximal ?_ (V₀.2.inter V₁.2))
    intro x hx
    by_cases h : x ∈ range Y.incl
    · exact Or.inl (Or.inl h)
    · rcases Y.compl_core.subset h with h | h
      · exact Or.inl (Or.inr ⟨hx.1, h⟩)
      · exact Or.inr ⟨hx.2, h⟩

/-- A morphism of bordisms of families over a morphism `f : S' → S` of parameter spaces: morphisms
over `f` of both collars and the germ along the core of a morphism over `f` of the families of
surfaces, compatible with the maps of the collars to the surfaces.  Like all morphisms of families
they need be neither injective nor surjective: both parts of a disjoint union are mapped to it
(`FurtherTheory.Bordism.Over.exists_union_forall_bijective`).  The morphisms that are invertible on
the fibres are the cartesian ones (`FurtherTheory.Bordism.Map.isFibrewise_iff_cartesian`); over one
parameter space they are the invertible isometries (`FurtherTheory.Bordism.Map.exists_inverse`).

See more: stolz-teichner-supersymmetric-field-theories p.32
See more: stolz-teichner-supersymmetric-field-theories p.22
See more: stolz-teichner-supersymmetric-field-theories p.26
Convention: the isometry of the surfaces sends the core to the core, without which the germs could not be composed. As p.32 says, the three maps of p.22 are morphisms of families, which by p.26 need be neither injective nor surjective, and those of the collars are morphisms of collars. -/
@[ext]
structure Map (f : Hom S' S) (B' : Bordism Y₀' Y₁') (B : Bordism Y₀ Y₁) where
  /-- The germ of the isometry of the surfaces. -/
  onSurface : Germ B'.core B.core
  isIsometric : EuclideanFamily.IsIsometricGerm f B'.surface B.surface onSurface
  /-- The map of the incoming collars. -/
  onSource : Collar.Map f Y₀' Y₀
  /-- The map of the outgoing collars. -/
  onTarget : Collar.Map f Y₁' Y₁
  incoming_comp : B.incoming.comp onSource.germ = onSurface.comp B'.incoming
  outgoing_comp : B.outgoing.comp onTarget.germ = onSurface.comp B'.outgoing

/-- The composite of two maps of bordisms. -/
def Map.comp {f : Hom S' S} {g : Hom S'' S'} {B'' : Bordism Y₀'' Y₁''} {B' : Bordism Y₀' Y₁'}
    {B : Bordism Y₀ Y₁} (ψ : Map f B' B) (φ : Map g B'' B') : Map (f.comp g) B'' B where
  onSurface := ψ.onSurface.comp φ.onSurface
  isIsometric := ψ.isIsometric.comp φ.isIsometric
  onSource := ψ.onSource.comp φ.onSource
  onTarget := ψ.onTarget.comp φ.onTarget
  incoming_comp := by
    rw [Collar.Map.comp, ← Germ.comp_assoc, ψ.incoming_comp, Germ.comp_assoc, φ.incoming_comp,
      Germ.comp_assoc]
  outgoing_comp := by
    rw [Collar.Map.comp, ← Germ.comp_assoc, ψ.outgoing_comp, Germ.comp_assoc, φ.outgoing_comp,
      Germ.comp_assoc]

/-- The identity of a bordism. -/
def Map.id (B : Bordism Y₀ Y₁) : Map (.id S) B B where
  onSurface := .id _
  isIsometric := ⟨_, rfl, B.surface.isIsometry_id⟩
  onSource := .id Y₀
  onTarget := .id Y₁
  incoming_comp := (Germ.comp_id _).trans (Germ.id_comp _).symm
  outgoing_comp := (Germ.comp_id _).trans (Germ.id_comp _).symm

/-- The flip of a bordism, which changes the sign of odd functions. -/
def flip (B : Bordism Y₀ Y₁) : Map S.flip B B where
  onSurface := .flip _
  isIsometric := ⟨_, rfl, B.surface.flip.isIsometry⟩
  onSource := Y₀.flip
  onTarget := Y₁.flip
  incoming_comp := B.incoming.comp_flip
  outgoing_comp := B.outgoing.comp_flip

/-- A map of bordisms is fibrewise invertible: it maps the cores of the bordism and of its collars
over each parameter bijectively to those over the image of the parameter. -/
def Map.IsFibrewise {f : Hom S' S} {B' : Bordism Y₀' Y₁'} {B : Bordism Y₀ Y₁} (φ : Map f B' B) :
    Prop :=
  φ.onSource.IsFibrewise ∧ φ.onTarget.IsFibrewise ∧
    φ.onSurface.IsFibrewise B'.surface.proj B.surface.proj f

/-- The maps `φ` of `B` and `φ'` of `B'` to the bordism `B''` make it their disjoint union: so are
the cores of the bordism and of its collars. -/
def Map.IsUnion {Z₀ Z₁ W₀ W₁ : Collar S} {B : Bordism Y₀ Y₁} {B' : Bordism Z₀ Z₁}
    {B'' : Bordism W₀ W₁} (φ : Map (.id S) B B'') (φ' : Map (.id S) B' B'') : Prop :=
  φ.onSource.IsUnion φ'.onSource ∧ φ.onTarget.IsUnion φ'.onTarget ∧
    Function.Bijective (Sum.elim φ.onSurface.toFun φ'.onSurface.toFun)

/-- The germs `g₁` and `g₂` glue the bordism `B`, from `Y₀` to `Y₂`, from the bordisms `B₁`, from
`Y₀` to `Y₁`, and `B₂`, from `Y₁` to `Y₂`: they are isometries of the surfaces, carry the outer
collars to those of `B` and agree on the collar `Y₁`, and the core of `B` is the disjoint union of
the core of `B₂` and the core of `B₁` without its outgoing boundary. -/
def IsGluing {B₁ : Bordism Y₀ Y₁} {B₂ : Bordism Y₁ Y₂} {B : Bordism Y₀ Y₂}
    (g₁ : Germ B₁.core B.core) (g₂ : Germ B₂.core B.core) : Prop :=
  (EuclideanFamily.IsIsometricGerm (.id S) B₁.surface B.surface g₁ ∧
    EuclideanFamily.IsIsometricGerm (.id S) B₂.surface B.surface g₂) ∧
  (g₁.comp B₁.incoming = B.incoming ∧ g₂.comp B₂.outgoing = B.outgoing ∧
    g₁.comp B₁.outgoing = g₂.comp B₂.incoming) ∧
  Function.Bijective (Sum.elim (fun x : ((range B₁.outgoing.toFun)ᶜ : Set B₁.core) => g₁.toFun x.1)
    g₂.toFun)

theorem core_refl (Y : Collar S) : (refl Y).core = range Y.incl :=
  remainder_id Y

theorem surjective_outgoing_refl (Y : Collar S) : Function.Surjective (refl Y).outgoing.toFun :=
  fun x => ⟨⟨x.1, (core_refl Y).subset x.2⟩, rfl⟩

/-- A map of collars, as a map of their identity bordisms. -/
def Map.ofCollar {f : Hom S' S} {Y' : Collar S'} {Y : Collar S} (φ : Collar.Map f Y' Y) :
    Map f (refl Y') (refl Y) where
  onSurface := ((Germ.ofSubset (core_refl Y).superset).comp φ.germ).comp
    (Germ.ofSubset (core_refl Y').subset)
  isIsometric := by
    obtain ⟨κ, e, hκ⟩ := φ.exists_isMap
    exact ⟨_, (congrArg (Germ.comp · _) ((congrArg (Germ.comp _) e).trans
      (Germ.ofSubset_comp_mk _ κ))).trans (Germ.mk_comp_ofSubset _ _), hκ.1⟩
  onSource := φ
  onTarget := φ
  incoming_comp := (((Germ.ofSubset (core_refl Y).superset).comp
    φ.germ).comp_ofSubset_comp_ofSubset (core_refl Y').superset _).symm
  outgoing_comp := (((Germ.ofSubset (core_refl Y).superset).comp
    φ.germ).comp_ofSubset_comp_ofSubset (core_refl Y').superset _).symm

theorem Map.isFibrewise_ofCollar {f : Hom S' S} {Y' : Collar S'} {Y : Collar S}
    {φ : Collar.Map f Y' Y} (hφ : φ.IsFibrewise) : (ofCollar φ).IsFibrewise :=
  ⟨hφ, hφ, ((Germ.isFibrewise_ofSubset Y.proj (core_refl Y).superset (core_refl Y).subset).comp
    hφ).comp (Germ.isFibrewise_ofSubset Y'.proj (core_refl Y').subset (core_refl Y').superset)⟩

/-- A bordism is glued from the identity of its incoming collar and itself. -/
theorem isGluing_reflLeft (B : Bordism Y₀ Y₁) :
    IsGluing (B₁ := refl Y₀) (B := B) (B.incoming.comp (.ofSubset (core_refl Y₀).subset))
      (.id B.core) := by
  have h := B.incoming.comp_ofSubset_comp_ofSubset (core_refl Y₀).superset (core_refl Y₀).subset
  refine ⟨⟨⟨_, Germ.mk_comp_ofSubset _ (core_refl Y₀).subset, B.isIsometry_source⟩,
    ⟨_, rfl, B.surface.isIsometry_id⟩⟩, ⟨h, Germ.id_comp _, h.trans (Germ.id_comp _).symm⟩, ?_⟩
  exact ⟨.sumElim (fun x => (x.2 (surjective_outgoing_refl Y₀ x.1)).elim) Function.injective_id
    fun x => (x.2 (surjective_outgoing_refl Y₀ x.1)).elim, fun x => ⟨.inr x, rfl⟩⟩

/-- The outgoing core is embedded in the core of a bordism. -/
theorem injective_outgoing (B : Bordism Y₀ Y₁) : Function.Injective B.outgoing.toFun := by
  intro a y e
  by_contra hne
  let a' : B.target.domain := ⟨a, B.core_subset_target a.2⟩
  let y' : B.target.domain := ⟨y, B.core_subset_target y.2⟩
  have hne' : a' ≠ y' := fun h => hne (Subtype.ext (congrArg (fun z => z.1) h))
  obtain ⟨A, A', hA, hA', ha, hy, hAA'⟩ := t2_separation hne'
  obtain ⟨x, hxA', hxp, z, hzA, hz⟩ := Y₁.exists_mem_plus B.isIsometry_target y.2
    (congrArg Subtype.val e : B.target.map a' = B.target.map y') hA hA' ha hy
  by_cases hzp : z.1 ∈ Y₁.plus
  · exact disjoint_left.1 hAA' hzA (B.injOn_target hzp hxp hz ▸ hxA')
  · refine disjoint_left.1 B.disjoint_target ⟨x, hxp, rfl⟩ ⟨z, ?_, hz⟩
    by_cases hzc : z.1 ∈ range Y₁.incl
    · exact Or.inr hzc
    · exact Or.inl ((Y₁.compl_core.subset hzc).resolve_left hzp)

/-- A bordism is glued from itself and the identity of its outgoing collar. -/
theorem isGluing_reflRight (B : Bordism Y₀ Y₁) :
    IsGluing (B₂ := refl Y₁) (B := B) (.id B.core)
      (B.outgoing.comp (.ofSubset (core_refl Y₁).subset)) := by
  have h := B.outgoing.comp_ofSubset_comp_ofSubset (core_refl Y₁).superset (core_refl Y₁).subset
  refine ⟨⟨⟨_, rfl, B.surface.isIsometry_id⟩, ⟨_, Germ.mk_comp_ofSubset _ (core_refl Y₁).subset,
    B.isIsometry_target⟩⟩, ⟨Germ.id_comp _, h, (Germ.id_comp _).trans h.symm⟩, ?_⟩
  have h (x : (refl Y₁).core) : (B.outgoing.comp (.ofSubset (core_refl Y₁).subset)).toFun x =
      B.outgoing.toFun ⟨x.1, (core_refl Y₁).subset x.2⟩ := Germ.toFun_comp _ _ _
  refine ⟨.sumElim Subtype.val_injective (fun x y e => ?_) fun x y e => ?_, fun x => ?_⟩
  · exact Subtype.ext (congrArg (fun z => z.1)
      (B.injective_outgoing ((h x).symm.trans (e.trans (h y)))))
  · exact x.2 ⟨_, (h y).symm.trans e.symm⟩
  · by_cases hx : x ∈ range B.outgoing.toFun
    · obtain ⟨y, rfl⟩ := hx
      exact ⟨.inr ⟨y.1, (core_refl Y₁).superset y.2⟩, h _⟩
    · exact ⟨.inl ⟨x, hx⟩, rfl⟩

end Bordism

end FurtherTheory

end
