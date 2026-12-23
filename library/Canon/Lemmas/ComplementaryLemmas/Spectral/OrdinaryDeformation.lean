import Canon.AlgebraicGeometry.Spectral.PDivisibleGroup.UniversalDeformation
import Canon.Lemmas.ComplementaryLemmas.Spectral.LocalizedInitial
import Canon.Lemmas.ComplementaryLemmas.Spectral.TaggingInverse
import Canon.Lemmas.FoundationalLemmas.FixedPoints.HomotopyLifting
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial

/-!
# Deformations of p-divisible groups on `π₀`

A deformation of `G₀` over an adic `E∞`-ring `A` gives one over the ordinary adic ring `π₀A`. So a
morphism in the infinity-category of deformations gives a continuous map `π₀A → π₀A'` that extends
the scalars of the one group over `π₀A` to those of the other. An equivalence gives a homeomorphism
and bijections of the homotopy groups of `A` and `A'`.

## Main definitions and results

* `ComplementaryLemmas.OrdinaryDeformation.functor G₀`: the functor to deformations over ordinary rings.
* `ComplementaryLemmas.OrdinaryDeformation.isIso_iff`: isomorphisms of these.
* `ComplementaryLemmas.AdicDeformation.nonempty_hom_of_edge`,
  `ComplementaryLemmas.AdicDeformation.exists_isHomeomorph_of_isInvertibleEdge`,
  `ComplementaryLemmas.AdicDeformation.nonempty_homotopyGroup_equiv`: morphisms and equivalences in the
  infinity-category.
* `ComplementaryLemmas.AdicDeformation.nonempty_hom_of_isUniversalDeformation`: on `π₀`, every deformation
  over a complete ring is an extension of scalars of a universal one.
* `ComplementaryLemmas.AdicDeformation.exists_isInvertibleEdge_of_isUniversalDeformation`: universal
  deformations are equivalent.
-/

universe u

open CategoryTheory DeltaGeneratedQuillen EInfinityRingSpace InfinityCat Opposite Simplicial SSet
open CategoryTheory.Functor (isoWhiskerLeft isoWhiskerRight)

noncomputable section

namespace ComplementaryLemmas

variable {P : Operad.EInfinityPair.{u}} {p : ℕ} [Fact p.Prime] {R₀ : Type u} [CommRing R₀]

/-- The deformations of `G₀` over adic `E∞`-rings, as objects of a category in which only the
ordinary deformations over the rings `π₀A` count. -/
structure OrdinaryDeformation (G₀ : PDivisibleGroupCat (discretePi0 P R₀) p) where
  /-- The deformation over `A`. -/
  of : AdicDeformation G₀

namespace OrdinaryDeformation

variable {G₀ : PDivisibleGroupCat (discretePi0 P R₀) p}

/-- The ring `π₀A`. -/
abbrev pi0 (X : OrdinaryDeformation G₀) : Type u := X.of.ring.pi0.ring

/-- The points of the torsion of the group over `π₀A`. -/
abbrev points (X : OrdinaryDeformation G₀) :
    CommAlgCat.{u} X.pi0 ⥤ (AddCommGrpCat.FinitePrimaryGroup.{u} ⟨p, Fact.out⟩)ᵒᵖ ⥤ Type u :=
  (familyPoints X.of.ring.pi0 p).obj (op X.of.algebras)

/-- A map from a deformation over `π₀A` to one over `π₀A'`: a continuous map `π₀A → π₀A'` and an
isomorphism of the second deformation with the extension of scalars of the first. -/
structure Hom (X Y : OrdinaryDeformation G₀) where
  /-- The map `π₀A → π₀A'`. -/
  ring : X.pi0 →+* Y.pi0
  continuous_ring : Continuous ring
  /-- The isomorphism of the groups over `π₀A'`. -/
  points : Y.points ≅ CommAlgCat.restrictScalars ring ⋙ X.points
  carriesTaggings : CarriesTaggings ring points.hom X.of.group.2 Y.of.group.2

variable {X Y Z : OrdinaryDeformation G₀}

/-- Maps of deformations are equal if they agree on elements of the rings and on points. -/
theorem Hom.ext {f g : Hom X Y} (h : ∀ a, f.ring a = g.ring a)
    (h' : ∀ (B : CommAlgCat.{u} Y.pi0) M (x : (Y.points.obj B).obj M) z,
      (((f.points.hom.app B).app M x).hom z : B) = ((g.points.hom.app B).app M x).hom z) :
    f = g := by
  obtain ⟨φ, _, θ, _⟩ := f
  obtain ⟨ψ, _, η, _⟩ := g
  obtain rfl : φ = ψ := RingHom.ext h
  congr
  ext B M x
  exact CommAlgCat.hom_ext (AlgHom.ext fun z => h' B M x z)

/-- The composite of two maps of deformations. -/
def Hom.comp (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  ring := g.ring.comp f.ring
  continuous_ring := g.continuous_ring.comp f.continuous_ring
  points := g.points ≪≫ isoWhiskerLeft (CommAlgCat.restrictScalars g.ring) f.points ≪≫
    isoWhiskerRight (CommAlgCat.restrictScalarsCompIso f.ring g.ring (g.ring.comp f.ring)
      fun _ => rfl) X.points
  carriesTaggings := TaggingValue.carriesTaggings_comp (fun _ => rfl)
    (fun B => ⟨(CommAlgCat.restrictScalarsCompIso f.ring g.ring (g.ring.comp f.ring)
      fun _ => rfl).hom.app B, fun _ => rfl, rfl⟩) f.carriesTaggings g.carriesTaggings

instance : Category (OrdinaryDeformation G₀) where
  Hom := Hom
  id X :=
    { ring := RingHom.id _
      continuous_ring := continuous_id
      points := isoWhiskerRight CommAlgCat.restrictScalarsIdIso X.points
      carriesTaggings := TaggingValue.carriesTaggings_id (fun _ => rfl)
        (fun B => ⟨CommAlgCat.restrictScalarsIdIso.hom.app B, fun _ => rfl, rfl⟩) _ }
  comp := Hom.comp
  id_comp _ := Hom.ext (fun _ => rfl) fun _ _ _ _ => rfl
  comp_id _ := Hom.ext (fun _ => rfl) fun _ _ _ _ => rfl
  assoc _ _ _ := Hom.ext (fun _ => rfl) fun _ _ _ _ => rfl

/-- The deformation over `π₀A` that a deformation over `A` gives. -/
def functor (G₀ : PDivisibleGroupCat (discretePi0 P R₀) p) :
    AdicDeformation G₀ ⥤ OrdinaryDeformation G₀ where
  obj X := ⟨X⟩
  map {X Y} f :=
    { ring := Spectral.pi0Hom f.ring.1 X.ring.pi0 Y.ring.pi0
      continuous_ring := f.ring.2
      points := @asIso _ _ _ _ _ f.isIso
      carriesTaggings := f.carriesTaggings }
  map_id _ := Hom.ext Spectral.pi0Hom_id fun _ _ x z => congrArg x.hom (componentsMap_id z)
  map_comp f g := Hom.ext (Spectral.pi0Hom_comp f.ring.1 g.ring.1) fun _ _ x z =>
    congrArg x.hom (componentsMap_comp _ _ z)

/-- The inverse of the map of rings, if that is a homeomorphism. -/
abbrev Hom.ringInverse (f : Hom X Y) (hf : IsHomeomorph f.ring) : Y.pi0 →+* X.pi0 :=
  (RingEquiv.ofBijective f.ring hf.bijective).symm

/-- Restriction of scalars to `π₀A'` and back to `π₀A` changes nothing. -/
abbrev Hom.restrictInverse (f : Hom X Y) (hf : IsHomeomorph f.ring) :
    𝟭 (CommAlgCat X.pi0) ≅
      CommAlgCat.restrictScalars (f.ringInverse hf) ⋙ CommAlgCat.restrictScalars f.ring :=
  CommAlgCat.restrictScalarsIdIso ≪≫
    (CommAlgCat.restrictScalarsCompIso f.ring (f.ringInverse hf) (RingHom.id _)
      (RingEquiv.ofBijective f.ring hf.bijective).symm_apply_apply).symm

/-- The inverse of a map of deformations for which `π₀A → π₀A'` is a homeomorphism. -/
def Hom.inverse (f : Hom X Y) (hf : IsHomeomorph f.ring) : Hom Y X where
  ring := f.ringInverse hf
  continuous_ring := hf.homeomorph.symm.continuous
  points := isoWhiskerRight (f.restrictInverse hf) X.points ≪≫
    isoWhiskerLeft (CommAlgCat.restrictScalars (f.ringInverse hf)) f.points.symm
  carriesTaggings := by
    refine TaggingValue.carriesTaggings_symm f.continuous_ring hf.homeomorph.symm.continuous
      (RingEquiv.ofBijective f.ring hf.bijective).symm_apply_apply
      (RingEquiv.ofBijective f.ring hf.bijective).apply_symm_apply
      (fun B => ⟨(f.restrictInverse hf).hom.app B, fun _ => rfl, ?_⟩) f.carriesTaggings
    exact (Category.assoc _ _ _).trans ((congrArg _ (f.points.inv_hom_id_app _)).trans
      (Category.comp_id _))

/-- A map of deformations followed by its inverse is the identity. -/
theorem comp_inverse (f : X ⟶ Y) (hf : IsHomeomorph f.ring) : f ≫ f.inverse hf = 𝟙 X := by
  refine Hom.ext (RingEquiv.ofBijective f.ring hf.bijective).symm_apply_apply fun B M x z => ?_
  exact congrArg
    (fun k => (k.app M ((X.points.map ((f.restrictInverse hf).hom.app B)).app M x)).hom z)
      (f.points.inv_hom_id_app ((CommAlgCat.restrictScalars (f.ringInverse hf)).obj B))

/-- A map of deformations is an isomorphism exactly if the map `π₀A → π₀A'` is a homeomorphism. -/
theorem isIso_iff {f : X ⟶ Y} : IsIso f ↔ IsHomeomorph f.ring := by
  refine ⟨fun _ => ?_, fun hf => ?_⟩
  · exact (Homeomorph.mk ⟨f.ring, (inv f).ring,
      fun a => congrArg (fun g : X ⟶ X => g.ring a) (IsIso.hom_inv_id f),
      fun a => congrArg (fun g : Y ⟶ Y => g.ring a) (IsIso.inv_hom_id f)⟩ f.continuous_ring
        (inv f).continuous_ring).isHomeomorph
  · let g : Y ⟶ X := f.inverse hf
    have hg : IsHomeomorph g.ring := hf.homeomorph.symm.isHomeomorph
    have : IsSplitMono g := .mk' ⟨g.inverse hg, comp_inverse g hg⟩
    have : IsSplitEpi g := .mk' ⟨f, comp_inverse f hf⟩
    have := isIso_of_mono_of_isSplitEpi g
    have : IsIso (f ≫ g) := (comp_inverse f hf).symm ▸ inferInstanceAs (IsIso (𝟙 X))
    exact IsIso.of_isIso_comp_right f g

/-- Equivalences of deformations are isomorphisms on `π₀`. -/
theorem isInvertedBy_functor :
    (AdicDeformation.equivalences (G₀ := G₀)).IsInvertedBy (functor G₀) :=
  fun _ _ _ hf => isIso_iff.2 hf.2

end OrdinaryDeformation

namespace AdicDeformation

variable {G₀ : PDivisibleGroupCat (discretePi0 P R₀) p}

/-- The homotopy groups of the ring at zero, as a functor on deformations. -/
def homotopyGroupFunctor (G₀ : PDivisibleGroupCat (discretePi0 P R₀) p) (n : ℕ) :
    AdicDeformation G₀ ⥤ Type u where
  obj X := X.ring.ring.homotopyGroup n
  map f := TypeCat.ofHom (piMap f.ring.1.toContinuousMap (Spectral.hom_zero f.ring.1) n)
  map_id X := by
    ext x
    exact congrFun (piMap_id _ rfl n) x
  map_comp f g := by
    ext x
    exact (congrFun (piMap_comp _ _ (Spectral.hom_zero f.ring.1) (Spectral.hom_zero g.ring.1)
      (Spectral.hom_zero (f ≫ g).ring.1) n) x).symm

/-- A map that is bijective on homotopy groups is so for any name of the base point. -/
theorem bijective_piMap {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] {f : C(S, T)}
    (hf : IsPiBijective f) {x : S} {y : T} (h : f x = y) (n : ℕ) :
    Function.Bijective (piMap f h n) := by
  subst h
  exact hf.2 n x

/-- Equivalences of deformations are bijective on homotopy groups. -/
theorem isInvertedBy_homotopyGroupFunctor (n : ℕ) :
    (equivalences (G₀ := G₀)).IsInvertedBy (homotopyGroupFunctor G₀ n) := fun _ _ f hf =>
  (isIso_iff_bijective _).2 (bijective_piMap
    (FoundationalLemmas.FixedPoints.isPiBijective_of_isWeakHomotopyEquiv hf.1)
      (Spectral.hom_zero f.ring.1) n)

section Edges

variable {C : Type (u + 1)} [Category.{u + 1} C] (F : C ⥤ AdicDeformation G₀) {X Y : C}
  {e : Edge ((toLocalizedNerve (equivalences.inverseImage F)).app _ (nerveEquiv.symm X))
    ((toLocalizedNerve (equivalences.inverseImage F)).app _ (nerveEquiv.symm Y))}

/-- A morphism between two deformations in the infinity-category gives one on `π₀`. -/
theorem nonempty_hom_of_edge
    (e : Edge ((toLocalizedNerve (equivalences.inverseImage F)).app _ (nerveEquiv.symm X))
      ((toLocalizedNerve (equivalences.inverseImage F)).app _ (nerveEquiv.symm Y))) :
    Nonempty ((OrdinaryDeformation.functor G₀).obj (F.obj X) ⟶
      (OrdinaryDeformation.functor G₀).obj (F.obj Y)) :=
  nonempty_hom_of_edge_localizedNerve (F ⋙ OrdinaryDeformation.functor G₀)
    (fun _ _ _ hf => OrdinaryDeformation.isInvertedBy_functor _ hf) e

/-- An equivalence between two deformations in the infinity-category gives a map on `π₀` for which
`π₀A → π₀A'` is a homeomorphism. -/
theorem exists_isHomeomorph_of_isInvertibleEdge (he : IsInvertibleEdge e) :
    ∃ f : (OrdinaryDeformation.functor G₀).obj (F.obj X) ⟶
      (OrdinaryDeformation.functor G₀).obj (F.obj Y), IsHomeomorph f.ring :=
  (nonempty_iso_of_localizedNerve (F ⋙ OrdinaryDeformation.functor G₀)
    (fun _ _ _ hf => OrdinaryDeformation.isInvertedBy_functor _ hf) he).elim
      fun i => ⟨i.hom, OrdinaryDeformation.isIso_iff.1 inferInstance⟩

/-- Equivalent deformations are given over rings with the same homotopy groups. -/
theorem nonempty_homotopyGroup_equiv (he : IsInvertibleEdge e) (n : ℕ) :
    Nonempty ((F.obj X).ring.ring.homotopyGroup n ≃ (F.obj Y).ring.ring.homotopyGroup n) :=
  (nonempty_iso_of_localizedNerve (F ⋙ homotopyGroupFunctor G₀ n ⋙ ULiftHom.up.{u, u + 1, u + 1})
    (fun _ _ _ hf => @Functor.map_isIso _ _ _ _ _ _ ULiftHom.up.{u, u + 1, u + 1} _
      (isInvertedBy_homotopyGroupFunctor n _ hf)) he).elim
        fun i => ⟨(ULiftHom.down.mapIso i).toEquiv⟩

end Edges

variable {X Y : AdicDeformation G₀}

/-- On `π₀`, every deformation over a complete ring is an extension of scalars of any universal
deformation. -/
theorem nonempty_hom_of_isUniversalDeformation (h : AdicEInfinityRing.IsUniversalDeformation X)
    (hY : Y.ring.IsComplete) :
    Nonempty ((OrdinaryDeformation.functor G₀).obj X ⟶ (OrdinaryDeformation.functor G₀).obj Y) :=
  h.elim fun _ h => (h.nonempty_edge (Y.toComplete hY)).elim
    (nonempty_hom_of_edge (ObjectProperty.ι _))

/-- Universal deformations are equivalent. -/
theorem exists_isInvertibleEdge_of_isUniversalDeformation
    (h : AdicEInfinityRing.IsUniversalDeformation X)
    (h' : AdicEInfinityRing.IsUniversalDeformation Y) :
    ∃ e : Edge (X.toComplete h.choose) (Y.toComplete h'.choose), IsInvertibleEdge e := by
  have : Quasicategory (completeDeformations G₀) := (isLocalization_toLocalizedNerve _).1
  obtain ⟨e⟩ := h.choose_spec.nonempty_edge (Y.toComplete h'.choose)
  exact ⟨e, (isStronglyInitial_of_isHomInitial h.choose_spec).isInvertibleEdge
    (isStronglyInitial_of_isHomInitial h'.choose_spec) e⟩

end AdicDeformation

end ComplementaryLemmas
