import Canon.AlgebraicGeometry.Spectral.PDivisibleGroup.ExtensionOfScalars
import Canon.AlgebraicTopology.Quasicategory.Colimit
import Canon.Lemmas.ComplementaryLemmas.Spectral.FamilyPointsMap
import Canon.Lemmas.ComplementaryLemmas.Spectral.TaggingValues
import Canon.Lemmas.ComplementaryLemmas.Spectral.TorsionAlgebra
import Canon.Lemmas.Quasicategory.SliceUnderApex

/-!
# Universal deformations of p-divisible groups

A deformation of a p-divisible group `G₀` consists of an adic `E∞`-ring `A`, a p-divisible group
over `A` and a class of `G₀`-taggings. A map to a deformation over `A'` is a map `A → A'` together
with an identification of the second deformation with the extension of scalars of the first. A
deformation over a complete adic `E∞`-ring is universal if it is initial among these.

## Main definitions

* `ComplementaryLemmas.AdicDeformation G₀`: the category of deformations of `G₀` over adic `E∞`-rings.
* `ComplementaryLemmas.completeDeformations G₀`: the infinity-category of those over complete ones.
* `AdicEInfinityRing.IsUniversalDeformation`: universal deformations.
* `AdicEInfinityRing.spectralDeformationRing`: the spectral deformation ring.
-/

universe u

open CategoryTheory EInfinityRingSpace InfinityCat Opposite Simplicial SSet

noncomputable section

namespace ComplementaryLemmas

variable {P : Operad.EInfinityPair.{u}} {p : ℕ} [Fact p.Prime] {R₀ : Type u} [CommRing R₀]

/-- A deformation of `G₀` over an adic `E∞`-ring `A`, which is part of the data: a p-divisible group
over `A` with a class of `G₀`-taggings. -/
structure AdicDeformation (G₀ : PDivisibleGroupCat (discretePi0 P R₀) p) where
  /-- The adic `E∞`-ring `A`. -/
  ring : AdicEInfinityRing P
  /-- The p-divisible group over `A` with its class of taggings. -/
  group : TaggedObject ring ((ObjectProperty.ι (IsPDivisibleGroup ring.pi0 p)).op ⋙
    familyPoints ring.pi0 p) (torsionPresheaf p G₀.obj)

namespace AdicDeformation

variable {G₀ : PDivisibleGroupCat (discretePi0 P R₀) p}

/-- The algebras `F(M)` of functions on the torsion of the p-divisible group. -/
abbrev algebras (X : AdicDeformation G₀) :
    AddCommGrpCat.FinitePrimaryGroup.{u} ⟨p, Fact.out⟩ ⥤ Under X.ring.ring :=
  X.group.1.unop.obj

/-- A map from a deformation over `A` to one over `A'`: a map `A → A'` and maps `F(M) → F'(M)` of
`A`-algebras that identify the second deformation with the extension of scalars of the first.
See more: Lurie, Elliptic Cohomology II: Orientations, Remark 3.1.5 (Functoriality).
Catalogue: ht-con-functoriality-of-def-g-0-in-the-adic-e-ring. -/
structure Hom (X Y : AdicDeformation G₀) where
  /-- The map `A → A'`. -/
  ring : X.ring.Hom Y.ring
  /-- The maps `F(M) → F'(M)`. -/
  algebras : X.algebras ⟶ Y.algebras ⋙ Under.map ring.1
  /-- `π₀F'(M)` is `π₀F(M)` with scalars extended to `π₀A'`. -/
  isIso : IsIso (familyPointsMap ring.1 X.ring.pi0 Y.ring.pi0 algebras)
  /-- The taggings correspond. -/
  carriesTaggings : CarriesTaggings (Spectral.pi0Hom ring.1 X.ring.pi0 Y.ring.pi0)
    (familyPointsMap ring.1 X.ring.pi0 Y.ring.pi0 algebras) X.group.2 Y.group.2

theorem Hom.ext {X Y : AdicDeformation G₀} {f g : Hom X Y} (h : f.ring = g.ring)
    (h' : ∀ M, (f.algebras.app M).right = (g.algebras.app M).right) : f = g := by
  obtain ⟨f, φ, _, _⟩ := f
  obtain ⟨g, ψ, _, _⟩ := g
  obtain rfl : f = g := h
  congr
  ext M : 3
  exact h' M

instance : Category (AdicDeformation G₀) where
  Hom := Hom
  id X :=
    { ring := .id X.ring
      algebras := 𝟙 X.algebras
      isIso := isIso_familyPointsMap_id
      carriesTaggings := TaggingValue.carriesTaggings_id Spectral.pi0Hom_id
        (fun Y => ⟨_, restrictPi0HomId_apply Y, familyPointsMap_id_app Y⟩) _ }
  comp f g :=
    { ring := .comp g.ring f.ring
      algebras := f.algebras ≫ Functor.whiskerRight g.algebras (Under.map f.ring.1)
      isIso := isIso_familyPointsMap_comp _ _ _ _ f.isIso g.isIso
      carriesTaggings := TaggingValue.carriesTaggings_comp (Spectral.pi0Hom_comp f.ring.1 g.ring.1)
        (fun Y => ⟨_, fun _ => rfl, familyPointsMap_comp_app _ _ f.algebras g.algebras Y⟩)
        f.carriesTaggings g.carriesTaggings }
  id_comp _ := Hom.ext rfl fun _ => rfl
  comp_id _ := Hom.ext rfl fun _ => rfl
  assoc _ _ _ := Hom.ext rfl fun _ => rfl

/-- A map of deformations is an equivalence if the map `A → A'` is an equivalence of adic
`E∞`-rings: a weak homotopy equivalence that identifies the topologies of `π₀A` and `π₀A'`. The maps
of torsion algebras are then weak homotopy equivalences too, because these algebras are flat. -/
def equivalences : MorphismProperty (AdicDeformation G₀) := fun X Y f =>
  Hom.IsEquivalence f.ring.1 ∧ IsHomeomorph (Spectral.pi0Hom f.ring.1 X.ring.pi0 Y.ring.pi0)

/-- The group `G₀` as a deformation of itself over the discrete ring `R₀`, with its tautological
tagging. The torsion algebras over the ring space `R₀` are chosen; they are unique up to
equivalence. -/
def tautological (G₀ : PDivisibleGroupCat (discretePi0 P R₀) p) : AdicDeformation G₀ :=
  let h := exists_isPDivisibleGroup R₀ G₀
  let t := AdicEInfinityRing.Tagging.tautological (P := P) R₀ (torsionPresheaf p G₀.obj)
  { ring := .ofCommRing R₀
    group := ⟨op ⟨h.choose, h.choose_spec.1⟩, Quot.mk _
      { I := t.I
        isIdealOfDefinition := t.isIdealOfDefinition
        μ := t.μ
        α := t.α ≪≫ Functor.isoWhiskerLeft _ h.choose_spec.2.some }⟩ }

end AdicDeformation

/-- The infinity-category of deformations of `G₀` over complete adic `E∞`-rings. -/
def completeDeformations (G₀ : PDivisibleGroupCat (discretePi0 P R₀) p) : SSet.{u + 1} :=
  localizedNerve (AdicDeformation.equivalences.inverseImage
    (ObjectProperty.ι fun X : AdicDeformation G₀ => X.ring.IsComplete))

/-- A deformation over a complete adic `E∞`-ring as a point of this infinity-category. -/
def AdicDeformation.toComplete {G₀ : PDivisibleGroupCat (discretePi0 P R₀) p}
    (X : AdicDeformation G₀) (h : X.ring.IsComplete) : (completeDeformations G₀) _⦋0⦌ :=
  (toLocalizedNerve _).app _ (nerveEquiv.symm ⟨X, h⟩)

end ComplementaryLemmas

namespace AdicEInfinityRing

open ComplementaryLemmas

variable {P : Operad.EInfinityPair.{u}} (p : ℕ) [Fact p.Prime] {R₀ : Type u} [CommRing R₀]

variable {p} in
/-- A deformation `(R, G)` of `G₀` is *universal* if `R` is complete and the space of maps from
`(R, G)` to every deformation `(A, H)` over a complete adic `E∞`-ring `A` is contractible. This
space is the fibre over `H` of the map `Map(R, A) → Def_{G₀}(A)` that extends scalars, so this map
is an equivalence for every `A`.
See more: Lurie, Elliptic Cohomology II: Orientations, Definition 3.1.11 (Universal Deformations).
Catalogue: ht-def-universal-deformation-ring. -/
def IsUniversalDeformation {G₀ : PDivisibleGroupCat (discretePi0 P R₀) p} (X : AdicDeformation G₀) :
    Prop :=
  ∃ h : X.ring.IsComplete, IsHomInitial (completeDeformations G₀) (X.toComplete h)

/-- A universal deformation of `G₀` over a complete adic `E∞`-ring.
See more: Lurie, Elliptic Cohomology II: Orientations, Definition 3.1.11 (Universal Deformations).
Catalogue: ht-def-universal-deformation-ring. -/
structure UniversalDeformation (G₀ : PDivisibleGroupCat (discretePi0 P R₀) p) extends
    AdicDeformation G₀ where
  isUniversal : IsUniversalDeformation toAdicDeformation

variable {p} {G₀ : PDivisibleGroupCat (discretePi0 P R₀) p}

/-- The canonical map `ρ : R^un_{G₀} → R₀`, with the identification of `G₀` with the extension of
scalars of the universal deformation: a map to `G₀` as a deformation of itself over the discrete
ring `R₀`. It is unique up to a contractible choice. The discrete ring `R₀` is complete; this is a
hypothesis here.
See more: Lurie, Elliptic Cohomology II: Orientations, Remark 3.1.12.
Catalogue: ht-con-the-canonical-map-r-un-g-0-r-0. -/
def UniversalDeformation.canonicalMap (U : UniversalDeformation p G₀)
    (hR₀ : (ofCommRing (P := P) R₀).IsComplete) :
    Edge (U.toComplete U.isUniversal.choose) ((AdicDeformation.tautological G₀).toComplete hR₀) :=
  (U.isUniversal.choose_spec.nonempty_edge _).some

/-- A universal deformation of a group `G₀` that has one. It is unique up to equivalence.
See more: Lurie, Elliptic Cohomology II: Orientations, p. 129, unnumbered
(naming paragraph following Theorem 3.0.11).
Catalogue: ht-def-spectral-deformation-ring. -/
def universalDeformation (h : Nonempty (UniversalDeformation p G₀)) : AdicDeformation G₀ :=
  h.some.toAdicDeformation

/-- The *spectral deformation ring* `R^un_{G₀}` of a group `G₀` that has a universal deformation:
the `E∞`-ring over which this deformation is given.
See more: Lurie, Elliptic Cohomology II: Orientations, p. 129, unnumbered
(naming paragraph following Theorem 3.0.11).
Catalogue: ht-def-spectral-deformation-ring. -/
def spectralDeformationRing (h : Nonempty (UniversalDeformation p G₀)) : AdicEInfinityRing P :=
  (universalDeformation h).ring

end AdicEInfinityRing

end
