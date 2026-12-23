import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.PointRing
import Canon.Lemmas.InfinityCat.HomotopyIndex

/-!
# The rings of points over semifree algebras

A point of a family over animated algebras whose algebra is that of a semifree algebra has the
homology of degree zero as ring, and an edge over the edge of a map of semifree algebras maps the
rings by the map on this homology.

## Main definitions and results

* `DerivedGeometry.ringIsoOfModel`: the identification of the ring.
* `DerivedGeometry.indexFunctor_map_comp_ringIsoOfModel`: it is natural.
* `DerivedGeometry.map_comp_ringIsoOfModel`: it is natural along classes.
* `DerivedGeometry.bijective_indexFunctor_map_iff`: bijectivity on rings.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace DerivedGeometry

/-- An edge over another has its map of rings, up to the equalities of the ends. -/
theorem indexFunctor_map_comp_eqToHom {C : Type (u + 1)} [Category.{u} C] {B K : SSet.{u + 1}}
    (π : B ⟶ nerve C) (q : K ⟶ B) {a b : K _⦋0⦌} {s t : B _⦋0⦌} (hs : q.app _ a = s)
    (ht : q.app _ b = t) (e : Edge a b) (d : Edge s t) (he : q.app _ e.edge = d.edge) :
    (indexFunctor (q ≫ π)).map (HomotopyCategory.homMk e.toTruncated) ≫
        eqToHom (congrArg (fun v => nerveEquiv (π.app _ v)) ht) =
      eqToHom (congrArg (fun v => nerveEquiv (π.app _ v)) hs) ≫ arrowBelow π d := by
  subst hs ht
  obtain rfl : d = e.map q := Edge.ext he.symm
  exact (Category.comp_id _).trans ((indexFunctor_map _ e).trans (Category.id_comp _).symm)

/-- An arrow whose image is that of an edge is the arrow below it, up to the equalities of the
ends. -/
theorem comp_eqToHom_of_mk₁_eq {C : Type (u + 1)} [Category.{u} C] {B : SSet.{u + 1}}
    (π : B ⟶ nerve C) {X Y : C} {s t : B _⦋0⦌} (f : X ⟶ Y) (d : Edge s t)
    (hX : X = nerveEquiv (π.app _ s)) (hY : Y = nerveEquiv (π.app _ t))
    (hf : ComposableArrows.mk₁ f = π.app _ d.edge) :
    f ≫ eqToHom hY = eqToHom hX ≫ arrowBelow π d := by
  subst hX hY
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
  exact (Arrow.mk_inj _ _).mp
    (ComposableArrows.arrowEquiv.symm.injective (hf.trans (mk₁_arrowBelow π d).symm))

/-- An edge with the map of rings of a map through identifications of the rings of its ends. -/
theorem arrowBelow_square_of_edgeMap {k : Type u} [CommRing k] {B : SSet.{u + 1}}
    (π : B ⟶ nerve (CommAlgCat.{u} k)) {s t : B _⦋0⦌} (d : Edge s t) {A' B' : Type u}
    [CommRing A'] [CommRing B'] [Algebra k A'] [Algebra k B'] (E : A' ≃ₐ[k] pointRing π (𝟙 B) s)
    (E' : B' ≃ₐ[k] pointRing π (𝟙 B) t) (φ : A' →ₐ[k] B')
    (h : ∀ r, (edgeMap π d).hom (E r) = E' (φ r)) :
    arrowBelow π d ≫ (CommAlgCat.isoMk E'.symm).hom =
      (CommAlgCat.isoMk E.symm).hom ≫ CommAlgCat.ofHom φ :=
  CommAlgCat.hom_ext (AlgHom.ext fun x => by
    obtain ⟨r, rfl⟩ := E.surjective x
    exact ((congrArg E'.symm (h r)).trans (E'.symm_apply_apply _)).trans
      (congrArg φ (E.symm_apply_apply r).symm))

/-- A commutative square with isomorphisms to algebras commutes on elements. -/
theorem algEquivOfIso_apply_of_comp {k : Type u} [CommRing k] {X Y : CommAlgCat.{u} k}
    {P Q : Type u} [CommRing P] [Algebra k P] [CommRing Q] [Algebra k Q] {g : X ⟶ Y}
    {α : X ≅ CommAlgCat.of k P} {β : Y ≅ CommAlgCat.of k Q} {m : P →ₐ[k] Q}
    (h : g ≫ β.hom = α.hom ≫ CommAlgCat.ofHom m) (x : X) :
    CommAlgCat.algEquivOfIso β (g.hom x) = m (CommAlgCat.algEquivOfIso α x) :=
  ConcreteCategory.congr_hom h x

/-- The two horizontal maps of a commutative square with isomorphisms are bijective together. -/
theorem bijective_iff_of_comp {k : Type u} [CommRing k] {X Y : CommAlgCat.{u} k} {P Q : Type u}
    [CommRing P] [Algebra k P] [CommRing Q] [Algebra k Q] {g : X ⟶ Y} (α : X ≅ CommAlgCat.of k P)
    (β : Y ≅ CommAlgCat.of k Q) {m : P →ₐ[k] Q}
    (h : g ≫ β.hom = α.hom ≫ CommAlgCat.ofHom m) :
    Function.Bijective g.hom ↔ Function.Bijective m := by
  let a := CommAlgCat.algEquivOfIso α
  let b := CommAlgCat.algEquivOfIso β
  have h' : ⇑m = b ∘ g.hom ∘ a.symm := funext fun y =>
    ((congrArg m (a.apply_symm_apply y)).symm).trans (algEquivOfIso_apply_of_comp h _).symm
  rw [h', Function.Bijective.of_comp_iff' b.bijective,
    Function.Bijective.of_comp_iff _ a.symm.bijective]

variable {k : Type u} [CommRing k] [Algebra ℚ k] {K : SSet.{u + 1}}
  (q : K ⟶ animatedAlgebras k) {a b : K _⦋0⦌} {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}

variable (R) in
/-- The ring of the point of a semifree algebra. -/
abbrev modelRingIso :
    nerveEquiv ((animatedAlgebras.piZero k).app _ ((toAnimated k).app _ (algebraVertex R))) ≅
      CommAlgCat.of k R.1.zeroHomology :=
  CommAlgCat.isoMk (zeroHomologyPointRing R).symm

theorem arrowBelow_comp_modelRingIso (φ : R.1 ⟶ S.1) :
    arrowBelow (animatedAlgebras.piZero k) ((algebraEdge φ).map (toAnimated k)) ≫
        (modelRingIso S).hom =
      (modelRingIso R).hom ≫ CommAlgCat.ofHom (CommDGAlgCat.zeroHomologyMap φ) :=
  arrowBelow_square_of_edgeMap (animatedAlgebras.piZero k) _ (zeroHomologyPointRing R)
    (zeroHomologyPointRing S) _ (edgeMap_zeroHomologyPointRing φ)

/-- The ring of a point over the algebra of a semifree algebra. -/
def ringIsoOfModel (ha : q.app _ a = (toAnimated k).app _ (algebraVertex R)) :
    (indexFunctor (q ≫ animatedAlgebras.piZero k)).obj (HomotopyCategory.mk a) ≅
      CommAlgCat.of k R.1.zeroHomology :=
  eqToIso (congrArg (fun v => nerveEquiv ((animatedAlgebras.piZero k).app _ v)) ha) ≪≫
    modelRingIso R

/-- The identification is natural along an edge over the edge of a map. -/
theorem indexFunctor_map_comp_ringIsoOfModel
    (ha : q.app _ a = (toAnimated k).app _ (algebraVertex R))
    (hb : q.app _ b = (toAnimated k).app _ (algebraVertex S)) (e : Edge a b) (φ : R.1 ⟶ S.1)
    (he : q.app _ e.edge = (toAnimated k).app _ (algebraEdge φ).edge) :
    (indexFunctor (q ≫ animatedAlgebras.piZero k)).map (HomotopyCategory.homMk e.toTruncated) ≫
        (ringIsoOfModel q hb).hom =
      (ringIsoOfModel q ha).hom ≫ CommAlgCat.ofHom (CommDGAlgCat.zeroHomologyMap φ) :=
  ((CommSq.mk (indexFunctor_map_comp_eqToHom (animatedAlgebras.piZero k) q ha hb e
    ((algebraEdge φ).map (toAnimated k)) he)).vert_comp
      (CommSq.mk (arrowBelow_comp_modelRingIso φ))).w

/-- The identification is natural along a class with the image of the edge of a map. -/
theorem map_comp_ringIsoOfModel
    (ha : q.app _ a = (toAnimated k).app _ (algebraVertex R))
    (hb : q.app _ b = (toAnimated k).app _ (algebraVertex S))
    (g : (indexFunctor (q ≫ animatedAlgebras.piZero k)).obj (HomotopyCategory.mk a) ⟶
      (indexFunctor (q ≫ animatedAlgebras.piZero k)).obj (HomotopyCategory.mk b))
    (φ : R.1 ⟶ S.1)
    (hg : ComposableArrows.mk₁ g =
      (animatedAlgebras.piZero k).app _ ((algebraEdge φ).map (toAnimated k)).edge) :
    g ≫ (ringIsoOfModel q hb).hom =
      (ringIsoOfModel q ha).hom ≫ CommAlgCat.ofHom (CommDGAlgCat.zeroHomologyMap φ) :=
  ((CommSq.mk (comp_eqToHom_of_mk₁_eq (animatedAlgebras.piZero k) g
    ((algebraEdge φ).map (toAnimated k))
      (congrArg (fun v => nerveEquiv ((animatedAlgebras.piZero k).app _ v)) ha)
      (congrArg (fun v => nerveEquiv ((animatedAlgebras.piZero k).app _ v)) hb) hg)).vert_comp
        (CommSq.mk (arrowBelow_comp_modelRingIso φ))).w

/-- **An edge over the edge of a map is bijective on rings exactly when the map is so on homology
in degree zero.** -/
theorem bijective_indexFunctor_map_iff (e : Edge a b) (φ : R.1 ⟶ S.1)
    (ha : q.app _ a = (toAnimated k).app _ (algebraVertex R))
    (hb : q.app _ b = (toAnimated k).app _ (algebraVertex S))
    (he : q.app _ e.edge = (toAnimated k).app _ (algebraEdge φ).edge) :
    Function.Bijective ((indexFunctor (q ≫ animatedAlgebras.piZero k)).map
        (HomotopyCategory.homMk e.toTruncated)).hom ↔
      Function.Bijective (CommDGAlgCat.zeroHomologyMap φ) :=
  bijective_iff_of_comp (ringIsoOfModel q ha) (ringIsoOfModel q hb)
    (indexFunctor_map_comp_ringIsoOfModel q ha hb e φ he)

end DerivedGeometry
