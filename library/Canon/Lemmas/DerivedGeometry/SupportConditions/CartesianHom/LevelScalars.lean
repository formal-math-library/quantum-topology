/-
The rings of a diagram of dg algebras with the levels of a smooth point as components.
-/
import Canon.DerivedGeometry.DG.AlgebraOf
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.Lifting
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.LevelNerve
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.SmoothLevels
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.PointRing

/-!
# The rings of the levels

If a diagram of dg algebras on nonempty finite sets and injective maps has the levels as
components, its homology in degree zero is the level nerve, naturally in the injections.

## Main definitions and results

* `DerivedGeometry.Prestack.componentsEquiv`: components are homology in degree zero, naturally
  (`componentsEquiv_map`).
* `DerivedGeometry.Prestack.valuesEquiv`: the same along a diagram.
* `DerivedGeometry.Prestack.exists_levelScalars`: the rings of the levels.
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits
open InfinityCat (nerveValues)
open InfinityCat.NerveEdge

noncomputable section

namespace DerivedGeometry.Prestack

open tuplePower (Index InjectiveIndex injectiveMaps pointIndex pointIndexHom)

variable {k : Type u} [CommRing k]

/-- Equal vertices have one ring. -/
private theorem obj_eq_pointRing {k : Type u} [CommRing k] {B : SSet.{u + 1}}
    (π : B ⟶ nerve (CommAlgCat.{u} k)) {s s' : B _⦋0⦌} (h : s = s') :
    obj (π.app _ s) = pointRing π (𝟙 B) s' := by
  subst h
  rfl

/-- Edges with one simplex have one map of rings, up to the equalities of their ends. -/
private theorem hom_comp_eqToHom_edgeMap {k : Type u} [CommRing k] {B : SSet.{u + 1}}
    (π : B ⟶ nerve (CommAlgCat.{u} k)) {s t s' t' : B _⦋0⦌} (e : Edge s t) (e' : Edge s' t')
    (hs : s = s') (ht : t = t') (h : e'.edge = e.edge) :
    hom (e.map π) ≫ eqToHom (obj_eq_pointRing π ht) =
      eqToHom (obj_eq_pointRing π hs) ≫ edgeMap π e' := by
  subst hs ht
  obtain rfl : e' = e := Edge.ext h
  exact (Category.comp_id _).trans (Category.id_comp _).symm

section Components

variable [Algebra ℚ k]

/-- Conjugate squares of algebras. -/
private theorem symm_map_of_square {k : Type u} [CommRing k] {A A' B B' : CommAlgCat.{u} k}
    {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S] {f : A ⟶ B} {g : A' ⟶ B'}
    (p : A ≅ A') (q : B ≅ B') (E : R ≃ₐ[k] A') (E' : S ≃ₐ[k] B') (φ : R →ₐ[k] S)
    (h : f ≫ q.hom = p.hom ≫ g) (hg : ∀ r, g.hom (E r) = E' (φ r)) (x : A) :
    ((CommAlgCat.algEquivOfIso q).trans E'.symm) (f.hom x) =
      φ (((CommAlgCat.algEquivOfIso p).trans E.symm) x) := by
  refine E'.injective ((E'.apply_symm_apply _).trans ?_)
  refine (ConcreteCategory.congr_hom h x).trans ?_
  refine Eq.trans ?_ (hg _)
  exact congrArg g.hom (E.apply_symm_apply _).symm

/-- The components of the animated algebra of an object of dg algebras are its homology in degree
zero. -/
def componentsEquiv (v : (DGAlgebra k) _⦋0⦌) :
    (obj ((animatedAlgebras.piZero k).app _ ((toAnimated k).app _ v)) : CommAlgCat.{u} k) ≃ₐ[k]
      (algebraOf v).1.zeroHomology :=
  (CommAlgCat.algEquivOfIso (eqToIso (obj_eq_pointRing (animatedAlgebras.piZero k)
    (congrArg ((toAnimated k).app _) (algebraVertex_algebraOf v).symm)))).trans
      (zeroHomologyPointRing (algebraOf v)).symm

/-- The identification is natural along the edge of a map of algebras. -/
theorem componentsEquiv_map {v w : (DGAlgebra k) _⦋0⦌} (e : Edge v w)
    (ψ : (algebraOf v).1 ⟶ (algebraOf w).1) (hψ : (algebraEdge ψ).edge = e.edge)
    (x : (obj ((animatedAlgebras.piZero k).app _ ((toAnimated k).app _ v)) : CommAlgCat.{u} k)) :
    componentsEquiv w ((hom ((e.map (toAnimated k)).map (animatedAlgebras.piZero k))).hom x) =
      CommDGAlgCat.zeroHomologyMap ψ (componentsEquiv v x) := by
  refine symm_map_of_square _ _ (zeroHomologyPointRing (algebraOf v))
    (zeroHomologyPointRing (algebraOf w)) (CommDGAlgCat.zeroHomologyMap ψ)
    (g := edgeMap (animatedAlgebras.piZero k) ((algebraEdge ψ).map (toAnimated k))) ?_ ?_ x
  · exact hom_comp_eqToHom_edgeMap (animatedAlgebras.piZero k) (e.map (toAnimated k))
      ((algebraEdge ψ).map (toAnimated k))
      (congrArg ((toAnimated k).app _) (algebraVertex_algebraOf v).symm)
      (congrArg ((toAnimated k).app _) (algebraVertex_algebraOf w).symm)
      (congrArg ((toAnimated k).app _) hψ)
  · exact edgeMap_zeroHomologyPointRing ψ

end Components

/-- The level nerve at a nonempty set is a functor on injections with the levels as values. -/
def levelValueIso {V : Index ⥤ CommAlgCat.{u} k} {G : InjectiveIndex.{u} ⥤ CommAlgCat.{u} k}
    (ρ : wideSubcategoryInclusion injectiveMaps.{u} ⋙ AsSmall.down ⋙ V ≅ G) (S : FintypeCat.{0})
    [h : Nonempty S] : (SupportConditions.levelNerve V).obj S ≅
      (forget₂ (CommAlgCat.{u} k) CommRingCat.{u}).obj (G.obj (pointIndex S)) :=
  SupportConditions.levelNerveIso V ⟨S, h⟩ ≪≫
    (forget₂ (CommAlgCat.{u} k) CommRingCat.{u}).mapIso (ρ.app (pointIndex S))

/-- The identification is natural in injections. -/
theorem levelValueIso_naturality {V : Index ⥤ CommAlgCat.{u} k}
    {G : InjectiveIndex.{u} ⥤ CommAlgCat.{u} k}
    (ρ : wideSubcategoryInclusion injectiveMaps.{u} ⋙ AsSmall.down ⋙ V ≅ G) {S T : FintypeCat.{0}}
    [hS : Nonempty S] [hT : Nonempty T] (φ : S ⟶ T) (hφ : Function.Injective φ) :
    (SupportConditions.levelNerve V).map φ ≫ (levelValueIso ρ T).hom =
      (levelValueIso ρ S).hom ≫
        (forget₂ (CommAlgCat.{u} k) CommRingCat.{u}).map (G.map (pointIndexHom φ hφ)) := by
  rw [show (SupportConditions.levelNerve V).map φ = _ from SupportConditions.levelNerve_map V
    (ObjectProperty.homMk φ : (⟨S, hS⟩ : Index) ⟶ ⟨T, hT⟩)]
  simp only [levelValueIso, Iso.trans_hom, Category.assoc, Iso.inv_hom_id_assoc]
  exact congrArg (fun g => _ ≫ (forget₂ (CommAlgCat.{u} k) CommRingCat.{u}).map g)
    (ρ.hom.naturality (pointIndexHom φ hφ))

/-- Values along a composite are the values at the successive images. -/
private theorem nerveValues_obj_comp {C : Type (u + 1)} [Category.{u} C] {D : Type (u + 1)}
    [Category.{u + 1} D] {A B : SSet.{u + 1}} (a : (nerve D : SSet.{u + 1}) ⟶ A) (t : A ⟶ B)
    (π : B ⟶ nerve C) (d : D) :
    (nerveValues (a ≫ t ≫ π)).obj d = obj (π.app _ (t.app _ (a.app _ (nerveEquiv.symm d)))) :=
  rfl

/-- Values along a composite are the maps of the successive images. -/
private theorem nerveValues_map_comp {C : Type (u + 1)} [Category.{u} C] {D : Type (u + 1)}
    [Category.{u + 1} D] {A B : SSet.{u + 1}} (a : (nerve D : SSet.{u + 1}) ⟶ A) (t : A ⟶ B)
    (π : B ⟶ nerve C) {d d' : D} (l : d ⟶ d') :
    (nerveValues (a ≫ t ≫ π)).map l ≫ eqToHom (nerveValues_obj_comp a t π d') =
      eqToHom (nerveValues_obj_comp a t π d) ≫
        hom ((((nerve.edgeMk l).map a).map t).map π) :=
  (Category.comp_id _).trans (Category.id_comp _).symm

/-- Squares of rings over squares of algebras. -/
private theorem equiv_map_of_square {k : Type u} [CommRing k] {A B : CommRingCat.{u}}
    {A' B' : CommAlgCat.{u} k} {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    {f : A ⟶ B} {g : A' ⟶ B'}
    (p : A ≅ (forget₂ (CommAlgCat.{u} k) CommRingCat.{u}).obj A')
    (q : B ≅ (forget₂ (CommAlgCat.{u} k) CommRingCat.{u}).obj B') (E : A' ≃ₐ[k] R)
    (E' : B' ≃ₐ[k] S) (φ : R →ₐ[k] S)
    (h : f ≫ q.hom = p.hom ≫ (forget₂ (CommAlgCat.{u} k) CommRingCat.{u}).map g)
    (hg : ∀ x, E' (g.hom x) = φ (E x)) (r : A) :
    (q.commRingCatIsoToRingEquiv.trans E'.toRingEquiv) (f r) =
      φ ((p.commRingCatIsoToRingEquiv.trans E.toRingEquiv) r) :=
  (congrArg E' (ConcreteCategory.congr_hom h r)).trans (hg _)

/-- Natural identifications at the successive images identify the values. -/
private theorem valuesEquiv_map_aux {D : Type (u + 1)} [Category.{u + 1} D] {A B : SSet.{u + 1}}
    (a : (nerve D : SSet.{u + 1}) ⟶ A) (t : A ⟶ B) (π : B ⟶ nerve (CommAlgCat.{u} k)) {d d' : D}
    (l : d ⟶ d') {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    (E : (obj (π.app _ (t.app _ (a.app _ (nerveEquiv.symm d)))) : CommAlgCat.{u} k) ≃ₐ[k] R)
    (E' : (obj (π.app _ (t.app _ (a.app _ (nerveEquiv.symm d')))) : CommAlgCat.{u} k) ≃ₐ[k] S)
    (φ : R →ₐ[k] S)
    (hg : ∀ x, E' ((hom ((((nerve.edgeMk l).map a).map t).map π)).hom x) = φ (E x))
    (x : (nerveValues (a ≫ t ≫ π)).obj d) :
    ((CommAlgCat.algEquivOfIso (eqToIso (nerveValues_obj_comp a t π d'))).trans E')
        (((nerveValues (a ≫ t ≫ π)).map l).hom x) =
      φ (((CommAlgCat.algEquivOfIso (eqToIso (nerveValues_obj_comp a t π d))).trans E) x) :=
  (congrArg E' (ConcreteCategory.congr_hom (nerveValues_map_comp a t π l) x)).trans (hg _)

/-- The values of a diagram of dg algebras are its homology in degree zero. -/
def valuesEquiv [Algebra ℚ k] {D : Type (u + 1)} [Category.{u + 1} D]
    (a : (nerve D : SSet.{u + 1}) ⟶ DGAlgebra k) (d : D) :
    (nerveValues (a ≫ toAnimated k ≫ animatedAlgebras.piZero k)).obj d ≃ₐ[k]
      (algebraOf (a.app (op ⦋0⦌) (nerveEquiv.symm d))).1.zeroHomology :=
  (CommAlgCat.algEquivOfIso (eqToIso (nerveValues_obj_comp a (toAnimated k)
    (animatedAlgebras.piZero k) d))).trans (componentsEquiv _)

/-- The identification of the values is natural. -/
theorem valuesEquiv_map [Algebra ℚ k] {D : Type (u + 1)} [Category.{u + 1} D]
    (a : (nerve D : SSet.{u + 1}) ⟶ DGAlgebra k) {d d' : D} (l : d ⟶ d')
    (ψ : (algebraOf (a.app (op ⦋0⦌) (nerveEquiv.symm d))).1 ⟶
      (algebraOf (a.app (op ⦋0⦌) (nerveEquiv.symm d'))).1)
    (hψ : (algebraEdge ψ).edge = a.app _ (nerve.edgeMk l).edge)
    (x : (nerveValues (a ≫ toAnimated k ≫ animatedAlgebras.piZero k)).obj d) :
    valuesEquiv a d' (((nerveValues (a ≫ toAnimated k ≫ animatedAlgebras.piZero k)).map l).hom x) =
      CommDGAlgCat.zeroHomologyMap ψ (valuesEquiv a d x) := by
  unfold valuesEquiv
  have h := valuesEquiv_map_aux a (toAnimated k) (animatedAlgebras.piZero k) l
    (componentsEquiv (a.app (op ⦋0⦌) (nerveEquiv.symm d)))
    (componentsEquiv (a.app (op ⦋0⦌) (nerveEquiv.symm d')))
    (CommDGAlgCat.zeroHomologyMap ψ)
  have h2 := h (componentsEquiv_map ((nerve.edgeMk l).map a) ψ hψ) x
  with_reducible exact h2

/-- **The rings of the levels.**  The homology in degree zero of the algebras of a diagram with the
levels as components is the level nerve, naturally in injections. -/
theorem exists_levelScalars [Algebra ℚ k] (V : Index ⥤ CommAlgCat.{u} k)
    (a : (nerve InjectiveIndex.{u} : SSet.{u + 1}) ⟶ DGAlgebra k)
    (ρ : wideSubcategoryInclusion injectiveMaps.{u} ⋙ AsSmall.down ⋙ V ≅
      nerveValues (a ≫ toAnimated k ≫ animatedAlgebras.piZero k)) :
    ∃ β : ∀ (S : FintypeCat.{0}) [Nonempty S], (SupportConditions.levelNerve V).obj S ≃+*
        (algebraOf (a.app (op ⦋0⦌) (nerveEquiv.symm (pointIndex S)))).1.zeroHomology,
      ∀ {S T : FintypeCat.{0}} [Nonempty S] [Nonempty T] (φ : S ⟶ T) (hφ : Function.Injective φ)
        (ψ : (algebraOf (a.app (op ⦋0⦌) (nerveEquiv.symm (pointIndex S)))).1 ⟶
          (algebraOf (a.app (op ⦋0⦌) (nerveEquiv.symm (pointIndex T)))).1),
        (algebraEdge ψ).edge = a.app _ (nerve.edgeMk (pointIndexHom φ hφ)).edge →
          ∀ r, β T ((SupportConditions.levelNerve V).map φ r) =
            CommDGAlgCat.zeroHomologyMap ψ (β S r) := by
  obtain ⟨ρ⟩ : Nonempty ((wideSubcategoryInclusion injectiveMaps.{u} ⋙ AsSmall.down ⋙ V :
      InjectiveIndex.{u} ⥤ CommAlgCat.{u} k) ≅ nerveValues (D := InjectiveIndex.{u})
        (a ≫ toAnimated k ≫ animatedAlgebras.piZero k)) := ⟨ρ⟩
  refine ⟨fun S _ => (levelValueIso ρ S).commRingCatIsoToRingEquiv.trans
    (valuesEquiv a (pointIndex S)).toRingEquiv, fun {S T} hS hT φ hφ ψ hψ r => ?_⟩
  have hg := valuesEquiv_map a (pointIndexHom φ hφ) ψ hψ
  have h := equiv_map_of_square (levelValueIso ρ S) (levelValueIso ρ T)
    (valuesEquiv a (pointIndex S)) (valuesEquiv a (pointIndex T))
    (CommDGAlgCat.zeroHomologyMap ψ) (levelValueIso_naturality ρ φ hφ)
  with_reducible exact h hg r

end DerivedGeometry.Prestack
