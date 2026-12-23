import Canon.Lemmas.DerivedGeometry.SmoothDescent.HeartFamilyMap
import Canon.Lemmas.DerivedGeometry.SmoothDescent.HeartTupleExistence
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.LevelScalars

/-!
# The rings along a diagram of initial tuples

A diagram on labelled tuples whose values are the images of initial tuples, and whose edges are
images of edges to their restrictions, has the rings of these universal tuples as values.  Read
through semifree algebras these are the homology in degree zero.

## Main definitions and results

* `DerivedGeometry.TuplePoints.ringsIso`: the rings of the values.
* `DerivedGeometry.DiagramRings.ofValues`: homology rings from rings of values.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- A square of algebras followed by equivalences to homology. -/
theorem comp_isoMk_of_map {R S R' S' : CommAlgCat.{u} k} {A B : Type u} [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] {f : R ⟶ S} {f' : R' ⟶ S'} {h : R ≅ R'} {h' : S ≅ S'}
    (hsq : f ≫ h'.hom = h.hom ≫ f') {e : R' ≃ₐ[k] A} {e' : S' ≃ₐ[k] B} {φ : A →ₐ[k] B}
    (hmap : ∀ x, e' (f'.hom x) = φ (e x)) :
    f ≫ (h' ≪≫ (CommAlgCat.isoMk e' : S' ≅ CommAlgCat.of k B)).hom =
      (h ≪≫ (CommAlgCat.isoMk e : R' ≅ CommAlgCat.of k A)).hom ≫ CommAlgCat.ofHom φ :=
  CommAlgCat.hom_ext (AlgHom.ext fun x =>
    (congrArg e' (ConcreteCategory.congr_hom hsq x)).trans (hmap _))

/-- A map that is an equality of algebras keeps the elements. -/
theorem hom_apply_heq_of_eq_eqToHom {R S : CommAlgCat.{u} k} {f : R ⟶ S} (h : R = S)
    (hf : f = eqToHom h) (x : R) : f.hom x ≍ x := by
  subst h hf
  rfl

/-- A commuting square from a heterogeneous equality. -/
theorem comp_eqToHom_eq_of_heq {C : Type (u + 1)} [Category.{u} C] {a b a' b' : C} {f : a ⟶ b}
    {g : a' ⟶ b'} (ha : a = a') (hb : b = b') (h : f ≍ g) :
    f ≫ eqToHom hb = eqToHom ha ≫ g := by
  subst ha hb
  simpa using eq_of_heq h

/-- An identification with the rings of the values identifies the homology in degree zero. -/
noncomputable def DiagramRings.ofValues [Algebra ℚ k] {I : Type (u + 1)} [SmallCategory I]
    {g : nerve I ⟶ DGAlgebra k} {r : I ⥤ CommAlgCat.{u} k}
    (η : r ≅ nerveValues (g ≫ toAnimated k ≫ animatedAlgebras.piZero k)) :
    DiagramRings g r where
  iso a := η.app a ≪≫ CommAlgCat.isoMk (Prestack.valuesEquiv g a)
  natural {_ _} θ φ hφ :=
    comp_isoMk_of_map (η.hom.naturality θ) (Prestack.valuesEquiv_map g θ φ hφ)

/-- An equality followed by an equivalence, inverted, is the inverse equivalence. -/
theorem trans_isoMk_inv_heq {R S : CommAlgCat.{u} k} {A : Type u} [CommRing A] [Algebra k A]
    (h : R ≅ S) (e : R = S) (he : h = eqToIso e) (E : S ≃ₐ[k] A) (x : A) :
    (h ≪≫ (CommAlgCat.isoMk E : S ≅ CommAlgCat.of k A)).inv.hom x ≍ E.symm x := by
  subst e he
  rfl

/-- An equality of algebras before an equivalence keeps its inverse. -/
theorem eqToIso_trans_symm_heq {R S : CommAlgCat.{u} k} {A : Type u} [CommRing A] [Algebra k A]
    (h : R = S) (E : S ≃ₐ[k] A) (x : A) :
    ((CommAlgCat.algEquivOfIso (eqToIso h)).trans E).symm x ≍ E.symm x := by
  subst h
  rfl

/-- The inverse identification of the values is that of the components. -/
theorem valuesEquiv_symm_heq [Algebra ℚ k] {I : Type (u + 1)} [SmallCategory I]
    (g : nerve I ⟶ DGAlgebra k) (a : I)
    (x : (algebraOf (g.app (op ⦋0⦌) (nerveEquiv.symm a))).1.zeroHomology) :
    (Prestack.valuesEquiv g a).symm x ≍
      (Prestack.componentsEquiv (g.app (op ⦋0⦌) (nerveEquiv.symm a))).symm x :=
  eqToIso_trans_symm_heq _ _ x

/-- An isomorphism to algebras with the inverse of an equivalence is that equivalence. -/
theorem hom_apply_eq_of_inv_heq {R T : CommAlgCat.{u} k} {A : Type u} [CommRing A] [Algebra k A]
    (f : R ≅ CommAlgCat.of k A) (E : T ≃ₐ[k] A) (h : ∀ z : A, f.inv.hom z ≍ E.symm z) {x : R}
    {y : T} (hxy : x ≍ y) : f.hom.hom x = E y := by
  obtain rfl : f.inv.hom (E y) = x :=
    eq_of_heq (((h _).trans (heq_of_eq (E.symm_apply_apply y))).trans hxy.symm)
  exact ConcreteCategory.congr_hom f.inv_hom_id (E y)

/-- Where the rings are those of the values by equalities, the identification of homology is that
of the components. -/
theorem DiagramRings.ofValues_inv_heq [Algebra ℚ k] {I : Type (u + 1)} [SmallCategory I]
    {g : nerve I ⟶ DGAlgebra k} {r : I ⥤ CommAlgCat.{u} k}
    {G : I ⥤ CommAlgCat.{u} k} (η : r ≅ G)
    (hG : G = nerveValues (g ≫ toAnimated k ≫ animatedAlgebras.piZero k)) (a : I)
    (e : r.obj a = G.obj a) (he : η.app a = eqToIso e)
    (x : (algebraOf (g.app (op ⦋0⦌) (nerveEquiv.symm a))).1.zeroHomology) :
    ((DiagramRings.ofValues (η ≪≫ eqToIso hG)).iso a).inv.hom x ≍
      (Prestack.componentsEquiv (g.app (op ⦋0⦌) (nerveEquiv.symm a))).symm x := by
  subst hG
  have he' : (η ≪≫ eqToIso rfl).app a = eqToIso e := by
    rw [eqToIso_refl, Iso.trans_refl]
    exact he
  have h := trans_isoMk_inv_heq ((η ≪≫ eqToIso rfl).app a) e he' (Prestack.valuesEquiv g a) x
  exact h.trans (valuesEquiv_symm_heq g a x)

namespace TuplePoints

variable {B Y : SSet.{u + 1}} [Quasicategory Y] {ι : Type (u + 1)} {u : ι → Y _⦋0⦌}
  (π : B ⟶ nerve (CommAlgCat.{u} k)) (q : Y ⟶ B)
  (hL : ∀ a : LabelledTuple.{u} ι, leftFibrations (partImage u a))
  (x : ∀ a : LabelledTuple.{u} ι, (part u a) _⦋0⦌) (hx : ∀ a, IsStronglyInitial (x a))

/-- The map of rings of an arrow is that of any edge to the restricted tuple. -/
theorem rings_map_heq {a b : LabelledTuple.{u} ι} (θ : a ⟶ b)
    (e : SSet.Edge (x a) ((partComap θ).app _ (x b))) :
    (ofInitial π q hL x hx).rings.map θ ≍ pointMap π q (e.map (partImage u a)) :=
  ringMapOf_heq π q hL x hx a _
    ((tupleVertex_tupleComap θ _).trans (congrArg ((partComap θ).app _) (tupleVertex_legsOf b (x b))))
    e

/-- **The rings of a diagram of initial tuples**, identified by equalities of points. -/
noncomputable def ringsIso (d : nerve (LabelledTuple.{u} ι) ⟶ Y)
    (hd : ∀ a, d.app (op ⦋0⦌) (nerveEquiv.symm a) = (partImage u a).app _ (x a))
    (hθ : ∀ {a b : LabelledTuple.{u} ι} (θ : a ⟶ b),
      ∃ e : SSet.Edge (x a) ((partComap θ).app _ (x b)),
        (partImage u a).app _ e.edge = d.app (op ⦋1⦌) (nerve.edgeMk θ).edge) :
    (ofInitial π q hL x hx).rings ≅ nerveValues (d ≫ q ≫ π) :=
  NatIso.ofComponents (fun a => eqToIso (congrArg (pointRing π q) (hd a).symm)) fun {a b} θ => by
    obtain ⟨e, he⟩ := hθ θ
    exact comp_eqToHom_eq_of_heq (congrArg (pointRing π q) (hd a).symm)
      (congrArg (pointRing π q) (hd b).symm) ((rings_map_heq π q hL x hx θ e).trans
        (pointMap_heq_of_edge_eq π q (e.map (partImage u a)) ((nerve.edgeMk θ).map d) he))

end TuplePoints

end DerivedGeometry
