import Canon.Lemmas.DerivedGeometry.AlgebraLocus
import Canon.Lemmas.DerivedGeometry.ClosedSupport.Equations
import Canon.Lemmas.DerivedGeometry.UnderlyingScheme.DiscreteEdges
import Canon.Lemmas.SSet.NerveHomotopyZero

/-!
# The points of an underlying scheme

When a scheme `X₀` underlies a prestack `Z`, each point `v` of `Z` over a discrete algebra gives a
point of `X₀` in the algebra `π₀` of its algebra.  These points are natural in all edges of points,
the maps of algebras between them are exactly those of edges, and every point of `X₀` in an
algebra is one of them up to isomorphism.

## Main definitions and results

* `DerivedGeometry.Prestack.classicalPointFunction`: the function, with `classicalPointFunction_spec`
* `DerivedGeometry.Prestack.exists_classicalPointFunction`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat AlgebraicGeometry

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {Z : Prestack k}
  {X₀ : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
  {e : (classicalPoints Z.obj).left ⟶ schemePointsNerve X₀}

/-- The element that a point over a discrete algebra gives. -/
abbrev pointElement (e : (classicalPoints Z.obj).left ⟶ schemePointsNerve X₀)
    (v : (classicalPoints Z.obj).left _⦋0⦌) :
    ((Scheme.schemePoints (CommRingCat.of k)).obj X₀).Elements :=
  nerveEquiv (e.app _ v)

variable (he : IsUnderlyingScheme Z.obj X₀ e)

/-- A square of maps of algebras carries a relation of points along its horizontal maps. -/
theorem map_op_comp_of_square {A B A' B' : CommAlgCat.{u} k} {m : A ⟶ B} {i : A ⟶ A'}
    {j : B ⟶ B'} {g : A' ⟶ B'} (h : m ≫ j = i ≫ g)
    {s : (algSpec (CommRingCat.of k)).obj (op A) ⟶ X₀}
    {t : (algSpec (CommRingCat.of k)).obj (op B) ⟶ X₀}
    (hst : (algSpec (CommRingCat.of k)).map m.op ≫ s = t) :
    (algSpec _).map g.op ≫ (algSpec _).map i.op ≫ s = (algSpec _).map j.op ≫ t := by
  rw [← hst, ← Category.assoc, ← Functor.map_comp, ← op_comp, ← h, op_comp, Functor.map_comp,
    Category.assoc]

/-- A natural transformation from the identity carries a square of maps. -/
theorem comp_inv_app_eqToHom {C : Type*} [Category C] {Φ : C ⥤ C} (η : 𝟭 C ⟶ Φ) {A B A' B' : C}
    (g : A ⟶ B) (p : Φ.obj A = A') (q : Φ.obj B = B') (m : A' ⟶ B') {iA : A ⟶ A'}
    (hA : iA = η.app A ≫ eqToHom p) {iB : B ⟶ B'} (hB : iB = η.app B ≫ eqToHom q)
    (h : Φ.map g = eqToHom p ≫ m ≫ eqToHom q.symm) :
    g ≫ iB = iA ≫ m := by
  subst hA hB p q
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h ⊢
  exact (η.naturality g).trans (congrArg _ h)

include he in
open Truncated in
/-- The element map is full. -/
theorem exists_edge_homEquiv_map_eq {v w : (classicalPoints Z.obj).left _⦋0⦌}
    (m : pointElement e v ⟶ pointElement e w) :
    ∃ a : SSet.Edge v w, nerve.homEquiv (a.map e) = m := by
  have : (hoFunctor.map e).toFunctor.IsEquivalence := isEquivalence_hoFunctor_map he.2
  have := quasicategory_classicalPoints Z
  have : (hoFunctor.map e).toFunctor.Full := Functor.IsEquivalence.full
  obtain ⟨m₀, hm₀⟩ := this.map_surjective
    (X := HomotopyCategory.mk (V := (truncation 2).obj (classicalPoints Z.obj).left) v)
    (Y := HomotopyCategory.mk w)
    (HomotopyCategory.homMk
      ((nerve.homEquiv (x := e.app _ v) (y := e.app _ w)).symm m).toTruncated)
  obtain ⟨a, ha⟩ := TwoCells.exists_homMk_eq m₀
  refine ⟨a, (SSet.nerveToCat_homMk _).symm.trans ?_⟩
  refine (congrArg (SSet.nerveToCat _).map
    ((congrArg (hoFunctor.map e).toFunctor.map ha).trans hm₀)).trans ?_
  exact (SSet.nerveToCat_homMk _).trans (Equiv.apply_symm_apply _ m)

include he in
open Truncated in
/-- The element map is essentially surjective. -/
theorem exists_iso_pointElement
    (z : ((Scheme.schemePoints (CommRingCat.of k)).obj X₀).Elements) :
    ∃ v, Nonempty (pointElement e v ≅ z) := by
  have : (hoFunctor.map e).toFunctor.IsEquivalence := isEquivalence_hoFunctor_map he.2
  let z₀ : (hoFunctor.obj (schemePointsNerve X₀)) :=
    HomotopyCategory.mk (V := (truncation 2).obj (schemePointsNerve X₀)) (nerveEquiv.symm z)
  obtain ⟨v, hv⟩ := HomotopyCategory.mk_surjective ((hoFunctor.map e).toFunctor.objPreimage z₀)
  let i := (hoFunctor.map e).toFunctor.objObjPreimageIso z₀
  refine ⟨v, ⟨?_⟩⟩
  exact (SSet.nerveToCat _).mapIso (eqToIso (congrArg (hoFunctor.map e).toFunctor.obj hv) ≪≫ i)

include he in
/-- `π₀` of points over discrete algebras is read on their elements. -/
theorem nerveMap_discretePiZero_eq :
    e ≫ nerveMap (CategoryOfElements.π ((Scheme.schemePoints (CommRingCat.of k)).obj X₀) ⋙
        discretePiZero k) =
      (classicalPointsInclusion Z.obj).left ≫ Z.proj ≫ animatedAlgebras.piZero k := by
  have h : e ≫ nerveMap (CategoryOfElements.π ((Scheme.schemePoints (CommRingCat.of k)).obj X₀) ⋙
        discretePiZero k) = classicalPointsAlgebra Z.obj ≫ nerveMap (discretePiZero k) :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ nerveMap (discretePiZero k)) he.1)
  rw [h, ← ofAlgebraFunctor_piZero_eq k]
  ext d ⟨⟨x, A⟩, hx⟩
  exact congrArg ((animatedAlgebras.piZero k).app d) hx.symm

include he in
/-- The ring of a point over a discrete algebra is `π₀` of the algebra of its element. -/
theorem discretePiZero_obj_pointElement (v : (classicalPoints Z.obj).left _⦋0⦌) :
    (discretePiZero k).obj (pointElement e v).1 =
      pointRing (animatedAlgebras.piZero k) Z.proj (Z.classicalPointVertex v) :=
  congrArg (fun m : _ ⟶ nerve (CommAlgCat.{u} k) => nerveEquiv (m.app _ v))
    (nerveMap_discretePiZero_eq he)

/-- The algebra of the element of a point over a discrete algebra, to the ring of the point. -/
def classicalPointRingMap (v : (classicalPoints Z.obj).left _⦋0⦌) :
    (pointElement e v).1 ⟶
      pointRing (animatedAlgebras.piZero k) Z.proj (Z.classicalPointVertex v) :=
  (discretePiZeroIso k).inv.app _ ≫ eqToHom (discretePiZero_obj_pointElement he v)

instance isIso_classicalPointRingMap (v : (classicalPoints Z.obj).left _⦋0⦌) :
    IsIso (classicalPointRingMap he v) :=
  inferInstanceAs (IsIso (_ ≫ _))

/-- The point of the scheme that a point over a discrete algebra gives in `π₀` of its algebra. -/
def classicalPointFunction (v : (classicalPoints Z.obj).left _⦋0⦌) :
    (algSpec (CommRingCat.of k)).obj (op (pointRing (animatedAlgebras.piZero k) Z.proj
      (Z.classicalPointVertex v))) ⟶ X₀ :=
  (algSpec _).map (classicalPointRingMap he v).op ≫ (pointElement e v).2

include he in
/-- The maps from the algebras of elements to the rings of points are natural in edges. -/
theorem classicalPointRingMap_naturality {v w : (classicalPoints Z.obj).left _⦋0⦌}
    (a : SSet.Edge v w) :
    (nerve.homEquiv (a.map e)).val ≫ classicalPointRingMap he w =
      classicalPointRingMap he v ≫ pointMap (animatedAlgebras.piZero k) Z.proj
        (a.map (classicalPointsInclusion Z.obj).left) := by
  let Φ := discretePiZero k
  let π := CategoryOfElements.π ((Scheme.schemePoints (CommRingCat.of k)).obj X₀)
  have hsq : e ≫ nerveMap (π ⋙ Φ) = (classicalPointsInclusion Z.obj).left ≫ Z.proj ≫
      animatedAlgebras.piZero k := nerveMap_discretePiZero_eq he
  have h := ClosedSupport.homEquiv_map_congr hsq a
  rw [show nerve.homEquiv (a.map (e ≫ nerveMap (π ⋙ Φ))) = Φ.map (nerve.homEquiv (a.map e)).val
    from ClosedSupport.homEquiv_map_nerveMap (π ⋙ Φ) (a.map e)] at h
  exact comp_inv_app_eqToHom (discretePiZeroIso k).inv (nerve.homEquiv (a.map e)).val
    (discretePiZero_obj_pointElement he v) (discretePiZero_obj_pointElement he w) _
    (by with_unfolding_all rfl) (by with_unfolding_all rfl) h

include he in
/-- **The point function of an underlying scheme.** -/
theorem classicalPointFunction_spec :
    (∀ v w (c : SSet.Edge (Z.classicalPointVertex v) (Z.classicalPointVertex w)),
        (algSpec _).map (pointMap (animatedAlgebras.piZero k) Z.proj c).op ≫
          classicalPointFunction he v = classicalPointFunction he w) ∧
      (∀ v w (g : pointRing (animatedAlgebras.piZero k) Z.proj (Z.classicalPointVertex v) ⟶
          pointRing (animatedAlgebras.piZero k) Z.proj (Z.classicalPointVertex w)),
        (algSpec _).map g.op ≫ classicalPointFunction he v = classicalPointFunction he w →
          ∃ c : SSet.Edge (Z.classicalPointVertex v) (Z.classicalPointVertex w),
            pointMap (animatedAlgebras.piZero k) Z.proj c = g) ∧
      ∀ (S : CommAlgCat.{u} k) (s : (algSpec (CommRingCat.of k)).obj (op S) ⟶ X₀),
        ∃ v, ∃ j : pointRing (animatedAlgebras.piZero k) Z.proj (Z.classicalPointVertex v) ≅ S,
          (algSpec _).map j.hom.op ≫ classicalPointFunction he v = s := by
  let π := animatedAlgebras.piZero k
  let incl := (classicalPointsInclusion Z.obj).left
  let i := classicalPointRingMap he
  have hi (v) : IsIso (i v) := isIso_classicalPointRingMap he v
  have hnat {v w} (a : SSet.Edge v w) :
      (nerve.homEquiv (a.map e)).val ≫ i w = i v ≫ pointMap π Z.proj (a.map incl) :=
    classicalPointRingMap_naturality he a
  refine ⟨fun v w c => ?_, fun v w g hg => ?_, fun S s => ?_⟩
  · obtain ⟨a, ha⟩ := Z.exists_classicalEdge c
    exact (congrArg (fun m => (algSpec _).map (Quiver.Hom.op m) ≫ _) ha.symm).trans
      (map_op_comp_of_square (hnat a) (nerve.homEquiv (a.map e)).property)
  · let g' : (pointElement e v).1 ⟶ (pointElement e w).1 := i v ≫ g ≫ inv (i w)
    have hgi : g' ≫ i w = i v ≫ g := by simp [g']
    obtain ⟨a, ha⟩ := exists_edge_homEquiv_map_eq he (v := v) (w := w) ⟨g',
      (cancel_epi ((algSpec (CommRingCat.of k)).map (i w).op)).1
        ((map_op_comp_of_square hgi rfl).symm.trans hg)⟩
    refine ⟨a.map incl, (cancel_epi (i v)).1 ((hnat a).symm.trans ?_)⟩
    exact (congrArg (fun m => Subtype.val m ≫ i w) ha).trans hgi
  · obtain ⟨v, ⟨m⟩⟩ := exists_iso_pointElement he ⟨S, s⟩
    let mv : (pointElement e v).1 ≅ S :=
      (CategoryOfElements.π ((Scheme.schemePoints (CommRingCat.of k)).obj X₀)).mapIso m
    refine ⟨v, (asIso (i v)).symm ≪≫ mv, ?_⟩
    refine (map_op_comp_of_square (m := mv.hom) (j := 𝟙 S) (i := i v) ?_ m.hom.property).trans ?_
    · simp
    · exact (congrArg (· ≫ s) ((algSpec _).map_id _)).trans (Category.id_comp _)

include he in
/-- An underlying scheme has a point function. -/
theorem exists_classicalPointFunction :
    ∃ q : ∀ v, (algSpec (CommRingCat.of k)).obj (op (pointRing (animatedAlgebras.piZero k) Z.proj
        (Z.classicalPointVertex v))) ⟶ X₀,
      (∀ v w (c : SSet.Edge (Z.classicalPointVertex v) (Z.classicalPointVertex w)),
        (algSpec _).map (pointMap (animatedAlgebras.piZero k) Z.proj c).op ≫ q v = q w) ∧
      (∀ v w (g : pointRing (animatedAlgebras.piZero k) Z.proj (Z.classicalPointVertex v) ⟶
          pointRing (animatedAlgebras.piZero k) Z.proj (Z.classicalPointVertex w)),
        (algSpec _).map g.op ≫ q v = q w →
          ∃ c : SSet.Edge (Z.classicalPointVertex v) (Z.classicalPointVertex w),
            pointMap (animatedAlgebras.piZero k) Z.proj c = g) ∧
      ∀ (S : CommAlgCat.{u} k) (s : (algSpec (CommRingCat.of k)).obj (op S) ⟶ X₀),
        ∃ v, ∃ j : pointRing (animatedAlgebras.piZero k) Z.proj (Z.classicalPointVertex v) ≅ S,
          (algSpec _).map j.hom.op ≫ q v = s :=
  ⟨classicalPointFunction he, classicalPointFunction_spec he⟩

end DerivedGeometry.Prestack

end
