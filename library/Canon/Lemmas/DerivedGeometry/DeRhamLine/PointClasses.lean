import Canon.Lemmas.DerivedGeometry.SpecRestrictedPoints
import Canon.Lemmas.InfinityCat.ElementsClasses
import Canon.Lemmas.InfinityCat.NerveEdges

/-!
# Classes of the points of an affine prestack

A point over `B` of the affine prestack of an animated algebra `A` has a class, a map of algebras
`π₀ A ⟶ π₀ B`; these form a map to the nerve of the maps out of `π₀ A`.  If `A` is the discrete
animated algebra of an algebra, the classes classify the points over discrete algebras.

## Main results

* `DerivedGeometry.Prestack.Spec.exists_classes`: the classes.
* `DerivedGeometry.Prestack.Spec.exists_classes_discrete`: they classify over discrete algebras.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory Limits SSet
  InfinityCat

namespace CategoryTheory

variable {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D]

/-- The maps out of an object, in a universe large enough for the elements to form a nerve over
the objects. -/
abbrev homsFrom (A : C) : C ⥤ Type (u + 1) := coyoneda.obj (op A) ⋙ uliftFunctor.{u + 1}

/-- The identity, as a map out of an object. -/
abbrev homsFromId (A : C) : (homsFrom A).Elements := ⟨A, ⟨𝟙 A⟩⟩

/-- An isomorphism out of an object is initial among the maps out of it. -/
def isInitialOfIsIso (A : C) (Φ : D ⥤ C) [Φ.Full] [Φ.Faithful]
    (x : (Φ ⋙ homsFrom A).Elements) [hx : IsIso x.2.down] : IsInitial x :=
  IsInitial.ofUniqueHom
    (fun y => CategoryOfElements.homMk _ _ (Φ.preimage (inv x.2.down ≫ y.2.down)) (ULift.ext _ _ (by
      change x.2.down ≫ Φ.map _ = y.2.down
      rw [Φ.map_preimage, IsIso.hom_inv_id_assoc])))
    fun y m => CategoryOfElements.ext _ _ _ (Φ.map_injective (by
      have h : x.2.down ≫ Φ.map m.val = y.2.down := congrArg ULift.down m.2
      exact ((IsIso.eq_inv_comp _).2 h).trans (Φ.map_preimage _).symm))

/-- A map from the identity to a map out of an object is that map. -/
theorem homsFromId_hom_val {A : C} {y : (homsFrom A).Elements} (m : homsFromId A ⟶ y) :
    m.val = y.2.down :=
  (Category.id_comp _).symm.trans (congrArg ULift.down m.2)

end CategoryTheory

namespace DerivedGeometry.Prestack.Spec

variable {k : Type u} [CommRing k]

/-- The algebra of components of an animated algebra. -/
abbrev componentsAlg (A : (animatedAlgebras k) _⦋0⦌) : CommAlgCat.{u} k :=
  nerveEquiv ((animatedAlgebras.piZero k).app _ A)

/-- The classes of the points of an affine prestack, with that of the identity. -/
theorem exists_classes (A : (animatedAlgebras k) _⦋0⦌) :
    ∃ κ : (Spec A).points ⟶ nerve (homsFrom (componentsAlg A)).Elements,
      κ ≫ nerveMap (CategoryOfElements.π (homsFrom (componentsAlg A))) = (Spec A).proj ≫ animatedAlgebras.piZero k ∧
      nerveEquiv (κ.app _ (identityPoint A)) = homsFromId _ := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨κ, h, hx⟩ := (InfinityCat.leftFibrations_nerveMap_π (homsFrom (componentsAlg A))).exists_map_of_isStronglyInitial
    ((Spec A).proj ≫ animatedAlgebras.piZero k) (b := identityPoint A)
    (InfinityCat.HomInitial.isStronglyInitial_identity A)
    (ComposableArrows.mk₀ (homsFromId _)) (by
      refine (ComposableArrows.ext₀ ?_).trans
        (congrArg ((animatedAlgebras.piZero k).app (op ⦋0⦌)) (proj_identityPoint A)).symm
      rfl)
  exact ⟨κ, h, (congrArg nerveEquiv hx).trans (nerveEquiv.apply_symm_apply _)⟩

/-- Over discrete algebras the classes classify the points of the affine prestack of an algebra
equivalent to a discrete one. -/
theorem exists_classes_discrete {A : (animatedAlgebras k) _⦋0⦌} {B₀ : CommAlgCat.{u} k}
    {g : Edge A ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ B₀))}
    (hg : InfinityCat.IsInvertibleEdge g)
    {κ : (Spec A).points ⟶ nerve (homsFrom (componentsAlg A)).Elements}
    (hκ : κ ≫ nerveMap (CategoryOfElements.π (homsFrom (componentsAlg A))) = (Spec A).proj ≫ animatedAlgebras.piZero k)
    (hid : nerveEquiv (κ.app _ (identityPoint A)) = homsFromId _)
    {Φ : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k} [Φ.Full] [Φ.Faithful]
    (hΦ : animatedAlgebras.ofAlgebraFunctor k ≫ animatedAlgebras.piZero k = nerveMap Φ) :
    ∃ κ' : (restrictedPoints (Spec A) (animatedAlgebras.ofAlgebraFunctor k) : SSet.{u + 1}) ⟶
        nerve (Φ ⋙ homsFrom (componentsAlg A)).Elements,
      κ' ≫ nerveMap (Functor.Elements.precomp Φ (homsFrom (componentsAlg A))) = restrictedPoints.point _ _ ≫ κ ∧
      IsEquivalenceOver (restrictedPoints.base _ _)
        (nerveMap (CategoryOfElements.π (Φ ⋙ homsFrom (componentsAlg A)))) κ' := by
  have := animatedAlgebras.quasicategory k
  have hp : leftFibrations (Spec A).proj := (Spec A).property
  have := hp.innerFibration
  have : Quasicategory (Spec A).points := quasicategory_of_innerFibration (Spec A).proj
  have sq : IsPullback (restrictedPoints.point (Spec A) (animatedAlgebras.ofAlgebraFunctor k))
      (restrictedPoints.base _ _) (Spec A).proj (animatedAlgebras.ofAlgebraFunctor k) :=
    isPullback_fibreProduct _ _
  obtain ⟨κ', h₁, h₂⟩ := exists_pullbackClasses hκ hΦ sq
  -- the end of the edge from the identity over `g`
  obtain ⟨e, he₁, he⟩ := hp.exists_lift_edge (identityPoint A) g.edge
    (g.src_eq.trans (proj_identityPoint A).symm)
  let x : (Spec A).points _⦋0⦌ := (Spec A).points.δ 0 e
  let ed : Edge (identityPoint A) x := Edge.mk e he₁ rfl
  have hx₀ : (Spec A).proj.app _ x =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ B₀) :=
    (δ_naturality_apply _ 0 e).trans ((congrArg ((animatedAlgebras k).δ 0) he).trans g.tgt_eq)
  have hei : (Spec A).points.IsInvertibleEdge ed.edge :=
    hp.isInvertibleEdge_of_map (he.symm ▸ (isInvertibleEdge_iff_edge g).1 hg)
  obtain ⟨I⟩ := ((isInvertibleEdge_iff_edge ed).2 hei).nonempty_invStruct
  have hx : IsStronglyInitial x :=
    (InfinityCat.HomInitial.isStronglyInitial_identity A).of_invStruct (I.ofEq rfl)
  let z : (restrictedPoints (Spec A) (animatedAlgebras.ofAlgebraFunctor k) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨(x, ComposableArrows.mk₀ B₀), hx₀⟩
  have hz : IsStronglyInitial z := isStronglyInitial_restrictedPoints
    (animatedAlgebras.isEquivalence_ofAlgebraToDiscrete k) (Subcomplex.lift_ι _ _) z hx
  -- its class is an isomorphism
  let m : homsFromId _ ⟶ nerveEquiv (κ.app _ x) :=
    eqToHom hid.symm ≫ nerve.homEquiv (ed.map κ)
  have hm : IsIso m.val := by
    have : IsIso (nerve.homEquiv (g.map (animatedAlgebras.piZero k))) :=
      (isInvertibleEdge_iff_isIso_homEquiv _).1 (hg.map _)
    have h := homEquiv_map_val hκ ed g (proj_identityPoint A) hx₀ he
    change IsIso ((eqToHom hid.symm).val ≫ (nerve.homEquiv (ed.map κ)).val)
    rw [h, elements_eqToHom_val]
    infer_instance
  have hz' : (Functor.Elements.precomp Φ _).obj (nerveEquiv (κ'.app _ z)) =
      nerveEquiv (κ.app _ x) :=
    congrArg (fun φ : (restrictedPoints (Spec A) (animatedAlgebras.ofAlgebraFunctor k) :
      SSet.{u + 1}) ⟶ nerve (homsFrom (componentsAlg A)).Elements => nerveEquiv (φ.app _ z)) h₂
  have : IsIso (nerveEquiv (κ'.app _ z)).2.down := by
    have h : IsIso ((Functor.Elements.precomp Φ _).obj (nerveEquiv (κ'.app _ z))).2.down := by
      rw [hz', ← homsFromId_hom_val m]
      exact hm
    exact h
  exact ⟨κ', h₂, isEquivalenceOver_elements_of_isInitial hp sq h₁ hz
    (isInitialOfIsIso _ Φ _)⟩

end DerivedGeometry.Prestack.Spec

end
