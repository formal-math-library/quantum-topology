/-
The points of affine prestacks over ordinary algebras.
-/
import Canon.Lemmas.DerivedGeometry.EtaleLift.EdgePoints
import Canon.Lemmas.DerivedGeometry.FunctorPrestack
import Canon.Lemmas.DerivedGeometry.ReducedPoints.RanIndexContractible
import Canon.Lemmas.DerivedGeometry.ToDeRham
import Canon.Lemmas.DerivedGeometry.UnderlyingScheme.Unique
import Canon.Lemmas.InfinityCat.PresentableTensor.InitialPullback
import Canon.Lemmas.InfinityCat.UniqueLiftsHomotopy

/-!
# Points of affine prestacks over ordinary algebras

A point of `Spec A` over an ordinary algebra `R` is a map `A → R`, so it is a map `π₀ A → R` of
ordinary algebras: `π₀` is left adjoint to the inclusion of ordinary algebras.  Here this is a map
from `Spec A` to the prestack of the functor `Hom(π₀ A, -)`, natural in `A`, which is a trivial
fibration on points over ordinary algebras.

## Main definitions and results

* `DerivedGeometry.Prestack.componentPoints`: the functor of points of `π₀ A`.
* `DerivedGeometry.Prestack.specToComponents`: the map from `Spec A`.
* `DerivedGeometry.Prestack.rlp_classicalPointsMap_specToComponents`: the trivial fibration.
* `DerivedGeometry.Prestack.comp_specToComponents`: naturality.
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite Simplicial SSet InfinityCat
  CartesianMonoidalCategory

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] (A : (animatedAlgebras k) _⦋0⦌)

/-- The functor of points of the components of an animated algebra. -/
abbrev componentPoints : CommAlgCat.{u} k ⥤ Type u :=
  coyoneda.obj (op (nerveEquiv ((animatedAlgebras.piZero k).app _ A)))

/-- Algebras under `R` are the maps out of `R`. -/
def underToElements {C : Type (u + 1)} [Category.{u} C] (R : C) :
    Under R ⥤ (coyoneda.obj (op R)).Elements where
  obj X := (coyoneda.obj (op R)).elementsMk X.right X.hom
  map m := CategoryOfElements.homMk _ _ m.right (Under.w m)
  map_id _ := CategoryOfElements.ext _ _ _ rfl
  map_comp _ _ := CategoryOfElements.ext _ _ _ rfl

/-- The points of `Spec A` as maps out of the components of `A`. -/
def pointComponents : (Spec A).points ⟶ (nerve (componentPoints A).Elements : SSet.{u + 1}) :=
  (show (Spec A).points ⟶ nerve (Under (nerveEquiv ((animatedAlgebras.piZero k).app _ A)))
    from animatedAlgebras.underPiZero A) ≫ nerveMap (underToElements _)

/-- The algebra of the map is that of the components of the point. -/
theorem pointComponents_π :
    pointComponents A ≫ nerveMap (CategoryOfElements.π (componentPoints A)) =
      (Spec A).proj ≫ animatedAlgebras.piZero k :=
  animatedAlgebras.nerveLift_comp_forget A

/-- The algebra of the map, on simplices. -/
theorem π_pointComponents {d : SimplexCategoryᵒᵖ} (x : (Spec A).points.obj d) :
    (nerveMap (CategoryOfElements.π (componentPoints A))).app d ((pointComponents A).app d x) =
      (animatedAlgebras.piZero k).app d ((Spec A).proj.app d x) := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (pointComponents_π A) d) x
  exact h

/-- `Spec A` maps to the prestack of the components of `A`: a map `A → B` goes to `π₀ A → π₀ B`. -/
def specToComponents : Spec A ⟶ functorPrestack (componentPoints A) :=
  ObjectProperty.homMk (Over.homMk
    (SSet.Subcomplex.lift (lift (pointComponents A) (Spec A).proj) (by
      rintro d _ ⟨x, rfl⟩
      exact π_pointComponents A x))
    rfl)

variable {A} {B : (animatedAlgebras k) _⦋0⦌}

/-- The point of a map of algebras goes to the map on components. -/
theorem pointComponents_edgePoint (e : SSet.Edge A B) :
    (pointComponents A).app _ (Spec.edgePoint e) = ComposableArrows.mk₀
      ((componentPoints A).elementsMk _ (nerve.homEquiv (e.map (animatedAlgebras.piZero k)))) :=
  (congrArg ((nerveMap (underToElements _)).app _) (underPiZero_edgePoint e)).trans
    (ComposableArrows.ext₀ rfl)

/-- The identity point goes to the identity of the components. -/
theorem pointComponents_identityPoint (A : (animatedAlgebras k) _⦋0⦌) :
    (pointComponents A).app _ (Spec.identityPoint A) =
      ComposableArrows.mk₀ ((componentPoints A).elementsMk _ (𝟙 _)) := by
  rw [← edgePoint_id_eq, pointComponents_edgePoint, SSet.Edge.map_id]
  exact congrArg (fun m => ComposableArrows.mk₀ ((componentPoints A).elementsMk _ m))
    (nerve.homEquiv_id _)

/-- Universal arrows depend only on the edge. -/
theorem isUniversalArrow_of_edge_eq {C D : SSet.{u}} {G : D ⟶ C} {c c' : C _⦋0⦌} {d d' : D _⦋0⦌}
    (hc : c = c') (hd : d = d') {e : Edge c (G.app _ d)} {e' : Edge c' (G.app _ d')}
    (he : e.edge = e'.edge) (h : IsUniversalArrow G e) : IsUniversalArrow G e' := by
  subst hc hd
  exact Edge.ext he ▸ h

/-- The map out of `R` of an element of `Hom(R, -)`. -/
abbrev elementHom {C : Type (u + 1)} [Category.{u} C] {R : C} (z : (coyoneda.obj (op R)).Elements) :
    R ⟶ z.1 :=
  z.2

/-- Along an edge over an isomorphism, maps out of `R` stay invertible. -/
theorem isIso_elementHom_of_edge {C : Type (u + 1)} [Category.{u} C] {R : C}
    {a b : (nerve (coyoneda.obj (op R)).Elements : SSet.{u + 1}) _⦋0⦌} (g : Edge a b)
    [IsIso (elementHom (nerveEquiv a))]
    (hg : IsIso (nerve.homEquiv (g.map (nerveMap (CategoryOfElements.π (coyoneda.obj (op R))))))) :
    IsIso (elementHom (nerveEquiv b)) := by
  have hv : IsIso (nerve.homEquiv g).val := Eq.mp (congrArg (fun m => IsIso m)
    (homEquiv_map_nerveMap (CategoryOfElements.π (coyoneda.obj (op R))) g)) hg
  have h : elementHom (nerveEquiv a) ≫ (nerve.homEquiv g).val = elementHom (nerveEquiv b) :=
    (nerve.homEquiv g).property
  rw [← h]
  infer_instance

/-- The points of `Spec A` over ordinary algebras have a strongly initial vertex, on which the map
on components is invertible. -/
theorem exists_isStronglyInitial_classicalPoint (A : (animatedAlgebras k) _⦋0⦌) :
    ∃ v : (classicalPoints (Spec A).obj).left _⦋0⦌, InfinityCat.IsStronglyInitial v ∧
      IsIso (elementHom (nerveEquiv ((pointComponents A).app _
        ((classicalPointsInclusion (Spec A).obj).left.app _ v)))) := by
  have := animatedAlgebras.quasicategory k
  let G := animatedAlgebras.ofAlgebraFunctor k
  obtain ⟨adj⟩ := nonempty_adjunction_piZero k
  have hu : IsUnitTransformation (C := animatedAlgebras k)
      (D := (nerve (CommAlgCat.{u} k) : SSet.{u + 1})) (animatedAlgebras.piZero k) G adj.unit :=
    adj.isUnitTransformation
  obtain ⟨e, hee, he⟩ := hu.2.2 A
  have hiso : IsIso (nerve.homEquiv (e.map (animatedAlgebras.piZero k))) := by
    have h : e = MapEdge.component adj.unit adj.ι₀_unit adj.ι₁_unit A := SSet.Edge.ext hee
    rw [h]
    exact animatedAlgebras.isIso_piZero_unit adj A
  let x := Spec.identityPoint A
  have hA : (Spec A).proj.app _ x = A := Spec.proj_identityPoint A
  obtain ⟨y, f, hy, hf⟩ := (Spec A).property.exists_edge_lift x (e.ofEq hA.symm rfl)
  let v : (DerivedGeometry.fibreProduct (Spec A).proj G : SSet.{u + 1}) _⦋0⦌ :=
    ⟨(y, (animatedAlgebras.piZero k).app _ A), hy⟩
  refine ⟨v, ?_, ?_⟩
  · let sq := isPullback_fibreProduct (Spec A).proj G
    let w := sq.isoPullback.hom.app (op ⦋0⦌) v
    have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app sq.isoPullback_hom_fst (op ⦋0⦌)) v
    have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app sq.isoPullback_hom_snd (op ⦋0⦌)) v
    replace h₁ : y = (pullback.fst (Spec A).proj G).app _ w := h₁.symm
    replace h₂ : (animatedAlgebras.piZero k).app _ A = (pullback.snd (Spec A).proj G).app _ w :=
      h₂.symm
    refine (InfinityCat.isStronglyInitial_app_iff_of_isIso sq.isoPullback.hom v).1
      (isStronglyInitial_pullback_of_edge (Spec A).property
        (HomInitial.isStronglyInitial_identity A) w (f.ofEq rfl h₁)
        (e.ofEq hA.symm (congrArg (G.app _) h₂)) hf.symm
        (isUniversalArrow_of_edge_eq hA.symm h₂ rfl he))
  · have hx : IsIso (elementHom (nerveEquiv ((pointComponents A).app _ x))) := by
      rw [pointComponents_identityPoint]
      exact inferInstanceAs (IsIso (𝟙 (nerveEquiv ((animatedAlgebras.piZero k).app _ A))))
    refine isIso_elementHom_of_edge (f.map (pointComponents A)) (isIso_homEquiv_of_edge_eq ?_ hiso)
    refine (congrArg ((animatedAlgebras.piZero k).app _) hf).symm.trans ?_
    exact (π_pointComponents A f.edge).symm

/-- Invertible maps out of `R` are initial among the maps out of `R`. -/
def isInitialOfIsIsoElementHom {C : Type (u + 1)} [Category.{u} C] {R : C}
    (z : (coyoneda.obj (op R)).Elements) [IsIso (elementHom z)] : Limits.IsInitial z :=
  IsInitial.ofUniqueHom
    (fun w => CategoryOfElements.homMk z w (inv (elementHom z) ≫ elementHom w)
      (IsIso.hom_inv_id_assoc (elementHom z) (elementHom w)))
    fun _ g => CategoryOfElements.ext _ _ _ ((IsIso.eq_inv_comp _).2 g.2)

/-- **The points of `Spec A` over ordinary algebras are the maps out of the components.** -/
theorem rlp_classicalPointsMap_specToComponents (A : (animatedAlgebras k) _⦋0⦌) :
    (MorphismProperty.monomorphisms SSet.{u + 1}).rlp
      (classicalPointsMap (specToComponents A).hom) := by
  let F := componentPoints A
  obtain ⟨v, hv, hvi⟩ := exists_isStronglyInitial_classicalPoint A
  let w := (classicalPointsMap (specToComponents A).hom).app _ v
  let z := (classicalElements F).app _ w
  have hz : (nerveMap (discreteElements F)).app _ z = (pointComponents A).app _
      ((classicalPointsInclusion (Spec A).obj).left.app _ v) := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app
      (classicalElements_elementsInclusion F) (op ⦋0⦌)) w
    exact congrArg (fun p => p.1.1) h
  have hi : IsIso (elementHom (nerveEquiv z)) := by
    have h : IsIso (elementHom ((discreteElements F).obj (nerveEquiv z))) := by
      rw [← hz] at hvi
      exact hvi
    have h' : IsIso (elementHom (nerveEquiv z) ≫
      (discretePiZeroIso k).inv.app (nerveEquiv z).1) := h
    exact IsIso.of_isIso_comp_right _ ((discretePiZeroIso k).inv.app (nerveEquiv z).1)
  have hzi : InfinityCat.IsStronglyInitial z := fun n σ hσ =>
    InfinityCat.nerve_boundary_extension_of_isInitial (isInitialOfIsIsoElementHom (nerveEquiv z))
      n σ (hσ.trans (nerveEquiv.symm_apply_apply z).symm)
  have : IsIso (classicalElements F) := Iso.isIso_hom _
  have hwi := (InfinityCat.isStronglyInitial_app_iff_of_isIso (classicalElements F) w).1 hzi
  have hd : IsDiscreteLeftFibration (classicalPointsAlgebra (functorPrestack F).obj) :=
    IsDiscreteLeftFibration.of_isPullback (IsDiscreteLeftFibration.of_isPullback
      (ReducedPoints.isDiscreteLeftFibration_ofFunctor F) (isPullback_fibreProduct _ _))
        (isPullback_fibreProduct _ _)
  exact hd.rlp_monomorphisms_of_isEquivalence hd.leftFibrations
    (classicalPointsMap_algebra (specToComponents A).hom)
    (ClosedSupport.leftFibrations_classicalPointsAlgebra (Spec A))
    (SSet.leftFibrations.isEquivalence_of_isStronglyInitial
      (ClosedSupport.leftFibrations_classicalPointsAlgebra (Spec A)) hd.leftFibrations _
      (classicalPointsMap_algebra (specToComponents A).hom) hv hwi)

/-- A map of affine prestacks composes the maps out of components with that of the algebras. -/
theorem points_comp_pointComponents {e : SSet.Edge A B} {f : Spec B ⟶ Spec A}
    (hf : IsMapOfAlgebraEdge e f) :
    Hom.points f ≫ pointComponents A = pointComponents B ≫ nerveMap (CategoryOfElements.map
      (coyoneda.map (nerve.homEquiv (e.map (animatedAlgebras.piZero k))).op)) := by
  have := animatedAlgebras.quasicategory k
  refine (ReducedPoints.isDiscreteLeftFibration_elements_small
    (componentPoints A)).hom_ext_of_isStronglyInitial (HomInitial.isStronglyInitial_identity B)
      ?_ ?_
  · refine (Category.assoc _ _ _).trans
      ((congrArg (Hom.points f ≫ ·) (pointComponents_π A)).trans ?_)
    refine ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ animatedAlgebras.piZero k) (Hom.points_proj f))).trans ?_
    refine (pointComponents_π B).symm.trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact congrArg (fun F => pointComponents B ≫ nerveMap F) (CategoryOfElements.map_π
      (coyoneda.map (nerve.homEquiv (e.map (animatedAlgebras.piZero k))).op)).symm
  · have h : (pointComponents A).app _ ((Hom.points f).app _ (Spec.identityPoint B)) =
        (nerveMap (CategoryOfElements.map (coyoneda.map
          (nerve.homEquiv (e.map (animatedAlgebras.piZero k))).op))).app _
            ((pointComponents B).app _ (Spec.identityPoint B)) := by
      rw [hf, pointComponents_edgePoint, pointComponents_identityPoint]
      exact ComposableArrows.ext₀ (Sigma.ext rfl (heq_of_eq (Category.comp_id _).symm))
    exact h

/-- **The map to the prestack of components is natural.** -/
theorem comp_specToComponents {e : SSet.Edge A B} {f : Spec B ⟶ Spec A}
    (hf : IsMapOfAlgebraEdge e f) :
    f ≫ specToComponents A = specToComponents B ≫ functorPrestackMap
      (coyoneda.map (nerve.homEquiv (e.map (animatedAlgebras.piZero k))).op) :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext ((cancel_mono (Subcomplex.ι _)).1
    (CartesianMonoidalCategory.hom_ext _ _ (points_comp_pointComponents hf) (Hom.points_proj f))))

end DerivedGeometry.Prestack

end
