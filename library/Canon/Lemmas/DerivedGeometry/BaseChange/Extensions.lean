import Canon.Lemmas.DerivedGeometry.BaseChange.Dictionary
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.RestrictionChangeOfBase
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.InitialBase
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.SectionBaseChange

/-!
# Pushforward of sheaves from extensions of sections

Quasi-coherent sheaves are coCartesian sections over dg points and pullback is restriction, so a
sheaf on `Y` with an arrow from its pullback along `f : X ⟶ Y` to `d` is an extension of the
section `d` along the map of dg points.  Pointwise final extensions therefore give the right
adjoint of pullback, and how they restrict along the base changes of `f` says when exchange maps
are invertible.

## Main definitions and results

* `DerivedGeometry.Prestack.sectionsAlong`: sheaves as sections over an equal map to algebras.
* `DerivedGeometry.Prestack.extensionsMap`: the comparison, a trivial fibration.
* `DerivedGeometry.Prestack.isStronglyFinal_mapSquare_iff`: commutative squares of prestacks.
* `DerivedGeometry.Prestack.exists_adjunction_of_extensions`: the right adjoint.
* `DerivedGeometry.Prestack.isPointwiseFinal_counitObject`: its counits are pointwise final.
* `DerivedGeometry.Prestack.isStronglyFinal_mapSquare_counitObject`: base change along left
  fibrations.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open InfinityCat InfinityCat.MarkedPair InfinityCat.LocalComma

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k]
  (hM : IsCoCartesianFibration (moduleFamilyProj k))

/-- Quasi-coherent sheaves as sections over a map equal to the algebras of the dg points. -/
noncomputable def sectionsAlong (X : Prestack k) {w : (dgPoints X : SSet.{u + 1}) ⟶ DGAlgebra k}
    (hw : dgPoints.algebra X = w) :
    (QCoh X : SSet.{u + 1}) ⟶ sectionsOver (moduleOneProj k) w :=
  (sectionsIso hM X).inv ≫ restriction (moduleOneProj k) (𝟙 _) ((Category.id_comp _).trans hw)

variable {X Y X' Y' : Prestack k}

/-- Sheaves and sections correspond bijectively. -/
theorem isIso_sectionsAlong {w : (dgPoints X : SSet.{u + 1}) ⟶ DGAlgebra k}
    (hw : dgPoints.algebra X = w) : IsIso (sectionsAlong hM X hw) := by
  subst hw
  unfold sectionsAlong
  rw [restriction_id, Category.comp_id]
  infer_instance

/-- Pullback is restriction along the map of dg points. -/
theorem sectionsAlong_comp_restriction (g : X ⟶ Y)
    {w : (dgPoints Y : SSet.{u + 1}) ⟶ DGAlgebra k} (hw : dgPoints.algebra Y = w)
    {w' : (dgPoints X : SSet.{u + 1}) ⟶ DGAlgebra k} (hw' : dgPoints.algebra X = w')
    (h : dgPointsMap g ≫ w = w') :
    sectionsAlong hM Y hw ≫ restriction (moduleOneProj k) (dgPointsMap g) h =
      underlyingPullback g ≫ sectionsAlong hM X hw' := by
  subst hw hw'
  unfold sectionsAlong
  rw [restriction_id, Category.comp_id, restriction_id, Category.comp_id,
    underlyingPullback_eq_restriction hM, Category.assoc, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

omit [Algebra ℚ k] in
/-- The composite of the map of dg points with the algebras. -/
theorem algebra_eq_dgPointsMap_comp (f : X ⟶ Y)
    {v : (dgPoints Y : SSet.{u + 1}) ⟶ DGAlgebra k} (hv : dgPoints.algebra Y = v) :
    dgPoints.algebra X = dgPointsMap f ≫ v := by
  rw [← hv, dgPointsMap_algebra]

variable (f : X ⟶ Y) {v : (dgPoints Y : SSet.{u + 1}) ⟶ DGAlgebra k}
  (hv : dgPoints.algebra Y = v)

/-- **Sheaves with an arrow of their pullback to `d` as extensions of sections.** -/
noncomputable def extensionsMap (d : (QCoh X : SSet.{u + 1}) _⦋0⦌) :
    overObjects (underlyingPullback f) d ⟶
      restrictionComma (moduleOneProj k) v (dgPointsMap f)
        ((sectionsAlong hM X (algebra_eq_dgPointsMap_comp f hv)).app _ d) :=
  overObjects.mapSquare (sectionsAlong hM Y hv)
    (sectionsAlong hM X (algebra_eq_dgPointsMap_comp f hv))
    (sectionsAlong_comp_restriction hM f hv (algebra_eq_dgPointsMap_comp f hv) rfl).symm rfl

/-- The comparison is a trivial fibration. -/
theorem trivialFibrations_extensionsMap (d : (QCoh X : SSet.{u + 1}) _⦋0⦌) :
    trivialFibrations (extensionsMap hM f hv d) := by
  have := isIso_sectionsAlong hM hv
  have := isIso_sectionsAlong hM (algebra_eq_dgPointsMap_comp f hv)
  exact overObjects.trivialFibrations_mapSquare (fun _ _ _ _ => inferInstance)
    (fun _ _ _ _ => inferInstance)

/-- Final sheaves over `d` are final extensions. -/
theorem isStronglyFinal_extensionsMap_iff {d : (QCoh X : SSet.{u + 1}) _⦋0⦌}
    (x : (overObjects (underlyingPullback f) d) _⦋0⦌) :
    IsStronglyFinal ((extensionsMap hM f hv d).app _ x) ↔ IsStronglyFinal x :=
  ⟨IsStronglyFinal.of_trivialFibration (trivialFibrations_extensionsMap hM f hv d),
    fun h => h.app_of_trivialFibration (trivialFibrations_extensionsMap hM f hv d)⟩

section Square

variable {f} {f' : X' ⟶ Y'} {g : Y' ⟶ Y} {a : X' ⟶ X}
  (w : dgPointsMap a ≫ dgPointsMap f = dgPointsMap f' ≫ dgPointsMap g)
  (hQ : underlyingPullback f ≫ underlyingPullback a = underlyingPullback g ≫ underlyingPullback f')

/-- The section of a pulled back sheaf is the restriction of its section. -/
theorem restriction_sectionsAlong_app (d : (QCoh X : SSet.{u + 1}) _⦋0⦌) :
    (restriction (moduleOneProj k) (dgPointsMap a)
        (by rw [← Category.assoc, w, Category.assoc] :
          dgPointsMap a ≫ dgPointsMap f ≫ v = dgPointsMap f' ≫ dgPointsMap g ≫ v)).app _
        ((sectionsAlong hM X (algebra_eq_dgPointsMap_comp f hv)).app _ d) =
      (sectionsAlong hM X' (algebra_eq_dgPointsMap_comp f' (algebra_eq_dgPointsMap_comp g hv))).app
        _ ((underlyingPullback a).app _ d) := by
  rw [← NatTrans.comp_app_apply, sectionsAlong_comp_restriction hM a
    (algebra_eq_dgPointsMap_comp f hv)
    (algebra_eq_dgPointsMap_comp f' (algebra_eq_dgPointsMap_comp g hv)),
    NatTrans.comp_app_apply]

/-- The comparisons commute with commutative squares. -/
theorem mapSquare_comp_extensionsMap (d : (QCoh X : SSet.{u + 1}) _⦋0⦌) :
    overObjects.mapSquare (underlyingPullback g) (underlyingPullback a) hQ rfl ≫
        extensionsMap hM f' (algebra_eq_dgPointsMap_comp g hv) ((underlyingPullback a).app _ d) =
      extensionsMap hM f hv d ≫ restrictionBaseMap w (moduleOneProj k) v
        (restriction_sectionsAlong_app hM hv w d) := by
  unfold extensionsMap restrictionBaseMap restrictionSquare
  exact overObjects.mapSquare_comp_eq (sectionsAlong_comp_restriction hM g hv _ rfl).symm
    (sectionsAlong_comp_restriction hM a _ _ _).symm

/-- **A commutative square keeps an object final exactly when restriction keeps the extension
final.** -/
theorem isStronglyFinal_mapSquare_iff {d : (QCoh X : SSet.{u + 1}) _⦋0⦌}
    (x : (overObjects (underlyingPullback f) d) _⦋0⦌) :
    IsStronglyFinal
        ((overObjects.mapSquare (underlyingPullback g) (underlyingPullback a) hQ rfl).app _ x) ↔
      IsStronglyFinal ((restrictionBaseMap w (moduleOneProj k) v
        (restriction_sectionsAlong_app hM hv w d)).app _
          ((extensionsMap hM f hv d).app _ x)) := by
  refine (isStronglyFinal_extensionsMap_iff hM f' (algebra_eq_dgPointsMap_comp g hv) _).symm.trans
    (Iff.of_eq (congrArg IsStronglyFinal ?_))
  exact congrArg (fun φ => φ.app (op ⦋0⦌) x) (mapSquare_comp_extensionsMap hM hv w hQ d)

end Square

variable (hq : IsCoCartesianFibration (moduleOneProj k)) [Quasicategory (DGAlgebra k)]
  [Quasicategory (dgPoints Y : SSet.{u + 1})]
  (hext : ∀ d : (sectionsOver (moduleOneProj k) (dgPointsMap f ≫ v)) _⦋0⦌,
    ∃ u : (restrictionComma (moduleOneProj k) v (dgPointsMap f) d) _⦋0⦌,
      IsPointwiseFinal ((toComma (moduleOneProj k) v (dgPointsMap f) d).app _ u))

include hM hv hq hext in
/-- Pointwise final extensions give the right adjoint of pullback. -/
theorem exists_adjunction_of_extensions (hX : Quasicategory (QCoh X : SSet.{u + 1}))
    (hY : Quasicategory (QCoh Y : SSet.{u + 1})) :
    ∃ G, Nonempty (InfinityCat.Adjunction (C := ⟨_, hY⟩) (D := ⟨_, hX⟩)
      (ObjectProperty.homMk (underlyingPullback f)) G) := by
  refine exists_adjunction_of_overObjects _ fun d => ?_
  obtain ⟨u, hu⟩ := hext ((sectionsAlong hM X (algebra_eq_dgPointsMap_comp f hv)).app _ d)
  have hφ := trivialFibrations_extensionsMap hM f hv d
  obtain ⟨s, -, hs, -⟩ := exists_section_homotopy_over _ fun n =>
    hφ _ (MorphismProperty.monomorphisms.infer_property _)
  refine ⟨s.app _ u, (isStronglyFinal_extensionsMap_iff hM f hv _).1 ?_⟩
  rw [← NatTrans.comp_app_apply, hs]
  exact isStronglyFinal_of_toComma hq hu

variable {hX : Quasicategory (QCoh X : SSet.{u + 1})} {hY : Quasicategory (QCoh Y : SSet.{u + 1})}
  {G : (⟨_, hX⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hY⟩}
  (adj : InfinityCat.Adjunction (ObjectProperty.homMk (underlyingPullback f)) G)

include hq hext in
/-- **The counits are pointwise final extensions.** -/
theorem isPointwiseFinal_counitObject (d : (QCoh X : SSet.{u + 1}) _⦋0⦌) :
    IsPointwiseFinal ((toComma (moduleOneProj k) v (dgPointsMap f) _).app _
      ((extensionsMap hM f hv d).app _ (adj.counitObject d))) := by
  obtain ⟨u, hu⟩ := hext ((sectionsAlong hM X (algebra_eq_dgPointsMap_comp f hv)).app _ d)
  have hc := (isStronglyFinal_extensionsMap_iff hM f hv _).2 (adj.isStronglyFinal_counitObject d)
  have hu' := isStronglyFinal_of_toComma hq hu
  obtain ⟨e⟩ := hc.nonempty_edge u
  exact hu.of_invertible hq.1 (IsInvertibleEdge.map (hu'.isInvertibleEdge hc e) _)

include hM hv hq hext in
/-- **Base change along left fibrations**: counits go to final objects. -/
theorem isStronglyFinal_mapSquare_counitObject {f' : X' ⟶ Y'} {g : Y' ⟶ Y} {a : X' ⟶ X}
    [Quasicategory (dgPoints Y' : SSet.{u + 1})] (hg : leftFibrations (dgPointsMap g))
    (hsq : IsPullback (dgPointsMap a) (dgPointsMap f') (dgPointsMap f) (dgPointsMap g))
    (hQ : underlyingPullback f ≫ underlyingPullback a =
      underlyingPullback g ≫ underlyingPullback f')
    (d : (QCoh X : SSet.{u + 1}) _⦋0⦌) :
    IsStronglyFinal ((overObjects.mapSquare (underlyingPullback g) (underlyingPullback a)
      hQ rfl).app _ (adj.counitObject d)) :=
  (isStronglyFinal_mapSquare_iff hM hv hsq.w hQ _).2
    (isStronglyFinal_restrictionBaseMap hsq.w _ _ _ hq hg hsq
      (isPointwiseFinal_counitObject hM f hv hq hext adj d))

end DerivedGeometry.Prestack
