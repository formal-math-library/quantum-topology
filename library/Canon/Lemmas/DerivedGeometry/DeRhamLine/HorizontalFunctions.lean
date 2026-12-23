import Canon.Lemmas.DerivedGeometry.DGModule.UnitScalars
import Canon.Lemmas.DerivedGeometry.DeRhamLine.TautEdge
import Canon.Lemmas.DerivedGeometry.FlatDescent.DegreeZeroFlat
import Canon.Lemmas.LanglandsTheory.RankOne.PointValueUnit
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Polynomial.Taylor

/-!
# Functions on the de Rham prestack of the line

An endomorphism of the structure sheaf of a prestack is multiplication by an element of `H₀` at each
dg point, compatibly with the maps of points.  Over the de Rham prestack of the line both `X ↦ X`
and `X ↦ X + ε` map the point `k[X]` to the same point over the dual numbers, so there such an
endomorphism is multiplication by a constant.

## Main results

* `DerivedGeometry.Prestack.map_pointValue_eq_scalarEnd`: scalars along maps of points.
* `DerivedGeometry.DeRhamLine.exists_constant_of_end`: the line.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  CommDGAlgCat

noncomputable section

namespace DerivedGeometry

namespace Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}
  {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} {y y' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}

/-- If an endomorphism of a sheaf is multiplication by `t` at a point, then it is multiplication by
the image of `t` at the end of a map of points. -/
theorem map_pointValue_eq_scalarEnd (φ : R.1 ⟶ S.1)
    (hy : (dgPoints.algebra Y).app _ y = algebraVertex R)
    (hy' : (dgPoints.algebra Y).app _ y' = algebraVertex S) (e : Edge y y')
    (he : (dgPoints.algebra Y).app _ e.edge = (algebraEdge φ).edge)
    {N : hoFunctor.obj (QCoh Y : SSet.{u + 1})} (u : N ⟶ N) {t : zeroHomology R.1}
    (ht : (hoFunctor.map (pointValue hy)).toFunctor.map u = scalarEnd t _) :
    (hoFunctor.map (pointValue hy')).toFunctor.map u = scalarEnd (zeroHomologyMap φ t) _ := by
  have := LanglandsTheory.RankOne.quasicategory_sheaves Y
  have := quasicategory_moduleCategory S
  obtain ⟨i⟩ := (areNaturallyEquivalent_pointValue φ hy hy' e he).nonempty_iso_hoFunctor
  rw [hoFunctor.map_comp] at i
  refine (cancel_mono (i.hom.app N)).1 ((i.hom.naturality u).trans ?_)
  exact (congrArg (i.hom.app N ≫ ·) ((congrArg (hoFunctor.map
    (moduleCategoryBaseChange φ)).toFunctor.map ht).trans
      (map_baseChange_scalarEnd φ t _))).trans (scalarEnd_naturality _ _)

/-- An endomorphism that is multiplication by a constant at a point is so at the end of each map of
points out of it. -/
theorem map_pointValue_eq_scalarEnd_algebraMap (φ : R.1 ⟶ S.1)
    (hy : (dgPoints.algebra Y).app _ y = algebraVertex R)
    (hy' : (dgPoints.algebra Y).app _ y' = algebraVertex S) (e : Edge y y')
    (he : (dgPoints.algebra Y).app _ e.edge = (algebraEdge φ).edge)
    {N : hoFunctor.obj (QCoh Y : SSet.{u + 1})} (u : N ⟶ N) {c : k}
    (hc : (hoFunctor.map (pointValue hy)).toFunctor.map u = scalarEnd (algebraMap k _ c) _) :
    (hoFunctor.map (pointValue hy')).toFunctor.map u = scalarEnd (algebraMap k _ c) _ :=
  (map_pointValue_eq_scalarEnd φ hy hy' e he u hc).trans
    (congrArg (scalarEnd · _) ((zeroHomologyMap φ).commutes c))

/-- At each point the endomorphisms of the structure sheaf are multiplications, each by one
element. -/
theorem bijective_scalarEnd_structureSheaf
    (hy : (dgPoints.algebra Y).app _ y = algebraVertex R) :
    Function.Bijective fun t : zeroHomology R.1 =>
      scalarEnd t ((hoFunctor.map (pointValue hy)).toFunctor.obj (hoObj (structureSheaf Y))) := by
  rw [show (hoFunctor.map (pointValue hy)).toFunctor.obj (hoObj (structureSheaf Y)) =
    hoObj (unitObject R) from
      congrArg hoObj (LanglandsTheory.RankOne.pointValue_app_structureSheaf hy)]
  exact bijective_scalarEnd_unitObject

end Prestack

namespace DeRhamLine

open Prestack Polynomial DualNumber

variable (k : Type u) [Field k] [CharZero k]

/-- The points of finite type are dg points of the de Rham prestack of the line, and `k[X]` is
joined to the image of the identity point. -/
theorem exists_finitePoints :
    ∃ ι : nerve (finitePoints k).FullSubcategory ⟶
        (dgPoints (deRham (linePrestack k)) : SSet.{u + 1}),
      ι ≫ dgPoints.algebra (deRham (linePrestack k)) = finitePointsMap k ∧
      ∀ q : linePrestack k ⟶ deRham (linePrestack k), IsToDeRham q →
        ∃ e : Edge (ι.app _ (finiteTautVertex k)) ((dgPointsMap q).app _
            (Spec.dgIdentityPoint (algebraVertex (polynomialDGAlgebra k 1)))),
          (dgPoints.algebra (deRham (linePrestack k))).app _ e.edge = (tautEdge k).edge := by
  obtain ⟨e₀, he₀, hedge⟩ := exists_edge_tautEdge k (finitePointsMap_finiteTautVertex k)
  obtain ⟨-, -, j, hj, -, hje⟩ := exists_modelPoints
    (areNaturallyEquivalent_finitePointsMap k) (e₀.map (toAnimated k)) (he₀.map _)
  obtain ⟨ι, hι₁, hι₂⟩ := (isPullback_dgPoints _).exists_lift j (finitePointsMap k) hj
  refine ⟨ι, hι₂, fun q hq => ?_⟩
  obtain ⟨e, he⟩ := hje q hq
  have hιj : ((ι.app _ (finiteTautVertex k)).1.1 = j.app _ (finiteTautVertex k)) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hι₁ _) _
  have hιm : (ι.app _ (finiteTautVertex k)).1.2 =
      (finitePointsMap k).app _ (finiteTautVertex k) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hι₂ _) _
  refine ⟨Edge.mk ⟨(e.edge, e₀.edge), he⟩ ?_ ?_, hedge⟩
  · exact Subtype.ext (Prod.ext (e.src_eq.trans hιj.symm) (e₀.src_eq.trans hιm.symm))
  · exact Subtype.ext (Prod.ext e.tgt_eq e₀.tgt_eq)

variable {k}

/-- The vertex of a point of finite type is its resolution. -/
theorem finitePointsMap_app_mk₀ (z : (finitePoints k).FullSubcategory) :
    (finitePointsMap k).app (op ⦋0⦌) (ComposableArrows.mk₀ z) =
      algebraVertex ((pointsModel k).obj z.obj) := by
  refine Eq.trans ?_ (pointsMap_app_mk₀ k z.obj)
  exact congrArg ((pointsMap k).app (op ⦋0⦌)) (nerveMap_app_mk₀ (finitePoints k).ι z)

/-- The edge of a map of points of finite type is that of the map of resolutions. -/
theorem finitePointsMap_app_mk₁ {z w : (finitePoints k).FullSubcategory} (f : z ⟶ w) :
    (finitePointsMap k).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
      (algebraEdge ((pointsModel k).map f.hom).hom).edge :=
  congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌))
    (nerveMap_app_mk₁ ((finitePoints k).ι ⋙ pointsModel k ⋙ algebraConstantForms k) f)

omit [CharZero k] in
/-- Taylor's formula over the dual numbers. -/
theorem aeval_inl_add_inr (t p : k[X]) :
    aeval (TrivSqZeroExt.inl X + TrivSqZeroExt.inr t : k[X][ε]) p =
      TrivSqZeroExt.inl p + TrivSqZeroExt.inr (derivative p * t) := by
  have h (q : k[X]) : aeval (TrivSqZeroExt.inl X : k[X][ε]) q = TrivSqZeroExt.inl q := by
    have := aeval_algHom_apply (TrivSqZeroExt.inlAlgHom k k[X] k[X]) X q
    rwa [aeval_X_left_apply] at this
  rw [aeval_add_of_sq_eq_zero _ _ _ (by rw [sq, TrivSqZeroExt.inr_mul_inr]), h, h,
    TrivSqZeroExt.inl_mul_inr, smul_eq_mul]

variable (k) in
/-- The dual numbers over `k[X]`, at the coordinate of the line. -/
def dualPoint : LinePoint k := ⟨CommAlgCat.of k k[X][ε], (TrivSqZeroExt.inl X : k[X][ε])⟩

variable (k) in
omit [CharZero k] in
/-- The dual numbers over `k[X]` are of finite type. -/
theorem finitePoints_dualPoint : finitePoints k (dualPoint k) := by
  have : Module.Finite k[X] k[X][ε] := inferInstanceAs (Module.Finite k[X] (k[X] × k[X]))
  have := IsScalarTower.of_algebraMap_eq (R := k) (S := k[X]) (A := k[X][ε]) fun _ => rfl
  have h : Algebra.FiniteType k k[X][ε] :=
    Algebra.FiniteType.trans (S := k[X]) inferInstance inferInstance
  exact h

/-- The map of points `X ↦ X + t ε`. -/
def toDual (t : k[X]) : LinePoint.taut k ⟶ dualPoint k :=
  LinePoint.ofTaut (dualPoint k) (TrivSqZeroExt.inl X + TrivSqZeroExt.inr t : k[X][ε]) (by
    rw [LinePoint.coord_alg]
    have h : (TrivSqZeroExt.inl X + TrivSqZeroExt.inr t - TrivSqZeroExt.inl X : k[X][ε]) ^ 2 = 0 :=
      by rw [add_sub_cancel_left, sq, TrivSqZeroExt.inr_mul_inr]
    exact ⟨2, h⟩)

/-- A polynomial that does not change along `X ↦ X + ε` is constant. -/
theorem exists_eq_C_of_toDual {p : k[X]} (h : (toDual 0).toAlgHom p = (toDual 1).toAlgHom p) :
    ∃ c : k, p = C c := by
  have h' := (aeval_inl_add_inr 0 p).symm.trans (h.trans (aeval_inl_add_inr 1 p))
  rw [mul_zero, mul_one] at h'
  exact ⟨_, eq_C_of_derivative_eq_zero (TrivSqZeroExt.inr_injective (add_left_cancel h').symm)⟩

/-- The class of a function on the resolution of a point, as an element of the algebra. -/
def pointClassEquiv (z : LinePoint k) : zeroHomology ((pointsModel k).obj z).1 ≃+* z.alg :=
  resolvedZeroHomologyEquiv z.alg

/-- The classes are natural in the points. -/
theorem pointClassEquiv_map {z w : LinePoint k} (f : z ⟶ w)
    (s : zeroHomology ((pointsModel k).obj z).1) :
    pointClassEquiv w (zeroHomologyMap ((pointsModel k).map f).hom s) =
      f.toAlgHom (pointClassEquiv z s) :=
  resolvedZeroHomologyEquiv_natural (CommAlgCat.ofHom f.toAlgHom) s

/-- The class of a constant is the constant. -/
theorem pointClassEquiv_algebraMap (z : LinePoint k) (c : k) :
    pointClassEquiv z (algebraMap k _ c) = algebraMap k _ c :=
  (congrArg (zeroHomologyOfAlgebraEquiv k z.alg) ((zeroHomologyMap (resolutionProj
    ((degreeZeroAlgebras k).obj z.alg))).commutes c)).trans
      ((zeroHomologyOfAlgebraEquiv k z.alg).commutes c)

/-- A class on the resolution of `k[X]` with the same image along `X ↦ X` and `X ↦ X + ε` is a
constant. -/
theorem exists_eq_algebraMap {s : zeroHomology ((pointsModel k).obj (LinePoint.taut k)).1}
    (h : zeroHomologyMap ((pointsModel k).map (toDual 0)).hom s =
      zeroHomologyMap ((pointsModel k).map (toDual 1)).hom s) : ∃ c : k, s = algebraMap k _ c := by
  obtain ⟨c, hc⟩ := exists_eq_C_of_toDual (p := pointClassEquiv (LinePoint.taut k) s)
    ((pointClassEquiv_map _ s).symm.trans
      ((congrArg (pointClassEquiv _) h).trans (pointClassEquiv_map _ s)))
  exact ⟨c, (pointClassEquiv (LinePoint.taut k)).injective
    (hc.trans (pointClassEquiv_algebraMap (LinePoint.taut k) c).symm)⟩

section Points

variable {ι : nerve (finitePoints k).FullSubcategory ⟶
    (dgPoints (deRham (linePrestack k)) : SSet.{u + 1})}
  (hι : ι ≫ dgPoints.algebra (deRham (linePrestack k)) = finitePointsMap k)

include hι

/-- The algebra of the dg point given by a point of finite type is its resolution. -/
theorem algebra_point (z : (finitePoints k).FullSubcategory) :
    (dgPoints.algebra (deRham (linePrestack k))).app _
      (ι.app (op ⦋0⦌) (ComposableArrows.mk₀ z)) = algebraVertex ((pointsModel k).obj z.obj) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app hι _) _).trans (finitePointsMap_app_mk₀ z)

/-- A map of points of finite type gives a map of dg points over that of the resolutions. -/
theorem exists_pointEdge {z w : (finitePoints k).FullSubcategory} (f : z ⟶ w) :
    ∃ e : Edge (ι.app (op ⦋0⦌) (ComposableArrows.mk₀ z)) (ι.app (op ⦋0⦌) (ComposableArrows.mk₀ w)),
      (dgPoints.algebra (deRham (linePrestack k))).app _ e.edge =
        (algebraEdge ((pointsModel k).map f.hom).hom).edge :=
  ⟨(nerve.edgeMk f).map ι,
    (ConcreteCategory.congr_hom (NatTrans.congr_app hι _) _).trans (finitePointsMap_app_mk₁ f)⟩

/-- An endomorphism of the structure sheaf of the de Rham prestack of the line is multiplication by
a constant at `k[X]`. -/
theorem exists_constant_at_taut (u : hoObj (structureSheaf (deRham (linePrestack k))) ⟶
      hoObj (structureSheaf (deRham (linePrestack k)))) :
    ∃ c : k, (hoFunctor.map (Prestack.pointValue
      (algebra_point hι (finiteTaut k)))).toFunctor.map u = scalarEnd (algebraMap k _ c) _ := by
  obtain ⟨s, hs⟩ := (bijective_scalarEnd_structureSheaf (algebra_point hι (finiteTaut k))).2
    ((hoFunctor.map (Prestack.pointValue (algebra_point hι (finiteTaut k)))).toFunctor.map u)
  have key (t : k[X]) : (hoFunctor.map (Prestack.pointValue
      (algebra_point hι ⟨dualPoint k, finitePoints_dualPoint k⟩))).toFunctor.map u =
        scalarEnd (zeroHomologyMap ((pointsModel k).map (toDual t)).hom s) _ := by
    obtain ⟨e, he⟩ := exists_pointEdge hι (z := finiteTaut k)
      (w := ⟨dualPoint k, finitePoints_dualPoint k⟩) (ObjectProperty.homMk (toDual t))
    exact map_pointValue_eq_scalarEnd _ _ _ e he u hs.symm
  obtain ⟨c, rfl⟩ := exists_eq_algebraMap ((bijective_scalarEnd_structureSheaf
    (algebra_point hι ⟨dualPoint k, finitePoints_dualPoint k⟩)).1 ((key 0).symm.trans (key 1)))
  exact ⟨c, hs.symm⟩

end Points

/-- **An endomorphism of the structure sheaf of the de Rham prestack of the line is multiplication
by a constant** on the line. -/
theorem exists_constant_of_end {q : linePrestack k ⟶ deRham (linePrestack k)} (hq : IsToDeRham q)
    (hy : (dgPoints.algebra (deRham (linePrestack k))).app _ ((dgPointsMap q).app _
      (Spec.dgIdentityPoint (algebraVertex (polynomialDGAlgebra k 1)))) =
        algebraVertex (polynomialDGAlgebra k 1))
    (u : hoObj (structureSheaf (deRham (linePrestack k))) ⟶
      hoObj (structureSheaf (deRham (linePrestack k)))) :
    ∃ c : k, (hoFunctor.map (Prestack.pointValue hy)).toFunctor.map u =
      scalarEnd (algebraMap k _ c) _ := by
  obtain ⟨ι, hι, h⟩ := exists_finitePoints k
  obtain ⟨e, he⟩ := h q hq
  obtain ⟨c, hc⟩ := exists_constant_at_taut hι u
  exact ⟨c, map_pointValue_eq_scalarEnd_algebraMap (R := (pointsModel k).obj (LinePoint.taut k))
    (S := polynomialDGAlgebra k 1) (tautResolution k) _ hy e he u hc⟩

end DeRhamLine

end DerivedGeometry

end
