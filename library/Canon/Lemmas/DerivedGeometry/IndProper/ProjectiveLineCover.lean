import Canon.Lemmas.DerivedGeometry.IndProper.CoverFibreProducts
import Canon.Lemmas.DerivedGeometry.IndProper.FunctorUnionSheaves
import Canon.Lemmas.DerivedGeometry.QCohSmall.BasicCoverDescent
import Canon.Lemmas.DerivedGeometry.SchemeChartPoints
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.DiscreteSections.ChartValues

/-!
# The de Rham prestack of the projective line covered by two lines

The two charts map the functor of points of the affine line into that of the projective line.  Their
images agree exactly on inverse units, they are open and they cover over every algebra.  So the de
Rham prestack of their union has the sheaves of that of the projective line, over every point of
any base, and sheaves on it glue from those on two de Rham lines.

## Main definitions and results

* `DerivedGeometry.LineCover.unitPoints`, `DerivedGeometry.LineCover.inverseCoordinate`: the
  overlap and its second coordinate;
* `DerivedGeometry.LineCover.toUnion`: the two lines in their union;
* `DerivedGeometry.LineCover.isEquivalence_sheafPullback_union`: the union has the same sheaves;
* `DerivedGeometry.LineCover.exists_gluedPair`: sheaves on the union glue.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet AlgebraicGeometry
open LanglandsStatement.ProjectiveLine

noncomputable section

namespace DerivedGeometry.LineCover

variable (k : Type u) [CommRing k]

/-- The points of the line with invertible coordinate. -/
def unitPoints : Subfunctor (forget (CommAlgCat.{u} k)) where
  obj R := {x | IsUnit (x : R)}
  map f _ hx := IsUnit.map f.hom hx

/-- The inverse of an invertible coordinate, as a point of the line. -/
def inverseCoordinate : (unitPoints k).toFunctor ⟶ forget (CommAlgCat.{u} k) where
  app R := TypeCat.ofHom fun x => (Ring.inverse (x.1 : R) : R)
  naturality R S f := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    have hx : IsUnit (x.1 : R) := x.2
    change Ring.inverse (f.hom (x.1 : R)) = f.hom (Ring.inverse (x.1 : R))
    obtain ⟨u, hu⟩ := hx
    rw [← hu, Ring.inverse_unit]
    exact Ring.inverse_unit (Units.map f.hom.toRingHom.toMonoidHom u)

/-- A chart on points: the coordinate gives a point of the projective line. -/
def chartMap (i : Fin 2) :
    forget (CommAlgCat.{u} k) ⟶ (Scheme.schemePoints (CommRingCat.of k)).obj (projectiveLine k) where
  app R := TypeCat.ofHom fun x => chartPointOf (R := R) x ≫ chartIncl k i
  naturality R S f := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    change chartPointOf (f.hom x) ≫ _ =
      (algSpec (CommRingCat.of k)).map f.op ≫ chartPointOf (R := R) x ≫ _
    rw [← Category.assoc]
    refine congrArg (· ≫ chartIncl k i) ?_
    rw [← chartPointOf_chartCoordinateAt ((algSpec (CommRingCat.of k)).map f.op ≫
      chartPointOf (R := R) x), chartCoordinateAt_map, chartCoordinateAt_chartPointOf]

/-- A chart is injective on points. -/
theorem injective_chartMap (i : Fin 2) (R : CommAlgCat.{u} k) :
    Function.Injective ((chartMap k i).app R) := fun x y h => by
  have := mono_chartIncl (k := k) i
  exact (chartCoordinateEquiv R).symm.injective ((cancel_mono (chartIncl k i)).1 h)

/-- The images of the two charts on points. -/
abbrev chartImage (i : Fin 2) :
    Subfunctor ((Scheme.schemePoints (CommRingCat.of k)).obj (projectiveLine k)) :=
  Subfunctor.range (chartMap k i)

/-- A chart as a map to the union of the images of the two. -/
def toUnion (i : Fin 2) : forget (CommAlgCat.{u} k) ⟶ (⨆ j, chartImage k j).toFunctor :=
  Subfunctor.lift (chartMap k i) (le_iSup (chartImage k) i)

/-- A chart is injective into the union. -/
theorem injective_toUnion (i : Fin 2) (R : CommAlgCat.{u} k) :
    Function.Injective ((toUnion k i).app R) := fun _ _ h =>
  injective_chartMap k i R (congrArg Subtype.val h)

/-- The two charts agree on the inverse units. -/
theorem toUnion_square :
    (unitPoints k).ι ≫ toUnion k 0 = inverseCoordinate k ≫ toUnion k 1 := by
  ext R x
  refine Subtype.ext ?_
  have hx : IsUnit (x.1 : R) := x.2
  obtain ⟨p, hp, -⟩ := existsUnique_overlapPoint (k := k) hx
  have hw : (p ≫ pullback.fst _ _) ≫ chartIncl k 0 = (p ≫ pullback.snd _ _) ≫ chartIncl k 1 := by
    rw [Category.assoc, Category.assoc, pullback.condition]
  have h := chartCoordinateAt_mul_eq_one _ _ hw
  rw [hp] at h
  have hy : Ring.inverse (x.1 : R) = chartCoordinateAt (p ≫ pullback.snd _ _) := by
    rw [← hx.mul_right_inj, Ring.mul_inverse_cancel _ hx, h]
  change chartPointOf (x.1 : R) ≫ chartIncl k 0 =
    chartPointOf (Ring.inverse (x.1 : R)) ≫ chartIncl k 1
  rw [hy, ← hp, chartPointOf_chartCoordinateAt, chartPointOf_chartCoordinateAt, hw]

/-- The two charts meet exactly in the inverse units. -/
theorem exists_unitPoints {R : CommAlgCat.{u} k} {x y : R}
    (h : (toUnion k 0).app R x = (toUnion k 1).app R y) :
    ∃ p : (unitPoints k).toFunctor.obj R, (unitPoints k).ι.app R p = x ∧
      (inverseCoordinate k).app R p = y := by
  have hxy : x * y = 1 := by
    have := chartCoordinateAt_mul_eq_one (chartPointOf (R := R) x) (chartPointOf (R := R) y)
      (congrArg Subtype.val h)
    rwa [chartCoordinateAt_chartPointOf, chartCoordinateAt_chartPointOf] at this
  have hx : IsUnit x := IsUnit.of_mul_eq_one _ hxy
  refine ⟨⟨x, hx⟩, rfl, ?_⟩
  change Ring.inverse x = y
  rw [← hx.mul_right_inj, Ring.mul_inverse_cancel _ hx, hxy]

/-- The inversion is injective. -/
theorem injective_inverseCoordinate (R : CommAlgCat.{u} k) :
    Function.Injective ((inverseCoordinate k).app R) := fun x y h => by
  obtain ⟨u, hu⟩ := (x.2 : IsUnit (x.1 : R))
  obtain ⟨v, hv⟩ := (y.2 : IsUnit (y.1 : R))
  have h' : Ring.inverse (x.1 : R) = Ring.inverse (y.1 : R) := h
  rw [← hu, ← hv, Ring.inverse_unit, Ring.inverse_unit, Units.val_inj] at h'
  exact Subtype.ext (hu.symm.trans ((congrArg Units.val (inv_inj.1 h')).trans hv))

/-- The two charts are open and cover over every algebra. -/
theorem exists_opens_chartImage (R : CommAlgCat.{u} k)
    (x : ((Scheme.schemePoints (CommRingCat.of k)).obj (projectiveLine k)).obj R) :
    ∃ W : Fin 2 → TopologicalSpace.Opens (PrimeSpectrum R), (∀ p, ∃ a, p ∈ W a) ∧
      ∀ a {S : CommAlgCat.{u} k} (g : R ⟶ S), IsReduced S →
        (((Scheme.schemePoints (CommRingCat.of k)).obj (projectiveLine k)).map g x ∈
            (chartImage k a).obj S ↔
          Set.range (PrimeSpectrum.comap g.hom.toRingHom) ⊆ (W a : Set _)) := by
  obtain ⟨W, hW, h⟩ := Scheme.exists_opens_range_schemePoints (chartIncl k) (fun y => by
    obtain h | h := (range_chartIncl_union k).ge (Set.mem_univ y)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩) R x
  refine ⟨W, hW, fun a S g _ => Iff.trans ⟨?_, ?_⟩ (h a g)⟩
  · rintro ⟨c, hc⟩
    exact ⟨chartPointOf (R := S) c, hc⟩
  · rintro ⟨q, hq⟩
    exact ⟨chartCoordinateAt q,
      (congrArg (· ≫ chartIncl k a) (chartPointOf_chartCoordinateAt q)).trans hq⟩

/-- Every point of the de Rham prestack of the union lies in one of the two lines. -/
theorem exists_points_eq (Δ : SimplexCategoryᵒᵖ)
    (x : (deRhamOfFunctor.obj (⨆ j, chartImage k j).toFunctor).points.obj Δ) :
    (∃ y, (Prestack.Hom.points (deRhamOfFunctor.map (toUnion k 0))).app Δ y = x) ∨
      ∃ y, (Prestack.Hom.points (deRhamOfFunctor.map (toUnion k 1))).app Δ y = x := by
  let F := (⨆ j, chartImage k j).toFunctor
  let σ : ComposableArrows F.Elements Δ.unop.len := x.1.1
  have key : ∀ i : Fin 2, (∃ a, (toUnion k i).app (σ.obj 0).1 a = (σ.obj 0).2) →
      ∃ y, (Prestack.Hom.points (deRhamOfFunctor.map (toUnion k i))).app Δ y = x := by
    rintro i ⟨a, ha⟩
    refine (range_deRhamMap_ofFunctorMap _ (injective_toUnion k i)).ge Δ fun v => ?_
    let f := σ.map (homOfLE (Fin.zero_le (v.toOrderHom 0)) : (0 : Fin _) ⟶ v.toOrderHom 0)
    refine ⟨(forget (CommAlgCat.{u} k)).map f.1 a, ?_⟩
    change (toUnion k i).app (σ.obj (v.toOrderHom 0)).1 _ = (σ.obj (v.toOrderHom 0)).2
    rw [NatTrans.naturality_apply, ha]
    exact f.2
  obtain ⟨i, a, ha⟩ : ∃ i : Fin 2, ∃ a, (toUnion k i).app (σ.obj 0).1 a = (σ.obj 0).2 := by
    have h : (σ.obj 0).2.1 ∈ (⨆ j, chartImage k j).obj (σ.obj 0).1 := (σ.obj 0).2.2
    obtain ⟨i, a, ha⟩ := Set.mem_iUnion.1
      ((congrArg (fun S => (σ.obj 0).2.1 ∈ S) (Subfunctor.iSup_obj _ (σ.obj 0).1)).mp h)
    exact ⟨i, a, Subtype.ext ha⟩
  fin_cases i
  · exact Or.inl (key 0 ⟨a, ha⟩)
  · exact Or.inr (key 1 ⟨a, ha⟩)

/-- The de Rham prestack of inverse units is the intersection of the two lines. -/
theorem exists_points_inter (Δ : SimplexCategoryᵒᵖ)
    (x y : (deRhamOfFunctor.obj (forget (CommAlgCat.{u} k))).points.obj Δ)
    (h : (Prestack.Hom.points (deRhamOfFunctor.map (toUnion k 0))).app Δ x =
      (Prestack.Hom.points (deRhamOfFunctor.map (toUnion k 1))).app Δ y) :
    ∃ p, (Prestack.Hom.points (deRhamOfFunctor.map (unitPoints k).ι)).app Δ p = x ∧
      (Prestack.Hom.points (deRhamOfFunctor.map (inverseCoordinate k))).app Δ p = y :=
  Types.exists_of_isPullback ((isPullback_deRhamMap_ofFunctorMap (toUnion_square k)
    (fun _ => Subtype.val_injective) (injective_toUnion k 0) (injective_toUnion k 1)
    fun _ _ _ e => exists_unitPoints k e).map ((evaluation _ _).obj Δ)) x y h

variable [Algebra ℚ k]

/-- **The union of the two charts has the sheaves of the projective line**, over every point of
every base. -/
theorem isEquivalence_sheafPullback_union (hT : InfinityCat.IsEquivalence (toAnimated k))
    {V T : Prestack k}
    {g : deRhamOfFunctor.obj ((Scheme.schemePoints (CommRingCat.of k)).obj (projectiveLine k)) ⟶ V}
    {g' : deRhamOfFunctor.obj (⨆ j, chartImage k j).toFunctor ⟶ V} (t : T ⟶ V)
    (hg : deRhamOfFunctor.map (⨆ j, chartImage k j).ι ≫ g = g') :
    (Prestack.sheafPullback (Prestack.fibreProduct.mapLeft (g := t)
      (deRhamOfFunctor.map (⨆ j, chartImage k j).ι) hg)).IsEquivalence := by
  rename_i i _
  exact @isEquivalence_sheafPullback_mapLeft_iSup k i _ _ (chartImage k) _ hT
    descends_unitArrows_toAnimated (fun R _ x => exists_opens_chartImage k R x) V T _ _ t hg

/-- **Sheaves on the union glue from those on the two lines**, over every point of every base,
strictly. -/
theorem exists_gluedPair {V S : Prestack k}
    {p : deRhamOfFunctor.obj (⨆ j, chartImage k j).toFunctor ⟶ V}
    {p₀ p₁ : deRhamOfFunctor.obj (forget (CommAlgCat.{u} k)) ⟶ V}
    {p₀₁ : deRhamOfFunctor.obj (unitPoints k).toFunctor ⟶ V}
    (hi : deRhamOfFunctor.map (toUnion k 0) ≫ p = p₀)
    (hj : deRhamOfFunctor.map (toUnion k 1) ≫ p = p₁)
    (ha : deRhamOfFunctor.map (unitPoints k).ι ≫ p₀ = p₀₁)
    (hb : deRhamOfFunctor.map (inverseCoordinate k) ≫ p₁ = p₀₁) (t : S ⟶ V) :
    ∃ P : Triangulated.GluedPair
        (Prestack.sheafPullback (Prestack.fibreProduct.mapLeft (g := t) _ hi))
        (Prestack.sheafPullback (Prestack.fibreProduct.mapLeft (g := t) _ hj))
        (Prestack.sheafPullback (Prestack.fibreProduct.mapLeft (g := t) _ ha))
        (Prestack.sheafPullback (Prestack.fibreProduct.mapLeft (g := t) _ hb)),
      ∀ M, P.iso M = eqToIso (CategoryTheory.Functor.congr_obj (Prestack.sheafPullback_square
        (Prestack.mapLeft_square ha hi hb hj (by rw [← Functor.map_comp, ← Functor.map_comp,
          toUnion_square]))) M) := by
  have h : ∀ {F G : CommAlgCat.{u} k ⥤ Type u} (α : F ⟶ G),
      (∀ R, Function.Injective (α.app R)) → Mono (Prestack.Hom.points (deRhamOfFunctor.map α)) :=
    fun α hα => mono_deRhamMap_ofFunctorMap α hα
  have := h _ (injective_toUnion k 0)
  have := h _ (injective_toUnion k 1)
  have := h _ (injective_inverseCoordinate k)
  exact @Prestack.exists_gluedPair_fibreProduct k _ V S _ _ _ _ _
    (deRhamOfFunctor.map (toUnion k 0)) (deRhamOfFunctor.map (toUnion k 1)) _ _
    (by rw [← Functor.map_comp, ← Functor.map_comp, toUnion_square]) _ _ _
    (exists_points_eq k) (exists_points_inter k) _ _ _ _ hi hj ha hb t

end DerivedGeometry.LineCover

end
