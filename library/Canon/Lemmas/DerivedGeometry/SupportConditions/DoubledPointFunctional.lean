import Canon.DerivedGeometry.SingularityFunctional
import Canon.Lemmas.DerivedGeometry.ClassicalInitial
import Canon.Lemmas.DerivedGeometry.EtaleLift.SmoothRetract
import Canon.Lemmas.DerivedGeometry.EtaleLift.ZeroHomologyMap
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.Lifting
import Canon.Lemmas.DerivedGeometry.SmoothDescent.AtlasPair
import Canon.Lemmas.DerivedGeometry.SmoothDescent.Bridge
import Canon.Lemmas.DerivedGeometry.SmoothPoints.RelatedClasses
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.Algebra
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.DiscreteAlgebras
import Canon.Lemmas.DerivedGeometry.SupportConditions.DoubledSpec
import Canon.Lemmas.DerivedGeometry.SupportConditions.ParameterValue
import Canon.Lemmas.InfinityCat.InitialOverEdge
import Canon.Lemmas.DerivedGeometry.SmoothPoints.ChartFunctionals

/-!
# Points of the singularities over a doubled affine

Let `e` of degree one in `R` have constant differential and let `H₁(R) = 0`. An affine smooth
over `doubledSpec R` receives an edge from either identity point and is a retract of an affine
flat over it, so it has an element of degree one with the same differential, unique up to a
boundary. The value of a class at that element, evaluated at the point, gives a point of the
singularities.

## Main results

* `DerivedGeometry.animatedAlgebras.subsingleton_homotopyGroup_of_retract`: retracts keep
  vanishing homotopy groups.
* `DerivedGeometry.Prestack.exists_parameter_doubledSpec`: the element in each affine.
* `DerivedGeometry.Prestack.exists_singularityFibre_doubledPoint`: the point.
-/

universe u

open CategoryTheory SSet Simplicial Opposite CommDGAlgCat

noncomputable section

namespace DerivedGeometry.DG

section Paths

variable {k : Type u} [CommRing k] [Algebra ℚ k] {A B : CommDGAlgCat.{u} k} (hA : IsSemifree A)
  (H : A ⟶ PathForms.obj B)

/-- The two ends of a path take `e` to elements that differ by a boundary. -/
theorem exists_boundary_of_path {e : A.obj.carrier} (he : e ∈ A.obj.deg 1) {c : k}
    (hde : A.obj.d e = algebraMap k A.obj.carrier c) :
    ∃ h ∈ B.obj.deg 2, (H ≫ PathForms.eval B 1).hom.toAlgHom e =
      (H ≫ PathForms.eval B 0).hom.toAlgHom e + B.obj.d h := by
  let z : B.obj.carrier := (H ≫ PathForms.eval B 0).hom.toAlgHom e
  let x := H.hom.toAlgHom e - (PathForms.const B).hom.toAlgHom z
  have hz : B.obj.d z = algebraMap k B.obj.carrier c := by
    rw [← (H ≫ PathForms.eval B 0).hom.map_d, hde, AlgHom.commutes]
  have hx : x ∈ (PathForms.obj B).obj.deg 1 :=
    sub_mem (H.hom.map_mem he)
      ((PathForms.const B).hom.map_mem ((H ≫ PathForms.eval B 0).hom.map_mem he))
  have hdx : (PathForms.obj B).obj.d x = 0 := by
    rw [map_sub, ← H.hom.map_d, ← (PathForms.const B).hom.map_d, hz, hde, AlgHom.commutes,
      AlgHom.commutes, sub_self]
  have h₀ : (PathForms.eval B 0).hom.toAlgHom x = 0 := by
    rw [map_sub, PathForms.eval_const]
    exact sub_self _
  obtain ⟨y, hy, -, hdy⟩ := PathForms.exists_primitive_of_eval_zero hx h₀ hdx
  refine ⟨(PathForms.eval B 1).hom.toAlgHom y, (PathForms.eval B 1).hom.map_mem hy, ?_⟩
  rw [← (PathForms.eval B 1).hom.map_d, hdy, map_sub, PathForms.eval_const]
  exact (add_sub_cancel z _).symm

include hA in
/-- The two ends of a path agree on `H₀`. -/
theorem zeroHomologyMap_path (hB : IsSemifree B) :
    zeroHomologyMap (H ≫ PathForms.eval B 1) = zeroHomologyMap (H ≫ PathForms.eval B 0) := by
  obtain ⟨GA⟩ := FreeGenerators.nonempty_of_isSemifree hB
  obtain ⟨GB⟩ := FreeGenerators.nonempty_of_isSemifree hA
  rw [← mapZeroHomology_eq_zeroHomologyMap, ← mapZeroHomology_eq_zeroHomologyMap]
  exact mapZeroHomology_eval GA GB H

end Paths

end DerivedGeometry.DG

namespace DerivedGeometry.animatedAlgebras

variable {k : Type u} [CommRing k]

/-- A retract of an animated algebra has no homotopy where that algebra has none. -/
theorem subsingleton_homotopyGroup_of_retract {x y : (animatedAlgebras k) _⦋0⦌} {β : Edge x y}
    {σ : Edge y x} (t : Edge.CompStruct β σ (Edge.id x)) (n : ℕ)
    (h : Subsingleton (homotopyGroup n y (0 : Fin 1))) :
    Subsingleton (homotopyGroup n x (0 : Fin 1)) := by
  have := animatedAlgebras.quasicategory k
  let s : (animatedAlgebras k).obj (op ⦋2⦌) := t.simplex
  let e₀ : (animatedAlgebras k).obj (op ⦋1⦌) := β.edge
  have hv₁ := subsingleton_homotopyGroup_map_iff n (SimplexCategory.δ (0 : Fin 2)).op e₀ 0
  rw [show (animatedAlgebras k).map (SimplexCategory.δ (0 : Fin 2)).op e₀ = y from β.tgt_eq] at hv₁
  have hv₀ := subsingleton_homotopyGroup_map_iff n (SimplexCategory.δ (1 : Fin 2)).op e₀ 0
  rw [show (animatedAlgebras k).map (SimplexCategory.δ (1 : Fin 2)).op e₀ = x from β.src_eq] at hv₀
  rw [hv₀]
  have hs₁ := subsingleton_homotopyGroup_map_iff n (SimplexCategory.δ (2 : Fin 3)).op s 1
  have hs₀ := subsingleton_homotopyGroup_map_iff n (SimplexCategory.δ (2 : Fin 3)).op s 0
  rw [show (animatedAlgebras k).map (SimplexCategory.δ (2 : Fin 3)).op s = e₀ from t.d₂] at hs₁ hs₀
  refine hs₀.2 ?_
  have hy : Subsingleton (homotopyGroup n s (1 : Fin 3)) := hs₁.1 (hv₁.1 h)
  let l₀ : (0 : Fin 3) ≤ 1 := Fin.zero_le _
  let l₁ : (1 : Fin 3) ≤ 2 := Fin.le_last _
  have : IsIso ((piZeroChain s).map (homOfLE (l₀.trans l₁))) :=
    isIso_map_of_isInvertibleEdge_face (piZero k) s (SimplexCategory.δ (1 : Fin 3)).op rfl rfl _
      t.d₁ (InfinityCat.isInvertibleEdge_id x)
  have : IsIso ((sphereClasses n s).map (homOfLE (l₀.trans l₁))) :=
    isIso_map_of_isInvertibleEdge_face (invariantAlgebra
      (isProductInvariant_homotopyClassesFunctor (sphere.{u} n))) s
      (SimplexCategory.δ (1 : Fin 3)).op rfl rfl _ t.d₁ (InfinityCat.isInvertibleEdge_id x)
  have hb := bijective_homotopyGroupMap_of_isIso s n (l₀.trans l₁)
  exact ⟨fun a b => hb.1 ((homotopyGroupMap_trans s n l₀ l₁ a).symm.trans
    ((congrArg _ (@Subsingleton.elim _ hy _ _)).trans (homotopyGroupMap_trans s n l₀ l₁ b)))⟩

end DerivedGeometry.animatedAlgebras

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}

variable (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (b : Bool)

omit [Algebra ℚ k] in
/-- Every dg point receives an edge of points from an identity point. -/
theorem nonempty_edge_doubledPoint (y : (doubledSpec R).points _⦋0⦌) :
    Nonempty (Edge (doubledPoint R b).1.1 y) := by
  have := quasicategory_doubledSpec R
  obtain ⟨σ, h₀, h₁⟩ := InfinityCat.exists_boundary_one (doubledPoint R b).1.1 y
  obtain ⟨τ, hτ⟩ :=
    InfinityCat.isStronglyInitial_of_isHomInitial (isHomInitial_doubledPoint R b) 0 σ h₀
  refine ⟨Edge.mk (SSet.yonedaEquiv τ) ?_ ?_⟩
  · rw [InfinityCat.δ_one_yonedaEquiv, ← h₀, ← hτ]
    rfl
  · rw [InfinityCat.δ_zero_yonedaEquiv, ← h₁, ← hτ]
    rfl

omit [Algebra ℚ k] in
/-- A map keeps an element with constant differential such. -/
theorem map_constant_d {A B : CommDGAlgCat.{u} k} (φ : A ⟶ B) {x : A.obj.carrier} {c : k}
    (h : A.obj.d x = algebraMap k A.obj.carrier c) :
    B.obj.d (φ.hom.toAlgHom x) = algebraMap k B.obj.carrier c := by
  rw [← φ.hom.map_d, h, AlgHom.commutes]

variable {e : R.1.obj.carrier} (he : e ∈ R.1.obj.deg 1) {c₀ : k}
  (hde : R.1.obj.d e = algebraMap k R.1.obj.carrier c₀)
  (hR : (DGModule.self R.1.obj).HomologyVanishes 1)

include he hde in
/-- The constant that is the differential of `e` vanishes on the components of every point. -/
theorem algebraMap_piZero_eq_zero (z : (doubledSpec R).points _⦋0⦌) :
    algebraMap k ((animatedAlgebras.piZeroChain ((doubledSpec R).proj.app _ z)).obj (0 : Fin 1))
      c₀ = 0 := by
  obtain ⟨a⟩ := nonempty_edge_doubledPoint R true z
  have h₀ : algebraMap k (zeroHomology R.1) c₀ = 0 := by
    rw [← (CommDGAlgCat.toZeroHomology R.1).commutes]
    exact Ideal.Quotient.eq_zero_iff_mem.2
      (show algebraMap k (zeroCycles R.1) c₀ ∈ zeroBoundaries R.1 from ⟨e, he, hde⟩)
  have h₁ : algebraMap k ((animatedAlgebras.piZeroChain
      ((toAnimated k).app _ (algebraVertex R))).obj (0 : Fin 1)) c₀ = 0 :=
    ((zeroHomologyEquiv (algebraVertex R) (0 : Fin 1)).commutes c₀).symm.trans
      ((congrArg _ h₀).trans (map_zero _))
  have hp : (doubledSpec R).proj.app _ (doubledPoint R true).1.1 =
      (toAnimated k).app _ (algebraVertex R) := (doubledPoint R true).2
  rw [← hp] at h₁
  let f := nerve.homEquiv ((a.map (doubledSpec R).proj).map (animatedAlgebras.piZero k))
  exact (f.hom.commutes c₀).symm.trans ((congrArg f.hom h₁).trans (map_zero f.hom))

include hR in
/-- A smooth point has no homotopy in degree one. -/
theorem subsingleton_homotopyGroup_one {z : (doubledSpec R).points _⦋0⦌}
    (hz : IsSmoothPoint (doubledSpec R) z) :
    Subsingleton (animatedAlgebras.homotopyGroup 1 ((doubledSpec R).proj.app _ z) (0 : Fin 1)) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_doubledSpec R
  have hw : IsSmoothPoint (doubledSpec R) (doubledPoint R true).1.1 :=
    isSmoothPoint_of_isHomInitial _ (isHomInitial_doubledPoint R true)
  obtain ⟨a⟩ := nonempty_edge_doubledPoint R true z
  obtain ⟨p, α, β, σ, -, hα, -, -, ⟨tβ⟩⟩ := exists_refinement_of_edge hw hz a
  refine animatedAlgebras.subsingleton_homotopyGroup_of_retract
    ((tβ.map (doubledSpec R).proj).ofEq rfl rfl (by rw [Edge.map_id])) 1 ?_
  have hw₀ : Subsingleton (animatedAlgebras.homotopyGroup 1
      ((doubledSpec R).proj.app _ (doubledPoint R true).1.1) (0 : Fin 1)) := by
    have hp : (doubledSpec R).proj.app _ (doubledPoint R true).1.1 =
        (toAnimated k).app _ (algebraVertex R) := (doubledPoint R true).2
    rw [hp]
    exact subsingleton_homotopyGroup_toAnimated (algebraVertex R) (0 : Fin 1) 1 hR
  let ε : Edge ((doubledSpec R).proj.app _ (doubledPoint R true).1.1) ((doubledSpec R).proj.app _ p) :=
    α.map (doubledSpec R).proj
  exact subsingleton_homotopyGroup_of_isFlat ε hα.1 1 hw₀

include he hde hR in
/-- An affine smooth over the doubled spectrum has an element of degree one with the differential
of `e`, and its cycles of degree one are boundaries. -/
theorem exists_parameter_doubledSpec
    (y : (smoothPoints (doubledSpec R) : SSet.{u + 1}) _⦋0⦌) :
    (∃ x ∈ (algebraOf ((dgPoints.algebra (doubledSpec R)).app _ y.1)).1.obj.deg 1,
      (algebraOf ((dgPoints.algebra (doubledSpec R)).app _ y.1)).1.obj.d x =
        algebraMap k _ c₀) ∧
    (DGModule.self (algebraOf ((dgPoints.algebra (doubledSpec R)).app _ y.1)).1.obj).HomologyVanishes
      1 := by
  let v : (DGAlgebra k) _⦋0⦌ := (dgPoints.algebra (doubledSpec R)).app _ y.1
  constructor
  · have h := algebraMap_piZero_eq_zero R he hde y.1.1.1
    rw [show (doubledSpec R).proj.app _ y.1.1.1 = (toAnimated k).app _ v from y.1.2] at h
    have h' : algebraMap k (zeroHomology (algebraOf v).1) c₀ = 0 :=
      (zeroHomologyEquiv v (0 : Fin 1)).injective
        (((zeroHomologyEquiv v (0 : Fin 1)).commutes c₀).trans (h.trans (map_zero _).symm))
    rw [← (CommDGAlgCat.toZeroHomology (algebraOf v).1).commutes] at h'
    exact (Ideal.Quotient.eq_zero_iff_mem.1 h' :
      algebraMap k (zeroCycles (algebraOf v).1) c₀ ∈ zeroBoundaries (algebraOf v).1)
  · intro x hx
    have h : Subsingleton (animatedAlgebras.homotopyGroup 1
        ((doubledSpec R).proj.app _ y.1.1.1) (0 : Fin 1)) :=
      subsingleton_homotopyGroup_one R hR (isSmoothPoint_of_mem_smoothPoints y)
    rw [show (doubledSpec R).proj.app _ y.1.1.1 = (toAnimated k).app _ v from y.1.2] at h
    exact (homotopyClass_eq_zero_iff v (0 : Fin 1) 1 ⟨x, hx.1, hx.2⟩).1
      (@Subsingleton.elim _ h _ _)

omit [Algebra ℚ k] in
/-- Where cycles of degree one bound, two elements with one constant differential have the same
values. -/
theorem parameterValue_eq_of_homologyVanishes {A : CommDGAlgCat.{u} k} [Fact (IsSemifree A)] (hA : IsSemifree A)
    (hH : (DGModule.self A.obj).HomologyVanishes 1) {x x' : A.obj.carrier}
    (hx : x ∈ A.obj.deg 1) (hx' : x' ∈ A.obj.deg 1) {c : k}
    (hdx : A.obj.d x = algebraMap k A.obj.carrier c)
    (hdx' : A.obj.d x' = algebraMap k A.obj.carrier c) :
    DG.parameterValue hA hx' hdx' = DG.parameterValue hA hx hdx := by
  obtain ⟨h, hh, hdh⟩ := hH (show x' - x ∈ (DGModule.self A.obj).cycles 1 from
    ⟨(show x' - x ∈ A.obj.deg 1 from sub_mem hx' hx), by
      show A.obj.d (x' - x) = 0
      rw [map_sub, hdx, hdx', sub_self]⟩)
  exact DG.parameterValue_eq_of_boundary hA hx hdx hx' hdx' hh
    (eq_add_of_sub_eq' (show x' - x = A.obj.d h from hdh.symm))

include he hde hR in
/-- Along a smooth map of charts over the point related classes have the same value. -/
theorem value_eq_of_triangle {c c' : SmoothChartAt (doubledSpec R) (doubledPoint R b)}
    {d : Edge c.chart c'.chart}
    {φ : (algebraOf ((dgPoints.algebra (doubledSpec R)).app _ c.chart.1)).1 ⟶
      (algebraOf ((dgPoints.algebra (doubledSpec R)).app _ c'.chart.1)).1}
    (hφ : (algebraEdge φ).edge = (smoothPoints.algebra (doubledSpec R)).app _ d.edge)
    (t : Edge.CompStruct (d.map (smoothPoints (doubledSpec R)).ι) c'.edge c.edge)
    {x : (algebraOf ((dgPoints.algebra (doubledSpec R)).app _ c.chart.1)).1.obj.carrier}
    (hx : x ∈ (algebraOf ((dgPoints.algebra (doubledSpec R)).app _ c.chart.1)).1.obj.deg 1)
    (hdx : (algebraOf ((dgPoints.algebra (doubledSpec R)).app _ c.chart.1)).1.obj.d x =
      algebraMap k _ c₀)
    {x' : (algebraOf ((dgPoints.algebra (doubledSpec R)).app _ c'.chart.1)).1.obj.carrier}
    (hx' : x' ∈ (algebraOf ((dgPoints.algebra (doubledSpec R)).app _ c'.chart.1)).1.obj.deg 1)
    (hdx' : (algebraOf ((dgPoints.algebra (doubledSpec R)).app _ c'.chart.1)).1.obj.d x' =
      algebraMap k _ c₀)
    {ξ : DG.DegreeTwoClass (algebraOf ((dgPoints.algebra (doubledSpec R)).app _ c.chart.1)).1}
    {ξ' : DG.DegreeTwoClass (algebraOf ((dgPoints.algebra (doubledSpec R)).app _ c'.chart.1)).1}
    (hrel : DG.IsRelatedClass φ ξ ξ') :
    zeroHomologyMap c.map (DG.parameterValue
        (algebraOf ((dgPoints.algebra (doubledSpec R)).app _ c.chart.1)).2 hx hdx ξ) =
      zeroHomologyMap c'.map (DG.parameterValue
        (algebraOf ((dgPoints.algebra (doubledSpec R)).app _ c'.chart.1)).2 hx' hdx' ξ') := by
  obtain ⟨H, h₀, h₁⟩ := exists_path_of_triangle t hφ c'.map_edge c.map_edge
  refine (DFunLike.congr_fun ((congrArg zeroHomologyMap h₁.symm).trans
    ((DG.zeroHomologyMap_path (algebraOf _).2 H (algebraOf _).2).trans
      ((congrArg zeroHomologyMap h₀).trans (zeroHomologyMap_comp φ c'.map)))) _).trans ?_
  refine congrArg (zeroHomologyMap c'.map) ((DG.zeroHomologyMap_parameterValue _ _ _
    (algebraOf ((dgPoints.algebra (doubledSpec R)).app _ c'.chart.1)).2 φ hrel).trans ?_)
  exact DFunLike.congr_fun (parameterValue_eq_of_homologyVanishes _
    (exists_parameter_doubledSpec R he hde hR c'.chart).2 hx'
      (φ.hom.map_mem hx) hdx' (map_constant_d φ hdx)) ξ'

/-- On `H₀` the map of the long edge of a triangle of dg points is the composite of the maps of
the other two. -/
theorem zeroHomologyMap_edgeMap_of_triangle {x y z : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    {f : Edge x y} {g : Edge y z} {h : Edge x z} (t : Edge.CompStruct f g h) :
    zeroHomologyMap (edgeMap h) = zeroHomologyMap (edgeMap f ≫ edgeMap g) := by
  have hm {v v' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (a : Edge v v') :
      (algebraEdge (edgeMap a)).edge = (dgPoints.algebra Y).app _ a.edge :=
    (existsUnique_algebraMap (a.map (dgPoints.algebra Y))).choose_spec.1
  obtain ⟨H, h₀, h₁⟩ := exists_path_of_triangle t (hm f) (hm g) (hm h)
  exact (congrArg zeroHomologyMap h₁.symm).trans
    ((DG.zeroHomologyMap_path (algebraOf _).2 H (algebraOf _).2).trans
      (congrArg zeroHomologyMap h₀))

variable {K : Type u} [CommRing K] (ev : zeroHomology R.1 →+* K)

include he hde hR in
/-- An element `e` of degree one with constant differential gives a point of the singularities
over an identity point: on each chart, the value at an element with the same differential,
evaluated at the point. -/
theorem exists_singularityFibre_doubledPoint :
    ∃ A : chartFunctionals (doubledSpec R) (doubledPoint R b) ev,
      ∀ (c : SmoothChartAt (doubledSpec R) (doubledPoint R b))
        (x : (algebraOf ((dgPoints.algebra (doubledSpec R)).app _ c.chart.1)).1.obj.carrier)
        (hx : x ∈ (algebraOf ((dgPoints.algebra (doubledSpec R)).app _ c.chart.1)).1.obj.deg 1)
        (hdx : (algebraOf ((dgPoints.algebra (doubledSpec R)).app _ c.chart.1)).1.obj.d x =
          algebraMap k _ c₀)
        (ξ : DG.DegreeTwoClass (algebraOf ((dgPoints.algebra (doubledSpec R)).app _ c.chart.1)).1),
        (A.1 c).1 ξ = ev (zeroHomologyMap c.map
          (DG.parameterValue (algebraOf ((dgPoints.algebra (doubledSpec R)).app _ c.chart.1)).2
            hx hdx ξ)) := by
  choose x₀ hx₀ hdx₀ using fun c : SmoothChartAt (doubledSpec R) (doubledPoint R b) =>
    (exists_parameter_doubledSpec R he hde hR c.chart).1
  refine ⟨⟨fun c => ⟨(ev.comp (zeroHomologyMap c.map).toRingHom).toAddMonoidHom.comp
    (DG.parameterValue (algebraOf ((dgPoints.algebra (doubledSpec R)).app _ c.chart.1)).2
      (hx₀ c) (hdx₀ c)).toAddMonoidHom, fun r ξ => ?_⟩, ?_⟩, fun c x hx hdx ξ => ?_⟩
  · show ev (zeroHomologyMap c.map (DG.parameterValue
        (algebraOf ((dgPoints.algebra (doubledSpec R)).app _ c.chart.1)).2
        (hx₀ c) (hdx₀ c) (r • ξ))) = _
    rw [map_smul, smul_eq_mul, map_mul]
    exact map_mul ev _ _
  · intro c c' d a f ht₁ ht₂ ξ ξ' hrel
    obtain ⟨t₁⟩ := ht₁
    obtain ⟨t₂⟩ := ht₂
    have hrel' : DG.IsRelatedClass (edgeMap f) ξ ξ' := hrel
    have hmap (c : SmoothChartAt (doubledSpec R) (doubledPoint R b)) : c.map = edgeMap c.edge :=
      (existsUnique_algebraMap (c.edge.map (dgPoints.algebra (doubledSpec R)))).choose_spec.2 _
        c.map_edge
    have h : zeroHomologyMap c.map = zeroHomologyMap (edgeMap f ≫ c'.map) := by
      rw [hmap c, hmap c']
      exact (zeroHomologyMap_edgeMap_of_triangle (Edge.CompStruct.compId c.edge)).trans
        ((zeroHomologyMap_edgeMap_of_triangle t₁).symm.trans
          (zeroHomologyMap_edgeMap_of_triangle t₂))
    have hv : zeroHomologyMap c.map (DG.parameterValue
          (algebraOf ((dgPoints.algebra (doubledSpec R)).app _ c.chart.1)).2
          (hx₀ c) (hdx₀ c) ξ) =
        zeroHomologyMap c'.map (DG.parameterValue
          (algebraOf ((dgPoints.algebra (doubledSpec R)).app _ c'.chart.1)).2
          (hx₀ c') (hdx₀ c') ξ') := by
      refine (DFunLike.congr_fun (h.trans (zeroHomologyMap_comp (edgeMap f) c'.map)) _).trans ?_
      refine congrArg (zeroHomologyMap c'.map) ((DG.zeroHomologyMap_parameterValue _ _ _
        (algebraOf ((dgPoints.algebra (doubledSpec R)).app _ c'.chart.1)).2
          (edgeMap f) hrel').trans ?_)
      exact DFunLike.congr_fun (parameterValue_eq_of_homologyVanishes _
        (exists_parameter_doubledSpec R he hde hR c'.chart).2 (hx₀ c')
          ((edgeMap f).hom.map_mem (hx₀ c)) (hdx₀ c') (map_constant_d (edgeMap f) (hdx₀ c))) ξ'
    exact (congrArg ev hv).symm
  · exact congrArg (fun l => ev (zeroHomologyMap c.map (l ξ)))
      (parameterValue_eq_of_homologyVanishes _
        (exists_parameter_doubledSpec R he hde hR c.chart).2 hx (hx₀ c) hdx (hdx₀ c))

end DerivedGeometry.Prestack

end
