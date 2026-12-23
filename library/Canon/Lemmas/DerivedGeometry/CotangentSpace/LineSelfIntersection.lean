import Canon.Lemmas.DerivedGeometry.AnimatedDG.GroundInitial
import Canon.Lemmas.DerivedGeometry.CotangentSpace.PathInvariance
import Canon.Lemmas.DerivedGeometry.CotangentSpace.SelfIntersection
import Canon.Lemmas.InfinityCat.StronglyInitialInvariant
import Canon.Lemmas.LanglandsSpectral.LS.ConstantVertex
import Canon.Lemmas.FurtherNotions.AffineLine.LineCotangentSpace
import Canon.Lemmas.SSet.DiscreteOfNullSpheres

/-!
# The derived self-intersection of a point of the affine line

The cotangent space of the affine line is the ground ring in degree zero, at every point.  So that
of the derived self-intersection of a point of the line is the ground ring in degree one.

## Main results

* `MainEquivalence.isCotangentSpace_affineLine`: the affine line, at every point.
* `MainEquivalence.exists_point_affineLine`: its points over all algebras.
* `MainEquivalence.isCotangentSpace_affineLine_selfIntersection`: their self-intersections.
* `MainEquivalence.eq_of_isCotangentSpace_single`: the degree is determined.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat DerivedGeometry LanglandsSpectral
  EnrichedDGCategory FurtherNotions
open DerivedGeometry.CotangentSpacePoint (pointVertex)
open DerivedGeometry.Prestack (fibreProduct IsCotangentSpace)

noncomputable section

namespace MainEquivalence

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k}

/-- **The affine line** has the ground ring for cotangent space at every point. -/
theorem isCotangentSpace_affineLine {τ : (affineLine k).points _⦋0⦌}
    (hτ : (affineLine k).proj.app _ τ = pointVertex K) :
    IsCotangentSpace K (affineLine k) τ (groundComplex K) := by
  obtain ⟨t, rfl⟩ := exists_fibre_point (W := (affineLine k).obj) τ hτ
  let B := (Functor.const SimplexCategoryᵒᵖ).obj K
  obtain ⟨r, hr⟩ := (isWeakEquivalence_elementsFibre B).bijective_mapπ₀.2 (π₀.mk t)
  obtain ⟨r, rfl⟩ := π₀.mk_surjective r
  have := kanComplex_fibre_of_leftFibration (affineLine k).property (pointVertex K)
  obtain ⟨γ⟩ := exists_edge_of_π₀_eq hr
  let j := pullback.fst (affineLine k).proj (SSet.const (X := Δ[0]) (pointVertex K))
  have hx : j.app _ ((elementsFibre B).app _ r) = linePoint (K := K) (r.down 0) := by
    have hr' : r = constantElement (r.down 0) :=
      ULift.ext _ _ (funext fun i => congrArg r.down (Subsingleton.elim (α := Fin 1) i 0))
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (elementsFibre_fst B) (op ⦋0⦌)) r).trans
      (congrArg ((InfinityCat.Monadicity.valueIncl _ _ ≫ elementsMap k).app _) hr')
  refine isCotangentSpace_of_edge (γ.map j) ?_ (hx ▸ FurtherNotions.isCotangentSpace_affineLine _)
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := (affineLine k).proj) (g := SSet.const (X := Δ[0]) (pointVertex K))) (op ⦋1⦌))
      γ.edge).trans (yonedaEquiv_const_one (pointVertex K))

variable (K) in
/-- The ground ring, as a complex in degree one. -/
abbrev shiftedGroundComplex : ChainComplex (ModuleCat.{u} K) ℤ :=
  (HomologicalComplex.single (ModuleCat.{u} K) (ComplexShape.down ℤ) 1).obj (ModuleCat.of K K)

/-- It is the suspension of the ground ring in degree zero. -/
theorem nonempty_iso_shiftedGroundComplex :
    Nonempty ((reindexUp _ (groundComplex K))⟦(1 : ℤ)⟧ ≅ reindexUp _ (shiftedGroundComplex K)) := by
  let c := ComplexShape.down ℤ
  let M := ModuleCat.of K K
  refine ⟨HomologicalComplex.Hom.isoOfComponents (fun n => if h : n = -1 then
    HomologicalComplex.singleObjXIsoOfEq c 0 M (-(n + 1)) (by omega) ≪≫
      (HomologicalComplex.singleObjXIsoOfEq c 1 M (-n) (by omega)).symm else
    (HomologicalComplex.isZero_single_obj_X c 0 M (-(n + 1)) (by omega)).iso
      (HomologicalComplex.isZero_single_obj_X c 1 M (-n) (by omega))) fun i j _ => ?_⟩
  have h₁ : ((reindexUp _ (groundComplex K))⟦(1 : ℤ)⟧).d i j = 0 := by
    rw [CochainComplex.shiftFunctor_obj_d', show (reindexUp _ (groundComplex K)).d _ _ = 0 from
      HomologicalComplex.single_obj_d c 0 M _ _, smul_zero]
    rfl
  have h₂ : (reindexUp _ (shiftedGroundComplex K)).d i j = 0 :=
    HomologicalComplex.single_obj_d c 1 M _ _
  rw [h₁, h₂, zero_comp, comp_zero]

/-- **The self-intersection of a point of the affine line** has the ground ring in degree one for
cotangent space. -/
theorem isCotangentSpace_affineLine_selfIntersection (z : Prestack.point k ⟶ affineLine k) :
    IsCotangentSpace K (fibreProduct z z) (constantPath z K) (shiftedGroundComplex K) := by
  obtain ⟨e⟩ := nonempty_iso_shiftedGroundComplex (K := K)
  refine isCotangentSpace_selfIntersection z (isCotangentSpace_affineLine (proj_app_map rfl rfl))
    (fun i => ?_) ⟨1, fun i hi => ?_⟩ ⟨HomotopyEquiv.ofIso e⟩
  · by_cases hi : i = 1
    · subst hi
      exact Projective.of_iso (HomologicalComplex.singleObjXSelf _ _ _).symm
        (ModuleCat.projective_of_free (Module.Basis.singleton PUnit.{u + 1} K))
    · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi).projective
  · exact HomologicalComplex.isZero_single_obj_X _ _ _ _ hi.ne

/-- The ground ring is the cotangent space in at most one degree. -/
theorem eq_of_isCotangentSpace_single [Nontrivial K] {Y : Prestack k} {σ : Y.points _⦋0⦌} {m n : ℤ}
    (hm : IsCotangentSpace K Y σ ((HomologicalComplex.single _ _ m).obj (ModuleCat.of K K)))
    (hn : IsCotangentSpace K Y σ ((HomologicalComplex.single _ _ n).obj (ModuleCat.of K K))) :
    m = n := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_of_isCotangentSpace hm hn
  by_contra h
  have hz : IsZero (ModuleCat.of K K) :=
    (HomologicalComplex.isZero_single_obj_homology _ n (ModuleCat.of K K) m h).of_iso
      ((HomologicalComplex.singleObjHomologySelfIso _ m (ModuleCat.of K K)).symm ≪≫
        e.toHomologyIso m)
  exact not_subsingleton K (ModuleCat.subsingleton_of_isZero hz)

variable (k) in
/-- The constant simplicial ground ring is initial among animated algebras. -/
theorem isStronglyInitial_pointVertex_ground :
    IsStronglyInitial (pointVertex (CommAlgCat.of k k)) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨j, hj⟩ := exists_iso_discreteVertex (K := CommAlgCat.of k k) _ rfl
  have h : IsStronglyInitial (discreteVertex (CommAlgCat.of k k)) :=
    isStronglyInitial_ofAlgebraFunctor_ground k
  exact h.of_invStruct (Edge.InvStruct.invStructInv hj.nonempty_invStruct.some)

/-- **The affine line has points**: every element of the ground ring is one, over all algebras. -/
theorem exists_point_affineLine (x : k) : ∃ z : Prestack.point k ⟶ affineLine k,
    z.hom.left.app _ (pointVertex (CommAlgCat.of k k)) = linePoint (K := CommAlgCat.of k k) x := by
  obtain ⟨f, hf, hx⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial (affineLine k).property
    (Prestack.point k).proj (isStronglyInitial_pointVertex_ground k)
    (linePoint (K := CommAlgCat.of k k) x) (proj_linePoint (K := CommAlgCat.of k k) x)
  exact ⟨ObjectProperty.homMk (Over.homMk f hf), hx⟩

end MainEquivalence

end
