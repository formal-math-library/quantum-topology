/-
The plane without the origin, as a framed surface.
-/
import Canon.Lemmas.FactorizationHomology.Particles.FramedLogarithm
import Canon.Lemmas.FactorizationHomology.PlanePoints
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv

/-!
# The annulus with the framing of the plane

The plane without the origin is a framed surface, the annulus.  It is the product of the circle and
the line, and all its points lie in embedded planes, so that the complex coordinate is an embedding
of the points of every open subset.

## Main definitions and results

* `FactorizationHomology.Surface.annulus`: the surface.
* `FactorizationHomology.Surface.annulus.exists_homeomorph`: the product of the circle and the line.
* `FactorizationHomology.Surface.annulus.exists_loop_of_planes`: a framed plane moves around the
  hole of the annulus by translations.
* `FactorizationHomology.Surface.annulus.exists_log_sub`: framed planes in the annulus do not turn.
-/

open CategoryTheory Topology TopologicalSpace

noncomputable section

namespace FactorizationHomology.Surface

/-- The complex coordinate is a homeomorphism from the plane to the complex numbers. -/
theorem isHomeomorph_complexCoordinate (s : Bool) : IsHomeomorph (complexCoordinate s) :=
  ((planeHomeo s).trans Complex.equivRealProdCLM.symm.toHomeomorph).isHomeomorph

/-- The points of an open subset that lie in an embedded plane of the surface lie in an embedded
plane of the open subset. -/
theorem mem_planePoints_restrict {s : Bool} {M : Surface.{0} s} (U : Opens M) {x : M.restrict U}
    (hx : Hom.toContinuousMap (ofRestrict M U) x ∈ M.planePoints) :
    x ∈ (M.restrict U).planePoints := by
  obtain ⟨φ, ⟨y, hy⟩, hφ⟩ := exists_hom_plane_mem_range_subset (x := ⟨_, hx⟩)
    (O := {z | z.1 ∈ Set.range (Hom.toContinuousMap (ofRestrict M U))})
    ((Hom.isOpenEmbedding _).isOpen_range.preimage continuous_subtype_val) ⟨x, rfl⟩
  obtain ⟨ψ, hψ⟩ := exists_comp_eq_of_range_subset (ofRestrict M U) φ
    (Set.range_subset_iff.2 fun z => hφ ⟨⟨z, mem_planePoints_iff.2
      ⟨𝟙 _, z, by rw [Hom.toContinuousMap_id]; rfl⟩⟩, rfl⟩)
  refine mem_planePoints_iff.2 ⟨ψ, y, (Hom.isOpenEmbedding (ofRestrict M U)).injective ?_⟩
  rw [← ContinuousMap.comp_apply, ← Hom.toContinuousMap_comp, hψ]
  exact congrArg Subtype.val hy

/-- The framed plane without the origin. -/
def annulus : Surface.{0} true :=
  (plane.{0} true).restrict ⟨{x | complexCoordinate true x ≠ 0},
    isOpen_ne_fun (complexCoordinate true).continuous continuous_const⟩

namespace annulus

/-- The complex coordinate of the annulus. -/
def coordinate : C(annulus, ℂ) :=
  (complexCoordinate true).comp (Hom.toContinuousMap (ofRestrict _ _))

/-- The complex coordinate of the annulus is an open embedding. -/
theorem isOpenEmbedding_coordinate : IsOpenEmbedding coordinate :=
  (isHomeomorph_complexCoordinate true).isOpenEmbedding.comp
    (Hom.isOpenEmbedding (ofRestrict _ _))

/-- The values of the coordinate. -/
theorem range_coordinate : Set.range coordinate = {w | w ≠ 0} := by
  refine Set.Subset.antisymm (Set.range_subset_iff.2 fun x => x.2) fun w hw => ?_
  obtain ⟨x, rfl⟩ := (isHomeomorph_complexCoordinate true).surjective w
  exact ⟨⟨x, hw⟩, rfl⟩

/-- The annulus is a product of the circle and the line. -/
theorem exists_homeomorph :
    ∃ h : annulus ≃ₜ Circle × ℝ, ∀ x, (h x).2 = Real.log ‖coordinate x‖ := by
  let e : annulus ≃ₜ ({0}ᶜ : Set ℂ) :=
    isOpenEmbedding_coordinate.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr range_coordinate)
  let c : Metric.sphere (0 : ℂ) 1 ≃ₜ Circle := Homeomorph.refl Circle
  refine ⟨(e.trans (homeomorphUnitSphereProd ℂ)).trans
    (c.prodCongr Real.expOrderIso.symm.toHomeomorph), fun x => ?_⟩
  have h : (e x : ℂ) = coordinate x := rfl
  rw [← h, Real.log_of_pos (norm_pos_iff.2 (e x).2)]
  exact congrArg Real.expOrderIso.symm (Subtype.ext (homeomorphUnitSphereProd_apply_snd_coe ℂ _))

variable (W : Opens annulus)

/-- The complex coordinate of the points in an open subset of the annulus. -/
def pointCoordinate : C((annulus.restrict W).planePoints, ℂ) :=
  (coordinate.comp (Hom.toContinuousMap (ofRestrict _ W))).comp ⟨_, continuous_subtype_val⟩

/-- The coordinate is an embedding. -/
theorem isEmbedding_pointCoordinate : Topology.IsEmbedding (pointCoordinate W) :=
  (isOpenEmbedding_coordinate.isEmbedding.comp
    (Hom.isOpenEmbedding (ofRestrict _ W)).isEmbedding).comp Topology.IsEmbedding.subtypeVal

/-- All points lie in embedded planes. -/
theorem range_pointCoordinate : Set.range (pointCoordinate W) = coordinate '' W := by
  refine Set.Subset.antisymm (Set.range_subset_iff.2 fun x => ⟨x.1.1, x.1.2, rfl⟩) ?_
  rintro _ ⟨x, hx, rfl⟩
  have h : (plane.{0} true).planePoints = ⊤ :=
    planePoints_eq_top (IsDiskUnion.of_mem_models (Finset.mem_singleton_self ∅))
  exact ⟨⟨⟨x, hx⟩, mem_planePoints_restrict W (mem_planePoints_restrict _ (h ▸ trivial))⟩, rfl⟩

/-- Inclusions do not change the coordinate. -/
theorem pointCoordinate_planePointsMap {W W' : Opens annulus} (h : W ≤ W')
    (x : (annulus.restrict W).planePoints) :
    pointCoordinate W' (planePointsMap (annulus.homOfLE h) x) = pointCoordinate W x :=
  rfl

/-- A framed plane moves around the hole of the annulus by translations. -/
theorem exists_loop_of_planes (hW : ∀ x, x ∈ W) : ∃ r : ℝ, 0 < r ∧ r < 2 ∧
    ∃ e : C(stdSimplex ℝ (Fin 2), plane.{0} true ⟶ annulus.restrict W),
      e (stdSimplex.vertex 0) = e (stdSimplex.vertex 1) ∧ ∀ p (t : ℝ), t = 1 ∨ t = -1 →
        coordinate (Hom.toContinuousMap (e p ≫ ofRestrict _ W) (halfPoint true t)) =
          2 * Complex.exp (2 * Real.pi * Complex.I * p 1) + t * r := by
  obtain ⟨j, hj⟩ := exists_comp_eq_of_range_subset (ofRestrict annulus W) (𝟙 annulus)
    fun x _ => ⟨⟨x, hW x⟩, rfl⟩
  obtain ⟨r, h₀, h₂, e, he, h⟩ := Surface.exists_loop_of_planes
    ⟨{x | complexCoordinate true x ≠ 0}, _⟩ fun _ hx => hx
  refine ⟨r, h₀, h₂, ⟨fun p => e p ≫ j, (continuous_comp true _ _ _).comp
    (e.continuous.prodMk continuous_const)⟩, congrArg (· ≫ j) he, fun p t ht => ?_⟩
  have hp : (e p ≫ j) ≫ ofRestrict annulus W = e p :=
    (Category.assoc _ _ _).trans ((congrArg _ hj).trans (Category.comp_id _))
  exact (congrArg (fun f => coordinate (Hom.toContinuousMap f (halfPoint true t))) hp).trans
    (h p t ht)

/-- In a closed path of framed planes in the annulus the difference of the images of the points
`1 / 2` and `-1 / 2` has a closed logarithm. -/
theorem exists_log_sub (e : C(stdSimplex ℝ (Fin 2), plane.{0} true ⟶ annulus.restrict W))
    (he : e (stdSimplex.vertex 0) = e (stdSimplex.vertex 1)) :
    ∃ l : C(stdSimplex ℝ (Fin 2), ℂ), l (stdSimplex.vertex 0) = l (stdSimplex.vertex 1) ∧
      ∀ p, Complex.exp (l p) =
        coordinate (Hom.toContinuousMap (e p ≫ ofRestrict _ W) (halfPoint true 1)) -
          coordinate (Hom.toContinuousMap (e p ≫ ofRestrict _ W) (halfPoint true (-1))) :=
  Surface.exists_log_sub _ ⟨fun p => e p ≫ ofRestrict _ W, (continuous_comp true _ _ _).comp
    (e.continuous.prodMk continuous_const)⟩ (congrArg (· ≫ ofRestrict _ W) he)

end annulus

end FactorizationHomology.Surface

end
