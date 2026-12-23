/-
Injective images of open sets of space avoid the boundary.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Subdivision.Replacement
import Canon.Lemmas.Brouwer.InvarianceOfDomain

/-!
# Images of open sets in three-manifolds with boundary

By invariance of domain a map of an open set of a space of dimension three into a three-manifold
with boundary that is continuous and injective has no boundary point in its image.  So the
inside of a tetrahedron, and of a copy of a model ball, lies off the boundary.

## Main results

* `FieldTheoryResults.Orbifold.notMem_boundary_of_injOn`: the image avoids the boundary.
* `FieldTheoryResults.Orbifold.notMem_boundary_of_injOn_interior`: a copy of a subset of space.
* `FieldTheoryResults.Orbifold.notMem_boundary_of_injOn_simplex`: a copy of the simplex.
-/

open Function Set Module
open DefectTQFT DefectTQFT.TetraSystem
open scoped Manifold

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (2 + 1)) M]

/-- **A continuous injective image of an open set of space avoids the boundary.** -/
theorem notMem_boundary_of_injOn {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : finrank ℝ E = 2 + 1) {f : E → M} {U : Set E} (hU : IsOpen U)
    (hc : ContinuousOn f U) (hi : InjOn f U) {x : E} (hx : x ∈ U) :
    f x ∉ (𝓡∂ (2 + 1)).boundary M := by
  intro hb
  set e := extChartAt (𝓡∂ (2 + 1)) (f x)
  set V := U ∩ f ⁻¹' e.source
  have hV : IsOpen V := hc.isOpen_inter_preimage hU (isOpen_extChartAt_source (f x))
  have hopen : IsOpen ((fun z => e (f z)) '' V) :=
    Brouwer.isOpen_image_of_injOn_of_finrank_eq (hE.trans finrank_euclideanSpace_fin.symm) hV
      ((continuousOn_extChartAt (f x)).comp (hc.mono inter_subset_left) fun z hz => hz.2)
      fun a ha b hb h => hi ha.1 hb.1 (e.injOn ha.2 hb.2 h)
  have hint : (𝓡∂ (2 + 1)).IsInteriorPoint (f x) :=
    interior_maximal (by
      rintro _ ⟨z, hz, rfl⟩
      exact extChartAt_target_subset_range (f x) (e.map_source hz.2))
      hopen ⟨x, ⟨hx, mem_extChartAt_source _⟩, rfl⟩
  exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 hint hb

/-- **A copy of a subset of space** has none of its interior on the boundary. -/
theorem notMem_boundary_of_injOn_interior {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : finrank ℝ E = 2 + 1) {s : Set E} (g : C(s, M))
    (hi : ∀ a b : s, (a : E) ∈ interior s → (b : E) ∈ interior s → g a = g b → a = b) {x : s}
    (hx : (x : E) ∈ interior s) : g x ∉ (𝓡∂ (2 + 1)).boundary M := by
  classical
  let f : E → M := fun z => if h : z ∈ s then g ⟨z, h⟩ else g x
  have hf : ∀ a : s, f a = g a := fun a => dif_pos a.2
  rw [← hf]
  refine notMem_boundary_of_injOn hE isOpen_interior ?_ (fun a ha b hb h => ?_) hx
  · refine (continuousOn_iff_continuous_domRestrict.2 ?_).mono interior_subset
    exact g.continuous.congr fun a => (hf a).symm
  · rw [hf ⟨a, interior_subset ha⟩, hf ⟨b, interior_subset hb⟩] at h
    exact congrArg Subtype.val (hi _ _ ha hb h)

/-- **A copy of the simplex** has none of its inside on the boundary. -/
theorem notMem_boundary_of_injOn_simplex (g : C(stdSimplex ℝ (Fin 4), M))
    (hi : ∀ a b, (∀ j, a j ≠ 0) → (∀ j, b j ≠ 0) → g a = g b → a = b)
    {y : stdSimplex ℝ (Fin 4)} (hy : ∀ j, y j ≠ 0) : g y ∉ (𝓡∂ (2 + 1)).boundary M := by
  classical
  let f : ℝ × ℝ × ℝ → M := fun p =>
    if h : DualModel.bary p ∈ stdSimplex ℝ (Fin 4) then g ⟨_, h⟩ else g y
  have hf : ∀ {p} (hp : DualModel.bary p ∈ stdSimplex ℝ (Fin 4)), f p = g ⟨_, hp⟩ :=
    fun hp => dif_pos hp
  have hpos : ∀ {p}, p ∈ DualModel.openTetrahedron → ∀ j, DualModel.bary p j ≠ 0 :=
    fun hp j => (hp j).ne'
  let p : ℝ × ℝ × ℝ := ∑ i, y i • DualModel.vertex i
  have hp : DualModel.bary p = ⇑y := DualModel.bary_combination _ y.2.2
  have hpo : p ∈ DualModel.openTetrahedron := fun j => by
    rw [hp]
    exact (y.2.1 j).lt_of_ne (hy j).symm
  rw [show g y = f p from (congrArg g (Subtype.ext hp.symm)).trans
    (hf (openTetrahedron_mem_stdSimplex hpo)).symm]
  refine notMem_boundary_of_injOn (by simp) DualModel.isOpen_openTetrahedron ?_
    (fun a ha b hb h => ?_) hpo
  · refine continuousOn_iff_continuous_domRestrict.2 ?_
    refine (g.continuous.comp (Continuous.subtype_mk ?_
      fun a => openTetrahedron_mem_stdSimplex a.2)).congr
      fun a => (hf (openTetrahedron_mem_stdSimplex a.2)).symm
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp [DualModel.bary] <;> fun_prop
  · rw [hf (openTetrahedron_mem_stdSimplex ha), hf (openTetrahedron_mem_stdSimplex hb)] at h
    have e := congrArg Subtype.val (hi _ _ (hpos ha) (hpos hb) h)
    dsimp only at e
    rw [← DualModel.sum_bary_smul_vertex a, ← DualModel.sum_bary_smul_vertex b, e]

end FieldTheoryResults.Orbifold

end
