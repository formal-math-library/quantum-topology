/-
Neighbourhoods of the coupons along the dual of a triangulation.
-/
import Canon.DefectTQFT.Orbifold.DualGraph.Picture
import Canon.Lemmas.FurtherNotions.Proofs.DualGraph.Along.Tetrahedra
import Canon.Lemmas.RibbonGraph.Juxtaposition
import Canon.Lemmas.RibbonGraph.OpenCube

/-!
# Neighbourhoods of the coupons along the dual of a triangulation

## Main results

* `DefectTQFT.exists_couponRegion`: a coupon along the dual of a triangulation has a neighbourhood
  in its tetrahedron.
-/

open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set
open FieldTheoryResults.Orbifold.Dual
open scoped Manifold

noncomputable section

universe v u

namespace DefectTQFT

/-- The points of a tetrahedron near its centre, in the middle plane of the cube, lie inside. -/
theorem pos_of_inCube_eq {ε : ℤˣ} {l : Fin 4 → ℝ} (hl : ∑ j, l j = 1) {a b : ℝ}
    (h : inCube ε l = (a, b, 0)) (hab : |a| + |b| < 1) (j : Fin 4) : 0 < l j := by
  simp only [inCube, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  rw [Fin.sum_univ_four] at hl
  obtain ⟨ha, ha'⟩ := abs_le.1 (le_refl |a|)
  obtain ⟨hb, hb'⟩ := abs_le.1 (le_refl |b|)
  obtain rfl | rfl := Int.units_eq_one_or ε <;> simp at h2 <;> fin_cases j <;> simp <;> linarith

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DGGPR.DecoratedSurface C} {W : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
  {t : BordismTriangulation W τ τ'} {G : DGGPR.CobordismGraph (S := S) (S' := S') W}
  {line : Fin G.diagram.graph.ribbons → t.toTriangulation.Simplex 2}
  {point : Fin G.diagram.graph.coupons → t.toTriangulation.Simplex 3}

/-- **A coupon along the dual of a triangulation** has a neighbourhood in its tetrahedron. -/
theorem exists_couponRegion (hG : IsAlongDual t G line point) (h : G.nhd.Nonempty)
    (c : Fin G.diagram.graph.coupons) :
    ∃ O, IsOpen O ∧ O ⊆ G.nhd ∩ openCube ∧ (∀ q ∈ unitSquare, G.diagram.plaque c q ∈ O) ∧
      ∀ p ∈ O, G.chart h p ∈ t.toTriangulation.simplex (point c).1 := by
  obtain ⟨φ, r, -, hφ, ⟨hr, hr'⟩, -, hplaque, -⟩ := hG
  let T := TriangulationB.ofHomeomorph t.toTriangulation.complex φ
  let s : T.Simplex 3 := point c
  refine ⟨G.nhd ∩ G.chart h ⁻¹' cellInterior s ∩ openCube,
    ((G.contMDiffOn_chart h).continuousOn.isOpen_inter_preimage G.isOpen_nhd
      (isOpen_cellInterior s)).inter isOpen_openCube, fun p hp => ⟨hp.1.1, hp.2⟩, fun q hq => ?_,
    fun p hp => ?_⟩
  · obtain ⟨hs, hi⟩ := hplaque h c q hq
    have hsum := sum_coordinates_eq_one (s := s) hs
    have hq' := G.diagram.plaque_mem_openCube c q hq
    refine ⟨⟨G.support_subset_nhd ⟨G.diagram.plaque_mem_support c hq, hq'⟩, fun j => ?_⟩, hq'⟩
    obtain ⟨⟨h1, h1'⟩, h2, h2'⟩ := hq
    refine pos_of_inCube_eq hsum hi ?_ j
    have h3 : |2 * r * (2 * q.1 - 1)| ≤ 2 * r := by
      rw [abs_mul, abs_of_pos (by linarith : 0 < 2 * r)]
      exact mul_le_of_le_one_right (by linarith) (abs_le.2 ⟨by linarith, by linarith⟩)
    have h4 : |r * (2 * q.2 - 1)| ≤ r := by
      rw [abs_mul, abs_of_pos hr]
      exact mul_le_of_le_one_right hr.le (abs_le.2 ⟨by linarith, by linarith⟩)
    linarith
  · rw [← FurtherNotions.DualGraph.simplex_ofHomeomorph φ hφ]
    exact cellInterior_subset s hp.1.2

end DefectTQFT

end
