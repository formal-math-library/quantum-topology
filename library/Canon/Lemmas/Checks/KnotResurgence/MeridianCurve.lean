/-
Meridian loops from arbitrary simple normal curves.
-/
import Canon.Lemmas.ComparisonTheorems.IdealTriangulation.Boundary
import Canon.Lemmas.Checks.KnotResurgence.StraightenedLoop
import Canon.Lemmas.Knot.TubeExteriorBoundary
import Canon.Lemmas.KnotResurgence.MeridianDisc
import Canon.Lemmas.KnotResurgence.StraightenedCurve

/-!
# Meridian loops from arbitrary simple normal curves

A meridian loop is defined by a simple closed curve that is straight in every truncation triangle.
Any simple closed curve in general position with the triangles will do: made straight, it is
homotopic to the old one on the boundary torus, so it has the same winding numbers.

## Main results

* `Knot.Tube.isMeridianLoop_iff_of_cutsOff`: every curve that cuts off the corners of a loop decides
  whether the loop is a meridian loop.
* `Knot.Tube.isMeridianLoop_iff_cutsOff`: meridian loops are the loops of the meridian curves.
-/

noncomputable section

open Metric Set Surface TuraevViro TuraevViro.GluedTetrahedra
open scoped Manifold unitInterval

namespace Knot.Tube

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (N : Tube K)
  {T : GluedTetrahedra ↥N.exterior} (hT : ∀ t a, T.ideal t a) {L : T.CuspLoop}
include hT

/-- The truncation triangles lie on the boundary torus. -/
theorem mem_boundaryTorus_of_apply_eq {t : T.Tet} (v : truncatedTetrahedron (T.ideal t)) {a : Fin 4}
    (ha : v.1 a = 2 / 3) : (T.homeo (Quot.mk _ ⟨t, v⟩)).1 ∈ N.boundaryTorus 0 := by
  -- the segment from `v` to the middle of the triangle
  let c (s : I) (b : Fin 4) : ℝ := (1 - s) * v.1 b + s * if b = a then 2 / 3 else 1 / 9
  have hc₁ (s : I) (b : Fin 4) : s * (1 / 9) ≤ c s b := by
    have h := mul_nonneg (sub_nonneg.2 s.2.2) (v.2.1.1 b)
    have h' := s.2.1
    simp only [c]
    split_ifs <;> linarith
  have hc₂ (s : I) (b : Fin 4) : c s b ≤ 2 / 3 := by
    have h := mul_le_mul_of_nonneg_left (v.2.2 b (hT t b)) (sub_nonneg.2 s.2.2)
    have h' := s.2.1
    simp only [c]
    split_ifs <;> linarith
  have hc (s : I) : c s ∈ truncatedTetrahedron (T.ideal t) := by
    refine ⟨⟨fun b => (mul_nonneg s.2.1 (by norm_num)).trans (hc₁ s b), ?_⟩, fun b _ => hc₂ s b⟩
    have h : ∑ b : Fin 4, (if b = a then 2 / 3 else 1 / 9 : ℝ) = 1 := by
      fin_cases a <;> simp [Fin.sum_univ_four] <;> norm_num
    simp only [c, Finset.sum_add_distrib, ← Finset.mul_sum, h, v.2.1.2]
    ring
  let f : I → N.exterior := fun s => T.homeo (Quot.mk _ ⟨t, c s, hc s⟩)
  have hf : Continuous f := T.homeo.continuous.comp (continuous_quot_mk.comp
    (continuous_sigmaMk.comp (Continuous.subtype_mk (by fun_prop) _)))
  have h : {0}ᶜ ⊆ f ⁻¹' (Subtype.val ⁻¹' N.boundaryTorus 0) := fun s hs => by
    obtain ⟨Φ, hΦ, h0⟩ := ComparisonTheorems.IdealTriangulation.exists_chart_of_forall_ne_zero T hT
      ⟨c s, hc s⟩ (a := a) fun b _ => ne_of_gt <| lt_of_lt_of_le
        (mul_pos (unitInterval.pos_iff_ne_zero.2 hs) (by norm_num)) (hc₁ s b)
    rw [← N.boundary_exterior_knot]
    exact (TopManifold.mem_boundary_iff_of_mem_source Φ hΦ).2 (h0.2 ⟨a, by simp [c, ha]; ring⟩)
  have h0 : f 0 = T.homeo (Quot.mk _ ⟨t, v⟩) := by simp [f, c]
  have hN : IsClosed (N.boundaryTorus 0) := by
    rw [← N.solidTorusMap_image_sphere]
    exact (N.isClosedEmbedding_solidTorusMap 0).isClosedMap _
      (isClosed_eq (by fun_prop) continuous_const)
  rw [← h0]
  exact (hN.preimage (continuous_subtype_val.comp hf)).closure_subset_iff.2 h
    (dense_compl_singleton 0 0)

/-- Two simple curves of a loop have the same winding numbers. -/
theorem hasWinding_iff_of_isSimpleRealization {x y : ↥N.exterior} {γ : Path x x} {δ : Path y y}
    (hγ : L.IsSimpleRealization γ) (hδ : L.IsSimpleRealization δ) (p q : ℤ) :
    N.HasWinding (γ.map continuous_subtype_val) p q ↔
      N.HasWinding (δ.map continuous_subtype_val) p q := by
  have key {x : ↥N.exterior} {γ : Path x x} (h : L.IsSimpleRealization γ) :
      ∃ (y : ↥N.exterior) (δ : Path y y), L.IsRealization δ ∧
        (N.HasWinding (δ.map continuous_subtype_val) p q ↔
          N.HasWinding (γ.map continuous_subtype_val) p q) := by
    obtain ⟨c, hc⟩ := Published3.exists_circlePath_eq (γ := γ.toContinuousMap)
      (γ.source.trans γ.target.symm)
    have hc' (s : I) : c (Circle.exp (2 * Real.pi * s)) = γ s := congr($hc s)
    obtain ⟨y, δ, d, hδ, hd, ⟨H⟩⟩ :=
      SpineCalculus.Peripheral.exists_isRealization_homotopicWith h hc'
    have hb (p : I × Circle) : (H p).1 ∈ N.boundaryTorus 0 := by
      obtain ⟨_, t, v, a, -, -, hv, e⟩ := H.prop p.1 p.2
      exact e ▸ N.mem_boundaryTorus_of_apply_eq hT v hv
    exact ⟨y, δ, hδ, N.hasWinding_congr ⟨fun p => ⟨_, hb p⟩, by fun_prop⟩
      (fun s => congrArg Subtype.val ((H.apply_zero _).trans (hd s)))
      (fun s => congrArg Subtype.val ((H.apply_one _).trans (hc' s))) p q⟩
  obtain ⟨y₁, γ₁, h₁, e₁⟩ := key hγ
  obtain ⟨y₂, γ₂, h₂, e₂⟩ := key hδ
  have h (s : I) : γ₁ s = γ₂ s := by
    obtain ⟨i, s, rfl⟩ := CuspLoop.exists_time_eq L s
    exact (Path.extend_apply _ _).symm.trans (((h₁ i s).trans (h₂ i s).symm).trans
      (Path.extend_apply _ _))
  obtain rfl : y₁ = y₂ := by simpa using h 0
  obtain rfl : γ₁ = γ₂ := Path.ext (funext h)
  exact e₁.symm.trans e₂

/-- **Every curve decides.**  Let the simple closed curve `γ` cut off the corners of a cusp loop of
an ideally triangulated knot exterior; it need not be straight in the triangles.  The loop is a
meridian loop exactly if `γ` bounds a disc in the solid torus `N(K)` and none on `∂N(K)`. -/
theorem isMeridianLoop_iff_of_cutsOff {x : ↥N.exterior} {γ : Path x x}
    (hγ : InjOn γ {s | (s : ℝ) < 1}) (h : Checks.KnotResurgence.CutsOff T γ L.n L.step) :
    N.IsMeridianLoop T L ↔ BoundsDisk {y : ↥N.closedTube | ∃ s, (γ s).1 = y.1} ∧
      ¬ BoundsDisk {y : ↥(N.boundaryTorus 0) | ∃ s, (γ s).1 = y.1} := by
  obtain ⟨y, δ, H, hδ, h₀, h₁, -, hH⟩ :=
    Checks.KnotResurgence.exists_isSimpleRealization_homotopy hγ h
  have hb (p : I × Circle) : (H p).1 ∈ N.boundaryTorus 0 := by
    obtain ⟨t, v, a, -, -, hv, -, e⟩ := hH p
    exact e ▸ N.mem_boundaryTorus_of_apply_eq hT v hv
  have hw (p q : ℤ) := N.hasWinding_congr (γ := γ.map continuous_subtype_val)
    (δ := δ.map continuous_subtype_val) ⟨fun p => ⟨_, hb p⟩, by fun_prop⟩
    (fun s => congrArg Subtype.val (h₀ s)) (fun s => congrArg Subtype.val (h₁ s)) p q
  have hγb (s : I) : (γ s).1 ∈ N.boundaryTorus 0 := h₀ s ▸ hb _
  have hd := N.isMeridianPath_iff_boundsDisk hγ
  rw [and_iff_right hγb] at hd
  refine ⟨fun ⟨z, ε, hε, hm⟩ => hd.1 (hm.imp ?_ ?_), fun h =>
    ⟨y, δ, hδ, (hd.2 h).imp (hw _ _).1 (hw _ _).1⟩⟩
  all_goals exact fun h => (hw _ _).2 ((N.hasWinding_iff_of_isSimpleRealization hT hε hδ _ _).1 h)

variable (L) in
/-- **Meridian loops are the loops of simple normal curves that represent the meridian.** A cusp
loop of an ideally triangulated knot exterior is a meridian loop exactly if some simple closed curve
cuts off its corners, lies on the boundary torus `∂N(K)` and bounds a disc in the solid torus `N(K)`
but none on `∂N(K)`.  The curve need not be straight in the triangles. -/
theorem isMeridianLoop_iff_cutsOff :
    N.IsMeridianLoop T L ↔ ∃ (x : ↥N.exterior) (γ : Path x x), InjOn γ {s | (s : ℝ) < 1} ∧
      Checks.KnotResurgence.CutsOff T γ L.n L.step ∧
      (∀ s, (γ s).1 ∈ N.boundaryTorus 0) ∧ BoundsDisk {y : ↥N.closedTube | ∃ s, (γ s).1 = y.1} ∧
        ¬ BoundsDisk {y : ↥(N.boundaryTorus 0) | ∃ s, (γ s).1 = y.1} :=
  ⟨fun ⟨x, γ, h, hm⟩ => ⟨x, γ, h.1, Checks.KnotResurgence.cutsOff_of_isSimpleRealization h,
    (N.isMeridianPath_iff_boundsDisk h.1).1 hm⟩,
    fun ⟨_, _, hγ, h, _, hd⟩ => (N.isMeridianLoop_iff_of_cutsOff hT hγ h).2 hd⟩

end Knot.Tube

end
