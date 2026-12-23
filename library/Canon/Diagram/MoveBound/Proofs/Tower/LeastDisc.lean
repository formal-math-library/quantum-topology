/-
A spanning disc of bounded weight.
-/
import Canon.Bridge.Proofs.NormalSurface.SpanningDisc
import Canon.Lemmas.Manifold3.Compressible
import Canon.Manifold3.TopologicalHaken.Proofs.OddDisc.ListRim
import Canon.Manifold3.TopologicalHaken.Proofs.OddDisc.RimComplete

/-!
# A spanning disc of bounded weight

A disc with odd rim leaves an odd pattern on the tetrahedra of a listed manifold.  Without
involutions in the fundamental group a least such pattern is a vertex of the normal coordinates,
so they are at most exponential in the number of tetrahedra, and the vertex is that of a normal
spanning disc.

## Main results

* `LowDimensionalTopology.Tower.exists_disc_off`: a normal spanning disc of bounded coordinates off marked
  lines.
-/

open Set Function Topology
open Canon Canon.TetraComplex NormalSurface NormalSurfaces NormalSurfaces.Haken

namespace LowDimensionalTopology.Tower

variable {d : ℕ × List (List ℕ)}

/-- The triangulation of a list has no more tetrahedra than the list. -/
theorem numTetrahedra_le (hd : Manifold3.IsTetrahedronList d) :
    (listTriangulation d).numTetrahedra ≤ (tetraList d).length := by
  classical
  refine le_trans (Finset.card_le_card (t := (tetraList d).toFinset.image memberNumbers)
    fun q hq => ?_) (Finset.card_image_le.trans (List.toFinset_card_le _))
  obtain ⟨l, hl, rfl⟩ := (mem_tets_listTriangulation hd).1 hq
  refine Finset.mem_image.2
    ⟨_, List.mem_toFinset.2 (mem_tetraList.2 ⟨l, hl, rfl⟩), Finset.filter_congr fun i _ => ?_⟩
  rw [mem_sortLabels]
  exact ⟨fun h => h.2, fun h => ⟨((hd l hl).2.2 _ h).2, h⟩⟩

/-- A disc with odd rim off marked lines of a listed manifold without involutions leaves a
vertex of the normal coordinates, at most exponential in the tetrahedra, whose pattern is a disc
with odd rim without points on the edges at the lines. -/
theorem exists_vertex_off (hd : Manifold3.IsTetrahedronList d)
    (hX : IsOrientableManifold 3 (Manifold3.tetrahedraSpace d))
    [ConnectedSpace (Manifold3.tetrahedraSpace d)]
    (hno : ∀ (x : Manifold3.tetrahedraSpace d)
      (g : FundamentalGroup (Manifold3.tetrahedraSpace d) x), g * g = 1 → g = 1)
    {z : List (ℕ × ℕ)} (hz : Subtype.val ⁻¹' avoidedLines (d.1 + 1) z ⊆
      manifoldBoundary 3 (Manifold3.tetrahedraSpace d))
    (h : HasOddRim (Manifold3.tetrahedraSpace d) (avoidedLines (d.1 + 1) z)) :
    ∃ (w : Fin (usedLabels d).length → Fin (usedLabels d).length → ZMod 2)
      (v : Finset (Fin (usedLabels d).length) → Finset (Fin (usedLabels d).length) → ℕ)
      (hv : (listTriangulation d).tetraComplex.IsAdmissible v),
      (∀ F, (listTriangulation d).tetraComplex.IsBoundaryTriangle F →
        ∀ a ∈ F, ∀ b ∈ F, ∀ e ∈ F, w a b + w b e = w a e) ∧
      (ofVector (isPseudoManifold_listTriangulation hX) hv).IsOddSpanning
        ((listTriangulation d).tetraComplex.capEdges w) ∧
      (ofVector (isPseudoManifold_listTriangulation hX) hv).IsConnected ∧
      (∀ e ∈ listAvoided d z,
        (ofVector (isPseudoManifold_listTriangulation hX) hv).count e = 0) ∧
      ∀ τ, Triangulation.onDiscTypes (T := listTriangulation d) v τ ≤
        2 ^ (7 * (listTriangulation d).numTetrahedra) := by
  classical
  have hK := isPseudoManifold_listTriangulation hX
  obtain ⟨ε, hε⟩ := (listTriangulation d).exists_isOrientation_of_injective hX continuous_id
    Function.injective_id
  obtain ⟨w, hw, P, hP, hoff⟩ := exists_oddPattern_listTriangulation_off hX.1 hz h
  obtain ⟨_, _, _, ha⟩ := exists_isDiscLabelling_listTriangulation hd hX
    fun x g hg χ => by rw [hno x g hg, map_one]
  obtain ⟨v, hv, hvv, -, hspan, hc, hvoff⟩ := exists_vertex_isOddSpanning_off hK hε ha
    (μ := (listTriangulation d).tetraComplex.capEdges w) (Z := listAvoided d z)
    (fun e he => ⟨(Finset.mem_filter.1 he).1, exists_boundary_of_mem_capEdges he⟩) ⟨P, hP, hoff⟩
  have hmin := Triangulation.isMinimalVertexSolution_onDiscTypes hK hv hvv hspan.1 hc
    (exists_boundary_incidence_of_countOn_capEdges hspan.2)
  exact ⟨w, v, hv, hw, hspan, hc, hvoff, fun τ => (hmin.le_two_pow_and_size_le _ τ).1⟩

/-- A disc with odd rim off marked lines of a listed manifold without involutions leaves a normal
spanning disc off them, of coordinates at most exponential in the tetrahedra. -/
theorem exists_disc_off (hd : Manifold3.IsTetrahedronList d)
    (hX : IsOrientableManifold 3 (Manifold3.tetrahedraSpace d))
    [ConnectedSpace (Manifold3.tetrahedraSpace d)]
    (hno : ∀ (x : Manifold3.tetrahedraSpace d)
      (g : FundamentalGroup (Manifold3.tetrahedraSpace d) x), g * g = 1 → g = 1)
    {z : List (ℕ × ℕ)} (hz : Subtype.val ⁻¹' avoidedLines (d.1 + 1) z ⊆
      manifoldBoundary 3 (Manifold3.tetrahedraSpace d))
    (h : HasOddRim (Manifold3.tetrahedraSpace d) (avoidedLines (d.1 + 1) z)) :
    ∃ (D : Set (Manifold3.tetrahedraSpace d)) (v : (listTriangulation d).NormalDiscType → ℕ),
      IsSpanningDisc D ∧ (listTriangulation d).IsNormalSurfaceWithCoordinates D v ∧
      (∀ τ, v τ ≤ 2 ^ (7 * (tetraList d).length)) ∧
      ∀ p ∈ D, (p : Fin (d.1 + 1) → ℝ) ∉ avoidedLines (d.1 + 1) z := by
  classical
  obtain ⟨w, v, hv, hw, hspan, hc, hoff, hbound⟩ := exists_vertex_off hd hX hno hz h
  have := compactSpace_tetrahedraSpace (d := d)
  obtain ⟨θ, hθ, h0, hroot⟩ := exists_root_of_boundaryCocycle (T := listTriangulation d) hX hX.1 hw
  obtain ⟨D, hD, hDv⟩ := Triangulation.exists_normal_disc hX.1
    (isPseudoManifold_listTriangulation hX) hθ h0 hroot v hv hspan hc
  exact ⟨D, _, hD, hDv, fun τ => (hbound τ).trans
      (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul le_rfl (numTetrahedra_le hd))),
    fun p hp => notMem_avoidedLines_of_normalSurface hd hoff hDv hp⟩

end LowDimensionalTopology.Tower
