/-
A compressible boundary has a flat essential disc of bounded numbers.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.CompressingDisc.UpstairsDisc
import Canon.Diagram.MoveBound.Proofs.Tower.FlatNumbers

/-!
# A compressing disc of bounded numbers

A closed curve of the boundary of a listed manifold off marked lines that dies in the manifold
and not in the boundary leaves a disc with odd rim off the lines in the list or in a listed double
cover.  Either gives a normal spanning disc below of coordinates at most exponential in the
tetrahedra, and its flat surface is an essential disc that misses the marked lines.

## Main results

* `LowDimensionalTopology.Tower.exists_spanning_disc_off`: the spanning disc.
* `LowDimensionalTopology.Tower.exists_bounded_flat_disc`: its flat surface, with the same supports.
* `LowDimensionalTopology.Tower.exists_bounded_compressing_disc`: the disc.
-/

open Set Topology
open Canon Canon.TriangleSurface Manifold3
open NormalSurface NormalSurfaces NormalSurfaces.Haken
open NormalSurfaces.Retriangulate NormalSurfaces.Haken.Hierarchy

namespace LowDimensionalTopology.Tower

variable {d : ℕ × List (List ℕ)} {z : List (ℕ × ℕ)}

/-- A normal spanning disc of bounded coordinates is carried, keeping the supports, to a flat
essential disc of bounded numbers. -/
theorem exists_bounded_flat_disc (hd : IsTetrahedronList d)
    (hX : IsOrientableManifold 3 (tetrahedraSpace d)) {D : Set (tetrahedraSpace d)}
    {v : (listTriangulation d).NormalDiscType → ℕ} (hD : IsSpanningDisc D)
    (hDv : (listTriangulation d).IsNormalSurfaceWithCoordinates D v)
    (hbound : ∀ τ, v τ ≤ 2 ^ (15 * (tetraList d).length + 9)) :
    ∃ (V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1))
      (y : Fin (tetraList d).length × Fin 10 → ℕ) (φ : tetrahedraSpace d ≃ₜ tetrahedraSpace d),
      (∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b) ∧
      IsLabelledNumbers V y ∧ (∀ i, y i ≤ 2 ^ (20 * ((tetraList d).length + 1))) ∧
      IsEssentialDisc (flatSet V y) ∧
      (∀ x w, (φ x : Fin (d.1 + 1) → ℝ) w = 0 ↔ (x : Fin (d.1 + 1) → ℝ) w = 0) ∧
      flatSet V y = φ '' D := by
  obtain ⟨V, y, φ, hV, hy, hle, hsupp, hflat⟩ := exists_bounded_flat_of_normal hd hX hDv hbound
  have himg : flatSet V y = φ '' D := by
    ext p
    rw [← Subtype.val_injective.mem_set_image (s := φ '' D), hflat]
    simp only [mem_iUnion, mem_image, flatSet, mem_ofPred_eq]
  refine ⟨V, y, φ, hV, hy, fun i => (hle i).trans ?_,
    himg ▸ (isEssentialDisc_image_iff φ).2 hD.isEssentialDisc, hsupp, himg⟩
  calc 16 * 2 ^ (15 * (tetraList d).length + 9) = 2 ^ (15 * (tetraList d).length + 13) := by ring
    _ ≤ 2 ^ (20 * ((tetraList d).length + 1)) := Nat.pow_le_pow_right two_pos (by omega)

open scoped Classical in
/-- **A spanning disc of bounded coordinates.**  Without involutions in the fundamental group, a
closed curve of the boundary off marked lines that is null-homotopic in the manifold and not in
the boundary gives a normal spanning disc off the marked lines, of coordinates at most exponential
in the tetrahedra. -/
theorem exists_spanning_disc_off (hd : IsTetrahedronList d)
    (hX : IsOrientableManifold 3 (tetrahedraSpace d)) [ConnectedSpace (tetrahedraSpace d)]
    (hno : ∀ (x : tetrahedraSpace d) (g : FundamentalGroup (tetrahedraSpace d) x),
      g * g = 1 → g = 1)
    (hz : Subtype.val ⁻¹' avoidedLines (d.1 + 1) z ⊆ manifoldBoundary 3 (tetrahedraSpace d))
    {γ : C(Circle, manifoldBoundary 3 (tetrahedraSpace d))}
    (hγz : ∀ t, ((γ t).1 : Fin (d.1 + 1) → ℝ) ∉ avoidedLines (d.1 + 1) z)
    (hγ : ¬ γ.Nullhomotopic)
    (hnull : ((⟨Subtype.val, continuous_subtype_val⟩ :
      C(manifoldBoundary 3 (tetrahedraSpace d), tetrahedraSpace d)).comp γ).Nullhomotopic) :
    ∃ (D : Set (tetrahedraSpace d)) (v : (listTriangulation d).NormalDiscType → ℕ),
      IsSpanningDisc D ∧ (listTriangulation d).IsNormalSurfaceWithCoordinates D v ∧
      (∀ τ, v τ ≤ 2 ^ (15 * (tetraList d).length + 9)) ∧
      ∀ p ∈ D, (p : Fin (d.1 + 1) → ℝ) ∉ avoidedLines (d.1 + 1) z := by
  set m := (tetraList d).length with hm
  rcases exists_hasOddRim_or_class_off hd hX hγz hγ hnull with h | ⟨c, hc, hne, hall⟩
  · obtain ⟨D, v, hD, hDv, hbound, hoff⟩ := exists_disc_off hd hX hno hz h
    exact ⟨D, v, hD, hDv, fun τ => (hbound τ).trans (Nat.pow_le_pow_right two_pos (by omega)), hoff⟩
  have := hX.1.locallyPathConnectedSpace
  have : PathConnectedSpace (tetrahedraSpace d) := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  obtain ⟨x⟩ := (inferInstance : Nonempty (tetrahedraSpace d))
  obtain ⟨s₀, hs₀, hbit⟩ := exists_bitVector_eq hd hc
  have hs₀' := (List.mem_filter.1 hs₀).2
  have hon : ∀ t ∈ boundaryTriangles (topFaces (finite_faces_spanComplex (F := memberSets d)) 3),
      ∀ a ∈ t, ∀ b ∈ t, bitVector d s₀ a b = c a b := fun t ht a ha b hb =>
    have htV := subset_unitVertices t ((mem_boundaryTriangles_topFaces _).1 ht).1
    hbit a (htV ha) b (htV hb)
  have hagree : ∀ γ : Path x x, (∀ t, γ t ∈ (univ : Set (tetrahedraSpace d))) →
      sheetHom hs₀' x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
        (sheetTransport hs₀').toFun γ := fun γ _ => sheetHom_mk hs₀' γ
  have hU := pathConnectedSpace_iff_univ.1 ‹PathConnectedSpace (tetrahedraSpace d)›
  obtain ⟨s, hs, hconn, hcov, hclass⟩ := exists_cover_of_hom hd
    (ne_one_of_class hd hX.1 hs₀' hon hne hU (mem_univ x) (subset_univ _) hagree)
  obtain ⟨φ, hφ⟩ := hclass hs₀' hX.1 hU (mem_univ x) (subset_univ _) hagree
  have hs' := (List.mem_filter.1 hs).2
  obtain ⟨D, v, hD, hDv, hbound, hoff⟩ := exists_disc_off_below hd hX hs'
    (fun y g hg => by
      obtain ⟨F, hF, -⟩ := hcov y
      exact hF (((hno x (F g) (by rw [← map_mul, hg, map_one]))).trans (map_one F).symm))
    (fun y hy => by
      obtain ⟨p, hp, -, hlines⟩ := exists_isCoveringMap_openRim (z := z) hd hs'
      rw [manifoldBoundary_eq_preimage (n := 3) hp]
      exact hz ((hlines y).1 hy))
    (hall s hs' ⟨φ, fun t ht a ha b hb => (hφ t ht a ha b hb).trans (by rw [hon t ht a ha b hb])⟩)
  refine ⟨D, v, hD, hDv, fun τ => (hbound τ).trans ?_, hoff⟩
  calc 384 * m * 2 ^ (14 * m) ≤ 2 ^ 9 * 2 ^ m * 2 ^ (14 * m) :=
        Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) Nat.lt_two_pow_self.le) le_rfl
    _ = 2 ^ (15 * m + 9) := by ring

/-- **A compressing disc of bounded numbers.**  Without involutions in the fundamental group, a
closed curve of the boundary off marked lines that is null-homotopic in the manifold and not in
the boundary gives flat numbers, at most exponential in the tetrahedra, whose surface is an
essential disc off the marked lines. -/
theorem exists_bounded_compressing_disc (hd : IsTetrahedronList d)
    (hX : IsOrientableManifold 3 (tetrahedraSpace d)) [ConnectedSpace (tetrahedraSpace d)]
    (hno : ∀ (x : tetrahedraSpace d) (g : FundamentalGroup (tetrahedraSpace d) x),
      g * g = 1 → g = 1)
    (hz : Subtype.val ⁻¹' avoidedLines (d.1 + 1) z ⊆ manifoldBoundary 3 (tetrahedraSpace d))
    {γ : C(Circle, manifoldBoundary 3 (tetrahedraSpace d))}
    (hγz : ∀ t, ((γ t).1 : Fin (d.1 + 1) → ℝ) ∉ avoidedLines (d.1 + 1) z)
    (hγ : ¬ γ.Nullhomotopic)
    (hnull : ((⟨Subtype.val, continuous_subtype_val⟩ :
      C(manifoldBoundary 3 (tetrahedraSpace d), tetrahedraSpace d)).comp γ).Nullhomotopic) :
    ∃ (V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1))
      (y : Fin (tetraList d).length × Fin 10 → ℕ),
      (∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b) ∧
      IsLabelledNumbers V y ∧ (∀ i, y i ≤ 2 ^ (20 * ((tetraList d).length + 1))) ∧
      IsEssentialDisc (flatSet V y) ∧
      ∀ p ∈ flatSet V y, (p : Fin (d.1 + 1) → ℝ) ∉ avoidedLines (d.1 + 1) z := by
  obtain ⟨D, v, hD, hDv, hbound, hoff⟩ := exists_spanning_disc_off hd hX hno hz hγz hγ hnull
  obtain ⟨V, y, φ, hV, hy, hle, hess, hsupp, himg⟩ := exists_bounded_flat_disc hd hX hD hDv hbound
  refine ⟨V, y, hV, hy, hle, hess, ?_⟩
  rw [himg]
  rintro _ ⟨x, hx, rfl⟩ ⟨q, hq, hline⟩
  exact hoff x hx ⟨q, hq, fun w hw => hline w fun h => hw ((hsupp x w).1 h)⟩

end LowDimensionalTopology.Tower
