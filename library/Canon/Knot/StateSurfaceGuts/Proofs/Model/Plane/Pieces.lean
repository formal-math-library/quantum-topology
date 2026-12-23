/-
The pieces of a cut along the white discs.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.Balls
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.LowerPieces
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.Pockets
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.Slabs
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.System

/-!
# The pieces over the body and outside it

Off the boundary a piece of a cut-open exterior, cut along the white discs, misses the frontier of
the body under their middle level, which lies in the surface, in the tubes and in that level. So
it is over the body or outside it, and in both cases its loops die off the surface: every piece
is a ball.

## Main results

* `SkeinStructure.StateSurface.BoxSystem.piece_over_underBody_or_outside`
* `SkeinStructure.StateSurface.BoxSystem.nonempty_homeomorph_closedBall_piece`
-/

open Set Filter Topology Metric Manifold3
open scoped Manifold

noncomputable section

namespace SkeinStructure.StateSurface.BoxSystem

open Diagram Diagram.PlaneDiagram SkeinStructure.Guts.BoxLeaf

variable {n : ℕ} {D : PlaneDiagram n} (X : BoxSystem D) (S : X.StateDiscs)
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {r R : ℝ}

/-- The closed tubes of the undercrossing arcs miss the interior of the exterior. -/
theorem plug_notMem_nhds (hr : r ∈ Ioo 0 outer)
    (hround : ∀ (x : D.crossings) (p : ℝ) (ζ : ℂ), |p| ≤ 1 / 2 → ‖ζ + 1‖ ≤ 1 / 2 →
      (Knot.stereoInv (X.sectionPoint (1 / 4) x p ζ) ∈ E ↔ r ≤ ‖ζ + 1‖))
    {P : EuclideanSpace ℝ (Fin 3)} (hP : P ∈ X.plugs r) : E ∉ 𝓝 (Knot.stereoInv P) := by
  obtain ⟨x, p, ζ, hp, hζ, rfl⟩ := hP
  intro hnhd
  let f : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun t =>
    Knot.stereoInv (X.sectionPoint (1 / 4) x p (-1 + (t : ℂ) * (ζ + 1)))
  have hf : Continuous f := by
    unfold f BoxSystem.sectionPoint
    refine Knot.continuous_stereoInv.comp (liftHomeo.continuous.comp (Continuous.prodMk ?_ ?_))
    · exact (X.continuous_box x).comp (by fun_prop)
    · fun_prop
  have hf1 : f 1 = Knot.stereoInv (X.sectionPoint (1 / 4) x p ζ) := by
    simp [f]
  have hev : ∀ᶠ t in 𝓝[<] (1 : ℝ), f t ∈ E :=
    mem_nhdsWithin_of_mem_nhds (hf.continuousAt.preimage_mem_nhds (hf1.symm ▸ hnhd))
  obtain ⟨t, ht, ht1, ht0⟩ := (hev.and (Ioo_mem_nhdsLT zero_lt_one)).exists.imp
    fun t ⟨h, h'⟩ => (⟨h, h'.2, h'.1⟩ : f t ∈ E ∧ t < 1 ∧ 0 < t)
  have hn : ‖(-1 + (t : ℂ) * (ζ + 1)) + 1‖ = t * ‖ζ + 1‖ := by
    rw [show (-1 + (t : ℂ) * (ζ + 1)) + 1 = (t : ℂ) * (ζ + 1) by ring, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ht0.le]
  have hlt : t * ‖ζ + 1‖ < r := by nlinarith [norm_nonneg (ζ + 1), hr.1]
  have h2 : t * ‖ζ + 1‖ ≤ 1 / 2 := by
    have := hr.2
    simp only [outer] at this
    linarith
  have := (hround x p _ hp (by rw [hn]; exact h2)).1 ht
  rw [hn] at this
  linarith

variable {Y : Type} [TopologicalSpace Y] {π : Y → E} {m : ℕ}
  {s : Fin m → closedBall (0 : ℂ) 1 × ℝ → Y}

/-- **Off the boundary a piece is over the body of the middle level or outside it.** -/
theorem piece_over_underBody_or_outside
    (hE : L.toSphere.IsExteriorAdaptedTo (Knot.stereoInv '' S.canSurface (1 / 4) one_pos) E)
    (hround : ∀ (x : D.crossings) (p : ℝ) (ζ : ℂ), |p| ≤ 1 / 2 → ‖ζ + 1‖ ≤ 1 / 2 →
      (Knot.stereoInv (X.sectionPoint (1 / 4) x p ζ) ∈ E ↔ r ≤ ‖ζ + 1‖))
    (hπ : IsCutAlongSurface (Subtype.val ⁻¹' (Knot.stereoInv '' S.canSurface (1 / 4) one_pos)) π)
    (hr : r ∈ Ioo 0 outer)
    (hfr : frontier (X.underBody r R 0) ⊆
      S.canSurface (1 / 4) one_pos ∪ X.plugs r ∪ ⋃ K, ⋃ (_ : X.IsFace K), X.levelSet K r R 0)
    (hs : ∀ i, IsOpenEmbedding (s i))
    (hd : Pairwise fun i j => Disjoint (range (s i)) (range (s j)))
    (hlev : ∀ K, X.IsFace K → Knot.stereoInv '' X.levelSet K r R 0 ⊆
      (fun v => (π v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) '' ⋃ i, s i '' {q | q.2 = 0})
    {x : Y} (hx : ∀ j, x ∉ s j '' {q | q.2 ∈ Ioo (-1 : ℝ) 1}) :
    (∀ v ∈ connectedComponentIn {v | ∀ j, v ∉ s j '' {q | q.2 ∈ Ioo (-1 : ℝ) 1}} x,
        v ∉ TopManifold.boundary 3 Y →
          (π v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈
            Knot.stereoInv '' X.underBody r R 0) ∨
      ∀ v ∈ connectedComponentIn {v | ∀ j, v ∉ s j '' {q | q.2 ∈ Ioo (-1 : ℝ) 1}} x,
        v ∉ TopManifold.boundary 3 Y →
          (π v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∉ Knot.stereoInv '' (
            S.canSurface (1 / 4) one_pos ∪ X.underBody r R 0 ∪ X.plugs r) := by
  obtain ⟨hcpt, hY, hc, -, hinj, hsub, -, -⟩ := id hπ
  set F := S.canSurface (1 / 4) one_pos
  set A := connectedComponentIn {v | ∀ j, v ∉ s j '' {q | q.2 ∈ Ioo (-1 : ℝ) 1}} x with hA
  set f : Y → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun v => π v
  set B := Knot.stereoInv '' X.underBody r R 0
  have hM := isTopologicalManifold_exterior hE
  have := hM.t2Space
  have hFc : IsClosed (Subtype.val ⁻¹' (Knot.stereoInv '' F) : Set E) :=
    (((S.isCompact_canSurface one_pos).image Knot.continuous_stereoInv).isClosed).preimage
      continuous_subtype_val
  have hoff : ∀ v ∉ TopManifold.boundary 3 Y, f v ∉ Knot.stereoInv '' F ∧ E ∈ 𝓝 (f v) := by
    intro v hv
    rw [IsCutAlongSurface.boundary_eq hFc hπ, mem_union, not_or] at hv
    exact ⟨hv.1, mem_interior_iff_mem_nhds.1
      (not_not.1 ((mem_boundary_exterior_iff hE _).not.1 hv.2))⟩
  have hplug : ∀ v ∉ TopManifold.boundary 3 Y, f v ∉ Knot.stereoInv '' X.plugs r := by
    rintro v hv ⟨P, hP, hPv⟩
    exact X.plug_notMem_nhds hr hround hP (hPv ▸ (hoff v hv).2)
  -- off the boundary the piece is connected
  obtain ⟨W, hWA, hW, hWb, hWd⟩ := Guts.exists_connected_dense_piece hY hs hd hx
  set V := A \ TopManifold.boundary 3 Y
  have hV : IsPreconnected (f '' V) :=
    (hW.isPreconnected.subset_closure (show W ⊆ V from fun w hw => ⟨hWA hw, hWb w hw⟩)
      (sdiff_subset.trans hWd)).image f (by fun_prop : Continuous f).continuousOn
  have hBc : IsClosed B :=
    ((X.isCompact_underBody r R 0).image Knot.continuous_stereoInv).isClosed
  have hmiss : ∀ v ∈ V, f v ∉ frontier B := by
    rintro v ⟨hvA, hvb⟩ hvB
    obtain ⟨P, hP, hPv⟩ := hBc.frontier_subset hvB
    have hPfr : P ∈ frontier (X.underBody r R 0) := by
      refine ⟨subset_closure hP, fun hint => hvB.2 ?_⟩
      rw [← hPv]
      exact interior_maximal (image_mono interior_subset)
        (Knot.isOpenEmbedding_stereoInv.isOpenMap _ isOpen_interior) (mem_image_of_mem _ hint)
    rcases hfr hPfr with (h | h) | h
    · exact (hoff v hvb).1 ⟨P, h, hPv⟩
    · exact hplug v hvb ⟨P, h, hPv⟩
    · obtain ⟨K, hK, hPK⟩ := mem_iUnion₂.1 h
      obtain ⟨w, hw, hwv⟩ := hlev K hK ⟨P, hPK, rfl⟩
      obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hw
      have he : f (s i q) = f v := hwv.trans hPv
      have hqv : s i q = v := hinj
        (show π (s i q) ∉ (Subtype.val ⁻¹' (Knot.stereoInv '' F) : Set E) from fun h =>
          (hoff v hvb).1 (he ▸ h))
        (show π v ∉ (Subtype.val ⁻¹' (Knot.stereoInv '' F) : Set E) from (hoff v hvb).1)
        (Subtype.ext he)
      exact connectedComponentIn_subset _ _ hvA i ⟨q, by simp [show q.2 = 0 from hq], hqv⟩
  rcases hV.subset_or_subset isOpen_interior hBc.isOpen_compl
      (disjoint_compl_right_iff_subset.2 interior_subset) (by
        rintro _ ⟨v, hv, rfl⟩
        by_cases h : f v ∈ B
        · exact Or.inl (not_not.1 fun hn => hmiss v hv ⟨subset_closure h, hn⟩)
        · exact Or.inr h) with h | h
  · exact Or.inl fun v hv hvb => interior_subset (h ⟨v, ⟨hv, hvb⟩, rfl⟩)
  · refine Or.inr fun v hv hvb hmem => ?_
    rw [image_union, image_union] at hmem
    rcases hmem with (h' | h') | h'
    exacts [(hoff v hvb).1 h', h ⟨v, ⟨hv, hvb⟩, rfl⟩ h', hplug v hvb h']

/-- **Every piece of the cut along the white discs is a ball.** -/
theorem nonempty_homeomorph_closedBall_piece [ConnectedSpace Y]
    (hF : D.IsAllAStateSurface L (S.canSurface (1 / 4) one_pos))
    (hE : L.toSphere.IsExteriorAdaptedTo (Knot.stereoInv '' S.canSurface (1 / 4) one_pos) E)
    (hround : ∀ (x : D.crossings) (p : ℝ) (ζ : ℂ), |p| ≤ 1 / 2 → ‖ζ + 1‖ ≤ 1 / 2 →
      (Knot.stereoInv (X.sectionPoint (1 / 4) x p ζ) ∈ E ↔ r ≤ ‖ζ + 1‖))
    (hπ : IsCutAlongSurface (Subtype.val ⁻¹' (Knot.stereoInv '' S.canSurface (1 / 4) one_pos)) π)
    (hirr : IsIrreducible Y) (hYb : (TopManifold.boundary 3 Y).Nonempty) (hr : r ∈ Ioo 0 outer)
    (hR : S.IsRoom R)
    (hfr : frontier (X.underBody r R 0) ⊆
      S.canSurface (1 / 4) one_pos ∪ X.plugs r ∪ ⋃ K, ⋃ (_ : X.IsFace K), X.levelSet K r R 0)
    (hs : ∀ i, IsOpenEmbedding (s i))
    (hd : Pairwise fun i j => Disjoint (range (s i)) (range (s j)))
    (hb : ∀ i p, s i p ∈ TopManifold.boundary 3 Y ↔ ‖(p.1 : ℂ)‖ = 1)
    (hlev : ∀ K, X.IsFace K → Knot.stereoInv '' X.levelSet K r R 0 ⊆
      (fun v => (π v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) '' ⋃ i, s i '' {q | q.2 = 0})
    {x : Y} (hx : ∀ j, x ∉ s j '' {q | q.2 ∈ Ioo (-1 : ℝ) 1}) :
    Nonempty (↥(connectedComponentIn {y | ∀ j, y ∉ s j '' {q | q.2 ∈ Ioo (-1 : ℝ) 1}} x) ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  refine Guts.nonempty_homeomorph_closedBall_of_loops hE hπ hirr hYb hs hd hb hx fun y q hq => ?_
  rcases X.piece_over_underBody_or_outside S hE hround hπ hr hfr hs hd hlev hx with h | h
  · refine X.homotopic_refl_underBody S hF hr (R := R) (s := 0) (by norm_num) q fun t => ?_
    obtain ⟨v, hv, hvb, hvt⟩ := hq t
    exact hvt ▸ h v hv hvb
  · refine Path.Homotopic.Quotient.eq.1
      (S.mk_eq_refl_of_isRoom hF hr hR (s := 0) (by norm_num) q fun t => ?_)
    obtain ⟨v, hv, hvb, hvt⟩ := hq t
    exact hvt ▸ h v hv hvb

end SkeinStructure.StateSurface.BoxSystem

end
