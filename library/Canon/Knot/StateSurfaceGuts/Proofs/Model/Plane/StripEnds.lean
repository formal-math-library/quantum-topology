/-
The faces at the long sides of the strips.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.Edges
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.Strips

/-!
# The faces at the long sides of the strips

A long side of a strip meets the disc of a face where the seam of the collar leaves the tube.  The
seam runs on the surface to the corner of the collar on that half of the band, so the long side
is in the face of the edge of that corner.  At the two corners where the edges start this gives the
two faces of a strip.

## Main results

* `SkeinStructure.StateSurface.BoxSystem.IsPlaneSystem.mem_edge_of_seam`
* `SkeinStructure.StateSurface.BoxSystem.IsPlaneSystem.face_eq_edgeFace_of_seam`
-/

open Set Metric Filter Topology Manifold3
open scoped Real Manifold

noncomputable section

namespace SkeinStructure.StateSurface.BoxSystem

open Diagram Diagram.PlaneDiagram SkeinStructure.Guts SkeinStructure.Guts.BoxLeaf

variable {n : ℕ} {D : PlaneDiagram n} {X : BoxSystem D} {r R : ℝ} {S : X.StateDiscs}
  {E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {Y : Type} [TopologicalSpace Y] {π' : Y → E}
  {m : ℕ}
  {Ds : SkeinStructure.Guts.DiscSystem
    (π' ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' S.canSurface (1 / 4) one_pos))) m}
  {face : Fin m → Set (EuclideanSpace ℝ (Fin 2))}
  (hPS : X.IsPlaneSystem (fun v => (π' v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) r R Ds face)
  (hπ : IsCutAlongSurface (Subtype.val ⁻¹' (Knot.stereoInv '' S.canSurface (1 / 4) one_pos)) π')
  (hr : r ∈ Ioo 0 outer) (hR : S.IsRoom R)

include hPS hπ hr hR in
/-- **The seam of a collar joins an end of the tube to the corner on its half of the band**,
along one edge. -/
theorem IsPlaneSystem.mem_edge_of_seam {i : Fin m} {k : D.crossings × Bool}
    (hk : k ∈ X.sideSet (face i)) {p : ℝ} (hp : |p| = 1) {z₀ z₁ : closedBall (0 : ℂ) 1}
    (hz₀ : (π' (Ds.side i true z₀) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = Knot.stereoInv
      (X.tubePoint r k.1 (π + p * π) (StripFigure.sign k.2 * (3 / 2))))
    (hz₁ : (π' (Ds.slab i (z₁, 1)) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      Knot.stereoInv (X.levelMap (face i) r (slabLevel 1) (X.endPoint k p))) :
    z₁ ∈ connectedComponentIn (Ds.edges i) z₀ := by
  set K := face i
  have hK : X.IsFace K := hPS.isFace i
  set s := slabLevel 1 with hsdef
  have hs : s = -(1 / 2) := by norm_num [hsdef, slabLevel]
  have hsI : s ∈ Ioo (-1 : ℝ) 1 := slabLevel_mem 1
  set t := StripFigure.sign k.2 * (3 / 2) with htdef
  have ht : |t| = 3 / 2 := by rw [htdef]; cases k.2 <;> norm_num [StripFigure.sign]
  have hleaf : leafOf s t = t := by
    rw [hs, htdef, leafOf]
    cases k.2 <;> norm_num [StripFigure.sign]
  set c := crossingWidth
  have hc := crossingWidth_mem
  set w := c / 4 with hw
  set U := Icc w 1
  have hpu : ∀ u ∈ U, p * u ∈ Icc (-1 : ℝ) 1 ∧ w ≤ |p * u| := fun u hu => by
    have hu0 : 0 ≤ u := le_trans (by rw [hw]; linarith [hc.1]) hu.1
    rw [abs_mul, hp, one_mul, abs_of_nonneg hu0]
    refine ⟨abs_le.1 ?_, hu.1⟩
    rw [abs_mul, hp, one_mul, abs_of_nonneg hu0]
    exact hu.2
  set γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun u => X.endPoint k (p * u)
  have hγc : Continuous γ := (X.continuous_stripPlane k.1).comp (by fun_prop)
  have hfr : ∀ u ∈ U, γ u ∈ frontier K := fun u hu => hK.endPoint_mem_frontier hk (hpu u hu).1
  have hcl : ∀ u ∈ U, X.straighten K s (γ u) ∈ closure K := fun u hu =>
    hK.straighten_mem_closure hsI (frontier_subset_closure (hfr u hu))
  have hcol : ∀ u ∈ U, X.IsCollar K (γ u) (k.1, p * u, t) := fun u hu =>
    ⟨enters_of_side (e := k.2) hk, (hpu u hu).1,
      by show |t| ∈ Icc (3 / 2) BoxLeaf.reach
         rw [ht]; norm_num [BoxLeaf.reach], rfl⟩
  -- the level of the side
  set f : closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun z => π' (Ds.slab i (z, 1))
  have hfc : Continuous f := (continuous_subtype_val.comp hπ.2.2.1).comp
    ((Ds.isOpenEmbedding_slab i).continuous.comp (continuous_id.prodMk continuous_const))
  have hfi : Function.Injective f := fun a b h =>
    hPS.injOn_level i 1 (mem_univ a) (mem_univ b) h
  set σ : ℝ → EuclideanSpace ℝ (Fin 2) := fun u =>
    X.stripPlane k.1 (straightPos c s (p * u) t, t)
  have hσ : ∀ u ∈ U, X.straighten K s (γ u) = σ u := fun u hu =>
    straighten_of_isCollar (hcol u hu)
  have hσc : Continuous σ := (X.continuous_stripPlane k.1).comp (by
    unfold straightPos
    fun_prop)
  set A := Knot.stereoInv '' (X.levelMap K r s '' (σ '' U))
  have hA : IsPreconnected A := by
    refine ((IsPreconnected.image ?_ _ ?_)).image _ Knot.continuous_stereoInv.continuousOn
    · exact isPreconnected_Icc.image _ hσc.continuousOn
    · exact ((hK.continuousOn_levelMap S r).comp (f := fun y => (s, y)) (by fun_prop)
        fun y hy => ⟨hsI, hy⟩).mono (by rintro _ ⟨u, hu, rfl⟩; exact hσ u hu ▸ hcl u hu)
  have hball : ∀ u ∈ U, σ u ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) (R + s) := fun u hu =>
    ((hR.2.2 k.1).trans (closedBall_subset_closedBall (by rw [hs]; linarith)))
      (X.stripPlane_mem_box k.1 ((abs_le.2 (show straightPos c s (p * u) t ∈ Icc (-1 : ℝ) 1 from
        (isCollar_straighten hsI (hcol u hu)).2.1)).trans (by norm_num)))
  have hsub : A ⊆ range f := by
    rintro _ ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨_, ⟨⟨z, u'⟩, (rfl : u' = 1), rfl⟩, h⟩ := (hPS.image_level i 1).ge
      ⟨_, Or.inl ⟨σ u, ⟨hσ u hu ▸ hcl u hu, hball u hu⟩, rfl⟩, rfl⟩
    exact ⟨z, h⟩
  have hedge : f ⁻¹' A ⊆ Ds.edges i := by
    rintro z ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, hz⟩
    refine (Ds.slab_mem_iff i (z, 1)).1 ⟨_, ?_, hz⟩
    rw [← hσ u hu]
    exact hK.levelMap_straighten_of_notMem_window S hr hsI (hfr u hu)
      (endPoint_notMem_window (hpu u hu).1 (hpu u hu).2)
  have hw1 : w ≤ 1 := by rw [hw]; linarith [hc.2]
  refine (hA.preimage_of_isClosedMap hfi hfc.isClosedMap hsub).subset_connectedComponentIn ?_
    hedge ?_
  · -- the end of the tube
    have htw : t ∈ Icc (-width) width := hleaf ▸ leafOf_mem_width hsI t
    have hτ : π + p * π ∈ Icc 0 (2 * π) := by
      rcases eq_or_eq_neg_of_abs_eq hp with rfl | rfl <;>
        constructor <;> linarith [Real.pi_pos]
    have hpw : straightPos c s (p * w) t = tubePlane (π + p * π) t := by
      have hw0 : 0 ≤ w := by rw [hw]; linarith [hc.1]
      rw [straightPos, hleaf, ht, abs_mul, hp, one_mul, abs_of_nonneg hw0,
        min_eq_left (by rw [hw]; linarith [hc.2]), max_eq_right (by norm_num), tubePlane, hw]
      field_simp
      ring
    refine ⟨_, ⟨σ w, mem_image_of_mem σ ⟨le_rfl, hw1⟩, rfl⟩, ?_⟩
    simp only [σ, hpw]
    rw [X.levelMap_of_isCollar (show X.IsCollar K _ (k.1, tubePlane (π + p * π) t, t) from
        ⟨enters_of_side (e := k.2) hk, tubePlane_mem hτ htw,
          by show |t| ∈ Icc (3 / 2) BoxLeaf.reach
             rw [ht]; norm_num [BoxLeaf.reach], rfl⟩),
      levelPoint_of_le (by rw [ht]; norm_num), leafParam_of_le (by rw [ht]; norm_num), ht,
      show (4 : ℝ) * (3 / 2 - 3 / 2) = 0 by norm_num, hleaf, point_tubePlane hτ]
    exact hz₀.symm
  · refine ⟨_, ⟨σ 1, mem_image_of_mem σ ⟨hw1, le_rfl⟩, rfl⟩, ?_⟩
    simp only [σ, mul_one, straightPos_of_abs_eq_one hp]
    exact hz₁.symm

include hPS hπ hr hR in
/-- **An end of the tube lies in the face of the edge of its corner.** -/
theorem IsPlaneSystem.face_eq_edgeFace_of_seam {i : Fin m} {k : D.crossings × Bool}
    (hk : k ∈ X.sideSet (face i)) {p : ℝ} (hp : |p| = 1) {a : Fin (Ds.sides i)}
    {z₀ z₁ : closedBall (0 : ℂ) 1} (hza : z₁ ∈ Ds.edgeArc i a)
    (hz₀ : (π' (Ds.side i true z₀) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = Knot.stereoInv
      (X.tubePoint r k.1 (π + p * π) (StripFigure.sign k.2 * (3 / 2))))
    (hz₁ : (π' (Ds.slab i (z₁, 1)) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      Knot.stereoInv (X.levelMap (face i) r (slabLevel 1) (X.endPoint k p))) :
    Ds.face (Ds.side i true z₀) = Ds.edgeFace i true a := by
  have := hπ.2.1.t2Space
  have h := hPS.mem_edge_of_seam hπ hr hR hk hp hz₀ hz₁
  rw [← DiscSystem.connectedComponentIn_edgePoint] at hza
  refine Ds.face_side_eq true (Ds.edgePoint_mem_edges i a) ?_
  rw [connectedComponentIn_eq hza, ← connectedComponentIn_eq h]
  exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, h⟩)

end SkeinStructure.StateSurface.BoxSystem

end
