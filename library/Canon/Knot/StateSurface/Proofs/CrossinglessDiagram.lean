/-
State surfaces of connected diagrams without crossings.
-/
import Canon.Knot.StateSurface
import Canon.Knot.StateSurface.Proofs.CodeBridge
import Canon.Lemmas.Knot.Sphere
import Mathlib.Analysis.Convex.Contractible

/-!
# The all-`A` state surface of a connected diagram without crossings

Such a diagram is one simple closed curve, its state surface has no bands and is one disc, and the
surface without the link is an open disc, in space and in the sphere.

## Main results

* `SkeinStructure.StateSurface.exists_embedding_ball_of_crossingless`
* `SkeinStructure.StateSurface.simplyConnectedSpace_diff_of_crossingless`
-/

noncomputable section

open scoped Manifold
open Set Metric

namespace SkeinStructure.StateSurface

variable {n : ℕ} {P : Diagram.PD} {o : P.Orientation} {D : Diagram.PlaneDiagram n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {F : Set (EuclideanSpace ℝ (Fin 3))}

/-- The state surface of a connected diagram without crossings is one embedded disc, whose
boundary circle is the link. -/
theorem exists_embedding_ball_of_crossingless (h : P.Presents o D) (hc : P.IsConnected)
    (hn : P.numCrossings = 0) (hF : D.IsAllAStateSurface L F) :
    ∃ Δ : closedBall (0 : ℂ) 1 → EuclideanSpace ℝ (Fin 3), Topology.IsEmbedding Δ ∧
      F = range Δ ∧ L.carrier = Δ '' {z | ‖(z : ℂ)‖ = 1} := by
  obtain ⟨rfl, hx⟩ := eq_one_of_isConnected_of_numCrossings_eq_zero h hc hn
  obtain ⟨hproj, φ, a, b, -, -, hflat, m, Δ, hΔ, -, hdisj, -, hrim, -, hFeq⟩ := hF
  have : IsEmpty D.crossings := isEmpty_coe_sort.2 hx
  simp only [iUnion_of_empty, union_empty, sdiff_empty] at hrim hFeq
  -- the link is the diagram in the plane `z = 0`
  have hL : L.carrier = (fun q => Diagram.PlaneDiagram.lift q 0) '' range (D 0) := by
    have hpt : ∀ t, L 0 t = Diagram.PlaneDiagram.lift (D 0 t) 0 := fun t => by
      have hz : L 0 t 2 = 0 := hflat _ (mem_iUnion.2 ⟨0, mem_range_self t⟩) fun x => this.elim x
      rw [hproj.1]
      ext i
      fin_cases i <;> simp [Diagram.PlaneDiagram.lift, Diagram.vertProj, hz]
    rw [← range_comp]
    exact ((iUnion_congr fun i => by rw [Subsingleton.elim i 0]).trans (iUnion_const _)).trans
      (congrArg range (funext hpt))
  simp only [iUnion_congr fun i : Fin 1 => congrArg (fun j => range (D j)) (Subsingleton.elim i 0),
    iUnion_const] at hrim
  rw [← hL] at hrim
  -- disjoint closed circles with connected union are one circle
  set R : Fin m → Set (EuclideanSpace ℝ (Fin 3)) := fun j => Δ j '' {z | ‖(z : ℂ)‖ = 1} with hR
  have hcl : ∀ j, IsClosed (R j) := fun j =>
    ((isClosed_eq (continuous_norm.comp continuous_subtype_val) continuous_const).isCompact.image
      (hΔ j).continuous).isClosed
  have hne : ∀ j, (R j).Nonempty := fun j => Set.Nonempty.image _ ⟨⟨1, by simp⟩, by simp⟩
  have hconn : IsPreconnected (⋃ j, R j) := by
    have hcar : L.carrier = range (L 0) :=
      (iUnion_congr fun i => by rw [Subsingleton.elim i 0]).trans (iUnion_const _)
    rw [hrim, hcar]
    exact isPreconnected_range (L.contMDiff' 0).continuous
  have hone : ∀ j k, j = k := fun j k => by
    by_contra hjk
    obtain ⟨p, hp⟩ := hne j
    obtain ⟨q, hq⟩ := hne k
    have hdR : ∀ i, i ≠ j → Disjoint (R j) (R i) := fun i hi =>
      (hdisj (Ne.symm hi)).mono (image_subset_range _ _) (image_subset_range _ _)
    obtain ⟨r, -, hr₁, hr₂⟩ := isPreconnected_closed_iff.1 hconn (R j) (⋃ i : {i // i ≠ j}, R i)
      (hcl j) (isClosed_iUnion_of_finite fun i => hcl i.1)
      (fun x hx => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 hx
        by_cases hij : i = j
        · exact .inl (hij ▸ hi)
        · exact .inr (mem_iUnion.2 ⟨⟨i, hij⟩, hi⟩))
      ⟨p, mem_iUnion.2 ⟨j, hp⟩, hp⟩
      ⟨q, mem_iUnion.2 ⟨k, hq⟩, mem_iUnion.2 ⟨⟨k, Ne.symm hjk⟩, hq⟩⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hr₂
    exact Set.disjoint_left.1 (hdR i.1 i.2) hr₁ hi
  obtain ⟨j⟩ : Nonempty (Fin m) := by
    by_contra hm
    rw [not_nonempty_iff] at hm
    have : (L.carrier).Nonempty := ⟨L 0 0, mem_iUnion.2 ⟨0, mem_range_self 0⟩⟩
    rw [← hrim, iUnion_of_empty] at this
    exact this.ne_empty rfl
  have hU : ∀ g : Fin m → Set (EuclideanSpace ℝ (Fin 3)), ⋃ i, g i = g j := fun g =>
    Subset.antisymm (iUnion_subset fun i => by rw [hone i j]) (subset_iUnion g j)
  exact ⟨Δ j, hΔ j, hFeq.trans (hU _), hrim.symm.trans (hU _)⟩

/-- The state surface of a connected diagram without crossings, without its link, is contractible
in the sphere. -/
theorem contractibleSpace_diff_of_crossingless (h : P.Presents o D) (hc : P.IsConnected)
    (hn : P.numCrossings = 0) (hF : D.IsAllAStateSurface L F) :
    ContractibleSpace ↥(Knot.stereoInv '' F \ L.toSphere.carrier) := by
  obtain ⟨Δ, hΔ, rfl, hL⟩ := exists_embedding_ball_of_crossingless h hc hn hF
  have hg : Topology.IsEmbedding (Knot.stereoInv ∘ Δ) :=
    (Continuous.isClosedEmbedding (Knot.contMDiff_stereoInv.continuous.comp hΔ.continuous)
      (Knot.stereoInv_injective.comp hΔ.injective)).isEmbedding
  have hY : Knot.stereoInv '' range Δ \ L.toSphere.carrier =
      (Knot.stereoInv ∘ Δ) '' {z | ‖(z : ℂ)‖ = 1}ᶜ := by
    rw [Knot.Link.carrier_toSphere, hL, ← range_comp, ← image_comp, image_compl_eq_range_sdiff_image
      hg.injective]
  have hball : {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1}ᶜ =
      Subtype.val ⁻¹' ball (0 : ℂ) 1 := by
    ext ⟨z, hz⟩
    simp only [mem_closedBall, dist_zero_right] at hz
    simp [lt_iff_le_and_ne, hz]
  have : ContractibleSpace ↥(ball (0 : ℂ) 1) :=
    (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, mem_ball_self one_pos⟩
  let e : ↥(ball (0 : ℂ) 1) ≃ₜ ↥(Subtype.val ⁻¹' ball (0 : ℂ) 1 : Set (closedBall (0 : ℂ) 1)) :=
    { toFun := fun z => ⟨⟨z.1, ball_subset_closedBall z.2⟩, z.2⟩
      invFun := fun z => ⟨z.1.1, z.2⟩ }
  rw [hY, hball]
  exact (e.trans (hg.homeomorphImage _)).symm.contractibleSpace

/-- The state surface of a connected diagram without crossings, without its link, is simply
connected in the sphere. -/
theorem simplyConnectedSpace_diff_of_crossingless (h : P.Presents o D) (hc : P.IsConnected)
    (hn : P.numCrossings = 0) (hF : D.IsAllAStateSurface L F) :
    SimplyConnectedSpace ↥(Knot.stereoInv '' F \ L.toSphere.carrier) := by
  have := contractibleSpace_diff_of_crossingless h hc hn hF
  infer_instance

end SkeinStructure.StateSurface
