/-
The strips of the parabolic part in the balls of a disc system and their faces.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Count.WordInjective
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.EdgeArcs
import Canon.Knot.StateSurfaceGuts.Proofs.Interface

/-!
# Strips and corners

The parabolic part off the middle discs is pushed into the balls, where its components are the
strips.  A chord between neighbouring edges cuts off a corner of its disc, a point which is
parabolic at every height of the slab; on either side of the disc the strip through it touches
the two faces of the chord.

## Main definitions

* `SkeinStructure.Guts.DiscSystem.stripFaces`: the faces along the sides of a strip.

## Main results

* `SkeinStructure.Guts.DiscSystem.exists_corner`: the corner of a chord between neighbours.
* `SkeinStructure.Guts.DiscSystem.push_slab_eq_side`: points near a disc are pushed beside it.
-/

open Set Topology Metric Filter
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m}

/-- The part of the rim of a disc off its edges. -/
def rimGaps (D : DiscSystem P m) (i : Fin m) : Set (closedBall (0 : ℂ) 1) :=
  {z | ‖(z : ℂ)‖ = 1 ∧ z ∉ D.edges i}

/-- The faces along the strip of a point of the parabolic part in the balls. -/
def stripFaces (D : DiscSystem P m) (u : X) : Set (Set X) :=
  D.face '' (connectedComponentIn (parabolic P ∩ D.cut) u ∩ P)

/-- A point of a slab is parabolic exactly over the closure of the gaps. -/
theorem slab_mem_parabolic_iff (i : Fin m) (p : closedBall (0 : ℂ) 1 × ℝ) :
    D.slab i p ∈ parabolic P ↔ p.1 ∈ closure (D.rimGaps i) := by
  have he := D.isOpenEmbedding_slab i
  have h : D.slab i ⁻¹' (TopManifold.boundary 3 X \ P) = D.rimGaps i ×ˢ univ := by
    ext q
    simp only [mem_preimage, Set.mem_sdiff, rimGaps, mem_prod, mem_univ, and_true,
      D.slab_mem_boundary_iff, D.slab_mem_iff, edges, mem_ofPred_eq]
  change p ∈ D.slab i ⁻¹' closure (TopManifold.boundary 3 X \ P) ↔ _
  rw [he.isOpenMap.preimage_closure_eq_closure_preimage he.continuous, h, closure_prod_eq,
    closure_univ]
  simp

/-- A disc with a parabolic point in its slab has an edge. -/
theorem sides_ne_zero_of_mem_parabolic {i : Fin m} {z : closedBall (0 : ℂ) 1} {t : ℝ}
    (h : D.slab i (z, t) ∈ parabolic P) : D.sides i ≠ 0 := by
  intro h0
  obtain ⟨w, hw⟩ := closure_nonempty_iff.1 ⟨_, (slab_mem_parabolic_iff i (z, t)).1 h⟩
  refine hw.2 ⟨hw.1, ?_⟩
  rw [h0, pow_zero, Complex.one_im]

/-- Around the rim the angle may be turned by a whole turn. -/
theorem rimPoint_add_two_pi (θ : ℝ) : rimPoint (θ + 2 * π) = rimPoint θ := by
  refine Subtype.ext ?_
  simp [rimPoint, Circle.exp_add, Circle.exp_two_pi]

/-- Between two neighbouring edges the rim is outside the edges. -/
theorem rimPoint_mem_rimGaps {i : Fin m} (j : Fin (D.sides i)) {θ : ℝ}
    (hθ : θ ∈ Ioo (π * (2 * (j : ℕ) + 1) / D.sides i) (π * (2 * (j : ℕ) + 2) / D.sides i)) :
    rimPoint θ ∈ D.rimGaps i := by
  refine ⟨Circle.norm_coe _, fun h => ?_⟩
  obtain ⟨h0, h1⟩ := hθ
  have hk : (0 : ℝ) < D.sides i := Nat.cast_pos.2 j.pos
  rw [div_lt_iff₀ hk] at h0
  rw [lt_div_iff₀ hk] at h1
  have hpos : 0 < Real.sin (θ * D.sides i - (j : ℕ) * (2 * π) - π) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [Real.sin_sub_pi, Real.sin_sub_nat_mul_two_pi] at hpos
  have him := h.2
  simp only [rimPoint] at him
  rw [← Circle.coe_pow, ← Circle.exp_nsmul, nsmul_eq_mul, Circle.coe_exp,
    Complex.exp_ofReal_mul_I_im, mul_comm] at him
  linarith

/-- **The corner of a chord between neighbouring edges**: a point of the rim which is parabolic at
every height of the slab and whose strips on both sides of the disc touch both faces of the
chord. -/
theorem exists_corner {c : D.Chord} (hc : IsFacial c) :
    ∃ z : closedBall (0 : ℂ) 1, (∀ t : ℝ, D.slab c.disc (z, t) ∈ parabolic P) ∧
      ∀ b, {D.edgeFace c.disc b c.fst, D.edgeFace c.disc b c.snd} ⊆
        D.stripFaces (D.side c.disc b z) := by
  obtain ⟨i, f, g, hfg⟩ := c
  simp only [IsFacial] at hc ⊢
  suffices key : ∀ j j' : Fin (D.sides i), (j' : ℕ) = ((j : ℕ) + 1) % D.sides i →
      ∃ z : closedBall (0 : ℂ) 1, (∀ t : ℝ, D.slab i (z, t) ∈ parabolic P) ∧
        ∀ b, {D.edgeFace i b j, D.edgeFace i b j'} ⊆ D.stripFaces (D.side i b z) by
    rcases hc with h | h
    · exact key f g h
    · obtain ⟨z, hz, hz'⟩ := key g f h
      exact ⟨z, hz, fun b => by rw [pair_comm]; exact hz' b⟩
  intro j j' hj
  have hk : (0 : ℝ) < D.sides i := Nat.cast_pos.2 j.pos
  set lo := π * (2 * (j : ℕ) + 1) / D.sides i with hlo
  set hi := π * (2 * (j : ℕ) + 2) / D.sides i with hhi
  have hlt : lo < hi := by
    rw [hlo, hhi, div_lt_div_iff_of_pos_right hk]
    exact mul_lt_mul_of_pos_left (by linarith) Real.pi_pos
  have hclos : ∀ θ ∈ Icc lo hi, rimPoint θ ∈ closure (D.rimGaps i) := fun θ hθ => by
    have hsub : rimPoint '' Ioo lo hi ⊆ D.rimGaps i := by
      rintro _ ⟨t, ht, rfl⟩
      exact rimPoint_mem_rimGaps j ht
    exact closure_mono hsub (image_closure_subset_closure_image continuous_rimPoint
      ⟨θ, by rwa [closure_Ioo hlt.ne], rfl⟩)
  have hend : rimPoint lo ∈ D.edgeArc i j ∧ rimPoint hi ∈ D.edgeArc i j' := by
    refine ⟨⟨lo, ⟨?_, le_rfl⟩, rfl⟩, ?_⟩
    · rw [hlo]; gcongr; linarith
    have hcases : (j' : ℕ) = (j : ℕ) + 1 ∨ ((j : ℕ) + 1 = D.sides i ∧ (j' : ℕ) = 0) := by
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt j.isLt) with h | h
      · exact Or.inl (by rw [hj, Nat.mod_eq_of_lt h])
      · exact Or.inr ⟨h, by rw [hj, show (j : ℕ) + 1 = D.sides i from h, Nat.mod_self]⟩
    rcases hcases with h | ⟨h, h'⟩
    · refine ⟨hi, ⟨le_of_eq ?_, ?_⟩, rfl⟩
      · rw [hhi, h]; push_cast; ring
      · rw [hhi, h]; push_cast
        exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hk.le
    · refine ⟨0, ⟨by rw [h']; simp, by rw [h']; positivity⟩, ?_⟩
      have e : hi = 0 + 2 * π := by
        have hR : ((j : ℕ) : ℝ) + 1 = D.sides i := by exact_mod_cast h
        rw [hhi, zero_add, div_eq_iff hk.ne']
        linear_combination 2 * π * hR
      rw [e, rimPoint_add_two_pi]
  refine ⟨rimPoint ((lo + hi) / 2), fun t => (slab_mem_parabolic_iff i _).2
    (hclos _ ⟨by linarith, by linarith⟩), fun b => ?_⟩
  have hsub : (fun θ => D.side i b (rimPoint θ)) '' Icc lo hi ⊆ parabolic P ∩ D.cut := by
    rintro _ ⟨θ, hθ, rfl⟩
    refine ⟨(slab_mem_parabolic_iff i _).2 (hclos θ hθ), (slab_mem_cut_iff i _).2 ?_⟩
    cases b <;> simp [height]
  have hconn := (isPreconnected_Icc.image _
    (((continuous_side i b).comp continuous_rimPoint).continuousOn)).subset_connectedComponentIn
    (mem_image_of_mem _ (show (lo + hi) / 2 ∈ Icc lo hi from ⟨by linarith, by linarith⟩)) hsub
  have hface : ∀ θ ∈ Icc lo hi, ∀ l, rimPoint θ ∈ D.edgeArc i l →
      D.edgeFace i b l ∈ D.stripFaces (D.side i b (rimPoint ((lo + hi) / 2))) := by
    intro θ hθ l hl
    refine ⟨_, ⟨hconn ⟨θ, hθ, rfl⟩, (side_mem b (edgeArc_subset_edges i l hl)).1⟩, ?_⟩
    rw [← connectedComponentIn_edgePoint] at hl
    exact face_side_eq b (edgePoint_mem_edges D i l) hl
  rintro F (rfl | rfl)
  · exact hface lo (left_mem_Icc.2 hlt.le) j hend.1
  · exact hface hi (right_mem_Icc.2 hlt.le) j' hend.2

/-- The push of a slab point near the disc is the point beside the disc. -/
theorem push_slab_eq_side (i : Fin m) (z : closedBall (0 : ℂ) 1) {h : ℝ} (h0 : h ≠ 0)
    (h1 : |h| ≤ 1) : D.push (D.slab i (z, h)) 1 = D.side i (decide (0 < h)) z := by
  rw [push_slab, side]
  congr 2
  rcases h0.lt_or_gt with hl | hl
  · rw [abs_of_neg hl] at h1
    simp only [pushHeight, height, abs_of_neg hl, decide_eq_false hl.not_gt, Bool.false_eq_true,
      if_false, one_mul, div_neg, div_self hl.ne, max_eq_right (sub_nonneg.2 h1)]
    ring
  · rw [abs_of_pos hl] at h1
    simp only [pushHeight, height, abs_of_pos hl, decide_eq_true hl, if_true, one_mul,
      div_self hl.ne', max_eq_right (sub_nonneg.2 h1)]
    ring

/-- The push keeps the parabolic part. -/
theorem push_mem_parabolic {x : X} (hx : x ∈ parabolic P) (s : ℝ) :
    D.push x s ∈ parabolic P := by
  by_cases h : ∃ i p, D.slab i p = x
  · obtain ⟨i, p, rfl⟩ := h
    rw [push_slab]
    exact (slab_mem_parabolic_iff i _).2 ((slab_mem_parabolic_iff i p).1 hx :)
  · rwa [push, dif_neg h]

variable [T2Space X]

/-- The push at its end is continuous off the middle discs. -/
theorem continuousOn_push : ContinuousOn (fun x => D.push x 1) D.middleᶜ :=
  continuousOn_iff_continuous_domRestrict.2
    (D.continuous_push.comp (by fun_prop : Continuous fun z : ↥D.middleᶜ => ((1 : I), z)))

end SkeinStructure.Guts.DiscSystem

end
