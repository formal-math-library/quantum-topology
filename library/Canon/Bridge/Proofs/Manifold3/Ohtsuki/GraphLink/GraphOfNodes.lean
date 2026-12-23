/-
The trivalent graph among stacked circles and the links attached to it.
-/
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.NodeAtlas
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.NodeSlots

/-!
# The graph among stacked circles

The atlas of the nodes, carried to the sphere, gives a graph clasper without leaves.  A link
whose components consist of the images of the curves at the start of the motion at the two ends
of each band, short of their middles, is a link attached to the trivalent graph.

## Main results

* `GraphLink.exists_graphClasper_nodeMap`: the graph and the criterion.
-/

noncomputable section

open Set Function Real
open scoped Manifold ContDiff

namespace Manifold3.GraphLink

open Clasper (slotDir slotRot stdTurn stdStrip nodeDomain endConstituent endSlot IsStrandPair)
open Clasper.GraphLink (mirrorMap nodeCurve nodeCurve_band nodeCurve_mem nodeCurve_zero_image_turn
  nodeCurve_zero_image_strands strandInterval startStrands isStrandPair_startStrands turnCos
  turnCos_bounds slotX_nodeCurve_le strand_bounds cos_arctan_strand)

variable {N d : ℕ} {Λ : SlotLayout d N} {fw : Fin d → Bool} {k c ε : ℝ} {β : Fin d × Fin 3 → ℝ}

/-- The angles between the middles of the bands at the two sides of a slot: those of the turn and
of the two strands. -/
theorem Icc_arctan_eq_union :
    Icc (arctan (8 / 13)) (2 * π - arctan (8 / 13)) =
      {φ | φ ∈ Ioo 0 (2 * π) ∧ cos φ ≤ turnCos} ∪
        (strandInterval ∪ (fun φ => 2 * π - φ) '' strandInterval) := by
  have hpi := pi_pos
  have hm0 : 0 < arctan (8 / 13) := arctan_zero ▸ arctan_strictMono (by norm_num)
  have hm1 := arctan_lt_pi_div_two (8 / 13)
  have hb := turnCos_bounds
  obtain ⟨-, -, hc⟩ := cos_arctan_strand
  have hA : cos (arccos turnCos) = turnCos := cos_arccos (by linarith) (by linarith)
  ext φ
  simp only [strandInterval, mem_union, mem_Icc, mem_ofPred_eq, mem_Ioo, image_const_sub_Icc]
  constructor
  · rintro ⟨h1, h2⟩
    rcases le_or_gt φ (arccos turnCos) with ha | ha
    · exact Or.inr (Or.inl ⟨h1, ha⟩)
    rcases le_or_gt (2 * π - arccos turnCos) φ with hb' | hb'
    · exact Or.inr (Or.inr ⟨hb', h2⟩)
    refine Or.inl ⟨⟨by linarith, by linarith⟩, ?_⟩
    rcases le_or_gt φ π with h | h
    · exact hA ▸ (cos_le_cos_of_nonneg_of_le_pi (arccos_nonneg _) h ha.le)
    · rw [← cos_two_pi_sub φ]
      exact hA ▸ (cos_le_cos_of_nonneg_of_le_pi (arccos_nonneg _) (by linarith) (by linarith))
  · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · constructor
      · by_contra hn
        have := cos_le_cos_of_nonneg_of_le_pi h1.le (by linarith) (not_le.1 hn).le
        linarith
      · by_contra hn
        have := cos_le_cos_of_nonneg_of_le_pi (by linarith : 0 ≤ 2 * π - φ)
          (by linarith : arctan (8 / 13) ≤ π) (by linarith [not_le.1 hn])
        rw [cos_two_pi_sub] at this
        linarith
    · exact ⟨h1, by linarith [arccos_le_pi turnCos]⟩
    · exact ⟨by linarith [arccos_le_pi turnCos], h2⟩

/-- Between the middles the curve at the start lies over the half piece, in the domain of the
node. -/
theorem nodeCurve_mem_nodeHalf (b : Bool) (v : ℝ) (k : Fin 3) {φ : ℝ}
    (hφ : φ ∈ Icc (arctan (8 / 13)) (2 * π - arctan (8 / 13))) :
    nodeCurve b v k φ ∈ nodeDomain ∧ (nodeCurve b v k φ).2 ∈ nodeHalf := by
  have hm0 : 0 < arctan (8 / 13) := arctan_zero ▸ arctan_strictMono (by norm_num)
  rcases le_or_gt (cos φ) (21 / 25) with h | h
  · obtain ⟨a, -, e⟩ := nodeCurve_mem b v k h
    exact ⟨Or.inl ⟨a, e⟩, Or.inl e.le, fun j =>
      (show slotX j (nodeCurve b v k φ).2 ≤ 13 / 5 by linarith [slotX_nodeCurve_le b v k j h])⟩
  · obtain ⟨cm, sm, -⟩ := cos_arctan_strand
    have hcm : cos φ ≤ cos (arctan (8 / 13)) := by
      rcases le_or_gt φ π with hh | hh
      · exact cos_le_cos_of_nonneg_of_le_pi hm0.le hh hφ.1
      · rw [← cos_two_pi_sub φ]
        exact cos_le_cos_of_nonneg_of_le_pi hm0.le (by linarith) (by linarith [hφ.2])
    have h233 : 0 < √233 := by positivity
    have hsin : (8 : ℝ) / √233 ≤ |sin φ| := by
      rw [← sm, ← abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hm0.le
        (by linarith [arctan_lt_pi_div_two (8 / 13), pi_pos]) : 0 ≤ sin (arctan (8 / 13))),
        ← sq_le_sq, sin_sq, sin_sq]
      nlinarith
    have hs0 : 0 < |sin φ| := (div_pos (by norm_num) h233).trans_le hsin
    set x := cos φ * (8 / 5 / |sin φ|)
    set y := sin φ * (8 / 5 / |sin φ|)
    have hy : |y| = 8 / 5 := by
      simp only [y, abs_mul, abs_div, abs_abs]
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos (by norm_num : (0 : ℝ) < 5)]
      field_simp
    have hx : x ≤ 13 / 5 := by
      rw [div_le_iff₀ h233] at hsin
      rw [cm, le_div_iff₀ h233] at hcm
      simp only [x]
      rw [← mul_div_assoc, div_le_iff₀ hs0]
      nlinarith
    have hx0 : 0 < x := mul_pos (by linarith) (by positivity)
    have e : nodeCurve b v k φ = slotRot k (0, ⟨x, y⟩) := by
      rw [nodeCurve_band b v k h.le]
      congr 1
      refine Prod.ext rfl (Complex.ext ?_ ?_) <;>
        simp [x, y, Clasper.Polar.polarPoint, Complex.exp_ofReal_mul_I_re,
          Complex.exp_ofReal_mul_I_im] <;> ring
    rw [e]
    refine ⟨Or.inr (mem_iUnion.2 ⟨k, mem_image_of_mem _
      ⟨by simp, hx0, by show x < 7 / 2; linarith, by show |y| < 11 / 5; rw [hy]; norm_num⟩⟩),
      Or.inr ⟨k, ?_, ?_⟩, fun j => ?_⟩
    · show 0 ≤ slotX k (slotDir k * ⟨x, y⟩)
      rw [slotX_slotDir_mul]; exact hx0.le
    · show |slotY k (slotDir k * ⟨x, y⟩)| ≤ 11 / 5
      rw [slotY_slotDir_mul, hy]; norm_num
    · show slotX j (slotDir k * ⟨x, y⟩) ≤ 13 / 5
      rcases eq_or_ne j k with rfl | hne
      · rw [slotX_slotDir_mul]; exact hx
      · have := slotX_le_of_ne hne (ζ := slotDir k * ⟨x, y⟩)
          (by rw [slotY_slotDir_mul, hy]; norm_num)
        rw [slotX_slotDir_mul] at this
        simp only at this
        linarith

/-- The curve at the start in one slot is its turn and its two strands. -/
theorem nodeCurve_zero_image_Icc (j : Fin 3) :
    nodeCurve false 0 j '' Icc (arctan (8 / 13)) (2 * π - arctan (8 / 13)) =
      slotRot j '' (stdTurn ∪ startStrands false) := by
  rw [Icc_arctan_eq_union, image_union, nodeCurve_zero_image_turn, nodeCurve_zero_image_strands,
    image_union]

/-- **The graph among stacked circles.** For a height factor below which the maps of the nodes
make an atlas there is a graph clasper in the sphere such that every link whose components are
made, over the two ends of each band, of the images of the curves at the start of the motion, is
a link attached to its trivalent graph, all the times running forwards. -/
theorem exists_graphClasper_nodeMap (h : IsChartData Λ (fun _ => true) k c ε β) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧
      (∀ v w, ∀ p ∈ halfSet η, ∀ p' ∈ halfSet η,
        nodeMap Λ (fun _ => true) k c β v p = nodeMap Λ (fun _ => true) k c β w p' →
          HalfRelated Λ.ends (bandFlip Λ (fun _ => true)) v p w p') ∧
      (∀ v, ∀ p ∈ halfSet η, 0 <
        (fderiv ℝ (fun x =>
          Clasper.modelToEuclidean.symm (nodeMap Λ (fun _ => true) k c β v x)) p).det) ∧
      ∃ G : Clasper.GraphClasper (Manifold.sphereOrientation 3)
          (∅ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
        G.numNodes = d ∧
        ∃ (ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
            Fin G.numEdges × Bool) (marked : Fin G.numEdges → Bool),
        ∀ (C : Fin N → Set Canon.UnknotTube.V),
          (∀ p, C p = ⋃ b : Bool, (fun q : ℝ × ℂ =>
            nodeMap Λ (fun _ => true) k c β (Λ.place (p, b)).1 (η * q.1, q.2)) ''
              (nodeCurve false 0 (Λ.place (p, b)).2 ''
                Icc (arctan (8 / 13)) (2 * π - arctan (8 / 13)))) →
          ∀ (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) N)
            (T : Knot.Tube L),
            (∀ p, range (L p) = Knot.stereoInv '' C p) →
            T.PreservesOrientation (Manifold.sphereOrientation 3) →
            (∀ p, T.HasFraming p 1) → G.IsTrivalentGraphLink ends marked T := by
  obtain ⟨η, h1, h2, h3, h4, χ, h5, h6⟩ := h.exists_isAtlas_nodeMap
  have hA := h5.map (γ' := (∅ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
    Clasper.contMDiff_modelToSphere Clasper.injective_modelToSphere
    Clasper.preserves_modelToSphere
    (fun x => by rw [ModelWithCorners.interior_eq_univ]; exact mem_univ _) fun _ => Iff.rfl
  refine ⟨η, h1, h2, h3, h4,
    { numLeaves := 0
      numDiskLeaves := 0
      numNodes := d
      numEdges := N
      leaf := _
      diskLeaf := _
      node := _
      edge := _
      exists_atlas' := ⟨_, _, _, hA⟩ }, rfl, Λ.ends, bandFlip Λ (fun _ => true),
    fun C hC L T hL hT hF => ?_⟩
  refine ⟨rfl, rfl, hT, hF, _, Equiv.refl _, fun _ => startStrands false,
    hA, fun _ => isStrandPair_startStrands _, fun p => ?_⟩
  have hx : {a : Fin d × Fin 3 | (Λ.ends (.inr (.inr a))).1 = p} =
      range fun b : Bool => Λ.place (p, b) := by
    ext a
    simp only [mem_range, mem_ofPred_eq, SlotLayout.ends_apply]
    exact ⟨fun e => ⟨(Λ.place.symm a).2, by rw [← e]; simp⟩, fun ⟨b, e⟩ => by rw [← e]; simp⟩
  rw [hL, hC, image_iUnion, show ((Equiv.refl (Fin N)) p) = p from rfl, hx, biUnion_range]
  refine iUnion_congr fun b => ?_
  obtain ⟨x, hxe⟩ : ∃ x, Λ.place (p, b) = x := ⟨_, rfl⟩
  rw [hxe]
  dsimp only
  rw [← nodeCurve_zero_image_Icc, image_image, image_image, image_image]
  refine image_congr fun φ hφ => ?_
  obtain ⟨m1, m2⟩ := nodeCurve_mem_nodeHalf false 0 x.2 hφ
  simp only [comp_apply, Clasper.modelToSphere]
  rw [h6 x.1 _ m1 m2]

end Manifold3.GraphLink
