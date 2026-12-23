/-
The picture at a node, towards Habiro's Theorem 5.12 on pure braid commutators.
-/
import Canon.Bridge.Proofs.Clasper.RootedSlab.NodeFrame
import Canon.Bridge.Proofs.Clasper.RootedSlab.NodeReading
import Canon.Bridge.Proofs.Clasper.RootedSlab.NodeTurn
import Canon.Lemmas.Clasper.RootedSlab.NodeMotion

/-!
# Joining two rooted pictures at a node

Two rooted pictures at the slots `1` and `2` of a node, seen from the root through a positive
squeeze of the contents of the node into the band, form a rooted picture whose degree is the sum
of the two degrees.  The squeeze and a compression of the heights carry the surgery in the
coordinates of the node into the column; a tangle at the root is read back at the node, where the
two layers commute.  A twisted edge is reached by turning the picture over.

## Main results

* `Clasper.RootedSlab.exists_node`: the join.
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff

namespace Clasper.RootedSlab

open TreeSurgery

variable {A B : Type*} {a b : ℕ} {τA : A → ℝ × ℂ → ℝ × ℂ} {rA : A} {ZA : Set ℂ}
  {fA : ℝ × ℂ → ℝ × ℂ} {τB : B → ℝ × ℂ → ℝ × ℂ} {rB : B} {ZB : Set ℂ} {fB : ℝ × ℂ → ℝ × ℂ}
  {σ : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ}

/-- The open solid tori of a rooted picture stay below a height less than `95/100`. -/
theorem IsRootPicture.exists_height_bound (h : IsRootPicture a τA rA ZA fA) :
    ∃ c < (95 / 100 : ℝ), ∀ x t (w : ℂ), ‖w‖ < 1 → |(τA x (t, w)).1| ≤ c := by
  obtain ⟨ν, S, hS, hc⟩ := h.exchange
  obtain ⟨q, hq, hmax⟩ := hS.isCompact.exists_isMaxOn ⟨_, hS.tube_mem rA 0 0 (by simp)⟩
    (continuous_abs.comp continuous_fst).continuousOn
  exact ⟨|q.1|, (hc hq).1, fun x t w hw => hmax (hS.tube_mem x t w hw)⟩

/-- A point of the band or outside of the root does not come from the hole under the squeeze. -/
theorem symm_notMem_hole (hσid : ∀ z : ℂ, z.re ≤ 306 / 100 → σ z = z) {z : ℂ}
    (hz : z ∈ band ∪ outer) : σ.symm z ∉ hole := fun h => by
  have e : σ.symm z = z := by
    have := hσid _ (h.2.trans (by norm_num))
    rwa [σ.apply_symm_apply, eq_comm] at this
  rw [e] at h
  rcases hz with hz | hz
  · linarith [hz.1, h.2]
  · linarith [hz.1, h.1]

/-- A line of a picture at a node along an untwisted edge, through the hole of the root or
outside, is seen from the node over a band point of a slot, the hole at the far end or outside. -/
theorem node_point_cases (hσid : ∀ z : ℂ, z.re ≤ 306 / 100 → σ z = z)
    (hσband : MapsTo σ nodeContent band) {z : ℂ}
    (hz : z ∈ nodeLines σ false ZA ZB ∪ hole ∪ outer) :
    26 / 5 - σ.symm z ∈ (fun v => slotDir 1 * v) '' ZA ∪ (fun v => slotDir 2 * v) '' ZB ∨
      26 / 5 - (26 / 5 - σ.symm z) ∈ hole ∨
      26 / 5 - σ.symm z ∉ slotContent ∧ 206 / 100 < ‖21 / 5 - (26 / 5 - σ.symm z)‖ := by
  rcases hz with (⟨_, ⟨u, hu, rfl⟩, rfl⟩ | hz) | hz
  · exact Or.inl (by simpa [stdFlip_false_apply] using hu)
  · refine Or.inr (Or.inl ?_)
    rw [sub_sub_cancel, ← hσid z (hz.2.trans (by norm_num)), σ.symm_apply_apply]
    exact hz
  · refine Or.inr (Or.inr ⟨fun hc => hz.2 ?_, lt_of_not_ge fun hn => ?_⟩)
    · simpa using hσband (mem_nodeContent_iff.2 hc)
    · rw [show (21 / 5 - (26 / 5 - σ.symm z) : ℂ) = σ.symm z - 1 by ring] at hn
      have hre := (Complex.re_le_norm _).trans hn
      simp only [Complex.sub_re, Complex.one_re] at hre
      have e := hσid _ (show (σ.symm z).re ≤ 306 / 100 by linarith)
      rw [σ.apply_symm_apply] at e
      rw [← e] at hn
      linarith [hz.1]

/-- Lines of the two pictures at a node, over the hole at the far end or outside are clear of
both ends of the edge. -/
theorem node_point_far (hA : IsRootPicture a τA rA ZA fA) (hB : IsRootPicture b τB rB ZB fB)
    {u : ℂ} (hu : u ∈ (fun v => slotDir 1 * v) '' ZA ∪ (fun v => slotDir 2 * v) '' ZB ∨
      26 / 5 - u ∈ hole ∨ u ∉ slotContent ∧ 206 / 100 < ‖21 / 5 - u‖) :
    206 / 100 < ‖u - 1‖ ∧ (‖21 / 5 - u‖ < 1947 / 1000 ∨ 206 / 100 < ‖21 / 5 - u‖) := by
  have hb : ∀ {k : Fin 3}, k ≠ 0 → ∀ {v : ℂ}, v ∈ band → 206 / 100 < ‖slotDir k * v - 1‖ ∧
      206 / 100 < ‖21 / 5 - slotDir k * v‖ := fun hk v hv => by
    refine ⟨lt_trans (by norm_num) (slotDir_mul_mem_outer hk hv).1,
      lt_of_lt_of_le ?_ (Complex.re_le_norm _)⟩
    have := re_slotDir_mul_lt hk hv
    rw [Complex.sub_re, show (21 / 5 : ℂ).re = 21 / 5 by norm_num]
    linarith
  rcases hu with (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩) | hh | ⟨ho, hn⟩
  · exact (hb (by decide) (hA.subset_band hv)).imp id Or.inr
  · exact (hb (by decide) (hB.subset_band hv)).imp id Or.inr
  · refine ⟨lt_of_lt_of_le ?_ (Complex.re_le_norm _), Or.inl ?_⟩
    · have := re_ge_of_flip_mem_hole hh
      simp only [Complex.sub_re, Complex.one_re]
      linarith
    · rw [show (21 / 5 : ℂ) - u = 26 / 5 - u - 1 by ring]
      exact hh.1.trans_lt (by norm_num)
  · refine ⟨lt_trans (by norm_num) (lt_of_not_ge fun h => ho (Or.inl ?_) : 21 / 10 < ‖u - 1‖),
      Or.inr hn⟩
    exact mem_closedBall_iff_norm.2 h

/-- **The join at a node along an untwisted edge.** -/
theorem exists_node_untwisted (hA : IsRootPicture a τA rA ZA fA)
    (hB : IsRootPicture b τB rB ZB fB) (hdet : ∀ z, 0 < (fderiv ℝ σ z).det)
    (hσid : ∀ z : ℂ, z.re ≤ 306 / 100 → σ z = z) (hσband : MapsTo σ nodeContent band) :
    ∃ f, IsRootPicture (a + b) (nodeTubes σ false τA τB) none (nodeLines σ false ZA ZB) f := by
  obtain ⟨ψ, D, hD, hψ2, hψd, hψA, hψB, hψs, hmotion⟩ := exists_nodeMotion
  obtain ⟨ν, f₀, S₀, hS₀, hbox, hf₀⟩ := exists_nodeExchange hA hB ψ hψ2 hψd hψA hψB
  obtain ⟨cA, hcA, hA'⟩ := hA.exists_height_bound
  obtain ⟨cB, hcB, hB'⟩ := hB.exists_height_bound
  set c := max (max cA cB) (31 / 100) with hc
  obtain ⟨η, hη, hηid, hηD⟩ := exists_heightCompression (b := c) (D := D)
    (le_max_of_le_right (by norm_num)) (max_lt (max_lt hcA hcB) (by norm_num)) (by linarith)
  set K := nodeFrame η σ with hK
  have hsm : ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ K :=
    (contDiff_iff_contDiffAt.2 fun p => (smoothPosAt_nodeFrame hη hdet p).1).contMDiff
  have hor : stdOr.Preserves stdOr K := fun p =>
    (smoothPosAt_nodeFrame hη hdet p).preservesAt
  have hflip : ∀ q, K (stdFlip false q) = (η q.1, σ q.2) := fun q => by
    simp [hK, nodeFrame, stdFlip_false_apply]
  have hmove : ∀ k (p : ℝ × ℂ), |p.1| ≤ c →
      K (stdFlip false (nodeMap id false k p)) = nodeMap σ false k p := fun k p hp => by
    rw [hflip]
    simp only [nodeMap, id, stdFlip_false_apply, slotRot, hηid _ hp]
  have hstd : ∀ t (w : ℂ), ‖w‖ < 1 → |(stdTube (t, w)).1| ≤ c := fun t w hw =>
    (tubeRegion_bounds (stdTube_mem_tubeRegion t (hw.le.trans (by norm_num)))).1.trans
      (le_max_right _ _)
  have hex := (hS₀.map hsm bijective_nodeFrame.injective hor).congr_tubes
    (κ' := nodeTubes σ false τA τB) fun x t w hw => by
      show _ = K (stdFlip false (nodeTubes id false τA τB x (t, w)))
      rcases x with _ | _ | y | y
      · rw [hflip]
        refine (Prod.ext (hηid _ (hstd t w hw)) (hσid _ ?_)).symm
        have := (Complex.re_le_norm _).trans
          (mem_closedBall_iff_norm.1 (stdTube_mem_disc t hw.le))
        simp only [nodeTubes, Complex.sub_re, Complex.one_re] at this ⊢
        linarith
      · exact (hmove 0 _ (hstd t w hw)).symm
      · exact (hmove 1 _ ((hA' y t w hw).trans ((le_max_left _ _).trans (le_max_left _ _)))).symm
      · exact (hmove 2 _ ((hB' y t w hw).trans ((le_max_right _ _).trans (le_max_left _ _)))).symm
  have hcol : K '' S₀ ⊆ column := by
    rintro _ ⟨p, hp, rfl⟩
    exact nodeFrame_mem_column hηD hσid hσband ((hbox p hp).1.trans (by linarith)) (hbox p hp).2
  -- the reading of a tangle at the root in the coordinates of the node
  have hread : ∀ (Θ : ProductChart) (n : ℕ) (p : Fin n → ℂ) (X : Canon.SlabTangle n 0),
      range p ⊆ nodeLines σ false ZA ZB ∪ hole ∪ outer →
      IsPicture Θ (extend K (K ∘ f₀) id) p X →
      ∃ (Θ' : ProductChart) (Y : Canon.SlabTangle n 0),
        Icc (-D) D ⊆ Θ'.height '' Ioo 0 1 ∧
        IsPicture Θ' f₀ (fun i => 26 / 5 - σ.symm (p i)) X ∧
        IsPicture Θ' claspSurgery (fun i => 26 / 5 - σ.symm (p i)) Y ∧
        Y.IsIsotopic (Canon.SlabTangle.straight n 0) := by
    intro Θ n p X hp hX
    obtain ⟨Θ', -, -, hcov, hpic⟩ := exists_frameChart hη hdet (by linarith) hηD Θ
    obtain ⟨Y, hY, hYs⟩ := exists_edgeStraight hη hdet hσid hσband (by linarith) hηD Θ hX.1
      fun i => node_point_far hA hB (node_point_cases hσid hσband (hp (mem_range_self i)))
    exact ⟨Θ', Y, hcov, hpic _ _ _ _ hX, hpic _ _ _ _ hY, hYs⟩
  refine ⟨extend K (K ∘ f₀) id, ⟨_, _, hex, hcol⟩, rfl,
    fun x hx t w hw => nodeTubes_mem_band hA hB false hσband hx t hw,
    finite_nodeLines hA hB false, nodeLines_subset_band hA hB false hσband,
    fun x t w hw => nodeTubes_notMem_nodeLines hA hB false σ.injective hσid x t hw, ?_, ?_⟩
  · intro Θ n p X hp hZ hX
    obtain ⟨Θ', Y, hcov, hX', hY', hYs⟩ := hread Θ n p X hp hX
    have hZ' : (fun v => slotDir 1 * v) '' ZA ∪ (fun v => slotDir 2 * v) '' ZB ⊆
        range fun i => 26 / 5 - σ.symm (p i) := fun u hu => by
      obtain ⟨i, hi⟩ := hZ (mem_image_of_mem _ (mem_image_of_mem _ hu))
      exact ⟨i, by simp [hi, stdFlip_false_apply]⟩
    exact isCongruent_nodePicture hA hB hD hψs hmotion hcov hf₀
      (fun i => node_point_cases hσid hσband (hp (mem_range_self i)))
      (subset_union_left.trans hZ') (subset_union_right.trans hZ') hX' hY' hYs
  · intro Θ n p X hp hZ hX
    have hp' : range p ⊆ nodeLines σ false ZA ZB ∪ hole ∪ outer :=
      hp.trans (union_subset_union_left _ subset_union_left)
    obtain ⟨Θ', Y, hcov, hX', hY', hYs⟩ := hread Θ n p X hp' hX
    obtain ⟨W, -, hWs, hWc, -, -, hW, -⟩ := hmotion ∅ (by simp)
    refine isIsotopic_nodePicture hA hB hD hψs hWs hWc hW hcov hf₀
      (fun i => node_point_cases hσid hσband (hp' (mem_range_self i))) (fun i => ?_) hX' hY' hYs
    rw [sub_sub_cancel]
    exact symm_notMem_hole hσid ((union_subset_union_left _
      (nodeLines_subset_band hA hB false hσband)) (hp (mem_range_self i)))

/-- **The join at a node.** -/
theorem exists_node (hA : IsRootPicture a τA rA ZA fA) (hB : IsRootPicture b τB rB ZB fB)
    (tw : Bool) (hdet : ∀ z, 0 < (fderiv ℝ σ z).det)
    (hσid : ∀ z : ℂ, z.re ≤ 306 / 100 → σ z = z) (hσband : MapsTo σ nodeContent band) :
    ∃ f, IsRootPicture (a + b) (nodeTubes σ tw τA τB) none (nodeLines σ tw ZA ZB) f := by
  cases tw
  · exact exists_node_untwisted hA hB hdet hσid hσband
  · obtain ⟨σc, hc, h1, h2, h3⟩ := exists_conjSqueeze hdet hσid hσband
    obtain ⟨f, hf⟩ := exists_node_untwisted hA hB h1 h2 h3
    exact ⟨_, hf.turnNode hc⟩

end Clasper.RootedSlab

end
