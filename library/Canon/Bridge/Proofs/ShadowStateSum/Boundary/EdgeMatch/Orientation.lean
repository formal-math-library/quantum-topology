import Canon.Bridge.Proofs.ShadowStateSum.Boundary.EdgeMatch
import Canon.Lemmas.Topology.LocalDegreeDichotomy
import Canon.Lemmas.Topology.LocalSignComp
import Canon.Lemmas.Topology.PlanarLocalDegree
import Canon.Lemmas.Topology.PlanarSignFamily

/-!
# Symmetries that preserve orientation in a slot

Along an isotopy the sign in the disc of a slot does not change, and the reflection reverses it.
So a symmetry that preserves orientation at one point inside one slot is itself the end of an
isotopy from the identity.

## Main results

* `Canon.CraneYetter.not_isOrientationPreservingAt_coneFlip`;
* `Canon.CraneYetter.exists_slotIsotopy_of_orientation`.
-/

open Set Metric Filter Topology
open scoped ComplexConjugate

noncomputable section

namespace Canon.CraneYetter

variable {S : Finset (Fin 4)} {f g g' : ℂ × ℝ → ℂ × ℝ} {m : Fin 4} {e : ℂ}

/-- A map seen in the disc of a slot. -/
theorem slotTurn_false (f : ℂ × ℝ → ℂ × ℝ) (m : Fin 4) (e : ℂ) :
    slotTurn f m false e = slotCoord m (f (slotPoint m e, -1)) := by
  rw [slotTurn, slotCoord, tubeRadius]
  norm_num [slotFlip]

/-- A point inside a slot stays inside. -/
theorem IsSlotSymmetry.slotTurn_mem_ball (h : IsSlotSymmetry S g g') (hm : m ∈ S)
    (he : e ∈ ball (0 : ℂ) 1) : slotTurn g m false e ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff] at he ⊢
  obtain ⟨-, h1, -⟩ := (h.keeps m hm).1.apply_slotTurn false he.le
  refine h1.lt_of_ne fun h2 => he.ne ?_
  obtain ⟨-, -, h3⟩ := (h.keeps m hm).2.apply_slotTurn false h1
  have := h3 h2
  rwa [slotTurn_slotTurn (h.keeps m hm).1 (h.keeps m hm).2 h.leftInvOn false he.le] at this

/-- A symmetry seen inside a slot is continuous and injective. -/
theorem IsSlotSymmetry.injOn_slotTurn (h : IsSlotSymmetry S g g') (hm : m ∈ S) :
    ContinuousOn (slotTurn g m false) (ball 0 1) ∧ InjOn (slotTurn g m false) (ball 0 1) := by
  refine ⟨?_, fun a ha b hb hab => ?_⟩
  · have h1 : ContinuousOn (fun e => g (slotPoint m e, -1)) (ball (0 : ℂ) 1) :=
      h.continuousOn.comp (continuous_slotPoint m).continuousOn fun e he =>
        (slotPoint_mem m (mem_ball_zero_iff.1 he).le).2
    exact ((continuousOn_fst.comp h1 (mapsTo_univ _ _)).sub continuousOn_const |>.const_smul
      (75 / 4 : ℝ)).congr fun e _ => slotTurn_false g m e
  · rw [mem_ball_zero_iff] at ha hb
    rw [← slotTurn_slotTurn (h.keeps m hm).1 (h.keeps m hm).2 h.leftInvOn false ha.le, hab,
      slotTurn_slotTurn (h.keeps m hm).1 (h.keeps m hm).2 h.leftInvOn false hb.le]

/-- **The reflection reverses the orientation of each slot.** -/
theorem not_isOrientationPreservingAt_coneFlip (m : Fin 4) :
    ¬ IsOrientationPreservingAt (slotTurn coneFlip m false) 0 := by
  intro h
  refine Complex.not_isOrientationPreservingAt_conj h ?_
  let R : ℂ → ℂ := fun e =>
    (75 / 4 : ℝ) • ((orthoSq : ℂ) / (slotPoint m 0 + (4 / 75 : ℝ) • e) - conj (slotPoint m 0))
  have hne : ∀ e ∈ ball (0 : ℂ) 1, slotPoint m e ≠ 0 ∧
      2 * orthoSq ≤ ‖slotPoint m e‖ := fun e he => by
    obtain ⟨-, -, h1, -⟩ := slotDisc_subset m
      (mem_slotDisc_iff.2 ⟨e, (mem_ball_zero_iff.1 he).le, rfl⟩)
    simp only at h1
    exact ⟨fun h0 => by rw [h0, norm_zero] at h1; norm_num at h1,
      le_trans (by norm_num [orthoSq]) h1⟩
  have hR : (fun e => conj (slotTurn coneFlip m false e)) =ᶠ[𝓝 0] R := by
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with e he
    rw [slotTurn_false, coneFlip, if_pos rfl, if_pos (hne e he).2, slotCoord]
    simp only [R, Complex.real_smul, map_mul, map_sub, map_div₀, Complex.conj_ofReal,
      Complex.conj_conj]
    rw [slotPoint_eq m e, Complex.real_smul]
  have hdiv : ∀ e ∈ ball (0 : ℂ) 1, slotPoint m 0 + (4 / 75 : ℝ) • e ≠ 0 := fun e he =>
    slotPoint_eq m e ▸ (hne e he).1
  have hd : HasDerivAt R ((75 / 4 : ℝ) • (-((orthoSq : ℂ) * ((4 / 75 : ℝ) : ℂ)) /
      (slotPoint m 0) ^ 2)) 0 := by
    have h1 : HasDerivAt (fun e : ℂ => slotPoint m 0 + (4 / 75 : ℝ) • e) ((4 / 75 : ℝ) : ℂ) 0 := by
      simpa [Complex.real_smul] using
        ((hasDerivAt_id (0 : ℂ)).const_mul ((4 / 75 : ℝ) : ℂ)).const_add (slotPoint m 0)
    have h2 := (((hasDerivAt_const (0 : ℂ) (orthoSq : ℂ)).div h1
      (hdiv 0 (mem_ball_self one_pos))).sub_const (conj (slotPoint m 0))).const_smul (75 / 4 : ℝ)
    refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun e => rfl)).congr_deriv ?_
    simp
  have hc : ∀ᶠ y in 𝓝 (0 : ℂ), ContinuousAt R y := by
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with e he
    have h1 : ContinuousAt (fun e : ℂ => slotPoint m 0 + (4 / 75 : ℝ) • e) e := by fun_prop
    exact (((continuousAt_const (y := (orthoSq : ℂ))).div h1 (hdiv e he)).sub
      (continuousAt_const (y := conj (slotPoint m 0)))).const_smul (75 / 4 : ℝ)
  refine (Complex.isOrientationPreservingAt_of_hasDerivAt hd ?_ hc).congr hR.symm
  have h0 := (hne 0 (mem_ball_self one_pos)).1
  simp [h0, orthoSq]

/-- **An orientation-preserving symmetry of two or three slots.**  It is the end of an isotopy
from the identity through symmetries, without the reflection. -/
theorem exists_slotIsotopy_of_orientation (hS : S.card = 2 ∨ S.card = 3)
    (h : IsSlotSymmetry S g g') (hm : m ∈ S) (he : e ∈ ball (0 : ℂ) 1)
    (hor : IsOrientationPreservingAt (slotTurn g m false) e) :
    ∃ H H' : ℝ → ℂ × ℝ → ℂ × ℝ, (∀ t, IsSlotSymmetry S (H t) (H' t)) ∧
      ContinuousOn (fun p : ℝ × ℂ × ℝ => H p.1 p.2) (univ ×ˢ coneBoundaryModel false) ∧
      ContinuousOn (fun p : ℝ × ℂ × ℝ => H' p.1 p.2) (univ ×ˢ coneBoundaryModel false) ∧
      (∀ x ∈ coneBoundaryModel false, H 0 x = x) ∧ EqOn (H 1) g (coneBoundaryModel false) := by
  obtain ⟨H, H', hsym, hc, hc', h0, h1 | h1⟩ := exists_slotIsotopy hS h
  · exact ⟨H, H', hsym, hc, hc', h0, h1⟩
  exfalso
  have hcone : ∀ e ∈ ball (0 : ℂ) 1, (slotPoint m e, (-1 : ℝ)) ∈ coneBoundaryModel false :=
    fun e he => (slotPoint_mem m (mem_ball_zero_iff.1 he).le).2
  have hid : IsOrientationPreservingAt (fun e => slotTurn (H 0) m false e) 0 := by
    refine (isOrientationPreservingAt_id (0 : ℂ)).congr ?_
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with e he
    rw [slotTurn_false, h0 _ (hcone e he), slotCoord_slotPoint]
    rfl
  have hHc : ContinuousOn (fun p : ℝ × ℂ => slotTurn (H p.1) m false p.2)
      (Icc (0 : ℝ) 1 ×ˢ ball 0 1) := by
    have h2 : ContinuousOn (fun p : ℝ × ℂ => H p.1 (slotPoint m p.2, -1))
        (Icc (0 : ℝ) 1 ×ˢ ball 0 1) :=
      hc.comp (continuous_fst.prodMk
        ((continuous_slotPoint m).comp continuous_snd)).continuousOn
        fun p hp => ⟨trivial, hcone p.2 hp.2⟩
    exact ((continuousOn_fst.comp h2 (mapsTo_univ _ _)).sub continuousOn_const |>.const_smul
      (75 / 4 : ℝ)).congr fun p _ => slotTurn_false _ m p.2
  have h1' := Complex.isOrientationPreservingAt_of_family one_pos hHc
    (fun t _ => ((hsym t).injOn_slotTurn hm).2) hid
  obtain ⟨hfc, hfi⟩ := (isSlotSymmetry_coneFlip S).injOn_slotTurn hm
  obtain ⟨hgc, hgi⟩ := h.injOn_slotTurn hm
  have hcomp : IsOrientationPreservingAt (slotTurn g m false ∘ slotTurn coneFlip m false) 0 := by
    refine h1'.congr ?_
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with e he
    have h2 := (keepsSlot_coneFlip m).apply_slotTurn false (mem_ball_zero_iff.1 he).le
    simp only [slotFlip, cond_false] at h2
    rw [Function.comp_apply, slotTurn_false, slotTurn_false, h1 (hcone e he), Function.comp_apply,
      h2.1, ← slotTurn_false]
  have hmem := (isSlotSymmetry_coneFlip S).slotTurn_mem_ball hm (mem_ball_self one_pos)
  exact not_isOrientationPreservingAt_coneFlip m <|
    Complex.isOrientationPreservingAt_of_comp_left
      (hfc.continuousAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))) isOpen_ball hgc hgi hmem
      hcomp
      (LocalDegree.isOrientationPreservingAt_of_isPreconnected
        Complex.finrank_real_complex.ge isOpen_ball hgc hgi (convex_ball _ _).isPreconnected
        Subset.rfl he hmem hor)

end Canon.CraneYetter

end
