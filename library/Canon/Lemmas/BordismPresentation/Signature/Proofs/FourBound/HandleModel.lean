/-
What characterises the cobordism of the handles of a framed surgery.
-/
import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.Lemmas.BordismPresentation.Signature.FourBound.Extension
import Canon.Lemmas.BordismPresentation.Signature.FourBound.Neck
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.TraceModel
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedSurgerySublink

/-!
# The handles of a framed surgery

For surgery on framed tubes in `N` with result `N'`, a cobordism between them consists of the
product of the line with the complement of the cores and of one copy of `ℂ × ℂ` for each
component, the point `(X, Y)` off both axes at height `|Y|² - |X|²` over the tube point
`(X / |X|, |X| Y)`.  Its two ends are the negative and the positive heights, by an end profile.

## Main definitions and results

* `BordismPresentation.Signature.IsHandleModel`: the description.
* `BordismPresentation.Signature.exchangeCircles_handleTube`: old coordinates of a handle point
  exchanged.
* `BordismPresentation.Signature.IsHandleModel.exists_desc`: maps out of such a cobordism.
* `BordismPresentation.Signature.IsHandleModel.handle_eq_outMap`, `handle_eq_inMap`: handles at
  positive and at negative heights lie in the ends.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter
open Canon (IsFramedSurgeryGluing coreCircle circleDir circleDir_coe exchangeCircles
  norm_mul_circleDir)
open Canon.RokhlinTrace (handleTube)

noncomputable section

namespace BordismPresentation.Signature

open BordismB

variable {N N' : ClosedOrientedManifold 3} {ι : Type*}

/-- The maps `left` and `handle` exhibit the cobordism `H` as the handles of the surgery with
tubes `τ` and `σ` and exterior map `ψ`, its ends given by the profile `ρ`. -/
structure IsHandleModel (ρ : ℝ → ℝ) (τ : ι → Circle × ℂ → N.carrier)
    (σ : ι → Circle × ℂ → N'.carrier) (ψ : N.carrier → N'.carrier) (H : EndCobordism N N')
    (left : ℝ × N.carrier → H.carrier) (handle : ι → ℂ × ℂ → H.carrier) : Prop where
  profile : IsEndProfile ρ
  gluing : IsFramedSurgeryGluing N.orientation.toOther N'.orientation.toOther τ σ ψ
  isLocalDiffeomorphAt_left : ∀ (v : ℝ) p, p ∉ (⋃ i, coreCircle (τ i)) →
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ left (v, p)
  injOn_left : InjOn left {q | q.2 ∉ ⋃ i, coreCircle (τ i)}
  preservesAt_left : ∀ (v : ℝ) p, p ∉ (⋃ i, coreCircle (τ i)) →
    (Manifold.lineOrientation.prod N.orientation).PreservesAt H.orientation left (v, p)
  isLocalDiffeomorph_handle : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡 4) ∞ (handle i)
  handle_eq_left : ∀ i (x : ℂ × ℂ), x.1 ≠ 0 → x.2 ≠ 0 →
    handle i x = left ((handleTube x).2, τ i (handleTube x).1)
  handle_eq_handle : ∀ i j (x y : ℂ × ℂ), (x.1 = 0 ∨ x.2 = 0) → handle i x = handle j y →
    i = j ∧ x = y
  handle_ne_left : ∀ i (x : ℂ × ℂ) v p, (x.1 = 0 ∨ x.2 = 0) → p ∉ (⋃ i, coreCircle (τ i)) →
    handle i x ≠ left (v, p)
  cover : ∀ z, (∃ v p, p ∉ (⋃ i, coreCircle (τ i)) ∧ left (v, p) = z) ∨
    ∃ i x, (x.1 = 0 ∨ x.2 = 0) ∧ handle i x = z
  inMap_eq : ∀ t p, p ∉ (⋃ i, coreCircle (τ i)) → H.inMap (t, p) = left (-ρ (-t), p)
  outMap_eq : ∀ t p, p ∉ (⋃ i, coreCircle (τ i)) → H.outMap (t, ψ p) = left (ρ t, p)
  inMap_core : ∀ i t (z : Circle), H.inMap (t, τ i (z, 0)) = handle i ((√(ρ (-t)) : ℂ) * z, 0)
  outMap_core : ∀ i t (z : Circle), H.outMap (t, σ i (z, 0)) = handle i (0, (√(ρ t) : ℂ) * z)

/-- The exchanged tube point of a number is its direction. -/
theorem exp_arg_eq_circleDir {d : ℂ} (hd : d ≠ 0) : Circle.exp d.arg = circleDir d := by
  refine Subtype.ext ?_
  rw [circleDir_coe hd, Circle.coe_exp, eq_inv_mul_iff_mul_eq₀ (by simpa using hd)]
  exact Complex.norm_mul_exp_arg_mul_I d

/-- The exchange of circles of the old coordinates of a handle point. -/
theorem exchangeCircles_handleTube {x : ℂ × ℂ} (h1 : x.1 ≠ 0) (h2 : x.2 ≠ 0) :
    exchangeCircles (handleTube x).1 = (circleDir x.2, (‖x.2‖ : ℂ) * x.1) := by
  refine Prod.ext ?_ ?_
  · show Circle.exp ((handleTube x).1.2).arg = _
    rw [show ((handleTube x).1.2).arg = x.2.arg from
      Complex.arg_real_mul _ (norm_pos_iff.2 h1), exp_arg_eq_circleDir h2]
  · show (‖(handleTube x).1.2‖ : ℂ) * circleDir x.1 = _
    rw [show ‖(handleTube x).1.2‖ = ‖x.1‖ * ‖x.2‖ by simp [handleTube], Complex.ofReal_mul,
      mul_comm (‖x.1‖ : ℂ), mul_assoc, norm_mul_circleDir]

namespace IsHandleModel

variable {ρ : ℝ → ℝ} {τ : ι → Circle × ℂ → N.carrier} {σ : ι → Circle × ℂ → N'.carrier}
  {ψ : N.carrier → N'.carrier} {H : EndCobordism N N'} {left : ℝ × N.carrier → H.carrier}
  {handle : ι → ℂ × ℂ → H.carrier} (hH : IsHandleModel ρ τ σ ψ H left handle)

include hH

/-- A point of a handle at positive height lies in the outgoing end. -/
theorem handle_eq_outMap (i : ι) (x : ℂ × ℂ) (hx : 0 < (handleTube x).2) :
    ∃ t, ρ t = (handleTube x).2 ∧
      handle i x = H.outMap (t, σ i (circleDir x.2, (‖x.2‖ : ℂ) * x.1)) := by
  obtain ⟨t, ht⟩ := hH.profile.range_eq.ge hx
  have h2 : x.2 ≠ 0 := fun h => by
    have : (handleTube x).2 ≤ 0 := by simp [handleTube, h]
    linarith
  refine ⟨t, ht, ?_⟩
  by_cases h1 : x.1 = 0
  · obtain ⟨a, b⟩ := x
    obtain rfl : a = 0 := h1
    have hb : √(ρ t) = ‖b‖ := by rw [ht]; simp [handleTube, Real.sqrt_sq (norm_nonneg b)]
    have := hH.outMap_core i t (circleDir b)
    rw [hb, norm_mul_circleDir] at this
    simpa using this.symm
  · have hq : ((handleTube x).1).2 ≠ 0 := mul_ne_zero (by simpa using h1) h2
    have hmem : τ i (handleTube x).1 ∉ ⋃ j, coreCircle (τ j) := fun hm => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 hm
      exact hH.gluing.notMem_core i j hq hj
    rw [hH.handle_eq_left i x h1 h2, ← ht, ← hH.outMap_eq t _ hmem]
    refine congrArg (fun y => H.outMap (t, y)) ?_
    rw [hH.gluing.gluing i (handleTube x).1.1 _ hq]
    exact congrArg (σ i) (exchangeCircles_handleTube h1 h2)

/-- A point of a handle at negative height lies in the incoming end. -/
theorem handle_eq_inMap (i : ι) (x : ℂ × ℂ) (hx : (handleTube x).2 < 0) :
    ∃ t, -ρ (-t) = (handleTube x).2 ∧ handle i x = H.inMap (t, τ i (handleTube x).1) := by
  obtain ⟨s, hs⟩ := hH.profile.range_eq.ge (show (0 : ℝ) < -(handleTube x).2 by linarith)
  have h1 : x.1 ≠ 0 := fun h => by
    have : 0 ≤ (handleTube x).2 := by simp [handleTube, h]
    linarith
  refine ⟨-s, by rw [neg_neg, hs, neg_neg], ?_⟩
  by_cases h2 : x.2 = 0
  · obtain ⟨a, b⟩ := x
    obtain rfl : b = 0 := h2
    have ha : √(ρ s) = ‖a‖ := by rw [hs]; simp [handleTube, Real.sqrt_sq (norm_nonneg a)]
    have := hH.inMap_core i (-s) (circleDir a)
    rw [neg_neg, ha, norm_mul_circleDir] at this
    simpa [handleTube] using this.symm
  · rw [hH.handle_eq_left i x h1 h2, hH.inMap_eq, neg_neg, hs, neg_neg]
    intro hm
    obtain ⟨j, hj⟩ := mem_iUnion.1 hm
    exact hH.gluing.notMem_core i j (mul_ne_zero (by simpa using h1) h2) hj

/-- **Maps out of the handles**: maps of the level part and of the handles which agree where these
meet give one map; it is a local diffeomorphism, preserves orientation and is injective when they
are. -/
theorem exists_desc {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W]
    [IsManifold (𝓡 4) ∞ W] (oW : Manifold.Orientation (𝓡 4) W) (fL : ℝ × N.carrier → W)
    (fH : ι → ℂ × ℂ → W)
    (hcompat : ∀ i (x : ℂ × ℂ), x.1 ≠ 0 → x.2 ≠ 0 →
      fH i x = fL ((handleTube x).2, τ i (handleTube x).1))
    (hL : ∀ v p, p ∉ (⋃ i, coreCircle (τ i)) →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ fL (v, p))
    (hh : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡 4) ∞ (fH i))
    (hp : ∀ v p, p ∉ (⋃ i, coreCircle (τ i)) →
      (Manifold.lineOrientation.prod N.orientation).PreservesAt oW fL (v, p)) :
    ∃ G : H.carrier → W, (∀ v p, p ∉ (⋃ i, coreCircle (τ i)) → G (left (v, p)) = fL (v, p)) ∧
      (∀ i x, G (handle i x) = fH i x) ∧ IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ G ∧
      H.orientation.Preserves oW G ∧
      (InjOn fL {q | q.2 ∉ ⋃ i, coreCircle (τ i)} →
        (∀ i j (x y : ℂ × ℂ), (x.1 = 0 ∨ x.2 = 0) → (y.1 = 0 ∨ y.2 = 0) → fH i x = fH j y →
          i = j ∧ x = y) →
        (∀ i (x : ℂ × ℂ) v p, (x.1 = 0 ∨ x.2 = 0) → p ∉ (⋃ i, coreCircle (τ i)) →
          fH i x ≠ fL (v, p)) → Injective G) := by
  classical
  let P : H.carrier → W → Prop := fun z w =>
    (∀ v p, p ∉ (⋃ i, coreCircle (τ i)) → left (v, p) = z → w = fL (v, p)) ∧
      ∀ i x, handle i x = z → w = fH i x
  have hsplit : ∀ i (x : ℂ × ℂ), (x.1 = 0 ∨ x.2 = 0) ∨ ((x.1 ≠ 0 ∧ x.2 ≠ 0) ∧
      τ i (handleTube x).1 ∉ ⋃ j, coreCircle (τ j)) := fun i x => by
    by_cases h : x.1 = 0 ∨ x.2 = 0
    · exact .inl h
    push Not at h
    refine .inr ⟨h, fun hm => ?_⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 hm
    exact hH.gluing.notMem_core i j (mul_ne_zero (by simpa using h.1) h.2) hj
  have hex : ∀ z, ∃ w, P z w := fun z => by
    rcases hH.cover z with ⟨v, p, hpC, rfl⟩ | ⟨i, x, hx, rfl⟩
    · refine ⟨fL (v, p), fun v' p' hp' he => by rw [hH.injOn_left hp' hpC he], fun i x he => ?_⟩
      rcases hsplit i x with hx | ⟨⟨h1, h2⟩, hm⟩
      · exact absurd he (hH.handle_ne_left i x v p hx hpC)
      · rw [hH.handle_eq_left i x h1 h2] at he
        rw [hcompat i x h1 h2, hH.injOn_left hm hpC he]
    · refine ⟨fH i x, fun v p hpC he => absurd he.symm (hH.handle_ne_left i x v p hx hpC),
        fun j y he => ?_⟩
      obtain ⟨rfl, rfl⟩ := hH.handle_eq_handle i j x y hx he.symm
      rfl
  choose G hG using hex
  have hGl : ∀ v p, p ∉ (⋃ i, coreCircle (τ i)) → G (left (v, p)) = fL (v, p) :=
    fun v p hpC => (hG _).1 v p hpC rfl
  have hGh : ∀ i x, G (handle i x) = fH i x := fun i x => (hG _).2 i x rfl
  have hloc : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ G := fun z => by
    rcases hH.cover z with ⟨v, p, hpC, rfl⟩ | ⟨i, x, -, rfl⟩
    · refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
        (hH.isLocalDiffeomorphAt_left v p hpC) (hL v p hpC) ?_
      filter_upwards [(hH.gluing.isOpen_compl_core.preimage continuous_snd).mem_nhds
        (show (v, p).2 ∈ (⋃ i, coreCircle (τ i))ᶜ from hpC)] with q hq using hGl q.1 q.2 hq
    · exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
        (hH.isLocalDiffeomorph_handle i x) (hh i x) (Eventually.of_forall (hGh i))
  have hpresL : ∀ v p, p ∉ (⋃ i, coreCircle (τ i)) →
      H.orientation.PreservesAt oW G (left (v, p)) := fun v p hpC => by
    refine Manifold.Orientation.PreservesAt.of_comp_right (hH.preservesAt_left v p hpC) ?_
      ((hloc _).mdifferentiableAt (by simp))
      ((hH.isLocalDiffeomorphAt_left v p hpC).mdifferentiableAt (by simp))
    refine (hp v p hpC).congr_of_eventuallyEq ?_
    filter_upwards [(hH.gluing.isOpen_compl_core.preimage continuous_snd).mem_nhds
      (show (v, p).2 ∈ (⋃ i, coreCircle (τ i))ᶜ from hpC)] with q hq using (hGl q.1 q.2 hq).symm
  refine ⟨G, hGl, hGh, hloc, fun z => ?_, fun hinj hax hne z w hzw => ?_⟩
  · rcases hH.cover z with ⟨v, p, hpC, rfl⟩ | ⟨i, x, -, rfl⟩
    · exact hpresL v p hpC
    refine Manifold.Orientation.preservesAt_of_mem_closure_of_isLocalDiffeomorphAt (by simp)
      (hloc _) (closure_mono ?_ (image_closure_subset_closure_image
        (hH.isLocalDiffeomorph_handle i).contMDiff.continuous (mem_image_of_mem (handle i)
          (((dense_compl_singleton (0 : ℂ)).prod (dense_compl_singleton (0 : ℂ))) x))))
    rintro _ ⟨y, ⟨h1, h2⟩, rfl⟩
    rcases hsplit i y with hy | ⟨-, hm⟩
    · exact absurd hy (not_or.2 ⟨h1, h2⟩)
    · show H.orientation.PreservesAt oW G (handle i y)
      rw [hH.handle_eq_left i y h1 h2]
      exact hpresL _ _ hm
  · rcases hH.cover z with ⟨v, p, hpC, rfl⟩ | ⟨i, x, hx, rfl⟩ <;>
      rcases hH.cover w with ⟨v', p', hpC', rfl⟩ | ⟨j, y, hy, rfl⟩
    · rw [hGl v p hpC, hGl v' p' hpC'] at hzw
      exact congrArg left (hinj hpC hpC' hzw)
    · rw [hGl v p hpC, hGh] at hzw
      exact absurd hzw.symm (hne j y v p hy hpC)
    · rw [hGh, hGl v' p' hpC'] at hzw
      exact absurd hzw (hne i x v' p' hx hpC')
    · rw [hGh, hGh] at hzw
      obtain ⟨rfl, rfl⟩ := hax i j x y hx hy hzw
      rfl

end IsHandleModel

end BordismPresentation.Signature
