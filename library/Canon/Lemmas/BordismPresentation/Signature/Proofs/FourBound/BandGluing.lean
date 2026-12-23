/-
The surgery between the two slices of a band of saddles.
-/
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.BandTime
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SeifertTubeExists

/-!
# The surgery between the slices of a band

The feet of the sides of a band, their discs conjugated where necessary, are oriented tubes in the
first slice, the feet of the other sides are tubes in the second, and the exit map is the surgery
gluing between them.

## Main results

* `BordismPresentation.Signature.IsFlowBand.exists_flip`: the choice of the conjugations.
* `BordismPresentation.Signature.IsFlowBand.isFramedSurgeryGluing`: the gluing.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function
open Canon
open Canon.FlowHandle (boxFlow boxDomain boxOrbits boxExtend IsFlowBox)
open Canon.BorromeanTubes (squeeze)
open Canon.Link (discFlip)

noncomputable section

attribute [local instance] finrank_real_complex_fact'

namespace BordismPresentation.Signature

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
  [IsManifold (𝓡 4) ∞ X] {o : Manifold.Orientation (𝓡 4) X}
  {V : X → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → X → X} {A K A' K' : Set X}
  {Y Y' : BordismB.ClosedOrientedManifold 3} {κ : Y.carrier → X} {κ' : Y'.carrier → X}
  {J : Type} {c : J → ℂ × ℂ → X} [Nonempty Y.carrier]

omit [IsManifold (𝓡 4) ∞ X] [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] in
/-- The foot of a box with its second plane conjugated is the foot at the conjugated point. -/
theorem sideCoord_discFlip (c : ℂ × ℂ → X) (b : Bool) (q : Circle × ℂ) :
    sideCoord φ κ (fun p => c (p.1, discFlip b p.2)) q =
      sideCoord φ κ c (q.1, discFlip b q.2) := by
  have hn : ‖discFlip b q.2‖ = ‖q.2‖ := by cases b <;> simp [discFlip]
  simp only [sideCoord, sidePoint, squeeze_one, map_smul, hn]

namespace IsFlowBand

variable (hA : IsFlowEnd φ V o A K κ) (hA' : IsFlowEnd φ V o A' K' κ')
  (h : IsFlowBand φ A A' κ κ' c)

include hA h in
/-- With the discs of some boxes conjugated all feet are oriented tubes. -/
theorem exists_flip : ∃ b : J → Bool, ∀ j,
    IsOrientedTube Y.orientation.toOther
      (coreCircle fun q => (sideCoord φ κ (fun p => c j (p.1, discFlip (b j) p.2)) q).2)
      fun q => (sideCoord φ κ (fun p => c j (p.1, discFlip (b j) p.2)) q).2 := by
  have hb : ∀ j, ∃ b : Bool, IsOrientedTube Y.orientation.toOther
      (coreCircle fun q => (sideCoord φ κ (fun p => c j (p.1, discFlip b p.2)) q).2)
      fun q => (sideCoord φ κ (fun p => c j (p.1, discFlip b p.2)) q).2 := by
    intro j
    simp only [sideCoord_discFlip]
    rcases isOrientedTube_or_discConj (h.isOpenEmbedding_foot hA j)
      (h.isLocalDiffeomorph_foot hA j) rfl with ht | ht
    · refine ⟨false, ?_⟩
      simpa [discFlip, coreCircle] using ht
    · refine ⟨true, ?_⟩
      have e : coreCircle (fun q : Circle × ℂ => (sideCoord φ κ (c j) (q.1, discFlip true q.2)).2) =
          range fun z : Circle => (sideCoord φ κ (c j) (z, 0)).2 :=
        congrArg range (funext fun z => by simp)
      rw [e]
      exact ht
  exact ⟨fun j => (hb j).choose, fun j => (hb j).choose_spec⟩

omit [Nonempty Y.carrier] in
include h in
/-- The middle of the other side of a box is on its cocore. -/
theorem boxExtend_swap_sidePoint (hφ : IsFlowOf φ V) (j : J) {q : Circle × ℂ} (hq : q.2 = 0) :
    boxExtend φ (c j) (0, (q.1 : ℂ)) = c j (sidePoint q).swap := by
  rw [(h.isFlowBox j).boxExtend_of_mem hφ (by simp [boxOrbits])
    ⟨by simp, (Circle.norm_coe _).trans_lt one_lt_two⟩]
  simp [sidePoint, hq, Canon.BorromeanTubes.squeeze_zero]

variable [Nonempty Y'.carrier]

include hA hA' h in
/-- The feet of the other sides are embedded and disjoint. -/
theorem cofoot_injective {i j : J} {q q' : Circle × ℂ}
    (he : (cofootCoord φ κ' (c i) q).2 = (cofootCoord φ κ' (c j) q').2) : i = j ∧ q = q' := by
  have hφ := hA.isFlow
  obtain ⟨s, e⟩ : ∃ s, φ s (c i (sidePoint q).swap) = c j (sidePoint q').swap := by
    refine ⟨-(cofootCoord φ κ' (c j) q').1 + (cofootCoord φ κ' (c i) q).1, ?_⟩
    rw [hφ.map_add, h.flow_cofoot hA hA', he, ← h.flow_cofoot hA hA', hφ.neg_apply]
  -- a side off its core and the middle of the other are on different orbits
  have hne : ∀ {i j : J} {q q' : Circle × ℂ} {s : ℝ}, q.2 = 0 → q'.2 ≠ 0 →
      φ s (c i (sidePoint q).swap) ≠ c j (sidePoint q').swap := by
    intro i j q q' s hq hq' e
    have e' := flow_sidePoint (φ := φ) (h.isFlowBox j) (exchangeCircles_snd_ne_zero hq')
    rw [exchangeCircles_exchangeCircles hq', ← e, ← h.boxExtend_swap_sidePoint hφ i hq] at e'
    refine h.cocore_notMem_range hA i (q.1 : ℂ) ((hA.flow_mem_range_orbitPoint_iff s).1 ?_)
    rw [← e', hA.flow_mem_range_orbitPoint_iff]
    exact h.sidePoint_mem_range j _
  by_cases hq : q.2 = 0 <;> by_cases hq' : q'.2 = 0
  · rw [← h.boxExtend_swap_sidePoint hφ i hq, ← h.boxExtend_swap_sidePoint hφ j hq',
      h.flow_cocore hφ] at e
    obtain ⟨hij, hz⟩ := h.cocore_injective hφ e
    have hs := congrArg norm hz
    rw [norm_smul, Circle.norm_coe, Circle.norm_coe, mul_one,
      Real.norm_of_nonneg (Real.exp_pos _).le] at hs
    rw [hs, one_smul] at hz
    exact ⟨hij, Prod.ext (Circle.ext hz) (hq.trans hq'.symm)⟩
  · exact absurd e (hne hq hq')
  · exact absurd (show φ (-s) (c j (sidePoint q').swap) = c i (sidePoint q).swap by
      rw [← e, hφ.neg_apply]) (hne hq' hq)
  · have e₁ := flow_sidePoint (φ := φ) (h.isFlowBox i) (exchangeCircles_snd_ne_zero hq)
    have e₂ := flow_sidePoint (φ := φ) (h.isFlowBox j) (exchangeCircles_snd_ne_zero hq')
    rw [exchangeCircles_exchangeCircles hq] at e₁
    rw [exchangeCircles_exchangeCircles hq'] at e₂
    have e₃ : φ (-crossTime (exchangeCircles q') + (s + crossTime (exchangeCircles q)))
        (c i (sidePoint (exchangeCircles q))) = c j (sidePoint (exchangeCircles q')) := by
      rw [hφ.map_add, hφ.map_add, e₁, e, ← e₂, hφ.neg_apply]
    obtain ⟨h₁, h₂⟩ := h.side_once i j _ _ (norm_sidePoint _).1 (norm_sidePoint _).2.le
      (norm_sidePoint _).1 (norm_sidePoint _).2.le _ e₃
    refine ⟨h₁, ?_⟩
    rw [← exchangeCircles_exchangeCircles hq, ← exchangeCircles_exchangeCircles hq',
      injective_sidePoint h₂]

include hA hA' h in
/-- The feet of the other sides are a local diffeomorphism of the solid torus. -/
theorem isLocalDiffeomorph_cofoot (j : J) :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ fun q => (cofootCoord φ κ' (c j) q).2 := by
  refine isLocalDiffeomorph_sideCoord_snd (φ := fun t => φ (-t)) hA.isFlow.reverse
    (isLocalDiffeomorph_orbitPoint_reverse hA'.isLocalDiffeomorph_orbitPoint) ?_
    (h.isFlowBox j).swap fun q => range_orbitPoint_reverse.symm ▸ h.coside_mem_range hA hA' j q
  rintro ⟨t, y⟩ ⟨t', y'⟩ e
  simpa using hA'.injective (a₁ := (-t, y)) (a₂ := (-t', y')) e

include hA hA' h in
/-- Off the cores the exit map is onto the points off the cores of the other feet. -/
theorem image_exitMap [T2Space X] :
    exitMap φ κ κ' '' (cores φ κ c)ᶜ =
      (⋃ j, coreCircle fun q => (cofootCoord φ κ' (c j) q).2)ᶜ := by
  have hφ := hA.isFlow
  ext y'
  simp only [mem_compl_iff, mem_iUnion, coreCircle, mem_range, mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩ ⟨j, z, hz⟩
    have e : φ (cofootCoord φ κ' (c j) (z, 0)).1 (boxExtend φ (c j) (0, (z : ℂ))) =
        φ (exitTime φ κ κ' y) (κ y) := by
      rw [h.boxExtend_swap_sidePoint hφ j (q := (z, 0)) rfl, h.flow_cofoot hA hA', hz,
        h.flow_exit hA hA' hy]
    refine h.cocore_notMem_range hA j (z : ℂ)
      ((hA.flow_mem_range_orbitPoint_iff (cofootCoord φ κ' (c j) (z, 0)).1).1 ?_)
    rw [e]
    exact ⟨(_, y), rfl⟩
  · intro hy'
    have hmem : κ' y' ∈ range (orbitPoint φ κ) := by
      by_contra hn
      by_cases hyA : κ' y' ∈ A
      · refine hA'.notMem_range_of_isCompact hA.isCompact_diff_range
          (fun x hx => h.subset hx.1) (fun x hx t => ⟨hA.flow_mem x hx.1 t,
            fun hm => hx.2 ((hA.flow_mem_range_orbitPoint_iff t).1 hm)⟩)
          (show κ' y' ∈ A \ range (orbitPoint φ κ) from ⟨hyA, hn⟩) ⟨(0, y'), hφ.map_zero _⟩
      obtain ⟨j, w, hw : boxExtend φ (c j) (0, w) = κ' y'⟩ :=
        mem_iUnion.1 (h.diff_eq.subset ⟨hA'.mem y', hyA⟩)
      rcases eq_or_ne w 0 with rfl | hw0
      · refine hA'.notMem_range_of_fixed (x := κ' y') (fun t => ?_) ⟨(0, y'), hφ.map_zero _⟩
        rw [← hw, h.flow_cocore hφ, smul_zero]
      have hn0 := norm_pos_iff.2 hw0
      let z : Circle := ⟨‖w‖⁻¹ • w, mem_sphere_zero_iff_norm.2 (by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn0.ne'])⟩
      refine hy' ⟨j, z, ?_⟩
      have e : orbitPoint φ κ' ((0 : ℝ), y') = orbitPoint φ κ'
          (Real.log ‖w‖ + -(cofootCoord φ κ' (c j) (z, 0)).1,
            (cofootCoord φ κ' (c j) (z, 0)).2) := by
        show φ 0 (κ' y') = φ _ (κ' _)
        rw [hφ.map_zero, hφ.map_add, ← h.flow_cofoot hA hA', hφ.neg_apply,
          ← h.boxExtend_swap_sidePoint hφ j (q := (z, 0)) rfl, h.flow_cocore hφ,
          Real.exp_log hn0, ← hw, show (z : ℂ) = ‖w‖⁻¹ • w from rfl, smul_smul,
          mul_inv_cancel₀ hn0.ne', one_smul]
      exact (Prod.ext_iff.1 (hA'.injective e)).2.symm
    obtain ⟨⟨t, y⟩, e⟩ := hmem
    have hy : orbitPoint φ κ' (-t, y') = κ y := by
      rw [orbitPoint, ← show φ t (κ y) = κ' y' from e, hφ.neg_apply]
    refine ⟨y, (h.mem_range_exit_iff hA hA' y).1 ⟨_, hy⟩, ?_⟩
    rw [exitMap, ← hy]
    exact congrArg Prod.snd (leftInverse_invFun hA'.injective ((-t, y') : ℝ × Y'.carrier))

include hA hA' h in
/-- The exit map is the gluing of the surgery on the feet, when these are oriented and it is
positive. -/
theorem isFramedSurgeryGluing [Finite J] [T2Space X]
    (hor : ∀ j, IsOrientedTube Y.orientation.toOther
      (coreCircle fun q => (sideCoord φ κ (c j) q).2) fun q => (sideCoord φ κ (c j) q).2)
    (hpsi : ∀ y ∉ cores φ κ c, Y.orientation.PreservesAt Y'.orientation (exitMap φ κ κ') y) :
    IsFramedSurgeryGluing Y.toOther.orientation Y'.toOther.orientation
      (fun j q => (sideCoord φ κ (c j) q).2) (fun j q => (cofootCoord φ κ' (c j) q).2)
      (exitMap φ κ κ') where
  link :=
    { tube := hor
      disjoint := fun i j hij => disjoint_left.2 fun y ⟨q, e⟩ ⟨q', e'⟩ =>
        hij (h.foot_injective hA (e.trans e'.symm)).1
      finite := ‹_› }
  newTube_isOpenEmbedding j := .of_continuous_injective_isOpenMap
    (h.isLocalDiffeomorph_cofoot hA hA' j).isLocalHomeomorph.continuous
    (fun _ _ he => (h.cofoot_injective hA hA' he).2)
    (h.isLocalDiffeomorph_cofoot hA hA' j).isLocalHomeomorph.isOpenMap
  newTube_isLocalDiffeomorph := h.isLocalDiffeomorph_cofoot hA hA'
  newTube_disjoint i j hij := disjoint_left.2 fun y ⟨z, e⟩ ⟨z', e'⟩ =>
    hij (h.cofoot_injective hA hA' (e.trans e'.symm)).1
  contMDiffOn _ hy := (contMDiffAt_snd.comp _ (h.contMDiffAt_exit hA hA' hy)).contMDiffWithinAt
  injOn y hy y' hy' e := by
    have e' : orbitPoint φ κ (exitTime φ κ κ' y, y) = orbitPoint φ κ (exitTime φ κ κ' y', y') :=
      (h.flow_exit hA hA' hy).trans ((congrArg κ' e).trans (h.flow_exit hA hA' hy').symm)
    exact (Prod.ext_iff.1 (hA.injective e')).2
  image_compl := h.image_exitMap hA hA'
  orientation y hy := by
    exact (Manifold.Orientation.preservesAt_iff_other ..).1
      (hpsi y fun hm => let ⟨j, hj⟩ := mem_iUnion.1 hm; hy j hj)
  gluing j z x hx := (h.exitMap_tube hA hA' j (q := (z, x)) hx).1

end IsFlowBand

end BordismPresentation.Signature

end
