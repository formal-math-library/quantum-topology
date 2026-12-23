/-
Topological tubes of a presentation that are smooth near their cores.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.Regularise.Immersion
import Canon.Lemmas.FiniteTypeFoundations.Examples.CubeCobordism
import Canon.Lemmas.FiniteTypeFoundations.Topology.Stack.StraightPresentation

/-!
# Soft tubes

The tubes of a presentation are changed by homeomorphisms of the cube that fix the boundary.  What
stays is that they are continuous embeddings, smooth near their cores, with the framings of the
tangle, along which the surgery gives the manifold of the bottom-top tangle.

## Main definitions and results

* `FiniteTypeFoundations.RelativeKirby.IsSoftTubes`
* `FiniteTypeFoundations.RelativeKirby.IsSoftTubes.of_areTubesOf`
* `FiniteTypeFoundations.RelativeKirby.IsSoftTubes.moved`
-/

open Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations.RelativeKirby

variable {g f k : ℕ}

/-- The map is, near the core over the parameters `s`, a smooth tube along the curve with the
framing. -/
def IsCoreAlong (γ v : ℝ → Space) (s : Set ℝ) (K : ℝ × ℂ → Space) : Prop :=
  ∀ t ∈ s, (∀ᶠ p in 𝓝 ((t, 0) : ℝ × ℂ), ContDiffAt ℝ ∞ K p) ∧ K (t, 0) = γ t ∧
    ∃ c d : ℝ, 0 < c ∧ fderiv ℝ K (t, 0) (0, 1) = c • v t + d • deriv γ t

/-- The maps `K`, `J` are topological tubes of the framed tangle `S` in its box of width and height
two, smooth near the cores, along which the surgery is the tangle `B`. -/
structure IsSoftTubes (S : FramedTangleB (g + f) k) (B : BottomTopTangle g f)
    (K : ArcIndex g f → ℝ × ℂ → Space) (J : Fin k → ℝ × ℂ → Space) : Prop where
  width : S.width = 2
  height : S.height = 2
  arc_core : ∀ a, IsCoreAlong (fun t => boxToCube S.toTangleB (S.arc (finSumFinEquiv a) t))
    (fun t => boxToCubeLinear S.toTangleB (S.arcFrame (finSumFinEquiv a) t)) (Icc 0 1) (K a)
  circle_core : ∀ j, IsCoreAlong (fun t => boxToCube S.toTangleB (S.circle j t))
    (fun t => boxToCubeLinear S.toTangleB (S.circleFrame j t)) univ (J j)
  arc_continuous : ∀ a, ContinuousOn (K a) (Icc 0 1 ×ˢ closedBall 0 2)
  circle_continuous : ∀ j, ContinuousOn (J j) (univ ×ˢ closedBall 0 2)
  arc_ends : ∀ a w, ‖w‖ ≤ 2 → K a (0, w) = (endPoint a false w : Space) ∧
    K a (1, w) = (endPoint a true w : Space)
  arc_interior : ∀ a, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ w, ‖w‖ ≤ 2 → K a (t, w) ∈ openCube
  circle_interior : ∀ j t w, ‖w‖ ≤ 2 → J j (t, w) ∈ openCube ∧ J j (t + 1, w) = J j (t, w)
  arc_injOn : InjOn (fun p : ArcIndex g f × ℝ × ℂ => K p.1 p.2) {p | p.2.1 ∈ Icc 0 1 ∧ ‖p.2.2‖ ≤ 2}
  circle_injOn : InjOn (fun p : Fin k × ℝ × ℂ => J p.1 p.2) {p | p.2.1 ∈ Ico 0 1 ∧ ‖p.2.2‖ ≤ 2}
  disjoint : ∀ a j t w t' w', t ∈ Icc (0 : ℝ) 1 → ‖w‖ ≤ 2 → ‖w'‖ ≤ 2 → K a (t, w) ≠ J j (t', w')
  filled : IsFilledBy K J B

/-- The tubes of a presentation in the box of width and height two are soft tubes. -/
theorem IsSoftTubes.of_areTubesOf {S : FramedTangleB (g + f) k} {B : BottomTopTangle g f}
    {K : ArcIndex g f → ℝ × ℂ → Space} {J : Fin k → ℝ × ℂ → Space} (hw : S.width = 2)
    (hh : S.height = 2) (hT : AreTubesOf S K J) (hF : IsFilledBy K J B) :
    IsSoftTubes S B K J := by
  obtain ⟨hK, hJ, he, hi, hj, hKi, hJi, hd⟩ := hT
  exact
    { width := hw
      height := hh
      arc_core := fun a t ht => ⟨Eventually.of_forall fun p => (hK a).1.contDiffAt, (hK a).2 t ht⟩
      circle_core := fun j t ht => ⟨Eventually.of_forall fun p => (hJ j).1.contDiffAt, (hJ j).2 t ht⟩
      arc_continuous := fun a => (hK a).1.continuous.continuousOn
      circle_continuous := fun j => (hJ j).1.continuous.continuousOn
      arc_ends := he
      arc_interior := hi
      circle_interior := hj
      arc_injOn := hKi
      circle_injOn := hJi
      disjoint := hd
      filled := hF }

/-- The open cube is part of the cube. -/
private theorem openCube_sub_cube : openCube ⊆ standardCube :=
  fun _ h => ⟨h.1.le, h.2.1.le, h.2.2.le⟩

namespace IsSoftTubes

variable {S : FramedTangleB (g + f) k} {B : BottomTopTangle g f}
  {K : ArcIndex g f → ℝ × ℂ → Space} {J : Fin k → ℝ × ℂ → Space}

/-- A homeomorphism fixed outside the open cube keeps it. -/
theorem homeomorph_mem_openCube {H : Space ≃ₜ Space} (hH : ∀ x ∉ openCube, H x = x) {x : Space} :
    H x ∈ openCube ↔ x ∈ openCube := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> by_contra hn
  · exact hn (hH x hn ▸ h)
  · exact hn ((H.injective (hH _ hn)).symm ▸ h)

/-- **Soft tubes follow a homeomorphism of the cube fixed on the boundary**, along any framed
tangle whose cores and framings they still give. -/
theorem moved (h : IsSoftTubes S B K J) (H : Space ≃ₜ Space) (hH : ∀ x ∉ openCube, H x = x)
    {K' : ArcIndex g f → ℝ × ℂ → Space} {J' : Fin k → ℝ × ℂ → Space}
    {S' : FramedTangleB (g + f) k} (hw : S'.width = 2) (hh : S'.height = 2)
    (hK : ∀ a, EqOn (K' a) (H ∘ K a) (Icc 0 1 ×ˢ closedBall 0 2))
    (hJ : ∀ j, EqOn (J' j) (H ∘ J j) (univ ×ˢ closedBall 0 2))
    (hKc : ∀ a, IsCoreAlong (fun t => boxToCube S'.toTangleB (S'.arc (finSumFinEquiv a) t))
      (fun t => boxToCubeLinear S'.toTangleB (S'.arcFrame (finSumFinEquiv a) t)) (Icc 0 1) (K' a))
    (hJc : ∀ j, IsCoreAlong (fun t => boxToCube S'.toTangleB (S'.circle j t))
      (fun t => boxToCubeLinear S'.toTangleB (S'.circleFrame j t)) univ (J' j)) :
    IsSoftTubes S' B K' J' := by
  have eK : ∀ a t w, t ∈ Icc (0 : ℝ) 1 → ‖w‖ ≤ 2 → K' a (t, w) = H (K a (t, w)) :=
    fun a t w ht hw => hK a ⟨ht, mem_closedBall_zero_iff.2 hw⟩
  have eJ : ∀ j t w, ‖w‖ ≤ 2 → J' j (t, w) = H (J j (t, w)) :=
    fun j t w hw => hJ j ⟨trivial, mem_closedBall_zero_iff.2 hw⟩
  have hend : ∀ (a : ArcIndex g f) (b : Bool) (w : ℂ), H (endPoint a b w : Space) = endPoint a b w :=
    fun a b w => hH _ (mem_modelSurface_zero.1 (endPoint a b w).2).2
  have hext : cubeExterior J' = H '' cubeExterior J := by
    have h1 : H '' standardCube = standardCube := by
      ext x
      refine ⟨?_, fun hx => ⟨H.symm x, ?_, H.apply_symm_apply x⟩⟩
      · rintro ⟨y, hy, rfl⟩
        by_cases hy' : y ∈ openCube
        · exact openCube_sub_cube ((homeomorph_mem_openCube hH).2 hy')
        · rwa [hH y hy']
      · by_cases hx' : x ∈ openCube
        · exact openCube_sub_cube
            ((homeomorph_mem_openCube hH).1 (by rwa [H.apply_symm_apply]))
        · rwa [show H.symm x = x from H.injective (by rw [H.apply_symm_apply, hH x hx'])]
    rw [cubeExterior, cubeExterior, image_sdiff H.injective, h1, image_iUnion]
    congr 1
    refine iUnion_congr fun j => ?_
    rw [image_image]
    refine image_congr fun p hp => ?_
    exact eJ j p.1 p.2 (le_of_lt (lt_trans hp one_lt_two))
  obtain ⟨hh', ν, hinj, hνinj, hcov, hmeet, hpar, htub, hglue⟩ := h.filled
  have hmem : ∀ q : cubeExterior J', H.symm (q : Space) ∈ cubeExterior J := fun q => by
    obtain ⟨y, hy, e⟩ := hext.subset q.2
    rwa [← e, H.symm_apply_apply]
  let back : C(cubeExterior J', cubeExterior J) :=
    ⟨fun q => ⟨H.symm q, hmem q⟩, (H.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hback : Function.Bijective back := ⟨fun q q' e => Subtype.ext
    (H.symm.injective (congrArg Subtype.val e)), fun q => ⟨⟨H q, hext.superset
      (mem_image_of_mem H q.2)⟩, Subtype.ext (H.symm_apply_apply _)⟩⟩
  refine
    { width := hw
      height := hh
      arc_core := hKc
      circle_core := hJc
      arc_continuous := fun a =>
        (H.continuous.comp_continuousOn (h.arc_continuous a)).congr (hK a)
      circle_continuous := fun j =>
        (H.continuous.comp_continuousOn (h.circle_continuous j)).congr (hJ j)
      arc_ends := fun a w hw => ⟨?_, ?_⟩
      arc_interior := fun a t ht w hw => ?_
      circle_interior := fun j t w hw => ⟨?_, ?_⟩
      arc_injOn := fun p hp q hq e => ?_
      circle_injOn := fun p hp q hq e => ?_
      disjoint := fun a j t w t' w' ht hw hw' => ?_
      filled := ⟨hh'.comp back, ν, hinj.comp hback.1, hνinj, ?_, fun q j p e => hmeet _ j p e,
        fun q q' e => ?_, fun q a p e => ?_, fun q j t θ e => ?_⟩ }
  · rw [eK a 0 w (left_mem_Icc.2 zero_le_one) hw, (h.arc_ends a w hw).1, hend]
  · rw [eK a 1 w (right_mem_Icc.2 zero_le_one) hw, (h.arc_ends a w hw).2, hend]
  · rw [eK a t w (Ioo_subset_Icc_self ht) hw, homeomorph_mem_openCube hH]
    exact h.arc_interior a t ht w hw
  · rw [eJ j t w hw, homeomorph_mem_openCube hH]
    exact (h.circle_interior j t w hw).1
  · rw [eJ j (t + 1) w hw, eJ j t w hw, (h.circle_interior j t w hw).2]
  · refine h.arc_injOn hp hq (H.injective ?_)
    rw [← eK _ _ _ hp.1 hp.2, ← eK _ _ _ hq.1 hq.2]
    exact e
  · refine h.circle_injOn hp hq (H.injective ?_)
    rw [← eJ _ _ _ hp.2, ← eJ _ _ _ hq.2]
    exact e
  · rw [eK a t w ht hw, eJ j t' w' hw']
    exact H.injective.ne (h.disjoint a j t w t' w' ht hw hw')
  · rw [ContinuousMap.coe_comp, range_comp, hback.2.range_eq, image_univ, hcov]
  · refine hpar (back q) q' ?_
    show H.symm (q : Space) = q'
    rw [e, Homeomorph.symm_apply_eq, hH _ (mem_modelSurface_zero.1 q'.2).2]
  · refine htub (back q) a p ?_
    show H.symm (q : Space) = _
    rw [e, Homeomorph.symm_apply_eq]
    exact eK a _ _ p.1.2 (mem_closedBall_zero_iff.1 p.2.2)
  · refine hglue (back q) j t θ ?_
    show H.symm (q : Space) = _
    rw [e, Homeomorph.symm_apply_eq]
    exact eJ j t _ (by rw [Circle.norm_coe]; norm_num)

end IsSoftTubes

end FiniteTypeFoundations.RelativeKirby

end
