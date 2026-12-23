/-
The right hand sides of a damped moving equation with directions of perturbation.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.MovingAnnihilator
import Canon.InstantonFloer.Closed.Proofs.Generic.VelocityOperator
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Directions of perturbation and the damped equation

Along a solution with a damped moving equation the right hand sides contain all paths of
functions, as the functionals which kill them are pairings with paths of forms.  With the fields
of a space of decaying directions they are everything if no path of forms is orthogonal to the
range and the directions, and exactly if the 1-form row with the directions is onto the decaying
sections.

## Main definitions

* `FarTopology.InstantonClosed.fieldDirections`: the fields of a space of directions.

## Main results

* `FarTopology.InstantonClosed.mem_pathRightHandSides_of_formPart_eq_zero`: the functions.
* `FarTopology.InstantonClosed.sup_fieldDirections_eq_top`: everything, from separation.
* `FarTopology.InstantonClosed.sup_fieldDirections_eq_top_iff`: everything is onto in the forms.
-/

open Set Module Filter Topology MeasureTheory UniformSpace InstantonFloer.Closed
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M]
  [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {F : ℝ → OrientedFrame o}

/-- The bounded paths which are the fields of the directions in `S`. -/
def fieldDirections (e : OrientedFrame o) (F : ℝ → OrientedFrame o)
    (S : Submodule ℝ (smoothPaths M)) : Submodule ℝ (ℝ →ᵇ Completion (PairFields e)) where
  carrier := {g | ∃ s ∈ S, ∀ t, g t = (pathPairFields e F s t : Completion (PairFields e))}
  add_mem' := by
    rintro g g' ⟨s, hs, hg⟩ ⟨s', hs', hg'⟩
    exact ⟨s + s', add_mem hs hs', fun t => by simp [hg, hg', Completion.coe_add]⟩
  zero_mem' := ⟨0, zero_mem S, fun t => by simp [Completion.coe_zero]⟩
  smul_mem' := by
    rintro c g ⟨s, hs, hg⟩
    exact ⟨c • s, S.smul_mem c hs, fun t => by simp [hg, Completion.coe_smul]⟩

/-- The fields of a path against those of another pair as the pairs. -/
theorem inner_pathPairFields_smoothField (u c : smoothPaths M) (t : ℝ) :
    ⟪(pathPairFields e F u t : Completion (PairFields e)),
        (smoothField e c t : Completion (PairFields e))⟫ =
      ∫ z, pairInner ((u : PairPath M) t) (toPair (pathPairFields e F c t)) z
        ∂Manifold.frameVolume e.toFun := by
  rw [Completion.inner_coe, FrameFields.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show ⟪pathPairFields e F u t z, smoothField e c t z⟫ = _
  rw [pathPairFields_apply, real_inner_smul_left, ← real_inner_smul_right,
    ← pathPairFields_apply, Submodule.coe_inner, ← pairVec_toPair, ← pairVec_toPair,
    toPair_smoothField, inner_pairVec]
  rfl

variable [T2Space M]

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M] in
/-- A path of forms is its projection to the forms. -/
theorem formPart_smoothField {c : smoothPaths M} (hc : ∀ t x, ((c : PairPath M) t).1 x = 0)
    (t : ℝ) : formPart (smoothField e c t) = smoothField e c t :=
  toPair_injective <| by
    rw [toPair_formPart, toPair_smoothField]
    exact Prod.ext (funext fun x => (hc t x).symm) rfl

omit [T2Space M] in
/-- Paths with the same forms pair equally with a path of forms. -/
theorem inner_smoothField_congr {c : smoothPaths M} (hc : ∀ t x, ((c : PairPath M) t).1 x = 0)
    {p q : Completion (PairFields e)} (h : (isJetBounded_formPart (e := e)).extension p =
      (isJetBounded_formPart (e := e)).extension q) (t : ℝ) :
    ⟪p, (smoothField e c t : Completion (PairFields e))⟫ =
      ⟪q, (smoothField e c t : Completion (PairFields e))⟫ := by
  rw [← formPart_smoothField hc t, ← (isJetBounded_formPart (e := e)).extension_coe,
    ← IsJetBounded.inner_extension _ isSymmetric_formPart,
    ← IsJetBounded.inner_extension _ isSymmetric_formPart, h]

variable [ConnectedSpace M] (hF : ∀ i j, IsSmoothFamily fun t x => e.transition (F t) x i j)
  {a : ℝ} (ha : 0 ≤ a) (hFl : ∀ t, t ≤ -a → F t = F (-a)) (hFr : ∀ t, a ≤ t → F t = F a)
  {Bp Bm : Completion (PairFields e) →L[ℝ] Completion (PairFields e)} {κ C μp μm : ℝ}
  (hκ : 0 < κ) (hp : IsEndGap toCompletion (movingHessian e F a) Bp μp)
  (hm : IsEndGap toCompletion (movingHessian e F (-a)) Bm μm)
  {K : ℝ → End ℝ (PairFields e)}
  {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
  (hK : IsZeroOrderPath isConnection_trivial K B)
  (hKp : ∀ t, 0 ≤ t → ‖B t - Bp‖ ≤ C * Real.exp (-κ * t))
  (hKm : ∀ t, t ≤ 0 → ‖B t - Bm‖ ≤ C * Real.exp (κ * t))
  (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
  {G : ℝ → Form M → Form M} {α β : Form M} {A : ℝ → Form M} (hGd : HasChainRule e F G)
  (hGc : ∀ g ∈ gaugeGroup M, ∀ t B, IsConnection B →
    G t (gaugeTransform e g B) = fun a x => star (g x) * G t B a x * g x)
  (hA : IsPathSolution e F G α β A) {d d' : ℝ → ℝ} (hd : ∀ t, HasDerivAt d (d' t) t)
  (hd'c : Continuous d') (hrate : ∀ t x, d' t ≤ d t * (pathVelocity e F t x).trace)
  (hdb : ∃ Q, ∀ t, |d t| ≤ Q)
  (hD : IsMovingOperator e F K fun u t => pathLinearization e F G A u t - (d t • (u t).1, 0))
  {K' : ℝ → End ℝ (PairFields e)}
  {B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
  (hK' : IsZeroOrderPath isConnection_trivial K' B')
  (hadj : ∀ t p q, ⟪B' t p, q⟫ = ⟪p, B (-t) q⟫) (hBp : ∀ p q, ⟪Bp p, q⟫ = ⟪p, Bp q⟫)
  (hBm : ∀ p q, ⟪Bm p, q⟫ = ⟪p, Bm q⟫)

include hF hFl hFr in
omit hd in
/-- The fields of a decaying section are a bounded path. -/
theorem exists_boundedFields_frames {u : smoothPaths M} (hu : (u : PairPath M) ∈ sections e) :
    ∃ f : ℝ →ᵇ Completion (PairFields e),
      ∀ t, f t = (pathPairFields e F u t : Completion (PairFields e)) := by
  obtain ⟨δ, hδ, hb⟩ := mem_sections_iff.1 hu
  obtain ⟨hc, hbd⟩ := coe_pathPairFields_mem_weightedBounded hF hFl hFr
    (isBddPairPath_exp_smul_of_le (a' := 0) (b' := 0) (neg_nonpos.2 hδ.le) hδ.le hb)
  obtain ⟨D, hD'⟩ := hbd
  exact ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ hc D fun t => by
    simpa [weightExponent] using hD' t, fun _ => rfl⟩

include hF ha hFl hFr hK hD in
omit hd in
/-- The fields of the damped value of a section are a right hand side. -/
theorem exists_mem_pathRightHandSides {u : smoothPaths M} (hu : (u : PairPath M) ∈ sections e) :
    ∃ (w : smoothPaths M) (f : ℝ →ᵇ Completion (PairFields e)),
      (∀ t, ((w : PairPath M) t).2 = (pathLinearization e F G A u t).2) ∧
      (∀ t, f t = (pathPairFields e F w t : Completion (PairFields e))) ∧
      f ∈ pathRightHandSides toCompletion (movingHessian e F) B := by
  obtain ⟨As, hAs, hAj, -⟩ :=
    exists_orderPaths (e := e) F hF (frame_eq_clamp_of_rest ha hFl hFr)
  obtain ⟨δ, hδ, hb⟩ := mem_sections_iff.1 hu
  obtain ⟨w, hw, hwb, hweak⟩ := hD.exists_value hF hFl hFr hAs hAj hK hb
  obtain ⟨f, hf⟩ := exists_boundedFields_frames hF hFl hFr (mem_sections_iff.2 ⟨δ, hδ, hwb⟩)
  obtain ⟨x, hx⟩ := exists_boundedFields_frames hF hFl hFr hu
  refine ⟨w, f, fun t => ?_, hf, mem_pathRightHandSides.2 ⟨x, ?_⟩⟩
  · rw [← congrFun hw t]
    simp
  · rwa [show (f : ℝ → Completion (PairFields e)) = _ from funext hf,
      show (x : ℝ → Completion (PairFields e)) = _ from funext hx]

include hF ha hFl hFr hκ hp hm hK hKp hKm hM hGd hGc hA hd hd'c hrate hdb hD hK' hadj hBp hBm in
/-- **The paths of functions are right hand sides.** -/
theorem mem_pathRightHandSides_of_formPart_eq_zero {f : ℝ →ᵇ Completion (PairFields e)}
    (hf : ∀ t, (isJetBounded_formPart (e := e)).extension (f t) = 0) :
    f ∈ pathRightHandSides toCompletion (movingHessian e F) B := by
  by_contra hne
  obtain ⟨Λ, hΛf, hΛ⟩ := Submodule.exists_le_ker_of_notMem hne
  obtain ⟨c, -, hc1, -, hΛc⟩ := exists_section_of_annihilates hF ha hFl hFr hκ hp hm hK hKp hKm
    hM hGd hGc hA hd hd'c hrate hdb hD hK' hadj hBp hBm hΛ
  refine hΛf ((hΛc f).trans (integral_eq_zero_of_ae (Eventually.of_forall fun t => ?_)))
  show ⟪f t, (smoothField e c t : Completion (PairFields e))⟫ = 0
  rw [inner_smoothField_congr hc1 (q := 0) (by rw [hf, map_zero]), inner_zero_left]

variable {S : Submodule ℝ (smoothPaths M)} (hS : ∀ s ∈ S, (s : PairPath M) ∈ sections e)

include hF ha hFl hFr hκ hp hm hK hKp hKm hM hGd hGc hA hd hd'c hrate hdb hD hK' hadj hBp hBm hS in
/-- **Everything with the directions**, if no path of forms is orthogonal to the range on sections
and to the directions. -/
theorem sup_fieldDirections_eq_top
    (hsep : ∀ v ∈ sections e, (∀ t x, (v t).1 x = 0) →
      (∀ u ∈ sections e, ∫ t, ∫ z, pairInner (pathLinearization e F G A u t) (v t) z
        ∂Manifold.frameVolume e.toFun = 0) →
      (∀ s ∈ S, ∫ t, ∫ z, pairInner ((s : PairPath M) t) (v t) z
        ∂Manifold.frameVolume e.toFun = 0) → v = 0) :
    pathRightHandSides toCompletion (movingHessian e F) B ⊔ fieldDirections e F S = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun f => by_contra fun hne => ?_
  obtain ⟨Λ, hΛf, hΛ⟩ := Submodule.exists_le_ker_of_notMem hne
  obtain ⟨c, hc, hc1, horth, hΛc⟩ := exists_section_of_annihilates hF ha hFl hFr hκ hp hm hK hKp
    hKm hM hGd hGc hA hd hd'c hrate hdb hD hK' hadj hBp hBm (le_sup_left.trans hΛ)
  have hv := hsep _ (toPair_pathPairFields_mem_sections hF hFl hFr hc)
    (fun t x => by
      rw [show pathPairFields e F c t = frameFields e (F t) (smoothField (F t) c t) from rfl,
        toPair_frameFields, toPair_smoothField]
      simp [hc1 t x]) horth fun s hs => by
    obtain ⟨g, hg⟩ := exists_boundedFields_frames hF hFl hFr (hS s hs)
    refine (integral_congr_ae (Eventually.of_forall fun t => ?_)).trans ((hΛc g).symm.trans
      (LinearMap.mem_ker.1 (hΛ (Submodule.mem_sup_right ⟨s, hs, hg⟩))))
    show _ = ⟪g t, _⟫
    rw [hg, inner_pathPairFields_smoothField]
  have hc0 : c = 0 := (injective_pathPairFields (e := e) (F := F)) (funext fun t =>
    toPair_injective (by simpa using congrFun hv t))
  refine hΛf ((hΛc f).trans ?_)
  simp [hc0, Completion.coe_zero]

include hF ha hFl hFr hκ hp hm hK hKp hKm hM hGd hGc hA hd hd'c hrate hdb hD hK' hadj hBp hBm hS in
/-- **Everything is onto in the forms**: the right hand sides with the directions are all bounded
paths exactly if the 1-form row with the directions is onto the decaying sections. -/
theorem sup_fieldDirections_eq_top_iff :
    pathRightHandSides toCompletion (movingHessian e F) B ⊔ fieldDirections e F S = ⊤ ↔
      ∀ w ∈ sections e, ∃ s ∈ S, ∃ u ∈ sections e,
        ∀ t, (pathLinearization e F G A u t).2 + ((s : PairPath M) t).2 = (w t).2 := by
  refine ⟨fun h w hw => ?_, fun h => Submodule.eq_top_iff'.2 fun f => by_contra fun hne => ?_⟩
  · obtain ⟨g, hg⟩ := exists_boundedFields_frames hF hFl hFr
      (u := ⟨w, ⟨⟨hw.1, hw.2.1⟩, hw.2.2.1⟩⟩) hw
    obtain ⟨f, hf, k, ⟨s, hs, hk⟩, hfk⟩ :=
      Submodule.mem_sup.1 (h.symm ▸ Submodule.mem_top : g ∈ pathRightHandSides toCompletion
        (movingHessian e F) B ⊔ fieldDirections e F S)
    obtain ⟨x, hx⟩ := mem_pathRightHandSides.1 hf
    set ws : smoothPaths M := ⟨w, ⟨⟨hw.1, hw.2.1⟩, hw.2.2.1⟩⟩ with hws
    have hsec : ((ws - s : smoothPaths M) : PairPath M) ∈ sections e := by
      rw [AddSubgroupClass.coe_sub, ← coe_sectionsSubmodule]
      exact sub_mem (Set.ext_iff.1 coe_sectionsSubmodule _ |>.2 hw)
        (Set.ext_iff.1 coe_sectionsSubmodule _ |>.2 (hS s hs))
    obtain ⟨As, hAs, hAj, -⟩ :=
      exists_orderPaths (e := e) F hF (frame_eq_clamp_of_rest ha hFl hFr)
    have hval : (fun t => (pathPairFields e F (ws - s) t : Completion (PairFields e))) = f :=
      funext fun t => by
        simp only [map_sub, Pi.sub_apply, Completion.coe_sub, ← hg, ← hk, ← hfk]
        simp
    obtain ⟨u, hu, hDu, -⟩ := hD.exists_sections_eq hF hFl hFr hAs hAj
      (exists_eigenScale_movingHessian F) hK hκ hKp hKm hp hm hsec x (by rwa [hval])
    refine ⟨s, hs, u, hu, fun t => ?_⟩
    have := congrArg Prod.snd (congrFun hDu t)
    simp only [Prod.snd_sub, sub_zero] at this
    rw [this]
    simp [hws]
  · obtain ⟨Λ, hΛf, hΛ⟩ := Submodule.exists_le_ker_of_notMem hne
    obtain ⟨c, hc, hc1, -, hΛc⟩ := exists_section_of_annihilates hF ha hFl hFr hκ hp hm hK hKp
      hKm hM hGd hGc hA hd hd'c hrate hdb hD hK' hadj hBp hBm (le_sup_left.trans hΛ)
    obtain ⟨δ, hδ, hb⟩ := mem_sections_iff.1 hc
    obtain ⟨w, hw, hwb⟩ := exists_pathPairFields_eq hF hFl hFr
      (p := fun t => smoothField e c t) (c := -δ) (d := δ) (by
      refine (congrArg (IsBddFieldPath _) (funext fun t => toPair_injective ?_)).mp
        (hb.isBddFieldPath_fieldPath isConnection_trivial)
      rw [IsBddPairPath.toPair_fieldPath, map_smul, toPair_smoothField])
    obtain ⟨s, hs, u, hu, huw⟩ := h w (mem_sections_iff.2 ⟨δ, hδ, hwb⟩)
    obtain ⟨Du, g, hDu, hg, hgR⟩ := exists_mem_pathRightHandSides hF ha hFl hFr hK hD
      (u := ⟨u, ⟨⟨hu.1, hu.2.1⟩, hu.2.2.1⟩⟩) hu
    obtain ⟨k, hk⟩ := exists_boundedFields_frames hF hFl hFr (hS s hs)
    have h0 : Λ (g + k) = 0 := hΛ (Submodule.add_mem_sup hgR ⟨s, hs, hk⟩)
    obtain ⟨gc, hgc⟩ := exists_boundedFields_frames hF hFl hFr (u := w)
      (mem_sections_iff.2 ⟨δ, hδ, hwb⟩)
    have hgc' : ∀ t, gc t = (smoothField e c t : Completion (PairFields e)) := fun t => by
      rw [hgc, hw]
    have hself : ∫ t, ⟪gc t, gc t⟫ = 0 := by
      refine Eq.trans (integral_congr_ae (Eventually.of_forall fun t => ?_))
        ((hΛc (g + k)).symm.trans h0)
      show ⟪gc t, gc t⟫ = _
      conv_lhs => arg 3; rw [hgc']
      refine inner_smoothField_congr hc1 ?_ t
      rw [hgc, BoundedContinuousFunction.coe_add, Pi.add_apply, hg, hk, ← Completion.coe_add,
        IsJetBounded.extension_coe, IsJetBounded.extension_coe,
        ← Pi.add_apply (pathPairFields e F Du) (pathPairFields e F s), ← map_add]
      refine congrArg _ (toPair_injective ?_)
      simp only [toPair_formPart, show ∀ v : smoothPaths M, pathPairFields e F v t =
        frameFields e (F t) (smoothField (F t) v t) from fun _ => rfl, toPair_frameFields,
        toPair_smoothField, Submodule.coe_add, Pi.add_apply, Prod.snd_add, hDu, ← huw]
    obtain ⟨κ', hκ', hdec⟩ : ∃ κ' > 0, IsDecayingPath κ' gc := by
      obtain ⟨-, ⟨Dm, hDm⟩, Dp, hDp⟩ := mem_weightedBounded_weightExponent_iff.1
        (coe_pathPairFields_mem_weightedBounded hF hFl hFr hwb)
      refine ⟨δ, hδ, max Dm Dp, fun t => ?_⟩
      rw [hgc]
      rcases le_total t 0 with h' | h'
      · refine (hDm t h').trans (le_of_le_of_eq
          (mul_le_mul_of_nonneg_right (le_max_left Dm Dp) (Real.exp_pos _).le) ?_)
        rw [abs_of_nonpos h']
        ring_nf
      · refine (hDp t h').trans (le_of_le_of_eq
          (mul_le_mul_of_nonneg_right (le_max_right Dm Dp) (Real.exp_pos _).le) ?_)
        rw [abs_of_nonneg h']
    have hz := eq_zero_of_pairing_self hκ' hdec hself
    refine hΛf ((hΛc f).trans ?_)
    simp [← hgc', hz]

end FarTopology.InstantonClosed

end
