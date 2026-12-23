/-
The rigid solution near a spliced pair has the product of the signs.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.CompositeExist
import Canon.InstantonFloer.Closed.Proofs.Gluing.RigidSignFamily
import Canon.InstantonFloer.Closed.Proofs.Gluing.SolutionSigns
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.CompositeEnd

/-!
# The sign of a composite solution

Given the switch theories, the operators along the spliced path of a pair are glued from those of
the two solutions and have the product of the signs.  A rigid solution near the spliced path ends
at a nearby transform of its late end, so it has the same sign.

* `FarTopology.InstantonClosed.compositeFrame`: the composite frames.
* `FarTopology.InstantonClosed.eventually_isRigidSign_composite`: the sign.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border)

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element} (H : Homotopy P π P' π')
  (K : Homotopy P' π' P π)

/-- The frames of the first data translated back by `T` up to the time `0`, then those of the
second translated forward by `T`. -/
def compositeFrame (T t : ℝ) : OrientedFrame o :=
  if t ≤ 0 then H.frame (t + T) else K.frame (t - T)

/-- At large lengths these are the only composite frames. -/
theorem eq_compositeFrame {T : ℝ} {F : ℝ → OrientedFrame o}
    (hl : ∀ t ≤ 0, F t = H.frame (t + T)) (hr : ∀ t, 0 ≤ t → F t = K.frame (t - T)) :
    F = compositeFrame H K T := funext fun t => by
  unfold compositeFrame
  split_ifs with h
  exacts [hl t h, hr t (le_of_not_ge h)]

variable [CompactSpace M] [T2Space M] (d : OrientationData P π)
  (d' : OrientationData P' π') {a z : IrreducibleCriticalClass P π}
  {b : IrreducibleCriticalClass P' π'} {L L' : ℝ → Form M} {h k : M → ℍ[ℝ]} {s s' : ℤ}

/-- **The product of the signs**: hsign of `eventually_rigidMap_composite`, where paths near the
constant one at the late end and paths near the spliced ones have no kernel. -/
theorem eventually_isRigidSign_composite
    (hH : HasMovingSwitchTheory P π P' π' fun _ : Unit => H.operatorAt)
    (hK : HasMovingSwitchTheory P' π' P π fun _ : Unit => K.operatorAt) (hS : HasSwitchTheory P π)
    (hglue : HasSplicedSwitchTheory P π P' π' P π H.operatorAt K.operatorAt
      (fun T => pathOperatorAt e (compositeFrame H K T) (concatGradient H K T)) 0)
    (hcomp : ∀ᶠ T in atTop, HasMovingSwitchTheory P π P π fun _ : Unit =>
      pathOperatorAt e (compositeFrame H K T) (concatGradient H K T))
    (htail : ∀ᶠ T in atTop, HasSplicedSwitchTheory P π P π P π
      (pathOperatorAt e (compositeFrame H K T) (concatGradient H K T))
      (fun _ => hessian P π)
      (fun _ => pathOperatorAt e (compositeFrame H K T) (concatGradient H K T)) (-1))
    (hend : ∀ g ∈ gaugeGroup M, ∃ η > 0, ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ A,
      IsEndPath e p q A → (∀ t i x, ‖A t i x - gaugeTransform e g (d.rep z) i x‖ ≤ η) →
        ∃ c, c.m = 0 ∧ c.n = 0 ∧ IsPathFraming e (fun t => hessian P π (A t)) c)
    (hL : (L, h) ∈ H.indexZeroSolutions d d' a b) (hL' : (L', k) ∈ K.indexZeroSolutions d' d b z)
    (hnear : ∃ ρ > 0, ∀ᶠ T in atTop, ∀ q ∈ criticalSet P π, ∀ C, IsEndPath e (d.rep a) q C →
      (∀ t i x, ‖C t i x - compositePath K d' b h L L' T t i x‖ ≤ ρ) →
        ∃ c, c.m = 0 ∧ c.n = 0 ∧ IsPathFraming e (fun t => pathOperatorAt e (compositeFrame H K T)
          (concatGradient H K T) t (C t)) c)
    (hs : H.IsSolutionSign d d' a b L s) (hs' : K.IsSolutionSign d' d b z L' s') :
    ∃ ε > 0, ∀ᶠ T in atTop, ∀ F : ℝ → OrientedFrame o,
      (∀ t ≤ 0, F t = H.frame (t + T)) → (∀ t, 0 ≤ t → F t = K.frame (t - T)) →
        ∀ u ∈ rigidSolutions F (concatGradient H K T) d a z,
          (∀ t i x, ‖u t i x - compositePath K d' b h L L' T t i x‖ ≤ ε) →
            ∀ σ, IsRigidSign F (concatGradient H K T) d a z u σ ↔ σ = s * s' := by
  obtain ⟨ρ, hρ, hnear⟩ := hnear
  have hkh := mul_mem_gaugeGroup hL'.1 hL.1
  have hzc := gaugeTransform_mem_criticalSet P π hkh (rep_mem_criticalSet d z)
  obtain ⟨η, hη, hzero⟩ := hend _ hkh
  obtain ⟨δ, hδ, hmove⟩ := exists_radius_isPathSign_moved_end (ε := min ρ η) hS d hzc
    (isIrreducible_gaugeTransform (isIrreducible_rep d z) hkh)
    (fun p hp q hq A hA hn => hzero p hp q hq A hA fun t i x =>
      (hn t i x).trans (min_le_right _ _)) (lt_min hρ hη)
  have hfa := isEndFraming_pointFraming d (rep_mem_criticalSet d a) (isIrreducible_rep d a)
  have hfb := isEndFraming_pointFraming d' (rep_mem_criticalSet d' b) (isIrreducible_rep d' b)
  rw [pointFraming_rep] at hfa hfb
  have hfr : ∀ g ∈ gaugeGroup M, IsEndFraming P π (gaugeTransform e g (d.rep z))
      ((d.framing z).transport (gaugeConj g) (gaugeConj g⁻¹)) := fun g hg => by
    rw [← pointFraming_rep_gauge d z hg]
    exact isEndFraming_pointFraming d (gaugeTransform_mem_criticalSet P π hg
      (rep_mem_criticalSet d z)) (isIrreducible_gaugeTransform (isIrreducible_rep d z) hg)
  have hfh : IsEndFraming P' π' (gaugeTransform e' h (d'.rep b))
      ((d'.framing b).transport (gaugeConj h) (gaugeConj h⁻¹)) := by
    rw [← pointFraming_rep_gauge d' b hL.1]
    exact isEndFraming_pointFraming d' (gaugeTransform_mem_criticalSet P' π' hL.1
      (rep_mem_criticalSet d' b)) (isIrreducible_gaugeTransform (isIrreducible_rep d' b) hL.1)
  have hfk := hfr k hL'.1
  have hfz := hfr _ hkh
  -- the two pieces
  have h₁ := hH.switchable () _ _ _ _ _ hfa hfh (isEndPath_of_homotopy_isFlowLine hL.2.1)
  have h₂ := hK.switchable () _ _ _ _ _ hfb hfk (isEndPath_of_homotopy_isFlowLine hL'.2.1)
  obtain ⟨g₁, -, b₁, c₁, hm₁, hn₁, hb₁, hc₁, -⟩ := id hs
  obtain ⟨g₂, -, b₂, c₂, hm₂, hn₂, hb₂, hc₂, -⟩ := id hs'
  have hp₁ : IsSolutionPair H b₁ c₁ L := ⟨hm₁, hn₁, hb₁, hc₁⟩
  have hp₂ : IsSolutionPair K b₂ c₂ L' := ⟨hm₂, hn₂, hb₂, hc₂⟩
  have hsu : ∀ σ, H.IsSolutionSign d d' a b L σ → σ = s := fun σ hσ =>
    (h₁.existsUnique_isSolutionSign hL ⟨_, _, hp₁⟩).unique hσ hs
  have hsu' : ∀ σ, K.IsSolutionSign d' d b z L' σ → σ = s' := fun σ hσ =>
    (h₂.existsUnique_isSolutionSign hL' ⟨_, _, hp₂⟩).unique hσ hs'
  obtain ⟨B, hB⟩ := exists_isEndPath_compositePath H K d d' hL hL'
  have hflow := homotopy_isFlowLine_gaugeTransform K hL.1 (isConnection_rep d' b)
    (isConnection_gaugeTransform e hL'.1 (isConnection_rep d z)) hL'.2.1
  rw [← gaugeTransform_mul e hL'.1 hL.1] at hflow
  have hK' : IsEndPath e (gaugeTransform e' h (d'.rep b))
      (gaugeTransform e (fun x => k x * h x) (d.rep z))
      fun t => gaugeTransform (K.frame t) h (L' t) :=
    ⟨hflow.1, hflow.2.1,
      isExpSmall_frame e hflow.2.1 hfh.1.1 hflow.2.2.2.1,
      isExpSmall_frame e hflow.2.1 hfz.1.1 hflow.2.2.2.2⟩
  have hgl := hglue _ _ _ _ _ _ _ _ hfa hfh hfz (isEndPath_of_homotopy_isFlowLine hL.2.1) hK'
  simp only [zero_mul, add_zero, sub_zero] at hgl
  have hpush : (gaugeBorderEquiv e hL.1).push
      ((gaugeBorderEquiv e hL'.1).push (d.framing z)) =
      pointFraming d (gaugeTransform e (fun x => k x * h x) (d.rep z)) := by
    rw [gaugeTransform_mul e hL'.1 hL.1, pointFraming_gaugeTransform d hfk.1 hfk.2.1 hL.1,
      pointFraming_rep_gauge d z hL'.1, push_gaugeBorderEquiv, push_gaugeBorderEquiv]
  have hsign := eventually_isPathSign_composite (l := (atTop : Filter ℝ)) hL hL' hm₁ hn₁ hm₂ hn₂
    hsu hsu' hp₁.isPathFraming.1
    (isPathFraming_frame hp₂.isPathFraming.1 e)
    (by rw [push_gaugeBorderEquiv]; exact h₁)
    (by rw [push_gaugeBorderEquiv]; exact h₂.frame e)
    (L := fun T t => pathOperatorAt e (compositeFrame H K T) (concatGradient H K T) t
      (compositePath K d' b h L L' T t))
    (ρ₀ := fun T : ℝ => -T) (ρ₁ := fun T : ℝ => T)
    (by rw [hpush, pointFraming_rep_gauge d z hkh, push_gaugeBorderEquiv]; exact hgl)
  rw [hpush] at hsign
  refine ⟨min δ ρ, lt_min hδ hρ, ?_⟩
  filter_upwards [hsign, hnear, hcomp, htail] with T hT hn hc ht F hl hr u hu hun σ
  obtain rfl := eq_compositeFrame H K hl hr
  obtain ⟨g, hg, hsol, -⟩ := id hu
  obtain ⟨hTm, hTn⟩ := gluedBorder_level_zero
    (((gaugeBorderEquiv e hL.1).push_levels b₂).1.trans hm₂)
    (((gaugeBorderEquiv e hL.1).push_levels b₂).2.trans hn₂) hm₁ hn₁ (T, -T)
  -- every level-zero sign along the solution is the product
  have hall : ∀ g ∈ gaugeGroup M, IsPathSolution e (compositeFrame H K T) (concatGradient H K T)
      (d.rep a) (gaugeTransform e g (d.rep z)) u → ∀ c σ, c.m = 0 → c.n = 0 →
      IsPathFraming e (fun t => pathOperatorAt e (compositeFrame H K T) (concatGradient H K T) t
        (u t)) c →
      IsPathSign e (fun t => pathOperatorAt e (compositeFrame H K T) (concatGradient H K T) t
        (u t)) c (d.framing a) ((d.framing z).transport (gaugeConj g) (gaugeConj g⁻¹)) σ →
        σ = s * s' := by
    intro g hg hsol c σ hcm hcn hcf hcs
    have hw := mul_mem_gaugeGroup (star_mem_gaugeGroup hkh) hg
    have hwg : gaugeTransform e (fun x => star (k x * h x) * g x)
        (gaugeTransform e (fun x => k x * h x) (d.rep z)) = gaugeTransform e g (d.rep z) := by
      rw [gaugeTransform_mul e (star_mem_gaugeGroup hkh) hg,
        gaugeTransform_star_gaugeTransform hkh]
    rw [← pointFraming_rep_gauge d z hg, ← hwg] at hcs
    exact hmove _ hc ht _ _ _ _ u hfa (hB T).1 hw
      (hwg ▸ ⟨hsol.1, hsol.2.1, hsol.2.2.2.1, hsol.2.2.2.2⟩)
      (fun t i x => (hun t i x).trans (min_le_left _ _))
      (fun q hq A hA hAn => hn q hq A hA fun t i x => (hAn t i x).trans (min_le_left _ _))
      _ c _ σ hTm hTn hcm hcn hT.1 hcf hT.2 hcs
  constructor
  · rintro ⟨-, g', hg', hsol', c, hcm, hcn, hcf, hcs⟩
    exact hall g' hg' hsol' c σ hcm hcn hcf hcs
  · rintro rfl
    have hup : IsEndPath e (d.rep a) (gaugeTransform e g (d.rep z)) u :=
      ⟨hsol.1, hsol.2.1, hsol.2.2.2.1, hsol.2.2.2.2⟩
    obtain ⟨c, hcm, hcn, hcf⟩ := hn _ (hfr g hg).1 u hup fun t i x =>
      (hun t i x).trans (min_le_right _ _)
    obtain ⟨σ, -, hσ⟩ :=
      (hc.switchable () _ _ _ _ _ hfa (hfr g hg) hup).exists_isPathSign hcf
    exact ⟨hu, g, hg, hsol, c, hcm, hcn, hcf, hall g hg hsol c σ hcm hcn hcf hσ ▸ hσ⟩

end FarTopology.InstantonClosed

end
