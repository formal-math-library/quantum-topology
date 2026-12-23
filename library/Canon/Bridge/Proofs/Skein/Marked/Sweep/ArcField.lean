/-
Paths of admissible framed arcs in place of one arc of a tangle.
-/
import Canon.Bridge.Proofs.Skein.Marked.Sweep.MoveArc
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Paths of framed arcs

A framed arc is admissible in place of an arc of a tangle when it keeps off the other components
and has proper ends on the same edges.  Paths of admissible arcs compose, and one which starts at
the given arc is an isotopy of tangles.

## Main definitions and results

* `Skein.MarkedBridge.IsArcField`, `Skein.MarkedBridge.IsFieldPath`.
* `Skein.MarkedBridge.IsFieldPath.trans`, `Skein.MarkedBridge.IsArcField.reparam`.
* `Skein.MarkedBridge.IsFieldPath.exists_isIsotopic`.
-/

noncomputable section

open Set Filter Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

variable {S : Canon.MarkedSurface}
  (α : Canon.Skein.StatedTangle S.punctured) (i : Fin α.numArcs)

/-- The height of an end when the arc `i` is replaced by `G`. -/
def fieldHeight (G : ℝ → FramedPoint S.carrier) (q : α.End) : ℝ :=
  if q.1 = i then (G (endTime q.2)).proj.2 else (α.endPoint q).proj.2

/-- A framed arc which can replace the arc `i`. -/
structure IsArcField (G : ℝ → FramedPoint S.carrier) : Prop where
  injOn : InjOn (fun t => (G t).proj) (Icc 0 1)
  off : ∀ t ∈ Icc (0 : ℝ) 1, (G t).proj ∉ otherSet α i
  interior : ∀ t ∈ Ioo (0 : ℝ) 1, (𝓡∂ 2).IsInteriorPoint (G t).proj.1
  end_mem : ∀ b, (G (endTime b)).proj.1 ∈
    connectedComponentIn (S.boundary \ (S.marked : Set S.carrier))
      ((α.endPoint (i, b)).proj.1 : S.carrier)
  end_height : ∀ b q, q ≠ (i, b) →
    ((α.endPoint q).proj.1 : S.carrier) ∈
      connectedComponentIn (S.boundary \ (S.marked : Set S.carrier))
        ((α.endPoint (i, b)).proj.1 : S.carrier) →
      (G (endTime b)).proj.2 ≠ fieldHeight α i G q
  transverse : ∀ b, (arcVelocity (fun t => (G t).proj) (endTime b)).1 0 ≠ 0
  independent : ∀ t ∈ Icc (0 : ℝ) 1,
    LinearIndependent ℝ ![arcVelocity (fun t => (G t).proj) t, (G t).vector]
  vertical : ∀ b, ∃ c > (0 : ℝ), (G (endTime b)).vector = (0, c)

/-- A smooth path of admissible arcs from `G₀` to `G₁`. -/
def IsFieldPath (G₀ G₁ : ℝ → FramedPoint S.carrier) : Prop :=
  ∃ Φ : ℝ × ℝ → FramedPoint S.carrier,
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ Φ (Icc 0 1 ×ˢ Icc 0 1) ∧
    EqOn (fun t => Φ (0, t)) G₀ (Icc 0 1) ∧ EqOn (fun t => Φ (1, t)) G₁ (Icc 0 1) ∧
    ∀ u ∈ Icc (0 : ℝ) 1, IsArcField α i fun t => Φ (u, t)

variable {α i} {G G₀ G₁ G₂ : ℝ → FramedPoint S.carrier}

theorem IsArcField.congr (h : IsArcField α i G) (he : EqOn G₁ G (Icc 0 1)) :
    IsArcField α i G₁ := by
  have hp : EqOn (fun t => (G₁ t).proj) (fun t => (G t).proj) (Icc 0 1) :=
    fun t ht => congrArg (fun q : FramedPoint S.carrier => q.proj) (he ht)
  have hv : ∀ t ∈ Icc (0 : ℝ) 1, arcVelocity (fun t => (G₁ t).proj) t =
      arcVelocity (fun t => (G t).proj) t := fun t ht => by
    simp only [arcVelocity]
    rw [mfderivWithin_congr (fun s hs => hp hs) (hp ht)]
    rfl
  have hh : ∀ q, fieldHeight α i G₁ q = fieldHeight α i G q := fun q => by
    simp only [fieldHeight, he (endTime_mem_Icc q.2)]
  refine ⟨fun s hs t ht e => h.injOn hs ht (by simpa only [hp hs, hp ht] using e),
    fun t ht => by rw [he ht]; exact h.off t ht,
    fun t ht => by rw [he (Ioo_subset_Icc_self ht)]; exact h.interior t ht,
    fun b => by rw [he (endTime_mem_Icc b)]; exact h.end_mem b,
    fun b q hq hq' => by rw [he (endTime_mem_Icc b), hh]; exact h.end_height b q hq hq',
    fun b => by rw [hv _ (endTime_mem_Icc b)]; exact h.transverse b,
    fun t ht => by rw [hv t ht, he ht]; exact h.independent t ht,
    fun b => by rw [he (endTime_mem_Icc b)]; exact h.vertical b⟩

/-- Paths of admissible arcs compose. -/
theorem IsFieldPath.trans (h₁ : IsFieldPath α i G₀ G₁) (h₂ : IsFieldPath α i G₁ G₂) :
    IsFieldPath α i G₀ G₂ := by
  obtain ⟨Φ, hΦ, hΦ0, hΦ1, hΦf⟩ := h₁
  obtain ⟨Ψ, hΨ, hΨ0, hΨ1, hΨf⟩ := h₂
  let σ : ℝ → ℝ := Real.smoothTransition
  have hσ : ∀ s, σ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  let X : ℝ × ℝ → FramedPoint S.carrier := fun p =>
    if p.1 < 1 / 2 then Φ (σ (3 * p.1), p.2) else Ψ (σ (3 * p.1 - 2), p.2)
  have hmid : ∀ u, 1 / 3 ≤ u → u ≤ 2 / 3 → ∀ t ∈ Icc (0 : ℝ) 1,
      Φ (σ (3 * u), t) = Ψ (σ (3 * u - 2), t) := fun u h h' t ht => by
    simp only [σ, Real.smoothTransition.one_of_one_le (show 1 ≤ 3 * u by linarith),
      Real.smoothTransition.zero_of_nonpos (show 3 * u - 2 ≤ 0 by linarith)]
    exact (hΦ1 ht).trans (hΨ0 ht).symm
  refine ⟨X, fun p hp => ?_, fun t ht => ?_, fun t ht => ?_, fun u hu => ?_⟩
  · rcases lt_or_ge p.1 (2 / 3) with h | h
    · have hev : X =ᶠ[𝓝[Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1] p] fun z => Φ (σ (3 * z.1), z.2) := by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          ((isOpen_lt continuous_fst continuous_const).mem_nhds h)] with z hz hz'
        rcases lt_or_ge z.1 (1 / 2) with h2 | h2
        · exact if_pos h2
        · exact (if_neg h2.not_gt).trans
            (hmid z.1 (by linarith) (le_of_lt hz') z.2 hz.2).symm
      exact ((hΦ.comp ((Real.smoothTransition.contDiff.comp (contDiff_const.mul
          contDiff_fst)).prodMk
        contDiff_snd).contMDiff.contMDiffOn fun z hz => ⟨hσ _, hz.2⟩) p hp).congr_of_eventuallyEq
          hev (hev.self_of_nhdsWithin hp)
    · have hev : X =ᶠ[𝓝[Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1] p] fun z => Ψ (σ (3 * z.1 - 2), z.2) := by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          ((isOpen_lt continuous_const continuous_fst).mem_nhds
            (show 1 / 3 < p.1 by linarith))] with z hz hz'
        rcases lt_or_ge z.1 (1 / 2) with h2 | h2
        · exact (if_pos h2).trans (hmid z.1 (le_of_lt hz') (by linarith) z.2 hz.2)
        · exact if_neg h2.not_gt
      exact ((hΨ.comp ((Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_fst).sub contDiff_const)).prodMk
          contDiff_snd).contMDiff.contMDiffOn fun z hz => ⟨hσ _, hz.2⟩) p hp).congr_of_eventuallyEq
            hev (hev.self_of_nhdsWithin hp)
  · show X (0, t) = G₀ t
    rw [show X (0, t) = Φ (σ (3 * 0), t) from if_pos (by norm_num),
      show σ (3 * 0) = 0 from Real.smoothTransition.zero_of_nonpos (by norm_num)]
    exact hΦ0 ht
  · show X (1, t) = G₂ t
    rw [show X (1, t) = Ψ (σ (3 * 1 - 2), t) from if_neg (by norm_num),
      show σ (3 * 1 - 2) = 1 from Real.smoothTransition.one_of_one_le (by norm_num)]
    exact hΨ1 ht
  · by_cases h : u < 1 / 2
    · simp only [X, if_pos h]
      exact hΦf _ (hσ _)
    · simp only [X, if_neg h]
      exact hΨf _ (hσ _)

/-- The last arc of a path is admissible. -/
theorem IsFieldPath.isArcField_right (h : IsFieldPath α i G₀ G₁) : IsArcField α i G₁ := by
  obtain ⟨Φ, -, -, hΦ1, hΦf⟩ := h
  exact (hΦf 1 (right_mem_Icc.2 zero_le_one)).congr fun t ht => (hΦ1 ht).symm

/-- The last arc of a path is smooth. -/
theorem IsFieldPath.contMDiffOn_right (h : IsFieldPath α i G₀ G₁) :
    ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ G₁ (Icc 0 1) := by
  obtain ⟨Φ, hΦ, -, hΦ1, -⟩ := h
  exact (hΦ.comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn
    fun t ht => ⟨right_mem_Icc.2 zero_le_one, ht⟩).congr fun t ht => (hΦ1 ht).symm

/-- The arc itself is admissible. -/
theorem isArcField_arc : IsArcField α i fun t => inclPoint (α.arc i t) := by
  have hT := α.isTangleBand
  have hd : ∀ t ∈ Icc (0 : ℝ) 1,
      MDifferentiableWithinAt 𝓘(ℝ) thickeningModel (fun t => (α.arc i t).proj) (Icc 0 1) t :=
    fun t ht => (((Bundle.contMDiff_proj (IB := thickeningModel)
      (TangentSpace thickeningModel : S.punctured × ℝ → Type _)).comp_contMDiffOn (hT.smooth i))
        t ht).mdifferentiableWithinAt (by simp)
  have hv : ∀ t ∈ Icc (0 : ℝ) 1, arcVelocity (fun t => (inclPoint (α.arc i t)).proj) t =
      arcVelocity (fun t => (α.arc i t).proj) t := fun t ht => arcVelocity_inclMap ht (hd t ht)
  refine ⟨fun s hs t ht e => ?_, fun t ht h => ?_, fun t ht => ?_, fun b => ?_,
    fun b q hq hq' => ?_, fun b => by rw [hv _ (endTime_mem_Icc b)]; exact hT.transverse i b,
    fun t ht => by rw [hv t ht]; exact hT.independent i t ht, fun b => hT.vertical i b⟩
  · obtain ⟨h1, h2⟩ := Prod.mk.inj (show inclMap S.punctured (α.arc i s).proj =
      inclMap S.punctured (α.arc i t).proj from e)
    exact (hT.injective i i s hs t ht (Prod.ext (Subtype.ext h1) h2)).2
  · rcases h with (h | h) | h
    · obtain ⟨j, s, e⟩ := mem_iUnion.1 h
      obtain ⟨h1, h2⟩ := Prod.mk.inj (show inclMap S.punctured (α.loop j s).proj =
        inclMap S.punctured (α.arc i t).proj from e)
      exact hT.disjoint j i s t ht (Prod.ext (Subtype.ext h1) h2)
    · obtain ⟨j, hj, s, hs, e⟩ := mem_iUnion₂.1 h
      obtain ⟨h1, h2⟩ := Prod.mk.inj (show inclMap S.punctured (α.arc j s).proj =
        inclMap S.punctured (α.arc i t).proj from e)
      exact hj (hT.injective j i s hs t ht (Prod.ext (Subtype.ext h1) h2)).1
    · exact h.2 (hT.arc_height i t ht)
  · exact (𝓡∂ 2).isInteriorPoint_iff_isInteriorPoint_val.1 (hT.arc_interior i t ht)
  · exact mem_connectedComponentIn ⟨(𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1
      (hT.end_boundary i b), (α.endPoint (i, b)).proj.1.2⟩
  · have he : fieldHeight α i (fun t => inclPoint (α.arc i t)) q = (α.endPoint q).proj.2 := by
      simp only [fieldHeight]
      split_ifs with h
      · rw [← h]; rfl
      · rfl
    rw [he]
    exact hT.heights_ne (i, b) q hq.symm (sameBoundaryEdge_of_mem_connectedComponentIn hq')

/-- A change of parameter with positive speed fixing the ends is a path of admissible arcs. -/
theorem IsArcField.reparam (h : IsArcField α i G)
    (hG : ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ G (Icc 0 1)) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (h0 : ψ 0 = 0) (h1 : ψ 1 = 1)
    (hψ' : ∀ t ∈ Icc (0 : ℝ) 1, 0 < deriv ψ t) :
    IsFieldPath α i G fun t => G (ψ t) := by
  let χ : ℝ → ℝ → ℝ := fun u t => (1 - u) * t + u * ψ t
  have hend : ∀ u b, χ u (endTime b) = endTime b := fun u b => by
    cases b <;> simp [χ, endTime, h0, h1]
  have hder : ∀ u t, HasDerivAt (χ u) ((1 - u) * 1 + u * deriv ψ t) t := fun u t =>
    ((hasDerivAt_id t).const_mul _).add
      ((hψ.differentiable (by simp) t).hasDerivAt.const_mul u)
  have hpos : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, 0 < (1 - u) * 1 + u * deriv ψ t :=
    fun u hu t ht => by
      rcases hu.1.eq_or_lt with rfl | hu'
      · norm_num
      · nlinarith [mul_pos hu' (hψ' t ht), hu.2]
  have hmono : ∀ u ∈ Icc (0 : ℝ) 1, StrictMonoOn (χ u) (Icc 0 1) := fun u hu =>
    strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      ((contDiff_const.mul contDiff_id).add (contDiff_const.mul hψ)).continuous.continuousOn
      fun t ht => by rw [(hder u t).deriv]; exact hpos u hu t (interior_subset ht)
  have hmaps : ∀ u ∈ Icc (0 : ℝ) 1, MapsTo (χ u) (Icc 0 1) (Icc 0 1) := fun u hu t ht =>
    ⟨(hend u false).ge.trans ((hmono u hu).monotoneOn (endTime_mem_Icc false) ht ht.1),
      ((hmono u hu).monotoneOn ht (endTime_mem_Icc true) ht.2).trans (hend u true).le⟩
  refine ⟨fun p => G (χ p.1 p.2), hG.comp
    (((contDiff_const.sub contDiff_fst).mul contDiff_snd).add
      (contDiff_fst.mul (hψ.comp contDiff_snd))).contMDiff.contMDiffOn
    fun p hp => hmaps _ hp.1 hp.2, fun t _ => by simp [χ], fun t _ => by simp [χ],
    fun u hu => ?_⟩
  have key : ∀ (L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ) (c : ℝ),
      L.comp (ContinuousLinearMap.toSpanSingleton ℝ c) 1 = c • L 1 := fun L c => by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, map_smul,
      one_smul, ← map_smul, smul_eq_mul, mul_one]
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, arcVelocity (fun t => (G (χ u t)).proj) t =
      ((1 - u) * 1 + u * deriv ψ t) • arcVelocity (fun t => (G t).proj) (χ u t) := fun t ht => by
    have hg : MDifferentiableWithinAt 𝓘(ℝ) thickeningModel (fun t => (G t).proj) (Icc 0 1)
        (χ u t) :=
      (((Bundle.contMDiff_proj (IB := thickeningModel)
        (TangentSpace thickeningModel : S.carrier × ℝ → Type _)).comp_contMDiffOn hG)
          _ (hmaps u hu ht)).mdifferentiableWithinAt (by simp)
    have hc := hg.hasMFDerivWithinAt.comp t
      (hder u t).hasFDerivAt.hasFDerivWithinAt.hasMFDerivWithinAt fun s hs => hmaps u hu hs
    simp only [arcVelocity]
    rw [show (fun t => (G (χ u t)).proj) = (fun t => (G t).proj) ∘ χ u from rfl,
      hc.mfderivWithin ((uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt)]
    exact key _ _
  have hh : ∀ q, fieldHeight α i (fun t => G (χ u t)) q = fieldHeight α i G q := fun q => by
    simp only [fieldHeight, hend]
  refine ⟨fun s hs t ht e => (hmono u hu).injOn hs ht (h.injOn (hmaps u hu hs) (hmaps u hu ht) e),
    fun t ht => h.off _ (hmaps u hu ht), fun t ht => h.interior _ ⟨?_, ?_⟩,
    fun b => by simp only [hend]; exact h.end_mem b,
    fun b q hq hq' => by simp only [hend, hh]; exact h.end_height b q hq hq', fun b => ?_,
    fun t ht => ?_, fun b => by simp only [hend]; exact h.vertical b⟩
  · exact (hend u false).ge.trans_lt
      ((hmono u hu) (endTime_mem_Icc false) (Ioo_subset_Icc_self ht) ht.1)
  · exact ((hmono u hu) (Ioo_subset_Icc_self ht) (endTime_mem_Icc true) ht.2).trans_le
      (hend u true).le
  · rw [hd _ (endTime_mem_Icc b), hend, Prod.smul_fst, PiLp.smul_apply, smul_eq_mul]
    exact mul_ne_zero (hpos u hu _ (endTime_mem_Icc b)).ne' (h.transverse b)
  · rw [hd t ht]
    have hli := h.independent _ (hmaps u hu ht)
    rw [LinearIndependent.pair_iff] at hli ⊢
    intro p q hpq
    rw [smul_smul] at hpq
    obtain ⟨hp, hq⟩ := hli _ q hpq
    exact ⟨(mul_eq_zero.1 hp).resolve_right (hpos u hu t ht).ne', hq⟩

/-- **A path of admissible arcs from the arc is an isotopy.** -/
theorem IsFieldPath.exists_isIsotopic (h : IsFieldPath α i (fun t => inclPoint (α.arc i t)) G₁)
    (hb : S.BoundaryMarked) :
    ∃ (arc : Fin α.numArcs → ℝ → FramedPoint S.punctured) (hband : IsTangleBand α.loop arc),
      α.IsIsotopic ⟨⟨α.numLoops, α.numArcs, α.loop, arc, hband⟩, α.state⟩ ∧
      (S.IsLink α → S.IsLink ⟨⟨α.numLoops, α.numArcs, α.loop, arc, hband⟩, α.state⟩) ∧
      (∀ j, j ≠ i → arc j = α.arc j) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, inclPoint (arc i t) = G₁ t := by
  obtain ⟨Φ, hΦ, hΦ0, hΦ1, hΦf⟩ := h
  have hmove : IsArcMove α i Φ :=
    ⟨hΦ, fun t ht => hΦ0 ht, fun u hu => (hΦf u hu).injOn, fun u hu => (hΦf u hu).off,
      fun u hu => (hΦf u hu).interior, fun u hu => (hΦf u hu).end_mem,
      fun u hu => (hΦf u hu).end_height, fun u hu => (hΦf u hu).transverse,
      fun u hu => (hΦf u hu).independent, fun u hu => (hΦf u hu).vertical⟩
  obtain ⟨arc, hband, h1, h2, h3, h4⟩ := hmove.exists_isIsotopic hb
  exact ⟨arc, hband, h1, h2, h3, fun t ht => (h4 t ht).trans (hΦ1 ht)⟩

end Skein.MarkedBridge
