/-
Sliding the ends of an arc along the wall to the marks.
-/
import Canon.Bridge.Proofs.Skein.Marked.Sweep.Stages
import Canon.Bridge.Proofs.Skein.Marked.Sweep.NullKnot
import Canon.Bridge.Proofs.Skein.Marked.Sweep.ArcField
import Canon.Bridge.Proofs.Skein.Marked.Sweep.Coords
import Canon.Bridge.Proofs.Skein.Marked.Sweep.Wall
import Canon.Lemmas.Manifold.OutwardHalfSpace

/-!
# The slid arc

An end of an arc moves along the wall while the arc near it follows at its own depth.  The framing
follows in the coordinates of the collar, in which depth is transverse to all the stages.  Two such
moves, one at each end, carry an arc with a null knot to the slid arc over two marks.

## Main results

* `Skein.MarkedBridge.IsStraightened.exists_footMove`: one end moved along the wall.
* `Skein.MarkedBridge.exists_slide`: the slid arc is reached through admissible arcs.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

variable {S : Canon.MarkedSurface} {π : ℝ × ℝ → S.carrier}
  {α : Canon.Skein.StatedTangle S.punctured} {i : Fin α.numArcs} {δ : ℝ} {x : α.End → ℝ × ℝ}

/-- The last field of a path of admissible arcs is admissible. -/
theorem IsFieldPath.isArcField_last {G₀ G₁ : ℝ → FramedPoint S.carrier}
    (h : IsFieldPath α i G₀ G₁) : IsArcField α i G₁ := by
  obtain ⟨Φ, -, -, h1, hf⟩ := h
  exact (hf 1 (right_mem_Icc.2 zero_le_one)).congr h1.symm

namespace IsStraightened

variable (hs : IsStraightened π α δ x)
include hs

/-- Points over the collar at one depth which differ by whole turns are equal. -/
theorem wallMap_add_turn {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 2) (y : ℝ × ℝ) (k : ℤ) :
    wallMap π r (y + ((k : ℝ), 0)) = wallMap π r y :=
  ((hs.wallMap_eq_iff hr hr y _).2 ⟨rfl, k, rfl⟩).symm

/-- On the wall the first coordinate of the differential of the collar sees only depth. -/
theorem mfderivWithin_apply_zero (θ : ℝ) (v : ℝ × ℝ) :
    @id (EuclideanSpace ℝ (Fin 2)) (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) π stripDomain (θ, 0) v) 0 =
      v.2 * depthVelocity π θ 0 := by
  set D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) π stripDomain (θ, 0)
  have hmem : ∀ t : ℝ, ((t, 0) : ℝ × ℝ) ∈ stripDomain := fun t => ⟨trivial, le_rfl, two_pos⟩
  have hd : HasMFDerivWithinAt 𝓘(ℝ) (𝓡∂ 2) (π ∘ fun t => ((t, 0) : ℝ × ℝ)) univ θ
      (D.comp ((ContinuousLinearMap.id ℝ ℝ).prod 0)) :=
    ((hs.smooth _ (hmem θ)).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt.comp θ
      ((hasFDerivAt_id θ).prodMk (hasFDerivAt_const (0 : ℝ) θ)).hasMFDerivAt.hasMFDerivWithinAt
      fun t _ => hmem t
  have hd' := hd.hasMFDerivAt (by simp)
  have hbd : (𝓡∂ 2).IsBoundaryPoint (π (θ, 0)) :=
    (hs.strip.mem_boundary_iff _ (hmem θ)).2 rfl
  have h0 := Manifold.mfderiv_apply_zero_eq_zero (m := 2) hd'.mdifferentiableAt
    BoundarylessManifold.isInteriorPoint hbd (1 : ℝ)
  rw [hd'.mfderiv] at h0
  have h0' : D (1, 0) 0 = 0 := h0
  show D v 0 = v.2 * D (0, 1) 0
  rw [show v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) by ext <;> simp, map_add,
    map_smul, map_smul]
  simp [h0']

/-- Vertical vectors in the coordinates of the collar are vertical. -/
theorem mfderivWithin_vertical {y : (ℝ × ℝ) × ℝ} (hy : y ∈ collarDomain) (a : ℝ) :
    @id (EuclideanSpace ℝ (Fin 2) × ℝ)
      (mfderivWithin 𝓘(ℝ, (ℝ × ℝ) × ℝ) thickeningModel (collarMap π) collarDomain y
        (((0 : ℝ), (0 : ℝ)), a)) = (0, a) :=
  (hs.isCollarStrip.mfderivWithin_collarMap hy _).trans
    (Prod.ext ((mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) π stripDomain _).map_zero) rfl)

/-- An arc which lies over moved feet near the end `b₀`, and agrees with an admissible arc off
these parameters, is admissible. -/
theorem isArcField_of_foot {G F : ℝ → FramedPoint S.carrier} (hG : IsArcField α i G) {b₀ : Bool}
    {j₀ j₁ : ℝ} (hb : endTime b₀ ∈ Ioo j₀ j₁) (hb' : endTime (!b₀) ∉ Ioo j₀ j₁) {r : ℝ → ℝ}
    (hr : ContDiff ℝ ∞ r)
    (hr0 : r (endTime b₀) = 0) (hrm : ∀ τ ∈ Icc (0 : ℝ) 1 ∩ Ioo j₀ j₁, r τ ∈ Ico (0 : ℝ) 1)
    (hrd : ∀ τ ∈ Icc (0 : ℝ) 1 ∩ Ioo j₀ j₁, deriv r τ ≠ 0)
    (hri : InjOn r (Icc (0 : ℝ) 1 ∩ Ioo j₀ j₁))
    {f : ℝ → ℝ × ℝ} (hf : ContDiff ℝ ∞ f)
    (hheight : ∀ τ ∈ Icc (0 : ℝ) 1 ∩ Ioo j₀ j₁, (f τ).2 ∈ Ioo (0 : ℝ) 1)
    (havoid : ∀ τ ∈ Icc (0 : ℝ) 1 ∩ Ioo j₀ j₁,
      ∀ p ∈ collarEnds π α, p.1 ≠ i → ∀ k : ℤ, f τ ≠ x p + ((k : ℝ), 0))
    (hout : ∀ τ ∈ Icc (0 : ℝ) 1 ∩ Ioo j₀ j₁, ∀ τ' ∈ Icc (0 : ℝ) 1,
      τ' ∉ Ioo j₀ j₁ → (G τ').proj ≠ wallMap π (r τ) (f τ))
    (hend : (wallMap π 0 (f (endTime b₀))).1 ∈ endEdge α i b₀)
    (hendh : ∀ q, q ≠ (i, b₀) → ((α.endPoint q).proj.1 : S.carrier) ∈ endEdge α i b₀ →
      (f (endTime b₀)).2 ≠ fieldHeight α i G q)
    (hin : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ Ioo j₀ j₁ → (F t).proj = wallMap π (r t) (f t))
    (hno : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ Ioo j₀ j₁ → (F t).proj = (G t).proj)
    (hnear : (fun t => (F t).proj) =ᶠ[𝓝[Icc (0 : ℝ) 1] endTime (!b₀)] fun t => (G t).proj)
    (hind : ∀ t ∈ Icc (0 : ℝ) 1,
      LinearIndependent ℝ ![arcVelocity (fun t => (F t).proj) t, (F t).vector])
    (hvert : ∀ b, ∃ c > (0 : ℝ), (F (endTime b)).vector = (0, c)) :
    IsArcField α i F := by
  have hr2 : ∀ τ ∈ Icc (0 : ℝ) 1 ∩ Ioo j₀ j₁, r τ ∈ Ico (0 : ℝ) 2 := fun τ hτ =>
    ⟨(hrm τ hτ).1, (hrm τ hτ).2.trans one_lt_two⟩
  have he₀ : endTime b₀ ∈ Icc (0 : ℝ) 1 ∩ Ioo j₀ j₁ := ⟨endTime_mem_Icc b₀, hb⟩
  have hne : ∀ b, b ≠ b₀ → b = !b₀ := fun b h => Bool.eq_not.2 h
  have hh : ∀ q : α.End, q ≠ (i, b₀) → fieldHeight α i F q = fieldHeight α i G q := fun q hq => by
    simp only [fieldHeight]
    split_ifs with hqi
    · rw [hne q.2 fun h => hq (Prod.ext hqi h), hno _ (endTime_mem_Icc _) hb']
    · rfl
  refine ⟨fun s hs' t ht e => ?_, fun t ht => ?_, fun t ht => ?_, fun b => ?_,
    fun b q hq hq' => ?_, fun b => ?_, hind, hvert⟩
  · change (F s).proj = (F t).proj at e
    by_cases h₁ : s ∈ Ioo j₀ j₁ <;> by_cases h₂ : t ∈ Ioo j₀ j₁
    · rw [hin s hs' h₁, hin t ht h₂, hs.wallMap_eq_iff (hr2 s ⟨hs', h₁⟩) (hr2 t ⟨ht, h₂⟩)] at e
      exact hri ⟨hs', h₁⟩ ⟨ht, h₂⟩ e.1
    · rw [hin s hs' h₁, hno t ht h₂] at e
      exact absurd e.symm (hout s ⟨hs', h₁⟩ t ht h₂)
    · rw [hno s hs' h₁, hin t ht h₂] at e
      exact absurd e (hout t ⟨ht, h₂⟩ s hs' h₁)
    · rw [hno s hs' h₁, hno t ht h₂] at e
      exact hG.injOn hs' ht e
  · by_cases h : t ∈ Ioo j₀ j₁
    · rw [hin t ht h]
      intro he
      obtain ⟨p, hp', hpi, k, hk⟩ := hs.eq_end_of_wallMap_mem_otherSet
        ⟨(hrm t ⟨ht, h⟩).1, (hrm t ⟨ht, h⟩).2.le⟩ (hheight t ⟨ht, h⟩) he
      exact havoid t ⟨ht, h⟩ p hp' hpi k hk
    · rw [hno t ht h]
      exact hG.off t ht
  · by_cases h : t ∈ Ioo j₀ j₁
    · have htJ : t ∈ Icc (0 : ℝ) 1 ∩ Ioo j₀ j₁ := ⟨Ioo_subset_Icc_self ht, h⟩
      rw [hin t htJ.1 h]
      refine hs.isInteriorPoint_wallMap
        ⟨(hrm t htJ).1.lt_of_ne fun e => ?_, (hr2 t htJ).2⟩ _
      have := hri htJ he₀ (e.symm.trans hr0.symm)
      cases b₀ <;> simp only [endTime, cond] at this <;> linarith [ht.1, ht.2]
    · rw [hno t (Ioo_subset_Icc_self ht) h]
      exact hG.interior t ht
  · by_cases hbb : b = b₀
    · subst b
      rw [hin _ he₀.1 hb, hr0]
      exact hend
    · rw [hne b hbb, hno _ (endTime_mem_Icc _) hb']
      exact hG.end_mem _
  · by_cases hbb : b = b₀
    · subst b
      rw [hh q hq, hin _ he₀.1 hb]
      exact hendh q hq hq'
    · obtain rfl := hne b hbb
      rw [hno _ (endTime_mem_Icc _) hb']
      by_cases hqb : q = (i, b₀)
      · subst q
        have hf' : fieldHeight α i F (i, b₀) = (f (endTime b₀)).2 := by
          simp only [fieldHeight, if_true, hin _ he₀.1 hb]
          rfl
        rw [hf']
        have hedge : ((α.endPoint (i, !b₀)).proj.1 : S.carrier) ∈ endEdge α i b₀ := by
          rw [endEdge, ← connectedComponentIn_eq hq']
          exact (isArcField_arc (α := α) (i := i)).end_mem (!b₀)
        have := hendh (i, !b₀) (by cases b₀ <;> simp) hedge
        simp only [fieldHeight, if_true] at this
        exact this.symm
      · rw [hh q hqb]
        exact hG.end_height _ q hq hq'
  · by_cases hbb : b = b₀
    · subst b
      have hmem : ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] endTime b₀, s ∈ Icc (0 : ℝ) 1 ∩ Ioo j₀ j₁ :=
        inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hb))
      let c : ℝ → (ℝ × ℝ) × ℝ := fun s => collarPoint (r s) (f s)
      let d : (ℝ × ℝ) × ℝ := ((deriv (fun s => (f s).1) (endTime b₀), deriv r (endTime b₀)),
        deriv (fun s => (f s).2) (endTime b₀))
      have hcd : HasDerivWithinAt c d (Icc 0 1) (endTime b₀) :=
        (((hf.fst.differentiable (by simp) _).hasDerivAt.prodMk
          (hr.differentiable (by simp) _).hasDerivAt).prodMk
            (hf.snd.differentiable (by simp) _).hasDerivAt).hasDerivWithinAt
      have hu := uniqueDiffOn_Icc zero_lt_one _ he₀.1
      have hv : arcVelocity (fun t => (F t).proj) (endTime b₀) =
          mfderivWithin 𝓘(ℝ, (ℝ × ℝ) × ℝ) thickeningModel (collarMap π) collarDomain
            (c (endTime b₀)) d :=
        (mfderivWithin_comp_coords hs.isCollarStrip.contMDiffOn_collarMap hu he₀.1
          (hmem.mono fun s hs' => collarPoint_mem (hr2 s hs') _) hcd.differentiableWithinAt
          (hmem.mono fun s hs' => hin s hs'.1 hs'.2)).trans (congrArg _ (hcd.derivWithin hu))
      rw [hs.isCollarStrip.mfderivWithin_collarMap (collarPoint_mem (hr2 _ he₀) _)] at hv
      rw [hv]
      have hq : (c (endTime b₀)).1 = ((f (endTime b₀)).1, (0 : ℝ)) := Prod.ext rfl hr0
      rw [hq]
      exact (hs.mfderivWithin_apply_zero _ _).trans_ne (mul_ne_zero (hrd _ he₀) (hs.inward _))
    · rw [hne b hbb]
      show (arcVelocity _ _).1 0 ≠ 0
      simp only [arcVelocity]
      rw [hnear.mfderivWithin_eq (hnear.self_of_nhdsWithin (endTime_mem_Icc _))]
      exact hG.transverse _

/-- **One end moves along the wall.**  On the interval of parameters about the end `b₀` the arc
lies at the depth `r` over a foot, and the feet move as given by `f`, resting near the other side
of the interval.  Then the framing follows. -/
theorem exists_footMove {G : ℝ → FramedPoint S.carrier} (hG : IsArcField α i G)
    (hGs : ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ G (Icc 0 1)) {b₀ : Bool}
    {j₀ k₀ k₁ j₁ : ℝ} (hj : j₀ < k₀) (hj' : k₁ < j₁) (hb : endTime b₀ ∈ Icc k₀ k₁)
    (hb' : endTime (!b₀) ∉ Ioo j₀ j₁) {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r)
    (hr0 : r (endTime b₀) = 0) (hrm : ∀ τ ∈ Icc (0 : ℝ) 1 ∩ Ioo j₀ j₁, r τ ∈ Ico (0 : ℝ) 1)
    (hrd : ∀ τ ∈ Icc (0 : ℝ) 1 ∩ Ioo j₀ j₁, deriv r τ ≠ 0)
    (hri : InjOn r (Icc (0 : ℝ) 1 ∩ Ioo j₀ j₁))
    {f : ℝ × ℝ → ℝ × ℝ} (hf : ContDiff ℝ ∞ f)
    (hGp : ∀ τ ∈ Icc (0 : ℝ) 1 ∩ Ioo j₀ j₁, (G τ).proj = wallMap π (r τ) (f (0, τ)))
    (hrest : ∀ u ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc (0 : ℝ) 1 ∩ Ioo j₀ j₁, τ ∉ Icc k₀ k₁ →
      f (u, τ) = f (0, τ))
    (hheight : ∀ u ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc (0 : ℝ) 1 ∩ Ioo j₀ j₁,
      (f (u, τ)).2 ∈ Ioo (0 : ℝ) 1)
    (havoid : ∀ u ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc (0 : ℝ) 1 ∩ Ioo j₀ j₁,
      ∀ p ∈ collarEnds π α, p.1 ≠ i → ∀ k : ℤ, f (u, τ) ≠ x p + ((k : ℝ), 0))
    (hout : ∀ u ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc (0 : ℝ) 1 ∩ Ioo j₀ j₁, ∀ τ' ∈ Icc (0 : ℝ) 1,
      τ' ∉ Ioo j₀ j₁ → (G τ').proj ≠ wallMap π (r τ) (f (u, τ)))
    (hend : ∀ u ∈ Icc (0 : ℝ) 1, (wallMap π 0 (f (u, endTime b₀))).1 ∈ endEdge α i b₀)
    (hendh : ∀ u ∈ Icc (0 : ℝ) 1, ∀ q, q ≠ (i, b₀) →
      ((α.endPoint q).proj.1 : S.carrier) ∈ endEdge α i b₀ →
      (f (u, endTime b₀)).2 ≠ fieldHeight α i G q) :
    ∃ G' : ℝ → FramedPoint S.carrier, IsFieldPath α i G G' ∧
      ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ G' (Icc 0 1) ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, (G' τ).proj =
        if τ ∈ Ioo j₀ j₁ then wallMap π (r τ) (f (1, τ)) else (G τ).proj := by
  let ℓ : (ℝ × ℝ) × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)
  let c : ℝ × ℝ → (ℝ × ℝ) × ℝ := fun p => collarPoint (r p.2) (f p)
  let Γ : ℝ × ℝ → S.carrier × ℝ := fun p =>
    if p.2 ∈ Ioo j₀ j₁ then wallMap π (r p.2) (f p) else (G p.2).proj
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hr2 : ∀ τ ∈ Icc (0 : ℝ) 1 ∩ Ioo j₀ j₁, r τ ∈ Ico (0 : ℝ) 2 := fun τ hτ =>
    ⟨(hrm τ hτ).1, (hrm τ hτ).2.trans one_lt_two⟩
  have he₀ : endTime b₀ ∈ Icc (0 : ℝ) 1 ∩ Ioo j₀ j₁ :=
    ⟨endTime_mem_Icc b₀, hj.trans_le hb.1, hb.2.trans_lt hj'⟩
  have hc : ContDiff ℝ ∞ c :=
    ((contDiff_fst.comp hf).prodMk (hr.comp contDiff_snd)).prodMk (contDiff_snd.comp hf)
  have hΓ0 : EqOn (fun t => Γ (0, t)) (fun t => (G t).proj) (Icc 0 1) := fun t ht => by
    by_cases h : t ∈ Ioo j₀ j₁
    · exact (if_pos h).trans (hGp t ⟨ht, h⟩).symm
    · exact if_neg h
  have hΓr : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, t ∉ Icc k₀ k₁ → Γ (u, t) = Γ (0, t) :=
    fun u hu t ht hn => by
      by_cases h : t ∈ Ioo j₀ j₁
      · simp only [Γ, if_pos h, hrest u hu t ⟨ht, h⟩ hn]
      · simp only [Γ, if_neg h]
  have hℓc : ∀ u, ∀ t ∈ Icc (0 : ℝ) 1,
      ℓ (derivWithin (fun s => c (u, s)) (Icc 0 1) t) = deriv r t := fun u t ht => by
    have hd : DifferentiableWithinAt ℝ (fun s => c (u, s)) (Icc (0 : ℝ) 1) t :=
      (((hc.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp))
        t).differentiableWithinAt
    have h1 := ℓ.hasFDerivAt.comp_hasDerivWithinAt t hd.hasDerivWithinAt
    rw [← h1.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
    exact ((hr.differentiable (by simp)) t).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
  obtain ⟨T, Φ, -, hT, hT0, hT1, hΦ, hΦ0, hΦp, hΦi, hΦout, hΦend⟩ :=
    exists_framing_move (ℓ := ℓ) (Γ := Γ) (c := c) hs.isCollarStrip.contMDiffOn_collarMap
      uniqueDiffOn_collarDomain (fun y hy => hs.isCollarStrip.bijective_collarMap hy) hGs
      (fun t ht => (hΓ0 ht).symm)
      (fun t ht => by
        rw [mfderivWithin_congr (fun s hs' => hΓ0 hs') (hΓ0 ht)]
        exact hG.independent t ht)
      hj hj' hc.contDiffOn (fun p hp => collarPoint_mem (hr2 _ hp.2) _)
      (fun u _ t ht => if_pos ht.2) hΓr
      (fun u hu t ht hn => by
        show collarPoint (r t) (f (u, t)) = collarPoint (r t) (f (0, t))
        rw [hrest u hu t ht hn])
      (fun u _ t ht => by rw [hℓc u t ht.1]; exact hrd t ht)
  have hfield : ∀ u ∈ Icc (0 : ℝ) 1, IsArcField α i fun t => Φ (u, t) := by
    intro u hu
    have hp : ∀ t ∈ Icc (0 : ℝ) 1, (Φ (u, t)).proj = Γ (T u, t) := fun t ht => hΦp u hu t ht
    have hI := hT u
    refine hs.isArcField_of_foot hG he₀.2 hb' hr hr0 hrm hrd hri
      (f := fun t => f (T u, t)) (hf.comp (contDiff_const.prodMk contDiff_id)) (hheight _ hI)
      (havoid _ hI) (hout _ hI) (hend _ hI) (hendh _ hI)
      (fun t ht h => (hp t ht).trans (if_pos h)) (fun t ht h => (hp t ht).trans (if_neg h))
      ?_ (fun t ht => ?_) fun b => ?_
    · have hnot : endTime (!b₀) ∉ Icc k₀ k₁ := fun h =>
        hb' ⟨hj.trans_le h.1, h.2.trans_lt hj'⟩
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (isClosed_Icc.isOpen_compl.mem_nhds hnot)] with s hs' hs''
      exact (hp s hs').trans ((hΓr _ hI s hs' hs'').trans (hΓ0 hs'))
    · have he : arcVelocity (fun t => (Φ (u, t)).proj) t =
          mfderivWithin 𝓘(ℝ) thickeningModel (fun s => Γ (T u, s)) (Icc 0 1) t (1 : ℝ) := by
        simp only [arcVelocity]
        rw [mfderivWithin_congr (fun s hs' => hp s hs') (hp t ht)]
        rfl
      rw [he]
      exact hΦi u hu t ht
    · obtain ⟨a, ha, hv⟩ := hG.vertical b
      refine ⟨a, ha, ?_⟩
      by_cases hbb : b = b₀
      · subst b
        have h0 := hs.mfderivWithin_vertical (collarPoint_mem (hr2 _ he₀) (f (0, endTime b₀))) a
        have h1 := hΦend (endTime b₀) ⟨he₀.1, hb⟩ (((0 : ℝ), (0 : ℝ)), a) rfl (h0.trans hv.symm) u
            hu
        exact (congrArg FramedPoint.vector h1).trans
          (hs.mfderivWithin_vertical (collarPoint_mem (hr2 _ he₀) (f (T u, endTime b₀))) a)
      · obtain rfl : b = !b₀ := Bool.eq_not.2 hbb
        rw [hΦout u hu _ (endTime_mem_Icc _) hb']
        exact hv
  refine ⟨fun t => Φ (1, t), ⟨Φ, hΦ, fun t ht => hΦ0 t ht, fun t _ => rfl, hfield⟩,
    hΦ.comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn fun t ht => ⟨h11, ht⟩,
    fun t ht => ?_⟩
  rw [hΦp 1 h11 t ht, hT1]

end IsStraightened

variable {a b : ℝ} {P : ℝ → ℝ × ℝ} {ρ : ℝ → ℝ} {g : ℝ → S.carrier × ℝ} {G : ℂ → S.carrier × ℝ}

/-- The wall curve has no common foot before the first mark and after the last one. -/
theorem IsNullKnot.wall_ne (hk : IsNullKnot π α i δ x a b P ρ g G) {sA sB : ℝ}
    (hm : IsMarks π α i a b P ρ sA sB) {w v : ℝ} (hw : w ≤ sA) (hv : sB ≤ v) (k : ℤ) :
    P v ≠ P w + ((k : ℝ), 0) := by
  obtain ⟨n, hn⟩ := hk.wall_of_ge
  intro he
  have h1 : P (max w a) = P w := by
    rcases le_total w a with h | h
    · rw [max_eq_right h, hk.wall_of_le w h, hk.wall_of_le a le_rfl]
    · rw [max_eq_left h]
  have h2 : P (min v b) = P v := by
    rcases le_total v b with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, hn v h, hn b le_rfl]
  have := hk.wall_injective (min v b)
    ⟨le_min (by linarith [hm.a_lt, hm.lt]) hk.a_lt_b.le, min_le_right _ _⟩ (max w a)
    ⟨le_max_right _ _, max_le (by linarith [hm.lt, hm.lt_b]) hk.a_lt_b.le⟩ k (by rw [h1, h2, he])
  have h3 : max w a ≤ sA := max_le hw hm.a_lt.le
  have h4 : sB ≤ min v b := le_min hv hm.lt_b.le
  linarith [hm.lt]

/-- **The slid arc is reached through admissible arcs.** -/
theorem exists_slide (hs : IsStraightened π α δ x) (hk : IsNullKnot π α i δ x a b P ρ g G)
    (hend : ∀ s, (i, s) ∈ collarEnds π α) {sA sB : ℝ} (hm : IsMarks π α i a b P ρ sA sB)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {κ d : ℝ}
    {y w R tL tR ψ : ℝ → ℝ} (hc : IsCorner δ χ ρ a b sA sB κ d y w R tL tR ψ) :
    ∃ G₁ : ℝ → FramedPoint S.carrier,
      IsFieldPath α i (fun t => inclPoint (α.arc i t)) G₁ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (G₁ t).proj = slideCurve π α i δ P χ tL ψ t := by
  obtain ⟨n, hn⟩ := hk.wall_of_ge
  have hδ := hs.pos
  have hδ4 := hs.lt_quarter
  -- the change of parameter
  have hmono : StrictMonoOn ψ (Icc 0 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 1) hc.contDiff_param.continuous.continuousOn
      fun t ht => hc.deriv_param t (interior_subset ht)
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hψm : ∀ t ∈ Icc (0 : ℝ) 1, ψ t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨hc.param_zero ▸ hmono.monotoneOn h00 ht ht.1, hc.param_one ▸ hmono.monotoneOn ht h11 ht.2⟩
  have hval : ∀ c ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, ψ t = c := fun c hc' =>
    intermediate_value_Icc zero_le_one hc.contDiff_param.continuous.continuousOn
      (by rw [hc.param_zero, hc.param_one]; exact hc')
  obtain ⟨k₁, hk₁, hψk₁⟩ := hval (3 * δ / 4) ⟨by linarith, by linarith⟩
  obtain ⟨j₁, hj₁, hψj₁⟩ := hval δ ⟨by linarith, by linarith⟩
  obtain ⟨j₂, hj₂, hψj₂⟩ := hval (1 - δ) ⟨by linarith, by linarith⟩
  obtain ⟨k₂, hk₂, hψk₂⟩ := hval (1 - 3 * δ / 4) ⟨by linarith, by linarith⟩
  have hkj₁ : k₁ < j₁ := (hmono.lt_iff_lt hk₁ hj₁).1 (by rw [hψk₁, hψj₁]; linarith)
  have hjk₂ : j₂ < k₂ := (hmono.lt_iff_lt hj₂ hk₂).1 (by rw [hψk₂, hψj₂]; linarith)
  have hj₁0 : 0 < j₁ := (hmono.lt_iff_lt h00 hj₁).1 (by rw [hc.param_zero, hψj₁]; linarith)
  have hj₂1 : j₂ < 1 := (hmono.lt_iff_lt hj₂ h11).1 (by rw [hc.param_one, hψj₂]; linarith)
  have hlt₁ : ∀ t ∈ Icc (0 : ℝ) 1, (ψ t < δ ↔ t ∈ Ioo (-1) j₁) := fun t ht => by
    rw [← hψj₁, hmono.lt_iff_lt ht hj₁]
    exact ⟨fun h => ⟨by linarith [ht.1], h⟩, And.right⟩
  have hlt₂ : ∀ t ∈ Icc (0 : ℝ) 1, (1 - δ < ψ t ↔ t ∈ Ioo j₂ 2) := fun t ht => by
    rw [← hψj₂, hmono.lt_iff_lt hj₂ ht]
    exact ⟨fun h => ⟨h, by linarith [ht.2]⟩, And.left⟩
  have hψd : ∀ t ∈ Icc (0 : ℝ) 1, deriv ψ t / δ ≠ 0 := fun t ht =>
    div_ne_zero (hc.deriv_param t ht).ne' hδ.ne'
  -- the arc with the new parameter
  have hGs₀ : ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ (fun t => inclPoint (α.arc i t))
      (Icc 0 1) := contMDiff_inclPoint.comp_contMDiffOn (α.isTangleBand.smooth i)
  have hp₀ := (isArcField_arc (α := α) (i := i)).reparam hGs₀ hc.contDiff_param hc.param_zero
    hc.param_one hc.deriv_param
  set G₀ : ℝ → FramedPoint S.carrier := fun t => inclPoint (α.arc i (ψ t))
  have hG₀s : ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ G₀ (Icc 0 1) :=
    hGs₀.comp hc.contDiff_param.contMDiff.contMDiffOn hψm
  have hG₀p : ∀ t, (G₀ t).proj = arcCurve α i (ψ t) := fun _ => rfl
  -- the arc near its ends
  have hfalse : ∀ t ∈ Icc (0 : ℝ) δ, arcCurve α i t = wallMap π (t / δ) (x (i, false)) :=
    fun t ht => by simpa using hs.straight _ (hend false) t ⟨ht.1, by linarith [ht.2]⟩
  have htrue : ∀ t ∈ Icc (1 - δ) 1, arcCurve α i t = wallMap π ((1 - t) / δ) (x (i, true)) :=
    fun t ht => by
      simpa using hs.straight _ (hend true) (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hcollar : ∀ r ∈ Ico (0 : ℝ) 1, ∀ z, ∀ t ∈ Icc (0 : ℝ) 1,
      arcCurve α i t = wallMap π r z → t < δ ∧ (∃ k : ℤ, z = x (i, false) + ((k : ℝ), 0)) ∨
        1 - δ < t ∧ ∃ k : ℤ, z = x (i, true) + ((k : ℝ), 0) := by
    intro r hr z t ht he
    have hmem : (arcCurve α i t).1 ∈ closedCollar π := by
      rw [he]; exact ⟨(z.1, r), ⟨trivial, hr.1, hr.2.le⟩, rfl⟩
    obtain ⟨s, -, hτ⟩ := hs.arc_collar i t ht hmem
    have hr' : r ∈ Ico (0 : ℝ) 2 := ⟨hr.1, hr.2.trans one_lt_two⟩
    cases s
    · change t ≤ δ at hτ
      rw [hfalse t ⟨ht.1, hτ⟩, hs.wallMap_eq_iff ⟨div_nonneg ht.1 hδ.le,
        (div_le_one hδ).2 hτ |>.trans_lt one_lt_two⟩ hr'] at he
      exact .inl ⟨(div_lt_one hδ).1 (he.1 ▸ hr.2), he.2⟩
    · change 1 - t ≤ δ at hτ
      rw [htrue t ⟨by linarith, ht.2⟩, hs.wallMap_eq_iff ⟨div_nonneg (by linarith [ht.2]) hδ.le,
        (div_le_one hδ).2 hτ |>.trans_lt one_lt_two⟩ hr'] at he
      have := (div_lt_one hδ).1 (he.1 ▸ hr.2)
      exact .inr ⟨by linarith, he.2⟩
  -- the end at the start
  let v : ℝ → ℝ := fun t => χ (tL t) + (1 - δ / 2)
  have hvs : ContDiff ℝ ∞ v := (hχ.comp hc.contDiff_left).add contDiff_const
  have hv : ∀ t ∈ Icc (0 : ℝ) 1 ∩ Ioo (-1) j₁, ∀ u ∈ Icc (0 : ℝ) 1,
      sB ≤ (1 - u) * b + u * v t := fun t ht u hu => by
    show sB ≤ (1 - u) * b + u * (χ (tL t) + (1 - δ / 2))
    nlinarith [(hc.first t ht.1 ((hlt₁ t ht.1).2 ht.2)).1, hm.lt_b, hu.1, hu.2,
      mul_nonneg hu.1 (sub_nonneg.2 (hc.first t ht.1 ((hlt₁ t ht.1).2 ht.2)).1),
      mul_nonneg (sub_nonneg.2 hu.2) (sub_nonneg.2 hm.lt_b.le)]
  have hb0 : ∀ t, P ((1 - (0 : ℝ)) * b + 0 * v t) = x (i, false) + ((n : ℝ), 0) := fun t => by
    rw [sub_zero, one_mul, zero_mul, add_zero, hn b le_rfl]
  obtain ⟨G₁, hpath₁, hG₁s, hG₁p⟩ := hs.exists_footMove hp₀.isArcField_last hG₀s (b₀ := false)
    (j₀ := -1) (k₀ := -1 / 2) (k₁ := k₁) (j₁ := j₁) (by norm_num) hkj₁
    ⟨by norm_num [endTime], hk₁.1⟩ (fun h => by
      have h' : (1 : ℝ) < j₁ := h.2
      linarith [hj₁.2])
    (r := fun t => ψ t / δ) (hc.contDiff_param.div_const δ) (by simp [endTime, hc.param_zero])
    (fun t ht => ⟨div_nonneg (hψm t ht.1).1 hδ.le, (div_lt_one hδ).2 ((hlt₁ t ht.1).2 ht.2)⟩)
    (fun t ht => by rw [deriv_div_const]; exact hψd t ht.1)
    (fun s hs' t ht e => hmono.injOn hs'.1 ht.1 ((div_left_inj' hδ.ne').1 e))
    (f := fun p => P ((1 - p.1) * b + p.1 * v p.2))
    (hk.contDiff_wall.comp (((contDiff_const.sub contDiff_fst).mul contDiff_const).add
      (contDiff_fst.mul (hvs.comp contDiff_snd))))
    (fun t ht => by
      rw [hG₀p, hfalse _ ⟨(hψm t ht.1).1, ((hlt₁ t ht.1).2 ht.2).le⟩]
      simp only [hb0]
      exact (hs.wallMap_add_turn ⟨div_nonneg (hψm t ht.1).1 hδ.le,
        ((div_lt_one hδ).2 ((hlt₁ t ht.1).2 ht.2)).trans one_lt_two⟩ _ n).symm)
    (fun u hu t ht hnot => by
      have hk' : k₁ < t := not_le.1 fun h => hnot ⟨by linarith [ht.1.1], h⟩
      have hbv : b ≤ v t := (hc.first t ht.1 ((hlt₁ t ht.1).2 ht.2)).2.2
        (hψk₁ ▸ hmono hk₁ ht.1 hk')
      simp only [hb0]
      exact hn _ (by nlinarith [mul_nonneg hu.1 (sub_nonneg.2 hbv)]))
    (fun u _ t _ => hk.wall_height _) (fun u _ t _ => hk.wall_avoid _)
    (fun u hu t ht t' ht' hnot e => by
      rw [hG₀p] at e
      rcases hcollar _ ⟨div_nonneg (hψm t ht.1).1 hδ.le,
        (div_lt_one hδ).2 ((hlt₁ t ht.1).2 ht.2)⟩ _ _ (hψm t' ht') e with ⟨h, -⟩ | ⟨-, k, he⟩
      · exact hnot ((hlt₁ t' ht').1 h)
      · rw [← hk.wall_of_le a le_rfl] at he
        exact hk.wall_ne hm hm.a_lt.le (hv t ht u hu) k he)
    (fun u hu => hm.edge_last _ (hv 0 ⟨h00, by norm_num, hj₁0⟩ u hu))
    (fun u hu q hq hq' => by
      have hv0 := hv 0 ⟨h00, by norm_num, hj₁0⟩ u hu
      show (P ((1 - u) * b + u * v 0)).2 ≠ _
      by_cases hqi : q.1 = i
      · obtain rfl : q = (i, true) := by
          rcases q with ⟨j, s⟩
          cases s <;> simp_all
        have hedge : endEdge α i true = endEdge α i false :=
          (connectedComponentIn_eq hq').symm
        simp only [fieldHeight, if_true]
        rw [hG₀p, show endTime true = (1 : ℝ) from rfl, hc.param_one,
          htrue 1 ⟨by linarith, le_rfl⟩, ← hk.wall_of_le a le_rfl]
        exact (hm.height_ne hedge a hm.a_lt.le _ hv0).symm
      · simp only [fieldHeight, if_neg hqi]
        exact hm.height_last _ hv0 q hqi hq')
  -- the end at the finish
  let z : ℝ → ℝ := fun t => χ (tL t)
  have hzs : ContDiff ℝ ∞ z := hχ.comp hc.contDiff_left
  have hz : ∀ t ∈ Icc (0 : ℝ) 1 ∩ Ioo j₂ 2, ∀ u ∈ Icc (0 : ℝ) 1,
      (1 - u) * a + u * z t ≤ sA := fun t ht u hu => by
    show (1 - u) * a + u * χ (tL t) ≤ sA
    nlinarith [mul_nonneg hu.1 (sub_nonneg.2 (hc.last t ht.1 ((hlt₂ t ht.1).2 ht.2)).1),
      mul_nonneg (sub_nonneg.2 hu.2) (sub_nonneg.2 hm.a_lt.le)]
  have ha0 : ∀ t, P ((1 - (0 : ℝ)) * a + 0 * z t) = x (i, true) := fun t => by
    rw [sub_zero, one_mul, zero_mul, add_zero, hk.wall_of_le a le_rfl]
  have hj₁₂ : j₁ < j₂ := (hmono.lt_iff_lt hj₁ hj₂).1 (by rw [hψj₁, hψj₂]; linarith)
  have hdepth : ∀ t ∈ Icc (0 : ℝ) 1 ∩ Ioo j₂ 2, (1 - ψ t) / δ ∈ Ico (0 : ℝ) 1 := fun t ht =>
    ⟨div_nonneg (sub_nonneg.2 (hψm t ht.1).2) hδ.le,
      (div_lt_one hδ).2 (by linarith [(hlt₂ t ht.1).2 ht.2])⟩
  obtain ⟨G₂, hpath₂, -, hG₂p⟩ := hs.exists_footMove hpath₁.isArcField_last hG₁s (b₀ := true)
    (j₀ := j₂) (k₀ := k₂) (k₁ := 3 / 2) (j₁ := 2) hjk₂ (by norm_num)
    ⟨hk₂.2, by norm_num [endTime]⟩ (fun h => by
      have h' : j₂ < (0 : ℝ) := h.1
      linarith [hj₂.1])
    (r := fun t => (1 - ψ t) / δ) ((contDiff_const.sub hc.contDiff_param).div_const δ)
    (by simp [endTime, hc.param_one]) hdepth
    (fun t ht => by
      rw [deriv_div_const, deriv_const_sub, neg_div, neg_ne_zero]
      exact hψd t ht.1)
    (fun s hs' t ht e => hmono.injOn hs'.1 ht.1 (sub_right_inj.1 ((div_left_inj' hδ.ne').1 e)))
    (f := fun p => P ((1 - p.1) * a + p.1 * z p.2))
    (hk.contDiff_wall.comp (((contDiff_const.sub contDiff_fst).mul contDiff_const).add
      (contDiff_fst.mul (hzs.comp contDiff_snd))))
    (fun t ht => by
      rw [hG₁p t ht.1, if_neg fun h : t ∈ Ioo (-1) j₁ => by linarith [h.2, ht.2.1], hG₀p,
        htrue _ ⟨((hlt₂ t ht.1).2 ht.2).le, (hψm t ht.1).2⟩]
      simp only [ha0])
    (fun u hu t ht hnot => by
      have hk' : t < k₂ := not_le.1 fun h => hnot ⟨h, by linarith [ht.1.2]⟩
      have hza : z t ≤ a := (hc.last t ht.1 ((hlt₂ t ht.1).2 ht.2)).2.2
        (hψk₂ ▸ hmono ht.1 hk₂ hk')
      simp only [ha0]
      exact hk.wall_of_le _ (by nlinarith [mul_nonneg hu.1 (sub_nonneg.2 hza)]))
    (fun u _ t _ => hk.wall_height _) (fun u _ t _ => hk.wall_avoid _)
    (fun u hu t ht t' ht' hnot e => by
      rw [hG₁p t' ht'] at e
      split_ifs at e with h
      · rw [hs.wallMap_eq_iff ⟨div_nonneg (hψm t' ht').1 hδ.le,
          ((div_lt_one hδ).2 ((hlt₁ t' ht').2 h)).trans one_lt_two⟩
          ⟨(hdepth t ht).1, (hdepth t ht).2.trans one_lt_two⟩] at e
        obtain ⟨-, k, he⟩ := e
        refine hk.wall_ne hm (hz t ht u hu) (hv t' ⟨ht', h⟩ 1 h11) (-k) ?_
        rw [he]
        ext <;> simp
      · rw [hG₀p] at e
        rcases hcollar _ (hdepth t ht) _ _ (hψm t' ht') e with ⟨-, k, he⟩ | ⟨h', -⟩
        · refine hk.wall_ne hm (hz t ht u hu) hm.lt_b.le (n - k) ?_
          rw [he, hn b le_rfl]
          ext <;> simp
        · exact hnot ((hlt₂ t' ht').1 h'))
    (fun u hu => hm.edge_first _ (hz 1 ⟨h11, hj₂1, by norm_num⟩ u hu))
    (fun u hu q hq hq' => by
      have hz1 := hz 1 ⟨h11, hj₂1, by norm_num⟩ u hu
      show (P ((1 - u) * a + u * z 1)).2 ≠ _
      by_cases hqi : q.1 = i
      · obtain rfl : q = (i, false) := by
          rcases q with ⟨j, s⟩
          cases s <;> simp_all
        have hedge : endEdge α i true = endEdge α i false := connectedComponentIn_eq hq'
        simp only [fieldHeight, if_true]
        have h0 : (0 : ℝ) ∈ Ioo (-1) j₁ := ⟨by norm_num, hj₁0⟩
        rw [show endTime false = (0 : ℝ) from rfl, hG₁p 0 h00, if_pos h0]
        exact hm.height_ne hedge _ hz1 _ (hv 0 ⟨h00, h0⟩ 1 h11)
      · simp only [fieldHeight, if_neg hqi]
        exact hm.height_first _ hz1 q hqi hq')
  refine ⟨G₂, (hp₀.trans hpath₁).trans hpath₂, fun t ht => ?_⟩
  rw [hG₂p t ht, hG₁p t ht, hG₀p, slideCurve]
  by_cases h₁ : ψ t < δ
  · have h₁' := (hlt₁ t ht).1 h₁
    rw [if_pos h₁, if_neg fun h : t ∈ Ioo j₂ 2 => by linarith [h.1, h₁'.2], if_pos h₁']
    simp [v]
  · rw [if_neg h₁, if_neg (mt (hlt₁ t ht).2 h₁)]
    by_cases h₂ : 1 - δ < ψ t
    · rw [if_pos h₂, if_pos ((hlt₂ t ht).1 h₂)]
      simp [z]
    · rw [if_neg h₂, if_neg (mt (hlt₂ t ht).2 h₂)]

end Skein.MarkedBridge
