/-
A corrected spliced pair is a rigid solution of the composite data near the spliced path.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.CompositeCount
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ContractionGauge
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.EndPathSpeed
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.PointMap
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.TemporalKernel
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.TemporalNear

/-!
# Rigid solutions near spliced pairs

The composite frames are smooth, rest at the first frame outside the window and are bounded in
every length, and the spliced path of a pair is a path between the outer ends, bounded in every
length.  So small decaying sections which correct the spliced paths to solutions of the composite
data without decaying kernel give, in the temporal gauge, rigid solutions near the spliced paths.

* `FarTopology.InstantonClosed.isSmoothFamily_compositeFrame`,
  `FarTopology.InstantonClosed.exists_abs_transition_compositeFrame_le`: the frames.
* `FarTopology.InstantonClosed.exists_isEndPath_compositePath`: the spliced path.
* `FarTopology.InstantonClosed.eq_zero_of_temporal_kernel`: no kernel in the temporal gauge.
* `FarTopology.InstantonClosed.eventually_exists_rigid_near`: the solutions.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element} (H : Homotopy P π P' π')
  (K : Homotopy P' π' P π)

omit [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] in
/-- Composed with a shift of the time a smooth family is one. -/
theorem isSmoothFamily_comp_add {f : ℝ → M → ℝ} (hf : IsSmoothFamily f) (c : ℝ) :
    IsSmoothFamily fun t => f (t + c) :=
  hf.comp ((contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd)

/-- The frames of the reversed data are smooth seen from the first frame. -/
theorem isSmoothFamily_reversedFrame (a b : Fin 3) :
    IsSmoothFamily fun t x => e.transition (K.frame t) x a b := by
  refine ContMDiff.congr (contMDiff_finsetSum (t := Finset.univ) fun c _ =>
    (K.smooth_frame a c).mul ((contMDiff_transition e e' c b).comp contMDiff_snd)) fun p => ?_
  exact transition_apply_eq_sum e' e (K.frame p.1) p.2 a b

variable {T : ℝ} {F : ℝ → OrientedFrame o} (hl : ∀ t ≤ 0, F t = H.frame (t + T))
  (hr : ∀ t, 0 ≤ t → F t = K.frame (t - T))

include hl hr

/-- **The composite frames are smooth** when the two interpolations are apart. -/
theorem isSmoothFamily_compositeFrame (hT : 1 ≤ T) (a b : Fin 3) :
    IsSmoothFamily fun t x => e.transition (F t) x a b := fun p => by
  rcases lt_or_ge p.1 (1 / 2) with h | h
  · have heq : ∀ s < 1 / 2, F s = H.frame (s + T) := fun s hs => by
      rcases le_total s 0 with h0 | h0
      · exact hl s h0
      · rw [hr s h0, K.frame_left _ (by linarith), H.frame_right _ (by linarith)]
    exact (isSmoothFamily_comp_add (f := fun t x => e.transition (H.frame t) x a b)
      (H.smooth_frame a b) T p).congr_of_eventuallyEq
      ((continuous_fst.tendsto p).eventually (eventually_lt_nhds h) |>.mono fun q hq => by
        simp only [heq q.1 hq])
  · have heq : ∀ s, 0 < s → F s = K.frame (s + -T) := fun s hs => by
      rw [hr s hs.le, sub_eq_add_neg]
    exact (isSmoothFamily_comp_add (isSmoothFamily_reversedFrame K a b) (-T)
      p).congr_of_eventuallyEq
      ((continuous_fst.tendsto p).eventually
        (eventually_gt_nhds (show (0 : ℝ) < p.1 by linarith)) |>.mono fun q hq => by
        simp only [heq q.1 hq])

/-- Outside the window the composite frames are the first. -/
theorem compositeFrame_eq {t : ℝ} (ht : T + 1 ≤ |t|) : F t = e := by
  rcases le_or_gt 0 t with h | h
  · rw [abs_of_nonneg h] at ht
    rw [hr t h, K.frame_right _ (by linarith)]
  · rw [abs_of_neg h] at ht
    rw [hl t h.le, H.frame_left _ (by linarith)]

omit hl hr

variable [CompactSpace M]

/-- **The composite frames of every length are bounded.** -/
theorem exists_abs_transition_compositeFrame_le :
    ∃ Λ, 0 ≤ Λ ∧ ∀ (T : ℝ) (F : ℝ → OrientedFrame o), (∀ t ≤ 0, F t = H.frame (t + T)) →
      (∀ t, 0 ≤ t → F t = K.frame (t - T)) →
        ∀ t a c x, |e.transition (F t) x a c| ≤ Λ := by
  obtain ⟨Λ₁, h₁, hb₁⟩ := exists_abs_transition_le (e := e) H.smooth_frame (a₀ := 0) (b₀ := 1)
    (fun t ht => by rw [H.frame_left t ht, H.frame_left 0 le_rfl])
    (fun t ht => by rw [H.frame_right t ht, H.frame_right 1 le_rfl])
  obtain ⟨Λ₂, h₂, hb₂⟩ := exists_abs_transition_le (e := e) (isSmoothFamily_reversedFrame K)
    (a₀ := 0) (b₀ := 1)
    (fun t ht => by rw [K.frame_left t ht, K.frame_left 0 le_rfl])
    (fun t ht => by rw [K.frame_right t ht, K.frame_right 1 le_rfl])
  refine ⟨max Λ₁ Λ₂, le_max_of_le_left h₁, fun T F hl hr t a c x => ?_⟩
  rcases le_total t 0 with ht | ht
  · rw [hl t ht]
    exact (hb₁ _ a c x).trans (le_max_left _ _)
  · rw [hr t ht]
    exact (hb₂ _ a c x).trans (le_max_right _ _)

variable [T2Space M] (d : OrientationData P π) (d' : OrientationData P' π')
  {a z : IrreducibleCriticalClass P π} {b : IrreducibleCriticalClass P' π'}
  {L L' : ℝ → Form M} {h k : M → ℍ[ℝ]}

/-- **The spliced path of a pair** joins the outer ends, with one bound for every length. -/
theorem exists_isEndPath_compositePath (hL : (L, h) ∈ H.indexZeroSolutions d d' a b)
    (hL' : (L', k) ∈ K.indexZeroSolutions d' d b z) :
    ∃ B : ℝ, ∀ T, IsEndPath e (d.rep a) (gaugeTransform e (fun x => k x * h x) (d.rep z))
        (compositePath K d' b h L L' T) ∧
      ∀ t i x, ‖compositePath K d' b h L L' T t i x‖ ≤ B := by
  have ha := isConnection_rep d a
  have hb := isConnection_rep d' b
  have hη := isConnection_gaugeTransform e' hL.1 hb
  have hz := isConnection_rep d z
  have hγ := isConnection_gaugeTransform e (mul_mem_gaugeGroup hL'.1 hL.1) hz
  have hK := homotopy_isFlowLine_gaugeTransform K hL.1 hb
    (isConnection_gaugeTransform e hL'.1 hz) hL'.2.1
  rw [← gaugeTransform_mul e hL'.1 hL.1] at hK
  have hA : IsEndPath e (d.rep a) (gaugeTransform e' h (d'.rep b)) L :=
    ⟨hL.2.1.1, hL.2.1.2.1, hL.2.1.2.2.2.1, hL.2.1.2.2.2.2⟩
  have hB : IsEndPath e (gaugeTransform e' h (d'.rep b))
      (gaugeTransform e (fun x => k x * h x) (d.rep z))
      fun t => gaugeTransform (K.frame t) h (L' t) :=
    ⟨hK.1, hK.2.1, isExpSmall_frame e hK.2.1 hη hK.2.2.2.1,
      isExpSmall_frame e hK.2.1 hγ hK.2.2.2.2⟩
  obtain ⟨BA, hBA0, hBA⟩ := exists_bound_isEndPath hA ha hη
  obtain ⟨BB, hBB0, hBB⟩ := exists_bound_isEndPath hB hη hγ
  refine ⟨BA + BB, fun T => ⟨isEndPath_preglue ha hγ hη hA.1 hA.2.1 hB.1 hB.2.1 hA.2.2.1
    hB.2.2.2 T, fun t i x => ?_⟩⟩
  obtain ⟨hc0, hc1⟩ := spliceCutOff_mem t
  have he : compositePath K d' b h L L' T t i x = spliceCutOff t • L (t + T) i x +
      (1 - spliceCutOff t) • gaugeTransform (K.frame (t - T)) h (L' (t - T)) i x := by
    simp only [compositePath, preglue, Pi.add_apply, Pi.smul_apply, Pi.sub_apply]
    module
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hc0,
    abs_of_nonneg (sub_nonneg.2 hc1)]
  exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hc1).trans (hBA _ i x).1)
    ((mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans (hBB _ i x).1)

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- **No kernel in the temporal gauge**: where the linearised operator with the bracket of the
time component has no decaying kernel, its transform to the temporal gauge has none. -/
theorem eq_zero_of_temporal_kernel {F : ℝ → OrientedFrame o} {G : ℝ → Form M → Form M}
    (hG : ∀ g ∈ gaugeGroup M, ∀ t B, IsConnection B →
      G t (gaugeTransform e g B) = fun a x => star (g x) * G t B a x * g x)
    {B : ℝ → Form M} (hB : ∀ t, IsConnection (B t)) {γ u : ℝ → M → ℍ[ℝ]}
    (hγre : ∀ t x, (γ t x).re = 0) (hu : IsSmoothFamily u) (hug : ∀ t, u t ∈ gaugeGroup M)
    (hub : ∀ n, IsFamilyBounded e univ (fun _ => 1) n u)
    (hud : ∀ t x, HasDerivAt (fun s => u s x) (-γ t x * u t x) t)
    (hker : ∀ w ∈ sections e, pathLinearization e F G B w + timeBracket γ w = 0 → w = 0) :
    ∀ w ∈ sections e,
      pathLinearization e F G (fun t => gaugeTransform (F t) (u t) (B t)) w = 0 → w = 0 := by
  intro w hw hw0
  have husg : ∀ t, (fun x => star (u t x)) ∈ gaugeGroup M := fun t => star_mem_gaugeGroup (hug t)
  set u' : ℝ → M → ℍ[ℝ] := fun t x => star (u t x)
  have hw' : timeConj u' w ∈ sections e :=
    timeConj_mem_sections (isSmoothFamily_star hu) husg (fun n => (hub n).star hu) hw
  have hzero : ∀ v : ℝ → M → ℍ[ℝ], timeConj v (0 : PairPath M) = 0 := fun v => by
    funext t
    refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
      simp [timeConj, gaugeConj]
  have h1 := fun t => mul_star_of_mem_gaugeGroup (hug t)
  have h2 := fun t => star_mul_of_mem_gaugeGroup (hug t)
  have hinv : ∀ v : PairPath M, timeConj u (timeConj u' v) = v ∧
      timeConj u' (timeConj u v) = v := fun v => by
    constructor <;>
    · funext t
      refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
        simp [timeConj, gaugeConj, u', inv_eq_star_of_mem_gaugeGroup (hug t),
          inv_eq_star_of_mem_gaugeGroup (husg t), ← mul_assoc, h1 t x, h2 t x,
          mul_assoc _ (u t x) (star (u t x)), mul_assoc _ (star (u t x)) (u t x)]
  have h := pathLinearization_temporal (F := F) hG hB hγre hug hud hw'.1 hw'.2.1
    (isSmoothPair_of_mem_sections hw')
  rw [(hinv w).1, hw0] at h
  have hx : pathLinearization e F G B (timeConj u' w) + timeBracket γ (timeConj u' w) = 0 := by
    rw [← (hinv (_ + _)).2, ← h, hzero]
  rw [← (hinv w).1, hker _ hw' hx, hzero]

/-- **The rigid solutions near the spliced paths**, from small decaying sections which solve the
composite equation near them without decaying kernel: hexist of `eventually_rigidMap_composite`. -/
theorem eventually_exists_rigid_near (hL : (L, h) ∈ H.indexZeroSolutions d d' a b)
    (hL' : (L', k) ∈ K.indexZeroSolutions d' d b z) {δ : ℝ} (hδ : 0 < δ)
    (hsec : ∀ ε > 0, ∀ᶠ T in atTop, ∀ F : ℝ → OrientedFrame o,
      (∀ t ≤ 0, F t = H.frame (t + T)) → (∀ t, 0 ≤ t → F t = K.frame (t - T)) →
      ∃ v ∈ sections e,
        (∀ t x, ‖(v t).1 x‖ ≤ ε * Real.exp (-δ * |t|) ∧
          ∀ i, ‖e.deriv i (v t).1 x‖ ≤ ε * Real.exp (-δ * |t|) ∧ ‖(v t).2 i x‖ ≤ ε) ∧
        (∀ t i x, deriv (fun s => compositePath K d' b h L L' T s i x) t -
            pathField e F (concatGradient H K T) t (compositePath K d' b h L L' T t) i x +
          (pathLinearization e F (concatGradient H K T) (compositePath K d' b h L L' T) v t).2 i x -
            (pathRemainder e F (concatGradient H K T) t (compositePath K d' b h L L' T t)
              (v t)).2 i x = 0) ∧
        ∀ w ∈ sections e, pathLinearization e F (concatGradient H K T)
            (fun t => compositePath K d' b h L L' T t + (v t).2) w +
          timeBracket (fun t => (v t).1) w = 0 → w = 0) :
    ∀ ε > 0, ∀ᶠ T in atTop, ∀ F : ℝ → OrientedFrame o, (∀ t ≤ 0, F t = H.frame (t + T)) →
      (∀ t, 0 ≤ t → F t = K.frame (t - T)) →
      ∃ u ∈ rigidSolutions F (concatGradient H K T) d a z,
        ∀ t i x, ‖u t i x - compositePath K d' b h L L' T t i x‖ ≤ ε := by
  obtain ⟨B, hB⟩ := exists_isEndPath_compositePath H K d d' hL hL'
  obtain ⟨Λ, -, hΛ⟩ := exists_abs_transition_compositeFrame_le H K
  obtain ⟨C, hC, hnear⟩ := exists_norm_temporal_sub_le (M := M) (o := o) (e := e) (Λ := Λ) hδ
  intro ε hε
  set Q := C * (2 + |B|) + 1 with hQ
  filter_upwards [hsec (min 1 (ε / Q)) (lt_min one_pos (by positivity)),
    eventually_ge_atTop (1 : ℝ)] with T hT hT1 F hl hr
  obtain ⟨v, hv, hsize, heq, hker⟩ := hT F hl hr
  obtain ⟨⟨hA, hAs, hAα, hAβ⟩, hAB⟩ := hB T
  have hγs : IsSmoothFamily fun t => (v t).1 := hv.1
  have hγre : ∀ t x, ((v t).1 x).re = 0 := fun t x => (hv.2.2.1 t x).1
  have hG : ∀ g ∈ gaugeGroup M, ∀ t B, IsConnection B →
      concatGradient H K T t (gaugeTransform e g B) =
        fun a x => star (g x) * concatGradient H K T t B a x * g x := fun g hg t B hB => by
    rw [← contractionGradient_zero H K (c := 0) rfl]
    exact contractionGradient_gaugeTransform H K T 0 hg 0 t hB
  obtain ⟨u, g, hu, hug, hg, hud, hlim, hsol⟩ := exists_isPathSolution_of_section (e' := e)
    (R := T + 1) (isSmoothFamily_compositeFrame H K hl hr hT1)
    (fun t ht => compositeFrame_eq H K hl hr (le_abs.2 (Or.inr (by linarith))))
    (fun t ht => compositeFrame_eq H K hl hr (le_abs.2 (Or.inl ht)))
    hG (isConnection_rep d a)
    (isConnection_gaugeTransform e (mul_mem_gaugeGroup hL'.1 hL.1) (isConnection_rep d z))
    hA hAs hAα hAβ hv heq
  have hkh := mul_mem_gaugeGroup hL'.1 hL.1
  rw [← gaugeTransform_mul e hkh hg] at hsol
  have hb : ∀ t, IsConnection (compositePath K d' b h L L' T t + (v t).2) := fun t =>
    (hA t).add fun i => ⟨contMDiff_slice (F := fun s => (v s).2 i) (hv.2.1 i) t,
      fun x => (hv.2.2.1 t x).2 i⟩
  refine ⟨_, ⟨_, mul_mem_gaugeGroup hkh hg, hsol, eq_zero_of_temporal_kernel hG hb hγre hu hug
    (isFamilyBounded_temporalGauge hv hu hud) hud hker⟩, fun t i x => ?_⟩
  obtain ⟨δ', hδ', hvb⟩ := (isExpSmall_iff_isFamilyBounded hγs hv.2.1).1 hv.2.2.2
  set ρ := min 1 (ε / Q)
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  have hρ0 : 0 ≤ ρ := (lt_min one_pos (by positivity)).le
  have hρε : ρ * Q ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have hb2 : ‖(v t).2 i x‖ ≤ ρ := ((hsize t x).2 i).2
  have hn := hnear _ u ρ hγs hu hγre hug hud hlim
    (fun j y => tendsto_deriv_of_temporalGauge hγs hγre hδ' (fun n => (hvb n).1) hud hlim j y)
    (fun s y => (hsize s y).1) (fun j s y => ((hsize s y).2 j).1) (F t)
    (compositePath K d' b h L L' T t + (v t).2) t i x fun j => hΛ T F hl hr t i j x
  have hAv : ‖(compositePath K d' b h L L' T t + (v t).2) i x‖ ≤ |B| + 1 :=
    (norm_add_le _ _).trans (add_le_add ((hAB t i x).trans (le_abs_self B)) (hb2.trans hρ1))
  calc _ = ‖gaugeTransform (F t) (u t) (compositePath K d' b h L L' T t + (v t).2) i x -
          (compositePath K d' b h L L' T t + (v t).2) i x + (v t).2 i x‖ := by
        congr 1
        simp only [Pi.add_apply]
        abel
    _ ≤ C * ρ * (1 + ‖(compositePath K d' b h L L' T t + (v t).2) i x‖) + ρ :=
        (norm_add_le _ _).trans (add_le_add hn hb2)
    _ ≤ C * ρ * (2 + |B|) + ρ := by
        have h' := mul_le_mul_of_nonneg_left hAv (mul_nonneg hC hρ0)
        linarith
    _ ≤ ε := le_trans (le_of_eq (by rw [hQ]; ring)) hρε

end FarTopology.InstantonClosed

end
