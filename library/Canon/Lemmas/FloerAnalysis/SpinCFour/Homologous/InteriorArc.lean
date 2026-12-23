/-
Punctures on an arc in the interior.
-/
import Canon.Lemmas.Checks.SpinCFour.Arc
import Canon.Lemmas.FloerAnalysis.SpinCFour.Homologous.BallDegree
import Canon.Lemmas.FloerAnalysis.SpinCFour.Homologous.JoinedOff
import Canon.Lemmas.Manifold.InteriorChart
import Mathlib.Analysis.Complex.Tietze

/-!
# Punctures on an arc in the interior

Finitely many points of a connected open set of interior points lie on an arc.  A map to the
quaternions that has no zeros off these points, and is `1` off a compact part of the set, is joined
off the arc to a map without zeros: the complement of the arc is pushed out of a ball, and the zeros
in the ball are removed.

## Main result

* `FloerAnalysis.exists_arc_of_interior`
-/

open Set Metric
open scoped Quaternion Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace FloerAnalysis

section Segment

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {v : E}

/-- The complement of a segment is pushed out of a ball. -/
private theorem exists_push (hv : ‖v‖ = 1) {S : Set E} (hS : S = (fun s : ℝ => s • v) '' Icc 0 1) :
    ∃ ρ : ℝ → E → E, ContinuousOn (fun p : ℝ × E => ρ p.1 p.2) (univ ×ˢ Sᶜ) ∧
      ∀ y ∉ S, ρ 0 y = y ∧ 2 ≤ ‖ρ 1 y‖ ∧ (∀ t ∈ Icc (0 : ℝ) 1, ρ t y ∉ S) ∧
        (4 ≤ ‖y‖ → ∀ t, ρ t y = y) := by
  let a : E → ℝ := fun y => max 0 (min 1 ⟪v, y⟫)
  let n : E → E := fun y => y - a y • v
  let c : ℝ → E → ℝ := fun t y => 1 + t * (max 1 (3 / ‖n y‖) - 1)
  have ha (y : E) : a y ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hav (y : E) : ‖a y • v‖ ≤ 1 := by
    rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_nonneg (ha y).1]
    exact (ha y).2
  have hn (y : E) (hy : y ∉ S) : 0 < ‖n y‖ :=
    norm_pos_iff.2 fun h => hy (hS ▸ ⟨a y, ha y, (sub_eq_zero.1 h).symm⟩)
  refine ⟨fun t y => a y • v + c t y • n y, ?_, fun y hy => ⟨?_, ?_, fun t ht hm => ?_,
    fun h t => ?_⟩⟩
  · have h1 : ContinuousOn (fun p : ℝ × E => 3 / ‖n p.2‖) (univ ×ˢ Sᶜ) :=
      continuousOn_const.div (by fun_prop) fun p hp => (hn p.2 hp.2).ne'
    fun_prop
  · simp [c, n]
  · have h1 : 3 ≤ ‖c 1 y • n y‖ := by
      rw [norm_smul, ← div_le_iff₀ (hn y hy)]
      refine le_trans ?_ (le_abs_self _)
      simp [c]
    have h2 := norm_sub_norm_le (c 1 y • n y) (-(a y • v))
    rw [norm_neg, sub_neg_eq_add, add_comm (c 1 y • n y)] at h2
    linarith [hav y]
  · rw [hS] at hm
    obtain ⟨s, hs, h1 : s • v = a y • v + c t y • n y⟩ := hm
    have hc : 0 < c t y := by
      have := mul_nonneg ht.1 (sub_nonneg.2 (le_max_left 1 (3 / ‖n y‖)))
      simp only [c]
      linarith
    have h2 := congrArg (⟪n y, ·⟫) (sub_eq_of_eq_add' h1)
    simp only [← sub_smul, real_inner_smul_right, real_inner_self_eq_norm_sq] at h2
    have h3 : ⟪n y, v⟫ = ⟪v, y⟫ - a y := by
      rw [real_inner_comm, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hv]
      ring
    have h4 : (s - a y) * (⟪v, y⟫ - a y) ≤ 0 := by
      rcases le_total ⟪v, y⟫ 0 with h | h
      · rw [show a y = 0 from max_eq_left ((min_le_right _ _).trans h), sub_zero, sub_zero]
        exact mul_nonpos_of_nonneg_of_nonpos hs.1 h
      · rcases le_total 1 ⟪v, y⟫ with h' | h'
        · rw [show a y = 1 by simp [a, h']]
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hs.2]) (by linarith)
        · simp [a, h, h']
    have h5 := mul_pos hc (pow_pos (hn y hy) 2)
    rw [h3] at h2
    linarith
  · have h1 : 3 ≤ ‖n y‖ := by
      have := norm_sub_norm_le y (a y • v)
      linarith [hav y]
    have h2 : c t y = 1 := by
      simp only [c, max_eq_left (div_le_one_of_le₀ h1 (norm_nonneg _))]
      ring
    show a y • v + c t y • n y = y
    rw [h2, one_smul]
    exact add_sub_cancel _ _

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ProperSpace E]

/-- The complement of an arc in a chart is pushed out of a ball. -/
private theorem exists_push_chart (hv : ‖v‖ = 1) {S : Set E}
    (hS : S = (fun s : ℝ => s • v) '' Icc 0 1) {e : OpenPartialHomeomorph X E}
    (he : e.target = univ) : ∃ ρ : ℝ → X → X,
      ContinuousOn (fun p : ℝ × X => ρ p.1 p.2) (univ ×ˢ (e.symm '' S)ᶜ) ∧
      ∀ x ∉ e.symm '' S, ρ 0 x = x ∧ ρ 1 x ∉ e.symm '' ball 0 2 ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ρ t x ∉ e.symm '' S) ∧
          (x ∉ e.symm '' closedBall 0 4 → ∀ t, ρ t x = x) := by
  classical
  obtain ⟨ρ, hρ, h⟩ := exists_push hv hS
  have hi (y : E) : e (e.symm y) = y := e.right_inv (he ▸ mem_univ y)
  have hs (y : E) : e.symm y ∈ e.source := e.map_target (he ▸ mem_univ y)
  have hm {T : Set E} {y : E} : e.symm y ∈ e.symm '' T ↔ y ∈ T := by
    refine ⟨?_, mem_image_of_mem _⟩
    rintro ⟨z, hz, h⟩
    rwa [← hi y, ← h, hi]
  have hx {x : X} (hx : x ∈ e.source) {T : Set E} : x ∈ e.symm '' T ↔ e x ∈ T := by
    rw [← hm, e.left_inv hx]
  have hc : Continuous e.symm := continuousOn_univ.1 (he ▸ e.continuousOn_symm)
  let f : ℝ → X → X := fun t x => if x ∈ e.source then e.symm (ρ t (e x)) else x
  have hf {x : X} (hx : x ∈ e.source) (t : ℝ) : f t x = e.symm (ρ t (e x)) := if_pos hx
  have hf' {x : X} (hx : x ∉ e.source) (t : ℝ) : f t x = x := if_neg hx
  have key : ∀ x ∉ e.symm '' S, f 0 x = x ∧ f 1 x ∉ e.symm '' ball 0 2 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, f t x ∉ e.symm '' S) ∧
        (x ∉ e.symm '' closedBall 0 4 → ∀ t, f t x = x) := fun x hxS => by
    by_cases hxs : x ∈ e.source
    · obtain ⟨h1, h2, h3, h4⟩ := h (e x) ((hx hxs).not.1 hxS)
      simp only [hf hxs, hm, hx hxs, h1, e.left_inv hxs, true_and]
      exact ⟨by simpa using h2, h3, fun h5 t => by
        rw [h4 (by simpa using (not_le.1 (mt mem_closedBall_zero_iff.2 h5)).le), e.left_inv hxs]⟩
    · simp only [hf' hxs, implies_true, and_true, true_and]
      refine ⟨?_, fun _ _ => hxS⟩
      rintro ⟨y, -, rfl⟩
      exact hxs (hs y)
  have hS' : IsClosed (e.symm '' S) :=
    ((hS ▸ isCompact_Icc.image (by fun_prop) : IsCompact S).image hc).isClosed
  refine ⟨f, ?_, key⟩
  have h1 : ContinuousOn (fun p : ℝ × X => f p.1 p.2) (univ ×ˢ (e.source \ e.symm '' S)) := by
    refine (hc.comp_continuousOn (hρ.comp (continuousOn_fst.prodMk (e.continuousOn.comp
      continuousOn_snd fun p hp => hp.2.1)) fun p hp => ⟨mem_univ _, ?_⟩)).congr fun p hp =>
        hf hp.2.1 _
    exact (hx hp.2.1).not.1 hp.2.2
  have h2 : ContinuousOn (fun p : ℝ × X => f p.1 p.2)
      (univ ×ˢ ((e.symm '' closedBall 0 4)ᶜ \ e.symm '' S)) :=
    continuousOn_snd.congr fun p hp => (key _ hp.2.2).2.2.2 hp.2.1 _
  refine (h1.union_of_isOpen h2 (isOpen_univ.prod (e.open_source.sdiff hS')) (isOpen_univ.prod
    (((isCompact_closedBall 0 4).image hc).isClosed.isOpen_compl.sdiff hS'))).mono fun p hp => ?_
  by_cases hps : p.2 ∈ e.source
  · exact .inl ⟨mem_univ _, hps, hp.2⟩
  · refine .inr ⟨mem_univ _, ?_, hp.2⟩
    rintro ⟨y, -, hy⟩
    exact hps (hy ▸ hs y)

end Segment

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]

/-- **Punctures on an arc in the interior**: off an arc through them, a map without other zeros is
joined to one without any. -/
theorem exists_arc_of_interior (oX : Manifold.Orientation (𝓡∂ 4) X) {O : Set X} (hO : IsOpen O)
    (hOc : IsPreconnected O) (hOi : ∀ x ∈ O, (𝓡∂ 4).IsInteriorPoint x) {P : Finset X}
    (hP : P.Nonempty) (hPO : ↑P ⊆ O) {w : X → ℍ[ℝ]} (hw : ContinuousOn w (P : Set X)ᶜ)
    (h0 : ∀ x ∉ P, w x ≠ 0) {K : Set X} (hK : IsCompact K) (hKO : K ⊆ O) (h1 : ∀ x ∉ K, w x = 1) :
    ∃ A ⊆ O, IsEmbeddedOneManifold A ∧ ↑P ⊆ A ∧ ∃ w', Continuous w' ∧ (∀ x, w' x ≠ 0) ∧
      JoinedOff O A w w' := by
  obtain ⟨x₀, hx₀⟩ := hP
  obtain ⟨e₀, -, -, hO₀, ht₀, he₀, he₀', -⟩ :=
    Manifold.exists_openPartialHomeomorph_of_isInteriorPoint
      (.refl ℝ (EuclideanSpace ℝ (Fin 4))) (hOi x₀ (hPO hx₀)) (hO.mem_nhds (hPO hx₀))
  let v : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
  have hv : ‖v‖ = 1 := by simp [v]
  have hv0 : v ≠ 0 := norm_ne_zero_iff.1 (hv ▸ one_ne_zero)
  let S : Set (EuclideanSpace ℝ (Fin 4)) := (fun s : ℝ => s • v) '' Icc 0 1
  -- the arc in the chart, and the chart moved to the punctures
  let γ : Icc (0 : ℝ) 1 → X := fun t => e₀.symm ((t : ℝ) • v)
  have hγ : ContMDiff (𝓡∂ 1) (𝓡∂ 4) ∞ γ := he₀'.comp
    ((show ContDiff ℝ ∞ fun s : ℝ => s • v by fun_prop).contMDiff.comp contMDiff_subtypeVal_Icc)
  have hs₀ (y) : e₀.symm y ∈ e₀.source := e₀.map_target (ht₀ ▸ mem_univ y)
  have hγe (t : Icc (0 : ℝ) 1) : e₀ (γ t) = (t : ℝ) • v + 0 := by
    rw [add_zero]
    exact e₀.right_inv (ht₀ ▸ mem_univ _)
  obtain ⟨φ, hA, hPA, hφ⟩ := Checks.SpinCFour.exists_isEmbeddedOneManifold_preimage hγ
    (fun s t h => Subtype.ext (smul_left_injective ℝ hv0
      (add_right_cancel ((hγe s).symm.trans ((congrArg e₀ h).trans (hγe t))))))
    (fun t => Checks.SpinCFour.mfderiv_ne_zero_of_segment ((he₀.contMDiffAt
      (e₀.open_source.mem_nhds (hs₀ _))).mdifferentiableAt (by simp)) hγ hv0 hγe) hO hOc hOi
        (fun t _ => hO₀ (hs₀ _)) P hPO
  let e := φ.toHomeomorph.transOpenPartialHomeomorph e₀
  have hAS : φ ⁻¹' range γ = e.symm '' S := by
    ext x
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨_, ⟨t, t.2, rfl⟩, (congrArg φ.symm ht).trans (φ.symm_apply_apply x)⟩
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      exact ⟨⟨s, hs⟩, (φ.apply_symm_apply _).symm⟩
  rw [hAS] at hA hPA
  have he' : ContMDiff (𝓡 4) (𝓡∂ 4) ∞ e.symm := φ.symm.contMDiff.comp he₀'
  have heO : e.source ⊆ O := fun x hx => by
    by_contra h
    exact h (hφ x h ▸ hO₀ hx)
  have hO' (T) : e.symm '' T ⊆ O := by
    rintro _ ⟨y, -, rfl⟩
    exact heO (e.map_target (ht₀ ▸ mem_univ y))
  have hB (r : ℝ) := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 4)) r).image he'.continuous
  -- a map without zeros which is the same outside the ball
  have hS : e.symm '' S ⊆ e.symm '' ball 0 2 := by
    refine image_mono ?_
    rintro _ ⟨s, hs, rfl⟩
    rw [mem_ball_zero_iff, norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_nonneg hs.1]
    linarith [hs.2]
  have := TietzeExtension.of_tvs ℝ (E := ℍ[ℝ])
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq (s := (e.symm '' ball 0 2)ᶜ)
    (e.symm.isOpen_image_of_subset_source isOpen_ball ((subset_univ _).trans ht₀.ge)).isClosed_compl
    ⟨_, (hw.mono (compl_subset_compl.2 (hPA.trans hS))).domRestrict⟩
  replace hg : ∀ x ∉ e.symm '' ball 0 2, g x = w x := fun x hx => DFunLike.congr_fun hg ⟨x, hx⟩
  obtain ⟨w', hw', hw0', hwg⟩ := exists_forall_ne_zero_of_ball oX (e := e) ht₀
    (he₀.comp φ.contMDiff.contMDiffOn fun x hx => hx) he' (fun x hx => hOi x (heO hx)) g.continuous
    (hK.union (hB 2)) (fun x hx => hOi x (hx.elim (fun h => hKO h) fun h => hO' _ h))
    (fun x hx => (hg x fun h => hx (.inr (image_mono ball_subset_closedBall h))).trans
      (h1 x fun h => hx (.inl h))) two_pos fun x hx => by
        by_contra h
        exact h0 x (fun hP => h (hS (hPA hP))) ((hg x h).symm.trans hx)
  obtain ⟨ρ, hρ, h⟩ := exists_push_chart hv (S := S) rfl (e := e) ht₀
  have key {u : X → ℍ[ℝ]} (hu : ContinuousOn u (e.symm '' S)ᶜ) (hu0 : ∀ x ∉ e.symm '' S, u x ≠ 0)
      (huw : ∀ x ∉ e.symm '' ball 0 2, u x = w x) :
      JoinedOff O (e.symm '' S) u fun x => w (ρ 1 x) :=
    ⟨_, fun p => u (ρ p.1 p.2), hB 4, hO' _, hu.comp (hρ.mono (prod_mono_left (subset_univ _)))
      fun _ hp => (h _ hp.2).2.2.1 _ hp.1, fun x hx => ⟨congrArg u (h x hx).1,
        huw _ (h x hx).2.1, fun t ht => ⟨hu0 _ ((h x hx).2.2.1 t ht), fun hxK =>
          congrArg u ((h x hx).2.2.2 hxK t)⟩⟩⟩
  exact ⟨_, hO' S, hA, hPA, w', hw', hw0', (key (hw.mono (compl_subset_compl.2 hPA))
    (fun x hx hP => h0 x (fun h => hx (hPA h)) hP) fun _ _ => rfl).trans
      (key hw'.continuousOn (fun x _ => hw0' x) fun x hx => (hwg x hx).trans (hg x hx)).symm⟩

end FloerAnalysis
