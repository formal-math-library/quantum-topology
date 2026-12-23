/-
Soft tubes made straight at the ends of the arcs.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.Presentation.Straightened
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.Regularise.EndCoordinates
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.Regularise.EndGerm
import Canon.Lemmas.Tangle.FramedIsotopy

/-!
# Straight ends

One end at a time the tubes of the arcs are moved by a homeomorphism of the cube fixed outside the
interior so that they run straight into the cube with a common speed; the tangle follows by an
isotopy with fixed ends.

## Main results

* `FiniteTypeFoundations.RelativeKirby.IsSoftTubes.exists_straight_ends`
-/

open Set Filter Topology Metric Function Real
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations.RelativeKirby

variable {g f k : ℕ}

/-- The region of a reading of half widths `d`, `r`. -/
private def slab (d r : ℝ) : Set (ℝ × ℂ) := Ioo (-d) d ×ˢ ball (0 : ℂ) r

private theorem isOpen_slab (d r : ℝ) : IsOpen (slab d r) := isOpen_Ioo.prod isOpen_ball

private theorem axis_mem_slab {d r t : ℝ} (hr : 0 < r) (ht : |t| < d) :
    ((t, 0) : ℝ × ℂ) ∈ slab d r :=
  ⟨abs_lt.1 ht, mem_ball_self hr⟩

private theorem slab_mono {d d' r : ℝ} (h : d ≤ d') : slab d r ⊆ slab d' r :=
  prod_mono (Ioo_subset_Ioo (neg_le_neg h) h) subset_rfl

/-- The data that straighten the reading `φ` of a tube on the slab of half width `e`. -/
private structure EndMove (φ : ℝ × ℂ → ℝ × ℂ) (e : ℝ) (c : ℝ) (C : Set (ℝ × ℂ))
    (F : ℝ → ℝ × ℂ → ℝ × ℂ) : Prop where
  compact : IsCompact C
  subset : C ⊆ slab e e
  smooth : ContDiffOn ℝ ∞ (uncurry F) (univ ×ˢ slab e e)
  outside : ∀ s, ∀ p ∈ slab e e, p ∉ C → F s p = φ p
  zero : ∀ p ∈ slab e e, F 0 p = φ p
  disc : ∀ s w, ((0, w) : ℝ × ℂ) ∈ slab e e → F s (0, w) = (0, w)
  straight : ∃ δ > 0, ∀ t w, |t| < δ → ‖w‖ < δ →
    ((t, w) : ℝ × ℂ) ∈ slab e e ∧ F 1 (t, w) = (c * t, w)
  shift : ∀ s, ∃ H : ℝ × ℂ ≃ₜ ℝ × ℂ, (∀ x ∉ φ '' (C ∩ {p | 0 ≤ p.1}), H x = x) ∧
    (∀ x, x.1 ≤ 0 → H x = x) ∧ ∀ p ∈ slab e e, 0 ≤ p.1 → H (φ p) = F s p
  independent : ∀ s, ∀ p ∈ slab e e, p.2 = 0 → 0 ≤ p.1 →
    LinearIndependent ℝ ![fderiv ℝ (F s) p (1, 0), fderiv ℝ (F s) p (0, 1)]

/-- The data depend on the reading on the slab only. -/
private theorem EndMove.congr {φ φ' : ℝ × ℂ → ℝ × ℂ} {e c : ℝ} {C : Set (ℝ × ℂ)}
    {F : ℝ → ℝ × ℂ → ℝ × ℂ} (h : EndMove φ e c C F) (he : EqOn φ' φ (slab e e)) :
    EndMove φ' e c C F := by
  have hi : φ' '' (C ∩ {p | 0 ≤ p.1}) = φ '' (C ∩ {p | 0 ≤ p.1}) :=
    image_congr fun p hp => he (h.subset hp.1)
  exact
    { compact := h.compact
      subset := h.subset
      smooth := h.smooth
      outside := fun s p hp hC => (h.outside s p hp hC).trans (he hp).symm
      zero := fun p hp => (h.zero p hp).trans (he hp).symm
      disc := h.disc
      straight := h.straight
      shift := fun s => by
        obtain ⟨H, h1, h2, h3⟩ := h.shift s
        exact ⟨H, by rwa [hi], h2, fun p hp hp0 => by rw [he hp, h3 p hp hp0]⟩
      independent := h.independent }

namespace IsSoftTubes

variable {S : FramedTangleB (g + f) k} {B : BottomTopTangle g f}
  {K : ArcIndex g f → ℝ × ℂ → Space} {J : Fin k → ℝ × ℂ → Space}

/-- Read at an end, the tube of an arc can be straightened with every small speed. -/
private theorem exists_endMove (h : IsSoftTubes S B K J) (a : ArcIndex g f) (b : Bool) :
    ∃ e c₁ : ℝ, 0 < e ∧ 4 * e ≤ 1 / 2 ∧ 0 < c₁ ∧
      ContDiffOn ℝ ∞ (endRead a b (K a)) (slab (4 * e) e) ∧
      ∀ c ∈ Ioo 0 c₁, ∃ C F, EndMove (endRead a b (K a)) e c C F := by
  have hpz : endParam b ((0, 0) : ℝ × ℂ) = ((if b then 1 else 0 : ℝ), 0) := by
    cases b <;> simp [endParam]
  have hev : ∀ᶠ p in 𝓝 (0 : ℝ × ℂ), ContDiffAt ℝ ∞ (endRead a b (K a)) p := by
    have h1 := (h.arc_core a (if b then 1 else 0) (by cases b <;> simp)).1
    rw [← hpz] at h1
    filter_upwards [(contDiff_endParam b).continuous.continuousAt.eventually h1] with p hp
    exact contDiffAt_endRead hp
  obtain ⟨ε, hε, hεs⟩ := Metric.eventually_nhds_iff_ball.1 hev
  let e : ℝ := min ε (1 / 2) / 4
  have he : 0 < e := div_pos (lt_min hε (by norm_num)) (by norm_num)
  have he1 : 4 * e ≤ 1 / 2 := by
    show 4 * (min ε (1 / 2) / 4) ≤ 1 / 2
    linarith [min_le_right ε (1 / 2)]
  have hball : slab (4 * e) e ⊆ ball (0 : ℝ × ℂ) ε := fun p hp => by
    have hw := mem_ball_zero_iff.1 hp.2
    have h4 : 4 * e ≤ ε := by
      show 4 * (min ε (1 / 2) / 4) ≤ ε
      linarith [min_le_left ε (1 / 2)]
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
    exact ⟨(abs_lt.2 hp.1).trans_le h4, by linarith⟩
  have hsm : ContDiffOn ℝ ∞ (endRead a b (K a)) (slab (4 * e) e) := fun p hp =>
    (hεs p (hball hp)).contDiffWithinAt
  have hle : slab e e ⊆ slab (4 * e) e := slab_mono (by linarith)
  have hw2 : ∀ {p : ℝ × ℂ}, p ∈ slab e e → ‖p.2‖ ≤ 2 := fun hp => by
    linarith [mem_ball_zero_iff.1 hp.2]
  have hpar : ∀ {p : ℝ × ℂ}, p ∈ slab e e → 0 ≤ p.1 → (endParam b p).1 ∈ Icc (0 : ℝ) 1 :=
    fun hp hp0 => endParam_mem_Icc _ ⟨hp0, by linarith [hp.1.2]⟩
  have hgerm : IsEndGerm (endRead a b (K a)) (slab e e) := by
    refine ⟨isOpen_slab e e, ⟨⟨neg_lt_zero.2 he, he⟩, mem_ball_self he⟩, hsm.mono hle,
      fun w hw => ?_, fun p hp hp0 => ?_, fun p hp q hq hpq => ?_, fun p hp hp2 hp0 => ?_⟩
    · have h1 : K a (endParam b ((0, w) : ℝ × ℂ)) = flatEnd a b w := by
        cases b
        · simpa [endParam] using (h.arc_ends a w (hw2 hw)).1.trans
            (flatEnd_eq a false (le_trans (hw2 hw) (by norm_num))).symm
        · simpa [endParam] using (h.arc_ends a w (hw2 hw)).2.trans
            (flatEnd_eq a true (le_trans (hw2 hw) (by norm_num))).symm
      rw [endRead, h1, Homeomorph.symm_apply_eq, endChart_zero]
    · refine height_pos_of_mem_openCube (a := a) (b := b) ?_
      rw [endRead, Homeomorph.apply_symm_apply]
      obtain ⟨t, w⟩ := p
      refine h.arc_interior a _ ?_ _ (hw2 hp)
      cases b
      · exact ⟨hp0, show t < 1 by linarith [hp.1.2]⟩
      · exact ⟨show (0 : ℝ) < 1 - t by linarith [hp.1.2], sub_lt_self _ hp0⟩
    · have h1 := h.arc_injOn (x₁ := (a, endParam b p)) (x₂ := (a, endParam b q))
        ⟨hpar hp.1 hp.2, (hw2 hp.1 :)⟩ ⟨hpar hq.1 hq.2, (hw2 hq.1 :)⟩ ((endChart a b).symm.injective hpq)
      simpa [endParam_endParam] using congrArg (fun x : ArcIndex g f × ℝ × ℂ => endParam b x.2) h1
    · obtain ⟨t, w⟩ := p
      obtain rfl : w = 0 := hp2
      have hs := hεs _ (hball (hle hp))
      have hd : ∀ v, fderiv ℝ (K a) (endParam b (t, 0)) v =
          endLinear a b (fderiv ℝ (endRead a b (K a)) (t, 0) (endParamLinear b v)) := fun v => by
        conv_lhs => rw [← endWrite_endRead a b (K a)]
        rw [fderiv_endWrite (by rw [endParam_endParam]; exact hs.differentiableAt (by simp)),
          endParam_endParam]
      refine LinearIndependent.pair_iff.2 fun x y exy => ?_
      have hi := LinearIndependent.pair_iff.1 (h.arc_independent a (hpar hp hp0))
        (if b then -x else x) y (by
          rw [show (((endParam b (t, 0)).1, 0) : ℝ × ℂ) = endParam b (t, 0) from rfl, hd, hd]
          simp only [← map_smul, ← map_add]
          refine (map_eq_zero_iff _ (endLinear a b).injective).2 ?_
          rw [← exy]
          simp only [← map_smul, ← map_add]
          congr 1
          cases b <;> simp [endParamLinear_apply])
      cases b <;> simpa using hi
  obtain ⟨c₁, hc₁, hmove⟩ := hgerm.exists_straightening
  refine ⟨e, c₁, he, he1, hc₁, hsm, fun c hc => ?_⟩
  obtain ⟨C, F, δ, ρ, hδ, hρ, hC, hCU, hFs, hFout, hF0, hFd, hFst, hFH, hFi⟩ := hmove c hc
  exact ⟨C, F, hC, hCU, hFs, hFout, hF0, hFd, ⟨min δ ρ, lt_min hδ hρ, fun t w ht hw =>
    hFst t w (ht.trans_le (min_le_left _ _)) (hw.trans_le (min_le_right _ _))⟩, hFH, hFi⟩

/-- **One end.**  The tube is replaced by its straightened reading and the tangle follows. -/
private theorem exists_endStep (h : IsSoftTubes S B K J) (a : ArcIndex g f) (b : Bool) {e c : ℝ}
    (he : 0 < e) (he4 : 4 * e ≤ 1 / 2)
    (hsm : ContDiffOn ℝ ∞ (endRead a b (K a)) (slab (4 * e) e)) {C : Set (ℝ × ℂ)}
    {F : ℝ → ℝ × ℂ → ℝ × ℂ} (hm : EndMove (endRead a b (K a)) e c C F) :
    ∃ (S' : FramedTangleB (g + f) k) (K' : ArcIndex g f → ℝ × ℂ → Space),
      S.FixedEndIsotopic S' ∧ IsSoftTubes S' B K' J ∧
      (∃ δ > 0, ∀ t w, |t| < δ → ‖w‖ < δ → endRead a b (K' a) (t, w) = (c * t, w)) ∧
      ∀ x : ArcIndex g f × Bool, x ≠ (a, b) → ∀ p : ℝ × ℂ, |p.1| < 1 / 2 →
        endRead x.1 x.2 (K' x.1) p = endRead x.1 x.2 (K x.1) p := by
  classical
  set φ := endRead a b (K a) with hφ
  let G : ℝ → ℝ × ℂ → ℝ × ℂ := fun s p => if p ∈ slab e e then F s p else φ p
  let Kf : ℝ → ℝ × ℂ → Space := fun s => endWrite a b (G s)
  let K' : ℝ → ArcIndex g f → ℝ × ℂ → Space := fun s x => if x = a then Kf s else K x
  let E : (ℝ × ℝ × ℝ) ≃L[ℝ] Space := (LinearEquiv.ofBijective (boxLinear S.toTangleB).toLinearMap
    ⟨boxLinear_injective _, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (boxLinear S.toTangleB).toLinearMap)
      (by simp)).1 (boxLinear_injective _)⟩).toContinuousLinearEquiv
  have hE : ∀ v, E v = boxToCubeLinear S.toTangleB v := fun v => rfl
  have hle : slab e e ⊆ slab (4 * e) e := slab_mono (by linarith)
  have hw2 : ∀ {p : ℝ × ℂ}, p ∈ slab e e → ‖p.2‖ ≤ 2 := fun hp => by
    linarith [mem_ball_zero_iff.1 hp.2]
  have hGout : ∀ s, ∀ p ∉ C, G s p = φ p := fun s p hp => by
    by_cases hp' : p ∈ slab e e
    · simp [G, if_pos hp', hm.outside s p hp' hp]
    · simp [G, hp']
  have hGeq : ∀ s, ∀ p ∈ slab e e, G s =ᶠ[𝓝 p] F s := fun s p hp => by
    filter_upwards [(isOpen_slab e e).mem_nhds hp] with q hq
    simp [G, hq]
  have hGeq' : ∀ s, ∀ p ∉ C, G s =ᶠ[𝓝 p] φ := fun s p hp => by
    filter_upwards [hm.compact.isClosed.isOpen_compl.mem_nhds hp] with q hq
    exact hGout s q hq
  have hG0 : G 0 = φ := funext fun p => by
    by_cases hp : p ∈ slab e e
    · simp [G, if_pos hp, hm.zero p hp]
    · simp [G, hp]
  have hGs : ∀ s p, ContDiffAt ℝ ∞ φ p → ContDiffAt ℝ ∞ (uncurry G) (s, p) := fun s p hp => by
    by_cases hp' : p ∈ slab e e
    · refine (hm.smooth.contDiffAt ((isOpen_univ.prod (isOpen_slab e e)).mem_nhds
        (show (s, p) ∈ univ ×ˢ slab e e from ⟨trivial, hp'⟩))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_univ.prod (isOpen_slab e e)).mem_nhds
        (show (s, p) ∈ univ ×ˢ slab e e from ⟨trivial, hp'⟩)] with q hq
      show G q.1 q.2 = F q.1 q.2
      simp [G, hq.2]
    · refine (hp.comp (s, p) contDiffAt_snd).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_univ.prod hm.compact.isClosed.isOpen_compl).mem_nhds
        (show (s, p) ∈ univ ×ˢ Cᶜ from ⟨trivial, fun hC => hp' (hm.subset hC)⟩)] with q hq
      exact hGout q.1 q.2 hq.2
  -- the homeomorphism of the cube
  have hH : ∀ s, ∃ H : Space ≃ₜ Space, (∀ x ∉ openCube, H x = x) ∧
      (∀ x : ArcIndex g f, ∀ t ∈ Icc (0 : ℝ) 1, ∀ w : ℂ, ‖w‖ ≤ 2 →
        H (K x (t, w)) = K' s x (t, w)) ∧ ∀ j t w, ‖w‖ ≤ 2 → H (J j (t, w)) = J j (t, w) := by
    intro s
    obtain ⟨H, hfix, hneg, hmove⟩ := hm.shift s
    let H' : Space ≃ₜ Space := (endChart a b).symm.trans (H.trans (endChart a b))
    have hfix' : ∀ y, (∀ q ∈ C, 0 ≤ q.1 → y ≠ K a (endParam b q)) → H' y = y := fun y hy => by
      show endChart a b (H ((endChart a b).symm y)) = y
      rw [hfix _ ?_, Homeomorph.apply_symm_apply]
      rintro ⟨q, ⟨hqC, hq0⟩, hqe⟩
      refine hy q hqC hq0 ?_
      have := congrArg (endChart a b) hqe
      rwa [hφ, endRead, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply, eq_comm] at this
    have hpar : ∀ {q : ℝ × ℂ}, q ∈ C → 0 ≤ q.1 → (endParam b q).1 ∈ Icc (0 : ℝ) 1 := fun hq hq0 =>
      endParam_mem_Icc _ ⟨hq0, by linarith [(hm.subset hq).1.2]⟩
    refine ⟨H', fun y hy => ?_, fun x t ht w hw => ?_, fun j t w hw => hfix' _ fun q hq hq0 =>
      (h.disjoint a j _ _ t w (hpar hq hq0) (hw2 (hm.subset hq)) hw).symm⟩
    · by_cases hy0 : ((endChart a b).symm y).1 ≤ 0
      · show endChart a b (H ((endChart a b).symm y)) = y
        rw [hneg _ hy0, Homeomorph.apply_symm_apply]
      refine hfix' y fun q hq hq0 hye => ?_
      obtain ⟨t, w⟩ := q
      rcases eq_or_lt_of_le (show 0 ≤ t from hq0) with rfl | ht
      · refine hy0 ?_
        rw [hye, show (endChart a b).symm (K a (endParam b (0, w))) = φ (0, w) from rfl,
          ← hm.zero _ (hm.subset hq), hm.disc 0 w (hm.subset hq)]
      · refine hy (hye ▸ h.arc_interior a _ ?_ _ (hw2 (hm.subset hq)))
        have h1 : t < 1 := by linarith [(hm.subset hq).1.2]
        cases b
        · exact ⟨ht, h1⟩
        · exact ⟨show 0 < 1 - t by linarith, sub_lt_self _ ht⟩
    · by_cases hx : x = a
      · subst hx
        have e1 : endParam b (endParam b (t, w)) = (t, w) := endParam_endParam b _
        by_cases hp : endParam b (t, w) ∈ slab e e
        · show endChart x b (H ((endChart x b).symm (K x (t, w)))) = _
          rw [show (endChart x b).symm (K x (t, w)) = φ (endParam b (t, w)) by
              rw [hφ, endRead, e1], hmove _ hp (endParam_mem_Icc w ht).1]
          simp [K', Kf, endWrite, G, hp]
        · rw [hfix' _ fun q hq hq0 hqe => hp ?_]
          · simp [K', Kf, endWrite, G, hp, hφ, endRead, e1]
          have h1 := h.arc_injOn (x₁ := (x, (t, w))) (x₂ := (x, endParam b q)) ⟨ht, hw⟩
            ⟨hpar hq hq0, (hw2 (hm.subset hq) :)⟩ hqe
          rw [show ((t, w) : ℝ × ℂ) = endParam b q from congrArg Prod.snd h1, endParam_endParam]
          exact hm.subset hq
      · rw [hfix' _ fun q hq hq0 hqe => hx (congrArg Prod.fst (h.arc_injOn (x₁ := (x, (t, w)))
          (x₂ := (a, endParam b q)) ⟨ht, hw⟩ ⟨hpar hq hq0, (hw2 (hm.subset hq) :)⟩ hqe))]
        simp [K', hx]
  choose H hHfix hHK hHJ using hH
  -- the parameter of the end along the core
  let τ : ℝ → ℝ := fun t => (endParam b (t, 0)).1
  have hτ : ∀ t, endParam b (t, 0) = (τ t, 0) := fun t => rfl
  have hτs : ContDiff ℝ ∞ τ :=
    ((contDiff_endParam b).comp (contDiff_id.prodMk contDiff_const)).fst
  have hKsm : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ᶠ p in 𝓝 ((t, 0) : ℝ × ℂ), ContDiffAt ℝ ∞ (Kf s) p := fun s t ht => by
    filter_upwards [(h.arc_core a t ht).1] with p hp
    refine contDiffAt_endWrite ?_
    have hφp : ContDiffAt ℝ ∞ φ (endParam b p) :=
      contDiffAt_endRead (by rwa [endParam_endParam])
    exact (hGs s _ hφp).comp (endParam b p) (contDiffAt_const.prodMk contDiffAt_id)
  -- the curves and the framings
  let Δ : ℝ → ℝ → ℝ × ℝ × ℝ := fun s t =>
    E.symm (endLinear a b (G s (τ t, 0) - φ (τ t, 0)))
  let i₀ : Fin (g + f) := finSumFinEquiv a
  let A : ℝ → Fin (g + f) → ℝ → ℝ × ℝ × ℝ := fun s i t =>
    S.arc i t + if i = i₀ then Δ s t else 0
  obtain ⟨χ, hχs, -, -, hχ01, hχ1, hχ0⟩ := exists_weight (d := 2 * e) (by linarith)
  let D : ℝ → ℝ → ℝ × ℝ × ℝ := fun s t =>
    E.symm (endLinear a b (fderiv ℝ (G s) (τ t, 0) (0, 1)))
  let V : ℝ → Fin (g + f) → ℝ → ℝ × ℝ × ℝ := fun s i t =>
    S.arcFrame i t + if i = i₀ then χ (τ t) • ((12 : ℝ) • D s t - S.arcFrame i t) else 0
  have hΔs : ContDiff ℝ ∞ fun q : ℝ × ℝ => Δ q.1 q.2 := by
    refine E.symm.contDiff.comp ((endLinear a b).contDiff.comp (contDiff_iff_contDiffAt.2 ?_))
    rintro ⟨s, t⟩
    by_cases hp : ((τ t, 0) : ℝ × ℂ) ∈ slab e e
    · have hd : ContDiffAt ℝ ∞ φ (τ t, 0) :=
        hsm.contDiffAt ((isOpen_slab _ _).mem_nhds (hle hp))
      have hin : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((τ q.2, 0) : ℝ × ℂ) :=
        (hτs.comp contDiff_snd).prodMk contDiff_const
      exact ((hGs s _ hd).comp (s, t) (f := fun q : ℝ × ℝ => (q.1, ((τ q.2, 0) : ℝ × ℂ)))
        (contDiffAt_fst.prodMk hin.contDiffAt)).sub
        (ContDiffAt.comp (g := φ) (f := fun q : ℝ × ℝ => ((τ q.2, 0) : ℝ × ℂ)) (s, t) hd
          hin.contDiffAt)
    · refine (contDiffAt_const (c := (0 : ℝ × ℂ))).congr_of_eventuallyEq ?_
      have hopen : IsOpen {q : ℝ × ℝ | ((τ q.2, 0) : ℝ × ℂ) ∉ C} :=
        hm.compact.isClosed.isOpen_compl.preimage
          ((hτs.continuous.comp continuous_snd).prodMk continuous_const)
      filter_upwards [hopen.mem_nhds (show ((τ t, 0) : ℝ × ℂ) ∉ C from
        fun hC => hp (hm.subset hC))] with q hq
      rw [hGout _ _ hq, sub_self]
  have hDs : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      χ (τ q.2) • ((12 : ℝ) • D q.1 q.2 - S.arcFrame i₀ q.2) := by
    refine contDiff_iff_contDiffAt.2 ?_
    rintro ⟨s, t⟩
    by_cases hp : |τ t| < 4 * e
    · have hW : IsOpen ((univ : Set ℝ) ×ˢ slab (4 * e) e) := isOpen_univ.prod (isOpen_slab _ _)
      have hGW : ContDiffOn ℝ ∞ (uncurry G) (univ ×ˢ slab (4 * e) e) := fun q hq =>
        (hGs q.1 q.2 (hsm.contDiffAt ((isOpen_slab _ _).mem_nhds hq.2))).contDiffWithinAt
      have hd := (hGW.fderiv_of_isOpen hW (m := ∞) le_rfl).clm_apply
        (contDiffOn_const (c := ((0, (0, 1)) : ℝ × ℝ × ℂ)))
      have hin : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((q.1, (τ q.2, 0)) : ℝ × ℝ × ℂ) :=
        contDiff_fst.prodMk ((hτs.comp contDiff_snd).prodMk contDiff_const)
      have hmem : ((s, (τ t, 0)) : ℝ × ℝ × ℂ) ∈ univ ×ˢ slab (4 * e) e :=
        ⟨trivial, axis_mem_slab he hp⟩
      refine ((hχs.comp (hτs.comp contDiff_snd)).contDiffAt).smul ((ContDiffAt.const_smul (12 : ℝ)
        ?_).sub ((S.arcFrame_contDiff i₀).comp contDiff_snd).contDiffAt)
      refine E.symm.contDiff.contDiffAt.comp (s, t) ((endLinear a b).contDiff.contDiffAt.comp
        (s, t) (((hd.contDiffAt (hW.mem_nhds hmem)).comp (s, t) hin.contDiffAt).congr_of_eventuallyEq
        ?_))
      filter_upwards [(hW.preimage hin.continuous).mem_nhds (show (s, t) ∈ _ from hmem)] with q hq
      have h1 : HasFDerivAt (fun p : ℝ × ℂ => ((q.1, p) : ℝ × ℝ × ℂ))
          (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℂ)) (τ q.2, 0) := hasFDerivAt_prodMk_right _ _
      have h2 : HasFDerivAt (G q.1) ((fderiv ℝ (uncurry G) (q.1, (τ q.2, 0))).comp
          (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℂ))) (τ q.2, 0) :=
        (((hGW.differentiableOn (by simp)).differentiableAt (hW.mem_nhds hq)).hasFDerivAt).comp
          ((τ q.2, 0) : ℝ × ℂ) h1
      rw [h2.fderiv]
      rfl
    · refine (contDiffAt_const (c := (0 : ℝ × ℝ × ℝ))).congr_of_eventuallyEq ?_
      have hopen : IsOpen {q : ℝ × ℝ | 2 * e < |τ q.2|} :=
        isOpen_lt continuous_const (hτs.continuous.comp continuous_snd).abs
      filter_upwards [hopen.mem_nhds (show 2 * e < |τ t| by linarith [not_lt.1 hp])] with q hq
      rw [hχ0 _ (le_of_lt hq), zero_smul]
  -- along the arc
  have hcore : ∀ s x, ∀ t ∈ Icc (0 : ℝ) 1,
      boxToCube S.toTangleB (A s (finSumFinEquiv x) t) = K' s x (t, 0) := fun s x t ht => by
    by_cases hx : x = a
    · subst hx
      simp only [A, i₀, ↓reduceIte, K', Δ, Kf]
      rw [boxToCube_eq, map_add, boxLinear_apply, boxLinear_apply, ← hE (E.symm _),
        E.apply_symm_apply]
      have h1 : boxToCubeLinear S.toTangleB (S.arc (finSumFinEquiv x) t) + !₂[-1, 0, -1] =
          endWrite x b φ (t, 0) := by
        rw [← boxLinear_apply, ← boxToCube_eq, hφ, endWrite_endRead]
        exact ((h.arc_core x t ht).2.1).symm
      rw [add_right_comm, h1, endWrite, endWrite, hτ, map_sub]
      show endLinear x b (φ (τ t, 0)) + flatEnd x b 0 + _ =
        endLinear x b (G s (τ t, 0)) + flatEnd x b 0
      abel
    · simp only [A, i₀, if_neg ((finSumFinEquiv).injective.ne hx), add_zero, K', if_neg hx]
      exact ((h.arc_core x t ht).2.1).symm
  have hAs : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => A q.1 i q.2 := fun i => by
    by_cases hi : i = i₀
    · simp only [A, if_pos hi]
      exact ((S.arc_contDiff i).comp contDiff_snd).add hΔs
    · simp only [A, if_neg hi, add_zero]
      exact (S.arc_contDiff i).comp contDiff_snd
  have hA1 : ∀ s i, ContDiff ℝ ∞ (A s i) := fun s i =>
    (hAs i).comp (contDiff_const.prodMk contDiff_id)
  have hAx : ∀ s i t, i ≠ i₀ → A s i t = S.arc i t := fun s i t hi => by simp [A, hi]
  have hvel : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, fderiv ℝ (Kf s) (t, 0) (1, 0) =
      boxToCubeLinear S.toTangleB (deriv (A s i₀) t) := fun s t ht =>
    fderiv_core ht ((hA1 s i₀).differentiable (by simp) t)
      ((hKsm s t ht).self_of_nhds.differentiableAt (by simp)) fun r hr => by
        rw [hcore s a r hr]; simp [K']
  have hKder : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, ∀ v, fderiv ℝ (Kf s) (t, 0) v =
      endLinear a b (fderiv ℝ (G s) (τ t, 0) (endParamLinear b v)) := fun s t ht v => by
    refine fderiv_endWrite (ContDiffAt.differentiableAt (n := ∞) ?_ (by simp)) v
    have := contDiffAt_endRead (a := a) (b := b) (p := (τ t, 0))
      (K := Kf s) (by rw [← hτ, endParam_endParam]; exact (hKsm s t ht).self_of_nhds)
    rwa [endRead_endWrite, ← hτ] at this
  have hframe : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, ∃ l r : ℝ, 0 < l ∧ fderiv ℝ (Kf s) (t, 0) (0, 1) =
      l • boxToCubeLinear S.toTangleB (V s i₀ t) +
        r • boxToCubeLinear S.toTangleB (deriv (A s i₀) t) := by
    intro s t ht
    have hd : fderiv ℝ (Kf s) (t, 0) (0, 1) = boxToCubeLinear S.toTangleB (D s t) := by
      rw [hKder s t ht, endParamLinear_apply, mul_zero, ← hE, E.apply_symm_apply]
    by_cases hC : ((τ t, 0) : ℝ × ℂ) ∈ C
    · refine ⟨1 / 12, 0, by norm_num, ?_⟩
      have hm' := abs_lt.2 (hm.subset hC).1
      simp only [V, ↓reduceIte, hχ1 (τ t) (by linarith), one_smul, add_sub_cancel, zero_smul,
        add_zero]
      rw [hd, ← hE, ← hE, map_smul, smul_smul]
      norm_num
    · have he' : Kf s =ᶠ[𝓝 (t, 0)] K a := by
        have h1 := (contDiff_endParam b).continuous.continuousAt.eventually
          (show ∀ᶠ q in 𝓝 (endParam b (t, 0)), G s q = φ q from hGeq' s _ hC)
        filter_upwards [h1] with q hq
        show endChart a b (G s (endParam b q)) = K a q
        rw [hq, hφ, endRead, Homeomorph.apply_symm_apply, endParam_endParam]
      obtain ⟨l₀, r₀, hl₀, hl⟩ := h.fderiv_arc_framing a ht
      have hvel' : deriv (S.arc i₀) t = deriv (A s i₀) t := E.injective (by
        rw [hE, hE, ← hvel s t ht, he'.fderiv_eq, h.fderiv_arc a ht])
      rw [← he'.fderiv_eq, hvel', ← hE, ← hE, hd, ← hE, ← map_smul, ← map_smul, ← map_add] at hl
      have hD := E.injective hl
      have hχ := hχ01 (τ t)
      set m : ℝ := 1 - χ (τ t) + χ (τ t) * (12 * l₀) with hm0
      have hmp : 0 < m := by
        rcases hχ.2.eq_or_lt with h1 | h1
        · rw [hm0, h1]; linarith
        · rw [hm0]; nlinarith [hχ.1]
      have hV : V s i₀ t = m • S.arcFrame i₀ t + (χ (τ t) * (12 * r₀)) • deriv (A s i₀) t := by
        simp only [V, ↓reduceIte, hD, hm0]
        module
      refine ⟨l₀ / m, r₀ - l₀ / m * (χ (τ t) * (12 * r₀)), div_pos hl₀ hmp, ?_⟩
      rw [hd, ← hE, ← hE, ← hE, ← map_smul, ← map_smul, ← map_add, hV, hD, smul_add, smul_smul,
        smul_smul, div_mul_cancel₀ _ hmp.ne', sub_smul]
      congr 1
      abel
  have hind : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, deriv (A s i₀) t ≠ 0 ∧
      ∀ r : ℝ, V s i₀ t ≠ r • deriv (A s i₀) t := by
    intro s t ht
    have hi : LinearIndependent ℝ ![fderiv ℝ (Kf s) (t, 0) (1, 0),
        fderiv ℝ (Kf s) (t, 0) (0, 1)] := by
      by_cases hp : ((τ t, 0) : ℝ × ℂ) ∈ slab e e
      · have hi' := LinearIndependent.pair_iff.1
          (hm.independent s _ hp rfl (endParam_mem_Icc (b := b) 0 ht).1)
        refine LinearIndependent.pair_iff.2 fun x y exy => ?_
        rw [hKder s t ht, hKder s t ht, (hGeq s _ hp).fderiv_eq] at exy
        simp only [← map_smul, ← map_add] at exy
        rw [map_eq_zero_iff _ (endLinear a b).injective] at exy
        obtain ⟨h1, h2⟩ := hi' (if b then -x else x) y (by
          rw [← exy]
          simp only [← map_smul, ← map_add]
          congr 1
          cases b <;> simp [endParamLinear_apply])
        exact ⟨by cases b <;> simpa using h1, h2⟩
      · have he' : Kf s =ᶠ[𝓝 (t, 0)] K a := by
          have h1 := (contDiff_endParam b).continuous.continuousAt.eventually
            (show ∀ᶠ q in 𝓝 (endParam b (t, 0)), G s q = φ q from
              hGeq' s _ fun hC => hp (hm.subset hC))
          filter_upwards [h1] with q hq
          show endChart a b (G s (endParam b q)) = K a q
          rw [hq, hφ, endRead, Homeomorph.apply_symm_apply, endParam_endParam]
        rw [he'.fderiv_eq]
        exact h.arc_independent a ht
    obtain ⟨l, r, hl, hlr⟩ := hframe s t ht
    refine ⟨fun h0 => ?_, fun q hq => ?_⟩
    · refine hi.ne_zero 0 ?_
      show fderiv ℝ (Kf s) (t, 0) (1, 0) = 0
      rw [hvel s t ht, h0, ← hE, map_zero]
    · have := (LinearIndependent.pair_iff.1 hi (l * q + r) (-1) (by
        rw [hlr, hvel s t ht, hq, ← hE, ← hE, map_smul]
        module)).2
      linarith
  -- the two ends of the arc
  have hends : ∀ s t, t = 0 ∨ t = 1 → Δ s t = 0 ∧ V s i₀ t = S.arcFrame i₀ t := fun s t ht => by
    have ht' : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
    have hcase : τ t = 0 ∨ τ t = 1 := by
      rcases ht with rfl | rfl <;> cases b <;> simp [τ, endParam]
    rcases hcase with h0 | h1
    · have hmem : ((0, 0) : ℝ × ℂ) ∈ slab e e := axis_mem_slab he (by simpa using he)
      have hd0 : ∀ w, ((0, w) : ℝ × ℂ) ∈ slab e e → G s (0, w) = (0, w) := fun w hw => by
        simp [G, hw, hm.disc s w hw]
      refine ⟨?_, ?_⟩
      · simp only [Δ, h0, hd0 0 hmem, ← hm.zero _ hmem, hm.disc 0 0 hmem, sub_self, map_zero]
      · have hl : HasDerivAt (fun r : ℝ => ((0, (r : ℂ)) : ℝ × ℂ)) (0, 1) 0 :=
          (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk Complex.ofRealCLM.hasDerivAt
        have hdiff : DifferentiableAt ℝ (G s) (0, 0) :=
          (((hm.smooth.contDiffAt ((isOpen_univ.prod (isOpen_slab e e)).mem_nhds
            (show (s, ((0, 0) : ℝ × ℂ)) ∈ univ ×ˢ slab e e from ⟨trivial, hmem⟩))).comp
            ((0, 0) : ℝ × ℂ) (contDiffAt_const.prodMk contDiffAt_id)).congr_of_eventuallyEq
              (hGeq s _ hmem)).differentiableAt (by simp)
        have hdv : fderiv ℝ (G s) (0, 0) (0, 1) = (0, 1) := by
          refine (hdiff.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)).unique
            (hl.congr_of_eventuallyEq ?_)
          filter_upwards [hl.continuousAt.preimage_mem_nhds (by
            simpa using (isOpen_slab e e).mem_nhds hmem)] with r hr
          exact hd0 _ hr
        have hv : endLinear a b ((0, 1) : ℝ × ℂ) =
            boxToCubeLinear S.toTangleB ((0, -(1 / 12), 0) : ℝ × ℝ × ℝ) := by
          show !₂[_, _, _] = !₂[_, _, _]
          ext i
          fin_cases i <;> simp
        simp only [V, ↓reduceIte, one_smul, D, h0, hdv, hv,
          ← hE, E.symm_apply_apply, hχ1 0 (by simp [he.le])]
        rcases ht with rfl | rfl
        · rw [add_sub_cancel, S.arcFrame_zero]; norm_num
        · rw [add_sub_cancel, S.arcFrame_one]; norm_num
    · have hn : ((τ t, 0) : ℝ × ℂ) ∉ C := fun hC => by
        have := (hm.subset hC).1.2
        linarith
      refine ⟨by simp only [Δ, hGout s _ hn, sub_self, map_zero], ?_⟩
      simp [V, hχ0 (τ t) (by rw [h1, abs_one]; linarith)]
  have hAe : ∀ s i, A s i 0 = S.arc i 0 ∧ A s i 1 = S.arc i 1 := fun s i => by
    by_cases hi : i = i₀
    · simp [A, hi, (hends s 0 (.inl rfl)).1, (hends s 1 (.inr rfl)).1]
    · simp [A, hi]
  have hVs : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => V q.1 i q.2 := fun i => by
    by_cases hi : i = i₀
    · subst hi
      simp only [V, if_pos]
      exact ((S.arcFrame_contDiff i₀).comp contDiff_snd).add hDs
    · simp only [V, if_neg hi, add_zero]
      exact (S.arcFrame_contDiff i).comp contDiff_snd
  have hbox : ∀ q, boxToCube S.toTangleB q ∈ openCube ↔ q ∈ TangleB.openBox S.width S.height := by
    intro q
    simp [openCube, TangleB.openBox, boxToCube, h.width, h.height, abs_lt]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩
      exact ⟨h1, by linarith, h3, h4, h5, by linarith⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨⟨h1, by linarith⟩, ⟨h3, h4⟩, h5, by linarith⟩
  have hinjb : Injective (boxToCube S.toTangleB) := fun p q hpq => by
    rw [boxToCube_eq, boxToCube_eq] at hpq
    exact boxLinear_injective _ (add_right_cancel hpq)
  have hA : ∀ s i, ∀ t ∈ Icc (0 : ℝ) 1,
      boxToCube S.toTangleB (A s i t) = H s (boxToCube S.toTangleB (S.arc i t)) := by
    intro s i t ht
    obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective i
    rw [hcore s x t ht, ← hHK s x t ht 0 (by simp), (h.arc_core x t ht).2.1]
  have hJcirc : ∀ s j t, H s (boxToCube S.toTangleB (S.circle j t)) =
      boxToCube S.toTangleB (S.circle j t) := fun s j t => by
    have := hHJ s j t 0 (by simp)
    rwa [(h.circle_core j t trivial).2.1] at this
  let fam : ℝ → FramedTangleB (g + f) k := fun s =>
    { width := S.width
      height := S.height
      width_pos := S.width_pos
      height_pos := S.height_pos
      arc := A s
      circle := S.circle
      arc_contDiff := hA1 s
      circle_contDiff := S.circle_contDiff
      circle_periodic := S.circle_periodic
      arc_deriv_ne_zero := fun i t ht => by
        by_cases hi : i = i₀
        · subst hi; exact (hind s t ht).1
        · rw [show A s i = S.arc i from funext fun r => hAx s i r hi]
          exact S.arc_deriv_ne_zero i t ht
      circle_deriv_ne_zero := S.circle_deriv_ne_zero
      arc_injective := fun i i' t ht t' ht' e' => S.arc_injective i i' t ht t' ht'
        (hinjb ((H s).injective (by rw [← hA s i t ht, ← hA s i' t' ht', e'])))
      circle_injective := S.circle_injective
      arc_ne_circle := fun i j t ht t' e' => S.arc_ne_circle i j t ht t'
        (hinjb ((H s).injective (by rw [← hA s i t ht, hJcirc, e'])))
      arc_mem_openBox := fun i t ht => by
        rw [← hbox, hA s i t (Ioo_subset_Icc_self ht), homeomorph_mem_openCube (hHfix s), hbox]
        exact S.arc_mem_openBox i t ht
      circle_mem_openBox := S.circle_mem_openBox
      arc_zero_mem := fun i => by rw [(hAe s i).1]; exact S.arc_zero_mem i
      arc_one_mem := fun i => by rw [(hAe s i).2]; exact S.arc_one_mem i
      arcFrame := V s
      circleFrame := S.circleFrame
      arcFrame_not_tangent := fun i t ht => by
        by_cases hi : i = i₀
        · subst hi; exact (hind s t ht).2
        · simp only [V, if_neg hi, add_zero, show A s i = S.arc i from funext fun r => hAx s i r hi]
          exact S.arcFrame_not_tangent i t ht
      arcFrame_zero := fun i => by
        by_cases hi : i = i₀
        · subst hi; rw [(hends s 0 (.inl rfl)).2, S.arcFrame_zero]
        · simp [V, hi, S.arcFrame_zero]
      arcFrame_one := fun i => by
        by_cases hi : i = i₀
        · subst hi; rw [(hends s 1 (.inr rfl)).2, S.arcFrame_one]
        · simp [V, hi, S.arcFrame_one]
      arcFrame_contDiff := fun i => (hVs i).comp (contDiff_const.prodMk contDiff_id)
      circleFrame_not_tangent := S.circleFrame_not_tangent
      circleFrame_periodic := S.circleFrame_periodic
      circleFrame_contDiff := S.circleFrame_contDiff }
  have hK0 : Kf 0 = K a := by
    show endWrite a b (G 0) = K a
    rw [hG0, hφ, endWrite_endRead]
  have hfam0 : (fam 0).toTangleB = S.toTangleB := by
    have : A 0 = S.arc := funext fun i => funext fun t => by simp [A, Δ, hG0]
    simp only [fam, this]
  have hiso₀ : S.FixedEndIsotopic (fam 0) := by
    refine FramedTangleB.fixedEndIsotopic_of_eq_smul_add hfam0.symm (fun i t ht => ?_)
      fun j t => ⟨1, 0, one_pos, by simp [fam]⟩
    by_cases hi : i = i₀
    · subst hi
      obtain ⟨l₀, r₀, hl₀, hl₁⟩ := h.fderiv_arc_framing a ht
      obtain ⟨l, r, hl, hl₂⟩ := hframe 0 t ht
      have hA0 : A 0 i₀ = S.arc i₀ := funext fun t => by simp [A, Δ, hG0]
      rw [hK0, hl₁, hA0, ← hE, ← hE, ← hE, ← map_smul, ← map_smul, ← map_smul, ← map_smul,
        ← map_add, ← map_add] at hl₂
      refine ⟨l₀ / l, (r₀ - r) / l, div_pos hl₀ hl, ?_⟩
      have h2 := E.injective hl₂
      show V 0 i₀ t = _
      rw [div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, ← smul_add, eq_inv_smul_iff₀ hl.ne',
        sub_smul, ← add_sub_assoc, eq_sub_iff_add_eq]
      exact h2.symm
    · exact ⟨1, 0, one_pos, by simp [fam, V, hi]⟩
  have hiso₁ : (fam 0).FixedEndIsotopic (fam 1) :=
    ⟨fam, ⟨⟨fun _ => (rfl : S.width = S.width), fun _ => (rfl : S.height = S.height), hAs,
      fun j => (S.circle_contDiff j).comp contDiff_snd⟩, hVs,
      fun j => (S.circleFrame_contDiff j).comp contDiff_snd⟩,
      fun s i => ⟨(hAe s i).1.trans (hAe 0 i).1.symm, (hAe s i).2.trans (hAe 0 i).2.symm⟩,
      FramedTangleB.IsReparam.refl _, FramedTangleB.IsReparam.refl _⟩
  refine ⟨fam 1, K' 1, hiso₀.trans hiso₁, ?_, ?_, fun x hx p hp => ?_⟩
  · refine h.moved (H 1) (hHfix 1) h.width h.height (fun x p hp => (hHK 1 x p.1 hp.1 p.2
      (mem_closedBall_zero_iff.1 hp.2)).symm) (fun j p hp => (hHJ 1 j p.1 p.2
      (mem_closedBall_zero_iff.1 hp.2)).symm) (fun x t ht => ?_) h.circle_core
    by_cases hx : x = a
    · subst hx
      obtain ⟨l, r, hl, hlr⟩ := hframe 1 t ht
      refine ⟨by simpa [K'] using hKsm 1 t ht, (hcore 1 x t ht).symm, l, r, hl, ?_⟩
      simp only [K', if_pos]
      rw [(hasDerivAt_boxToCube ((hA1 1 (finSumFinEquiv x)).differentiable (by simp) t) :
        HasDerivAt (fun s => boxToCube (fam 1).toTangleB ((fam 1).arc (finSumFinEquiv x) s)) _ t).deriv]
      exact hlr
    · have hi : finSumFinEquiv x ≠ i₀ := finSumFinEquiv.injective.ne hx
      have hA' : A 1 (finSumFinEquiv x) = S.arc (finSumFinEquiv x) := funext fun r => hAx 1 _ r hi
      have hV' : V 1 (finSumFinEquiv x) = S.arcFrame (finSumFinEquiv x) := funext fun r => by
        simp only [V, if_neg hi, add_zero]
      simp only [fam, hA', hV', K', if_neg hx]
      exact h.arc_core x t ht
  · obtain ⟨δ, hδ, hst⟩ := hm.straight
    refine ⟨δ, hδ, fun t w ht hw => ?_⟩
    obtain ⟨hmem, hF⟩ := hst t w ht hw
    simp only [K', Kf, if_pos, endRead_endWrite, G, if_pos hmem, hF]
  · obtain ⟨a', b'⟩ := x
    by_cases ha : a' = a
    · subst ha
      have hb : b' = !b := Bool.eq_not.mpr fun e' => hx (by rw [e'])
      subst hb
      simp only [endRead, K', if_pos]
      congr 1
      show endChart a' b (G 1 (endParam b (endParam (!b) p))) = _
      rw [hGout 1 _ fun hC => ?_, hφ, endRead, Homeomorph.apply_symm_apply, endParam_endParam]
      have h1 := (hm.subset hC).1.2
      have h2 := (abs_lt.1 hp).2
      cases b <;> simp [endParam] at h1 <;> linarith
    · simp [K', ha]

/-- **The tubes can be made straight at the ends of the arcs**, with every small common speed, after
an isotopy of the tangle. -/
theorem exists_straight_ends (h : IsSoftTubes S B K J) :
    ∃ c₀ > 0, ∀ c ∈ Ioo 0 c₀, ∃ (S' : FramedTangleB (g + f) k)
      (K' : ArcIndex g f → ℝ × ℂ → Space) (δ : ℝ),
      S.FixedEndIsotopic S' ∧ IsSoftTubes S' B K' J ∧ 0 < δ ∧
        IsStraightNear K' c δ δ := by
  classical
  choose e c₁ he he4 hc₁ hsm hmove using fun x : ArcIndex g f × Bool => h.exists_endMove x.1 x.2
  obtain ⟨c₀, hc₀, hc₀'⟩ : ∃ c₀ > 0, ∀ x, c₀ ≤ c₁ x := by
    rcases isEmpty_or_nonempty (ArcIndex g f × Bool) with hE | hE
    · exact ⟨1, one_pos, fun x => isEmptyElim x⟩
    · exact ⟨Finset.univ.inf' Finset.univ_nonempty c₁, (Finset.lt_inf'_iff _).2 fun x _ => hc₁ x,
        fun x => Finset.inf'_le _ (Finset.mem_univ x)⟩
  refine ⟨c₀, hc₀, fun c hc => ?_⟩
  choose C F hm using fun x => hmove x c ⟨hc.1, hc.2.trans_le (hc₀' x)⟩
  have hall : ∀ s : Finset (ArcIndex g f × Bool), ∃ (S' : FramedTangleB (g + f) k)
      (K' : ArcIndex g f → ℝ × ℂ → Space),
      S.FixedEndIsotopic S' ∧ IsSoftTubes S' B K' J ∧
      (∀ x ∈ s, ∃ δ > 0, ∀ t w, |t| < δ → ‖w‖ < δ →
        endRead x.1 x.2 (K' x.1) (t, w) = (c * t, w)) ∧
      ∀ x ∉ s, ∀ p : ℝ × ℂ, |p.1| < 1 / 2 →
        endRead x.1 x.2 (K' x.1) p = endRead x.1 x.2 (K x.1) p := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨S, K, .refl _, h, by simp, fun _ _ _ _ => rfl⟩
    | insert x s hx ih =>
      obtain ⟨S₁, K₁, hmv, h₁, hdone, hrest⟩ := ih
      have heq : EqOn (endRead x.1 x.2 (K₁ x.1)) (endRead x.1 x.2 (K x.1)) (slab (4 * e x) (e x)) :=
        fun p hp => hrest x hx p ((abs_lt.2 hp.1).trans_le (he4 x))
      obtain ⟨S₂, K₂, hmv', h₂, hstr, hkeep⟩ := h₁.exists_endStep x.1 x.2 (he x) (he4 x)
        ((hsm x).congr heq) ((hm x).congr fun p hp => heq (slab_mono (by linarith [he x]) hp))
      refine ⟨S₂, K₂, hmv.trans hmv', h₂, fun y hy => ?_, fun y hy p hp => ?_⟩
      · rcases Finset.mem_insert.1 hy with rfl | hy
        · exact hstr
        · obtain ⟨δ, hδ, hd⟩ := hdone y hy
          refine ⟨min δ (1 / 2), lt_min hδ (by norm_num), fun t w ht hw => ?_⟩
          rw [hkeep y (fun e' => hx (show x ∈ s from (show y = x from e') ▸ hy)) _ (ht.trans_le (min_le_right _ _))]
          exact hd t w (ht.trans_le (min_le_left _ _)) (hw.trans_le (min_le_left _ _))
      · rw [Finset.mem_insert, not_or] at hy
        rw [hkeep y hy.1 p hp, hrest y hy.2 p hp]
  obtain ⟨S', K', hmv, h', hdone, -⟩ := hall Finset.univ
  choose d hd hst using fun x => hdone x (Finset.mem_univ x)
  obtain ⟨δ, hδ, hle⟩ : ∃ δ > 0, ∀ x, δ ≤ d x := by
    rcases isEmpty_or_nonempty (ArcIndex g f × Bool) with hE | hE
    · exact ⟨1, one_pos, fun x => isEmptyElim x⟩
    · exact ⟨Finset.univ.inf' Finset.univ_nonempty d, (Finset.lt_inf'_iff _).2 fun x _ => hd x,
        fun x => Finset.inf'_le _ (Finset.mem_univ x)⟩
  refine ⟨S', K', δ, hmv, h', hδ, fun a w t ht hw => ⟨?_, ?_⟩⟩
  · have h0 := congrArg (endChart a false) (hst (a, false) t w (ht.trans_le (hle _))
      (hw.trans_le (hle _)))
    simpa [endRead, endParam, endChart_apply] using h0
  · have h1 := congrArg (endChart a true) (hst (a, true) (-t) w (by
      rw [abs_neg]; exact ht.trans_le (hle _)) (hw.trans_le (hle _)))
    simpa [endRead, endParam, endChart_apply, ← sub_eq_add_neg] using h1

end IsSoftTubes

end FiniteTypeFoundations.RelativeKirby

end
