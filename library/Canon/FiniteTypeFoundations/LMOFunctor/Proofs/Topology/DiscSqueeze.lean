/-
Homeomorphisms of a surface fixing a disc are isotopic, rel the disc, to diffeomorphisms fixing a
larger disc.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surface.IsotopicDiffeomorph
import Mathlib.Topology.Order.IntermediateValue

/-!
# Squeezing a disc

A homeomorphism of a compact smooth surface that fixes a closed disc pointwise is moved, fixing
the disc, to a diffeomorphism that fixes a larger disc: it is conjugated by radial squeezings of
the plane of the disc and then smoothed outside.

## Main results

* `FiniteTypeFoundations.exists_diffeomorph_fixing_disc`
-/

open Set Function Metric Filter Topology
open scoped Manifold ContDiff Topology unitInterval

noncomputable section

namespace FiniteTypeFoundations

/-- The radius after squeezing by `a ∈ [1/2, 1]`: `a t` up to `3/2`, `t` from `2` on. -/
def squeezeRadius (a t : ℝ) : ℝ :=
  max (a * t) (min t (2 - (4 - 3 * a) * (2 - t)))

/-- The factor of squeezing, `squeezeRadius a t / t` continued to `0`. -/
def squeezeFactor (a t : ℝ) : ℝ :=
  max a (min 1 ((2 - (4 - 3 * a) * (2 - t)) / max t 1))

variable {a t : ℝ}

theorem squeezeFactor_mul (ha' : a ≤ 1) (ht : 0 ≤ t) :
    squeezeFactor a t * t = squeezeRadius a t := by
  rcases le_total 1 t with h | h
  · rw [squeezeFactor, squeezeRadius, max_mul_of_nonneg _ _ ht, min_mul_of_nonneg _ _ ht, one_mul,
      max_eq_left h, div_mul_cancel₀ _ (by linarith : t ≠ 0)]
  · have h1 : 2 - (4 - 3 * a) * (2 - t) ≤ a := by nlinarith
    have h2 : 2 - (4 - 3 * a) * (2 - t) ≤ a * t := by nlinarith
    rw [squeezeFactor, squeezeRadius, max_eq_right h, div_one,
      max_eq_left ((min_le_right _ _).trans h1), max_eq_left ((min_le_right _ _).trans h2)]

theorem squeezeFactor_pos (ha : 1 / 2 ≤ a) : 0 < squeezeFactor a t :=
  (by linarith : (0 : ℝ) < a).trans_le (le_max_left _ _)

theorem squeezeRadius_of_le (ha' : a ≤ 1) (ht : t ≤ 3 / 2) :
    squeezeRadius a t = a * t :=
  max_eq_left ((min_le_right _ _).trans (by nlinarith))

theorem squeezeRadius_of_ge (ha' : a ≤ 1) (ht : 2 ≤ t) : squeezeRadius a t = t := by
  rw [squeezeRadius, min_eq_left (by nlinarith)]
  exact max_eq_right (mul_le_of_le_one_left (by linarith) ha')

theorem strictMono_squeezeRadius (ha : 1 / 2 ≤ a) (ha' : a ≤ 1) :
    StrictMono (squeezeRadius a) := fun s t hst =>
  max_lt_max (mul_lt_mul_of_pos_left hst (by linarith)) (min_lt_min hst (by nlinarith))

theorem squeezeRadius_zero (ha' : a ≤ 1) : squeezeRadius a 0 = 0 := by
  rw [squeezeRadius_of_le ha' (by norm_num), mul_zero]

/-- Squeezing of the plane. -/
def radialSqueeze (a : ℝ) (z : ℂ) : ℂ :=
  squeezeFactor a ‖z‖ • z

theorem continuous_radialSqueeze : Continuous fun p : ℝ × ℂ => radialSqueeze p.1 p.2 := by
  unfold radialSqueeze squeezeFactor
  refine Continuous.smul (continuous_fst.max (continuous_const.min (Continuous.div (by fun_prop)
    (by fun_prop) fun p => ?_))) continuous_snd
  exact (lt_max_of_lt_right one_pos).ne'

theorem norm_radialSqueeze (ha : 1 / 2 ≤ a) (ha' : a ≤ 1) (z : ℂ) :
    ‖radialSqueeze a z‖ = squeezeRadius a ‖z‖ := by
  rw [radialSqueeze, norm_smul, Real.norm_of_nonneg (squeezeFactor_pos ha).le,
    squeezeFactor_mul ha' (norm_nonneg _)]

theorem radialSqueeze_of_le (ha' : a ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ 3 / 2) :
    radialSqueeze a z = a • z := by
  rcases eq_or_ne z 0 with rfl | h0
  · simp [radialSqueeze]
  · rw [radialSqueeze]
    congr 1
    have := squeezeFactor_mul ha' (norm_nonneg z)
    rw [squeezeRadius_of_le ha' hz] at this
    exact mul_right_cancel₀ (norm_ne_zero_iff.2 h0) this

theorem radialSqueeze_of_ge (ha' : a ≤ 1) {z : ℂ} (hz : 2 ≤ ‖z‖) :
    radialSqueeze a z = z := by
  have := squeezeFactor_mul ha' (norm_nonneg z)
  rw [squeezeRadius_of_ge ha' hz] at this
  rw [radialSqueeze, mul_right_cancel₀ (by linarith : ‖z‖ ≠ 0) (this.trans (one_mul _).symm), one_smul]

theorem radialSqueeze_one (z : ℂ) : radialSqueeze 1 z = z := by
  rw [radialSqueeze, squeezeFactor, max_eq_left (min_le_left _ _), one_smul]

theorem bijective_radialSqueeze (ha : 1 / 2 ≤ a) (ha' : a ≤ 1) : Bijective (radialSqueeze a) := by
  refine ⟨fun z w h => ?_, fun w => ?_⟩
  · have hn := congrArg norm h
    rw [norm_radialSqueeze ha ha', norm_radialSqueeze ha ha'] at hn
    have hzw := (strictMono_squeezeRadius ha ha').injective hn
    rw [radialSqueeze, radialSqueeze, hzw] at h
    exact smul_right_injective ℂ (squeezeFactor_pos ha).ne' h
  · obtain ⟨t, ht, htw⟩ : ‖w‖ ∈ squeezeRadius a '' Icc 0 (max 2 ‖w‖) := by
      refine intermediate_value_Icc (le_max_of_le_left zero_le_two)
        (by unfold squeezeRadius; fun_prop) ⟨?_, ?_⟩
      · rw [squeezeRadius_zero ha']; exact norm_nonneg w
      · rw [squeezeRadius_of_ge ha' (le_max_left _ _)]; exact le_max_right _ _
    have hq := squeezeFactor_pos (t := t) ha
    refine ⟨(squeezeFactor a t)⁻¹ • w, ?_⟩
    have hn : ‖(squeezeFactor a t)⁻¹ • w‖ = t := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hq.le), ← htw,
        ← squeezeFactor_mul ha' ht.1, inv_mul_cancel_left₀ hq.ne']
    rw [radialSqueeze, hn, smul_inv_smul₀ hq.ne']

variable {X : Type*} {e : ℂ → X}

open Classical in
/-- Squeezing carried to the surface by the plane of the disc. -/
def discSqueeze (e : ℂ → X) (a : ℝ) (y : X) : X :=
  if y ∈ range e then e (radialSqueeze a (invFun e y)) else y

theorem discSqueeze_apply (he : Injective e) (z : ℂ) : discSqueeze e a (e z) = e (radialSqueeze a z) := by
  rw [discSqueeze, if_pos (mem_range_self z), leftInverse_invFun he z]

theorem discSqueeze_of_notMem (he : Injective e) (ha' : a ≤ 1) {y : X}
    (hy : y ∉ e '' ball 0 2) : discSqueeze e a y = y := by
  by_cases h : y ∈ range e
  · obtain ⟨z, rfl⟩ := h
    rw [discSqueeze_apply he, radialSqueeze_of_ge ha']
    by_contra hz
    exact hy ⟨z, mem_ball_zero_iff.2 (not_le.1 hz), rfl⟩
  · rw [discSqueeze, if_neg h]

theorem bijective_discSqueeze (he : Injective e) (ha : 1 / 2 ≤ a) (ha' : a ≤ 1) :
    Bijective (discSqueeze e a) := by
  refine ⟨fun y y' h => ?_, fun y => ?_⟩
  · by_cases hy : y ∈ range e
    · obtain ⟨z, rfl⟩ := hy
      rw [discSqueeze_apply he] at h
      by_cases hy' : y' ∈ range e
      · obtain ⟨z', rfl⟩ := hy'
        rw [discSqueeze_apply he] at h
        rw [(bijective_radialSqueeze ha ha').1 (he h)]
      · rw [discSqueeze, if_neg hy'] at h
        exact absurd ⟨_, h⟩ hy'
    · rw [discSqueeze, if_neg hy] at h
      by_cases hy' : y' ∈ range e
      · obtain ⟨z', rfl⟩ := hy'
        rw [discSqueeze_apply he] at h
        exact absurd ⟨_, h.symm⟩ hy
      · rwa [discSqueeze, if_neg hy'] at h
  · by_cases hy : y ∈ range e
    · obtain ⟨z, rfl⟩ := hy
      obtain ⟨w, rfl⟩ := (bijective_radialSqueeze ha ha').2 z
      exact ⟨e w, discSqueeze_apply he w⟩
    · exact ⟨y, by rw [discSqueeze, if_neg hy]⟩

variable [TopologicalSpace X]

theorem continuousOn_discSqueeze [T2Space X] (he : IsOpenEmbedding e) :
    ContinuousOn (fun p : ℝ × X => discSqueeze e p.1 p.2) (Icc (1 / 2) 1 ×ˢ univ) := by
  have hcover : Icc (1 / 2 : ℝ) 1 ×ˢ (univ : Set X) =
      Icc (1 / 2) 1 ×ˢ (e '' closedBall 0 2) ∪ Icc (1 / 2) 1 ×ˢ (e '' ball 0 2)ᶜ := by
    rw [← prod_union]
    congr 1
    exact (eq_univ_of_forall fun y => (em (y ∈ e '' ball 0 2)).imp
      (fun h => image_mono ball_subset_closedBall h) id).symm
  rw [hcover]
  refine ContinuousOn.union_of_isClosed ?_ ?_
    (isClosed_Icc.prod ((isCompact_closedBall 0 2).image he.continuous).isClosed)
    (isClosed_Icc.prod (he.isOpenMap _ isOpen_ball).isClosed_compl)
  · have hinv : ContinuousOn (he.toOpenPartialHomeomorph.symm) (range e) := by
      simpa using he.toOpenPartialHomeomorph.symm.continuousOn
    have hc : ContinuousOn (fun p : ℝ × X => e (radialSqueeze p.1 (he.toOpenPartialHomeomorph.symm p.2)))
        (Icc (1 / 2) 1 ×ˢ (e '' closedBall 0 2)) :=
      he.continuous.comp_continuousOn (continuous_radialSqueeze.comp_continuousOn
        (continuousOn_fst.prodMk (hinv.comp continuousOn_snd fun p hp =>
          image_subset_range _ _ hp.2)))
    refine hc.congr fun p hp => ?_
    obtain ⟨z, -, hz⟩ := hp.2
    simp only [← hz]
    rw [discSqueeze_apply he.injective, he.toOpenPartialHomeomorph_left_inv]
  · exact continuousOn_snd.congr fun p hp => discSqueeze_of_notMem he.injective hp.1.2 hp.2

variable [T2Space X] [CompactSpace X]

/-- A family of bijections of a compact space, continuous in both variables, has inverses which
are continuous in both variables. -/
theorem exists_family_inverse {W : C(I × X, X)} (hW : ∀ s, Bijective fun x => W (s, x)) :
    ∃ V : C(I × X, X), ∀ s x, V (s, W (s, x)) = x ∧ W (s, V (s, x)) = x := by
  have hbij : Bijective fun p : I × X => (p.1, W p) := by
    refine ⟨fun p q h => ?_, fun p => ?_⟩
    · simp only [Prod.ext_iff] at h
      obtain ⟨h₁, h₂⟩ := h
      obtain ⟨s, x⟩ := p
      obtain ⟨s', x'⟩ := q
      obtain rfl : s = s' := h₁
      exact Prod.ext rfl ((hW s).1 h₂)
    · obtain ⟨x, hx⟩ := (hW p.1).2 p.2
      exact ⟨(p.1, x), Prod.ext rfl hx⟩
  let P : (I × X) ≃ₜ (I × X) := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij)
    (continuous_fst.prodMk W.continuous)
  refine ⟨⟨fun p => (P.symm p).2, continuous_snd.comp P.symm.continuous⟩, fun s x => ⟨?_, ?_⟩⟩
  · exact congrArg Prod.snd (P.symm_apply_apply (s, x))
  · have h := P.apply_symm_apply (s, x)
    have h1 : (P.symm (s, x)).1 = s := congrArg Prod.fst h
    calc W (s, (P.symm (s, x)).2) = W (P.symm (s, x)) := congrArg W (Prod.ext h1.symm rfl)
      _ = x := congrArg Prod.snd h

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]

/-- A homeomorphism fixing a closed disc is isotopic, rel the disc, to a diffeomorphism fixing a
larger disc. -/
theorem exists_diffeomorph_fixing_disc (he : IsOpenEmbedding e) (φ : X ≃ₜ X)
    (hφ : ∀ z ∈ closedBall (0 : ℂ) 1, φ (e z) = e z) :
    ∃ (F : X ≃ₘ⟮𝓡 2, 𝓡 2⟯ X) (W : C(I × X, X)),
      (∀ z ∈ closedBall (0 : ℂ) (9 / 8), F (e z) = e z) ∧ (∀ y, W (0, y) = φ y) ∧
      (∀ y, W (1, y) = F y) ∧ (∀ s, Bijective fun y => W (s, y)) ∧
      ∀ s, ∀ z ∈ closedBall (0 : ℂ) 1, W (s, e z) = e z := by
  -- squeeze
  let ρ : I → ℝ := fun s => 1 - (s : ℝ) / 2
  have hρ : ∀ s, 1 / 2 ≤ ρ s ∧ ρ s ≤ 1 := fun s =>
    ⟨by simp only [ρ]; linarith [s.2.2], by simp only [ρ]; linarith [s.2.1]⟩
  let Θ : C(I × X, X) := ⟨fun p => discSqueeze e (ρ p.1) p.2,
    (continuousOn_discSqueeze he).comp_continuous
      (f := fun p : I × X => (ρ p.1, p.2)) (by fun_prop) fun p => ⟨⟨(hρ p.1).1, (hρ p.1).2⟩, trivial⟩⟩
  have hΘ : ∀ s, Bijective fun y => Θ (s, y) := fun s =>
    bijective_discSqueeze he.injective (hρ s).1 (hρ s).2
  obtain ⟨Θi, hΘi⟩ := exists_family_inverse hΘ
  let H : C(I × X, X) := ⟨fun p => Θi (p.1, φ (Θ p)), by fun_prop⟩
  have hH : ∀ s, Bijective fun y => H (s, y) := fun s => by
    have hi : Bijective fun y => Θi (s, y) :=
      ⟨fun y y' h => by
        have := congrArg (fun x => Θ (s, x)) h
        simpa only [(hΘi s _).2] using this,
      fun y => ⟨Θ (s, y), (hΘi s y).1⟩⟩
    exact hi.comp (φ.bijective.comp (hΘ s))
  have hHfix : ∀ s, ∀ z : ℂ, ‖z‖ ≤ 3 / 2 → ρ s * ‖z‖ ≤ 1 → H (s, e z) = e z := fun s z hz hsz => by
    have hΘz : Θ (s, e z) = e (ρ s • z) :=
      (discSqueeze_apply he.injective z).trans (by rw [radialSqueeze_of_le (hρ s).2 hz])
    show Θi (s, φ (Θ (s, e z))) = e z
    rw [hΘz, hφ, ← hΘz, (hΘi s _).1]
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith [(hρ s).1])]
    exact hsz
  -- the squeezed homeomorphism
  let b : X ≃ₜ X := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (hH 1))
    (H.continuous.comp (Continuous.prodMk_right 1))
  have hb : ∀ z ∈ closedBall (0 : ℂ) (3 / 2), b (e z) = e z := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz
    exact hHfix 1 z hz (by simp only [ρ, Icc.coe_one]; linarith)
  -- smoothed outside the disc
  set K : Set X := e '' closedBall 0 (5 / 4)
  have hK : IsCompact K := (isCompact_closedBall 0 _).image he.continuous
  set U : Set X := (e '' closedBall 0 (9 / 8))ᶜ
  have hU : IsOpen U := ((isCompact_closedBall 0 _).image he.continuous).isClosed.isOpen_compl
  obtain ⟨T, hT, hTb, hT0, hTU, hTd⟩ := Canon.exists_motion_localDiffeomorphAt (J := 𝓡 2) b
    (K := K) (C := (e '' ball 0 (5 / 4))ᶜ) (U := U) hK.isClosed
    (fun x hx => by
      refine ((Diffeomorph.refl (𝓡 2) X ∞).isLocalDiffeomorph x).congr_of_eventuallyEq
        (eventually_of_mem ((he.isOpenMap _ isOpen_ball).mem_nhds
          (image_mono (closedBall_subset_ball (by norm_num : (5 / 4 : ℝ) < 3 / 2)) hx))
          fun y hy => ?_)
      obtain ⟨z, hz, rfl⟩ := hy
      exact hb z (ball_subset_closedBall hz))
    (he.isOpenMap _ isOpen_ball).isClosed_compl.isCompact
    (fun x hx => by
      obtain ⟨c, hc⟩ := Canon.exists_complexChart x
      let r := c.toOpenPartialHomeomorph.restr U
      refine ⟨{ toPartialEquiv := r.toPartialEquiv
                open_source := r.open_source
                open_target := r.open_target
                contMDiffOn_toFun := c.contMDiffOn.mono inter_subset_left
                contMDiffOn_invFun := c.contMDiffOn_invFun.mono inter_subset_left },
        ⟨hc, ?_⟩, fun y hy => interior_subset hy.2⟩
      rw [hU.interior_eq]
      exact fun h => hx (image_mono (closedBall_subset_ball (by norm_num)) h))
    fun x _ => Canon.exists_complexChart (b x)
  have hf : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (b ∘ T 1) := fun x => hTd x <| by
    by_cases hx : x ∈ e '' ball 0 (5 / 4)
    exacts [.inl (image_mono ball_subset_closedBall hx), .inr hx]
  let F := hf.diffeomorphOfBijective (b.bijective.comp (hTb 1))
  have hFix : ∀ s, ∀ z ∈ closedBall (0 : ℂ) (9 / 8), T s (e z) = e z := fun s z hz =>
    hTU s _ fun h => h ⟨z, hz, rfl⟩
  -- one isotopy
  let P₁ : C(X, X) := ⟨φ, φ.continuous⟩
  let W₁ : C(I × X, X) := H
  let W₂ : C(I × X, X) := ⟨fun p => b (T p.1 p.2), b.continuous.comp hT⟩
  have hglue : ∀ y, W₁ (1, y) = W₂ (0, y) := fun y => by
    show H (1, y) = b (T 0 y)
    rw [hT0]; rfl
  let h₁ : ContinuousMap.Homotopy P₁ ⟨b, b.continuous⟩ :=
    { toContinuousMap := W₁
      map_zero_left := fun y => by
        show Θi (0, φ (Θ (0, y))) = φ y
        have h0 : ∀ y, Θ (0, y) = y := fun y => by
          show discSqueeze e (ρ 0) y = y
          by_cases hy : y ∈ range e
          · obtain ⟨z, rfl⟩ := hy
            rw [discSqueeze_apply he.injective]
            simp [ρ, radialSqueeze_one]
          · rw [discSqueeze, if_neg hy]
        rw [h0]
        conv_lhs => rw [← h0 (φ y)]
        exact (hΘi 0 _).1
      map_one_left := fun y => rfl }
  let h₂ : ContinuousMap.Homotopy (⟨b, b.continuous⟩ : C(X, X)) ⟨F, F.continuous⟩ :=
    { toContinuousMap := W₂
      map_zero_left := fun y => (hglue y).symm
      map_one_left := fun y => rfl }
  have hh₁ : ∀ r : I, Bijective fun y => h₁ (r, y) := hH
  have hh₂ : ∀ r : I, Bijective fun y => h₂ (r, y) := fun r => b.bijective.comp (hTb r)
  refine ⟨F, (h₁.trans h₂).toContinuousMap, fun z hz => ?_, fun y => (h₁.trans h₂).apply_zero y,
    fun y => (h₁.trans h₂).apply_one y, fun s => ?_, fun s z hz => ?_⟩
  · show b (T 1 (e z)) = e z
    rw [hFix 1 z hz, hb z (closedBall_subset_closedBall (by norm_num) hz)]
  · show Bijective fun y => (h₁.trans h₂) (s, y)
    simp only [ContinuousMap.Homotopy.trans_apply]
    split_ifs with hs
    · exact hh₁ ⟨2 * (s : ℝ), by constructor <;> linarith [s.2.1]⟩
    · exact hh₂ ⟨2 * (s : ℝ) - 1, by constructor <;> linarith [s.2.2]⟩
  · show (h₁.trans h₂) (s, e z) = e z
    rw [mem_closedBall_zero_iff] at hz
    simp only [ContinuousMap.Homotopy.trans_apply]
    split_ifs with hs
    · exact hHfix _ z (by linarith) (mul_le_one₀ (hρ _).2 (norm_nonneg z) hz)
    · show b (T _ (e z)) = e z
      rw [hFix _ z (mem_closedBall_zero_iff.2 (by linarith)),
        hb z (mem_closedBall_zero_iff.2 (by linarith))]

end FiniteTypeFoundations
