/-
A flat family of the first side, shifted along walls over the layers of a word.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.CollarHeights
import Canon.Lemmas.InstantonFloer.Closed.HolonomyGradient

/-!
# The tower of layers

A smooth family of connections which is flat below a height is changed, layer after layer, along
the walls over the layers of a word, so that below that height it becomes critical for the times
of the word.  It changes only over the bands and above the first layer.

* `FarTopology.InstantonClosed.Casson.CollarLayers.exists_layerTower`: the families.
-/

noncomputable section

open Set Metric Filter Topology InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion

namespace FarTopology.InstantonClosed.Casson

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- Holonomies depend only on the values along the curve. -/
theorem holonomy_congr_alongCurve {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)
    {A A' : Form M} {c : ℝ → M} (h : ∀ r, alongCurve e A c r = alongCurve e A' c r) :
    holonomy e A c = holonomy e A' c := by
  have ht : IsTransport e A c = IsTransport e A' c := funext fun u => by
    simp only [IsTransport, h]
  classical
  suffices ∀ P Q : (ℝ → ℍ[ℝ]) → Prop, P = Q →
      (if h : ∃! w, ∃ u, P u ∧ u (2 * Real.pi) = w then h.choose else 1) =
        if h : ∃! w, ∃ u, Q u ∧ u (2 * Real.pi) = w then h.choose else 1 from this _ _ ht
  rintro P Q rfl
  rfl

variable {o : Manifold.Orientation (𝓡 3) M} {g N : ℕ}

namespace CollarLayers

variable (C : CollarLayers o g) {o' : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o')

/-- The strip of a band of radius `1/2` is compact. -/
theorem isCompact_innerStrip (T : SU2Rep.TwistCurve g) :
    IsCompact (innerStrip (C.band T).band) := by
  have h : innerStrip (C.band T).band =
      (C.band T).band '' (Icc 0 (2 * Real.pi) ×ˢ Icc (-(1 / 2)) (1 / 2)) := by
    refine subset_antisymm ?_ (image_mono (prod_mono (subset_univ _) subset_rfl))
    rintro _ ⟨⟨τ, u⟩, ⟨-, hu⟩, rfl⟩
    obtain ⟨τ', hτ', he⟩ := ((C.band T).periodic u).exists_mem_Ico₀ Real.two_pi_pos τ
    exact ⟨(τ', u), ⟨Ico_subset_Icc_self hτ', hu⟩, he.symm⟩
  rw [h]
  exact (isCompact_Icc.prod isCompact_Icc).image (C.band T).isLocalDiffeomorph.contMDiff.continuous

variable [T2Space M] [CompactSpace M] {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W]

/-- **One wall.**  The shift of a family, flat at the heights of `(c - 1, b)` off the layer, along
the wall over the layer at the height `c`. -/
theorem exists_layerShift (T : SU2Rep.TwistCurve g) {c b : ℝ} (hc : 1 ≤ c) (hcb : c + 1 / 2 ≤ b)
    {A : W → Form M}
    (hA : ∀ a, ContMDiff (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : W × M => A p.1 a p.2)
    (hA' : ∀ w, IsConnection (A w))
    (hflat : ∀ w, ∀ x ∈ C.heights (Ioo (c - 1) b), ∀ a, starCurvature e (A w) a x = 0)
    {s : W → ℝ} (hs : ContDiff ℝ ∞ s) :
    ∃ A' : W → Form M, (∀ w, IsConnection (A' w)) ∧
      (∀ a, ContMDiff (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : W × M => A' p.1 a p.2) ∧
      (∀ w, s w = 0 → A' w = A w) ∧
      (∀ w, ∀ x ∈ C.below (c - 1 / 2), ∀ a, A' w a x = A w a x) ∧
      (∀ w p h, p ∉ innerStrip (C.band T).band → ∀ a,
        A' w a =ᶠ[𝓝 (C.collar (p, h))] A w a) ∧
      (∀ w t, layerHolonomy e (C.layerMap e T c) (A' w) t =
        layerHolonomy e (C.layerMap e T c) (A w) t ∨ b ≤ c + C.bandSign e T * t.2 1) ∧
      (∀ w, ∀ x ∈ C.heights (Ioo (c - 1) b), x ∉ range (C.layerMap e T c) → ∀ a,
        starCurvature e (A' w) a x = 0) ∧
      ∀ w t, c + C.bandSign e T * t.2 1 ∈ Ioo (c - 1) b → ∀ a,
        starCurvature e (A' w) a (C.layerMap e T c t) =
          -((s w * layerDensity t.2 / layerJacobian e (C.layerMap e T c) t *
            layerCoeff e (C.layerMap e T c) t (layerVec 0) a) •
              imPart (layerHolonomy e (C.layerMap e T c) (A w) t)) := by
  set σ := C.bandSign e T
  have hσ : σ = 1 ∨ σ = -1 := by unfold σ bandSign; split_ifs <;> simp
  obtain ⟨F₀, hF₀, hF0, hFu, hFc, hFμ⟩ := exists_wallProfile contDiff_layerDensity
    fun y hy => layerDensity_eq_zero hy
  set F : EuclideanSpace ℝ (Fin 2) → ℝ := fun y => F₀ y - (1 - σ) / 2 * F₀ !₂[y 0, 1 / 2]
  have hF : ContDiff ℝ ∞ F := hF₀.sub (contDiff_const.mul (hF₀.comp
    ((contDiff_piLp (p := 2)).2 fun i => by fin_cases i <;> simp <;> fun_prop)))
  have hμ : ∀ y, HasDerivAt (fun r : ℝ => F !₂[y 0, r]) (layerDensity y) (y 1) := fun y => by
    simpa [F] using (hFμ y).sub_const ((1 - σ) / 2 * F₀ !₂[y 0, 1 / 2])
  have hFu' : ∀ y, 1 / 2 ≤ |y 0| → F y = 0 := fun y hy => by
    have h' : F₀ !₂[y 0, 1 / 2] = 0 := hFu _ (by simpa using hy)
    simp only [F, hFu y hy, h', mul_zero, sub_zero]
  have hFlow : ∀ y, c + σ * y 1 ≤ c - 1 / 2 → F y = 0 := fun y hy => by
    rcases hσ with h | h <;> simp only [h] at hy
    · simp [F, h, hF0 y (by linarith)]
    · simp [F, h, hFc y !₂[y 0, 1 / 2] (by simp) (by linarith) (by simp)]
  obtain ⟨χ, hχ, hχ1, hχs⟩ := C.exists_heightCutOff (h := b) (h' := b + 1) (by linarith)
    (by linarith)
  set Φ := C.layerMap e T c
  set K := C.collar '' (innerStrip (C.band T).band ×ˢ Icc (c - 1 / 2) (b + 1))
  have hK : IsClosed K := (((C.isCompact_innerStrip T).prod isCompact_Icc).image
    C.isLocalDiffeomorph.contMDiff.continuous).isClosed
  have hKΦ : K ⊆ range Φ := by
    rintro _ ⟨⟨_, r⟩, ⟨⟨⟨τ, u⟩, -, rfl⟩, -⟩, rfl⟩
    refine ⟨(τ, !₂[u, σ * (r - c)]), ?_⟩
    simp [Φ, C.layerMap_eq, σ, ← mul_assoc, C.bandSign_mul_self e T]
  have hKF : ∀ t, χ (Φ t) * F t.2 ≠ 0 → Φ t ∈ K := fun t ht => by
    obtain ⟨hχt, hFt⟩ := mul_ne_zero_iff.1 ht
    have hb := hχs (subset_tsupport χ hχt)
    rw [show Φ t = C.collar ((C.band T).band (t.1, t.2 0), c + σ * t.2 1) from
      C.layerMap_eq e T c t] at hb ⊢
    rw [C.collar_mem_below (by linarith)] at hb
    exact mem_image_of_mem _ ⟨mem_image_of_mem _ ⟨mem_univ _,
      abs_le.1 (le_of_lt (lt_of_not_ge fun h => hFt (hFu' _ h)))⟩,
      (lt_of_not_ge fun h => hFt (hFlow _ h)).le, hb.le⟩
  obtain ⟨A', hA'c, hA's, hzero, hs0, hpull, hcurv⟩ := exists_wallShift e
    (C.isLocalDiffeomorph_layerMap e T c) (C.periodic_layerMap e T c)
    (fun t t' => C.injective_layerMap e T c) hA hA' hs hχ hF hμ hK hKΦ hKF
  have hχeq : ∀ t, c + σ * t.2 1 ≤ b → χ (Φ t) = 1 ∧ χ =ᶠ[𝓝 (Φ t)] fun _ => 1 := fun t ht => by
    have hm : Φ t ∈ C.U ∪ C.heights (Icc 0 b) := by
      rw [show Φ t = C.collar ((C.band T).band (t.1, t.2 0), c + σ * t.2 1) from
        C.layerMap_eq e T c t]
      by_contra h
      exact absurd ht (not_le.2 ((C.collar_mem_above (by linarith)).1 h))
    exact ⟨hχ1.self_of_nhdsSet _ hm, eventually_nhdsSet_iff_forall.1 hχ1 _ hm⟩
  refine ⟨A', hA'c, hA's, hs0, fun w x hx a => hzero w a x ?_, fun w p h hp a => ?_,
    fun w t => ?_, fun w x hx hxΦ a => ?_, fun w t ht a => ?_⟩
  · rintro t rfl
    rw [C.layerMap_eq, C.collar_mem_below (by linarith)] at hx
    simp [hFlow t.2 hx.le]
  · filter_upwards [hK.isOpen_compl.mem_nhds (x := C.collar (p, h)) (by
      rintro ⟨⟨q, r⟩, ⟨hq, -⟩, he⟩
      exact hp (by rwa [show q = p from congrArg Prod.fst (C.injective he)] at hq))] with y hy
    refine hzero w a y fun t ht => ?_
    subst ht
    exact by_contra fun hne => hy (hKF t hne)
  · by_cases hb : b ≤ c + σ * t.2 1
    · exact Or.inr hb
    refine Or.inl (holonomy_congr_alongCurve e fun r => ?_)
    have hp : HasDerivAt (fun r' : ℝ => ((t.1 + r', t.2) : ℝ × EuclideanSpace ℝ (Fin 2)))
        ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))) r :=
      ((hasDerivAt_id r).const_add t.1).prodMk (hasDerivAt_const r t.2)
    have hΦs := (C.isLocalDiffeomorph_layerMap e T c).contMDiff
    refine (alongCurve_comp hΦs hp).trans ((hpull w _ _ ?_).trans ?_)
    · exact (hχeq (t.1 + r, t.2) (not_le.1 hb).le).1
    · refine Eq.trans ?_ (alongCurve_comp hΦs hp).symm
      simp
  · have hev : ∀ c', A' w c' =ᶠ[𝓝 x] A w c' := fun c' => by
      filter_upwards [hK.isOpen_compl.mem_nhds fun h => hxΦ (hKΦ h)] with y hy
      refine hzero w c' y fun t ht => ?_
      subst ht
      exact by_contra fun hne => hy (hKF t hne)
    rw [starCurvature_congr_germ e hev a]
    exact hflat w x hx a
  · have hmem : ∀ r, Φ (t.1 + r, t.2) ∈ C.heights (Ioo (c - 1) b) := fun r => by
      rw [show Φ (t.1 + r, t.2) = _ from C.layerMap_eq e T c _]
      exact C.collar_mem_heights.2 ht
    have h := hcurv w t (hχeq t ht.2.le).2 (fun v =>
      fderiv_imPart_layerHolonomy_add_lie (C.isLocalDiffeomorph_layerMap e T c).contMDiff
        (C.periodic_layerMap e T c) (hA' w) t v fun r => by
          rw [layerCurvature_eq (C.isLocalDiffeomorph_layerMap e T c).contMDiff (hA' w)]
          exact Finset.sum_eq_zero fun a' _ => by rw [hflat w _ (hmem r), smul_zero]) a
    rw [h, hflat w _ (by simpa using hmem 0) a, zero_sub]
    rfl

variable [MeasurableSpace M] [BorelSpace M]

/-- **The tower of layers.**  A family flat below `b`, a height above all layers of the word,
becomes critical below `b` for the times `s`, changed only over the bands and above the first
layer, and not at all where all times vanish. -/
theorem exists_layerTower (T : Fin N → SU2Rep.TwistCurve g) {b : ℝ} (hb : 0 < b)
    (hb' : 2 * (N : ℝ) - 1 / 2 ≤ b) {A₀ : W → Form M}
    (hA : ∀ a, ContMDiff (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : W × M => A₀ p.1 a p.2)
    (hA' : ∀ w, IsConnection (A₀ w))
    (hflat : ∀ w, ∀ x ∈ C.below b, ∀ a, starCurvature e (A₀ w) a x = 0)
    {s : W → Fin N → ℝ} (hs : ∀ k, ContDiff ℝ ∞ fun w => s w k) :
    ∃ A : W → Form M, (∀ w, IsConnection (A w)) ∧
      (∀ a, ContMDiff (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : W × M => A p.1 a p.2) ∧
      (∀ w, s w = 0 → A w = A₀ w) ∧
      (∀ w, ∀ x ∈ C.below (1 / 2), ∀ a, A w a x = A₀ w a x) ∧
      (∀ w p h, (∀ k, p ∉ innerStrip (C.band (T k)).band) → ∀ a,
        A w a =ᶠ[𝓝 (C.collar (p, h))] A₀ w a) ∧
      ∀ w, ∃ ν : Fin N → Form M,
        (∀ k : Fin N, IsGradient e
          ((C.isLayer_layerMap e (T k) (layerHeight k)).datum.eval e) (A w) (ν k)) ∧
        ∀ x ∈ C.below b, ∀ a, starCurvature e (A w) a x + ∑ k, s w k • ν k a x = 0 := by
  classical
  choose n idx χ σ r hr hr0 hχ hσ hσs hint hgrad using fun k : Fin N =>
    (C.isLayer_layerMap e (T k) (layerHeight k)).datum.exists_isGradient_gradientForm (e := e)
  set G : Fin N → Form M → Form M := fun k A => gradientForm e (2 * Real.pi + 2)
    (fun j t => (C.isLayer_layerMap e (T k) (layerHeight k)).datum.q j t.1 t.2)
    (C.isLayer_layerMap e (T k) (layerHeight k)).datum.h (idx k) (χ k) (σ k) A
  have hgr : ∀ k B, IsConnection B → IsGradient e
      ((C.isLayer_layerMap e (T k) (layerHeight k)).datum.eval e) B (G k B) := hgrad
  suffices key : ∀ m ≤ N, ∃ A : W → Form M, (∀ w, IsConnection (A w)) ∧
      (∀ a, ContMDiff (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : W × M => A p.1 a p.2) ∧
      (∀ w, s w = 0 → A w = A₀ w) ∧
      (∀ w, ∀ x ∈ C.below (1 / 2), ∀ a, A w a x = A₀ w a x) ∧
      (∀ w p h, (∀ k, p ∉ innerStrip (C.band (T k)).band) → ∀ a,
        A w a =ᶠ[𝓝 (C.collar (p, h))] A₀ w a) ∧
      ∀ w, ∀ x ∈ C.below b, ∀ a,
        starCurvature e (A w) a x +
          ∑ k ∈ ({k | (k : ℕ) < m} : Finset (Fin N)), s w k • G k (A w) a x = 0 by
    obtain ⟨A, hc, hsm, h0, hlow, hline, heq⟩ := key N le_rfl
    exact ⟨A, hc, hsm, h0, hlow, hline, fun w => ⟨fun k => G k (A w),
      fun k => hgr k _ (hc w), fun x hx a => by simpa using heq w x hx a⟩⟩
  intro m hm
  induction m with
  | zero =>
    exact ⟨A₀, hA', hA, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ => .rfl,
      fun w x hx a => by simp [hflat w x hx a]⟩
  | succ m ih =>
    obtain ⟨A, hc, hsm, h0, hlow, hline, heq⟩ := ih (Nat.le_of_succ_le hm)
    set k₀ : Fin N := ⟨m, hm⟩
    set c := layerHeight k₀
    have hc1 : 1 ≤ c := by simp [c, layerHeight]
    have hcb : c + 1 / 2 ≤ b := by
      have : (m : ℝ) + 1 ≤ N := by exact_mod_cast hm
      simp only [c, layerHeight, k₀]
      linarith
    -- the gradients of the earlier layers vanish from `c - 1` on
    have hG : ∀ (k : Fin N) B, IsConnection B → ∀ p h, layerHeight k + 1 / 2 < h ∨
        h < layerHeight k - 1 / 2 → ∀ a, G k B a (C.collar (p, h)) = 0 := fun k B hB p h hh a =>
      (C.isLayer_layerMap e (T k) _).gradient_eq_zero hB (hgr k B hB) (fun hm' => by
        obtain ⟨q, h', he, hh'⟩ := C.exists_height_of_mem e _ _ hm'
        obtain rfl := (Prod.ext_iff.1 (C.injective he)).2
        rcases hh with hh | hh <;> linarith [hh'.1, hh'.2]) a
    have hlt : ∀ k : Fin N, (k : ℕ) < m → layerHeight k + 2 ≤ c := fun k hk => by
      have : (k : ℕ) + (1 : ℝ) ≤ m := by exact_mod_cast hk
      simp only [c, layerHeight, k₀]
      linarith
    have hflat' : ∀ w, ∀ x ∈ C.heights (Ioo (c - 1) b), ∀ a, starCurvature e (A w) a x = 0 := by
      rintro w _ ⟨⟨p, h⟩, ⟨-, hh⟩, rfl⟩ a
      have hx : C.collar (p, h) ∈ C.below b := (C.collar_mem_below hb).2 hh.2
      rw [← heq w _ hx a, left_eq_add]
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [hG k _ (hc w) p h (Or.inl (by linarith [hlt k (Finset.mem_filter.1 hk).2, hh.1])),
        smul_zero]
    obtain ⟨A', hc', hsm', h0', hlow', hline', hhol, hoff, hon⟩ :=
      C.exists_layerShift e (T k₀) hc1 hcb hsm hc hflat' (hs k₀)
    refine ⟨A', hc', hsm', fun w hw => (h0' w (congrFun hw k₀)).trans (h0 w hw),
      fun w x hx a => (hlow' w x ?_ a).trans (hlow w x hx a),
      fun w p h hp a => (hline' w p h (hp k₀) a).trans (hline w p h hp a), fun w x hx a => ?_⟩
    · exact union_subset_union_right _ (image_mono (prod_mono subset_rfl
        (Iio_subset_Iio (by linarith)))) hx
    -- the gradients of the earlier layers do not change
    have hGeq : ∀ k : Fin N, (k : ℕ) < m → ∀ a, ∀ y, G k (A' w) a y = G k (A w) a y := by
      intro k hk a y
      have hl := C.isLayer_layerMap e (T k) (layerHeight k)
      by_cases hy : y ∈ C.layerMap e (T k) (layerHeight k) '' (univ ×ˢ closedBall 0 (1 / 2))
      · obtain ⟨t, ⟨-, ht⟩, rfl⟩ := hy
        have ht1 : ‖t.2‖ < 1 := lt_of_le_of_lt (mem_closedBall_zero_iff.1 ht) (by norm_num)
        rw [hl.gradient_apply (hc' w) (hgr k _ (hc' w)) ht1,
          hl.gradient_apply (hc w) (hgr k _ (hc w)) ht1]
        refine congrArg (fun q => _ • imPart q) (holonomy_congr_alongCurve e fun r => ?_)
        have hz : C.layerMap e (T k) (layerHeight k) (t.1 + r, t.2) ∈ C.below (c - 1 / 2) := by
          obtain ⟨q, h', he, hh'⟩ := C.exists_height_of_mem e (T k) (layerHeight k)
            (mem_image_of_mem _ (show ((t.1 + r, t.2) : ℝ × EuclideanSpace ℝ (Fin 2)) ∈
              univ ×ˢ closedBall 0 (1 / 2) from ⟨mem_univ _, ht⟩))
          rw [he, C.collar_mem_below (by linarith)]
          linarith [hh'.2, hlt k hk]
        simp only [alongCurve, hlow' w _ hz]
      · rw [hl.gradient_eq_zero (hc' w) (hgr k _ (hc' w)) hy,
          hl.gradient_eq_zero (hc w) (hgr k _ (hc w)) hy]
    have hsplit : ∑ k ∈ ({k | (k : ℕ) < m + 1} : Finset (Fin N)), s w k • G k (A' w) a x =
        s w k₀ • G k₀ (A' w) a x +
          ∑ k ∈ ({k | (k : ℕ) < m} : Finset (Fin N)), s w k • G k (A w) a x := by
      rw [show ({k : Fin N | (k : ℕ) < m + 1} : Finset (Fin N)) =
          insert k₀ ({k : Fin N | (k : ℕ) < m} : Finset (Fin N)) from
        Finset.ext fun k => by simp [k₀, Fin.ext_iff]; omega]
      rw [Finset.sum_insert (by simp [k₀])]
      exact congrArg (s w k₀ • G k₀ (A' w) a x + ·)
        (Finset.sum_congr rfl fun k hk => by rw [hGeq k (Finset.mem_filter.1 hk).2 a x])
    rw [hsplit]
    have hl := C.isLayer_layerMap e (T k₀) c
    by_cases hlow'' : x ∈ C.below (c - 1 / 2)
    · -- below the wall nothing changes
      have hev : ∀ a, A' w a =ᶠ[𝓝 x] A w a := fun a' =>
        eventually_of_mem ((C.isOpen_below (by linarith)).mem_nhds hlow'') fun y hy =>
          hlow' w y hy a'
      rw [starCurvature_congr_germ e hev a, hl.gradient_eq_zero (hc' w) (hgr k₀ _ (hc' w))
        (fun hm' => ?_) a, smul_zero, zero_add]
      · exact heq w x hx a
      obtain ⟨q, h', rfl, hh'⟩ := C.exists_height_of_mem e _ _ hm'
      linarith [(C.collar_mem_below (by linarith)).1 hlow'', hh'.1]
    · -- on the wall the earlier gradients vanish
      obtain ⟨p, h, rfl, hh⟩ : ∃ p h, x = C.collar (p, h) ∧ h ∈ Ioo (c - 1) b := by
        rcases hx with hx | ⟨⟨p, h⟩, ⟨-, hh⟩, rfl⟩
        · exact absurd (Or.inl hx) hlow''
        · refine ⟨p, h, rfl, ?_, hh⟩
          by_contra hcon
          exact hlow'' ((C.collar_mem_below (by linarith)).2 (by linarith [not_lt.1 hcon]))
      have hx' : C.collar (p, h) ∈ C.heights (Ioo (c - 1) b) := C.collar_mem_heights.2 hh
      rw [Finset.sum_eq_zero (s := {k : Fin N | (k : ℕ) < m}) fun k hk => by
        rw [hG k _ (hc w) p h (Or.inl (by linarith [hlt k (Finset.mem_filter.1 hk).2, hh.1])),
          smul_zero], add_zero]
      by_cases hΦ : C.collar (p, h) ∈ range (C.layerMap e (T k₀) c)
      · obtain ⟨t, ht⟩ := hΦ
        have hth : c + C.bandSign e (T k₀) * t.2 1 = h :=
          congrArg Prod.snd (C.injective ((C.layerMap_eq e (T k₀) c t).symm.trans ht))
        rw [← ht, hon w t (hth.symm ▸ hh) a]
        rcases lt_or_ge ‖t.2‖ 1 with ht1 | ht1
        · rw [hl.gradient_apply (hc' w) (hgr k₀ _ (hc' w)) ht1, smul_smul,
            (hhol w t).resolve_right (not_le.2 (hth.symm ▸ hh.2))]
          rw [neg_add_eq_zero]
          congr 1
          ring
        · rw [layerDensity_eq_zero (by linarith),
            hl.gradient_eq_zero (hc' w) (hgr k₀ _ (hc' w)) (fun hm' => ?_) a]
          · simp
          obtain ⟨t', ⟨-, ht'⟩, he⟩ := hm'
          rw [(C.injective_layerMap e (T k₀) c he).1] at ht'
          linarith [mem_closedBall_zero_iff.1 ht']
      · rw [hoff w _ hx' hΦ a, hl.gradient_eq_zero (hc' w) (hgr k₀ _ (hc' w))
          (fun hm' => hΦ (image_subset_range _ _ hm')) a, smul_zero, add_zero]

end CollarLayers

end FarTopology.InstantonClosed.Casson
