/-
Lemmas only: the parts of a curve at a node pass each other, in flat coordinates.
-/
import Canon.Lemmas.BareCurves.Node.Directions
import Canon.Lemmas.BareCurves.Node.SmallSheets

/-!
# The speed at a node

While a curve with a node moves, the parts of the curve at the node pass each other, or the curve
passes the threefold.  In terms of the power series of the sheets this is a condition on their
derivatives by the time.  It does not depend on the parametrisation of the moving curve.

## Main results

* `BareCurves.IsHyperbolic.deriv_ne`: the condition at a hyperbolic node.
* `BareCurves.IsElliptic.deriv_ne`: the condition at an elliptic node.
-/

open Filter Manifold Metric Set SkeinCount Topology
open FurtherProofs.OoguriVafa (partialDeriv)
open scoped ContDiff

noncomputable section

namespace BareCurves

open Series

/-- The derivative of the value of a moving power series at a point that moves through zero. -/
theorem Series.hasDerivAt_inner_apply {s : ℝ → Series} {s' : Series} {A : ℝ → ℂ} {A' : ℂ} {t₀ : ℝ}
    (hs : HasDerivAt s s' t₀) (hA : HasDerivAt A A' t₀) (h0 : A t₀ = 0) :
    HasDerivAt (fun t => (s t).inner (A t)) (s' 0 + s t₀ 1 * A') t₀ := by
  obtain ⟨L, hL⟩ : ∃ L : Series × ℂ →L[ℝ] ℂ,
      HasFDerivAt (fun q : Series × ℂ => q.1.inner q.2) L (s t₀, A t₀) :=
    ⟨_, ((contDiffOn_inner.contDiffAt ((isOpen_univ.prod isOpen_ball).mem_nhds
      ⟨mem_univ _, by simp [h0]⟩)).differentiableAt (by simp)).hasFDerivAt⟩
  have h1 := hL.comp_hasDerivAt t₀ (hs.prodMk hA)
  rw [h0] at hL
  refine h1.congr_deriv ?_
  have h2 : L (s', 0) = s' 0 := by
    have h3 := hL.comp (s t₀) (f := fun a : Series => (a, (0 : ℂ)))
      ((hasFDerivAt_id (𝕜 := ℝ) (s t₀)).prodMk (hasFDerivAt_const (0 : ℂ) (s t₀)))
    have h4 := (sum (fun i => (0 : ℂ) ^ i) 1 (norm_pow_le_one (by simp))).hasFDerivAt (x := s t₀)
    refine (DFunLike.congr_fun (h3.unique h4) s').trans
      (inner_zero s')
  have h3 : L (0, A') = s t₀ 1 * A' := by
    have h3 := hL.comp (0 : ℂ) (f := fun z : ℂ => (s t₀, z))
      ((hasFDerivAt_const (s t₀) (0 : ℂ)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ)))
    refine (DFunLike.congr_fun (h3.unique ((s t₀).hasDerivAt_inner.hasFDerivAt.restrictScalars ℝ))
      A').trans (mul_comm _ _)
  rw [← h2, ← h3, ← map_add]
  simp

theorem Series.mulInner_apply_one (a b : Series) : mulInner a b 1 = a 1 * b 0 + a 0 * b 1 := by
  have h1 := (mulInner a b).hasDerivAt_inner.unique
    ((a.hasDerivAt_inner.mul b.hasDerivAt_inner).congr_of_eventuallyEq (by
      filter_upwards [closedBall_mem_nhds (0 : ℂ) one_pos] with z hz
      exact inner_mulInner (mem_closedBall_zero_iff.1 hz) a b))
  rw [inner_zero, inner_zero] at h1
  exact_mod_cast h1

/-- Three independent real vectors do not lie in a plane. -/
theorem false_of_relation {b : Fin 3 → Fin 3 → ℂ} (hb : ∀ k j, (b k j).im = 0)
    (h : LinearIndependent ℝ b) {β γ : ℂ} (hbγ : ∀ k, b k 2 = β * b k 1 + γ * b k 0) : False := by
  let B := basisOfLinearIndependentOfCardEqFinrank (linearIndependent_complex hb h) (by simp)
  have hB (k) : B k = b k := by simp [B]
  have h1 : (LinearMap.proj 2 : (Fin 3 → ℂ) →ₗ[ℂ] ℂ) =
      β • LinearMap.proj 1 + γ • LinearMap.proj 0 := B.ext fun k => by simpa [hB] using hbγ k
  simpa using DFunLike.congr_fun h1 (Pi.single 2 1)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {M : Type} {J' : ℝ → EndoField E X} {i : M → X} {t₀ : ℝ}
  {φ : ℝ → X → Fin 3 → ℂ} {U : Set (ℝ × X)} {n : ℕ} {Ω : Set ℂ} {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] {κ : Fin n → ℂ → S}

/-- The centres of the sheets stay on the sheets while the curve moves. -/
theorem HasSheets.eventually_exists_eq [T2Space X] [CompactSpace S] {w w' : ℝ → S → X}
    (h : HasSheets J' i t₀ (w t₀) φ U Ω κ) (hinj : ∀ k x, w t₀ x = w t₀ (κ k 0) → ∃ l, x = κ l 0)
    (hw : ∀ p, ContinuousAt (fun q : ℝ × S => w q.1 q.2) (t₀, p))
    (hw' : ∀ p, ContinuousAt (fun q : ℝ × S => w' q.1 q.2) (t₀, p)) (h0 : w' t₀ = w t₀)
    (hww : ∀ᶠ t in 𝓝 t₀, ∃ θ : S → S, Continuous θ ∧ w t ∘ θ = w' t) (k : Fin n) :
    ∀ᶠ t in 𝓝 t₀, ∃ a ∈ Ω, ‖a‖ ≤ 1 ∧ w' t (κ k 0) = w t (κ k a) := by
  let V (l : Fin n) : Set S := κ l '' (Ω ∩ ball 0 1)
  have hV (l) : IsOpen (V l) := by
    have h1 : V l = (fun a : Ω => κ l a) '' ((↑) ⁻¹' ball (0 : ℂ) 1) := by
      rw [← image_image (κ l) Subtype.val, Subtype.image_preimage_coe]
    rw [h1]
    exact (h.isOpenEmbedding l).isOpenMap _ (isOpen_ball.preimage continuous_subtype_val)
  have hVd {l l' : Fin n} (hl : l ≠ l') : Disjoint (V l) (V l') :=
    (h.disjoint l l' hl).mono (image_mono inter_subset_left) (image_mono inter_subset_left)
  let K : Set S := κ k '' (Ω ∩ closedBall 0 (1 / 2))
  have hb : closedBall (0 : ℂ) (1 / 2) ⊆ ball 0 2 := closedBall_subset_ball (by norm_num)
  obtain ⟨hΩp, hΩc, hΩ0, hΩ1⟩ : Convex ℝ (Ω ∩ closedBall 0 (1 / 2)) ∧
      IsCompact (Ω ∩ closedBall 0 (1 / 2)) ∧ (0 : ℂ) ∈ Ω ∧ (1 / 2 : ℂ) ∈ Ω := by
    rcases h.domain with rfl | rfl
    · rw [halfDisc_eq, inter_assoc, inter_eq_right.2 hb]
      exact ⟨(convex_halfSpace_im_ge 0).inter (convex_closedBall _ _),
        (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const Complex.continuous_im),
        by simp, by simp; norm_num⟩
    · rw [inter_eq_right.2 hb]
      exact ⟨convex_closedBall _ _, isCompact_closedBall _ _, by simp, by simp; norm_num⟩
  have hκ : ContinuousOn (κ k) (Ω ∩ closedBall 0 (1 / 2)) :=
    (h.contMDiffOn k).continuousOn.mono inter_subset_left
  -- points of different places stay apart
  have hne {A B : Set S} (hA : IsCompact A) (hB : IsClosed B)
      (hAB : ∀ r ∈ A, ∀ s ∈ B, w t₀ r ≠ w t₀ s) :
      ∀ᶠ t in 𝓝 t₀, ∀ r ∈ A, ∀ s ∈ B, w' t r ≠ w t s := by
    have h1 := (hA.prod hB.isCompact).eventually_forall_of_forall_eventually (x₀ := t₀)
      (P := fun t (q : S × S) => w' t q.1 ≠ w t q.2) fun q hq => by
        have h2 : ContinuousAt (fun z : ℝ × S × S => w' z.1 z.2.1) (t₀, q) :=
          ContinuousAt.comp (f := fun z : ℝ × S × S => (z.1, z.2.1)) (x := (t₀, q))
            (g := fun z : ℝ × S => w' z.1 z.2) (hw' q.1) (by fun_prop)
        have h3 : ContinuousAt (fun z : ℝ × S × S => w z.1 z.2.2) (t₀, q) :=
          ContinuousAt.comp (f := fun z : ℝ × S × S => (z.1, z.2.2)) (x := (t₀, q))
            (g := fun z : ℝ × S => w z.1 z.2) (hw q.2) (by fun_prop)
        exact (h2.ne_iff_eventually_ne h3).1 (by
          rw [h0]
          exact hAB _ hq.1 _ hq.2)
    filter_upwards [h1] with t ht r hr s hs using ht (r, s) ⟨hr, hs⟩
  have h1 := hne (hΩc.image_of_continuousOn hκ) (isOpen_iUnion hV).isClosed_compl (by
    rintro _ ⟨a, ha, rfl⟩ s hs hrs
    refine hs (mem_iUnion.2 ?_)
    by_cases ha0 : a = 0
    · subst ha0
      obtain ⟨l, rfl⟩ := hinj k s hrs.symm
      exact ⟨l, 0, ⟨hΩ0, by simp⟩, rfl⟩
    · rw [h.eq_of_eq k a ha.1 ha0 s hrs.symm]
      exact ⟨k, a, ⟨ha.1, closedBall_subset_ball (by norm_num) ha.2⟩, rfl⟩)
  have hk : κ k (1 / 2) ∈ V k := ⟨_, ⟨hΩ1, by simp; norm_num⟩, rfl⟩
  have h2 := hne (isCompact_singleton (x := κ k (1 / 2))) (hV k).isClosed_compl (by
    rintro _ rfl s hs hrs
    refine hs ?_
    rw [h.eq_of_eq k _ hΩ1 (by norm_num) s hrs.symm]
    exact hk)
  filter_upwards [h1, h2, hww] with t h1 h2 ⟨θ, hθ, hθw⟩
  have h3 : θ '' K ⊆ V k := by
    refine IsPreconnected.subset_left_of_subset_union (v := ⋃ l ∈ ({k}ᶜ : Set (Fin n)), V l)
      (hV k) (isOpen_biUnion fun l _ => hV l) ?_ ?_ ?_
      ((hΩp.isPreconnected.image _ hκ).image _ hθ.continuousOn)
    · exact disjoint_iUnion₂_right.2 fun l hl => hVd (Ne.symm hl)
    · rintro _ ⟨r, hr, rfl⟩
      by_contra h4
      refine h1 r hr (θ r) (fun h5 => h4 ?_) (congrFun hθw r).symm
      obtain ⟨l, hl⟩ := mem_iUnion.1 h5
      by_cases hlk : l = k
      · exact .inl (hlk ▸ hl)
      · exact .inr (mem_iUnion₂.2 ⟨l, hlk, hl⟩)
    · refine ⟨θ (κ k (1 / 2)), ⟨_, ⟨_, ⟨hΩ1, by simp⟩, rfl⟩, rfl⟩, ?_⟩
      by_contra h4
      exact h2 _ rfl _ h4 (congrFun hθw _).symm
  obtain ⟨a, ha, ha'⟩ := h3 ⟨κ k 0, ⟨0, ⟨hΩ0, by simp⟩, rfl⟩, rfl⟩
  exact ⟨a, ha.1, (mem_ball_zero_iff.1 ha.2).le, by rw [← hθw, ha']; rfl⟩

/-- The velocity of the centre of a sheet. -/
theorem HasSheets.velocity_eq {w w' : ℝ → S → X} (h : HasSheets J' i t₀ (w t₀) φ U Ω κ)
    {ε : Fin n → ℂ} {x y : ℝ → Series × Series} {k : Fin n}
    (hww : ∀ᶠ t in 𝓝 t₀, ∃ a ∈ Ω, ‖a‖ ≤ 1 ∧ w' t (κ k 0) = w t (κ k a))
    (hxy : ∀ᶠ t in 𝓝 t₀, HasSheetSeries φ Ω κ ε t (w t) (x t) (y t)) (h0 : w' t₀ = w t₀)
    (hx : DifferentiableAt ℝ x t₀) (hy : DifferentiableAt ℝ y t₀) {v : Fin 3 → ℂ}
    (hv : HasDerivAt (fun t => φ t (w' t (κ k 0))) v t₀) :
    v 1 = (deriv x t₀).1 0 + (x t₀).1 1 * v 0 + ε k * ((deriv y t₀).1 0 + (y t₀).1 1 * v 0) ∧
      v 2 = (deriv x t₀).2 0 + (x t₀).2 1 * v 0 + ε k * ((deriv y t₀).2 0 + (y t₀).2 1 * v 0) := by
  have hΩ0 : (0 : ℂ) ∈ Ω := by rcases h.domain with rfl | rfl <;> simp [halfDisc]
  have hv' := hasDerivAt_pi.1 hv
  have hA : φ t₀ (w' t₀ (κ k 0)) 0 = 0 := by
    rw [h0]
    exact h.apply_zero k 0 hΩ0
  have hj {j : Fin 3} {a b : ℝ → Series} {a' b' : Series} (ha : HasDerivAt a a' t₀)
      (hb : HasDerivAt b b' t₀) (hab : ∀ᶠ t in 𝓝 t₀, φ t (w' t (κ k 0)) j =
        (a t).inner (φ t (w' t (κ k 0)) 0) + ε k * (b t).inner (φ t (w' t (κ k 0)) 0)) :
      v j = a' 0 + a t₀ 1 * v 0 + ε k * (b' 0 + b t₀ 1 * v 0) :=
    (hv' j).unique ((((hasDerivAt_inner_apply ha (hv' 0) hA).add
      ((hasDerivAt_inner_apply hb (hv' 0) hA).const_mul (ε k)))).congr_of_eventuallyEq hab)
  have hs : ∀ᶠ t in 𝓝 t₀, φ t (w' t (κ k 0)) = ![φ t (w' t (κ k 0)) 0,
      (x t).1.inner (φ t (w' t (κ k 0)) 0) + ε k * (y t).1.inner (φ t (w' t (κ k 0)) 0),
      (x t).2.inner (φ t (w' t (κ k 0)) 0) + ε k * (y t).2.inner (φ t (w' t (κ k 0)) 0)] := by
    filter_upwards [hww, hxy] with t ⟨a, ha, ha1, haw⟩ hxy
    have h1 := hxy k a ha ha1
    rw [haw, h1]
    rfl
  have hx' := hx.hasDerivAt
  have hy' := hy.hasDerivAt
  generalize deriv x t₀ = x' at *
  generalize deriv y t₀ = y' at *
  constructor
  · exact hj (a := fun t => (x t).1) (b := fun t => (y t).1) hx'.fst hy'.fst
      (hs.mono fun t ht => congrFun ht 1)
  · exact hj (a := fun t => (x t).2) (b := fun t => (y t).2) hx'.snd hy'.snd
      (hs.mono fun t ht => congrFun ht 2)

/-- The directions of a sheet at its centre. -/
theorem HasSheets.partialDeriv_eq {u : S → X} (h : HasSheets J' i t₀ u φ U Ω κ)
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) {ε : Fin n → ℂ} {x y : Series × Series}
    (hxy : HasSheetSeries φ Ω κ ε t₀ u x y) (k : Fin n) :
    partialDeriv (fun q => φ t₀ (u q) 1) 1 (κ k 0) =
      (x.1 1 + ε k * y.1 1) * partialDeriv (fun q => φ t₀ (u q) 0) 1 (κ k 0) ∧
    partialDeriv (fun q => φ t₀ (u q) 2) 1 (κ k 0) =
      (x.2 1 + ε k * y.2 1) * partialDeriv (fun q => φ t₀ (u q) 0) 1 (κ k 0) := by
  have hΩ0 : (0 : ℂ) ∈ Ω := by rcases h.domain with rfl | rfl <;> simp [halfDisc]
  have hU := (h.mem k 0 hΩ0).1
  have hd : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) (fun q => φ t₀ (u q) 0) (κ k 0) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) 0).contMDiff.contMDiffAt.comp
      (n := ∞) _ ((h.isFlatChart.contMDiffAt hU).comp _ (hu _))).mdifferentiableAt (by simp)
  have h1 : ∀ᶠ a in 𝓝[Ω] 0, φ t₀ (u (κ k a)) = ![a, x.1.inner a + ε k * y.1.inner a,
      x.2.inner a + ε k * y.2.inner a] := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds (0 : ℂ) one_pos)] with a ha ha'
    exact hxy k a ha (mem_closedBall_zero_iff.1 ha')
  constructor
  · exact partialDeriv_eq_mul (h.isOpenEmbedding k) hΩ0 hd
      (x.1.hasDerivAt_inner.add (y.1.hasDerivAt_inner.const_mul (ε k)))
      (h1.mono fun a ha => ⟨congrFun ha 0, congrFun ha 1⟩) 1
  · exact partialDeriv_eq_mul (h.isOpenEmbedding k) hΩ0 hd
      (x.2.hasDerivAt_inner.add (y.2.hasDerivAt_inner.const_mul (ε k)))
      (h1.mono fun a ha => ⟨congrFun ha 0, congrFun ha 2⟩) 1

/-- If the parts of the curve do not pass each other, all directions at the node and the differences
of the velocities lie in a plane. -/
theorem HasSheets.exists_relation {w w' : ℝ → S → X} (h : HasSheets J' i t₀ (w t₀) φ U Ω κ)
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ (w t₀)) {ε : Fin n → ℂ} {x y : ℝ → Series × Series}
    (hww : ∀ k, ∀ᶠ t in 𝓝 t₀, ∃ a ∈ Ω, ‖a‖ ≤ 1 ∧ w' t (κ k 0) = w t (κ k a))
    (hxy : ∀ᶠ t in 𝓝 t₀, HasSheetSeries φ Ω κ ε t (w t) (x t) (y t)) (h0 : w' t₀ = w t₀)
    (hx : DifferentiableAt ℝ x t₀) (hy : DifferentiableAt ℝ y t₀) {β : Series}
    (hy0 : (y t₀).1 0 = 0) (hyβ : (y t₀).2 = mulInner β (y t₀).1)
    (hβ : (deriv y t₀).2 0 = β 0 * (deriv y t₀).1 0) :
    ∃ γ ρ : ℝ, ∀ k, partialDeriv (fun q => φ t₀ (w t₀ q) 2) 1 (κ k 0) =
        β 0 * partialDeriv (fun q => φ t₀ (w t₀ q) 1) 1 (κ k 0) +
          γ * partialDeriv (fun q => φ t₀ (w t₀ q) 0) 1 (κ k 0) ∧
      ∀ v, HasDerivAt (fun t => φ t (w' t (κ k 0))) v t₀ →
        v 2 = β 0 * v 1 + γ * v 0 + ρ := by
  have h1 : ((y t₀).2 1 : ℂ) = β 0 * (y t₀).1 1 := by
    rw [hyβ, mulInner_apply_one, hy0, mul_zero, zero_add, Complex.ofReal_mul]
  have h2 : ((deriv y t₀).2 0 : ℂ) = β 0 * (deriv y t₀).1 0 := by
    rw [hβ, Complex.ofReal_mul]
  refine ⟨(x t₀).2 1 - β 0 * (x t₀).1 1, (deriv x t₀).2 0 - β 0 * (deriv x t₀).1 0,
    fun k => ⟨?_, fun v hv => ?_⟩⟩
  · obtain ⟨h3, h4⟩ := h.partialDeriv_eq hu hxy.self_of_nhds k
    rw [h3, h4, h1]
    push_cast
    ring
  · obtain ⟨h3, h4⟩ := h.velocity_eq (hww k) hxy h0 hx hy hv
    rw [h3, h4, h1, h2]
    push_cast
    ring

section Motion

variable {u : BareMap (range i)} {w w' : ℝ → u.carrier → X} {x y : ℝ → Series × Series} {β : Series}

/-- **The parts of the boundary pass each other** at a hyperbolic node, also for another
parametrisation `w` of the moving curve. -/
theorem IsHyperbolic.deriv_ne [T2Space X] {κ : Fin 2 → ℂ → u.carrier}
    (h : HasSheets J' i t₀ u.toFun φ U (halfDisc 2) κ) (hu : u.IsHolomorphic fun _ => J' t₀)
    (hw' : IsMotion J' t₀ u w') (hw'' : IsHyperbolic E t₀ u w') (hw0 : w t₀ = u.toFun)
    (hws : ∀ p, ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞
      (fun q : ℝ × u.carrier => w q.1 q.2) (t₀, p))
    (hww : ∀ᶠ t in 𝓝 t₀, ∃ θ : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ u.carrier, w t ∘ θ = w' t)
    (hx : ContDiffAt ℝ ∞ x t₀) (hy : ContDiffAt ℝ ∞ y t₀)
    (hxy : ∀ᶠ t in 𝓝 t₀, HasSheetSeries φ (halfDisc 2) κ ![1, -1] t (w t) (x t) (y t))
    (hy0 : (y t₀).1 0 = 0) (hyβ : (y t₀).2 = mulInner β (y t₀).1) :
    (deriv y t₀).2 0 ≠ β 0 * (deriv y t₀).1 0 := by
  intro hβ
  obtain ⟨-, p, hp, q, hq, hpq, hinj, hli⟩ := hw''
  have hupq : u.toFun p = u.toFun q := (hinj p q).2 (.inr rfl)
  have hΩ0 : (0 : ℂ) ∈ halfDisc 2 := by simp [halfDisc]
  -- the double point
  have h1 (k : Fin 2) : φ t₀ (u.toFun (κ k 0)) = ![0, ((x t₀).1 0 : ℂ), ((x t₀).2 0 : ℂ)] := by
    have h2 := hxy.self_of_nhds k 0 hΩ0 (by simp)
    have h3 : (y t₀).2 0 = 0 := by rw [hyβ, mulInner_apply_zero, hy0, mul_zero]
    rw [hw0] at h2
    rw [h2, inner_zero, inner_zero, inner_zero, inner_zero, hy0, h3]
    simp
  have h2 : u.toFun (κ 0 0) = u.toFun (κ 1 0) :=
    h.isFlatChart.injOn t₀ (h.mem 0 0 hΩ0).1 (h.mem 1 0 hΩ0).1 ((h1 0).trans (h1 1).symm)
  have h3 : κ 0 0 ≠ κ 1 0 := fun h3 =>
    (h.disjoint 0 1 (by decide)).ne_of_mem ⟨0, hΩ0, rfl⟩ ⟨0, hΩ0, rfl⟩ h3
  have h4 := ((hinj _ _).1 h2).resolve_left h3
  obtain ⟨⟨k, hk⟩, l, hl⟩ : (∃ k, κ k 0 = p) ∧ ∃ l, κ l 0 = q := by
    rcases Sym2.eq_iff.1 h4 with ⟨h5, h6⟩ | ⟨h5, h6⟩
    exacts [⟨⟨0, h5⟩, 1, h6⟩, ⟨⟨1, h6⟩, 0, h5⟩]
  -- the directions
  have h' : HasSheets J' i t₀ (w t₀) φ U (halfDisc 2) κ := hw0 ▸ h
  have hc := h'.eventually_exists_eq (w' := w') (fun k x hx => by
    rw [hw0, hinj, ← h4] at hx
    rcases hx with rfl | hx
    · exact ⟨k, rfl⟩
    · rcases Sym2.eq_iff.1 hx with ⟨h5, -⟩ | ⟨h5, -⟩
      exacts [⟨0, h5⟩, ⟨1, h5⟩]) (fun p => (hws p).continuousAt)
    (fun p => hw'.1.continuous.continuousAt) (hw'.2.1.trans hw0.symm)
    (hww.mono fun t ⟨θ, hθ⟩ => ⟨θ, θ.continuous, hθ⟩)
  obtain ⟨γ, ρ, hγ⟩ := h'.exists_relation (hw0 ▸ hu.1) hc hxy (hw'.2.1.trans hw0.symm)
    (hx.differentiableAt (by simp)) (hy.differentiableAt (by simp)) hy0 hyβ hβ
  have hpU : (t₀, u.toFun p) ∈ U := hk ▸ (h.mem k 0 hΩ0).1
  obtain ⟨D, hD, -, -⟩ := h.isFlatChart.exists_hasMFDerivAt hpU
  obtain ⟨-, b, hb, hli', hb0, hb1, hb2⟩ :=
    h.isFlatChart.exists_hyperbolic hu hw' hp hq hupq hli hpU hD
  refine false_of_relation hb hli' (β := β 0) (γ := γ) fun m => ?_
  rw [hw0] at hγ
  fin_cases m
  · change b 0 2 = β 0 * b 0 1 + γ * b 0 0
    simp only [← hb0, ← partialDeriv_apply hu.1 hD, ← hk]
    exact (hγ k).1
  · change b 1 2 = β 0 * b 1 1 + γ * b 1 0
    rw [hupq] at hD
    simp only [← hb1, ← partialDeriv_apply hu.1 hD, ← hl]
    exact (hγ l).1
  · obtain ⟨a, ha⟩ := h.isFlatChart.exists_hasDerivAt hpU hD
    have h5 {r : u.carrier} (hr : u.toFun r = u.toFun p) :=
      ha (fun t => w' t r) ((congrFun hw'.2.1 r).trans hr)
        ((hw'.1.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp) t₀)
    have h6 := (hγ k).2 _ (by
      rw [hk]
      exact h5 rfl)
    have h7 := (hγ l).2 _ (by
      rw [hl]
      exact h5 hupq.symm)
    change b 2 2 = β 0 * b 2 1 + γ * b 2 0
    simp only [← hb2, map_sub, Pi.sub_apply, Pi.add_apply] at h6 h7 ⊢
    linear_combination h6 - h7

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- **The curve passes the threefold** at an elliptic node, also for another parametrisation `w` of
the moving curve. -/
theorem IsElliptic.deriv_ne [T2Space X] {κ : Fin 1 → ℂ → u.carrier}
    (h : HasSheets J' i t₀ u.toFun φ U (ball 0 2) κ) (hu : u.IsHolomorphic fun _ => J' t₀)
    (hw' : IsMotion J' t₀ u w') (hw'' : IsElliptic E t₀ u w') (hw0 : w t₀ = u.toFun)
    (hws : ∀ p, ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞
      (fun q : ℝ × u.carrier => w q.1 q.2) (t₀, p))
    (hww : ∀ᶠ t in 𝓝 t₀, ∃ θ : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ u.carrier, w t ∘ θ = w' t)
    (hx : ContDiffAt ℝ ∞ x t₀) (hy : ContDiffAt ℝ ∞ y t₀)
    (hxy : ∀ᶠ t in 𝓝 t₀, HasSheetSeries φ (ball 0 2) κ ![Complex.I] t (w t) (x t) (y t))
    (hy0 : (y t₀).1 0 = 0) (hyβ : (y t₀).2 = mulInner β (y t₀).1) :
    (deriv y t₀).2 0 ≠ β 0 * (deriv y t₀).1 0 := by
  intro hβ
  obtain ⟨hinj, p, hp, hpi, hli⟩ := hw''
  obtain ⟨m, hm⟩ := (hpi p hp).2 rfl
  have hΩ0 : (0 : ℂ) ∈ ball (0 : ℂ) 2 := by simp
  -- the node
  have hκ : κ 0 0 = p := by
    have h1 := hxy.self_of_nhds 0 0 hΩ0 (by simp)
    have h3 : (y t₀).2 0 = 0 := by rw [hyβ, mulInner_apply_zero, hy0, mul_zero]
    rw [hw0, inner_zero, inner_zero, inner_zero, inner_zero, hy0, h3] at h1
    refine (hpi _ ?_).1 ((h.isFlatChart.mem_range_iff _ (h.mem 0 0 hΩ0).1).2 fun j => ?_)
    · rw [← compl_compl ((𝓡∂ 2).interior u.carrier), ModelWithCorners.compl_interior,
        mem_compl_iff, h.mem_boundary_iff 0 0 hΩ0, isOpen_ball.interior_eq]
      exact not_not_intro hΩ0
    · rw [h1]
      fin_cases j <;> simp
  -- the directions
  have h' : HasSheets J' i t₀ (w t₀) φ U (ball 0 2) κ := hw0 ▸ h
  have hc := h'.eventually_exists_eq (w' := w') (fun k x hx => by
    rw [hw0] at hx
    exact ⟨k, hinj hx⟩) (fun p => (hws p).continuousAt)
    (fun p => hw'.1.continuous.continuousAt) (hw'.2.1.trans hw0.symm)
    (hww.mono fun t ⟨θ, hθ⟩ => ⟨θ, θ.continuous, hθ⟩)
  obtain ⟨γ, ρ, hγ⟩ := h'.exists_relation (hw0 ▸ hu.1) hc hxy (hw'.2.1.trans hw0.symm)
    (hx.differentiableAt (by simp)) (hy.differentiableAt (by simp)) hy0 hyβ hβ
  have hpU : (t₀, u.toFun p) ∈ U := hκ ▸ (h.mem 0 0 hΩ0).1
  obtain ⟨D, hD, -, -⟩ := h.isFlatChart.exists_hasMFDerivAt hpU
  obtain ⟨-, b, hb, hli', hb0, hb2⟩ := h.isFlatChart.exists_elliptic hu hm (hli m hm) hpU hD
  rw [hw0] at hγ
  have h1 := (hγ 0).1
  rw [hκ, partialDeriv_apply hu.1 hD, partialDeriv_apply hu.1 hD, partialDeriv_apply hu.1 hD,
    hb0] at h1
  obtain ⟨a, ha⟩ := h.isFlatChart.exists_hasDerivAt hpU hD
  have ha0 (j : Fin 3) : (a j).im = 0 := by
    have h2 : velocity E (fun _ : ℝ => u.toFun p) t₀ = 0 :=
      congrArg (fun L : ℝ →L[ℝ] E => L 1) mfderiv_const
    have h3 := ha (fun _ => u.toFun p) rfl mdifferentiableAt_const
    rw [h2, map_zero, add_zero] at h3
    refine (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t₀ (hasDerivAt_pi.1 h3 j)).unique
      ((hasDerivAt_const t₀ (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [(Continuous.prodMk_left (u.toFun p)).continuousAt.eventually
      (h.isFlatChart.isOpen.mem_nhds hpU)] with t ht
    exact (h.isFlatChart.mem_range_iff _ ht).1 ⟨m, hm⟩ j
  have h2 := (hγ 0).2 _ (by
    rw [hκ]
    exact ha (fun t => w' t p) (congrFun hw'.2.1 p)
      ((hw'.1.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp) t₀))
  have h3 := congrArg Complex.re h1
  have h4 := congrArg Complex.im h1
  have h5 := congrArg Complex.im h2
  have hb2' (j) : (D (velocity E (fun t => w' t p) t₀) j).im = (b 2 j).re := by
    rw [← hb2, Complex.ofReal_re]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, hb, ha0, hb2'] at h3 h4 h5
  have h6 (k : Fin 3) : (b k 2).re = β 0 * (b k 1).re + γ * (b k 0).re :=
    match k with
    | 0 => by linarith
    | 1 => by linarith
    | 2 => by linarith
  exact false_of_relation hb hli' (β := β 0) (γ := γ) fun k =>
    Complex.ext (by simpa using h6 k) (by simp [hb])

end Motion

end BareCurves
