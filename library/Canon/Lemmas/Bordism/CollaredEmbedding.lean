/-
Embeddings of a two-dimensional bordism in `E × ℝ` with collared height: making the height a
Morse function with distinct critical values by a vertical move.
-/
import Canon.Lemmas.Bordism.MorseAdapted
import Canon.Lemmas.Bordism.MorseChart
import Canon.Lemmas.Bordism.MorseExistence
import Canon.Lemmas.Manifold.CriticalValueBumps

/-!
# Embedded bordisms with generic height

The second coordinate of `E × ℝ` is the height.  A two-dimensional bordism `W` embedded in
`E × ℝ`, its ends at the heights `a` and `b` and the rest strictly between them, can be moved along
the vertical lines, away from its ends, so that its height becomes a Morse function with pairwise
different critical values.

## Main definitions

* `BordismB.IsCollaredEmbedding W f a b`: the map `f` is a smooth injective immersion of the
  bordism `W` in `E × ℝ` whose height is `a + s` at the point of the in-collar at distance `s`
  from the incoming end and `b - s` at the point of the out-collar at distance `s` from the
  outgoing end, for small `s`, and lies strictly between `a` and `b` off the boundary.

## Main results

* `BordismB.IsCollaredEmbedding.vertical`: a map of `E × ℝ` that moves the points along the vertical
  lines, increasingly on each line through the surface, and fixes the heights near `a` and `b`,
  carries a collared embedding to a collared embedding.
* `BordismB.IsCollaredEmbedding.exists_isMorseOn`: a collared embedding can be moved vertically,
  away from the ends, to one whose height is a Morse function.
* `BordismB.IsCollaredEmbedding.exists_injOn_criticalSet`: a collared embedding with Morse height
  can be moved vertically, away from the ends, to one whose height is a Morse function with
  pairwise different critical values, by moves that are constant near each critical point.
* `BordismB.IsCollaredEmbedding.exists_adaptedMorseFunction`: a collared embedding with heights in
  `[0, 1]` can be moved vertically, away from the ends, to one whose height is an adapted Morse
  function.
-/

open Set Filter
open scoped ContDiff Topology Manifold

noncomputable section

namespace BordismB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M N : ClosedOrientedManifold 1} {W : BordismB M N} {f : W.carrier → E × ℝ} {a b : ℝ}

/-- The map `f` is an embedding of the two-dimensional bordism `W` in `E × ℝ` with collared
height between `a` and `b`: it is a smooth injective immersion, its second coordinate, the
height, is `a + s` at the point `W.inCollar (s, x)` and `b - s` at the point `W.outCollar (s, y)`
for small `s`, and the height lies strictly between `a` and `b` off the boundary. -/
structure IsCollaredEmbedding (W : BordismB M N) (f : W.carrier → E × ℝ) (a b : ℝ) : Prop where
  /-- The map is smooth. -/
  contMDiff : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E × ℝ) ∞ f
  /-- The map is injective. -/
  injective : Function.Injective f
  /-- The map is an immersion. -/
  injective_mfderiv : ∀ x, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E × ℝ) f x)
  /-- The interval of heights is not reduced to a point. -/
  lt : a < b
  /-- Near the incoming end the height is the collar coordinate, shifted by `a`. -/
  inCollar : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
    (f (W.inCollar p)).2 = a + p.1.1 0
  /-- Near the outgoing end the height is `b` minus the collar coordinate. -/
  outCollar : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
    (f (W.outCollar p)).2 = b - p.1.1 0
  /-- Off the boundary the height lies strictly between `a` and `b`. -/
  mem_Ioo : ∀ x, x ∉ (𝓡∂ 2).boundary W.carrier → (f x).2 ∈ Ioo a b

namespace IsCollaredEmbedding

/-- The height of a collared embedding is smooth. -/
theorem contMDiff_height (h : IsCollaredEmbedding W f a b) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ fun x => (f x).2 :=
  (ContinuousLinearMap.snd ℝ E ℝ).contMDiff.comp h.contMDiff

/-- The height of a collared embedding whose critical points are nondegenerate is a Morse
function normalised along the collars. -/
theorem isMorseOn (h : IsCollaredEmbedding W f a b)
    (hnd : ∀ x, Manifold.IsCriticalPoint (𝓡∂ 2) (fun y => (f y).2) x →
      Manifold.IsNondegenerateCriticalPointB (𝓡∂ 2) (fun y => (f y).2) x) :
    IsMorseOn W (fun x => (f x).2) a b :=
  ⟨h.contMDiff_height, h.lt, h.inCollar, h.outCollar, h.mem_Ioo, hnd⟩

/-- The two collar normalisations of a collared embedding hold on collars of a common width. -/
theorem exists_collar (h : IsCollaredEmbedding W f a b) :
    ∃ t : ℝ, 0 < t ∧
      (∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < t →
        (f (W.inCollar p)).2 = a + p.1.1 0) ∧
      ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < t →
        (f (W.outCollar p)).2 = b - p.1.1 0 := by
  obtain ⟨ε₁, hε₁, h₁⟩ := h.inCollar
  obtain ⟨ε₂, hε₂, h₂⟩ := h.outCollar
  exact ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun p hp => h₁ p (hp.trans_le (min_le_left _ _)),
    fun p hp => h₂ p (hp.trans_le (min_le_right _ _))⟩

/-- A collared embedding carries the boundary to the heights `a` and `b`. -/
theorem height_eq_of_mem_boundary (h : IsCollaredEmbedding W f a b) {x : W.carrier}
    (hx : x ∈ (𝓡∂ 2).boundary W.carrier) : (f x).2 = a ∨ (f x).2 = b := by
  obtain ⟨t, ht, hin, hout⟩ := h.exists_collar
  rw [W.boundary_eq] at hx
  rcases hx with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
  · have hp0 : p.1.1 0 = 0 := hp
    exact Or.inl (by rw [hin p (by rw [hp0]; exact ht), hp0, add_zero])
  · have hp0 : p.1.1 0 = 0 := hp
    exact Or.inr (by rw [hout p (by rw [hp0]; exact ht), hp0, sub_zero])

/-- Away from a collar neighbourhood of the boundary, the heights of a collared embedding stay
away from `a` and `b`. -/
theorem exists_height_bounds (h : IsCollaredEmbedding W f a b) {t : ℝ} (ht : 0 < t) :
    ∃ η : ℝ, 0 < η ∧ ∀ x, x ∉ W.collarNhd t → a + η ≤ (f x).2 ∧ (f x).2 ≤ b - η := by
  have hK : IsCompact (W.collarNhd t)ᶜ := (W.isOpen_collarNhd t).isClosed_compl.isCompact
  have hc : Continuous fun x => min ((f x).2 - a) (b - (f x).2) :=
    (h.contMDiff_height.continuous.sub continuous_const).min
      (continuous_const.sub h.contMDiff_height.continuous)
  obtain ⟨η, hη, hle⟩ := hK.exists_forall_le' hc.continuousOn (a := 0) fun x hx => by
    have hxb : x ∉ (𝓡∂ 2).boundary W.carrier := fun hb => hx (W.boundary_subset_collarNhd ht hb)
    have := h.mem_Ioo x hxb
    exact lt_min (sub_pos.2 this.1) (sub_pos.2 this.2)
  refine ⟨η, hη, fun x hx => ?_⟩
  have h1 := hle x hx
  have h2 := min_le_left ((f x).2 - a) (b - (f x).2)
  have h3 := min_le_right ((f x).2 - a) (b - (f x).2)
  constructor <;> linarith

/-- **Vertical moves of a collared embedding.**  Let `σ` be a smooth function on `E × ℝ` that
vanishes at the heights up to `a + δ` and from `b - δ` on, on the vertical lines through the
points of the surface, and such that `s ↦ s + σ (x, s)` has positive derivative on these lines.
Then `y ↦ ((f y).1, (f y).2 + σ (f y))` is again a collared embedding between `a` and `b`, and it
agrees with `f` on a collar neighbourhood of the boundary. -/
theorem vertical (h : IsCollaredEmbedding W f a b) {σ : E × ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (hpos : ∀ y s, 0 < 1 + fderiv ℝ σ ((f y).1, s) (0, 1)) {δ : ℝ} (hδ : 0 < δ)
    (hlow : ∀ y s, s ≤ a + δ → σ ((f y).1, s) = 0)
    (hhigh : ∀ y s, b - δ ≤ s → σ ((f y).1, s) = 0) :
    IsCollaredEmbedding W (fun y => ((f y).1, (f y).2 + σ (f y))) a b ∧
      ∃ t : ℝ, 0 < t ∧ ∀ y ∈ W.collarNhd t, ((f y).1, (f y).2 + σ (f y)) = f y := by
  have hσd : Differentiable ℝ σ := hσ.differentiable (by simp)
  obtain ⟨t, ht, hin, hout⟩ := h.exists_collar
  have hin' : ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < min t δ →
      σ (f (W.inCollar p)) = 0 := fun p hp => by
    have h1 := hin p (hp.trans_le (min_le_left _ _))
    have h2 := hlow (W.inCollar p) (f (W.inCollar p)).2
      (by rw [h1]; linarith [hp.trans_le (min_le_right t δ)])
    rwa [Prod.mk.eta] at h2
  have hout' : ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < min t δ →
      σ (f (W.outCollar p)) = 0 := fun p hp => by
    have h1 := hout p (hp.trans_le (min_le_left _ _))
    have h2 := hhigh (W.outCollar p) (f (W.outCollar p)).2
      (by rw [h1]; linarith [hp.trans_le (min_le_right t δ)])
    rwa [Prod.mk.eta] at h2
  refine ⟨⟨?_, VerticalShear.injective_comp h.injective hσd hpos, fun x => ?_, h.lt,
    ⟨min t δ, lt_min ht hδ, fun p hp => ?_⟩, ⟨min t δ, lt_min ht hδ, fun p hp => ?_⟩,
    fun x hx => ?_⟩, min t δ, lt_min ht hδ, ?_⟩
  · exact (contDiff_fst.prodMk (contDiff_snd.add hσ)).contMDiff.comp h.contMDiff
  · refine Manifold.injective_mfderiv_vertical ((h.contMDiff x).mdifferentiableAt (by simp))
      (h.injective_mfderiv x) (hσd (f x)) (ne_of_gt ?_)
    have := hpos x (f x).2
    rwa [Prod.mk.eta] at this
  · show (f (W.inCollar p)).2 + σ (f (W.inCollar p)) = a + p.1.1 0
    rw [hin' p hp, add_zero, hin p (hp.trans_le (min_le_left _ _))]
  · show (f (W.outCollar p)).2 + σ (f (W.outCollar p)) = b - p.1.1 0
    rw [hout' p hp, add_zero, hout p (hp.trans_le (min_le_left _ _))]
  · have hmono := VerticalShear.strictMono_vertical hσd (f x).1 (hpos x)
    have hab := h.mem_Ioo x hx
    have h1 := hmono hab.1
    have h2 := hmono hab.2
    simp only [Prod.mk.eta] at h1 h2
    rw [hlow x a (by linarith), add_zero] at h1
    rw [hhigh x b (by linarith), add_zero] at h2
    exact ⟨h1, h2⟩
  · rintro y (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · rw [hin' p hp, add_zero]
    · rw [hout' p hp, add_zero]

variable [FiniteDimensional ℝ E]

/-- **The height of an embedded bordism can be made a Morse function.**  A collared embedding of
a two-dimensional bordism in `E × ℝ` can be moved along the vertical lines, keeping a collar
neighbourhood of the boundary fixed, to a collared embedding whose height is a Morse function: a
generic small linear shear, cut off near the two ends, does it. -/
theorem exists_isMorseOn (h : IsCollaredEmbedding W f a b) :
    ∃ f' : W.carrier → E × ℝ, IsCollaredEmbedding W f' a b ∧ (∀ x, (f' x).1 = (f x).1) ∧
      (∃ t : ℝ, 0 < t ∧ ∀ x ∈ W.collarNhd t, f' x = f x) ∧
      IsMorseOn W (fun x => (f' x).2) a b := by
  obtain ⟨t, ht, hin, hout⟩ := h.exists_collar
  obtain ⟨η, hη, hbd⟩ := h.exists_height_bounds ht
  obtain ⟨β, hβ, hβ0, hβ1, hβ2, C, hC⟩ := VerticalShear.exists_cutoff a b (δ := η / 4)
    (by positivity)
  have hβd : Differentiable ℝ β := hβ.differentiable (by simp)
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ x, ‖(f x).1‖ ≤ R := by
    have hc : Continuous fun x => ‖(f x).1‖ := (continuous_fst.comp h.contMDiff.continuous).norm
    obtain ⟨R, hR⟩ := (isCompact_range hc).bddAbove
    exact ⟨R, fun x => hR (mem_range_self x)⟩
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  -- the critical points of the height lie where the cutoff is one, in the interior
  have hcrit : ∀ x, Manifold.IsCriticalPoint (𝓡∂ 2) (fun y => (f y).2) x →
      β =ᶠ[𝓝 (f x).2] 1 := by
    intro x hx
    have hx' : x ∉ W.collarNhd t := fun hmem =>
      W.not_isCriticalPoint_of_mem_collarNhd (f := fun y => (f y).2) hin hout hmem hx
    obtain ⟨h1, h2⟩ := hbd x hx'
    filter_upwards [Ioo_mem_nhds (show a + 2 * (η / 4) < (f x).2 by linarith)
      (show (f x).2 < b - 2 * (η / 4) by linarith)] with s hs
    exact hβ2 s hs.1.le hs.2.le
  have hint : ∀ x, β =ᶠ[𝓝 (f x).2] 1 → (𝓡∂ 2).IsInteriorPoint x ∧
      Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E × ℝ) f x) := by
    intro x hx
    refine ⟨((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint x).resolve_right fun hb => ?_,
      h.injective_mfderiv x⟩
    have h1 : β (f x).2 = 1 := hx.self_of_nhds
    rcases h.height_eq_of_mem_boundary hb with h2 | h2
    · rw [h2, hβ0 a (by linarith)] at h1
      exact zero_ne_one h1
    · rw [h2, hβ1 b (by linarith)] at h1
      exact zero_ne_one h1
  -- a generic small functional
  obtain ⟨ℓ, hℓ, hgood⟩ := Manifold.exists_norm_lt_forall_isNondegenerateCriticalPoint_shear
    h.contMDiff hβ hcrit hint (ε := 1 / (C * (|R| + 1) + 1)) (by positivity)
  have hℓ' : ‖ℓ‖ * (C * (|R| + 1)) < 1 := by
    have h2 : 0 ≤ C * (|R| + 1) := by positivity
    calc ‖ℓ‖ * (C * (|R| + 1)) ≤ 1 / (C * (|R| + 1) + 1) * (C * (|R| + 1)) :=
          mul_le_mul_of_nonneg_right hℓ.le h2
      _ < 1 := by
          rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
          linarith
  -- the vertical move
  have hσ : ContDiff ℝ ∞ fun z : E × ℝ => β z.2 * ℓ z.1 :=
    (hβ.comp contDiff_snd).mul (ℓ.contDiff.comp contDiff_fst)
  obtain ⟨h', hfix⟩ := h.vertical hσ (δ := η / 4)
    (fun y s => by
      rw [VerticalShear.fderiv_shearFun hβd ℓ]
      have := abs_lt.1 (VerticalShear.abs_deriv_mul_lt_one hC hℓ'
        ((hR y).trans ((le_abs_self R).trans (by linarith))) s)
      linarith [this.1])
    (by positivity) (fun y s hs => by simp [hβ0 s hs]) (fun y s hs => by simp [hβ1 s hs])
  exact ⟨_, h', fun x => rfl, hfix, h'.isMorseOn fun x hx => (hgood x hx).2⟩

/-- **The critical values of an embedded bordism can be made distinct.**  A collared embedding
of a two-dimensional bordism in `E × ℝ` whose height is a Morse function can be moved along the
vertical lines, keeping a collar neighbourhood of the boundary fixed, to a collared embedding
whose height is a Morse function with pairwise different critical values: small vertical bumps
around the critical points do it.  The new critical points are critical for the old height, which
differs from the new one by a constant near each of them. -/
theorem exists_injOn_criticalSet (h : IsCollaredEmbedding W f a b)
    (hM : IsMorseOn W (fun x => (f x).2) a b) :
    ∃ f' : W.carrier → E × ℝ, IsCollaredEmbedding W f' a b ∧ (∀ x, (f' x).1 = (f x).1) ∧
      (∃ t : ℝ, 0 < t ∧ ∀ x ∈ W.collarNhd t, f' x = f x) ∧
      IsMorseOn W (fun x => (f' x).2) a b ∧
      InjOn (fun x => (f' x).2) (criticalSet W fun x => (f' x).2) ∧
      ∀ x ∈ criticalSet W (fun y => (f' y).2), x ∈ criticalSet W (fun y => (f y).2) ∧
        ∃ c : ℝ, ∀ᶠ y in 𝓝 x, (f' y).2 = (f y).2 + c := by
  classical
  have hfin := hM.finite_criticalSet
  have hS : ∀ x, Manifold.IsCriticalPoint (𝓡∂ 2) (fun y => (f y).2) x ↔ x ∈ hfin.toFinset :=
    fun x => by
      rw [Set.Finite.mem_toFinset]
      rfl
  have hSint : ∀ x ∈ hfin.toFinset, x ∉ (𝓡∂ 2).boundary W.carrier := fun x hx =>
    hM.not_mem_boundary_of_mem_criticalSet ((hS x).2 hx)
  -- the critical heights are away from `a` and `b`
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ hfin.toFinset, a + δ < (f x).2 ∧ (f x).2 < b - δ := by
    obtain ⟨r, hr, hr'⟩ := NormalBand.exists_pos_forall_le
      (fun p : hfin.toFinset => min ((f p).2 - a) (b - (f p).2)) fun p =>
        lt_min (sub_pos.2 (h.mem_Ioo p (hSint p p.2)).1) (sub_pos.2 (h.mem_Ioo p (hSint p p.2)).2)
    refine ⟨r / 2, by positivity, fun x hx => ?_⟩
    have h1 := hr' ⟨x, hx⟩
    have h2 := min_le_left ((f x).2 - a) (b - (f x).2)
    have h3 := min_le_right ((f x).2 - a) (b - (f x).2)
    constructor <;> linarith
  obtain ⟨σ, hσ, hσa, hσb, hσd, hσS, hσc, hσinj⟩ := Manifold.exists_bump_injOn_criticalPoints
    h.contMDiff hS h.injective.injOn hδ' (ε := 1 / 2) (by norm_num)
  obtain ⟨h', hfix⟩ := h.vertical hσ (δ := δ)
    (fun y s => by
      have h1 := (fderiv ℝ σ ((f y).1, s)).le_opNorm (0, 1)
      have hn : ‖((0 : E), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
      rw [hn, mul_one, Real.norm_eq_abs] at h1
      linarith [(abs_le.1 (h1.trans (hσd _))).1])
    hδ (fun y s hs => hσa _ hs) (fun y s hs => hσb _ hs)
  have hM' : IsMorseOn W (fun x => (f x).2 + σ (f x)) a b := h'.isMorseOn fun x hx => by
    have hxS : x ∈ hfin.toFinset := (hσS x).1 hx
    obtain ⟨c, hc⟩ := hσc x hxS
    have hxi : (𝓡∂ 2).IsInteriorPoint x :=
      ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint x).resolve_right (hSint x hxS)
    refine (Manifold.isNondegenerateCriticalPoint_congr_add_const (c := c) hxi
      ((h.contMDiff_height x).of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))) ?_).2
      (hM.nondegenerate x ((hS x).2 hxS))
    filter_upwards [hc] with y hy
    rw [hy]
  refine ⟨_, h', fun x => rfl, hfix, hM', fun x hx y hy hxy => ?_, fun x hx => ?_⟩
  · exact hσinj ((hσS x).1 hx) ((hσS y).1 hy) hxy
  · obtain ⟨c, hc⟩ := hσc x ((hσS x).1 hx)
    exact ⟨(hS x).2 ((hσS x).1 hx), c, hc.mono fun y hy => by rw [hy]⟩

/-- **Generic height of an embedded bordism.**  A collared embedding of a two-dimensional bordism
in `E × ℝ` can be moved along the vertical lines, keeping a collar neighbourhood of the boundary
fixed, to a collared embedding whose height is a Morse function with pairwise different critical
values. -/
theorem exists_isMorseOn_injOn (h : IsCollaredEmbedding W f a b) :
    ∃ f' : W.carrier → E × ℝ, IsCollaredEmbedding W f' a b ∧ (∀ x, (f' x).1 = (f x).1) ∧
      (∃ t : ℝ, 0 < t ∧ ∀ x ∈ W.collarNhd t, f' x = f x) ∧
      IsMorseOn W (fun x => (f' x).2) a b ∧
      InjOn (fun x => (f' x).2) (criticalSet W fun x => (f' x).2) := by
  obtain ⟨f₁, h₁, hx₁, ⟨t₁, ht₁, hfix₁⟩, hM₁⟩ := h.exists_isMorseOn
  obtain ⟨f₂, h₂, hx₂, ⟨t₂, ht₂, hfix₂⟩, hM₂, hinj, -⟩ := h₁.exists_injOn_criticalSet hM₁
  refine ⟨f₂, h₂, fun x => (hx₂ x).trans (hx₁ x), ⟨min t₁ t₂, lt_min ht₁ ht₂, fun x hx => ?_⟩,
    hM₂, hinj⟩
  have hsub : ∀ {s : ℝ}, min t₁ t₂ ≤ s → x ∈ W.collarNhd s := fun {s} hs =>
    union_subset_union (image_mono fun p hp => lt_of_lt_of_le (show p.1.1 0 < min t₁ t₂ from hp) hs)
      (image_mono fun p hp => lt_of_lt_of_le (show p.1.1 0 < min t₁ t₂ from hp) hs) hx
  rw [hfix₂ x (hsub (min_le_right _ _)), hfix₁ x (hsub (min_le_left _ _))]

/-- **The height of an embedded bordism can be made an adapted Morse function.**  A collared
embedding between the heights `0` and `1` of a two-dimensional bordism in `E × ℝ` can be moved
along the vertical lines, keeping a collar neighbourhood of the boundary fixed, to a collared
embedding whose height is a Morse function adapted to the bordism. -/
theorem exists_adaptedMorseFunction (h : IsCollaredEmbedding W f 0 1) :
    ∃ f' : W.carrier → E × ℝ, IsCollaredEmbedding W f' 0 1 ∧ (∀ x, (f' x).1 = (f x).1) ∧
      (∃ t : ℝ, 0 < t ∧ ∀ x ∈ W.collarNhd t, f' x = f x) ∧
      ∃ g : AdaptedMorseFunction W, g.toFun = fun x => (f' x).2 := by
  obtain ⟨f', h', hx, hfix, hM, hinj⟩ := h.exists_isMorseOn_injOn
  exact ⟨f', h', hx, hfix, hM.exists_adaptedMorseFunction hinj⟩

end IsCollaredEmbedding

end BordismB
