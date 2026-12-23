/-
Pushing a manifold with corners off a part of its boundary, along the rest of the boundary.
-/
import Canon.Lemmas.Manifold.InwardSpeed

/-!
# Pushes off a face

A push of a manifold with corners is a smooth family of self-maps `Ψ (t, ·)`, `t ∈ [0, ∞)`, which
starts at the identity.  It pushes off a subset `S` of the boundary when every point of `S` starts
with positive speed, measured by a covector `ν x` at each `x ∈ S`; and it runs along a subset `D`
when it maps `D` into itself.  Pushes exist near a point if they exist in the chart, and finitely
many of them are composed to a push near a compact set.

## Main definitions

* `Checks.velocity I Ψ x`: the velocity at time `0` of `t ↦ Ψ (t, x)`.
* `Checks.IsFacePush I S D ν V Ψ`: the family `Ψ` pushes `S ∩ V` off `S`, along `D`.

## Main results

* `Checks.velocity_comp`: velocities add up under composition.
* `Checks.exists_isFacePush_nhds`, `Checks.exists_isFacePush_of_isCompact`.
-/

open scoped Manifold ContDiff Topology
open Set Metric Function Filter Manifold

namespace Checks

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {W : Type*} [TopologicalSpace W] [ChartedSpace H W]

/-- The velocity at time `0` of the curve `t ↦ Ψ (t, x)`, in the chart at its starting point. -/
noncomputable def velocity (Ψ : EuclideanHalfSpace 1 × W → W) (x : W) : E :=
  mfderiv (𝓡∂ 1) I (fun t => Ψ (t, x)) (halfLineMk 0) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))

/-- The maps `Ψ (t, ·) : W → W` *push the subset `V` off `S` along `D`*: `Ψ (t, x)` is smooth in
both variables; `Ψ (0, ·)` is the identity; every `Ψ (t, ·)` maps `D` into itself; and at time `0`
no point `x` of `S` has negative speed with respect to `ν x`, and the points of `V` have positive
speed. -/
structure IsFacePush (S D : Set W) (ν : W → E →L[ℝ] ℝ) (V : Set W)
    (Ψ : EuclideanHalfSpace 1 × W → W) : Prop where
  contMDiff : ContMDiff ((𝓡∂ 1).prod I) I ∞ Ψ
  zero : ∀ x, Ψ (halfLineMk 0, x) = x
  mapsTo : ∀ t, MapsTo (fun x => Ψ (t, x)) D D
  nonneg : ∀ x ∈ S, 0 ≤ ν x (velocity I Ψ x)
  pos : ∀ x ∈ S, x ∈ V → 0 < ν x (velocity I Ψ x)

variable {I}

/-- The velocity of a constant family is zero. -/
theorem velocity_eq_zero {Ψ : EuclideanHalfSpace 1 × W → W} {x : W} (h : ∀ t, Ψ (t, x) = x) :
    velocity I Ψ x = 0 := by
  unfold velocity
  rw [show (fun t => Ψ (t, x)) = fun _ => x from funext h, mfderiv_const]
  rfl

/-- The velocities of two families add up when the families are composed. -/
theorem velocity_comp {Ψ Ψ' : EuclideanHalfSpace 1 × W → W}
    (h : ContMDiff ((𝓡∂ 1).prod I) I ∞ Ψ) (h' : ContMDiff ((𝓡∂ 1).prod I) I ∞ Ψ')
    (h0 : ∀ x, Ψ (halfLineMk 0, x) = x) (h0' : ∀ x, Ψ' (halfLineMk 0, x) = x) (x : W) :
    velocity I (fun p => Ψ' (p.1, Ψ p)) x = velocity I Ψ' x + velocity I Ψ x := by
  set t₀ : EuclideanHalfSpace 1 := halfLineMk 0 with ht₀
  set e₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1 with he₁
  have hγd : MDifferentiableAt (𝓡∂ 1) I (fun t => Ψ (t, x)) t₀ :=
    (h.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
  have hΘd : MDifferentiableAt (𝓡∂ 1) ((𝓡∂ 1).prod I) (fun t => (t, Ψ (t, x))) t₀ :=
    mdifferentiableAt_id.prodMk hγd
  have hΨ'd : ∀ p, MDifferentiableAt ((𝓡∂ 1).prod I) I Ψ' p := fun p =>
    h'.mdifferentiableAt (by simp)
  have key : ∀ y : W, y = x → ∀ w : E,
      (mfderiv ((𝓡∂ 1).prod I) I Ψ' (t₀, y) (e₁, w) : E) = velocity I Ψ' x + w := by
    rintro y rfl w
    have hsplit := mfderiv_prod_eq_add_apply
      (v := ((e₁, w) : TangentSpace ((𝓡∂ 1).prod I) (t₀, y))) (hΨ'd (t₀, y))
    have hid : mfderiv I I (fun z : W => Ψ' (t₀, z)) y =
        ContinuousLinearMap.id ℝ (TangentSpace I y) := by
      rw [show (fun z : W => Ψ' (t₀, z)) = id from funext h0']
      exact mfderiv_id
    exact hsplit.trans (congrArg (fun r : E => velocity I Ψ' y + r) (DFunLike.congr_fun hid w))
  have h1 : mfderiv (𝓡∂ 1) I (Ψ' ∘ fun t => (t, Ψ (t, x))) t₀ =
      (mfderiv ((𝓡∂ 1).prod I) I Ψ' (t₀, Ψ (t₀, x))).comp
        (mfderiv (𝓡∂ 1) ((𝓡∂ 1).prod I) (fun t => (t, Ψ (t, x))) t₀) :=
    mfderiv_comp t₀ (hΨ'd _) hΘd
  have h2 : mfderiv (𝓡∂ 1) ((𝓡∂ 1).prod I) (fun t => (t, Ψ (t, x))) t₀ =
      (mfderiv (𝓡∂ 1) (𝓡∂ 1) id t₀).prod (mfderiv (𝓡∂ 1) I (fun t => Ψ (t, x)) t₀) :=
    mfderiv_prodMk mdifferentiableAt_id hγd
  have h3 : mfderiv (𝓡∂ 1) I (Ψ' ∘ fun t => (t, Ψ (t, x))) t₀ e₁ =
      mfderiv ((𝓡∂ 1).prod I) I Ψ' (t₀, Ψ (t₀, x))
        (e₁, mfderiv (𝓡∂ 1) I (fun t => Ψ (t, x)) t₀ e₁) := by
    rw [h1, h2, mfderiv_id]
    rfl
  exact h3.trans (key _ (h0 x) _)

variable {S D : Set W} {ν : W → E →L[ℝ] ℝ}

/-- The constant family of identity maps pushes the empty set. -/
theorem isFacePush_snd : IsFacePush I S D ν ∅ Prod.snd where
  contMDiff := contMDiff_snd
  zero _ := rfl
  mapsTo _ _ h := h
  nonneg x _ := by rw [velocity_eq_zero fun _ => rfl, map_zero]
  pos _ _ h := absurd h (notMem_empty _)

/-- A push of `V` followed by a push of `V'` is a push of `V ∪ V'`. -/
theorem IsFacePush.comp {V V' : Set W} {Ψ Ψ' : EuclideanHalfSpace 1 × W → W}
    (h : IsFacePush I S D ν V Ψ) (h' : IsFacePush I S D ν V' Ψ') :
    IsFacePush I S D ν (V ∪ V') fun p => Ψ' (p.1, Ψ p) where
  contMDiff := h'.contMDiff.comp (contMDiff_fst.prodMk h.contMDiff)
  zero x := by
    change Ψ' (halfLineMk 0, Ψ (halfLineMk 0, x)) = x
    rw [h.zero, h'.zero]
  mapsTo t _ hx := h'.mapsTo t (h.mapsTo t hx)
  nonneg x hx := by
    rw [velocity_comp h.contMDiff h'.contMDiff h.zero h'.zero, map_add]
    exact add_nonneg (h'.nonneg x hx) (h.nonneg x hx)
  pos x hx hxV := by
    rw [velocity_comp h.contMDiff h'.contMDiff h.zero h'.zero, map_add]
    rcases hxV with hxV | hxV
    · exact add_pos_of_nonneg_of_pos (h'.nonneg x hx) (h.pos x hx hxV)
    · exact add_pos_of_pos_of_nonneg (h'.pos x hx hxV) (h.nonneg x hx)

variable [FiniteDimensional ℝ E] [IsManifold I ∞ W] [T2Space W]

/-- **The local push.**  Let `e` be a vector of length at most one which points into the range of
the model, such that small translations by `e` in the chart at `a` preserve `D`, and such that `e`
has positive speed at the points of `S` near `a`.  Then a neighbourhood of `a` can be pushed off
`S` along `D`: in the chart, by `y ↦ y + (σ(t) r f(y)) e` with a bump function `f` and
`σ(t) = t / (1 + t²)`. -/
theorem exists_isFacePush_nhds (a : W) {e : E} (he : ‖e‖ ≤ 1)
    (hI : ∀ y ∈ range I, ∀ s : ℝ, 0 ≤ s → y + s • e ∈ range I) {δ : ℝ} (hδ : 0 < δ)
    (hD : ∀ y ∈ ball (extChartAt I a a) δ ∩ (extChartAt I a).target, ∀ s ∈ Icc 0 δ,
      (extChartAt I a).symm y ∈ D → (extChartAt I a).symm (y + s • e) ∈ D)
    (hν : ∀ x ∈ (extChartAt I a).source, extChartAt I a x ∈ ball (extChartAt I a a) δ →
      x ∈ S → 0 < ν x (tangentCoordChange I a x x e)) :
    ∃ (V : Set W) (Ψ : EuclideanHalfSpace 1 × W → W),
      IsOpen V ∧ a ∈ V ∧ IsFacePush I S D ν V Ψ := by
  set φ := extChartAt I a with hφ
  set c := φ a with hc
  obtain ⟨ε, hε, hεt⟩ :=
    Metric.mem_nhdsWithin_iff.1 (extChartAt_target_mem_nhdsWithin (I := I) a)
  set r := min ε δ / 3 with hr
  have hr0 : 0 < r := by positivity
  have hrε : 2 * r < ε := by
    have := min_le_left ε δ
    rw [hr]; linarith [lt_min hε hδ]
  have hrδ : r < δ := by
    have := min_le_right ε δ
    rw [hr]; linarith [lt_min hε hδ]
  let f : ContDiffBump c := ⟨r / 2, r, half_pos hr0, half_lt_self hr0⟩
  -- the time profile
  let σ : ℝ → ℝ := fun u => u / (1 + u ^ 2)
  have hden : ∀ u : ℝ, 1 + u ^ 2 ≠ 0 := fun u => by positivity
  have hσ : ContDiff ℝ ∞ σ := contDiff_id.div (contDiff_const.add (contDiff_id.pow 2)) hden
  have hσ0 : σ 0 = 0 := by simp [σ]
  have hσnn : ∀ u, 0 ≤ u → 0 ≤ σ u := fun u hu => div_nonneg hu (by positivity)
  have hσle : ∀ u, 0 ≤ u → σ u ≤ 1 := fun u hu => by
    change u / (1 + u ^ 2) ≤ 1
    rw [div_le_one (by positivity)]
    nlinarith [sq_nonneg (u - 1)]
  -- the damped pushes in the chart
  set K := closedBall c (2 * r) ∩ range I with hK
  have hKc : IsCompact K := (isCompact_closedBall c (2 * r)).inter_right I.isClosed_range
  have hKt : K ⊆ φ.target := fun y hy =>
    hεt ⟨lt_of_le_of_lt (mem_closedBall.1 hy.1) hrε, hy.2⟩
  let G : ℝ × E → E := fun q => q.2 + (σ q.1 * r * f q.2) • e
  have hG : ContDiff ℝ ∞ G := by
    have h1 : ContDiff ℝ ∞ fun q : ℝ × E => σ q.1 * r * f q.2 :=
      ((hσ.comp contDiff_fst).mul contDiff_const).mul (f.contDiff.comp contDiff_snd)
    exact contDiff_snd.add (h1.smul contDiff_const)
  let g : EuclideanHalfSpace 1 × E → E := fun p => G (halfLineCoord p.1, p.2)
  have hg : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ g :=
    hG.contMDiff.comp ((contMDiff_halfLineCoord.comp contMDiff_fst).prodMk_space contMDiff_snd)
  have hs0 : ∀ (t : EuclideanHalfSpace 1) (y : E), 0 ≤ σ (halfLineCoord t) * r * f y :=
    fun t y => mul_nonneg (mul_nonneg (hσnn _ (halfLineCoord_nonneg t)) hr0.le) f.nonneg
  have hsr : ∀ (t : EuclideanHalfSpace 1) (y : E), σ (halfLineCoord t) * r * f y ≤ r :=
    fun t y => by
      have h1 := hσle _ (halfLineCoord_nonneg t)
      have h2 := hσnn _ (halfLineCoord_nonneg t)
      have h3 := f.le_one (x := y)
      have h4 : 0 ≤ f y := f.nonneg
      have h5 : σ (halfLineCoord t) * f y ≤ 1 := mul_le_one₀ h1 h4 h3
      nlinarith
  -- outside the ball of radius `r` nothing moves
  have hfix : ∀ t y, y ∉ ball c r → g (t, y) = y := by
    intro t y hy
    change y + (σ (halfLineCoord t) * r * f y) • e = y
    rw [f.zero_of_le_dist (not_lt.1 hy), mul_zero, zero_smul, add_zero]
  -- inside, the points of the range stay in it, near `c`
  have hmove : ∀ t y, y ∈ range I → y ∈ ball c r →
      g (t, y) ∈ closedBall c (2 * r) ∧ g (t, y) ∈ range I := by
    refine fun t y hyI hy => ⟨?_, hI y hyI _ (hs0 t y)⟩
    change y + (σ (halfLineCoord t) * r * f y) • e ∈ closedBall c (2 * r)
    rw [mem_closedBall, dist_eq_norm, add_sub_right_comm]
    have h2 : ‖y - c‖ < r := by
      rw [← dist_eq_norm]
      exact mem_ball.1 hy
    have h3 : ‖(σ (halfLineCoord t) * r * f y) • e‖ ≤ r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hs0 t y)]
      exact (mul_le_of_le_one_right (hs0 t y) he).trans (hsr t y)
    linarith [norm_add_le (y - c) ((σ (halfLineCoord t) * r * f y) • e)]
  have hid : ∀ t, ∀ y ∈ φ.target, y ∉ K → g (t, y) = y := by
    intro t y hyt hyK
    refine hfix t y fun hy => hyK ⟨?_, extChartAt_target_subset_range (I := I) a hyt⟩
    exact mem_closedBall.2 ((mem_ball.1 hy).le.trans (by linarith))
  have hmap : ∀ t y, y ∈ K → g (t, y) ∈ K := by
    intro t y hy
    by_cases hyb : y ∈ ball c r
    · exact hmove t y hy.2 hyb
    · rw [hfix t y hyb]
      exact hy
  have hmaps : ∀ t y, y ∈ φ.target → g (t, y) ∈ φ.target := by
    intro t y hy
    by_cases hyK : y ∈ K
    · exact hKt (hmap t y hyK)
    · rw [hid t y hy hyK]
      exact hy
  -- the family of maps of the manifold
  set Ψ : EuclideanHalfSpace 1 × W → W := fun p =>
    chartExtend I a K (fun y => g (p.1, y)) p.2 with hΨ
  have hsrc : ∀ t x, x ∈ φ.source → Ψ (t, x) = φ.symm (g (t, φ x)) := fun t x hx =>
    chartExtend_of_mem_source_of_imp hx (hid t _ (φ.map_source hx))
  have hnsrc : ∀ t x, x ∉ φ.source → Ψ (t, x) = x := fun t x hx =>
    chartExtend_of_notMem fun ⟨y, hy, (hyx : φ.symm y = x)⟩ => hx (hyx ▸ φ.map_target (hKt hy))
  have hcoord : ∀ t x, x ∈ φ.source → φ (Ψ (t, x)) = g (t, φ x) := fun t x hx => by
    rw [hsrc t x hx]
    exact φ.right_inv (hmaps t _ (φ.map_source hx))
  have hsmooth : ContMDiff ((𝓡∂ 1).prod I) I ∞ Ψ :=
    contMDiff_chartExtend_of_contMDiff hKc hKt hg hid hmap
  have hzero : ∀ x, Ψ (halfLineMk 0, x) = x := by
    intro x
    by_cases hx : x ∈ φ.source
    · rw [hsrc _ x hx]
      have h0 : g (halfLineMk 0, φ x) = φ x := by
        change φ x + (σ (halfLineCoord (halfLineMk 0)) * r * f (φ x)) • e = φ x
        rw [halfLineCoord_mk_of_nonneg le_rfl, hσ0, zero_mul, zero_mul, zero_smul, add_zero]
      rw [h0, φ.left_inv hx]
    · exact hnsrc _ x hx
  -- the velocity
  have hspeed : ∀ x, x ∈ φ.source →
      velocity I Ψ x = (r * f (φ x)) • tangentCoordChange I a x x e := by
    intro x hx
    set t₀ : EuclideanHalfSpace 1 := halfLineMk 0 with ht₀
    set e₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1 with he₁
    set γ : EuclideanHalfSpace 1 → W := fun t => Ψ (t, x) with hγ
    have hγ0 : γ t₀ = x := hzero x
    have hγd : MDifferentiableAt (𝓡∂ 1) I γ t₀ :=
      (hsmooth.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
    have hγs : γ t₀ ∈ (chartAt H a).source := by
      rw [hγ0, ← extChartAt_source I]
      exact hx
    have hed : MDifferentiableAt I 𝓘(ℝ, E) φ (γ t₀) := mdifferentiableAt_extChartAt hγs
    -- the curve in the chart
    let B : ℝ → E := fun u => φ x + (σ u * r * f (φ x)) • e
    have hB : HasDerivAt B ((r * f (φ x)) • e) 0 := by
      have hσd : HasDerivAt σ 1 0 := by
        have h1 := (hasDerivAt_id' (0 : ℝ)).div
          ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add ((hasDerivAt_id' (0 : ℝ)).pow 2)) (hden 0)
        refine h1.congr_deriv ?_
        simp
      have h2 : HasDerivAt (fun u => σ u * r * f (φ x)) (1 * r * f (φ x)) 0 :=
        (hσd.mul_const r).mul_const (f (φ x))
      have h3 := (h2.smul_const e).const_add (φ x)
      rwa [one_mul] at h3
    have hcomp : (fun t => φ (γ t)) = B ∘ halfLineCoord := funext fun t => hcoord t x hx
    have h1 : mfderiv (𝓡∂ 1) 𝓘(ℝ, E) (φ ∘ γ) t₀ =
        (mfderiv I 𝓘(ℝ, E) φ (γ t₀)).comp (mfderiv (𝓡∂ 1) I γ t₀) := mfderiv_comp t₀ hed hγd
    have h2 : mfderiv (𝓡∂ 1) 𝓘(ℝ, E) (B ∘ halfLineCoord) t₀ =
        (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) B (halfLineCoord t₀)).comp
          (mfderiv (𝓡∂ 1) 𝓘(ℝ) halfLineCoord t₀) :=
      mfderiv_comp t₀ (by
        rw [ht₀, halfLineCoord_mk_of_nonneg le_rfl]
        exact hB.differentiableAt.mdifferentiableAt)
        (hasMFDerivAt_halfLineCoord t₀).mdifferentiableAt
    have h3 : mfderiv I 𝓘(ℝ, E) φ (γ t₀) (mfderiv (𝓡∂ 1) I γ t₀ e₁) = (r * f (φ x)) • e := by
      have h4 : mfderiv (𝓡∂ 1) 𝓘(ℝ, E) (φ ∘ γ) t₀ e₁ =
          mfderiv (𝓡∂ 1) 𝓘(ℝ, E) (B ∘ halfLineCoord) t₀ e₁ :=
        congrArg (fun F => mfderiv (𝓡∂ 1) 𝓘(ℝ, E) F t₀ e₁) hcomp
      rw [h1, h2, (hasMFDerivAt_halfLineCoord t₀).mfderiv, mfderiv_eq_fderiv] at h4
      refine h4.trans ?_
      change fderiv ℝ B (halfLineCoord t₀) (e₁ 0) = _
      rw [ht₀, halfLineCoord_mk_of_nonneg le_rfl, he₁]
      simp only [PiLp.single_apply, if_true]
      rw [hB.hasFDerivAt.fderiv]
      simp
    have h5 : mfderiv I 𝓘(ℝ, E) φ (γ t₀) = tangentCoordChange I (γ t₀) a (γ t₀) :=
      ((hasMFDerivAt_extChartAt hγs).mfderiv).trans (mfderiv_chartAt_eq_tangentCoordChange hγs)
    rw [h5] at h3
    have h3x : tangentCoordChange I x a x (mfderiv (𝓡∂ 1) I γ t₀ e₁) = (r * f (φ x)) • e := by
      have h3' := h3
      rw [hγ0] at h3'
      exact h3'
    have hxx : x ∈ (extChartAt I x).source := mem_extChartAt_source x
    have h7 := tangentCoordChange_comp (I := I) (w := x) (x := a) (y := x) (z := x)
      (v := (mfderiv (𝓡∂ 1) I γ t₀ e₁ : E)) ⟨⟨hxx, hx⟩, hxx⟩
    rw [h3x, map_smul] at h7
    exact (h7.trans (tangentCoordChange_self hxx)).symm
  refine ⟨φ.source ∩ φ ⁻¹' ball c r, Ψ, isOpen_extChartAt_preimage' a isOpen_ball,
    ⟨mem_extChartAt_source a, mem_ball_self hr0⟩, hsmooth, hzero, ?_, ?_, ?_⟩
  · -- the subset `D` is preserved
    intro t x hxD
    change Ψ (t, x) ∈ D
    by_cases hx : x ∈ φ.source
    · rw [hsrc t x hx]
      by_cases hxb : φ x ∈ ball c r
      · refine hD _ ⟨ball_subset_ball hrδ.le hxb, φ.map_source hx⟩ _
          ⟨hs0 t _, (hsr t _).trans hrδ.le⟩ ?_
        rwa [φ.left_inv hx]
      · rwa [hfix t _ hxb, φ.left_inv hx]
    · rwa [hnsrc t x hx]
  · -- no point of `S` has negative speed
    intro x hxS
    by_cases hx : x ∈ φ.source
    · rw [hspeed x hx, map_smul]
      by_cases hxb : φ x ∈ ball c r
      · exact smul_nonneg (mul_nonneg hr0.le f.nonneg)
          (hν x hx (ball_subset_ball hrδ.le hxb) hxS).le
      · rw [f.zero_of_le_dist (not_lt.1 hxb), mul_zero, zero_smul]
    · rw [velocity_eq_zero fun t => hnsrc t x hx, map_zero]
  · -- the points of the neighbourhood have positive speed
    intro x hxS hx
    rw [hspeed x hx.1, map_smul]
    exact smul_pos (mul_pos hr0 (f.pos_of_mem_ball hx.2))
      (hν x hx.1 (ball_subset_ball hrδ.le hx.2) hxS)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ W] [T2Space W] in
/-- **Pushing a compact set.**  If every point of the compact set `C` has a neighbourhood which
can be pushed off `S` along `D`, then so has `C`. -/
theorem exists_isFacePush_of_isCompact {C : Set W} (hC : IsCompact C)
    (h : ∀ a ∈ C, ∃ (V : Set W) (Ψ : EuclideanHalfSpace 1 × W → W),
      IsOpen V ∧ a ∈ V ∧ IsFacePush I S D ν V Ψ) :
    ∃ Ψ : EuclideanHalfSpace 1 × W → W, IsFacePush I S D ν C Ψ := by
  have key : ∃ (V : Set W) (Ψ : EuclideanHalfSpace 1 × W → W), C ⊆ V ∧ IsFacePush I S D ν V Ψ := by
    refine hC.induction_on (p := fun C => ∃ (V : Set W) (Ψ : EuclideanHalfSpace 1 × W → W),
      C ⊆ V ∧ IsFacePush I S D ν V Ψ) ⟨∅, _, Subset.rfl, isFacePush_snd⟩ ?_ ?_ ?_
    · rintro s t hst ⟨V, Ψ, hV, hΨ⟩
      exact ⟨V, Ψ, hst.trans hV, hΨ⟩
    · rintro s t ⟨V, Ψ, hV, hΨ⟩ ⟨V', Ψ', hV', hΨ'⟩
      exact ⟨_, _, union_subset_union hV hV', hΨ.comp hΨ'⟩
    · intro a ha
      obtain ⟨V, Ψ, hVo, haV, hΨ⟩ := h a ha
      exact ⟨V, mem_nhdsWithin_of_mem_nhds (hVo.mem_nhds haV), V, Ψ, Subset.rfl, hΨ⟩
  obtain ⟨V, Ψ, hV, hΨ⟩ := key
  exact ⟨Ψ, hΨ.contMDiff, hΨ.zero, hΨ.mapsTo, hΨ.nonneg, fun x hx hxC => hΨ.pos x hx (hV hxC)⟩

end Checks
