import Canon.Lemmas.ComplementaryLemmas.IsotopyTrace.FlatCurve
import Canon.Lemmas.ComplementaryLemmas.IsotopyTrace.Hypersurface
import Canon.Topology.Knot.Khovanov.BarNatan

/-!
# The surface swept out by a flat tangle whose heights are moved

An increasing change of the height that fixes the heights `0` and `1` carries a flat tangle to a
flat tangle. A smooth motion of the heights that rests near its beginning and its end sweeps out a
cobordism from the flat tangle to the moved one.

## Main definitions

* `ComplementaryLemmas.IsotopyTrace.IsHeightMotion φ`: a smooth motion of the heights.
* `ComplementaryLemmas.IsotopyTrace.swept φ T`: the surface that the set `T` sweeps out.

## Main results

* `ComplementaryLemmas.IsotopyTrace.isFlatTangle_slice_swept`: its slices are flat tangles.
* `ComplementaryLemmas.IsotopyTrace.exists_cobordism_swept`: it is a cobordism.
-/

open Set Filter Topology
open scoped ContDiff

namespace ComplementaryLemmas.IsotopyTrace

open FlatTangle

/-- A smooth motion `φ` of the heights: at every time `s` the map `φ s` is increasing and fixes the
heights `0` and `1`, and the motion begins with the identity. -/
structure IsHeightMotion (φ : ℝ → ℝ → ℝ) : Prop where
  /-- The motion is smooth in the time and the height. -/
  contDiff : ContDiff ℝ ∞ (Function.uncurry φ)
  /-- At every time the map has a positive derivative. -/
  deriv_pos (s y : ℝ) : 0 < deriv (φ s) y
  /-- The two boundary heights are fixed. -/
  apply_ends (s : ℝ) : φ s 0 = 0 ∧ φ s 1 = 1
  /-- The motion begins with the identity. -/
  zero_apply (y : ℝ) : φ 0 y = y

/-- The surface that a set `T` in the plane sweeps out when its heights are moved by `φ`, from the
time `0` to the time `1`. -/
def swept (φ : ℝ → ℝ → ℝ) (T : Set (ℝ × ℝ)) : Set ((ℝ × ℝ) × ℝ) :=
  {p | p.2 ∈ Icc 0 1 ∧ ∃ y, (p.1.1, y) ∈ T ∧ p.1.2 = φ p.2 y}

variable {m n : ℕ}

section Heights

variable {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hf' : ∀ y, 0 < deriv f y) (h₀ : f 0 = 0) (h₁ : f 1 = 1)
include hf' h₀ h₁

/-- An increasing change of the height that fixes `0` and `1` keeps the open strip. -/
theorem apply_mem_Ioo_iff {y : ℝ} : f y ∈ Ioo (0 : ℝ) 1 ↔ y ∈ Ioo (0 : ℝ) 1 := by
  have h := strictMono_of_deriv_pos hf'
  have ha := h.lt_iff_lt (a := 0) (b := y)
  have hb := h.lt_iff_lt (a := y) (b := 1)
  rw [h₀] at ha
  rw [h₁] at hb
  exact and_congr ha hb

include hf in
/-- An increasing change of the height that fixes `0` and `1` carries a flat tangle to a flat
tangle. -/
theorem isFlatTangle_image_heights {T : Set (ℝ × ℝ)} (hT : IsFlatTangle m n T) :
    IsFlatTangle m n ((fun x => (x.1, f x.2)) '' T) := by
  obtain ⟨p, rfl⟩ := hT
  have hmono := strictMono_of_deriv_pos hf'
  have hinj : Function.Injective fun x : ℝ × ℝ => (x.1, f x.2) := fun x y h =>
    Prod.ext (Prod.ext_iff.1 h).1 (hmono.injective (Prod.ext_iff.1 h).2)
  have hsm {c : ℝ → ℝ × ℝ} (hc : ContDiff ℝ ∞ c) : ContDiff ℝ ∞ fun s => ((c s).1, f (c s).2) :=
    hc.fst.prodMk (hf.comp hc.snd)
  have hd {c : ℝ → ℝ × ℝ} (hc : ContDiff ℝ ∞ c) {s : ℝ}
      (h : deriv (fun s => (c s).1) s ≠ 0 ∨ deriv (fun s => (c s).2) s ≠ 0) :
      deriv (fun s => (c s).1) s ≠ 0 ∨ deriv (fun s => f (c s).2) s ≠ 0 := by
    refine h.imp_right fun h => ?_
    have h' := (((hf.differentiable (by simp)) (c s).2).hasDerivAt.comp s
      ((hc.snd.differentiable (by simp)) s).hasDerivAt).deriv
    exact h'.trans_ne (mul_ne_zero (hf' _).ne' h)
  have hfix {x : ℝ × ℝ} (hx : x ∈ markedPoints m n) : (x.1, f x.2) = x := by
    obtain ⟨k, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := hx
    · simp [h₀]
    · simp [h₁]
  let q : FlatTangleEmbedding m n :=
    { nA := p.nA
      nL := p.nL
      arc := fun i s => ((p.arc i s).1, f (p.arc i s).2)
      loop := fun j s => ((p.loop j s).1, f (p.loop j s).2)
      smooth_arc := fun i => hsm (p.smooth_arc i)
      smooth_loop := fun j => hsm (p.smooth_loop j)
      periodic := fun j s => by
        change ((p.loop j (s + 1)).1, f (p.loop j (s + 1)).2) = _
        rw [p.periodic j s]
      immersion_arc := fun i s hs => hd (p.smooth_arc i) (p.immersion_arc i s hs)
      immersion_loop := fun j s => hd (p.smooth_loop j) (p.immersion_loop j s)
      arc_inj := fun i i' s hs s' hs' h => p.arc_inj i i' s hs s' hs' (hinj h)
      loop_inj := fun j j' s s' h => p.loop_inj j j' s s' (hinj h)
      arc_ne_loop := fun i j s hs s' h => p.arc_ne_loop i j s hs s' (hinj h)
      arc_mem := fun i s hs => (apply_mem_Ioo_iff hf' h₀ h₁).2 (p.arc_mem i s hs)
      loop_mem := fun j s => (apply_mem_Ioo_iff hf' h₀ h₁).2 (p.loop_mem j s)
      ends := fun x => by
        have h (i : Fin p.nA) : ((p.arc i 0).1, f (p.arc i 0).2) = p.arc i 0 ∧
            ((p.arc i 1).1, f (p.arc i 1).2) = p.arc i 1 :=
          ⟨hfix ((p.ends _).2 ⟨i, Or.inl rfl⟩), hfix ((p.ends _).2 ⟨i, Or.inr rfl⟩)⟩
        simp only [(h _).1, (h _).2]
        exact p.ends x
      vertical := fun i => p.vertical i }
  refine ⟨q, ?_⟩
  change (⋃ i, (fun s => ((p.arc i s).1, f (p.arc i s).2)) '' Icc 0 1) ∪
    ⋃ j, range (fun s => ((p.loop j s).1, f (p.loop j s).2)) = _
  rw [FlatTangleEmbedding.image, image_union, image_iUnion, image_iUnion]
  simp only [image_image, ← range_comp]
  rfl

end Heights

variable {φ : ℝ → ℝ → ℝ}

namespace IsHeightMotion

variable (hφ : IsHeightMotion φ)
include hφ

/-- At every time the motion is smooth in the height. -/
theorem contDiff_apply (s : ℝ) : ContDiff ℝ ∞ (φ s) :=
  hφ.contDiff.comp (contDiff_const.prodMk contDiff_id)

/-- At every time the motion is increasing. -/
theorem strictMono (s : ℝ) : StrictMono (φ s) :=
  strictMono_of_deriv_pos (hφ.deriv_pos s)

/-- At every time the open strip is kept. -/
theorem apply_mem_Ioo_iff {s y : ℝ} : φ s y ∈ Ioo (0 : ℝ) 1 ↔ y ∈ Ioo (0 : ℝ) 1 :=
  IsotopyTrace.apply_mem_Ioo_iff (hφ.deriv_pos s) (hφ.apply_ends s).1 (hφ.apply_ends s).2

/-- At every time the closed strip is kept. -/
theorem apply_mem_Icc_iff {s y : ℝ} : φ s y ∈ Icc (0 : ℝ) 1 ↔ y ∈ Icc (0 : ℝ) 1 := by
  have ha := (hφ.strictMono s).le_iff_le (a := 0) (b := y)
  have hb := (hφ.strictMono s).le_iff_le (a := y) (b := 1)
  rw [(hφ.apply_ends s).1] at ha
  rw [(hφ.apply_ends s).2] at hb
  exact and_congr ha hb

end IsHeightMotion

/-- The slice of the surface at a time. -/
theorem slice_swept (T : Set (ℝ × ℝ)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    {x | (x, s) ∈ swept φ T} = (fun x => (x.1, φ s x.2)) '' T := by
  ext x
  refine ⟨fun ⟨_, y, hy, h⟩ => ⟨(x.1, y), hy, Prod.ext rfl h.symm⟩, ?_⟩
  rintro ⟨y, hy, rfl⟩
  exact ⟨hs, y.2, hy, rfl⟩

/-- **The slices of the surface are flat tangles.** -/
theorem isFlatTangle_slice_swept (hφ : IsHeightMotion φ) {T : Set (ℝ × ℝ)}
    (hT : IsFlatTangle m n T) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    IsFlatTangle m n {x | (x, s) ∈ swept φ T} := by
  rw [slice_swept T hs]
  exact isFlatTangle_image_heights (hφ.contDiff_apply s) (hφ.deriv_pos s) (hφ.apply_ends s).1
    (hφ.apply_ends s).2 hT

/-- The surface is compact. -/
theorem isCompact_swept (hφ : IsHeightMotion φ) (T : FlatTangle m n) :
    IsCompact (swept φ T.carrier) := by
  have h : swept φ T.carrier =
      (fun q : (ℝ × ℝ) × ℝ => ((q.1.1, φ q.2 q.1.2), q.2)) '' (T.carrier ×ˢ Icc 0 1) := by
    ext ⟨⟨x, y⟩, s⟩
    refine ⟨fun ⟨hs, y', hy', h⟩ => ⟨((x, y'), s), ⟨hy', hs⟩, ?_⟩, ?_⟩
    · exact Prod.ext (Prod.ext rfl h.symm) rfl
    · rintro ⟨⟨⟨x', y'⟩, s'⟩, ⟨hy', hs'⟩, h⟩
      cases h
      exact ⟨hs', y', hy', rfl⟩
  rw [h]
  have hc := hφ.contDiff.continuous
  exact ((isCompact_carrier T).1.prod isCompact_Icc).image
    ((continuous_fst.fst.prodMk (hc.comp (continuous_snd.prodMk continuous_fst.snd))).prodMk
      continuous_snd)

/-- **The surface is smooth.** At its points in the open cube the surface is the zero set of a
smooth function with nonzero differential. -/
theorem exists_equation_swept (hφ : IsHeightMotion φ) (T : FlatTangle m n) {p : (ℝ × ℝ) × ℝ}
    (hp : p ∈ swept φ T.carrier) (hp₁ : p.1.2 ∈ Ioo (0 : ℝ) 1) (hp₂ : p.2 ∈ Ioo (0 : ℝ) 1) :
    ∃ (V : Set ((ℝ × ℝ) × ℝ)) (g : (ℝ × ℝ) × ℝ → ℝ), IsOpen V ∧ p ∈ V ∧ ContDiff ℝ ∞ g ∧
      (∀ q ∈ V, fderiv ℝ g q ≠ 0) ∧ swept φ T.carrier ∩ V = {q ∈ V | g q = 0} := by
  obtain ⟨T, P, rfl⟩ := T
  obtain ⟨⟨x, Y⟩, s₀⟩ := p
  obtain ⟨-, y, hy, rfl : Y = φ s₀ y⟩ := hp
  obtain ⟨c, t₀, hc, hct, hv, hc₁, hc₂⟩ := exists_curve_of_mem_image P hy
    (hφ.apply_mem_Ioo_iff.1 hp₁)
  set v := deriv c t₀
  -- the frame along the curve
  let w : ℝ × ℝ := (-v.2, v.1)
  let B : ℝ × ℝ × ℝ → ℝ × ℝ := fun e => c e.1 + e.2.1 • w
  let G : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ := fun e => (((B e).1, φ e.2.2 (B e).2), e.2.2)
  let e₀ : ℝ × ℝ × ℝ := (t₀, 0, s₀)
  have hBs : ContDiff ℝ ∞ B := (hc.comp contDiff_fst).add (contDiff_snd.fst.smul contDiff_const)
  have hGs : ContDiff ℝ ∞ G :=
    (hBs.fst.prodMk (hφ.contDiff.comp (contDiff_snd.snd.prodMk hBs.snd))).prodMk contDiff_snd.snd
  have hB₀ : B e₀ = (x, y) := by simp [B, e₀, hct]
  have hG₀ : G e₀ = ((x, φ s₀ y), s₀) := by simp [G, hB₀, e₀]
  -- the derivative of the frame
  let π₁ : ℝ × ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let π₂ : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let π₃ : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hB' : HasFDerivAt B (π₁.smulRight v + π₂.smulRight w) e₀ := by
    have h₁ : HasDerivAt c v t₀ := (hc.differentiable (by simp) t₀).hasDerivAt
    have h₂ : HasFDerivAt (fun e : ℝ × ℝ × ℝ => c e.1) (π₁.smulRight v) e₀ := by
      have h₃ := h₁.hasFDerivAt.comp e₀ π₁.hasFDerivAt
      refine h₃.congr_fderiv (ContinuousLinearMap.ext fun d => ?_)
      simp [π₁]
    exact h₂.add (π₂.smulRight w).hasFDerivAt
  set D := fderiv ℝ (Function.uncurry φ) (e₀.2.2, (B e₀).2)
  have hφ' : HasFDerivAt (Function.uncurry φ) D (e₀.2.2, (B e₀).2) :=
    (hφ.contDiff.differentiable (by simp) _).hasFDerivAt
  have hD₁ : ∀ b : ℝ, D (0, b) = b * deriv (φ s₀) y := fun b => by
    have h₁ : HasDerivAt (φ s₀) (D (0, 1)) (B e₀).2 :=
      hφ'.comp_hasDerivAt (B e₀).2 ((hasDerivAt_const _ s₀).prodMk (hasDerivAt_id _))
    rw [hB₀] at h₁
    have h₂ : ((0, b) : ℝ × ℝ) = b • (0, 1) := by simp
    rw [h₂, map_smul, smul_eq_mul, ← h₁.deriv]
  have hG' : HasFDerivAt G ((((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (π₁.smulRight v + π₂.smulRight w)).prod (D.comp (π₃.prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (π₁.smulRight v + π₂.smulRight w))))).prod π₃) e₀ :=
    (hB'.fst.prodMk (hφ'.comp e₀ (π₃.hasFDerivAt.prodMk hB'.snd))).prodMk π₃.hasFDerivAt
  have hinj : Function.Injective (fderiv ℝ G e₀) := by
    rw [hG'.fderiv, injective_iff_map_eq_zero]
    rintro ⟨a, b, d⟩ h
    have h₁ : a * v.1 + b * -v.2 = 0 := congrArg (fun q : (ℝ × ℝ) × ℝ => q.1.1) h
    have h₂ : D (d, a * v.2 + b * v.1) = 0 := congrArg (fun q : (ℝ × ℝ) × ℝ => q.1.2) h
    obtain rfl : d = 0 := congrArg (fun q : (ℝ × ℝ) × ℝ => q.2) h
    rw [hD₁] at h₂
    have h₃ := (mul_eq_zero.1 h₂).resolve_right (hφ.deriv_pos s₀ y).ne'
    have h₄ : 0 < v.1 ^ 2 + v.2 ^ 2 := by
      by_contra h₅
      have h₆ := sq_nonneg v.1
      have h₇ := sq_nonneg v.2
      exact hv (Prod.ext (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
        (pow_eq_zero_iff two_ne_zero |>.1 (by linarith)))
    have h₅ : a * (v.1 ^ 2 + v.2 ^ 2) = 0 := by linear_combination v.1 * h₁ + v.2 * h₃
    have h₆ : b * (v.1 ^ 2 + v.2 ^ 2) = 0 := by linear_combination v.1 * h₃ - v.2 * h₁
    rw [(mul_eq_zero.1 h₅).resolve_right h₄.ne', (mul_eq_zero.1 h₆).resolve_right h₄.ne']
    rfl
  have hbij : Function.Bijective (fderiv ℝ G e₀) :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)
      (f := (fderiv ℝ G e₀ : ℝ × ℝ × ℝ →ₗ[ℝ] (ℝ × ℝ) × ℝ))).1 hinj⟩
  have hl : π₂ ≠ 0 := fun h => by simpa [π₂] using DFunLike.congr_fun h (0, 1, 0)
  have key := exists_equation_of_parametrisation hGs hbij hl (S := swept φ P.image) ?_ ?_
  · rwa [hG₀] at key
  · filter_upwards [continuousAt_fst.eventually hc₁,
      continuousAt_snd.snd.eventually (Icc_mem_nhds hp₂.1 hp₂.2)] with e h₁ h₂ h₃
    have h₄ : B e = c e.1 := by
      have h₅ : e.2.1 = 0 := h₃
      simp [B, h₅]
    refine ⟨h₂, (B e).2, ?_, rfl⟩
    change B e ∈ P.image
    rw [h₄]
    exact h₁
  · intro J hJ
    obtain ⟨J₁, hJ₁, J', hJ', hJJ⟩ := mem_nhds_prod_iff.1 hJ
    obtain ⟨J₂, hJ₂, J₃, hJ₃, hJJ'⟩ := mem_nhds_prod_iff.1 hJ'
    obtain ⟨W₁, hW₁, W₂, hW₂, hW⟩ := mem_nhds_prod_iff.1 (hc₂ J₁ hJ₁)
    obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.1 hW₂
    have hmono := hφ.strictMono s₀
    have hcφ := hφ.contDiff.continuous
    have h₁ : ∀ᶠ q : (ℝ × ℝ) × ℝ in 𝓝 ((x, φ s₀ y), s₀),
        φ q.2 (y - ε) < q.1.2 ∧ q.1.2 < φ q.2 (y + ε) := by
      have h₂ : IsOpen ({q : (ℝ × ℝ) × ℝ | φ q.2 (y - ε) < q.1.2} ∩
          {q | q.1.2 < φ q.2 (y + ε)}) :=
        (isOpen_lt (hcφ.comp (continuous_snd.prodMk continuous_const)) continuous_fst.snd).inter
          (isOpen_lt continuous_fst.snd (hcφ.comp (continuous_snd.prodMk continuous_const)))
      exact h₂.mem_nhds ⟨hmono (by linarith), hmono (by linarith)⟩
    rw [hG₀]
    filter_upwards [h₁, continuousAt_fst.fst.eventually hW₁, continuousAt_snd.eventually hJ₃]
      with q h₂ h₃ h₄ hq
    obtain ⟨-, y', hy', h₅⟩ := hq
    rw [h₅] at h₂
    have h₆ : y' ∈ Metric.ball y ε := by
      rw [Real.ball_eq_Ioo]
      exact ⟨(hφ.strictMono q.2).lt_iff_lt.1 h₂.1, (hφ.strictMono q.2).lt_iff_lt.1 h₂.2⟩
    obtain ⟨t, ht, h₇⟩ := hW (mk_mem_prod h₃ (hεW h₆)) hy'
    refine ⟨(t, 0, q.2), hJJ ⟨ht, hJJ' ⟨mem_of_mem_nhds hJ₂, h₄⟩⟩, rfl, ?_⟩
    have h₈ : B (t, 0, q.2) = (q.1.1, y') := by simp [B, h₇]
    simp only [G, h₈]
    exact Prod.ext (Prod.ext rfl h₅.symm) rfl

/-- Near the two boundary lines the surface consists of the rectangles over the marked points. -/
theorem exists_forall_mem_swept_iff (hφ : IsHeightMotion φ) (T : FlatTangle m n) :
    ∃ δ > (0 : ℝ), ∀ p : (ℝ × ℝ) × ℝ,
      (p.1.2 ∈ Icc 0 δ →
        (p ∈ swept φ T.carrier ↔ p.2 ∈ Icc 0 1 ∧ ∃ k : ℕ, k < 2 * n ∧ p.1.1 = k + 1)) ∧
      (p.1.2 ∈ Icc (1 - δ) 1 →
        (p ∈ swept φ T.carrier ↔ p.2 ∈ Icc 0 1 ∧ ∃ k : ℕ, k < 2 * m ∧ p.1.1 = k + 1)) := by
  obtain ⟨δ, hδ, h⟩ := exists_forall_mem_carrier_iff T
  have hcφ (y : ℝ) : Continuous fun s => φ s y :=
    hφ.contDiff.continuous.comp (continuous_id.prodMk continuous_const)
  obtain ⟨s₁, hs₁, h₁⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
    (hcφ δ).continuousOn
  obtain ⟨s₂, hs₂, h₂⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one)
    (hcφ (1 - δ)).continuousOn
  have hpos₁ : 0 < φ s₁ δ := by
    have h₃ := hφ.strictMono s₁ hδ
    rwa [(hφ.apply_ends s₁).1] at h₃
  have hpos₂ : φ s₂ (1 - δ) < 1 := by
    have h₃ := hφ.strictMono s₂ (sub_lt_self 1 hδ)
    rwa [(hφ.apply_ends s₂).2] at h₃
  refine ⟨min (φ s₁ δ) (1 - φ s₂ (1 - δ)), lt_min hpos₁ (sub_pos.2 hpos₂), fun p =>
    ⟨fun hp => and_congr_right fun hs => ?_, fun hp => and_congr_right fun hs => ?_⟩⟩
  · have h₃ : p.1.2 ≤ φ p.2 δ := (hp.2.trans (min_le_left _ _)).trans (isMinOn_iff.1 h₁ _ hs)
    constructor
    · rintro ⟨y, hy, h₄⟩
      refine (h p.1.1 y |>.1 ⟨?_, ?_⟩).1 hy
      · refine (hφ.strictMono p.2).le_iff_le.1 ?_
        rw [(hφ.apply_ends p.2).1, ← h₄]
        exact hp.1
      · exact (hφ.strictMono p.2).le_iff_le.1 (h₄ ▸ h₃)
    · intro h₄
      obtain ⟨y, hy, h₅⟩ := intermediate_value_Icc hδ.le
        (hφ.contDiff_apply p.2).continuous.continuousOn
        (show p.1.2 ∈ Icc (φ p.2 0) (φ p.2 δ) from ⟨(hφ.apply_ends p.2).1.trans_le hp.1, h₃⟩)
      exact ⟨y, ((h p.1.1 y).1 hy).2 h₄, h₅.symm⟩
  · have h₃ : φ p.2 (1 - δ) ≤ p.1.2 := by
      have h₄ := isMaxOn_iff.1 h₂ _ hs
      have h₅ := min_le_right (φ s₁ δ) (1 - φ s₂ (1 - δ))
      linarith [hp.1]
    constructor
    · rintro ⟨y, hy, h₄⟩
      refine (h p.1.1 y |>.2 ⟨?_, ?_⟩).1 hy
      · exact (hφ.strictMono p.2).le_iff_le.1 (h₄ ▸ h₃)
      · refine (hφ.strictMono p.2).le_iff_le.1 ?_
        rw [(hφ.apply_ends p.2).2, ← h₄]
        exact hp.2
    · intro h₄
      obtain ⟨y, hy, h₅⟩ := intermediate_value_Icc (sub_le_self 1 hδ.le)
        (hφ.contDiff_apply p.2).continuous.continuousOn
        (show p.1.2 ∈ Icc (φ p.2 (1 - δ)) (φ p.2 1) from
          ⟨h₃, hp.2.trans_eq (hφ.apply_ends p.2).2.symm⟩)
      exact ⟨y, ((h p.1.1 y).2 hy).2 h₄, h₅.symm⟩

/-- **The surface is a cobordism** from a flat tangle to another one if near its beginning its
slices are the first tangle, and near its end they are the second one. -/
theorem exists_cobordism_swept (hφ : IsHeightMotion φ) {ε : ℝ} (hε : 0 < ε) {a b : FlatTangle m n}
    (h₀ : ∀ s ∈ Icc 0 ε, (fun x => (x.1, φ s x.2)) '' a.carrier = a.carrier)
    (h₁ : ∀ s ∈ Icc (1 - ε) 1, (fun x => (x.1, φ s x.2)) '' a.carrier = b.carrier) :
    ∃ S : Cobordism a b, S.carrier = swept φ a.carrier := by
  obtain ⟨δ, hδ, h⟩ := exists_forall_mem_swept_iff hφ a
  have hs {p : (ℝ × ℝ) × ℝ} {T : Set (ℝ × ℝ)} (hp : p.2 ∈ Icc (0 : ℝ) 1)
      (hT : (fun x => (x.1, φ p.2 x.2)) '' a.carrier = T) : p ∈ swept φ a.carrier ↔ p.1 ∈ T := by
    rw [← hT, ← slice_swept a.carrier hp]
    rfl
  refine ⟨⟨swept φ a.carrier, isCompact_swept hφ a, ?_,
    fun p hp hp₁ hp₂ => exists_equation_swept hφ a hp hp₁ hp₂, min (min ε 1) δ,
    lt_min (lt_min hε one_pos) hδ, fun p => ⟨fun hp => ?_, fun hp => ?_, fun hp => ?_,
      fun hp => ?_⟩⟩, rfl⟩
  · rintro p ⟨hp, y, hy, h₂⟩
    exact ⟨h₂ ▸ hφ.apply_mem_Icc_iff.2 ((isCompact_carrier a).2 _ hy), hp⟩
  · have h₂ : p.2 ≤ min ε 1 := hp.2.trans (min_le_left _ _)
    exact hs ⟨hp.1, h₂.trans (min_le_right _ _)⟩ (h₀ _ ⟨hp.1, h₂.trans (min_le_left _ _)⟩)
  · have h₂ : 1 - min ε 1 ≤ p.2 := (sub_le_sub_left (min_le_left _ _) 1).trans hp.1
    exact hs ⟨by linarith [min_le_right ε 1], hp.2⟩ (h₁ _ ⟨by linarith [min_le_left ε 1], hp.2⟩)
  · exact (h p).1 ⟨hp.1, hp.2.trans (min_le_right _ _)⟩
  · exact (h p).2 ⟨(sub_le_sub_left (min_le_right _ _) 1).trans hp.1, hp.2⟩

end ComplementaryLemmas.IsotopyTrace
