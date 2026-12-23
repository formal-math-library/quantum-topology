/-
Translated copies of tangles in a slab, towards Habiro's Theorem 5.12.
-/
import Canon.Bridge.Proofs.Clasper.SlabCommutator.Interpolation
import Canon.Bridge.Proofs.Clasper.SlabCommutator.Stack

/-!
# Translated copies of a tangle

A tangle with no velocity along the first axis has, for all small shifts along this axis, disjoint
translated copies of its strands.  An increasing coordinate through the shifted feet makes these
copies a tangle.

## Main definitions

* `Canon.SlabTangle.IsTranslatable`: no velocity along the first axis.
* `Canon.SlabTangle.IsShift`, `Canon.SlabTangle.IsShift.copies`: the tangle of translated copies.

## Main results

* `Canon.SlabTangle.IsTranslatable.exists_gap`
* `Canon.SlabTangle.IsTranslatable.exists_isShift`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter

namespace Canon.SlabTangle

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {n M : ℕ}

/-- No velocity of the tangle is along the first axis. -/
def IsTranslatable (τ : SlabTangle n 0) : Prop :=
  ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
    deriv (fun u => τ.toFun i u 1) t ≠ 0 ∨ deriv (fun u => τ.toFun i u 2) t ≠ 0

theorem contDiff_toFun_coord (τ : SlabTangle n 0) (i : Fin n) (k : Fin 3) :
    ContDiff ℝ ∞ fun u => τ.toFun i u k :=
  (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp (τ.smooth i)

/-- A smooth function with nonzero derivative at a point is injective near it. -/
theorem exists_injOn_of_deriv_ne_zero {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {t : ℝ}
    (h : deriv f t ≠ 0) : ∃ δ > 0, InjOn f (Icc (t - δ) (t + δ)) := by
  have hc : Continuous (deriv f) := hf.continuous_deriv (by simp)
  rcases lt_or_gt_of_ne h with h | h
  · obtain ⟨δ, hδ, hs⟩ := Metric.mem_nhds_iff.1
      (hc.continuousAt.preimage_mem_nhds (Iio_mem_nhds h))
    refine ⟨δ / 2, half_pos hδ, StrictAntiOn.injOn (strictAntiOn_of_deriv_neg (convex_Icc _ _)
      hf.continuous.continuousOn fun x hx => hs ?_)⟩
    rw [interior_Icc] at hx
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  · obtain ⟨δ, hδ, hs⟩ := Metric.mem_nhds_iff.1
      (hc.continuousAt.preimage_mem_nhds (Ioi_mem_nhds h))
    refine ⟨δ / 2, half_pos hδ, StrictMonoOn.injOn (strictMonoOn_of_deriv_pos (convex_Icc _ _)
      hf.continuous.continuousOn fun x hx => hs ?_)⟩
    rw [interior_Icc] at hx
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2]

/-- Two points of a translatable tangle on one parallel to the first axis are some way apart. -/
theorem IsTranslatable.exists_gap {τ : SlabTangle n 0} (h : τ.IsTranslatable) :
    ∃ η > (0 : ℝ), ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      τ.toFun i s 1 = τ.toFun j t 1 → τ.toFun i s 2 = τ.toFun j t 2 →
        |τ.toFun i s 0 - τ.toFun j t 0| < η → i = j ∧ s = t := by
  by_contra hcon
  push Not at hcon
  have key : ∀ k : ℕ, ∃ i j, ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1,
      τ.toFun i s 1 = τ.toFun j t 1 ∧ τ.toFun i s 2 = τ.toFun j t 2 ∧
        |τ.toFun i s 0 - τ.toFun j t 0| < 1 / (k + 1 : ℝ) ∧ (i = j → s ≠ t) :=
    fun k => hcon (1 / (k + 1 : ℝ)) (by positivity)
  choose i j s hs t ht h1 h2 h0 hne using key
  obtain ⟨⟨i₀, j₀⟩, hij⟩ := Finite.exists_infinite_fiber fun k => (i k, j k)
  obtain ⟨φ, hφ, hφij⟩ : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, i (φ k) = i₀ ∧ j (φ k) = j₀ := by
    obtain ⟨φ, hφ, hφ'⟩ := extraction_of_frequently_atTop (Nat.frequently_atTop_iff_infinite.2
      (Set.infinite_coe_iff.1 hij))
    exact ⟨φ, hφ, fun k => Prod.ext_iff.1 (hφ' k)⟩
  obtain ⟨⟨s₀, t₀⟩, ⟨hs₀, ht₀⟩, ψ, hψ, hlim⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq
    (x := fun k => (s (φ k), t (φ k))) (fun k => ⟨hs (φ k), ht (φ k)⟩)
  have hls : Tendsto (fun k => s (φ (ψ k))) atTop (𝓝 s₀) := (continuous_fst.tendsto _).comp hlim
  have hlt : Tendsto (fun k => t (φ (ψ k))) atTop (𝓝 t₀) := (continuous_snd.tendsto _).comp hlim
  have hzero : Tendsto (fun k : ℕ => 1 / ((φ (ψ k) : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (hφ.comp hψ).tendsto_atTop
  have hval : ∀ c : Fin 3, Tendsto
      (fun k => τ.toFun i₀ (s (φ (ψ k))) c - τ.toFun j₀ (t (φ (ψ k))) c) atTop
      (𝓝 (τ.toFun i₀ s₀ c - τ.toFun j₀ t₀ c)) := fun c =>
    (((contDiff_toFun_coord τ i₀ c).continuous.tendsto _).comp hls).sub
      (((contDiff_toFun_coord τ j₀ c).continuous.tendsto _).comp hlt)
  have heq : τ.toFun i₀ s₀ = τ.toFun j₀ t₀ := by
    ext c
    refine sub_eq_zero.1 (tendsto_nhds_unique (hval c) ?_)
    fin_cases c
    · refine squeeze_zero_norm (fun k => le_of_lt ?_) hzero
      have e := hφij (ψ k)
      simpa [e.1, e.2] using h0 (φ (ψ k))
    · refine Tendsto.congr (fun k => ?_) tendsto_const_nhds
      have e := hφij (ψ k)
      exact (sub_eq_zero.2 (by simpa [e.1, e.2] using h1 (φ (ψ k)))).symm
    · refine Tendsto.congr (fun k => ?_) tendsto_const_nhds
      have e := hφij (ψ k)
      exact (sub_eq_zero.2 (by simpa [e.1, e.2] using h2 (φ (ψ k)))).symm
  obtain ⟨rfl, rfl⟩ := τ.injective i₀ j₀ s₀ hs₀ t₀ ht₀ heq
  obtain ⟨c, hc, δ, hδ, hinj⟩ : ∃ c : Fin 3, (c = 1 ∨ c = 2) ∧
      ∃ δ > 0, InjOn (fun u => τ.toFun i₀ u c) (Icc (s₀ - δ) (s₀ + δ)) := by
    rcases h i₀ s₀ hs₀ with hd | hd
    · exact ⟨1, Or.inl rfl, exists_injOn_of_deriv_ne_zero (contDiff_toFun_coord τ i₀ 1) hd⟩
    · exact ⟨2, Or.inr rfl, exists_injOn_of_deriv_ne_zero (contDiff_toFun_coord τ i₀ 2) hd⟩
  obtain ⟨k, hk₁, hk₂⟩ :=
    ((hls.eventually (Icc_mem_nhds (by linarith : s₀ - δ < s₀) (by linarith : s₀ < s₀ + δ))).and
      (hlt.eventually (Icc_mem_nhds (by linarith : s₀ - δ < s₀)
          (by linarith : s₀ < s₀ + δ)))).exists
  have e := hφij (ψ k)
  refine hne (φ (ψ k)) (e.1.trans e.2.symm) (hinj hk₁ hk₂ ?_)
  rcases hc with rfl | rfl
  · simpa [e.1, e.2] using h1 (φ (ψ k))
  · simpa [e.1, e.2] using h2 (φ (ψ k))

/-- Shifts of the strands along the first axis and a coordinate that takes the shifted feet to
`1, …, M`, with copies that miss each other. -/
structure IsShift (τ : SlabTangle n 0) (π : Fin M → Fin n) (o : Fin M → ℝ) (F : ℝ → ℝ) :
    Prop where
  contDiff : ContDiff ℝ ∞ F
  deriv_pos : ∀ x, 0 < deriv F x
  apply : ∀ m, F ((π m : ℝ) + 1 + o m) = (m : ℝ) + 1
  injective : ∀ m m', ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    τ.toFun (π m) s 0 + o m = τ.toFun (π m') t 0 + o m' →
      τ.toFun (π m) s 1 = τ.toFun (π m') t 1 → τ.toFun (π m) s 2 = τ.toFun (π m') t 2 →
        m = m' ∧ s = t

namespace IsShift

variable {τ : SlabTangle n 0} {π : Fin M → Fin n} {o : Fin M → ℝ} {F : ℝ → ℝ}

theorem strictMono (h : IsShift τ π o F) : StrictMono F := strictMono_of_deriv_pos h.deriv_pos

/-- The copy `m`: the strand `π m` shifted by `o m`, seen in the coordinate `F`. -/
def copyArc (τ : SlabTangle n 0) (π : Fin M → Fin n) (o : Fin M → ℝ) (F : ℝ → ℝ) (m : Fin M)
    (t : ℝ) : V :=
  !₂[F (τ.toFun (π m) t 0 + o m), τ.toFun (π m) t 1, τ.toFun (π m) t 2]

theorem copyArc_straight (h : IsShift τ π o F) (m : Fin M) {t : ℝ}
    (ht : τ.toFun (π m) t = !₂[((π m : ℕ) : ℝ) + 1, 0, t]) :
    copyArc τ π o F m t = !₂[(m : ℝ) + 1, 0, t] := by
  simp [copyArc, ht, h.apply]

theorem contDiff_copyArc (h : IsShift τ π o F) (m : Fin M) :
    ContDiff ℝ ∞ (copyArc τ π o F m) := by
  refine contDiff_euclidean.2 fun c => ?_
  fin_cases c
  · simpa [copyArc, Function.comp_def] using
      h.contDiff.comp ((contDiff_toFun_coord τ (π m) 0).add contDiff_const)
  · simpa [copyArc] using contDiff_toFun_coord τ (π m) 1
  · simpa [copyArc] using contDiff_toFun_coord τ (π m) 2

theorem deriv_copyArc_ne_zero (h : IsShift τ π o F) (m : Fin M) (t : ℝ) :
    deriv (copyArc τ π o F m) t ≠ 0 := by
  intro hd
  have hD := ((h.contDiff_copyArc m).differentiable (by simp) t).hasDerivAt
  rw [hd] at hD
  have hτ := ((τ.smooth (π m)).differentiable (by simp) t).hasDerivAt
  refine τ.deriv_ne_zero' (π m) t ?_
  ext c
  have hτc := hasDerivAt_coord hτ c
  have hzero := hasDerivAt_coord hD c
  fin_cases c
  · have hF := ((h.contDiff.differentiable (by simp) (τ.toFun (π m) t 0 + o m)).hasDerivAt.comp t
      (hτc.add_const (o m)))
    have := hF.unique (by simpa [copyArc, Function.comp_def] using hzero)
    simpa [(h.deriv_pos _).ne'] using this
  · simpa using hτc.unique (by simpa [copyArc] using hzero)
  · simpa using hτc.unique (by simpa [copyArc] using hzero)

/-- The tangle of the shifted copies. -/
def copies (h : IsShift τ π o F) : SlabTangle M 0 where
  toFun := copyArc τ π o F
  smooth := h.contDiff_copyArc
  deriv_ne_zero m t _ := h.deriv_copyArc_ne_zero m t
  vertical := by
    obtain ⟨δ, hδ, hv⟩ := τ.vertical
    exact ⟨δ, hδ, fun m t ht => h.copyArc_straight m (hv (π m) t ht)⟩
  mem_slab m t ht := by simpa [copyArc] using τ.mem_slab (π m) t ht
  injective m m' s hs t ht e := by
    have e0 := congrArg (fun x : V => x 0) e
    have e1 := congrArg (fun x : V => x 1) e
    have e2 := congrArg (fun x : V => x 2) e
    simp [copyArc] at e0 e1 e2
    exact h.injective m m' s hs t ht (h.strictMono.injective e0) e1 e2
  avoids m t _ hf := by
    obtain ⟨j, -⟩ := hf
    exact j.elim0

theorem copies_toFun (h : IsShift τ π o F) (m : Fin M) (t : ℝ) :
    h.copies.toFun m t =
      !₂[F (τ.toFun (π m) t 0 + o m), τ.toFun (π m) t 1, τ.toFun (π m) t 2] := rfl

end IsShift

/-- For a translatable tangle all small shifts, different on one strand and in the order of the
copies, have a coordinate. -/
theorem IsTranslatable.exists_isShift {τ : SlabTangle n 0} (h : τ.IsTranslatable) :
    ∃ η > (0 : ℝ), ∀ (M : ℕ) (π : Fin M → Fin n) (o : Fin M → ℝ), (∀ m, o m ∈ Icc 0 η) →
      StrictMono (fun m => (π m : ℝ) + 1 + o m) → ∃ F, IsShift τ π o F := by
  obtain ⟨η, hη, hgap⟩ := h.exists_gap
  refine ⟨η / 2, half_pos hη, fun M π o ho hmono => ?_⟩
  have hb : StrictMono fun m : Fin M => (m : ℝ) + 1 := fun a b hab => by
    have : ((a : ℕ) : ℝ) < (b : ℕ) := by exact_mod_cast hab
    linarith
  obtain ⟨F, hF, hFd, hFa⟩ := exists_increasing_apply_eq hmono hb
  refine ⟨F, hF, hFd, hFa, fun m m' s hs t ht e0 e1 e2 => ?_⟩
  have hlt : |τ.toFun (π m) s 0 - τ.toFun (π m') t 0| < η := by
    rw [abs_lt]
    constructor <;> linarith [(ho m).1, (ho m).2, (ho m').1, (ho m').2]
  obtain ⟨hπ, rfl⟩ := hgap _ _ s hs t ht e1 e2 hlt
  refine ⟨hmono.injective ?_, rfl⟩
  simp only [hπ] at e0 ⊢
  linarith

end Canon.SlabTangle
