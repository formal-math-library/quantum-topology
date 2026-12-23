/-
Adapted Morse functions on the pair of pants and on the reversed pair of pants.
-/
import Canon.Lemmas.Bordism.MorseFunction
import Canon.Lemmas.Bordism.TwoDim
import Canon.Lemmas.Bordism.PlanarCollar
import Canon.Lemmas.Manifold.Morse
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Analysis.MorseModel

/-!
# Adapted Morse functions on the pair of pants

The pair of pants and the reversed pair of pants carry adapted Morse functions
(`BordismB.IsMorseOn`) with exactly one critical point, a saddle, with any range `a < t` and any
critical value `c` between `a` and `t`.  The function on the pair of pants is the model function
`MorseModel.exists_pants_function` of the plane, read through the standard planar model of the
pair of pants and reparametrised by an increasing function of the values.

## Main results

* `BordismB.IsPlanarEmbedding.contMDiff_comp`, `BordismB.IsPlanarEmbedding.isCriticalPoint_comp_iff`:
  a smooth function of the plane read through a planar embedding of a bordism is smooth, and its
  critical points are the points over the zeros of its derivative.
* `BordismB.IsMorseOn.reverse`, `BordismB.criticalSet_reverse`: if `f` is an adapted Morse function
  with values in `[a, b]`, then `a + b - f` is one on the reversed bordism, with the same
  critical points.
* `BordismB.IsStandardPants.mem_boundary_iff`: in a standard pair of pants model the boundary
  points are the points over the three circles.
* `BordismB.exists_isMorseOn_pants`: the adapted Morse function on the pair of pants, with a
  continuous function which separates the two incoming circles below the critical level.
* `BordismB.exists_isMorseOn_copants`: the adapted Morse function on the reversed pair of pants.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

namespace BordismB

/-! ### Functions of the plane read through a planar embedding -/

section Planar

variable {M N : ClosedOrientedManifold 1} {W : BordismB M N} {ι : W.carrier → ℂ}

/-- The differential of a planar embedding is bijective at every point. -/
theorem IsPlanarEmbedding.bijective_mfderiv (h : W.IsPlanarEmbedding ι) (x : W.carrier) :
    Function.Bijective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) ι x) :=
  (h.preserves x).bijective_mfderiv

/-- A function which is smooth on an open set of the plane containing the image of a planar
embedding gives a smooth function on the bordism. -/
theorem IsPlanarEmbedding.contMDiff_comp (h : W.IsPlanarEmbedding ι) {G : ℂ → ℝ} {U : Set ℂ}
    (hU : IsOpen U) (hsub : range ι ⊆ U) (hG : ContDiffOn ℝ ∞ G U) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (G ∘ ι) := fun x =>
  ((hG.contDiffAt (hU.mem_nhds (hsub (mem_range_self x)))).contMDiffAt).comp x (h.2.1 x)

/-- The critical points of a function of the plane read through a planar embedding are the
points over the zeros of its derivative. -/
theorem IsPlanarEmbedding.isCriticalPoint_comp_iff (h : W.IsPlanarEmbedding ι) {G : ℂ → ℝ}
    {x : W.carrier} (hG : DifferentiableAt ℝ G (ι x)) :
    IsCriticalPoint (𝓡∂ 2) (G ∘ ι) x ↔ fderiv ℝ G (ι x) = 0 :=
  Manifold.isCriticalPoint_comp_iff ((h.2.1 x).mdifferentiableAt (by simp))
    (h.bijective_mfderiv x).2 hG

end Planar

/-! ### Reversal -/

section Reverse

variable {M N : ClosedOrientedManifold 1} {W : BordismB M N}

/-- The critical points of `k - f` on the reversed bordism are those of `f`. -/
theorem criticalSet_reverse (f : W.carrier → ℝ) (k : ℝ) :
    criticalSet W.reverse (fun x => k - f x) = criticalSet W f := by
  ext x
  exact isCriticalPoint_const_sub_iff (I := 𝓡∂ 2) (f := f) (x := x) k

/-- If `f` is an adapted Morse function with values in `[a, b]`, then `a + b - f` is one on the
reversed bordism. -/
theorem IsMorseOn.reverse {f : W.carrier → ℝ} {a b : ℝ} (h : IsMorseOn W f a b) :
    IsMorseOn W.reverse (fun x => a + b - f x) a b where
  contMDiff := contMDiff_const.sub h.contMDiff
  lt := h.lt
  inCollar := by
    obtain ⟨ε, hε, hf⟩ := h.outCollar
    refine ⟨ε, hε, fun p hp => ?_⟩
    change a + b - f (W.outCollar p) = a + p.1.1 0
    rw [hf p hp]
    ring
  outCollar := by
    obtain ⟨ε, hε, hf⟩ := h.inCollar
    refine ⟨ε, hε, fun p hp => ?_⟩
    change a + b - f (W.inCollar p) = b - p.1.1 0
    rw [hf p hp]
    ring
  mem_Ioo := fun x hx => by
    obtain ⟨h1, h2⟩ := h.mem_Ioo x hx
    exact ⟨by linarith, by linarith⟩
  nondegenerate := fun x hx =>
    (isNondegenerateCriticalPoint_const_sub_iff (I := 𝓡∂ 2) (f := f) (x := x) (a + b)).2
      (h.nondegenerate x ((isCriticalPoint_const_sub_iff (I := 𝓡∂ 2) (f := f) (x := x)
        (a + b)).1 hx))

end Reverse

/-! ### The pair of pants -/

section Pants

variable {W : BordismB (circle.sum circle) circle} {ι : W.carrier → ℂ}

/-- The image of a standard pair of pants model is the standard region of the plane. -/
theorem IsStandardPants.range_eq (h : IsStandardPants W ι) :
    range ι = MorseModel.pantsRegion :=
  h.2.1

/-- In a standard pair of pants model the boundary points are the points over the three
circles. -/
theorem IsStandardPants.mem_boundary_iff (h : IsStandardPants W ι) {x : W.carrier} :
    x ∈ (𝓡∂ 2).boundary W.carrier ↔
      ‖ι x‖ = 1 ∨ ‖ι x + 1 / 4‖ = 1 / 12 ∨ ‖ι x - 1 / 4‖ = 1 / 12 := by
  have hz : ∀ s : EuclideanHalfSpace 1, s.1 0 = 0 → Real.arctan (s.1 0) / Real.pi = 0 := by
    intro s hs
    rw [hs, Real.arctan_zero, zero_div]
  have k1 : ∀ (s : EuclideanHalfSpace 1) (w : Circle), s.1 0 = 0 →
      ‖ι (W.inCollar (s, Sum.inl w)) + 1 / 4‖ = 1 / 12 := by
    intro s w hs
    have e : ι (W.inCollar (s, Sum.inl w)) =
        -1 / 4 + (((1 + Real.arctan (s.1 0) / Real.pi) / 12 : ℝ) : ℂ) * (w : ℂ) :=
      h.2.2.1 (s, w)
    rw [e, hz s hs]
    have e2 : (-1 / 4 + (((1 + 0) / 12 : ℝ) : ℂ) * (w : ℂ) + 1 / 4 : ℂ)
        = ((1 / 12 : ℝ) : ℂ) * (w : ℂ) := by
      push_cast
      ring
    rw [e2, norm_mul, Complex.norm_real, Circle.norm_coe]
    norm_num
  have k2 : ∀ (s : EuclideanHalfSpace 1) (w : Circle), s.1 0 = 0 →
      ‖ι (W.inCollar (s, Sum.inr w)) - 1 / 4‖ = 1 / 12 := by
    intro s w hs
    have e : ι (W.inCollar (s, Sum.inr w)) =
        1 / 4 + (((1 + Real.arctan (s.1 0) / Real.pi) / 12 : ℝ) : ℂ) * (w : ℂ) :=
      h.2.2.2.1 (s, w)
    rw [e, hz s hs]
    have e2 : (1 / 4 + (((1 + 0) / 12 : ℝ) : ℂ) * (w : ℂ) - 1 / 4 : ℂ)
        = ((1 / 12 : ℝ) : ℂ) * (w : ℂ) := by
      push_cast
      ring
    rw [e2, norm_mul, Complex.norm_real, Circle.norm_coe]
    norm_num
  have k3 : ∀ (s : EuclideanHalfSpace 1) (w : Circle), s.1 0 = 0 →
      ‖ι (W.outCollar (s, w))‖ = 1 := by
    intro s w hs
    have e : ι (W.outCollar (s, w)) =
        ((1 - Real.arctan (s.1 0) / Real.pi : ℝ) : ℂ) * (w : ℂ) := h.2.2.2.2 (s, w)
    rw [e, hz s hs, norm_mul, Complex.norm_real, Circle.norm_coe]
    norm_num
  constructor
  · intro hx
    rw [W.boundary_eq] at hx
    rcases hx with ⟨⟨s, w | w⟩, hs, rfl⟩ | ⟨⟨s, w⟩, hs, rfl⟩
    · exact Or.inr (Or.inl (k1 s w hs))
    · exact Or.inr (Or.inr (k2 s w hs))
    · exact Or.inl (k3 s w hs)
  · have h0 : (halfLineMk 0).1 0 = 0 := halfLineCoord_mk_of_nonneg le_rfl
    rintro (hx | hx | hx)
    · set w : Circle := ⟨ι x, mem_sphere_zero_iff_norm.2 hx⟩ with hw
      have e : ι (W.outCollar (halfLineMk 0, w)) =
          ((1 - Real.arctan ((halfLineMk 0).1 0) / Real.pi : ℝ) : ℂ) * (w : ℂ) :=
        h.2.2.2.2 (halfLineMk 0, w)
      rw [hz _ h0] at e
      have e2 : ι (W.outCollar (halfLineMk 0, w)) = ι x := by
        rw [e]
        push_cast
        rw [sub_zero, one_mul]
      rw [W.boundary_eq, ← h.1.1 e2]
      exact Or.inr ⟨(halfLineMk 0, w), h0, rfl⟩
    · have hn : ‖12 * (ι x + 1 / 4)‖ = 1 := by
        rw [norm_mul, hx]
        norm_num
      set w : Circle := ⟨12 * (ι x + 1 / 4), mem_sphere_zero_iff_norm.2 hn⟩ with hw
      have e : ι (W.inCollar (halfLineMk 0, Sum.inl w)) =
          -1 / 4 + (((1 + Real.arctan ((halfLineMk 0).1 0) / Real.pi) / 12 : ℝ) : ℂ) * (w : ℂ) :=
        h.2.2.1 (halfLineMk 0, w)
      rw [hz _ h0] at e
      have e2 : ι (W.inCollar (halfLineMk 0, Sum.inl w)) = ι x := by
        rw [e]
        change -1 / 4 + (((1 + 0) / 12 : ℝ) : ℂ) * (12 * (ι x + 1 / 4)) = ι x
        push_cast
        ring
      rw [W.boundary_eq, ← h.1.1 e2]
      exact Or.inl ⟨(halfLineMk 0, Sum.inl w), h0, rfl⟩
    · have hn : ‖12 * (ι x - 1 / 4)‖ = 1 := by
        rw [norm_mul, hx]
        norm_num
      set w : Circle := ⟨12 * (ι x - 1 / 4), mem_sphere_zero_iff_norm.2 hn⟩ with hw
      have e : ι (W.inCollar (halfLineMk 0, Sum.inr w)) =
          1 / 4 + (((1 + Real.arctan ((halfLineMk 0).1 0) / Real.pi) / 12 : ℝ) : ℂ) * (w : ℂ) :=
        h.2.2.2.1 (halfLineMk 0, w)
      rw [hz _ h0] at e
      have e2 : ι (W.inCollar (halfLineMk 0, Sum.inr w)) = ι x := by
        rw [e]
        change 1 / 4 + (((1 + 0) / 12 : ℝ) : ℂ) * (12 * (ι x - 1 / 4)) = ι x
        push_cast
        ring
      rw [W.boundary_eq, ← h.1.1 e2]
      exact Or.inl ⟨(halfLineMk 0, Sum.inr w), h0, rfl⟩

/-- The real part of a standard pair of pants model is negative on the collar of the first
incoming circle. -/
theorem IsStandardPants.re_inCollar_inl_neg (h : IsStandardPants W ι)
    (q : EuclideanHalfSpace 1 × Circle) : (ι (W.inCollar (q.1, Sum.inl q.2))).re < 0 := by
  have hb := Real.arctan_lt_pi_div_two (q.1.1 0)
  have hb' := Real.neg_pi_div_two_lt_arctan (q.1.1 0)
  have hpi := Real.pi_pos
  have h1 : Real.arctan (q.1.1 0) / Real.pi < 1 / 2 := by
    rw [div_lt_iff₀ hpi]
    linarith
  have h2 : -(1 / 2) < Real.arctan (q.1.1 0) / Real.pi := by
    rw [lt_div_iff₀ hpi]
    linarith
  have h3 : |(q.2 : ℂ).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (Circle.norm_coe q.2).le
  rw [h.2.2.1 q, Complex.add_re, Complex.re_ofReal_mul]
  have h4 : ((-1 / 4 : ℂ)).re = -1 / 4 := by norm_num
  rw [h4]
  nlinarith [abs_le.1 h3]

/-- The real part of a standard pair of pants model is positive on the collar of the second
incoming circle. -/
theorem IsStandardPants.re_inCollar_inr_pos (h : IsStandardPants W ι)
    (q : EuclideanHalfSpace 1 × Circle) : 0 < (ι (W.inCollar (q.1, Sum.inr q.2))).re := by
  have hb := Real.arctan_lt_pi_div_two (q.1.1 0)
  have hb' := Real.neg_pi_div_two_lt_arctan (q.1.1 0)
  have hpi := Real.pi_pos
  have h1 : Real.arctan (q.1.1 0) / Real.pi < 1 / 2 := by
    rw [div_lt_iff₀ hpi]
    linarith
  have h2 : -(1 / 2) < Real.arctan (q.1.1 0) / Real.pi := by
    rw [lt_div_iff₀ hpi]
    linarith
  have h3 : |(q.2 : ℂ).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (Circle.norm_coe q.2).le
  rw [h.2.2.2.1 q, Complex.add_re, Complex.re_ofReal_mul]
  have h4 : ((1 / 4 : ℂ)).re = 1 / 4 := by norm_num
  rw [h4]
  nlinarith [abs_le.1 h3]

/-- A bordism with the standard pair of pants model has an adapted Morse function with one
critical point, a saddle, with any range and any critical value, together with a continuous
function (the real part in the model) which separates the two incoming circles below the
critical level. -/
theorem IsStandardPants.exists_isMorseOn (h : IsStandardPants W ι) {a c t : ℝ} (hac : a < c)
    (hct : c < t) :
    ∃ (F : W.carrier → ℝ) (p : W.carrier) (σ : W.carrier → ℝ),
      IsMorseOn W F a t ∧ criticalSet W F = {p} ∧ F p = c ∧ ¬ IsLocalMin F p ∧
      ¬ IsLocalMax F p ∧ Continuous σ ∧ (∀ x, σ x = 0 → c ≤ F x) ∧
      (∀ q : EuclideanHalfSpace 1 × Circle, σ (W.inCollar (q.1, Sum.inl q.2)) < 0) ∧
      (∀ q : EuclideanHalfSpace 1 × Circle, 0 < σ (W.inCollar (q.1, Sum.inr q.2))) ∧
      ∀ U ∈ 𝓝 p, (∃ x ∈ U, F x < c ∧ σ x < 0) ∧ ∃ x ∈ U, F x < c ∧ 0 < σ x := by
  obtain ⟨FP, U, hU, hsub, hFP, ⟨ε, hε, hcollar⟩, hval, hcrit, hhess, haxis, hsaddle⟩ :=
    MorseModel.exists_pants_function
  have hrange : range ι = MorseModel.pantsRegion := h.range_eq
  have hmem : ∀ x, ι x ∈ MorseModel.pantsRegion := fun x => hrange ▸ mem_range_self x
  have h0mem : (0 : ℂ) ∈ MorseModel.pantsRegion := by
    refine ⟨by simp, ?_, ?_⟩ <;> norm_num
  obtain ⟨p, hp⟩ : ∃ p, ι p = 0 := by
    rw [← mem_range, hrange]
    exact h0mem
  have hm : FP 0 ∈ Ioo (0 : ℝ) 1 := hval 0 h0mem (by simp) (by norm_num) (by norm_num)
  obtain ⟨m, hmdef⟩ : ∃ m, m = FP 0 := ⟨_, rfl⟩
  rw [← hmdef] at hm
  -- the reparametrisation of the values
  have haff : ∀ k u₀ : ℝ, ∀ᶠ u in 𝓝 u₀,
      ContDiffAt ℝ ∞ (fun u : ℝ => k + u) u ∧ 0 < deriv (fun u : ℝ => k + u) u := by
    intro k u₀
    refine Filter.Eventually.of_forall fun u => ⟨contDiffAt_const.add contDiffAt_id, ?_⟩
    have hd : HasDerivAt (fun u : ℝ => k + u) 1 u := (hasDerivAt_id u).const_add k
    rw [hd.deriv]
    exact one_pos
  obtain ⟨κ, hκ, hκ', hκ0, hκ1, hκ2⟩ := MorseModel.exists_contDiff_deriv_pos_eventuallyEq₃
    (κ₀ := fun u => a + u) (κ₁ := fun u => (c - m) + u) (κ₂ := fun u => (t - 1) + u)
    hm.1 hm.2 (haff _ _) (haff _ _) (haff _ _)
    (by linarith) (by linarith)
  have hmono : StrictMono κ := strictMono_of_deriv_pos hκ'
  have hκa : κ 0 = a := by
    rw [hκ0.eq_of_nhds]
    exact add_zero a
  have hκc : κ m = c := by
    rw [hκ1.eq_of_nhds]
    exact sub_add_cancel c m
  have hκt : κ 1 = t := by
    rw [hκ2.eq_of_nhds]
    exact sub_add_cancel t 1
  have hGsm : ContDiffOn ℝ ∞ (κ ∘ FP) U := hκ.comp_contDiffOn hFP
  have hFsm : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ ((κ ∘ FP) ∘ ι) :=
    h.1.contMDiff_comp hU (hrange ▸ hsub) hGsm
  -- the collars
  obtain ⟨δ₀, hδ₀, hk0⟩ := Metric.eventually_nhds_iff.1 hκ0
  obtain ⟨δ₂, hδ₂, hk2⟩ := Metric.eventually_nhds_iff.1 hκ2
  have hin : ∀ q : EuclideanHalfSpace 1 × (circle.sum circle).carrier, q.1.1 0 < min ε δ₀ →
      ((κ ∘ FP) ∘ ι) (W.inCollar q) = a + q.1.1 0 := by
    have key : ∀ (s : EuclideanHalfSpace 1) (z : ℂ), s.1 0 < min ε δ₀ → FP z = s.1 0 →
        κ (FP z) = a + s.1 0 := by
      intro s z hs hz
      rw [hz]
      exact hk0 (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg s.2]
        exact hs.trans_le (min_le_right _ _))
    have l1 : ∀ (s : EuclideanHalfSpace 1) (w : Circle), s.1 0 < min ε δ₀ →
        ((κ ∘ FP) ∘ ι) (W.inCollar (s, Sum.inl w)) = a + s.1 0 := by
      intro s w hs
      refine key s _ hs ?_
      have e := h.2.2.1 (s, w)
      rw [e]
      exact (hcollar (s.1 0) s.2 (hs.trans_le (min_le_left _ _)) w (Circle.norm_coe w)).1
    have l2 : ∀ (s : EuclideanHalfSpace 1) (w : Circle), s.1 0 < min ε δ₀ →
        ((κ ∘ FP) ∘ ι) (W.inCollar (s, Sum.inr w)) = a + s.1 0 := by
      intro s w hs
      refine key s _ hs ?_
      have e := h.2.2.2.1 (s, w)
      rw [e]
      exact (hcollar (s.1 0) s.2 (hs.trans_le (min_le_left _ _)) w (Circle.norm_coe w)).2.1
    rintro ⟨s, w | w⟩ hs
    · exact l1 s w hs
    · exact l2 s w hs
  have hout : ∀ q : EuclideanHalfSpace 1 × circle.carrier, q.1.1 0 < min ε δ₂ →
      ((κ ∘ FP) ∘ ι) (W.outCollar q) = t - q.1.1 0 := by
    have key : ∀ (s : EuclideanHalfSpace 1) (z : ℂ), s.1 0 < min ε δ₂ → FP z = 1 - s.1 0 →
        κ (FP z) = t - s.1 0 := by
      intro s z hs hz
      have e2 : κ (1 - s.1 0) = (t - 1) + (1 - s.1 0) := hk2 (by
        rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_nonneg s.2]
        exact hs.trans_le (min_le_right _ _))
      rw [hz, e2]
      ring
    have l3 : ∀ (s : EuclideanHalfSpace 1) (w : Circle), s.1 0 < min ε δ₂ →
        ((κ ∘ FP) ∘ ι) (W.outCollar (s, w)) = t - s.1 0 := by
      intro s w hs
      refine key s _ hs ?_
      have e : ι (W.outCollar (s, w)) =
          ((1 - Real.arctan (s.1 0) / Real.pi : ℝ) : ℂ) * (w : ℂ) := h.2.2.2.2 (s, w)
      rw [e]
      exact (hcollar (s.1 0) s.2 (hs.trans_le (min_le_left _ _)) w (Circle.norm_coe w)).2.2
    rintro ⟨s, w⟩ hs
    exact l3 s w hs
  -- interior points
  have hint : ∀ x, x ∉ (𝓡∂ 2).boundary W.carrier →
      ‖ι x‖ < 1 ∧ 1 / 12 < ‖ι x + 1 / 4‖ ∧ 1 / 12 < ‖ι x - 1 / 4‖ := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := hmem x
    exact ⟨lt_of_le_of_ne h1 fun e => hx (h.mem_boundary_iff.2 (Or.inl e)),
      lt_of_le_of_ne h2 fun e => hx (h.mem_boundary_iff.2 (Or.inr (Or.inl e.symm))),
      lt_of_le_of_ne h3 fun e => hx (h.mem_boundary_iff.2 (Or.inr (Or.inr e.symm)))⟩
  have hIoo : ∀ x, x ∉ (𝓡∂ 2).boundary W.carrier → ((κ ∘ FP) ∘ ι) x ∈ Ioo a t := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := hint x hx
    have h4 := hval (ι x) (hmem x) h1 h2 h3
    exact ⟨hκa.symm.trans_lt (hmono h4.1), (hmono h4.2).trans_eq hκt⟩
  -- critical points
  have hdiffFP : ∀ z ∈ U, DifferentiableAt ℝ FP z := fun z hz =>
    (hFP.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hfd : ∀ z ∈ U, fderiv ℝ (κ ∘ FP) z = deriv κ (FP z) • fderiv ℝ FP z := fun z hz =>
    ((hκ.differentiable (by simp) (FP z)).hasDerivAt.comp_hasFDerivAt z
      (hdiffFP z hz).hasFDerivAt).fderiv
  have hcritF : ∀ x, IsCriticalPoint (𝓡∂ 2) ((κ ∘ FP) ∘ ι) x ↔ x = p := by
    intro x
    have hxU : ι x ∈ U := hsub (hmem x)
    rw [h.1.isCriticalPoint_comp_iff
      ((hGsm.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)), hfd _ hxU, smul_eq_zero,
      hcrit _ (hmem x), or_iff_right (hκ' _).ne', ← hp]
    exact h.1.1.eq_iff
  have hpint : (𝓡∂ 2).IsInteriorPoint p := by
    have h1 : p ∉ (𝓡∂ 2).boundary W.carrier := by
      rw [h.mem_boundary_iff, hp]
      norm_num
    rw [← ModelWithCorners.compl_interior] at h1
    exact not_not.1 h1
  have h0U : (0 : ℂ) ∈ U := hsub h0mem
  have hndp : IsNondegenerateCriticalPointB (𝓡∂ 2) ((κ ∘ FP) ∘ ι) p := by
    refine Manifold.isNondegenerateCriticalPoint_of_eventuallyEq_comp (ι := ι)
      (g := fun z => (c - m) + FP z) hpint ((h.1.2.1 p).of_le (by norm_cast))
      (h.1.bijective_mfderiv p) ?_ ?_ ?_ ?_
    · rw [hp]
      exact (contDiffAt_const.add (hFP.contDiffAt (hU.mem_nhds h0U))).of_le (by norm_cast)
    · rw [hp, fderiv_const_add]
      exact (hcrit 0 h0mem).2 rfl
    · rw [hp]
      have e : fderiv ℝ (fun z => (c - m) + FP z) = fderiv ℝ FP :=
        funext fun z => fderiv_const_add _
      rw [e]
      exact hhess
    · have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), κ (FP z) = (c - m) + FP z := by
        have hc : ContinuousAt FP 0 := (hFP.contDiffAt (hU.mem_nhds h0U)).continuousAt
        have hκ1' : ∀ᶠ u in 𝓝 (FP 0), κ u = (c - m) + u := by
          rw [← hmdef]
          exact hκ1
        exact hc.eventually hκ1'
      have h2 : Filter.Tendsto ι (𝓝 p) (𝓝 0) := hp ▸ h.1.continuous.continuousAt
      exact h2.eventually h1
  -- small discs around the critical point
  have hdisc : ∀ V ∈ 𝓝 p, ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℂ, ‖z‖ < δ → ∃ x ∈ V, ι x = z := by
    intro V hV
    rw [h.1.isEmbedding.isInducing.nhds_eq_comap, hp, Filter.mem_comap] at hV
    obtain ⟨V', hV', hsubV⟩ := hV
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hV'
    refine ⟨min δ (1 / 8), lt_min hδ (by norm_num), fun z hz => ?_⟩
    have hz1 : ‖z‖ < 1 / 8 := hz.trans_le (min_le_right _ _)
    have hzmem : z ∈ MorseModel.pantsRegion := by
      refine ⟨by linarith, ?_, ?_⟩
      · have h1 := norm_sub_norm_le (1 / 4 : ℂ) (-z)
        rw [sub_neg_eq_add, norm_neg, add_comm] at h1
        have h2 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
        linarith
      · have h1 := norm_sub_norm_le (-(1 / 4) : ℂ) (-z)
        rw [neg_sub_neg, norm_neg, norm_neg] at h1
        have h2 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
        linarith
    rw [← hrange] at hzmem
    obtain ⟨x, rfl⟩ := hzmem
    exact ⟨x, hsubV (hball (by
      rw [Metric.mem_ball, dist_zero_right]
      exact hz.trans_le (min_le_left _ _))), rfl⟩
  obtain ⟨η, hη, hsad⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hsaddle)
  have hpts : ∀ V ∈ 𝓝 p, ∃ x₀ : ℝ, 0 < x₀ ∧ (∃ y ∈ V, ι y = (x₀ : ℂ) ∧ FP (ι y) < m) ∧
      (∃ y ∈ V, ι y = ((-x₀ : ℝ) : ℂ) ∧ FP (ι y) < m) ∧ ∃ y ∈ V, m < FP (ι y) := by
    intro V hV
    obtain ⟨δ, hδ, hdiscV⟩ := hdisc V hV
    have hx₀ : 0 < min δ η / 2 := half_pos (lt_min hδ hη)
    have hx₀δ : min δ η / 2 < δ := (half_lt_self (lt_min hδ hη)).trans_le (min_le_left _ _)
    have hx₀η : min δ η / 2 < η := (half_lt_self (lt_min hδ hη)).trans_le (min_le_right _ _)
    have s1 := hsad (y := min δ η / 2) (by rwa [Real.dist_eq, sub_zero, abs_of_pos hx₀]) hx₀.ne'
    have s2 := hsad (y := -(min δ η / 2))
      (by rwa [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hx₀]) (neg_ne_zero.2 hx₀.ne')
    refine ⟨min δ η / 2, hx₀, ?_, ?_, ?_⟩
    · obtain ⟨y, hyV, hy⟩ := hdiscV ((min δ η / 2 : ℝ) : ℂ) (by
        rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx₀])
      exact ⟨y, hyV, hy, by rw [hy, hmdef]; exact s1.1⟩
    · obtain ⟨y, hyV, hy⟩ := hdiscV ((-(min δ η / 2) : ℝ) : ℂ) (by
        rwa [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hx₀])
      exact ⟨y, hyV, hy, by rw [hy, hmdef]; exact s2.1⟩
    · obtain ⟨y, hyV, hy⟩ := hdiscV (((min δ η / 2 : ℝ) : ℂ) * Complex.I) (by
        rwa [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hx₀])
      exact ⟨y, hyV, by rw [hy, hmdef]; exact s1.2⟩
  have hFp : ((κ ∘ FP) ∘ ι) p = c := by
    change κ (FP (ι p)) = c
    rw [hp, ← hmdef, hκc]
  refine ⟨(κ ∘ FP) ∘ ι, p, fun x => (ι x).re,
    ⟨hFsm, hac.trans hct, ⟨min ε δ₀, lt_min hε hδ₀, hin⟩, ⟨min ε δ₂, lt_min hε hδ₂, hout⟩, hIoo,
      fun x hx => by rw [(hcritF x).1 hx]; exact hndp⟩, ?_, hFp, ?_, ?_,
    Complex.continuous_re.comp h.1.continuous, ?_, h.re_inCollar_inl_neg, h.re_inCollar_inr_pos,
    ?_⟩
  · ext x
    exact hcritF x
  · intro hmin
    obtain ⟨x₀, -, ⟨y, hyV, -, hy⟩, -, -⟩ := hpts _ hmin
    have h1 : ((κ ∘ FP) ∘ ι) y < c := (hmono hy).trans_eq hκc
    have h2 : ((κ ∘ FP) ∘ ι) p ≤ ((κ ∘ FP) ∘ ι) y := hyV
    rw [hFp] at h2
    exact absurd h1 (not_lt.2 h2)
  · intro hmax
    obtain ⟨x₀, -, -, -, ⟨y, hyV, hy⟩⟩ := hpts _ hmax
    have h1 : c < ((κ ∘ FP) ∘ ι) y := hκc.symm.trans_lt (hmono hy)
    have h2 : ((κ ∘ FP) ∘ ι) y ≤ ((κ ∘ FP) ∘ ι) p := hyV
    rw [hFp] at h2
    exact absurd h1 (not_lt.2 h2)
  · intro x hx
    have h1 : FP 0 ≤ FP (ι x) := haxis (ι x) (hmem x) hx
    rw [← hmdef] at h1
    exact hκc.symm.trans_le (hmono.monotone h1)
  · intro V hV
    obtain ⟨x₀, hx₀, ⟨y, hyV, hyι, hy⟩, ⟨y', hyV', hyι', hy'⟩, -⟩ := hpts V hV
    refine ⟨⟨y', hyV', (hmono hy').trans_eq hκc, ?_⟩, ⟨y, hyV, (hmono hy).trans_eq hκc, ?_⟩⟩
    · change (ι y').re < 0
      rw [hyι', Complex.ofReal_re]
      linarith
    · change 0 < (ι y).re
      rw [hyι, Complex.ofReal_re]
      exact hx₀

/-- The pair of pants has an adapted Morse function with one critical point, a saddle, and a
continuous function `σ` (the real part in the planar model) which is negative on the collar of
the first incoming circle, positive on the collar of the second, takes both signs on points
below the critical level arbitrarily near the critical point, and vanishes only at or above the
critical level. -/
theorem exists_isMorseOn_pants {a c t : ℝ} (hac : a < c) (hct : c < t) :
    ∃ (F : pants.carrier → ℝ) (p : pants.carrier) (σ : pants.carrier → ℝ),
      IsMorseOn pants F a t ∧ criticalSet pants F = {p} ∧ F p = c ∧ ¬ IsLocalMin F p ∧
      ¬ IsLocalMax F p ∧ Continuous σ ∧ (∀ x, σ x = 0 → c ≤ F x) ∧
      (∀ q : EuclideanHalfSpace 1 × Circle, σ (pants.inCollar (q.1, Sum.inl q.2)) < 0) ∧
      (∀ q : EuclideanHalfSpace 1 × Circle, 0 < σ (pants.inCollar (q.1, Sum.inr q.2))) ∧
      ∀ U ∈ 𝓝 p, (∃ x ∈ U, F x < c ∧ σ x < 0) ∧ ∃ x ∈ U, F x < c ∧ 0 < σ x := by
  obtain ⟨ι, hι⟩ := pants_spec
  exact hι.exists_isMorseOn hac hct

/-- The reversed pair of pants has an adapted Morse function with one critical point, a
saddle. -/
theorem exists_isMorseOn_copants {a c t : ℝ} (hac : a < c) (hct : c < t) :
    ∃ (F : copants.carrier → ℝ) (p : copants.carrier), IsMorseOn copants F a t ∧
      criticalSet copants F = {p} ∧ F p = c ∧ ¬ IsLocalMin F p ∧ ¬ IsLocalMax F p := by
  obtain ⟨F, p, σ, hF, hcrit, hFp, hmin, hmax, -⟩ :=
    exists_isMorseOn_pants (a := a) (c := a + t - c) (t := t) (by linarith) (by linarith)
  refine ⟨fun x => a + t - F x, p, hF.reverse, (criticalSet_reverse F (a + t)).trans hcrit, ?_,
    fun h => hmax ?_, fun h => hmin ?_⟩
  · change a + t - F p = c
    rw [hFp]
    ring
  · exact h.mono fun x hx => by
      have hx' : a + t - F p ≤ a + t - F x := hx
      exact show F x ≤ F p by linarith
  · exact h.mono fun x hx => by
      have hx' : a + t - F x ≤ a + t - F p := hx
      exact show F p ≤ F x by linarith

end Pants

end BordismB
