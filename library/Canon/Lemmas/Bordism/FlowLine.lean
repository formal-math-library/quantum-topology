/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/Geometry/Manifold/IntegralCurve/ExistUnique.lean
  Copyright (c) 2023 Winston Yin. Authors: Winston Yin
-/
/-
Flow lines of a gradient-like vector field on a two-dimensional bordism.
-/
import Canon.Lemmas.Bordism.GradientLike
import Canon.Lemmas.Bordism.MorseChart
import Canon.Manifold.HalfLine
import Canon.Lemmas.Manifold.HalfLine
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Geometry.Manifold.IntegralCurve.Transform
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Flow lines of a gradient-like vector field

Let `f` be an adapted Morse function on a two-dimensional bordism `W` and `X` a gradient-like
vector field of `f` (`BordismB.IsGradientLike W f X`).  A flow line of duration `τ ≥ 0` from `x`
to `x'` (`BordismB.FlowsTo W f X τ x x'`) is an integral curve of `X` on `[0, τ]` which avoids
the critical points.  This file contains the elementary calculus of flow lines.

## Main results

* `Manifold.eqOn_Icc_of_isMIntegralCurveOn`: two integral curves on a closed interval with the
  same starting point agree, when the vector field is continuously differentiable along the
  first one.  Boundary points are allowed: both curves stay in the manifold, and in a chart the
  vector field is Lipschitz on the range of the model.
* `Manifold.IsMIntegralCurveOn.concat`, `Manifold.IsMIntegralCurveOn.reverse`: integral curves
  on adjacent closed intervals concatenate, and an integral curve run backwards is an integral
  curve of the opposite field.
* `BordismB.IsMorseOn.exists_inCollar_eq`, `BordismB.IsMorseOn.exists_outCollar_eq`: the points
  where `f` is close to its value at an end lie in the collar of that end, at the collar
  coordinate given by `f`.
* `BordismB.FlowsTo.apply_eq`: `f` increases at unit speed along a flow line.
* `BordismB.FlowsTo.unique_right`, `BordismB.FlowsTo.unique_left`: a flow line is determined by
  its duration and its starting point, or its end point.
* `BordismB.FlowsTo.refl`, `BordismB.FlowsTo.trans`, `BordismB.FlowsTo.exists_split`: flow lines of
  duration zero, concatenation and splitting.
* `BordismB.IsGradientLike.exists_flowsTo_inCollar`,
  `BordismB.IsGradientLike.exists_flowsTo_outCollar`: near the two ends the lines of the collars
  are flow lines.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace Manifold

section Unique

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {v : (x : M) → TangentSpace I x} {γ γ' : ℝ → M}

/-- Two integral curves on an interval `[t₀, b]` which start at the same point, at which the
vector field is continuously differentiable, agree on a shorter interval `[t₀, t₀ + δ]`.  The
starting point may lie on the boundary. -/
theorem exists_eqOn_Icc_of_isMIntegralCurveOn {t₀ b : ℝ} (hb : t₀ < b)
    (hγ : IsMIntegralCurveOn γ v (Icc t₀ b)) (hγ' : IsMIntegralCurveOn γ' v (Icc t₀ b))
    (hv : ContMDiffAt I I.tangent 1 (fun x => (⟨x, v x⟩ : TangentBundle I M)) (γ t₀))
    (h : γ t₀ = γ' t₀) : ∃ δ : ℝ, 0 < δ ∧ EqOn γ γ' (Icc t₀ (t₀ + δ)) := by
  -- the vector field read in the chart at the starting point
  set V : E → E := fun x ↦
    tangentCoordChange I ((extChartAt I (γ t₀)).symm x) (γ t₀) ((extChartAt I (γ t₀)).symm x)
      (v ((extChartAt I (γ t₀)).symm x)) with hV
  rw [contMDiffAt_iff] at hv
  obtain ⟨_, hv⟩ := hv
  obtain ⟨K, S, hS, hlip⟩ : ∃ K, ∃ S ∈ 𝓝[range I] (extChartAt I (γ t₀) (γ t₀)),
      LipschitzOnWith K V S := hv.snd.exists_lipschitzOnWith I.convex_range
  obtain ⟨O, hO, hpO, hOS⟩ := mem_nhdsWithin.1 hS
  -- near the starting time both curves are in the chart and in the Lipschitz region
  have hnear : ∀ {g : ℝ → M}, IsMIntegralCurveOn g v (Icc t₀ b) → g t₀ = γ t₀ →
      ∀ᶠ t in 𝓝[≥] t₀, g t ∈ (extChartAt I (γ t₀)).source ∧ extChartAt I (γ t₀) (g t) ∈ S := by
    intro g hg hg0
    have hc : ContinuousWithinAt g (Icc t₀ b) t₀ := hg.continuousWithinAt ⟨le_rfl, hb.le⟩
    rw [← nhdsWithin_Icc_eq_nhdsGE hb]
    have hsrc : (extChartAt I (γ t₀)).source ∈ 𝓝 (g t₀) := by
      rw [hg0]
      exact extChartAt_source_mem_nhds (γ t₀)
    have h1 : ∀ᶠ t in 𝓝[Icc t₀ b] t₀, g t ∈ (extChartAt I (γ t₀)).source :=
      hc.preimage_mem_nhdsWithin hsrc
    have h2 : ∀ᶠ t in 𝓝[Icc t₀ b] t₀, extChartAt I (γ t₀) (g t) ∈ O := by
      have hca : ContinuousAt (extChartAt I (γ t₀)) (g t₀) :=
        continuousAt_extChartAt' (mem_of_mem_nhds hsrc)
      have hc' : ContinuousWithinAt (fun t => extChartAt I (γ t₀) (g t)) (Icc t₀ b) t₀ :=
        hca.comp_continuousWithinAt hc
      have hO' : O ∈ 𝓝 (extChartAt I (γ t₀) (g t₀)) := by
        rw [hg0]
        exact hO.mem_nhds hpO
      exact hc'.preimage_mem_nhdsWithin hO'
    filter_upwards [h1, h2] with t ht1 ht2
    exact ⟨ht1, hOS ⟨ht2, by rw [extChartAt_coe]; exact mem_range_self _⟩⟩
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 ((hnear hγ rfl).and (hnear hγ' h.symm))
  set c := min u b with hc
  have hct : t₀ < c := lt_min hu hb
  have hcb : c ≤ b := min_le_right _ _
  have hcu : c ≤ u := min_le_left _ _
  -- the two curves read in the chart solve the same differential equation
  have hode : ∀ {g : ℝ → M}, IsMIntegralCurveOn g v (Icc t₀ b) → g t₀ = γ t₀ →
      (∀ t ∈ Icc t₀ u, g t ∈ (extChartAt I (γ t₀)).source ∧ extChartAt I (γ t₀) (g t) ∈ S) →
      ContinuousOn (extChartAt I (γ t₀) ∘ g) (Icc t₀ c) ∧
      (∀ t ∈ Ico t₀ c, HasDerivWithinAt (extChartAt I (γ t₀) ∘ g)
        (V ((extChartAt I (γ t₀) ∘ g) t)) (Ici t) t) ∧
      ∀ t ∈ Ico t₀ c, (extChartAt I (γ t₀) ∘ g) t ∈ S := by
    intro g hg hg0 hgS
    refine ⟨?_, fun t ht => ?_, fun t ht => (hgS t ⟨ht.1, ht.2.le.trans hcu⟩).2⟩
    · exact (continuousOn_extChartAt (γ t₀)).comp
        (hg.continuousOn.mono (Icc_subset_Icc_right hcb))
        fun t ht => (hgS t ⟨ht.1, ht.2.trans hcu⟩).1
    · have hsrc := (hgS t ⟨ht.1, ht.2.le.trans hcu⟩).1
      have htb : t ∈ Icc t₀ b := ⟨ht.1, ht.2.le.trans hcb⟩
      have hd := hg.hasDerivWithinAt (t₀ := t₀) htb (by rw [hg0]; exact hsrc)
      rw [hg0] at hd
      have hVt : V ((extChartAt I (γ t₀) ∘ g) t) =
          tangentCoordChange I (g t) (γ t₀) (g t) (v (g t)) := by
        have hl : (extChartAt I (γ t₀)).symm ((extChartAt I (γ t₀) ∘ g) t) = g t :=
          (extChartAt I (γ t₀)).left_inv hsrc
        rw [hV]
        simp only
        rw [hl]
      rw [hVt]
      exact hd.mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Icc_mem_nhdsGE (ht.2.trans_le hcb)) (Icc_subset_Icc_left ht.1))
  obtain ⟨h1, h2, h3⟩ := hode hγ rfl fun t ht => (hsub ht).1
  obtain ⟨h1', h2', h3'⟩ := hode hγ' h.symm fun t ht => (hsub ht).2
  have heq : EqOn (extChartAt I (γ t₀) ∘ γ) (extChartAt I (γ t₀) ∘ γ') (Icc t₀ c) :=
    ODE_solution_unique_of_mem_Icc_right (v := fun _ => V) (s := fun _ => S) (K := K)
      (fun _ _ => hlip) h1 h2 h3 h1' h2' h3' (by simp only [Function.comp_apply, h])
  refine ⟨c - t₀, sub_pos.2 hct, fun t ht => ?_⟩
  have ht' : t ∈ Icc t₀ c := ⟨ht.1, by linarith [ht.2]⟩
  exact (extChartAt I (γ t₀)).injOn (hsub ⟨ht'.1, ht'.2.trans hcu⟩).1.1
    (hsub ⟨ht'.1, ht'.2.trans hcu⟩).2.1 (heq ht')

/-- **Uniqueness of integral curves on a closed interval.**  Two integral curves on `[a, b]`
which start at the same point agree, provided the vector field is continuously differentiable
at the points of the first one.  The curves may start or end on the boundary. -/
theorem eqOn_Icc_of_isMIntegralCurveOn [T2Space M] {a b : ℝ}
    (hγ : IsMIntegralCurveOn γ v (Icc a b)) (hγ' : IsMIntegralCurveOn γ' v (Icc a b))
    (hv : ∀ t ∈ Ico a b,
      ContMDiffAt I I.tangent 1 (fun x => (⟨x, v x⟩ : TangentBundle I M)) (γ t))
    (h : γ a = γ' a) : EqOn γ γ' (Icc a b) := by
  have hcl : IsClosed ({t | γ t = γ' t} ∩ Icc a b) := by
    have h1 : IsClosed {t : Icc a b | γ t = γ' t} :=
      isClosed_eq hγ.continuousOn.domRestrict hγ'.continuousOn.domRestrict
    have h2 : {t | γ t = γ' t} ∩ Icc a b = Subtype.val '' {t : Icc a b | γ t = γ' t} := by
      ext t
      simp only [mem_inter_iff, mem_ofPred_eq, mem_image, Subtype.exists, exists_and_right,
        exists_eq_right]
      exact ⟨fun ht => ⟨ht.2, ht.1⟩, fun ⟨ht, ht'⟩ => ⟨ht', ht⟩⟩
    rw [h2]
    exact isClosed_Icc.isClosedEmbedding_subtypeVal.isClosedMap _ h1
  refine hcl.Icc_subset_of_forall_mem_nhdsWithin (s := {t | γ t = γ' t}) h fun t ht => ?_
  obtain ⟨δ, hδ, heq⟩ := exists_eqOn_Icc_of_isMIntegralCurveOn ht.2.2
    (hγ.mono (Icc_subset_Icc_left ht.2.1)) (hγ'.mono (Icc_subset_Icc_left ht.2.1))
    (hv t ht.2) ht.1
  exact Filter.mem_of_superset (Ioc_mem_nhdsGT (lt_add_of_pos_right t hδ))
    fun s hs => heq ⟨hs.1.le, hs.2⟩

end Unique

section Curves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {v : (x : M) → TangentSpace I x}

/-- Every curve is an integral curve on a set with one point. -/
theorem isMIntegralCurveOn_singleton (γ : ℝ → M) (v : (x : M) → TangentSpace I x) (t : ℝ) :
    IsMIntegralCurveOn γ v {t} := by
  intro s hs
  obtain rfl : s = t := hs
  refine ⟨continuousWithinAt_singleton, ?_⟩
  have hsub : ((extChartAt 𝓘(ℝ, ℝ) s).symm ⁻¹' {s} ∩ range 𝓘(ℝ, ℝ)).Subsingleton := by
    simp only [mfld_simps]
    exact subsingleton_singleton
  exact HasFDerivWithinAt.of_subsingleton (E := ℝ) hsub

/-- A curve which agrees on a set with an integral curve on that set is an integral curve on
it. -/
theorem IsMIntegralCurveOn.congr_eqOn {γ γ' : ℝ → M} {s : Set ℝ} (h : IsMIntegralCurveOn γ v s)
    (heq : EqOn γ' γ s) : IsMIntegralCurveOn γ' v s := by
  intro t ht
  have h1 := (h t ht).congr_mono (fun x hx => heq hx) (heq ht) subset_rfl
  have e : γ' t = γ t := heq ht
  rw [e]
  exact h1

/-- Two integral curves on adjacent closed intervals which agree at the common end point form
an integral curve on the union. -/
theorem IsMIntegralCurveOn.concat {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) {γ₁ γ₂ : ℝ → M}
    (h₁ : IsMIntegralCurveOn γ₁ v (Icc a b)) (h₂ : IsMIntegralCurveOn γ₂ v (Icc b c))
    (h : γ₁ b = γ₂ b) :
    IsMIntegralCurveOn (fun t => if t ≤ b then γ₁ t else γ₂ t) v (Icc a c) := by
  have hA : IsMIntegralCurveOn (fun t => if t ≤ b then γ₁ t else γ₂ t) v (Icc a b) :=
    h₁.congr_eqOn fun t ht => if_pos ht.2
  have hB : IsMIntegralCurveOn (fun t => if t ≤ b then γ₁ t else γ₂ t) v (Icc b c) := by
    refine h₂.congr_eqOn fun t ht => ?_
    rcases ht.1.eq_or_lt with hbt | hbt
    · subst hbt
      simp only [le_refl, if_true]
      exact h
    · exact if_neg (not_le.2 hbt)
  intro t ht
  rcases lt_trichotomy t b with htb | rfl | htb
  · refine (hA t ⟨ht.1, htb.le⟩).mono_of_mem_nhdsWithin ?_
    exact mem_nhdsWithin.2 ⟨Iio b, isOpen_Iio, htb, fun s hs => ⟨hs.2.1, hs.1.le⟩⟩
  · have := (hA t ⟨hab, le_rfl⟩).union (hB t ⟨le_rfl, hbc⟩)
    rwa [Icc_union_Icc_eq_Icc hab hbc] at this
  · refine (hB t ⟨htb.le, ht.2⟩).mono_of_mem_nhdsWithin ?_
    exact mem_nhdsWithin.2 ⟨Ioi b, isOpen_Ioi, htb, fun s hs => ⟨hs.1.le, hs.2.2⟩⟩

/-- An integral curve on `[0, τ]` run backwards is an integral curve of the opposite vector
field. -/
theorem IsMIntegralCurveOn.reverse {γ : ℝ → M} {τ : ℝ} (h : IsMIntegralCurveOn γ v (Icc 0 τ)) :
    IsMIntegralCurveOn (fun t => γ (τ - t)) ((-1 : ℝ) • v) (Icc 0 τ) := by
  have h1 := (h.comp_mul (-1)).comp_add (-τ)
  refine (h1.mono ?_).congr_eqOn fun t _ => ?_
  · intro t ht
    simp only [mem_ofPred_eq, mem_Icc]
    constructor <;> linarith [ht.1, ht.2]
  · simp only [Function.comp_apply]
    congr 1
    ring

end Curves

section HalfLine

set_option backward.isDefEq.respectTransparency false in
/-- The differential of `u ↦ halfLineMk (φ u)` within a set on which `φ` is nonnegative: the
derivative of `φ` times the unit vector of the half line.  The end point of the half line is
allowed as a value. -/
theorem hasMFDerivWithinAt_halfLineMk_comp {φ : ℝ → ℝ} {φ' : ℝ} {S : Set ℝ} {t : ℝ}
    (hφ : HasDerivWithinAt φ φ' S t) (hS : ∀ u ∈ S, 0 ≤ φ u) (ht : t ∈ S) :
    HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 1) (fun u => halfLineMk (φ u)) S t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (φ' • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) := by
  refine ⟨continuous_halfLineMk.continuousAt.comp_continuousWithinAt hφ.continuousWithinAt, ?_⟩
  have h1 : HasFDerivWithinAt
      (fun u : ℝ => φ u • (EuclideanSpace.single (0 : Fin 1) (1 : ℝ) : EuclideanSpace ℝ (Fin 1)))
      ((1 : ℝ →L[ℝ] ℝ).smulRight (φ' • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) S t := by
    have h2 := hφ.hasFDerivWithinAt.smul_const
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ) : EuclideanSpace ℝ (Fin 1))
    refine h2.congr_fderiv (ContinuousLinearMap.ext fun c => ?_)
    simp [smul_smul]
  have hset : (extChartAt 𝓘(ℝ, ℝ) t).symm ⁻¹' S ∩ range 𝓘(ℝ, ℝ) = S := by
    simp only [mfld_simps]
  rw [hset]
  refine h1.congr (fun u hu => ?_) ?_
  · simp only [writtenInExtChartAt, extChartAt, chartAt_self_eq, mfld_simps]
    ext i
    rw [Subsingleton.elim i 0]
    simp [halfLineMk, max_eq_left (hS u hu)]
  · simp only [writtenInExtChartAt, extChartAt, chartAt_self_eq, mfld_simps]
    ext i
    rw [Subsingleton.elim i 0]
    simp [halfLineMk, max_eq_left (hS t ht)]

end HalfLine


end Manifold

namespace BordismB

variable {M N : ClosedOrientedManifold 1} {W : BordismB M N} {f : W.carrier → ℝ} {a b : ℝ}
  {X : (x : W.carrier) → TangentSpace (𝓡∂ 2) x}

/-- The set of points that are not critical for an adapted Morse function is open. -/
theorem IsMorseOn.isOpen_compl_criticalSet (h : IsMorseOn W f a b) :
    IsOpen (criticalSet W f)ᶜ :=
  (Manifold.isClosed_setOf_isCriticalPoint (h.contMDiff.of_le (by norm_num))).isOpen_compl

/-- The values of an adapted Morse function lie between the values at the two ends. -/
theorem IsMorseOn.mem_Icc (h : IsMorseOn W f a b) (x : W.carrier) : f x ∈ Icc a b := by
  by_cases hx : x ∈ (𝓡∂ 2).boundary W.carrier
  · rw [W.boundary_eq] at hx
    rcases hx with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · obtain ⟨ε, hε, hf⟩ := h.inCollar
      have hq0 : q.1.1 0 = 0 := hq
      rw [hf q (by rw [hq0]; exact hε), hq0, add_zero]
      exact ⟨le_rfl, h.lt.le⟩
    · obtain ⟨ε, hε, hf⟩ := h.outCollar
      have hq0 : q.1.1 0 = 0 := hq
      rw [hf q (by rw [hq0]; exact hε), hq0, sub_zero]
      exact ⟨h.lt.le, le_rfl⟩
  · exact Ioo_subset_Icc_self (h.mem_Ioo x hx)

/-- FL0 (collar levels): points of small height lie in the in-collar. -/
theorem IsMorseOn.exists_inCollar_eq (h : IsMorseOn W f a b) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x, f x < a + ε →
      ∃ y : M.carrier, W.inCollar (halfLineMk (f x - a), y) = x := by
  obtain ⟨ε₀, hε₀, hf⟩ := h.inCollar
  obtain ⟨ε₁, hε₁, hf₁⟩ := h.outCollar
  -- the part of the collar near the incoming end is open
  have hopen : IsOpen (W.inCollar '' {p : EuclideanHalfSpace 1 × M.carrier | p.1.1 0 < ε₀}) :=
    W.isLocalDiffeomorph_inCollar.isOpenMap _
      (isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const)
  have hK : IsCompact (W.inCollar '' {p : EuclideanHalfSpace 1 × M.carrier | p.1.1 0 < ε₀})ᶜ :=
    hopen.isClosed_compl.isCompact
  -- the value `a` is not taken on its complement
  have ha : a ∉ f '' (W.inCollar '' {p : EuclideanHalfSpace 1 × M.carrier | p.1.1 0 < ε₀})ᶜ := by
    rintro ⟨x, hxK, hxa⟩
    by_cases hx : x ∈ (𝓡∂ 2).boundary W.carrier
    · rw [W.boundary_eq] at hx
      rcases hx with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · have hq0 : q.1.1 0 = 0 := hq
        exact hxK ⟨q, by rw [mem_ofPred_eq, hq0]; exact hε₀, rfl⟩
      · have hq0 : q.1.1 0 = 0 := hq
        rw [hf₁ q (by rw [hq0]; exact hε₁), hq0, sub_zero] at hxa
        exact h.lt.ne' hxa
    · exact (h.mem_Ioo x hx).1.ne' hxa
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
    (hK.image h.contMDiff.continuous).isClosed.isOpen_compl a ha
  refine ⟨ε, hε, fun x hx => ?_⟩
  have hxU : x ∈ W.inCollar '' {p : EuclideanHalfSpace 1 × M.carrier | p.1.1 0 < ε₀} := by
    by_contra hxK
    have hmem : f x ∈ Metric.ball a ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [(h.mem_Icc x).1]
    exact hball hmem ⟨x, hxK, rfl⟩
  obtain ⟨q, hq, rfl⟩ := hxU
  refine ⟨q.2, ?_⟩
  rw [hf q hq, add_sub_cancel_left]
  have hq' : halfLineMk (q.1.1 0) = q.1 := Manifold.halfLineMk_coord q.1
  rw [hq']

/-- FL0' (collar levels): points of large height lie in the out-collar. -/
theorem IsMorseOn.exists_outCollar_eq (h : IsMorseOn W f a b) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x, b - ε < f x →
      ∃ y : N.carrier, W.outCollar (halfLineMk (b - f x), y) = x := by
  obtain ⟨ε₀, hε₀, hf⟩ := h.outCollar
  obtain ⟨ε₁, hε₁, hf₁⟩ := h.inCollar
  -- the part of the collar near the outgoing end is open
  have hopen : IsOpen (W.outCollar '' {p : EuclideanHalfSpace 1 × N.carrier | p.1.1 0 < ε₀}) :=
    W.isLocalDiffeomorph_outCollar.isOpenMap _
      (isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const)
  have hK : IsCompact (W.outCollar '' {p : EuclideanHalfSpace 1 × N.carrier | p.1.1 0 < ε₀})ᶜ :=
    hopen.isClosed_compl.isCompact
  -- the value `b` is not taken on its complement
  have hb : b ∉ f '' (W.outCollar '' {p : EuclideanHalfSpace 1 × N.carrier | p.1.1 0 < ε₀})ᶜ := by
    rintro ⟨x, hxK, hxb⟩
    by_cases hx : x ∈ (𝓡∂ 2).boundary W.carrier
    · rw [W.boundary_eq] at hx
      rcases hx with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · have hq0 : q.1.1 0 = 0 := hq
        rw [hf₁ q (by rw [hq0]; exact hε₁), hq0, add_zero] at hxb
        exact h.lt.ne hxb
      · have hq0 : q.1.1 0 = 0 := hq
        exact hxK ⟨q, by rw [mem_ofPred_eq, hq0]; exact hε₀, rfl⟩
    · exact (h.mem_Ioo x hx).2.ne hxb
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
    (hK.image h.contMDiff.continuous).isClosed.isOpen_compl b hb
  refine ⟨ε, hε, fun x hx => ?_⟩
  have hxU : x ∈ W.outCollar '' {p : EuclideanHalfSpace 1 × N.carrier | p.1.1 0 < ε₀} := by
    by_contra hxK
    have hmem : f x ∈ Metric.ball b ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [(h.mem_Icc x).2]
    exact hball hmem ⟨x, hxK, rfl⟩
  obtain ⟨q, hq, rfl⟩ := hxU
  refine ⟨q.2, ?_⟩
  rw [hf q hq, sub_sub_cancel]
  have hq' : halfLineMk (q.1.1 0) = q.1 := Manifold.halfLineMk_coord q.1
  rw [hq']

/-- A gradient-like vector field is smooth at every point that is not critical. -/
theorem IsGradientLike.contMDiffAt (hX : IsGradientLike W f X) (h : IsMorseOn W f a b)
    {x : W.carrier} (hx : x ∉ criticalSet W f) :
    ContMDiffAt (𝓡∂ 2) (𝓡∂ 2).tangent ∞
      (fun x => (⟨x, X x⟩ : TangentBundle (𝓡∂ 2) W.carrier)) x :=
  (hX.contMDiffOn x hx).contMDiffAt (h.isOpen_compl_criticalSet.mem_nhds hx)

/-- The function is differentiable at the points that are not critical for it, when it has a
gradient-like vector field. -/
theorem IsGradientLike.mdifferentiableAt (hX : IsGradientLike W f X) {x : W.carrier}
    (hx : x ∉ criticalSet W f) : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ) f x := by
  by_contra hd
  have h1 := hX.mfderiv_apply x hx
  rw [mfderiv_zero_of_not_mdifferentiableAt hd] at h1
  exact (zero_ne_one : (0 : ℝ) ≠ 1) h1

set_option backward.isDefEq.respectTransparency false in
/-- FL1: the function increases at unit speed along the flow. -/
theorem FlowsTo.apply_eq (hX : IsGradientLike W f X) {τ : ℝ} {x x' : W.carrier}
    (hf : FlowsTo W f X τ x x') : f x' = f x + τ := by
  obtain ⟨hτ, γ, rfl, rfl, hγ, hc⟩ := hf
  have hd : ∀ t ∈ Icc 0 τ, HasDerivWithinAt (fun t => f (γ t) - t) 0 (Icc 0 τ) t := by
    intro t ht
    have h1 := HasMFDerivAt.comp_hasMFDerivWithinAt t
      (hX.mdifferentiableAt (hc t ht)).hasMFDerivAt (hγ t ht)
    have h3 : HasDerivWithinAt (f ∘ γ) 1 (Icc 0 τ) t := by
      rw [hasDerivWithinAt_iff_hasFDerivWithinAt, ← hasMFDerivWithinAt_iff_hasFDerivWithinAt]
      refine h1.congr_mfderiv (ContinuousLinearMap.ext fun c => ?_)
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, map_smul,
        hX.mfderiv_apply (γ t) (hc t ht)]
      rfl
    have h4 := h3.sub (hasDerivWithinAt_id t (Icc 0 τ))
    rw [sub_self] at h4
    exact h4
  have hconst := constant_of_has_deriv_right_zero
    (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))) τ ⟨hτ, le_rfl⟩
  simp only [sub_zero] at hconst
  linarith

/-- FL2: the end point of a flow line is determined by its starting point and its duration. -/
theorem FlowsTo.unique_right (h : IsMorseOn W f a b) (hX : IsGradientLike W f X) {τ : ℝ}
    {x x₁ x₂ : W.carrier} (h₁ : FlowsTo W f X τ x x₁) (h₂ : FlowsTo W f X τ x x₂) : x₁ = x₂ := by
  obtain ⟨hτ, γ₁, h0, rfl, hγ₁, hc₁⟩ := h₁
  obtain ⟨-, γ₂, h0', rfl, hγ₂, -⟩ := h₂
  exact Manifold.eqOn_Icc_of_isMIntegralCurveOn hγ₁ hγ₂
    (fun t ht => (hX.contMDiffAt h (hc₁ t ⟨ht.1, ht.2.le⟩)).of_le (by norm_num))
    (h0.trans h0'.symm) ⟨hτ, le_rfl⟩

/-- FL2': the starting point of a flow line is determined by its end point and its duration. -/
theorem FlowsTo.unique_left (h : IsMorseOn W f a b) (hX : IsGradientLike W f X) {τ : ℝ}
    {x₁ x₂ x' : W.carrier} (h₁ : FlowsTo W f X τ x₁ x') (h₂ : FlowsTo W f X τ x₂ x') :
    x₁ = x₂ := by
  obtain ⟨hτ, γ₁, rfl, h1, hγ₁, hc₁⟩ := h₁
  obtain ⟨-, γ₂, rfl, h1', hγ₂, -⟩ := h₂
  have hsm : ∀ t ∈ Ico 0 τ, ContMDiffAt (𝓡∂ 2) (𝓡∂ 2).tangent 1
      (fun x => (⟨x, ((-1 : ℝ) • X) x⟩ : TangentBundle (𝓡∂ 2) W.carrier)) (γ₁ (τ - t)) := by
    intro t ht
    have h2 : ContMDiffAt (𝓡∂ 2) (𝓡∂ 2).tangent 1
        (fun x => (⟨x, X x⟩ : TangentBundle (𝓡∂ 2) W.carrier)) (γ₁ (τ - t)) :=
      (hX.contMDiffAt h (hc₁ (τ - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)).of_le
        (by norm_num)
    exact ContMDiffAt.const_smul_section h2
  have key := Manifold.eqOn_Icc_of_isMIntegralCurveOn hγ₁.reverse hγ₂.reverse hsm
    (by simp only [sub_zero]; exact h1.trans h1'.symm) ⟨hτ, le_rfl⟩
  simpa using key

set_option backward.isDefEq.respectTransparency false in
/-- The differential of a line of a collar, run at the speed `φ'`: the differential of the collar
applied to `φ'` times the unit vector of the half line. -/
theorem hasMFDerivWithinAt_collar_line {L : ClosedOrientedManifold 1}
    {c : EuclideanHalfSpace 1 × L.carrier → W.carrier}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c) {φ : ℝ → ℝ} {φ' : ℝ} {S : Set ℝ}
    {t : ℝ} (hφ : HasDerivWithinAt φ φ' S t) (hS : ∀ u ∈ S, 0 ≤ φ u) (ht : t ∈ S)
    (y : L.carrier) :
    HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun u => c (halfLineMk (φ u), y)) S t
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (φ' • mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) c (halfLineMk (φ t), y)
          ((EuclideanSpace.single 0 1, 0) :
            TangentSpace ((𝓡∂ 1).prod (𝓡 1)) (halfLineMk (φ t), y)))) := by
  have h1 := (Manifold.hasMFDerivWithinAt_halfLineMk_comp hφ hS ht).prodMk
    (hasMFDerivWithinAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 1) y S t)
  have h2 : HasMFDerivAt ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) c (halfLineMk (φ t), y)
      (mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) c (halfLineMk (φ t), y)) :=
    ((hc _).contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
  have h3 := HasMFDerivAt.comp_hasMFDerivWithinAt t h2 h1
  refine h3.congr_mfderiv (ContinuousLinearMap.ext fun r => ?_)
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, ← map_smul,
    ← map_smul]
  congr 1
  refine Prod.ext ?_ ?_
  · rfl
  · show (0 : EuclideanSpace ℝ (Fin 1)) =
      (1 : ℝ →L[ℝ] ℝ) r • φ' • (0 : EuclideanSpace ℝ (Fin 1))
    rw [smul_zero, smul_zero]

/-- FL3: a point that is not critical flows to itself in time zero. -/
theorem FlowsTo.refl {x : W.carrier} (hx : x ∉ criticalSet W f) : FlowsTo W f X 0 x x := by
  refine ⟨le_rfl, fun _ => x, rfl, rfl, ?_, fun _ _ => hx⟩
  rw [Icc_self]
  exact Manifold.isMIntegralCurveOn_singleton _ _ _

/-- FL3': flow lines concatenate. -/
theorem FlowsTo.trans {τ σ : ℝ} {x y z : W.carrier} (h₁ : FlowsTo W f X τ x y)
    (h₂ : FlowsTo W f X σ y z) : FlowsTo W f X (τ + σ) x z := by
  obtain ⟨hτ, γ₁, rfl, rfl, hγ₁, hc₁⟩ := h₁
  obtain ⟨hσ, γ₂, h0, rfl, hγ₂, hc₂⟩ := h₂
  have hγ₂' : IsMIntegralCurveOn (γ₂ ∘ (· + -τ)) X (Icc τ (τ + σ)) := by
    refine (hγ₂.comp_add (-τ)).mono fun t ht => ?_
    simp only [mem_ofPred_eq, mem_Icc]
    constructor <;> linarith [ht.1, ht.2]
  have hcat := hγ₁.concat hτ (le_add_of_nonneg_right hσ) hγ₂'
    (by simp only [Function.comp_apply, add_neg_cancel]; exact h0.symm)
  refine ⟨add_nonneg hτ hσ, _, ?_, ?_, hcat, fun s hs => ?_⟩
  · simp only [hτ, if_true]
  · by_cases hσ0 : τ + σ ≤ τ
    · have : σ = 0 := le_antisymm (by linarith) hσ
      subst this
      simp only [add_zero, le_refl, if_true]
      exact h0.symm
    · simp only [hσ0, if_false, Function.comp_apply]
      congr 1
      ring
  · by_cases hs' : s ≤ τ
    · simp only [hs', if_true]
      exact hc₁ s ⟨hs.1, hs'⟩
    · simp only [hs', if_false, Function.comp_apply]
      exact hc₂ _ ⟨by linarith [not_le.1 hs'], by linarith [hs.2]⟩

/-- FL3'': flow lines split at intermediate times. -/
theorem FlowsTo.exists_split {τ σ : ℝ} {x z : W.carrier} (h : FlowsTo W f X τ x z)
    (hσ : σ ∈ Icc 0 τ) : ∃ y, FlowsTo W f X σ x y ∧ FlowsTo W f X (τ - σ) y z := by
  obtain ⟨hτ, γ, rfl, rfl, hγ, hc⟩ := h
  refine ⟨γ σ, ⟨hσ.1, γ, rfl, rfl, hγ.mono (Icc_subset_Icc_right hσ.2),
    fun s hs => hc s ⟨hs.1, hs.2.trans hσ.2⟩⟩,
    ⟨sub_nonneg.2 hσ.2, γ ∘ (· + σ), by simp, by simp, ?_, fun s hs => ?_⟩⟩
  · refine (hγ.comp_add σ).mono fun t ht => ?_
    simp only [mem_ofPred_eq, mem_Icc]
    constructor <;> linarith [ht.1, ht.2, hσ.1]
  · exact hc _ ⟨by linarith [hs.1, hσ.1], by linarith [hs.2]⟩

/-- FL4: the lines of the in-collar are flow lines near the incoming end. -/
theorem IsGradientLike.exists_flowsTo_inCollar (h : IsMorseOn W f a b)
    (hX : IsGradientLike W f X) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (s₁ s₂ : ℝ) (y : M.carrier), 0 ≤ s₁ → s₁ ≤ s₂ → s₂ < ε →
      FlowsTo W f X (s₂ - s₁) (W.inCollar (halfLineMk s₁, y)) (W.inCollar (halfLineMk s₂, y)) := by
  obtain ⟨ε₁, hε₁, hX₁⟩ := hX.inCollar
  obtain ⟨ε₂, hε₂, hc⟩ := h.exists_inCollar_notMem_criticalSet
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun s₁ s₂ y h0 h12 h2 => ?_⟩
  have hcoord : ∀ u ∈ Icc 0 (s₂ - s₁), (halfLineMk (s₁ + u)).1 0 = s₁ + u := fun u hu =>
    Manifold.halfLineCoord_mk_of_nonneg (by linarith [hu.1])
  refine ⟨sub_nonneg.2 h12, fun u => W.inCollar (halfLineMk (s₁ + u), y), by simp, by simp,
    fun u hu => ?_, fun u hu => ?_⟩
  · have hd := hasMFDerivWithinAt_collar_line (W := W) W.isLocalDiffeomorph_inCollar
      (φ := fun u => s₁ + u) (φ' := 1) ((hasDerivWithinAt_id u _).const_add s₁)
      (fun v hv => by linarith [hv.1]) hu y
    rw [one_smul] at hd
    rw [hX₁ (halfLineMk (s₁ + u), y)
      (by rw [hcoord u hu]; linarith [hu.2, min_le_left ε₁ ε₂])]
    exact hd
  · exact hc _ (by rw [hcoord u hu]; linarith [hu.2, min_le_right ε₁ ε₂])

/-- FL4': the lines of the out-collar, run backwards, are flow lines near the outgoing end. -/
theorem IsGradientLike.exists_flowsTo_outCollar (h : IsMorseOn W f a b)
    (hX : IsGradientLike W f X) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (s₁ s₂ : ℝ) (y : N.carrier), 0 ≤ s₂ → s₂ ≤ s₁ → s₁ < ε →
      FlowsTo W f X (s₁ - s₂) (W.outCollar (halfLineMk s₁, y))
        (W.outCollar (halfLineMk s₂, y)) := by
  obtain ⟨ε₁, hε₁, hX₁⟩ := hX.outCollar
  obtain ⟨ε₂, hε₂, hc⟩ := h.exists_outCollar_notMem_criticalSet
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun s₁ s₂ y h0 h12 h2 => ?_⟩
  have hcoord : ∀ u ∈ Icc 0 (s₁ - s₂), (halfLineMk (s₁ - u)).1 0 = s₁ - u := fun u hu =>
    Manifold.halfLineCoord_mk_of_nonneg (by linarith [hu.2])
  refine ⟨sub_nonneg.2 h12, fun u => W.outCollar (halfLineMk (s₁ - u), y), by simp, by simp,
    fun u hu => ?_, fun u hu => ?_⟩
  · have hd := hasMFDerivWithinAt_collar_line (W := W) W.isLocalDiffeomorph_outCollar
      (φ := fun u => s₁ - u) (φ' := -1) ((hasDerivWithinAt_id u _).const_sub s₁)
      (fun v hv => by linarith [hv.2]) hu y
    rw [neg_one_smul] at hd
    rw [hX₁ (halfLineMk (s₁ - u), y)
      (by rw [hcoord u hu]; linarith [hu.1, min_le_left ε₁ ε₂])]
    exact hd
  · exact hc _ (by rw [hcoord u hu]; linarith [hu.1, min_le_right ε₁ ε₂])

end BordismB
