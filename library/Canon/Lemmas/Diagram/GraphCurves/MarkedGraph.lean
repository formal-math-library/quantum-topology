/-
A graph on a surface with double points is the graph of a marked diagram.
-/
import Canon.Lemmas.Diagram.GraphCurves.Branches
import Canon.Lemmas.Diagram.MarkedImage
import Canon.Lemmas.Manifold.CompactImmersion
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# Marked diagrams of a graph on a surface

A compact subset `K` of a surface is given with coordinates around each of its points in which it is
one axis or the union of both. It consists of the curves of a marked diagram, and the marked corners
can be chosen as the quadrants between the positive half-axes of these coordinates.

## Main statements

* `Diagram.GraphCurves.exists_markedDiagram_hasDerivAt`: the marked diagram.
* `Diagram.GraphCurves.eventually_quadrant`: quadrants bounded by the same half-branches agree.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Diagram.GraphCurves

open Checks.MarkedCorners Skein.SurfaceDiagram

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {K : Set F}

/-- **A graph on a surface consists of the curves of a marked diagram.** In the given coordinates
the two half-branches that bound the marked corner at a vertex start along positive half-axes. -/
theorem exists_markedDiagram_hasDerivAt [T2Space F] [IsManifold (𝓡∂ 2) ∞ F] (hK : IsCompact K)
    {e : K → OpenPartialHomeomorph F Plane} {A : K → Set (Fin 2)}
    (he : ∀ x, IsSmoothChart (𝓡 2) (e x)) (hxe : ∀ x : K, x.1 ∈ (e x).source)
    (hx0 : ∀ x : K, e x x.1 = 0) (hA0 : ∀ x, 0 ∈ A x)
    (hA : ∀ x, ∀ q ∈ (e x).source, q ∈ K ↔ ∃ k ∈ A x, e x q = e x q k • axisVec k) :
    ∃ (n : ℕ) (D : MarkedDiagram (𝓡∂ 2) F n), K = (⋃ k, range (D k)) ∧
      (∀ x : K, 1 ∈ A x ↔ ∃ i j s t, D i s = x ∧ D j t = x ∧ ¬ SameParam i j s t) ∧
      ∀ (x : K) i j s t, D i s = x → D j t = x → ¬ SameParam i j s t →
        ∃ k l, k ≠ l ∧ ∃ r > (0 : ℝ), ∃ r' > (0 : ℝ),
          HasDerivAt (fun τ => e x (D i (s + D.aheadSign i s * τ))) (r • axisVec k) 0 ∧
          HasDerivAt (fun τ => e x (D j (t + D.aheadSign j t * τ))) (r' • axisVec l) 0 := by
  classical
  obtain ⟨d, f, hf, hi⟩ := Manifold.exists_contMDiff_injective_mfderiv (I := 𝓡∂ 2) hK
  obtain ⟨n, g, hg, hgp, hgs⟩ := exists_curves hf hi hK
    fun x hx => ⟨e ⟨x, hx⟩, A ⟨x, hx⟩, he _, hxe ⟨x, hx⟩, hA _⟩
  replace hgp (i j s t) : g i s = g j t ↔ SameParam i j s t := hgp i j s t
  have hgB (i s) : g i s ∈ branches f K := (hg _).2 ⟨i, s, rfl⟩
  let P : Fin n → ℝ → K := fun i s => ⟨(g i s).1, fst_mem_of_mem_branches (hgB i s)⟩
  choose k hk hline _ r hr hd using fun i s => exists_hasDerivAt (he (P i s)) hf hi (hA (P i s))
    (hgB i) (hgs i s).1 (hgs i s).2 (hxe (P i s))
  have hne {i j s t} (hx : P i s = P j t) (hst : ¬ SameParam i j s t) : k i s ≠ k j t := by
    intro hkk
    refine hst ((hgp i j s t).1 (Prod.ext (congrArg Subtype.val hx) ?_))
    have h1 : (g i s).1 = (P i s : F) := rfl
    have h2 : (g j t).1 = (P j t : F) := rfl
    rw [← hline, ← hline, hkk, h1, h2, hx]
  let γ : Fin n → ℝ → F := fun i t => (g i t).1
  have hγ (i) : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (γ i) := fun t => contMDiffAt_fst.comp t (hgs i t).1
  have hgt (i t) : g i (t + 2 * Real.pi) = g i t := (hgp _ _ _ _).2 ⟨rfl, 1, by simp⟩
  -- the velocities in the charts
  let T (x : K) : EuclideanSpace ℝ (Fin 2) →L[ℝ] Plane := mfderiv (𝓡∂ 2) (𝓡 2) (e x) x.1
  let v (i s) : EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ i) s (1 : ℝ)
  have hv (i s) : T (P i s) (v i s) = r i s • axisVec (k i s) := by
    have h1 : MDifferentiableAt (𝓡∂ 2) (𝓡 2) (e (P i s)) (γ i s) :=
      ((he (P i s)).1.contMDiffAt ((e (P i s)).open_source.mem_nhds
        (hxe (P i s)))).mdifferentiableAt (by simp)
    have h2 := mfderiv_comp s h1 ((hγ i).mdifferentiable (by simp) s)
    rw [← (hd i s).deriv]
    exact (DFunLike.congr_fun ((mfderiv_eq_fderiv).symm.trans h2) (1 : ℝ)).symm
  let σ : Fin n → ℝ → ℝ := fun i s => deriv (fun t => e (P i s) (γ i t)) s 0 +
    deriv (fun t => e (P i s) (γ i t)) s 1
  have hσ (i s) : σ i s = r i s := by
    have h1 (a : ℝ) (l : Fin 2) : (a • axisVec l) 0 + (a • axisVec l) 1 = a := by
      fin_cases l <;> simp [axisVec]
    show deriv (fun t => e (P i s) (g i t).1) s 0 + deriv (fun t => e (P i s) (g i t).1) s 1 = _
    rw [(hd i s).deriv, h1]
  have hσt (i t) : σ i (t + 2 * Real.pi) = σ i t := by
    have h1 : P i (t + 2 * Real.pi) = P i t := Subtype.ext (congrArg Prod.fst (hgt i t))
    have h2 : deriv (fun u => e (P i t) (γ i u)) (t + 2 * Real.pi) =
        deriv (fun u => e (P i t) (γ i u)) t := by
      rw [← deriv_comp_add_const]
      exact congrArg (fun c => deriv c t)
        (funext fun u => congrArg (fun w => e (P i t) w.1) (hgt i u))
    simp only [σ, h1, h2]
  have hli {i j s t} (hx : P i s = P j t) (hst : ¬ SameParam i j s t) :
      LinearIndependent ℝ (![v i s, v j t] : Fin 2 → EuclideanSpace ℝ (Fin 2)) := by
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    have h1 : a • r i s • axisVec (k i s) + b • r j t • axisVec (k j t) = 0 := by
      rw [← hv, ← hv, ← hx, ← map_smul, ← map_smul, ← map_add, hab, map_zero]
    have hkl := hne hx hst
    have h2 := congrArg (fun w : Plane => w (k i s)) h1
    have h3 := congrArg (fun w : Plane => w (k j t)) h1
    simp [axisVec, hkl, hkl.symm, hr] at h2 h3
    exact ⟨h2, h3⟩
  let D : MarkedDiagram (𝓡∂ 2) F n := {
    toFun := γ
    isManifold := inferInstance
    finrank_eq_two' := by simp
    contMDiff' := hγ
    periodic' := fun i t => congrArg Prod.fst (hgt i t)
    interior' := fun i t => isInteriorPoint_of_isSmoothChart (he (P i t)) (hxe (P i t))
    mfderiv_ne_zero' := fun i t h0 => by
      have h1 : v i t = 0 := DFunLike.congr_fun h0 (1 : ℝ)
      have h2 := hv i t
      rw [h1, map_zero] at h2
      exact smul_ne_zero (hr i t) (axisVec_ne_zero _) h2.symm
    transversal' := fun i j s t hst hne' => hli (Subtype.ext hst) hne'
    no_triple' := fun i j l s t u h1 h2 => by
      by_contra hc
      push Not at hc
      have h3 := hne (Subtype.ext h1) hc.1
      have h4 := hne (Subtype.ext h2) hc.2.1
      have h5 := hne (Subtype.ext (h1.trans h2)) hc.2.2
      omega
    IsAhead := fun i s => (∃ j t, γ i s = γ j t ∧ ¬ SameParam i j s t) ∧ 0 < σ i s
    isAhead_periodic' := fun i t => by
      have h1 : γ i (t + 2 * Real.pi) = γ i t := congrArg Prod.fst (hgt i t)
      simp only [h1, hσt, ← hgp, hgt]
    isAhead_crossing' := fun i s h => h.1 }
  have hbranch (x : K) {l : Fin 2} (hl : l ∈ A x) : ∃ i t, g i t = (x.1, line (dir f (e x) l 0)) :=
    (hg _).1 ((mem_branches_iff (he x) hf hi (hA x) (z := (x.1, _)) (hxe x)).2
      ⟨l, hl, by simp [hx0], by simp [hx0]⟩)
  have hvertex (i s) : (∃ j t, γ i s = γ j t ∧ ¬ SameParam i j s t) ↔ 1 ∈ A (P i s) := by
    constructor
    · rintro ⟨j, t, hst, hne'⟩
      have hx : P i s = P j t := Subtype.ext hst
      have h1 := hk i s
      have h2 := hk j t
      have h3 := hne hx hne'
      rw [← hx] at h2
      rcases (by omega : k i s = 1 ∨ k j t = 1) with h | h
      · exact h ▸ h1
      · exact h ▸ h2
    · intro hc
      obtain ⟨l, hl⟩ : ∃ l, l ≠ k i s := exists_ne _
      have hlA : l ∈ A (P i s) := by
        rcases (by omega : l = 0 ∨ l = 1) with rfl | rfl
        · exact hA0 _
        · exact hc
      obtain ⟨j, t, hjt⟩ := hbranch (P i s) hlA
      refine ⟨j, t, (congrArg Prod.fst hjt).symm, fun hst => ?_⟩
      have h1 : (g i s).2 = line (dir f (e (P i s)) l 0) := by
        rw [(hgp _ _ _ _).2 hst, hjt]
      rw [← hline, ← hx0 (P i s)] at h1
      exact line_dir_ne (he (P i s)) hf hi (hxe (P i s)) (P i s).2 hl h1.symm
  refine ⟨n, D, ?_, fun x => ⟨fun hc => ?_, ?_⟩, ?_⟩
  · refine Subset.antisymm (fun x hx => ?_) (iUnion_subset fun i => ?_)
    · obtain ⟨i, t, h1⟩ := hbranch ⟨x, hx⟩ (hA0 _)
      exact mem_iUnion.2 ⟨i, t, congrArg Prod.fst h1⟩
    · rintro _ ⟨t, rfl⟩
      exact (P i t).2
  · obtain ⟨i, s, h1⟩ := hbranch x (hA0 _)
    obtain rfl : P i s = x := Subtype.ext (congrArg Prod.fst h1)
    obtain ⟨j, t, hst, hne'⟩ := (hvertex i s).2 hc
    exact ⟨i, j, s, t, rfl, hst.symm, hne'⟩
  · rintro ⟨i, j, s, t, h1, h2, hne'⟩
    obtain rfl : P i s = x := Subtype.ext h1
    exact (hvertex i s).1 ⟨j, t, h2.symm, hne'⟩
  · intro x i j s t h1 h2 hne'
    obtain rfl : P i s = x := Subtype.ext h1
    have hx : P j t = P i s := Subtype.ext h2
    have hd' {i s} (hv : ∃ j t, γ i s = γ j t ∧ ¬ SameParam i j s t) :
        ∃ r' > (0 : ℝ), HasDerivAt (fun τ => e (P i s) (D i (s + D.aheadSign i s * τ)))
          (r' • axisVec (k i s)) 0 := by
      refine ⟨D.aheadSign i s * r i s, ?_, ?_⟩
      · have h3 : D.IsAhead i s ↔ 0 < r i s := by
          rw [← hσ]
          exact and_iff_right hv
        unfold MarkedDiagram.aheadSign
        by_cases h4 : 0 < r i s
        · rw [if_pos (h3.2 h4), one_mul]
          exact h4
        · rw [if_neg fun h => h4 (h3.1 h), neg_one_mul, gt_iff_lt, neg_pos]
          exact lt_of_le_of_ne (not_lt.1 h4) (hr i s)
      · have h5 : HasDerivAt (fun τ => s + D.aheadSign i s * τ) (D.aheadSign i s) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (D.aheadSign i s)).const_add s
        rw [mul_smul]
        exact HasDerivAt.scomp_of_eq 0 (hd i s) h5 (by simp)
    have hc := (hvertex i s).1 ⟨j, t, h2.symm, hne'⟩
    obtain ⟨r₁, hr₁, h3⟩ := hd' ⟨j, t, h2.symm, hne'⟩
    obtain ⟨r₂, hr₂, h4⟩ := hd' ((hvertex j t).2 (hx ▸ hc))
    rw [hx] at h4
    exact ⟨k i s, k j t, hne hx.symm hne', r₁, hr₁, r₂, hr₂, h3, h4⟩

/-- **Quadrants between the same half-branches agree.** In two systems of coordinates with the same
axes let two curves start along positive half-axes. Then the first quadrant of one of them is near
the origin part of the first quadrant of the other. -/
theorem eventually_quadrant {x : F} {e e' : OpenPartialHomeomorph F Plane}
    (he : IsSmoothChart (𝓡 2) e) (he' : IsSmoothChart (𝓡 2) e') (hx : x ∈ e.source)
    (hx' : x ∈ e'.source) (hx0 : e x = 0) (hx0' : e' x = 0)
    (hK : ∀ᶠ q in 𝓝 x, e q 0 = 0 ∨ e q 1 = 0 → e' q 0 = 0 ∨ e' q 1 = 0)
    {α β : ℝ → F} (hα : ContinuousAt α 0) (hβ : ContinuousAt β 0) (hα0 : α 0 = x) (hβ0 : β 0 = x)
    {k l k' l' : Fin 2} (hkl : k ≠ l) (hkl' : k' ≠ l') {r₁ r₂ s₁ s₂ : ℝ} (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (h1 : HasDerivAt (fun τ => e (α τ)) (r₁ • axisVec k) 0)
    (h2 : HasDerivAt (fun τ => e (β τ)) (r₂ • axisVec l) 0)
    (h1' : HasDerivAt (fun τ => e' (α τ)) (s₁ • axisVec k') 0)
    (h2' : HasDerivAt (fun τ => e' (β τ)) (s₂ • axisVec l') 0) :
    ∀ᶠ q in 𝓝 x, 0 < e' q 0 ∧ 0 < e' q 1 → 0 < e q 0 ∧ 0 < e q 1 := by
  have h0t : (0 : Plane) ∈ e'.target := hx0' ▸ e'.map_source hx'
  have hs0 : e'.symm 0 = x := hx0' ▸ e'.left_inv hx'
  have hT : ContDiffAt ℝ ∞ (fun y => e (e'.symm y)) 0 :=
    ((he.1.contMDiffAt (e.open_source.mem_nhds (by rwa [hs0]))).comp 0
      (he'.2.contMDiffAt (e'.open_target.mem_nhds h0t))).contDiffAt
  have hT' := (hT.differentiableAt (by simp)).hasFDerivAt
  have hpos' {k l : Fin 2} (hkl : k ≠ l) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (i : Fin 2) :
      0 < (r • axisVec k + s • axisVec l) i := by
    have : i = k ∨ i = l := by omega
    rcases this with rfl | rfl <;> simp [axisVec, hkl, hkl.symm, hr, hs]
  -- the change of coordinates on the velocities
  have key {c : ℝ → F} {w c' : Plane} (hc0 : ContinuousAt c 0) (h0 : c 0 = x)
      (h3 : HasDerivAt (fun τ => e' (c τ)) w 0) (h4 : HasDerivAt (fun τ => e (c τ)) c' 0) :
      fderiv ℝ (fun y => e (e'.symm y)) 0 w = c' := by
    refine HasDerivAt.unique (HasFDerivAt.comp_hasDerivAt_of_eq 0 hT' h3 (by rw [h0, hx0']))
      (h4.congr_of_eventuallyEq ?_)
    filter_upwards [hc0.eventually_mem (e'.open_source.mem_nhds (h0 ▸ hx'))] with τ h6
    exact congrArg e (e'.left_inv h6)
  let w : Plane := s₁ • axisVec k' + s₂ • axisVec l'
  have hw (i : Fin 2) : 0 < w i := hpos' hkl' hs₁ hs₂ i
  have h5 : HasDerivAt (fun τ : ℝ => e (e'.symm (τ • w))) (r₁ • axisVec k + r₂ • axisVec l) 0 := by
    rw [← key hα hα0 h1' h1, ← key hβ hβ0 h2' h2, ← map_add]
    have hc : HasDerivAt (fun τ : ℝ => τ • w) w 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
    exact HasFDerivAt.comp_hasDerivAt_of_eq 0 hT' hc (by simp)
  have hpos (i : Fin 2) : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 < e (e'.symm (τ • w)) i := by
    have h6 : HasDerivAt (fun τ : ℝ => e (e'.symm (τ • w)) i)
        ((r₁ • axisVec k + r₂ • axisVec l) i) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 h5
    have h8 := eventually_nhdsWithin_sign_eq_of_deriv_pos
      (by rw [h6.deriv]; exact hpos' hkl hr₁ hr₂ i) (by simp [hs0, hx0])
    filter_upwards [h8.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with τ h9 h10
    rw [sub_zero, sign_pos (show 0 < τ from h10)] at h9
    exact sign_eq_one_iff.1 h9
  -- a ball in which the quadrant does not meet the axes of the other coordinates
  have hsymm : Tendsto e'.symm (𝓝 0) (𝓝 x) := by
    have := (e'.continuousAt_symm h0t).tendsto
    rwa [hs0] at this
  have htgt : ∀ᶠ y in 𝓝 (0 : Plane), y ∈ e'.target := e'.open_target.mem_nhds h0t
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (htgt.and
    ((hsymm.eventually hK).and (hsymm.eventually_mem (e.open_source.mem_nhds hx))))
  let Q : Set Plane := Metric.ball 0 ε ∩ {y | 0 < y 0 ∧ 0 < y 1}
  have hQ : Convex ℝ Q := by
    refine (convex_ball _ _).inter fun y hy z hz a b ha hb hab => ?_
    obtain h | h := ha.eq_or_lt
    · obtain rfl : b = 1 := by linarith
      simpa [← h] using hz
    · exact ⟨add_pos_of_pos_of_nonneg (mul_pos h hy.1) (mul_nonneg hb hz.1.le),
        add_pos_of_pos_of_nonneg (mul_pos h hy.2) (mul_nonneg hb hz.2.le)⟩
  have hcont : ContinuousOn (fun y => e (e'.symm y)) Q := fun y hy => by
    obtain ⟨h6, -, h7⟩ := hball y hy.1
    exact ((e.continuousAt h7).comp (e'.continuousAt_symm h6)).continuousWithinAt
  have hne {y : Plane} (hy : y ∈ Q) (i : Fin 2) : e (e'.symm y) i ≠ 0 := fun h => by
    obtain ⟨h6, h7, -⟩ := hball y hy.1
    have h8 : e (e'.symm y) 0 = 0 ∨ e (e'.symm y) 1 = 0 := by
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · exact Or.inl h
      · exact Or.inr h
    rcases h7 h8 with h | h <;> rw [e'.right_inv h6] at h
    · exact hy.2.1.ne' h
    · exact hy.2.2.ne' h
  have hQpos {y : Plane} (hy : y ∈ Q) (i : Fin 2) : 0 < e (e'.symm y) i := by
    by_contra h
    have h6 : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ • w ∈ Metric.ball (0 : Plane) ε := by
      refine Eventually.filter_mono nhdsWithin_le_nhds ?_
      exact ContinuousAt.eventually_mem (f := fun τ : ℝ => τ • w) (by fun_prop)
        (by simpa using Metric.ball_mem_nhds (0 : Plane) hε)
    obtain ⟨τ, h7, h8, h9⟩ := ((hpos i).and (h6.and self_mem_nhdsWithin)).exists
    have h10 : τ • w ∈ Q := ⟨h8, mul_pos h9 (hw 0), mul_pos h9 (hw 1)⟩
    have h11 : ContinuousOn (fun y => e (e'.symm y) i) Q :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hcont
    obtain ⟨z, hz, hz0⟩ := (hQ.isPreconnected.image _ h11).ordConnected.out
      (mem_image_of_mem _ hy) (mem_image_of_mem _ h10) ⟨not_lt.1 h, h7.le⟩
    exact hne hz i hz0
  have h12 : ∀ᶠ q in 𝓝 x, e' q ∈ Metric.ball (0 : Plane) ε :=
    (e'.continuousAt hx').eventually_mem (hx0' ▸ Metric.ball_mem_nhds (0 : Plane) hε)
  filter_upwards [h12, e'.open_source.mem_nhds hx'] with q h13 h14 h15
  have h16 := e'.left_inv h14
  have h17 := hQpos ⟨h13, h15⟩
  rw [h16] at h17
  exact ⟨h17 0, h17 1⟩

end Diagram.GraphCurves
