/-
A finger pushed down over a segment of the first axis of a chart of a three-manifold.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.Confluence
import Canon.Lemmas.Knot.TranslationFamily
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.Placed

/-!
# Pushing down a column

In a parametrisation of an open set of a three-manifold by space there is a diffeomorphism, the
time one of a flow of a vertical field, which is supported over a thin rectangle around the
segment `[-1, 1]` of the first axis, moves every point down by at most eight and moves that
segment down by eight.  It pushes a finger of the upper side over the segment down through the
lower one, past an arc which hangs over the segment.

## Main definitions and results

* `FloerAnalysis.BP.IsColumnPush ψ r h`: such diffeomorphisms.
* `FloerAnalysis.BP.exists_isColumnPush`: their existence.
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff

namespace FloerAnalysis.BP

open Canon

variable {M : ClosedOrientedManifold 3}

/-- The point of space with the three coordinates. -/
def spacePoint (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[x, y, z]

@[simp] theorem spacePoint_zero (x y z : ℝ) : spacePoint x y z 0 = x := rfl
@[simp] theorem spacePoint_one (x y z : ℝ) : spacePoint x y z 1 = y := rfl
@[simp] theorem spacePoint_two (x y z : ℝ) : spacePoint x y z 2 = z := rfl

theorem spacePoint_eta (q : EuclideanSpace ℝ (Fin 3)) : spacePoint (q 0) (q 1) (q 2) = q := by
  ext i
  fin_cases i <;> rfl

/-- The three coordinates give the point continuously. -/
theorem continuous_spacePoint {X : Type*} [TopologicalSpace X] {f g h : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hh : Continuous h) : Continuous fun x => spacePoint (f x) (g x) (h x) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by fin_cases i <;> simp <;> assumption)

/-- The diffeomorphism `h` pushes down the column of width `r` of the parametrisation `ψ`: it is
the time one of a flow, the identity off the image of a compact part of the column,
it moves the points of the chart vertically and down by at most eight, and the segment `[-1, 1]`
of the first axis by eight. -/
structure IsColumnPush (ψ : EuclideanSpace ℝ (Fin 3) → M.carrier) (r : ℝ)
    (h : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier) : Prop where
  /-- It is the time one of a flow. -/
  exists_flow : ∃ (φ : ℝ → M.carrier → M.carrier) (X : M.carrier → EuclideanSpace ℝ (Fin 3)),
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M.carrier)) ∧
      IsFlowOf φ X ∧ ⇑h = φ 1
  /-- It is supported in the column. -/
  exists_support : ∃ C : Set (EuclideanSpace ℝ (Fin 3)), IsCompact C ∧
    (∀ q ∈ C, |q 0| < 1 + r ∧ |q 1| < r) ∧ ∀ x ∉ ψ '' C, h x = x
  /-- It moves down vertically. -/
  vertical : ∀ q, ∃ τ ∈ Icc (0 : ℝ) 8, h (ψ q) = ψ (spacePoint (q 0) (q 1) (q 2 - τ))
  /-- It moves the segment down by eight. -/
  segment : ∀ x ∈ Icc (-1 : ℝ) 1, h (ψ (spacePoint x 0 0)) = ψ (spacePoint x 0 (-8))

/-- **Column pushes exist.** -/
theorem exists_isColumnPush {ψ : EuclideanSpace ℝ (Fin 3) → M.carrier}
    (hψ : ContMDiff (𝓡 3) (𝓡 3) ∞ ψ) (hr : IsOpen (range ψ))
    (hinv : ∃ g : M.carrier → EuclideanSpace ℝ (Fin 3), (∀ q, g (ψ q) = q) ∧
      ∀ x ∈ range ψ, ContMDiffAt (𝓡 3) (𝓡 3) ∞ g x)
    {r : ℝ} (hr0 : 0 < r) : ∃ h, IsColumnPush ψ r h := by
  obtain ⟨g, hg, hgs⟩ := hinv
  -- the chart
  let e : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3)) :=
    { toFun := g
      invFun := ψ
      source := range ψ
      target := univ
      map_source' := fun _ _ => mem_univ _
      map_target' := fun q _ => mem_range_self q
      left_inv' := by rintro _ ⟨q, rfl⟩; rw [hg]
      right_inv' := fun q _ => hg q
      open_source := hr
      open_target := isOpen_univ
      continuousOn_toFun := fun x hx => (hgs x hx).continuousAt.continuousWithinAt
      continuousOn_invFun := hψ.continuous.continuousOn }
  have he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M.carrier :=
    e.mem_maximalAtlas_of_contMDiffOn (fun x hx => (hgs x hx).contMDiffWithinAt)
      hψ.contMDiffOn
  have heg : ⇑e = g := rfl
  have hes : ⇑e.symm = ψ := rfl
  -- the field
  set d : EuclideanSpace ℝ (Fin 3) := spacePoint 0 0 (-8) with hd
  set S : Set (EuclideanSpace ℝ (Fin 3)) :=
    (fun p : ℝ × ℝ => spacePoint p.1 0 p.2) '' (Icc (-1 : ℝ) 1 ×ˢ Icc (-8 : ℝ) 0) with hS
  set U : Set (EuclideanSpace ℝ (Fin 3)) := {q | |q 0| < 1 + r / 2 ∧ |q 1| < r / 2} with hU
  have hUo : IsOpen U :=
    (isOpen_lt (PiLp.continuous_apply 2 _ 0).abs continuous_const).inter
      (isOpen_lt (PiLp.continuous_apply 2 _ 1).abs continuous_const)
  obtain ⟨χ, hχ, hχc, hχ01, hχ1, hχ0⟩ := Knot.exists_contDiff_hasCompactSupport_cutoff
    ((isCompact_Icc.prod isCompact_Icc).image
      (continuous_spacePoint continuous_fst continuous_const continuous_snd)) hUo
    (by
      rintro _ ⟨⟨x, z⟩, ⟨hx, -⟩, rfl⟩
      have h1 : |x| ≤ 1 := abs_le.2 hx
      show |x| < 1 + r / 2 ∧ |(0 : ℝ)| < r / 2
      rw [abs_zero]
      constructor <;> linarith)
  set w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun q => χ q • d with hw
  have hwd : ContDiff ℝ ∞ w := hχ.smul contDiff_const
  have hwc : HasCompactSupport w := hχc.smul_right
  obtain ⟨Θ, hΘ, hΘ0, hΘd, hΘadd, hΘfix⟩ := SmoothFlow.exists_contDiff_flow hwd hwc
  obtain ⟨T, -, hTΘ⟩ := Knot.exists_isDiffeoFamily_of_flow hΘ hΘ0 hΘadd
  have horbit := Knot.exists_flow_eq_add_smul hχ hχc hχ01 d hΘ0 hΘd
  -- its flow on the manifold
  set X := MorseDynamics.chartPush e w
  have hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M.carrier) :=
    MorseDynamics.contMDiff_chartPush he hwd (subset_univ _) hwc fun y hy =>
      image_eq_zero_of_notMem_tsupport hy
  obtain ⟨φ, hφ⟩ := exists_isFlowOf hX
  have hout : ∀ x ∉ ψ '' tsupport w, ∀ t, φ t x = x := fun x hx => by
    refine hφ.eq_self_of_field_eq_zero hX ?_
    by_cases hxs : x ∈ range ψ
    · obtain ⟨q, rfl⟩ := hxs
      have : w q = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (mem_image_of_mem ψ h)
      simp [X, MorseDynamics.chartPush, heg, hg, this]
    · simp [X, MorseDynamics.chartPush, e, hxs]
  have hcurve : ∀ q, φ 1 (ψ q) = ψ (Θ 1 q) := fun q => by
    have hc := MorseDynamics.isMIntegralCurveOn_symm_comp he (X := X) (W := w)
      (c := fun s => Θ s q) (s := univ) (fun s _ => mem_univ _)
      (fun s _ => by
        rw [MorseDynamics.differential_chartPush he w (e.map_target (mem_univ _)),
          e.right_inv (mem_univ _)])
      fun s _ => (hΘd s q).hasDerivWithinAt
    refine congrFun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
      (hX.of_le (by simp)) (hφ.isIntegralCurve (ψ q))
      (isMIntegralCurve_iff_isMIntegralCurveOn.2 hc) ?_) 1
    simp [hφ.map_zero, hΘ0, hes]
  refine ⟨hφ.timeDiffeo 1, ⟨φ, X, hX, hφ, rfl⟩,
    ⟨tsupport w, hwc, fun q hq => ?_, fun x hx => hout x hx 1⟩, fun q => ?_, fun x hx => ?_⟩
  · have hsub : tsupport w ⊆
        {q : EuclideanSpace ℝ (Fin 3) | |q 0| ≤ 1 + r / 2 ∧ |q 1| ≤ r / 2} :=
      closure_minimal (fun y hy => by
        have hyU : y ∈ U := by
          by_contra h
          exact hy (by simp [hw, hχ0 y h])
        exact ⟨hyU.1.le, hyU.2.le⟩)
        ((isClosed_le (PiLp.continuous_apply 2 _ 0).abs continuous_const).inter
          (isClosed_le (PiLp.continuous_apply 2 _ 1).abs continuous_const))
    obtain ⟨h0, h1⟩ := hsub hq
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨γ, hγ0, hγd, hγ⟩ := horbit q
    have hmono : Monotone γ := monotone_of_hasDerivAt_nonneg hγd fun t => (hχ01 _).1
    have hle : γ 1 ≤ 1 := by
      have hm : Antitone fun t => γ t - t := by
        refine antitone_of_hasDerivAt_nonpos (fun t => (hγd t).sub (hasDerivAt_id t)) fun t => ?_
        simpa using (hχ01 _).2
      have := hm zero_le_one
      simp [hγ0] at this
      linarith
    have hge : 0 ≤ γ 1 := hγ0.ge.trans (hmono zero_le_one)
    refine ⟨8 * γ 1, ⟨by linarith, by linarith⟩, (hcurve q).trans (congrArg ψ ?_)⟩
    rw [hγ 1]
    ext i
    fin_cases i <;> simp [hd]
    ring
  · obtain ⟨γ, hγ0, hγd, hγ⟩ := horbit (spacePoint x 0 0)
    -- the path at full speed solves the same equation until it leaves the segment
    have hstay : ∀ t ∈ Icc (0 : ℝ) 1, χ (spacePoint x 0 0 + t • d) = 1 := fun t ht => by
      refine hχ1 _ ⟨(x, -8 * t), ⟨hx, ?_, ?_⟩, ?_⟩
      · show -8 ≤ -8 * t
        linarith [ht.2]
      · show -8 * t ≤ 0
        linarith [ht.1]
      ext i
      fin_cases i <;> simp [hd]
      ring
    have hsol : γ 1 = 1 := by
      obtain ⟨Kv, -, hKv, -⟩ :=
        SmoothFlow.exists_lipschitzWith_bound (hwd.of_le (by simp)) hwc
      have heq := ODE_solution_unique_of_mem_Icc_right (v := fun _ y => w y)
        (s := fun _ => univ) (K := Kv) (a := 0) (b := 1)
        (f := fun t => Θ t (spacePoint x 0 0)) (g := fun t => spacePoint x 0 0 + t • d)
        (fun _ _ => hKv.lipschitzOnWith)
        (fun t _ => (hΘd t _).continuousAt.continuousWithinAt)
        (fun t _ => (hΘd t _).hasDerivWithinAt) (fun _ _ => mem_univ _)
        (by fun_prop)
        (fun t ht => by
          have := ((hasDerivAt_id t).smul_const d).const_add (spacePoint x 0 0)
          simpa [hw, hstay t (Ico_subset_Icc_self ht)] using this.hasDerivWithinAt)
        (fun _ _ => mem_univ _) (by simp [hΘ0])
      have h1 := heq (right_mem_Icc.2 zero_le_one)
      simp only [hγ 1, add_right_inj] at h1
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h1
      simpa [hd] using this
    refine (hcurve _).trans (congrArg ψ ?_)
    rw [hγ 1, hsol]
    ext i
    fin_cases i <;> simp [hd]

namespace IsColumnPush

variable {ψ : EuclideanSpace ℝ (Fin 3) → M.carrier} {r : ℝ}
  {h : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier}

/-- The push moves sets by flows. -/
theorem movable (hh : IsColumnPush ψ r h) (A : Set M.carrier) : IsFlowMovable 3 A (h '' A) :=
  let ⟨φ, X, hX, hφ, he⟩ := hh.exists_flow
  .single ⟨φ, X, hX, hφ, by rw [he]⟩

/-- The push fixes the points of the chart over the outside of the rectangle. -/
theorem eq_of_notMem (hh : IsColumnPush ψ r h) (hinj : Injective ψ)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : ¬(|q 0| < 1 + r ∧ |q 1| < r)) : h (ψ q) = ψ q := by
  obtain ⟨C, -, hC, hfix⟩ := hh.exists_support
  exact hfix _ fun ⟨p, hp, hpq⟩ => hq (hinj hpq ▸ hC p hp)

end IsColumnPush

end FloerAnalysis.BP

end
