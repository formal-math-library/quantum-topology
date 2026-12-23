/-
Straightening one coordinate of a chart of three-space by the inverse function theorem.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Straightening a coordinate

Elementary calculus in `ℝ³ = EuclideanSpace ℝ (Fin 3)` around the half-plane `y₀ = 0`, `y₁ ≥ 0`
and its edge, the line `y₀ = y₁ = 0`.

## Main results

* `StraightenCoordinate.exists_straighten`: if a smooth function `H` has positive derivative in
  the direction of the middle coordinate at a point, then `y ↦ (y₀, H y, y₂)` is a diffeomorphism
  of a ball about that point onto an open set.
* `StraightenCoordinate.nonneg_of_nonneg_of_fderiv_pos`: such a function, if it vanishes on the
  edge, is negative on the far side of the edge.
* `StraightenCoordinate.fderiv_single_one_pos_of_maps_halfPlane`: a local diffeomorphism that
  preserves the half-plane and its edge moves the inward direction strictly inwards.
-/

open scoped ContDiff
open Metric

noncomputable section

namespace StraightenCoordinate

/-- An injective continuous linear endomorphism of a finite-dimensional space is a continuous
linear equivalence. -/
theorem exists_continuousLinearEquiv_of_injective {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (L : V →L[ℝ] V) (h : Function.Injective L) :
    ∃ e : V ≃L[ℝ] V, (e : V →L[ℝ] V) = L := by
  refine ⟨(LinearEquiv.ofInjectiveEndo (L : V →ₗ[ℝ] V) h).toContinuousLinearEquiv, ?_⟩
  ext v
  simp [LinearEquiv.coe_ofInjectiveEndo]

/-- The map `y ↦ (y₀, H y, y₂)` of `ℝ³`, which replaces the middle coordinate by the value of a
function `H`. -/
def shear (H : EuclideanSpace ℝ (Fin 3) → ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[y 0, H y, y 2]

theorem shear_apply_zero (H : EuclideanSpace ℝ (Fin 3) → ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    shear H y 0 = y 0 := rfl

theorem shear_apply_one (H : EuclideanSpace ℝ (Fin 3) → ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    shear H y 1 = H y := rfl

theorem shear_apply_two (H : EuclideanSpace ℝ (Fin 3) → ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    shear H y 2 = y 2 := rfl

theorem contDiffAt_shear {H : EuclideanSpace ℝ (Fin 3) → ℝ} {y : EuclideanSpace ℝ (Fin 3)}
    (hH : ContDiffAt ℝ ∞ H y) : ContDiffAt ℝ ∞ (shear H) y := by
  rw [contDiffAt_euclidean]
  intro i
  fin_cases i
  · exact (EuclideanSpace.proj (0 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contDiffAt
  · exact hH
  · exact (EuclideanSpace.proj (2 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contDiffAt

/-- Where `H` is smooth and its derivative in the direction of the middle coordinate does not
vanish, the derivative of `y ↦ (y₀, H y, y₂)` is injective. -/
theorem fderiv_shear_injective {H : EuclideanSpace ℝ (Fin 3) → ℝ} {y : EuclideanSpace ℝ (Fin 3)}
    (hH : ContDiffAt ℝ ∞ H y) (hd : fderiv ℝ H y (EuclideanSpace.single 1 1) ≠ 0) :
    Function.Injective (fderiv ℝ (shear H) y) := by
  have hs : HasStrictFDerivAt (shear H) (fderiv ℝ (shear H) y) y :=
    (contDiffAt_shear hH).hasStrictFDerivAt (by simp)
  have hc := hasStrictFDerivAt_euclidean.1 hs
  have p0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => shear H x 0)
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) y :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have p2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => shear H x 2)
      (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) y :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have p1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => shear H x 1) (fderiv ℝ H y) y :=
    (hH.differentiableAt (by simp)).hasFDerivAt
  have h0 : (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp
      (fderiv ℝ (shear H) y) = EuclideanSpace.proj (0 : Fin 3) :=
    (hc 0).hasFDerivAt.unique p0
  have h2 : (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp
      (fderiv ℝ (shear H) y) = EuclideanSpace.proj (2 : Fin 3) :=
    (hc 2).hasFDerivAt.unique p2
  have h1 : (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp
      (fderiv ℝ (shear H) y) = fderiv ℝ H y :=
    (hc 1).hasFDerivAt.unique p1
  rw [injective_iff_map_eq_zero]
  intro v hv
  have e0 : v 0 = 0 := by
    have := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v) h0
    simpa [hv] using this.symm
  have e2 : v 2 = 0 := by
    have := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v) h2
    simpa [hv] using this.symm
  have e1 : fderiv ℝ H y v = 0 := by
    have := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v) h1
    simpa [hv] using this.symm
  have hvv : v = v 1 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
    ext i
    fin_cases i <;> simp [e0, e2]
  rw [hvv, map_smul, smul_eq_mul] at e1
  have : v 1 = 0 := by
    rcases mul_eq_zero.1 e1 with h | h
    · exact h
    · exact absurd h hd
  rw [hvv, this, zero_smul]

/-- **Straightening a coordinate.**  Let `H` be a smooth function on an open subset `T` of `ℝ³`
whose derivative in the direction of the middle coordinate is positive at a point `y₀` of `T`.
Then on a small ball about `y₀` the map `y ↦ (y₀, H y, y₂)` is a diffeomorphism onto an open
set, and the derivative of `H` in the direction of the middle coordinate is positive on the
whole ball. -/
theorem exists_straighten {H : EuclideanSpace ℝ (Fin 3) → ℝ} {T : Set (EuclideanSpace ℝ (Fin 3))}
    (hT : IsOpen T) {y₀ : EuclideanSpace ℝ (Fin 3)} (hy : y₀ ∈ T) (hH : ContDiffOn ℝ ∞ H T)
    (hpos : 0 < fderiv ℝ H y₀ (EuclideanSpace.single 1 1)) :
    ∃ (θ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) (η : ℝ),
      0 < η ∧ θ.source = ball y₀ η ∧ ball y₀ η ⊆ T ∧ (∀ y ∈ ball y₀ η, θ y = shear H y) ∧
      ContDiffOn ℝ ∞ θ θ.source ∧ ContDiffOn ℝ ∞ θ.symm θ.target ∧
      ∀ y ∈ ball y₀ η, 0 < fderiv ℝ H y (EuclideanSpace.single 1 1) := by
  have hHat : ∀ y ∈ T, ContDiffAt ℝ ∞ H y := fun y hy => hH.contDiffAt (hT.mem_nhds hy)
  -- the derivative in the middle direction is continuous
  have hcont : ContinuousOn (fun y => fderiv ℝ H y (EuclideanSpace.single 1 1)) T :=
    (hH.continuousOn_fderiv_of_isOpen hT (by simp)).clm_apply continuousOn_const
  have hW : IsOpen (T ∩ (fun y => fderiv ℝ H y (EuclideanSpace.single 1 1)) ⁻¹' Set.Ioi 0) :=
    hcont.isOpen_inter_preimage hT isOpen_Ioi
  -- the inverse function theorem at `y₀`
  obtain ⟨e, he⟩ := exists_continuousLinearEquiv_of_injective _
    (fderiv_shear_injective (hHat y₀ hy) hpos.ne')
  have hf' : HasFDerivAt (shear H) (e : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
      y₀ := by
    rw [he]
    exact ((contDiffAt_shear (hHat y₀ hy)).differentiableAt (by simp)).hasFDerivAt
  let θ₀ := (contDiffAt_shear (hHat y₀ hy)).toOpenPartialHomeomorph (shear H) hf' (by simp)
  have hy₀ : y₀ ∈ θ₀.source :=
    (contDiffAt_shear (hHat y₀ hy)).mem_toOpenPartialHomeomorph_source hf' (by simp)
  have hopen : IsOpen (θ₀.source ∩
      (T ∩ (fun y => fderiv ℝ H y (EuclideanSpace.single 1 1)) ⁻¹' Set.Ioi 0)) :=
    θ₀.open_source.inter hW
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hopen y₀ ⟨hy₀, hy, hpos⟩
  have hsrc : (θ₀.restr (ball y₀ η)).source = ball y₀ η := by
    rw [θ₀.restr_source' _ isOpen_ball]
    exact Set.inter_eq_right.2 (fun y hy => (hball hy).1)
  refine ⟨θ₀.restr (ball y₀ η), η, hη, hsrc, fun y hy => (hball hy).2.1, fun y _ => rfl, ?_, ?_,
    fun y hy => (hball hy).2.2⟩
  · rw [hsrc]
    intro y hy
    exact (contDiffAt_shear (hHat y (hball hy).2.1)).contDiffWithinAt
  · intro a ha
    have hsa : (θ₀.restr (ball y₀ η)).symm a ∈ ball y₀ η := by
      rw [← hsrc]
      exact (θ₀.restr (ball y₀ η)).map_target ha
    have hT' := (hball hsa).2.1
    have hd := (hball hsa).2.2
    obtain ⟨e', he'⟩ := exists_continuousLinearEquiv_of_injective _
      (fderiv_shear_injective (hHat _ hT') (ne_of_gt hd))
    have hcd := contDiffAt_shear (hHat _ hT')
    have hfd : HasFDerivAt (θ₀.restr (ball y₀ η))
        (e' : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
        ((θ₀.restr (ball y₀ η)).symm a) := by
      rw [he']
      exact (hcd.differentiableAt (by simp)).hasFDerivAt
    exact ((θ₀.restr (ball y₀ η)).contDiffAt_symm ha hfd hcd).contDiffWithinAt

/-- The line `s ↦ (0, s, a)` in `ℝ³` has velocity the middle unit vector. -/
theorem hasDerivAt_middleLine (a s : ℝ) :
    HasDerivAt (fun s : ℝ => (!₂[0, s, a] : EuclideanSpace ℝ (Fin 3)))
      (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) s := by
  have h : (fun s : ℝ => (!₂[0, s, a] : EuclideanSpace ℝ (Fin 3)))
      = fun s : ℝ => (!₂[0, 0, a] : EuclideanSpace ℝ (Fin 3)) + s • EuclideanSpace.single 1 1 := by
    funext s
    ext i
    fin_cases i <;> simp
  rw [h]
  simpa using ((hasDerivAt_id s).smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))).const_add
    (!₂[0, 0, a] : EuclideanSpace ℝ (Fin 3))

/-- **Sign of a function near an edge.**  Let `H` be differentiable on a ball of `ℝ³` centred at a
point of the line `y₀ = y₁ = 0`, with positive derivative in the direction of the middle
coordinate, and zero on that line.  Then a point of the ball in the plane `y₀ = 0` at which `H` is
nonnegative has nonnegative middle coordinate. -/
theorem nonneg_of_nonneg_of_fderiv_pos {H : EuclideanSpace ℝ (Fin 3) → ℝ}
    {y₀ : EuclideanSpace ℝ (Fin 3)} {η : ℝ} (h0 : y₀ 0 = 0) (h1 : y₀ 1 = 0)
    (hdiff : ∀ y ∈ ball y₀ η, DifferentiableAt ℝ H y)
    (hpos : ∀ y ∈ ball y₀ η, 0 < fderiv ℝ H y (EuclideanSpace.single 1 1))
    (hedge : ∀ y ∈ ball y₀ η, y 0 = 0 → y 1 = 0 → H y = 0)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ ball y₀ η) (hy0 : y 0 = 0) (hH : 0 ≤ H y) :
    0 ≤ y 1 := by
  by_contra hneg
  rw [not_le] at hneg
  have hmem : ∀ s ∈ Set.Icc (y 1) 0, (!₂[0, s, y 2] : EuclideanSpace ℝ (Fin 3)) ∈ ball y₀ η := by
    intro s hs
    rw [mem_ball, EuclideanSpace.dist_eq] at hy ⊢
    refine lt_of_le_of_lt (Real.sqrt_le_sqrt ?_) hy
    simp only [Fin.sum_univ_three, Real.dist_eq, sq_abs]
    have e0 : (![0, s, y 2] : Fin 3 → ℝ) 0 = 0 := rfl
    have e1 : (![0, s, y 2] : Fin 3 → ℝ) 1 = s := rfl
    have e2 : (![0, s, y 2] : Fin 3 → ℝ) 2 = y 2 := rfl
    rw [e0, e1, e2, h0, h1, hy0]
    nlinarith [hs.1, hs.2]
  have hℓy : (!₂[0, y 1, y 2] : EuclideanSpace ℝ (Fin 3)) = y := by
    ext i
    fin_cases i <;> simp [hy0]
  have hu : ∀ s ∈ Set.Icc (y 1) 0, HasDerivAt (fun s : ℝ => H !₂[0, s, y 2])
      (fderiv ℝ H !₂[0, s, y 2] (EuclideanSpace.single 1 1)) s :=
    fun s hs => (hdiff _ (hmem s hs)).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_middleLine (y 2) s)
  have hmono : StrictMonoOn (fun s : ℝ => H !₂[0, s, y 2]) (Set.Icc (y 1) 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun s hs => (hu s hs).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hs' := Set.Ioo_subset_Icc_self hs
      rw [(hu s hs').deriv]
      exact hpos _ (hmem s hs')
  have hlt := hmono (Set.left_mem_Icc.2 hneg.le) (Set.right_mem_Icc.2 hneg.le) hneg
  simp only [hℓy] at hlt
  have h00 : H !₂[0, 0, y 2] = 0 :=
    hedge _ (hmem 0 (Set.right_mem_Icc.2 hneg.le)) rfl rfl
  linarith

/-- A real function vanishing at `0` with positive derivative `d` there is at least `(d / 2) t`
for small `t ≥ 0`. -/
theorem eventually_mul_le_of_hasDerivAt_pos {γ : ℝ → ℝ} {d : ℝ} (hγ : HasDerivAt γ d 0)
    (h0 : γ 0 = 0) (hd : 0 < d) : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ici 0), d / 2 * t ≤ γ t := by
  have h1 := (hasDerivAt_iff_isLittleO.1 hγ).def (half_pos hd)
  have h2 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ici 0), ‖γ t - γ 0 - (t - 0) • d‖ ≤ d / 2 * ‖t - 0‖ :=
    nhdsWithin_le_nhds h1
  filter_upwards [h2, self_mem_nhdsWithin] with t ht ht0
  have ht0' : (0 : ℝ) ≤ t := ht0
  rw [h0, sub_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg ht0'] at ht
  have := (abs_le.1 ht).1
  linarith

/-- If a real function vanishing at `0` is at least `c t` for small `t ≥ 0`, its derivative at
`0` is at least `c`. -/
theorem le_of_eventually_mul_le_of_hasDerivAt {γ : ℝ → ℝ} {d c : ℝ} (hγ : HasDerivAt γ d 0)
    (h0 : γ 0 = 0) (h : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ici 0), c * t ≤ γ t) : c ≤ d := by
  have h1 := hγ.tendsto_slope_zero_right
  have h2 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), c * t ≤ γ t :=
    nhdsWithin_mono _ Set.Ioi_subset_Ici_self h
  refine ge_of_tendsto h1 ?_
  filter_upwards [h2, self_mem_nhdsWithin] with t ht ht0
  have ht0' : (0 : ℝ) < t := ht0
  rw [zero_add, h0, sub_zero, smul_eq_mul, inv_mul_eq_div, le_div_iff₀ ht0']
  exact ht

/-- **Transition maps of edge charts.**  Let `τ` be a map of `ℝ³`, differentiable at a point `y₀`
of the line `y₀ = y₁ = 0` with injective derivative there, which near `y₀` maps the half-plane
`y₀ = 0`, `y₁ ≥ 0` into itself and the line `y₀ = y₁ = 0` into itself.  Then the derivative of
`τ` at `y₀` moves the middle unit vector strictly into the half-plane: its middle coordinate is
positive. -/
theorem fderiv_single_one_pos_of_maps_halfPlane
    {τ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {y₀ : EuclideanSpace ℝ (Fin 3)}
    (h0 : y₀ 0 = 0) (h1 : y₀ 1 = 0) (hτ : DifferentiableAt ℝ τ y₀)
    (hinj : Function.Injective (fderiv ℝ τ y₀))
    (hhalf : ∀ᶠ y in nhds y₀, y 0 = 0 → 0 ≤ y 1 → (τ y) 0 = 0 ∧ 0 ≤ (τ y) 1)
    (hedge : ∀ᶠ y in nhds y₀, y 0 = 0 → y 1 = 0 → (τ y) 0 = 0 ∧ (τ y) 1 = 0) :
    0 < (fderiv ℝ τ y₀ (EuclideanSpace.single 1 1)) 1 := by
  set A := fderiv ℝ τ y₀ with hA
  -- the two coordinate lines through `y₀`
  have hline : ∀ i : Fin 3, HasDerivAt (fun t : ℝ => y₀ + t • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ)) 0 := by
    intro i
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add y₀
  have hcomp : ∀ i j : Fin 3, HasDerivAt
      (fun t : ℝ => (τ (y₀ + t • EuclideanSpace.single i (1 : ℝ))) j)
      ((A (EuclideanSpace.single i 1)) j) 0 := by
    intro i j
    have hτ' : HasFDerivAt τ A (y₀ + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := by
      simpa using hτ.hasFDerivAt
    have := hτ'.comp_hasDerivAt (0 : ℝ) (hline i)
    exact ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt).comp_hasDerivAt
      (0 : ℝ) this
  have htend : ∀ i : Fin 3, Filter.Tendsto
      (fun t : ℝ => y₀ + t • EuclideanSpace.single i (1 : ℝ)) (nhds 0) (nhds y₀) := by
    intro i
    have := (hline i).continuousAt.tendsto
    simpa using this
  -- along the edge direction the first two coordinates stay zero
  have hE : ∀ j : Fin 3, (j = 0 ∨ j = 1) → (A (EuclideanSpace.single 2 1)) j = 0 := by
    intro j hj
    have hev : (fun t : ℝ => (τ (y₀ + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) j)
        =ᶠ[nhds 0] fun _ => (0 : ℝ) := by
      filter_upwards [(htend 2).eventually hedge] with t ht
      have := ht (by simp [h0]) (by simp [h1])
      rcases hj with rfl | rfl
      · exact this.1
      · exact this.2
    exact (hcomp 2 j).unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev)
  -- the value at `y₀`
  have hval := hedge.self_of_nhds h0 h1
  -- along the middle direction, for `t ≥ 0`
  have hM : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ici 0),
      (τ (y₀ + t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))) 0 = 0 ∧
        0 ≤ (τ (y₀ + t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))) 1 := by
    have := nhdsWithin_le_nhds (s := Set.Ici (0 : ℝ)) ((htend 1).eventually hhalf)
    filter_upwards [this, self_mem_nhdsWithin] with t ht ht0
    have ht0' : (0 : ℝ) ≤ t := ht0
    exact ht (by simp [h0]) (by simp [h1, ht0'])
  have hA10 : (A (EuclideanSpace.single 1 1)) 0 = 0 := by
    have hw : HasDerivWithinAt
        (fun t : ℝ => (τ (y₀ + t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))) 0) 0
        (Set.Ici 0) 0 := by
      refine (hasDerivWithinAt_const (0 : ℝ) (Set.Ici 0) (0 : ℝ)).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [hM] with t ht using ht.1
      · simpa using hval.1
    exact (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ (hcomp 1 0).hasDerivWithinAt hw
  have hA11 : 0 ≤ (A (EuclideanSpace.single 1 1)) 1 := by
    refine le_of_eventually_mul_le_of_hasDerivAt (hcomp 1 1) (by simpa using hval.2) ?_
    filter_upwards [hM] with t ht
    simpa using ht.2
  refine lt_of_le_of_ne hA11 (fun hzero => ?_)
  have key : A ((A (EuclideanSpace.single 2 1)) 2 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
      - (A (EuclideanSpace.single 1 1)) 2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = 0 := by
    rw [map_sub, map_smul, map_smul]
    ext i
    fin_cases i
    · simp [hA10, hE 0 (Or.inl rfl)]
    · simp [← hzero, hE 1 (Or.inr rfl)]
    · simp [mul_comm]
  have key2 := hinj (key.trans (map_zero A).symm)
  have hb : (A (EuclideanSpace.single 2 1)) 2 = 0 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) key2
    simpa using this
  have hA2 : A (EuclideanSpace.single 2 1) = 0 := by
    ext i
    fin_cases i
    · simpa using hE 0 (Or.inl rfl)
    · simpa using hE 1 (Or.inr rfl)
    · simpa using hb
  have := hinj (hA2.trans (map_zero A).symm)
  have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) this
  simp at this

end StraightenCoordinate
