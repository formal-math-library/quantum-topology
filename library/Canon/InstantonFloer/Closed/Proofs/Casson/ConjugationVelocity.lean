/-
Velocities of conjugation as covariant derivatives on the sides of a collar.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.SideDecompose
import Canon.InstantonFloer.Closed.Proofs.Casson.SideVelocity

/-!
# Velocities of conjugation

A solution of the linearised equation on a side of a collar which has, below or above the layers,
the periods of the orbit of a vector `η` is on the whole side the covariant derivative of a
function with value `η` at the base point.  Along a line of the collar on which neither the
connection nor the solution has a component this function keeps its value, so the base point may
move along it.  These are the parallel extensions of the cut complex.

## Main results

* `FarTopology.InstantonClosed.Casson.CollarLayers.exists_isPrimitiveOn_below`,
  `CollarLayers.exists_isPrimitiveOn_above`: the primitives on the sides.
* `FarTopology.InstantonClosed.Casson.CollarLayers.eq_of_isPrimitiveOn_line`: moving the base
  point.
-/

noncomputable section

open InstantonFloer.Closed Set Filter Matrix Canon.CassonHeegaard
open scoped Manifold ContDiff Quaternion Topology

namespace FarTopology.InstantonClosed.Casson

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o' : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o'} {A b : Form M} {η : ℍ[ℝ]}

omit [T2Space M] in
/-- Adding a constant to a function adds its covariant derivative. -/
private theorem isPrimitiveOn_const_add (hη : η.re = 0) {R : Set M} {γ : M → ℍ[ℝ]}
    (hγ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ γ) (hre : ∀ x, (γ x).re = 0)
    (h : ∀ x ∈ R, ∀ a, b a x = covDeriv e A (fun _ => η) a x + covDeriv e A γ a x) :
    IsPrimitiveOn e A b R ((fun _ => η) + γ) := fun x hx =>
  ⟨contMDiffAt_const.add (hγ x), by simp [hη, hre], fun a => by
    rw [covDeriv_add_apply a mdifferentiableAt_const (hγ.mdifferentiableAt (by simp)), h x hx a]⟩

omit [T2Space M] in
/-- A form with the periods of the orbit of a vector has those of the covariant derivative of the
constant. -/
private theorem period_eq_covDeriv_const (hA : IsConnection A) (hη : η.re = 0) {U : Set M}
    (hU : IsOpen U) (hflat : ∀ x ∈ U, ∀ a, starCurvature e A a x = 0)
    {τ : PathTransport U (unitary ℍ[ℝ])} (hτ : IsFlatTransport e A Subtype.val τ) {x₀ : U}
    {ι : Type*} (p : ι → Path x₀ x₀) {i : ι}
    (hper : period e A b ((p i).map continuous_subtype_val) = star (τ.toFun (p i) : ℍ[ℝ]) *
      imQuaternion (fun l => (orbitMatrix (fun i => unitaryMatrix (τ.toFun (p i))⁻¹) *ᵥ
        imCoords η) (i, l)) * (τ.toFun (p i) : ℍ[ℝ])) :
    period e A (covDeriv e A fun _ => η) ((p i).map continuous_subtype_val) =
      period e A b ((p i).map continuous_subtype_val) :=
  (period_eq_orbit hA hU hflat continuous_subtype_val (fun y => y.2) hτ (φ := fun _ => η)
    (fun _ _ => ⟨contMDiffAt_const, hη, fun _ => rfl⟩) p i).trans hper.symm

namespace CollarLayers

variable {o : Manifold.Orientation (𝓡 3) M} {g N : ℕ} (C : CollarLayers o g)

omit [T2Space M] in
/-- **Moving the base point**: along a piece of a line of the collar on which neither the
connection nor the form has a component, a primitive of the form is constant. -/
theorem eq_of_isPrimitiveOn_line {R : Set M} {ψ : M → ℍ[ℝ]} (hψ : IsPrimitiveOn e A b R ψ)
    {q : C.surface} {σ t : ℝ} (hR : ∀ r ∈ uIcc σ t, C.collar (q, r) ∈ R)
    (hAl : ∀ r ∈ uIcc σ t, alongCurve e A (fun r => C.collar (q, r)) r = 0)
    (hbl : ∀ r ∈ uIcc σ t, alongCurve e b (fun r => C.collar (q, r)) r = 0) :
    ψ (C.collar (q, t)) = ψ (C.collar (q, σ)) := by
  have hd : ∀ r ∈ uIcc σ t, HasDerivAt (fun r => ψ (C.collar (q, r))) 0 r := fun r hr => by
    have hψd := (hψ _ (hR r hr)).1.mdifferentiableAt (show (∞ : ℕ∞ω) ≠ 0 by simp)
    have hc := (C.contMDiff_line q r).mdifferentiableAt (show (∞ : ℕ∞ω) ≠ 0 by simp)
    have h := alongCurve_covDeriv (e := e) (A := A) hc hψd
    rw [hAl r hr, Ring.lie_def, zero_mul, mul_zero, sub_zero, add_zero,
      show alongCurve e (covDeriv e A ψ) (fun r => C.collar (q, r)) r =
        alongCurve e b (fun r => C.collar (q, r)) r by
          simp only [alongCurve, (hψ _ (hR r hr)).2.2], hbl r hr] at h
    refine (mdifferentiableAt_iff_differentiableAt.1 (hψd.comp r hc)).hasDerivAt.congr_deriv ?_
    exact h.symm
  obtain h | h := le_total σ t
  · rw [uIcc_of_le h] at hd
    exact constant_of_has_deriv_right_zero (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
      (fun r hr => (hd r (Ico_subset_Icc_self hr)).hasDerivWithinAt) t ⟨h, le_rfl⟩
  · rw [uIcc_of_ge h] at hd
    exact (constant_of_has_deriv_right_zero
      (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
      (fun r hr => (hd r (Ico_subset_Icc_self hr)).hasDerivWithinAt) σ ⟨h, le_rfl⟩).symm

variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  (T : Fin N → SU2Rep.TwistCurve g) (s : Fin N → ℝ) {ν : Fin N → Form M → Form M}
  (hν : ∀ k B, IsConnection B →
    IsGradient e ((C.isLayer_layerMap e (T k) (layerHeight k)).datum.eval e) B (ν k B))
  (hA : IsConnection A) (hb : IsConnection b) (hη : η.re = 0)
include hν hA hb hη

/-- **The parallel extension below**: a solution on the first side with the collar below `h` with
the periods below `l` of the orbit of `η` is on that side the covariant derivative of a function
with value `η` at the base point. -/
theorem exists_isPrimitiveOn_below {l h : ℝ} (hl0 : 0 < l) (hl : l ≤ 1 / 2) (hlh : l ≤ h)
    (hcrit : ∀ x ∈ C.below h, ∀ a, starCurvature e A a x + ∑ k, s k • ν k A a x = 0)
    (hflat : ∀ x ∈ C.below l, ∀ a, starCurvature e A a x = 0)
    [PathConnectedSpace (C.below l)] (x₀ : C.below l) {ι : Type*} (p : ι → Path x₀ x₀)
    (hgen : Subgroup.closure (range fun i =>
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p i))) = ⊤)
    {τ : PathTransport (C.below l) (unitary ℍ[ℝ])}
    (hτ : IsFlatTransport e A Subtype.val τ)
    (hper : ∀ i, period e A b ((p i).map continuous_subtype_val) =
      star (τ.toFun (p i) : ℍ[ℝ]) *
        imQuaternion (fun k => (orbitMatrix (fun i => unitaryMatrix (τ.toFun (p i))⁻¹) *ᵥ
          imCoords η) (i, k)) * (τ.toFun (p i) : ℍ[ℝ]))
    (hsol : ∀ x ∈ C.below h, ∀ a,
      starCovCurl e A b a x + ∑ k, s k • derivAlong (ν k) 1 A b a x = 0) :
    ∃ ψ, ψ (x₀ : M) = η ∧ IsPrimitiveOn e A b (C.below h) ψ := by
  have hd := isConnection_covDeriv_of_smooth (e := e) hA (γ := fun _ => η) contMDiff_const
    fun _ => hη
  obtain ⟨γ, hγ, hre, h0, heq⟩ := C.exists_eq_add_covDeriv_below T s hν hA hl0 hl hlh hcrit x₀ p
    hgen hd
    (fun x hx a => C.linearised_covDeriv T s hν hA contMDiff_const (fun _ => hη) (hcrit x hx a))
    (fun i => period_eq_covDeriv_const hA hη (C.isOpen_below hl0) hflat hτ p (hper i)) hb hsol
  exact ⟨(fun _ => η) + γ, by simp [h0], isPrimitiveOn_const_add hη hγ hre heq⟩

/-- **The parallel extension above**: the same on what is left above `r`, from the periods above
`m`. -/
theorem exists_isPrimitiveOn_above {m r : ℝ} (hr0 : 0 ≤ r) (hrm : r ≤ m) (hm : 2 * N - 1 / 2 ≤ m)
    (hcrit : ∀ x ∈ C.above r, ∀ a, starCurvature e A a x + ∑ k, s k • ν k A a x = 0)
    (hflat : ∀ x ∈ C.above m, ∀ a, starCurvature e A a x = 0)
    [PathConnectedSpace (C.above m)] (x₀ : C.above m) {ι : Type*} (p : ι → Path x₀ x₀)
    (hgen : Subgroup.closure (range fun i =>
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p i))) = ⊤)
    {τ : PathTransport (C.above m) (unitary ℍ[ℝ])}
    (hτ : IsFlatTransport e A Subtype.val τ)
    (hper : ∀ i, period e A b ((p i).map continuous_subtype_val) =
      star (τ.toFun (p i) : ℍ[ℝ]) *
        imQuaternion (fun k => (orbitMatrix (fun i => unitaryMatrix (τ.toFun (p i))⁻¹) *ᵥ
          imCoords η) (i, k)) * (τ.toFun (p i) : ℍ[ℝ]))
    (hsol : ∀ x ∈ C.above r, ∀ a,
      starCovCurl e A b a x + ∑ k, s k • derivAlong (ν k) 1 A b a x = 0) :
    ∃ ψ, ψ (x₀ : M) = η ∧ IsPrimitiveOn e A b (C.above r) ψ := by
  have hd := isConnection_covDeriv_of_smooth (e := e) hA (γ := fun _ => η) contMDiff_const
    fun _ => hη
  obtain ⟨γ, hγ, hre, h0, heq⟩ := C.exists_eq_add_covDeriv_above T s hν hA hr0 hrm hm hcrit x₀ p
    hgen hd
    (fun x hx a => C.linearised_covDeriv T s hν hA contMDiff_const (fun _ => hη) (hcrit x hx a))
    (fun i => period_eq_covDeriv_const hA hη (C.isOpen_above m) hflat hτ p (hper i)) hb hsol
  exact ⟨(fun _ => η) + γ, by simp [h0], isPrimitiveOn_const_add hη hγ hre heq⟩

end CollarLayers

end FarTopology.InstantonClosed.Casson

end
