/-
Standard ends of punctured surfaces in a symplectisation.
-/
import Canon.Lemmas.EmbeddedContact.Index.OrbitCylinder

/-!
# Standard ends

## Main definitions

* `EmbeddedContact.halfCylinder`: the half-cylinder over a closed orbit in a polar coordinate.
* `EmbeddedContact.Parametrisation.IsStandardEnd`: an end that covers a half-cylinder.
* `EmbeddedContact.Parametrisation.withMap`: the same punctured surface with another map.

## Main results

* `EmbeddedContact.isStandardEnd_orbitCylinder_zero`,
  `EmbeddedContact.isStandardEnd_orbitCylinder_infty`: both ends of the holomorphic cylinder over a
  closed orbit are standard, whatever the period is.
-/

universe u

open scoped Manifold ContDiff Topology
open Set Filter
open Canon.Models.RiemannSphereOnePoint

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The half-cylinder over an orbit `γ` of period `T` in a polar coordinate, with its end at zero:
at plus infinity for `σ = 1` and at minus infinity for `σ = -1`.  It is a half of the holomorphic
cylinder `orbitCylinder γ T`. -/
def halfCylinder (γ : ℝ → M) (T : ℝ) (σ : ℤˣ) (ζ : ℂ) : ℝ × M :=
  (-((σ : ℤ) : ℝ) * T * Real.log ‖ζ‖ / (2 * Real.pi),
    γ (-((σ : ℤ) : ℝ) * T * ζ.arg / (2 * Real.pi)))

namespace Parametrisation

/-- The puncture `p` is a *standard end* at the `m`-fold cover of the orbit `C`: near it the surface
is the half-cylinder over the orbit after the `m`-th power of the coordinate. -/
def IsStandardEnd (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (u : Parametrisation M)
    (p : u.Domain) (σ : ℤˣ) (C : Set M) (m : ℕ) : Prop :=
  0 < m ∧ ∃ (γ : ℝ → M) (T : ℝ), Manifold3.IsReebOrbit α γ T ∧ range γ = C ∧
    ∀ᶠ z in 𝓝[≠] p, u.map z = halfCylinder γ T σ ((chartAt ℂ p z - chartAt ℂ p p) ^ m)

/-- The same punctured surface with another map. -/
def withMap (u : Parametrisation M) (f : u.Domain → ℝ × M) : Parametrisation M :=
  { u with map := f }

end Parametrisation

variable {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {γ : ℝ → M} {T : ℝ}

/-- The negative end of the holomorphic cylinder over a closed orbit is standard. -/
theorem isStandardEnd_orbitCylinder_zero (hγ : Manifold3.IsReebOrbit α γ T) :
    (orbitCylinder γ T).IsStandardEnd α ((0 : ℂ) : OnePoint ℂ) (-1) (range γ) 1 := by
  refine ⟨one_pos, γ, T, hγ, rfl, mem_nhdsWithin_of_mem_nhds
    (mem_of_superset (OnePoint.isOpen_range_coe.mem_nhds ⟨0, rfl⟩) ?_)⟩
  rintro _ ⟨w, rfl⟩
  change (T / (2 * Real.pi) * Real.log ‖w‖, γ (T / (2 * Real.pi) * w.arg)) = halfCylinder γ T
    (-1) ((chartZero (w : OnePoint ℂ) - chartZero ((0 : ℂ) : OnePoint ℂ)) ^ 1)
  rw [chartZero_coe, chartZero_coe, sub_zero, pow_one, halfCylinder]
  refine Prod.ext ?_ (congrArg γ ?_)
  · push_cast
    ring
  · push_cast
    ring

/-- The positive end of the holomorphic cylinder over a closed orbit is standard. -/
theorem isStandardEnd_orbitCylinder_infty (hγ : Manifold3.IsReebOrbit α γ T) :
    (orbitCylinder γ T).IsStandardEnd α OnePoint.infty 1 (range γ) 1 := by
  refine ⟨one_pos, γ, T, hγ, rfl, ?_⟩
  have h0 : ∀ᶠ z : OnePoint ℂ in 𝓝[≠] OnePoint.infty, z ≠ ((0 : ℂ) : OnePoint ℂ) :=
    mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds (OnePoint.infty_ne_coe 0))
  filter_upwards [h0, self_mem_nhdsWithin] with z hz hz'
  obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hz'
  have hw : w ≠ 0 := fun h => hz (h ▸ rfl)
  change (T / (2 * Real.pi) * Real.log ‖w‖, γ (T / (2 * Real.pi) * w.arg)) = halfCylinder γ T
    1 ((chartInfty (w : OnePoint ℂ) - chartInfty OnePoint.infty) ^ 1)
  rw [chartInfty_apply, chartInfty_apply, sphereInv_infty, sphereInv_coe_of_ne hw, chartZero_coe,
    chartZero_coe, sub_zero, pow_one, halfCylinder, norm_inv, Real.log_inv, Complex.arg_inv]
  refine Prod.ext ?_ ?_
  · push_cast
    ring
  · split_ifs with h
    · refine (congrArg γ ?_).trans (hγ.2.2.1 _)
      rw [h]
      push_cast
      field_simp
      ring
    · refine congrArg γ ?_
      push_cast
      ring

end EmbeddedContact
