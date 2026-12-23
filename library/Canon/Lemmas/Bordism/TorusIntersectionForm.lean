/-
The intersection form of the flat torus of dimension two and its Lagrangian lines.
-/
import Canon.Bordism.Lagrangian
import Canon.LinearAlgebra.Lagrangian
import Canon.Lemmas.Manifold.TorusFirstCohomology

/-!
# The intersection form of the flat torus

On the first cohomology of the torus `ℝ² / ℤ²`, with coefficients in a commutative ring, the
form `(v, w) ↦ p₁(v) p₂(w) - p₂(v) p₁(w)` in the two periods is the intersection form given by
the fundamental cycle of the unit square (`BordismB.isIntersectionForm_flatTorus_periodForm`).
The two winding classes are a symplectic basis for it
(`Manifold.FlatTorus.eq_periodForm_smul_add_periodForm_smul`), and with coefficients in a field
its Lagrangian subspaces include every line
(`Manifold.FlatTorus.isLagrangian_periodForm_span_singleton`), but neither the zero subspace nor
the whole space.
-/

open CategoryTheory Simplicial Opposite

namespace Manifold.FlatTorus

open AlgebraicTopology

variable (R : Type*) [CommRing R]

/-- The form `(v, w) ↦ p₁(v) p₂(w) - p₂(v) p₁(w)` on the first cohomology of the torus of
dimension two, where `p₁` and `p₂` are the periods along the lower side and along the left side
of the unit square. -/
noncomputable def periodForm : LinearMap.BilinForm R (singularCohomologyB R (FlatTorus 2) R 1) :=
  (LinearMap.mul R R).compl₁₂ (periodOne R) (periodTwo R) -
    (LinearMap.mul R R).compl₁₂ (periodTwo R) (periodOne R)

/-- The value of the period form in terms of the periods. -/
theorem periodForm_apply (v w : singularCohomologyB R (FlatTorus 2) R 1) :
    periodForm R v w = periodOne R v * periodTwo R w - periodTwo R v * periodOne R w :=
  rfl

/-- The period form on the classes of two cocycles is the value of their cup product on the
fundamental cycle given by the unit square. -/
theorem periodForm_mk_mk (φ ψ : singularCocyclesB R (FlatTorus 2) R 1) :
    periodForm R (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul R R) 1 1 φ.1 ψ.1)
        fundamentalCycle := by
  exact (congrArg₂ (fun a b : R => a - b)
    (congrArg₂ (fun a b : R => a * b) (periodOne_mk R φ) (periodTwo_mk R ψ))
    (congrArg₂ (fun a b : R => a * b) (periodTwo_mk R φ) (periodOne_mk R ψ))).trans
      (linearCombination_cochainCup_fundamentalCycle φ.1 ψ.1).symm

/-- The period form vanishes on the diagonal. -/
theorem periodForm_self (v : singularCohomologyB R (FlatTorus 2) R 1) : periodForm R v v = 0 := by
  rw [periodForm_apply]
  ring

/-- The period form against the first winding class is the second period. -/
theorem periodForm_windingClassOne (v : singularCohomologyB R (FlatTorus 2) R 1) :
    periodForm R (windingClassOne R) v = periodTwo R v := by
  rw [periodForm_apply, periodOne_windingClassOne, periodTwo_windingClassOne]
  ring

/-- The period form against the second winding class is the first period. -/
theorem periodForm_windingClassTwo (v : singularCohomologyB R (FlatTorus 2) R 1) :
    periodForm R v (windingClassTwo R) = periodOne R v := by
  rw [periodForm_apply, periodOne_windingClassTwo, periodTwo_windingClassTwo]
  ring

/-- The period form on the first and the second winding class is `1`. -/
theorem periodForm_windingClassOne_windingClassTwo :
    periodForm R (windingClassOne R) (windingClassTwo R) = 1 := by
  rw [periodForm_windingClassOne, periodTwo_windingClassTwo]

/-- The period form on the second and the first winding class is `-1`. -/
theorem periodForm_windingClassTwo_windingClassOne :
    periodForm R (windingClassTwo R) (windingClassOne R) = -1 := by
  rw [periodForm_apply, periodOne_windingClassTwo, periodTwo_windingClassTwo,
    periodOne_windingClassOne, periodTwo_windingClassOne]
  ring

/-- **Symplectic basis.**  Every class of degree one of the torus is the combination of the two
winding classes whose coefficients are its values under the period form against the second and
against the first winding class. -/
theorem eq_periodForm_smul_add_periodForm_smul (v : singularCohomologyB R (FlatTorus 2) R 1) :
    v = periodForm R v (windingClassTwo R) • windingClassOne R +
      periodForm R (windingClassOne R) v • windingClassTwo R := by
  rw [periodForm_windingClassOne, periodForm_windingClassTwo]
  exact eq_periodOne_smul_add_periodTwo_smul R v

/-- The zero subspace is not Lagrangian for the period form. -/
theorem not_isLagrangian_periodForm_bot [Nontrivial R] :
    ¬ (periodForm R).IsLagrangianB ⊥ := by
  rintro ⟨-, hmax⟩
  have h := hmax (Submodule.span R {windingClassOne R}) bot_le (by
    intro a ha b hb
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 ha
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hb
    simp only [map_smul, LinearMap.smul_apply, periodForm_self, smul_zero])
  exact windingClassOne_ne_zero R
    ((Submodule.mem_bot R).1 (h (Submodule.mem_span_singleton_self _)))

/-- The whole first cohomology is not Lagrangian for the period form. -/
theorem not_isLagrangian_periodForm_top [Nontrivial R] :
    ¬ (periodForm R).IsLagrangianB ⊤ := by
  rintro ⟨hiso, -⟩
  have h := hiso (windingClassOne R) Submodule.mem_top (windingClassTwo R) Submodule.mem_top
  rw [periodForm_windingClassOne, periodTwo_windingClassTwo] at h
  exact one_ne_zero h

/-- **The Lagrangian lines of the torus.**  With coefficients in a field, the line spanned by a
non-zero class of degree one of the torus is Lagrangian for the period form. -/
theorem isLagrangian_periodForm_span_singleton {K : Type*} [Field K]
    {u : singularCohomologyB K (FlatTorus 2) K 1} (hu : u ≠ 0) :
    (periodForm K).IsLagrangianB (Submodule.span K {u}) := by
  refine ⟨?_, fun L' hL' hiso v hv => ?_⟩
  · intro a ha b hb
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 ha
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hb
    simp only [map_smul, LinearMap.smul_apply, periodForm_self, smul_zero]
  · have h := hiso u (hL' (Submodule.mem_span_singleton_self u)) v hv
    rw [periodForm_apply] at h
    rw [Submodule.mem_span_singleton]
    by_cases h1 : periodOne K u = 0
    · have h2 : periodTwo K u ≠ 0 := by
        intro h2
        exact hu (eq_of_periodOne_eq_of_periodTwo_eq K (by rw [h1, map_zero])
          (by rw [h2, map_zero]))
      refine ⟨periodTwo K v / periodTwo K u, eq_of_periodOne_eq_of_periodTwo_eq K ?_ ?_⟩
      · rw [map_smul, h1, smul_zero]
        rw [h1, zero_mul, zero_sub, neg_eq_zero] at h
        exact ((mul_eq_zero.1 h).resolve_left h2).symm
      · rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h2]
    · refine ⟨periodOne K v / periodOne K u, eq_of_periodOne_eq_of_periodTwo_eq K ?_ ?_⟩
      · rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h1]
      · rw [map_smul, smul_eq_mul]
        field_simp
        linear_combination -h

end Manifold.FlatTorus

namespace BordismB

open AlgebraicTopology

/-- The torus `ℝ² / ℤ²` with its standard orientation, as a closed oriented surface. -/
noncomputable def flatTorus : ClosedOrientedManifold 2 :=
  ⟨Manifold.FlatTorus 2, Manifold.FlatTorus.orientation 2⟩

/-- **The intersection form of the torus.**  The period form is an intersection form of the
torus `ℝ² / ℤ²` with its standard orientation: that of the fundamental cycle given by the unit
square cut along its diagonal. -/
theorem isIntersectionForm_flatTorus_periodForm (R : Type*) [CommRing R] :
    flatTorus.IsCupPairing (p := 1) (q := 1) R (Manifold.FlatTorus.periodForm R) :=
  ⟨Manifold.FlatTorus.fundamentalCycle, Manifold.FlatTorus.isFundamentalCycle_fundamentalCycle,
    Manifold.FlatTorus.periodForm_mk_mk R⟩

end BordismB
