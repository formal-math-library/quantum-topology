/-
The Hessian of the Chern-Simons-Dirac functional on gauge classes of configurations, and
non-degenerate monopoles.
-/
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Canon.SeibergWitten.Gauge

/-!
# Non-degenerate monopoles by the Hessian

Let `c = (ψ, A)` be a configuration of class `L²_1` on a closed three-manifold `M` with a frame
`e` and a nowhere zero vector field `u`.  The Seiberg-Witten map takes `c` to a square integrable
pair of a spinor and of an imaginary one-form.  It is the gradient of the Chern-Simons-Dirac
functional, so its derivative `F` at `c` is the Hessian of that functional on configurations.  The
gauge group moves `c` in the directions `G f = (-f ψ, 2 df)` for imaginary functions `f`, and the
kernel of the adjoint `G^*` is the tangent space of the space of gauge classes.  The Hessian on
gauge classes is the restriction of `F` to this kernel, projected back to it.  An irreducible
monopole is non-degenerate if this Hessian is invertible.

## Main definitions

* `FurtherNotions.seibergWittenMap he u`: the Seiberg-Witten map from configurations to `L²`.
* `FurtherNotions.gaugeDirections he u c`: the image of `G` in `L²`.
* `FurtherNotions.monopoleHessian he u c`: the Hessian at the configuration `c` on gauge classes.
* `FurtherNotions.IsNondegenerateMonopole he u η c`: the configuration `c` is a non-degenerate
  irreducible monopole for the perturbation `i η`.
-/

open scoped Manifold ContDiff
open Set Quaternion Manifold MeasureTheory SeibergWitten

noncomputable section

namespace FurtherNotions

/-- The pairs of a spinor and of a real one-form at a point, with the Euclidean scalar product.
The one-form is given by its three components in an orthonormal frame. -/
abbrev SpinorForm : Type := WithLp 2 (ℍ[ℝ] × EuclideanSpace ℝ (Fin 3))

/-- A pair of a spinor and of a one-form, as a vector of the Euclidean space of pairs. -/
def spinorForm : (ℍ[ℝ] × (Fin 3 → ℝ)) ≃L[ℝ] SpinorForm :=
  ((ContinuousLinearEquiv.refl ℝ ℍ[ℝ]).prodCongr (EuclideanSpace.equiv (Fin 3) ℝ).symm).trans
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] (EuclideanSpace ℝ (Fin 3))).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The inclusion of the pairs of class `L²_1` in the square integrable pairs. -/
def configurationInclusion (he : IsLocalFrameOn I E ∞ e univ) :
    Configuration he →L[ℝ] Lp SpinorForm 2 (frameVolume e) :=
  ((spinorForm : ℍ[ℝ] × (Fin 3 → ℝ) →L[ℝ] SpinorForm) ∘L
      ContinuousLinearMap.fst ℝ _ (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))).compLpL 2 (frameVolume e) ∘L
    (frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ)) he).subtypeL

open Classical in
/-- The Seiberg-Witten map from configurations of class `L²_1` to square integrable pairs:
`(ψ, A)` goes to `(D_A ψ, (1/2) q(ψ) - ∗F_A)`, the imaginary one-form being divided by `i`.  On a
closed manifold the value is always square integrable; in general the map is `0` where it is
not. -/
def seibergWittenMap (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (c : Configuration he) : Lp SpinorForm 2 (frameVolume e) :=
  if h : MemLp (fun x => spinorForm (seibergWittenAt he u 0 x (c.1 x))) 2 (frameVolume e) then
    h.toLp _
  else 0

/-- The image in `L²` of the infinitesimal gauge action `G` at the configuration `c = (ψ, A)`: the
square integrable pairs `G (i f) = (-i f ψ, 2 i df)` for the real functions `f` of class `L²_1`,
the imaginary one-form being divided by `i`. -/
def gaugeDirections (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (c : Configuration he) : Submodule ℝ (Lp SpinorForm 2 (frameVolume e)) where
  carrier := {z | ∃ f : ↥(frameSobolevJets ℝ he), z =ᵐ[frameVolume e] fun x => spinorForm
    (-((f.1 x).1 • spinorSMul (direction he u x) Complex.I (c.1 x).1.1), (2 : ℝ) • (f.1 x).2)}
  add_mem' := by
    rintro z w ⟨f, hf⟩ ⟨g, hg⟩
    refine ⟨f + g, ?_⟩
    filter_upwards [Lp.coeFn_add z w, hf, hg, Lp.coeFn_add f.1 g.1] with x h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, h3, ← map_add, Submodule.coe_add, h4]
    simp [add_smul, add_comm]
  zero_mem' := by
    refine ⟨0, ?_⟩
    filter_upwards [Lp.coeFn_zero SpinorForm 2 (frameVolume e),
      Lp.coeFn_zero (ℝ × (Fin 3 → ℝ)) 2 (frameVolume e)] with x h1 h2
    rw [h1, Submodule.coe_zero, h2]
    refine (map_zero spinorForm).symm.trans (congrArg spinorForm (Prod.ext ?_ ?_)) <;> simp
  smul_mem' := by
    rintro r z ⟨f, hf⟩
    refine ⟨r • f, ?_⟩
    filter_upwards [Lp.coeFn_smul r z, hf, Lp.coeFn_smul r f.1] with x h1 h2 h3
    rw [h1, Pi.smul_apply, h2, ← map_smul, Submodule.coe_smul, h3]
    simp [mul_smul, smul_comm r (2 : ℝ)]

/-- The Hessian of the Chern-Simons-Dirac functional on gauge classes, at the configuration
`c = (ψ, A)` of class `L²_1` on a closed three-manifold.  Let `F` be the derivative at `c` of the
Seiberg-Witten map, a bounded operator from `L²_1` to `L²`, and `G` the infinitesimal gauge action
at `c`.  The kernel in `L²` of the adjoint `G^*` is the orthogonal complement of the image of `G`,
and its kernel in `L²_1` consists of the pairs of class `L²_1` in that complement.  The Hessian
sends a pair in the second kernel to the orthogonal projection on the first one of its image under
`F`.

See more: bohn-intro-sw-3-manifolds p.50
Convention: frame model: metric with `e` orthonormal, spin-c structure of the nowhere zero field `u`, imaginary forms divided by `i`; a bounded operator on its domain with the norm of `L²_1`; `M` is closed in the source, elsewhere `F` counts as `0` where the Seiberg-Witten map has no derivative. -/
def monopoleHessian (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (c : Configuration he) :
    ↥((gaugeDirections he u c)ᗮ.comap (configurationInclusion he).toLinearMap) →L[ℝ]
      ↥(gaugeDirections he u c)ᗮ :=
  (gaugeDirections he u c)ᗮ.orthogonalProjectionOnto ∘L fderiv ℝ (seibergWittenMap he u) c ∘L
    Submodule.subtypeL _

/-- The configuration `c` is a non-degenerate irreducible monopole for the perturbation `i η`: it
solves the Seiberg-Witten equations perturbed by `i η` (`SeibergWitten.IsMonopole`), only the
trivial gauge transformation fixes it (`SeibergWitten.IsIrreducible`), and its Hessian
`FurtherNotions.monopoleHessian` is invertible, as an operator from the kernel of `G^*` in `L²_1` to
the kernel of `G^*` in `L²`.  The perturbation changes the Seiberg-Witten map by a constant, so it
enters through the equations only.

See more: bohn-intro-sw-3-manifolds p.51
See more: bohn-intro-sw-3-manifolds p.66
Convention: for the equations perturbed by `i η`, as in the source's third chapter, with the same Hessian for every `η`; `η = 0` is Definition (II, 4.2); no other configuration is non-degenerate. -/
def IsNondegenerateMonopole (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (c : Configuration he) : Prop :=
  IsMonopole he u η c ∧ IsIrreducible he u c ∧ (monopoleHessian he u c).IsInvertible

end FurtherNotions
