import Canon.AlgebraicTopology.Spectrum.Orthogonal.SemifreeBridge
import Canon.Lemmas.ComplementaryLemmas.TransitiveSphere.Morphisms
import Canon.Lemmas.SymmetryType.OrthogonalGroup

/-!
# The tautological representation of the orthogonal group

`O(n)` acts on `ℝⁿ` faithfully and transitively on the unit sphere.
-/

open CategoryTheory OrthogonalEmbeddingSpace
open scoped OnePoint

noncomputable section

namespace ComplementaryLemmas

/-- `O(n)` acts transitively on the vectors of a given length, by reflections. -/
theorem exists_orthogonal_apply_eq {n : ℕ} {v w : EuclideanSpace ℝ (Fin n)} (h : ‖v‖ = ‖w‖) :
    ∃ g, CoordinateFreeOrthogonalSpectrum.orthogonalIsometry n g v = w := by
  refine ⟨(CoordinateFreeOrthogonalSpectrum.orthogonalIsometry n).symm
    (Submodule.reflection (Submodule.span ℝ {v - w})ᗮ), ?_⟩
  rw [MulEquiv.apply_symm_apply]
  exact Submodule.reflection_sub h

/-- The tautological representation of `O(n)` on `ℝⁿ`. -/
abbrev tautological (n : ℕ) : GInnerProductSpace.{0, 0} (Matrix.orthogonalGroup (Fin n) ℝ) where
  carrier := EuclideanSpace ℝ (Fin n)
  act := (CoordinateFreeOrthogonalSpectrum.orthogonalIsometry n).toMonoidHom
  continuous_act _ := (PiLp.continuous_toLp 2 _).comp
    (continuous_subtype_val.matrix_mulVec continuous_const)

/-- `O(n)` is transitive on the unit sphere of `ℝⁿ`. -/
theorem exists_tautological_act_eq {n : ℕ} (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (w : EuclideanSpace ℝ (Fin n)) (hw : ‖w‖ = 1) : ∃ g, (tautological n).act g v = w :=
  exists_orthogonal_apply_eq ((mem_sphere_zero_iff_norm.1 v.2).trans hw.symm)

/-- A class of a point of the bundle is not the base point of `O(V, W)/K`. -/
theorem mk_some_ne_base {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] {K : Type} [Group K]
    (ρ : K →* (V ≃ₗᵢ[ℝ] V)) (p : OrthogonalComplementBundle V W) :
    (Quot.mk _ (OnePoint.some p) : SemifreeLevel W ρ) ≠ SemifreeLevel.base W ρ := by
  intro h
  have hl : ∀ x y : OrthogonalEmbeddingSpace V W, orbitRel W ρ x y → (x = ∞) = (y = ∞) := by
    rintro x _ ⟨g, rfl⟩
    induction x using OnePoint.rec with
    | infty => rfl
    | coe q => exact propext (iff_of_false (OnePoint.coe_ne_infty q) (OnePoint.coe_ne_infty _))
  exact OnePoint.coe_ne_infty p (cast (congrArg (Quot.lift (· = ∞) hl) h).symm rfl)

end ComplementaryLemmas
