/-
Maps to the infinite Grassmannian that are locally spanned by continuous frames.
-/
import Canon.Lemmas.CobordismProgram.Theta.InfiniteGrassmannian
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# Continuous frames give continuous maps to `BO(d)`

A map to the infinite Grassmannian is continuous as soon as it is locally the span of `d` linearly
independent vectors of a fixed `ℝ^q` that vary continuously.

## Main results

* `Checks.TangentialTypes.continuous_of_frames`
-/

open Set Topology Filter InnerProductSpace TopCat CobordismProgram.Theta

noncomputable section

namespace Checks.TangentialTypes

variable {d : ℕ} {Z : Type*} [TopologicalSpace Z]

/-- The orthogonalisation of a continuous family of independent vectors is continuous. -/
theorem continuous_gramSchmidt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : Z → Fin d → E} (hF : ∀ i, Continuous fun z => F z i)
    (hli : ∀ z, LinearIndependent ℝ (F z)) (i : Fin d) :
    Continuous fun z => gramSchmidt ℝ (F z) i := by
  induction i using WellFoundedLT.induction with
  | _ i ih =>
    have e : (fun z => gramSchmidt ℝ (F z) i) = fun z => F z i - ∑ j ∈ Finset.Iio i,
        (inner ℝ (gramSchmidt ℝ (F z) j) (F z i) / ‖gramSchmidt ℝ (F z) j‖ ^ 2) •
          gramSchmidt ℝ (F z) j := by
      funext z
      rw [gramSchmidt_def]
      simp only [Submodule.starProjection_singleton, RCLike.ofReal_real_eq_id, id]
    rw [e]
    refine (hF i).sub (continuous_finsetSum _ fun j hj => ?_)
    have hj' := ih j (Finset.mem_Iio.1 hj)
    exact ((hj'.inner (hF i)).div (hj'.norm.pow 2) fun z =>
      pow_ne_zero 2 (norm_ne_zero_iff.2 (gramSchmidt_ne_zero j (hli z)))).smul hj'

/-- The span of a continuous family of independent vectors is continuous. -/
theorem continuous_frameSpan {q : ℕ} {F : Z → Fin d → EuclideanSpace ℝ (Fin q)}
    (hF : ∀ i, Continuous fun z => F z i) (hli : ∀ z, LinearIndependent ℝ (F z)) :
    Continuous fun z => frameSpan (F z) (hli z) := by
  have hc : Continuous fun z => (⟨gramSchmidtNormed ℝ (F z),
      gramSchmidtNormed_orthonormal (hli z)⟩ :
        {v : Fin d → EuclideanSpace ℝ (Fin q) // Orthonormal ℝ v}) := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    have hi := continuous_gramSchmidt hF hli i
    exact (hi.norm.inv₀ fun z => norm_ne_zero_iff.2 (gramSchmidt_ne_zero i (hli z))).smul hi
  refine ((continuous_plane q).comp hc).congr fun z => Subtype.ext ?_
  change Submodule.span ℝ (range (finiteCoordinates q ∘ gramSchmidtNormed ℝ (F z))) =
    Submodule.span ℝ (range (finiteCoordinates q ∘ F z))
  rw [range_comp, range_comp, ← Submodule.map_span, ← Submodule.map_span,
    span_gramSchmidtNormed_range, span_gramSchmidt]

/-- **Continuous frames.** A map to `BO(d)` is continuous when near each point its planes are
spanned by independent vectors of one `ℝ^q` that vary continuously. -/
theorem continuous_of_frames {θ : Z → infiniteGrassmannian d}
    (h : ∀ z₀, ∃ (q : ℕ) (U : Set Z) (F : Z → Fin d → ℕ →₀ ℝ), IsOpen U ∧ z₀ ∈ U ∧
      (∀ i n, ContinuousOn (fun z => F z i n) U) ∧ (∀ z ∈ U, ∀ i n, q ≤ n → F z i n = 0) ∧
      (∀ z ∈ U, LinearIndependent ℝ (F z)) ∧
      ∀ z ∈ U, (θ z).1 = Submodule.span ℝ (range (F z))) : Continuous θ := by
  refine continuous_iff_continuousAt.2 fun z₀ => ?_
  obtain ⟨q, U, F, hU, hz₀, hF, hq, hli, hθ⟩ := h z₀
  let G : U → Fin d → EuclideanSpace ℝ (Fin q) := fun z i => WithLp.toLp 2 fun m => F z i m
  have hG : ∀ (z : U) i, finiteCoordinates q (G z i) = F z i := fun z i => by
    refine Finsupp.ext fun n => ?_
    rw [finiteCoordinates_apply]
    split_ifs with hn
    · rfl
    · exact (hq z z.2 i n (not_lt.1 hn)).symm
  have hGli : ∀ z, LinearIndependent ℝ (G z) := fun z =>
    LinearIndependent.of_comp (finiteCoordinates q) (by
      rw [show finiteCoordinates q ∘ G z = F z from funext (hG z)]
      exact hli z z.2)
  have hGc : ∀ i, Continuous fun z => G z i := fun i =>
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun m =>
      continuousOn_iff_continuous_domRestrict.1 (hF i m))
  have key : Continuous (U.domRestrict θ) := by
    refine (continuous_frameSpan hGc hGli).congr fun z => Subtype.ext ?_
    change Submodule.span ℝ (range fun i => finiteCoordinates q (G z i)) = (θ z).1
    rw [hθ z z.2]
    exact congrArg (fun f => Submodule.span ℝ (range f)) (funext (hG z))
  exact (continuousOn_iff_continuous_domRestrict.2 key).continuousAt (hU.mem_nhds hz₀)

end Checks.TangentialTypes
