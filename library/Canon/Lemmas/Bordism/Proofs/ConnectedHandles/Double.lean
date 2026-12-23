/-
A bordism as a retract of a closed manifold charted over Euclidean space.
-/
import Canon.Bordism.Bend
import Canon.Bordism.Glue
import Canon.Lemmas.Bordism.BoundarylessEnds
import Canon.Lemmas.Bordism.Boundary
import Canon.Manifold.ModelChangeEuclidean

/-!
# The closed double of a bordism

A bordism `W` between closed manifolds of dimension `m` lies in its double along both ends, a
closed manifold of dimension `m + 1` which we chart over `ℝ^(m + 1)`.  The fold retracts the
double onto `W`, and a smooth function on `W` which is locally constant near the boundary stays
smooth when it is composed with the fold.  Thus the theory of Morse functions on closed manifolds
applies to bordisms, the boundary being replaced by levels of the composed function.

## Main results

* `BordismB.exists_closed_retraction`: the double, its inclusion and its fold.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- The double of a bordism from the empty manifold, charted over `ℝ^(m + 1)`, with its fold. -/
private theorem exists_retraction_of_empty {L : ClosedOrientedManifold m}
    (U : BordismB (ClosedOrientedManifold.empty m) L) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CompactSpace X)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) X) (_ : IsManifold (𝓡 (m + 1)) ∞ X)
      (j : U.carrier → X) (r : X → U.carrier),
      Continuous j ∧ Continuous r ∧ (∀ w, r (j w) = w) ∧
      (∀ w, (𝓡∂ (m + 1)).IsInteriorPoint w →
        IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ j w) ∧
      ∀ χ : U.carrier → ℝ, ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ χ →
        (∀ w, (𝓡∂ (m + 1)).IsBoundaryPoint w → ∀ᶠ v in 𝓝 w, χ v = χ w) →
        ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ (χ ∘ r) := by
  let Φ := Manifold.OverEuclidean.diffeomorph (m + 1) (glue U U.reverse).carrier ∞
  let e : GlueCarrier U U.reverse → Manifold.OverEuclidean (m + 1) (glue U U.reverse).carrier := Φ
  let e' : Manifold.OverEuclidean (m + 1) (glue U U.reverse).carrier → GlueCarrier U U.reverse :=
    Φ.symm
  -- the two copies have the same points, and the seam is the same map into both
  have hseam : ∀ y, id (U.outCollar (Manifold.halfLineMk 0, y)) =
      id (U.reverse.inCollar (Manifold.halfLineMk 0, y)) := fun _ => rfl
  let fold : GlueCarrier U U.reverse → U.carrier :=
    GluedSpace.desc (id : U.carrier → U.carrier) (id : U.reverse.carrier → U.carrier) hseam
  have hfold : Continuous fold := GluedSpace.continuous_desc hseam continuous_id continuous_id
  have hbd : ∀ w : U.carrier, (𝓡∂ (m + 1)).IsInteriorPoint w →
      w ∉ U.outCollar '' {p | p.1.1 0 = 0} := fun w hw hmem =>
    ((𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint w).1 hw <| by
      show w ∈ (𝓡∂ (m + 1)).boundary U.carrier
      rw [U.boundary_eq]
      exact Or.inr hmem
  have hl : ∀ w, (𝓡∂ (m + 1)).IsInteriorPoint w →
      IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ (glueInl U U.reverse) w := fun w hw =>
    isLocalDiffeomorphAt_glueInl U U.reverse w (hbd w hw)
  have hr : ∀ w, (𝓡∂ (m + 1)).IsInteriorPoint w →
      IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ (glueInr U U.reverse) w := fun w hw =>
    isLocalDiffeomorphAt_glueInr U U.reverse w (hbd w hw)
  refine ⟨Manifold.OverEuclidean (m + 1) (glue U U.reverse).carrier, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, e ∘ glueInl U U.reverse, fold ∘ e',
    Φ.continuous.comp (continuous_glueInl U U.reverse), hfold.comp Φ.symm.continuous,
    fun w => ?_, fun w hw => ?_, fun χ hχ hconst => ?_⟩
  · show fold (e' (e (glueInl U U.reverse w))) = w
    rw [show e' (e (glueInl U U.reverse w)) = glueInl U U.reverse w from Φ.symm_apply_apply _]
    exact GluedSpace.desc_inl _ _ hseam w
  · exact (hl w hw).comp _ _ (Φ.isLocalDiffeomorph _)
  suffices h : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ (χ ∘ fold) from h.comp Φ.symm.contMDiff
  intro x
  rcases (𝓡∂ (m + 1)).isInteriorPoint_or_isBoundaryPoint (fold x) with hx | hx
  · -- off the seam the fold is the inverse of an inclusion
    obtain ⟨i, p, hi, hld, hix⟩ : ∃ (i : U.carrier → GlueCarrier U U.reverse) (p : U.carrier)
        (_ : ∀ w, fold (i w) = w)
        (_ : IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ i p), i p = x := by
      rcases GluedSpace.exists_inl_or_inr x with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · have e : fold (glueInl U U.reverse w) = w := GluedSpace.desc_inl _ _ hseam w
        exact ⟨glueInl U U.reverse, w, fun v => GluedSpace.desc_inl _ _ hseam v,
          hl w (e ▸ hx), rfl⟩
      · have e : fold (glueInr U U.reverse w) = w := GluedSpace.desc_inr _ _ hseam w
        exact ⟨glueInr U U.reverse, w, fun v => GluedSpace.desc_inr _ _ hseam v,
          hr w (e ▸ hx), rfl⟩
    subst hix
    refine ((hχ.contMDiffAt (x := hld.localInverse (i p))).comp (i p)
      hld.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [hld.localInverse.open_source.mem_nhds hld.localInverse_mem_source] with v hv
    show χ (fold v) = χ (hld.localInverse v)
    conv_lhs => rw [← hld.localInverse_right_inv hv, hi]
  · exact (contMDiffAt_const (c := χ (fold x))).congr_of_eventuallyEq
      (hfold.continuousAt.eventually (hconst _ hx))

/-- **The closed double.** A bordism is a retract of a closed manifold charted over `ℝ^(m + 1)`:
the inclusion is a local diffeomorphism off the boundary, and composition with the retraction
keeps smoothness of functions which are locally constant at the boundary. -/
theorem exists_closed_retraction (W : BordismB M N) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CompactSpace X)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) X) (_ : IsManifold (𝓡 (m + 1)) ∞ X)
      (j : W.carrier → X) (r : X → W.carrier),
      Continuous j ∧ Continuous r ∧ (∀ w, r (j w) = w) ∧
      (∀ w, (𝓡∂ (m + 1)).IsInteriorPoint w →
        IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ j w) ∧
      ∀ χ : W.carrier → ℝ, ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ χ →
        (∀ w, (𝓡∂ (m + 1)).IsBoundaryPoint w → ∀ᶠ v in 𝓝 w, χ v = χ w) →
        ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ (χ ∘ r) := by
  exact exists_retraction_of_empty W.bendIn

end BordismB
