/-
The structure maps of a coordinate-free orthogonal spectrum.
-/
import Canon.AlgebraicTopology.Spectrum.Orthogonal.CoordinateFree

/-!
# Structure maps of orthogonal spectra

An orthogonal spectrum assigns a based space to every finite-dimensional real inner product
space and lets the Thom spaces `O(A, B)` of isometric embeddings act on them. The structure map
for two inner product spaces `V`, `W` is the part of this action that comes from the embedding of
`W` as the second summand of `V ⊕ W`, with a vector of `V` in the orthogonal complement.

## Main definitions

* `CoordinateFreeOrthogonalSpectrum.structureMap`: `σ_{V,W} : S^V ∧ X(W) → X(V ⊕ W)`.
* `CoordinateFreeOrthogonalSpectrum.oppositeStructureMap`:
  `σ^op_{V,W} : X(V) ∧ S^W → X(V ⊕ W)`.
-/

universe u

noncomputable section

open CategoryTheory MonoidalCategory
open scoped OnePoint

namespace CoordinateFreeOrthogonalSpectrum

variable (V W : LinearIsometryEquivCat.{u})

/-- For `v ∈ V`, the point of the bundle `ξ(W, V ⊕ W)` over the embedding `w ↦ (0, w)` with the
complementary vector `(v, 0)`. -/
def secondSummandPoint (v : V.carrier) :
    OrthogonalComplementBundle W.carrier (V ⊗ W).carrier :=
  ⟨((WithLp.prodContinuousLinearEquiv 2 ℝ V.carrier W.carrier).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ V.carrier W.carrier), WithLp.toLp 2 (v, 0)),
    fun w => by
      change ‖WithLp.toLp 2 ((0 : V.carrier), w)‖ = ‖w‖
      simp,
    fun w => by
      change inner ℝ (WithLp.toLp 2 ((0 : V.carrier), w)) (WithLp.toLp 2 (v, (0 : W.carrier))) = 0
      simp [WithLp.prod_inner_apply]⟩

/-- The based map `i_V : S^V → O(W, V ⊕ W)`, extending `secondSummandPoint` by `∞ ↦ ∞`. -/
def secondSummandMap : OnePoint V.carrier → OrthogonalEmbeddingSpace W.carrier (V ⊗ W).carrier :=
  OnePoint.map (secondSummandPoint V W)

/-- `i_V` is continuous: the complementary vector gives `v` back, so `i_V` is proper. -/
theorem continuous_secondSummandMap : Continuous (secondSummandMap V W) := by
  have hf : Continuous (secondSummandPoint V W) :=
    (continuous_const.prodMk
      ((WithLp.prod_continuous_toLp 2 V.carrier W.carrier).comp
        (continuous_id.prodMk continuous_const))).subtype_mk _
  let r : OrthogonalComplementBundle W.carrier (V ⊗ W).carrier → V.carrier :=
    fun p => (WithLp.ofLp p.1.2).1
  have hr : Continuous r := continuous_fst.comp
    ((WithLp.prod_continuous_ofLp 2 V.carrier W.carrier).comp
      (continuous_snd.comp continuous_subtype_val))
  refine OnePoint.continuous_map hf ?_
  rw [Filter.coclosedCompact_eq_cocompact, Filter.coclosedCompact_eq_cocompact]
  refine Filter.tendsto_iff_comap.2 ?_
  calc Filter.cocompact V.carrier
      = Filter.comap (r ∘ secondSummandPoint V W) (Filter.cocompact V.carrier) := by
        rw [show r ∘ secondSummandPoint V W = id from rfl, Filter.comap_id]
    _ = Filter.comap (secondSummandPoint V W) (Filter.comap r (Filter.cocompact V.carrier)) :=
        Filter.comap_comap.symm
    _ ≤ Filter.comap (secondSummandPoint V W) (Filter.cocompact _) :=
        Filter.comap_mono (Filter.comap_cocompact_le hr)

/-- The point `(τ, 0)` of `O(W ⊕ V, V ⊕ W)`, with `τ (w, v) = (v, w)`. -/
def exchangePoint : OrthogonalEmbeddingSpace (W ⊗ V).carrier (V ⊗ W).carrier :=
  let τ : (W ⊗ V).carrier ≃ₗᵢ[ℝ] (V ⊗ W).carrier :=
    LinearIsometryEquiv.withLpProdComm 2 ℝ W.carrier V.carrier
  OnePoint.some ⟨(τ.toContinuousLinearEquiv.toContinuousLinearMap, 0), τ.norm_map,
    fun _ => inner_zero_right _⟩

variable (X : CoordinateFreeOrthogonalSpectrum.{u})

/-- The **structure map** `σ_{V,W} : S^V ∧ X(W) → X(V ⊕ W)` of an orthogonal spectrum `X`, for
finite-dimensional real inner product spaces `V` and `W`: a vector `v` of `V` and a point `x` of
`X(W)` go to the image of `x` under the action of the point of `O(W, V ⊕ W)` given by the
embedding of `W` as the second summand and the complementary vector `(v, 0)`; `∞` goes to the
base point.

See more: schwede-global-homotopy-theory p.247
See more: schwede-global-homotopy-theory p.247
Convention: a based map out of a smash product is given as the continuous map on the product; it sends both axes to the base point (`structureMap_infty`, `structureMap_base`); the orthogonal spectrum is coordinate-free, and `V ⊕ W` carries the L² inner product. -/
def structureMap : C(OnePoint V.carrier × X.X W, X.X (V ⊗ W)) where
  toFun p := X.act W (V ⊗ W) p.2 (secondSummandMap V W p.1)
  continuous_toFun := (X.continuous_act W (V ⊗ W)).comp
    (continuous_snd.prodMk ((continuous_secondSummandMap V W).comp continuous_fst))

/-- The **opposite structure map** `σ^op_{V,W} : X(V) ∧ S^W → X(V ⊕ W)`: exchange the two
factors, apply `σ_{W,V}` and then the exchange isometry `W ⊕ V ≅ V ⊕ W`, `(w, v) ↦ (v, w)`,
taken as the point `(0, τ)` of `O(W ⊕ V, V ⊕ W)`.

See more: schwede-global-homotopy-theory p.247
See more: schwede-global-homotopy-theory p.247
Convention: a based map out of a smash product is given as the continuous map on the product; it sends both axes to the base point. -/
def oppositeStructureMap : C(X.X V × OnePoint W.carrier, X.X (V ⊗ W)) where
  toFun p := X.act (W ⊗ V) (V ⊗ W) (structureMap W V X (p.2, p.1))
    (exchangePoint V W)
  continuous_toFun := (X.continuous_act (W ⊗ V) (V ⊗ W)).comp
    (((structureMap W V X).continuous.comp (continuous_snd.prodMk continuous_fst)).prodMk
      continuous_const)

/-- The structure map sends `{∞} × X(W)` to the base point. -/
theorem structureMap_infty (x : X.X W) : structureMap V W X (∞, x) = X.base (V ⊗ W) :=
  X.act_infty W (V ⊗ W) x

/-- The structure map sends `S^V × {base}` to the base point. -/
theorem structureMap_base (v : OnePoint V.carrier) :
    structureMap V W X (v, X.base W) = X.base (V ⊗ W) :=
  X.act_base W (V ⊗ W) _

end CoordinateFreeOrthogonalSpectrum

end
