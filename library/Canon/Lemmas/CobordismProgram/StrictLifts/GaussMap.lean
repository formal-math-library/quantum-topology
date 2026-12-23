import Canon.Lemmas.CobordismProgram.LongManifold.Projection
import Canon.Lemmas.CobordismProgram.StrictLifts.Basic
import Canon.Lemmas.FurtherTheorems.TangentialFibration.PlaneFamilies

/-!
# The Gauss map of a smooth family of submanifolds

A point of a smooth family of `d`-dimensional submanifolds of `ℝ^r × ℝ^k` goes to its vertical
tangent space, a plane of `ℝ^∞`.  This is a continuous map to `BO(d)`, and a bundle map from the
vertical tangent bundle to `θ*γ_d` consists of linear isomorphisms of these planes, which depend
continuously on the point.

## Main definitions

* `CobordismProgram.IsFamily.gaussMap`: the Gauss map of a smooth family.
-/

open Bundle HigherBord FurtherTheorems.TangentialFibration Module TopCat

noncomputable section

namespace CobordismProgram

variable {r k l d : ℕ} {Ω : Set ((Fin k → ℝ) × ExtSimplex l)} {M : Set (Total r k l)}

namespace StrictLifts

/-- The vectors of `ℝ^r × ℝ^k` as vectors of `ℝ^∞`. -/
def placeFinite (r k : ℕ) : ((Fin r → ℝ) × (Fin k → ℝ)) →ₗ[ℝ] ℕ →₀ ℝ where
  toFun v := Finsupp.onFinset (Finset.range (r + k)) (place (extendZero r v.1, v.2)) fun n hn ↦ by
    by_contra h
    have h₁ : ¬ n < k := by simp at h; omega
    have h₂ : ¬ n - k < r := by simp at h; omega
    simp [place, extendZero, h₁, h₂] at hn
  map_add' v w := Finsupp.ext fun n ↦ by
    simp only [Finsupp.onFinset_apply, Finsupp.add_apply, place, extendZero]
    split_ifs <;> simp
  map_smul' c v := Finsupp.ext fun n ↦ by
    simp only [Finsupp.onFinset_apply, Finsupp.smul_apply, place, extendZero]
    split_ifs <;> simp

/-- The sequence of coordinates of a vector of `ℝ^r × ℝ^k`. -/
theorem coe_placeFinite (v : (Fin r → ℝ) × (Fin k → ℝ)) :
    ⇑(placeFinite r k v) = place (extendZero r v.1, v.2) :=
  rfl

/-- Vectors of `ℝ^r × ℝ^k` are determined by their images in `ℝ^∞`. -/
theorem placeFinite_injective (r k : ℕ) : Function.Injective (placeFinite r k) := fun v w h ↦ by
  have h' := place_injective (congrArg DFunLike.coe h)
  exact Prod.ext (extendZero_injective r (congrArg Prod.fst h')) (congrArg Prod.snd h' :)

end StrictLifts

open StrictLifts

attribute [local instance] finiteSequenceTopology

/-- The projections of a vector to the vertical tangent spaces of a smooth family, as vectors of
`ℝ^∞`. -/
def verticalVector (M : Set (Total r k l)) (v : (Fin r → ℝ) × (Fin k → ℝ)) (x : M) : ℕ →₀ ℝ :=
  placeFinite r k (LongManifold.verticalProjection M x.1 v)

/-- The projections of the vectors span the vertical tangent space. -/
theorem span_verticalVector (x : M) : Submodule.span ℝ (Set.range fun v ↦ verticalVector M v x) =
    (verticalSpace M x.1).map (placeFinite r k) := by
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨v, rfl⟩
    exact ⟨_, LongManifold.verticalProjection_mem _ _, rfl⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact Submodule.subset_span
      ⟨v, congrArg (placeFinite r k) (LongManifold.verticalProjection_eq_self hv)⟩

namespace IsFamily

/-- The projections to the vertical tangent spaces are continuous. -/
theorem continuous_verticalVector (hM : IsFamily d Ω M) (v : (Fin r → ℝ) × (Fin k → ℝ)) :
    Continuous (verticalVector M v) :=
  have := IsModuleTopology.topologicalAddGroup ℝ (ℕ →₀ ℝ)
  (LinearMap.continuous_of_finiteDimensional _).comp
    ((ContinuousLinearMap.apply ℝ _ v).continuous.comp
      (LongManifold.continuous_verticalProjection hM.submersion))

/-- The **Gauss map** of a smooth family of `d`-dimensional submanifolds: a point goes to its
vertical tangent space. -/
def gaussMap (hM : IsFamily d Ω M) : C(M, infiniteGrassmannian d) where
  toFun x := ⟨(verticalSpace M x.1).map (placeFinite r k), by
    rw [← (Submodule.equivMapOfInjective _ (placeFinite_injective r k) _).rank_eq,
      ← finrank_eq_rank, LongManifold.finrank_verticalSpace hM.submersion x.2]⟩
  continuous_toFun := continuous_of_span hM.continuous_verticalVector span_verticalVector

variable {X : Type} [TopologicalSpace X] {θ : C(X, infiniteGrassmannian d)}
  {f : verticalBundle M → TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ)}

/-- The isomorphisms of planes of a bundle map to `θ*γ_d`, from the vertical tangent spaces to the
planes of `θ`. -/
theorem exists_equiv (hM : IsFamily d Ω M)
    (hf : IsBundleMap (EuclideanSpace ℝ (Fin d)) M f) :
    ∃ (b : C(M, X)) (L : ∀ x, (hM.gaussMap x).1 ≃ₗ[ℝ] (θ (b x)).1),
      (∀ (x : M) v (hv : v ∈ verticalSpace M x.1), (f ⟨(x.1, v), x.2, hv⟩).proj = b x ∧
        TangentialFibre.vec (f ⟨(x.1, v), x.2, hv⟩).snd =
          L x ⟨placeFinite r k v, Submodule.mem_map_of_mem hv⟩) ∧
      ∀ m n, Continuous fun x ↦ (L x ⟨Theta.projColumn (hM.gaussMap x) m,
        (Theta.projColumn_spec _ m).1⟩ : ℕ →₀ ℝ) n := by
  choose b L hL using hf.2
  have hsec : ∀ v : (Fin r → ℝ) × (Fin k → ℝ), Continuous fun x : M ↦
      f ⟨(x.1, LongManifold.verticalProjection M x.1 v), x.2,
        LongManifold.verticalProjection_mem _ _⟩ := fun v ↦
    hf.1.comp (Continuous.subtype_mk (continuous_subtype_val.prodMk
      ((ContinuousLinearMap.apply ℝ _ v).continuous.comp
        (LongManifold.continuous_verticalProjection hM.submersion))) _)
  have hb : Continuous b := ((continuous_fst.comp (continuous_induced_dom
    (f := TangentialFibre.incl))).comp (hsec 0)).congr fun x ↦
      congrArg TotalSpace.proj (hL x ⟨_, LongManifold.verticalProjection_mem _ _⟩)
  let e (x : M) := Submodule.equivMapOfInjective _ (placeFinite_injective r k) (verticalSpace M x.1)
  let L' (x : M) : (hM.gaussMap x).1 ≃ₗ[ℝ] (θ (b x)).1 := (e x).symm.trans (L x)
  have hL' : ∀ (x : M) v (hv : v ∈ verticalSpace M x.1), TangentialFibre.vec
      (f ⟨(x.1, v), x.2, hv⟩).snd = L' x ⟨placeFinite r k v, Submodule.mem_map_of_mem hv⟩ :=
    fun x v hv ↦ by
      rw [hL x ⟨v, hv⟩]
      exact congrArg (fun w ↦ TangentialFibre.vec (L x w)) ((e x).symm_apply_apply ⟨v, hv⟩).symm
  refine ⟨⟨b, hb⟩, L', fun x v hv ↦ ⟨congrArg TotalSpace.proj (hL x ⟨v, hv⟩), hL' x v hv⟩,
    fun m n ↦ ?_⟩
  · have hn := fun n ↦
      IsModuleTopology.continuous_of_linearMap (Finsupp.lapply n : (ℕ →₀ ℝ) →ₗ[ℝ] ℝ)
    refine continuous_map_of_span (F := hM.gaussMap) (u := verticalVector M)
      (fun v n ↦ (hn n).comp (hM.continuous_verticalVector v)) span_verticalVector
      (fun v x ↦ Submodule.mem_map_of_mem (LongManifold.verticalProjection_mem _ _))
      (fun x ↦ Finsupp.lapply n ∘ₗ (θ (b x)).1.subtype ∘ₗ (L' x).toLinearMap) (fun v ↦ ?_)
      (fun n ↦ (Theta.continuous_projColumn m n).comp hM.gaussMap.continuous)
      fun x ↦ (Theta.projColumn_spec _ m).1
    refine ((continuous_apply n).comp (continuous_snd.comp ((continuous_induced_dom
      (f := TangentialFibre.incl)).comp (hsec v)))).congr fun x ↦ ?_
    exact congrArg (fun w : ℕ →₀ ℝ ↦ w n) (hL' x _ (LongManifold.verticalProjection_mem _ _))

end IsFamily

end CobordismProgram
