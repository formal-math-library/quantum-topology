/-
Spherophilic tangential structures in terms of maps to the infinite Grassmannian.
-/
import Canon.Bordism.Higher.Spherophilic
import Canon.Lemmas.Bordism.Higher.UnitSphereTangent
import Canon.Lemmas.Checks.TangentialTypes.Classification
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Spherophilic types `ξ : X → BO(2)`

The type of a map `ξ : X → BO(2)` is spherophilic exactly when in every component of `X` there is
a map `f` of the sphere such that `ξ ∘ f` is homotopic to the tangent map of the sphere.

## Main results

* `Checks.TangentialTypes.isSpherophilic_iff`
-/

open Bundle Metric Module Set Topology TopCat CobordismProgram HigherBord

noncomputable section

namespace Checks.TangentialTypes

/-- The sphere of unit vectors of `ℝ³`. -/
abbrev UnitSphere : Set (EuclideanSpace ℝ (Fin 3)) :=
  sphere 0 1

/-- The tangent planes of the sphere have dimension two. -/
theorem finrank_tangentSpace (v : UnitSphere) :
    finrank ℝ (tangentSpace UnitSphere (v : EuclideanSpace ℝ (Fin 3))) = 2 := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  rw [show tangentSpace UnitSphere (v : EuclideanSpace ℝ (Fin 3)) =
    (ℝ ∙ (v : EuclideanSpace ℝ (Fin 3)))ᗮ from Submodule.ext fun u => by
      rw [mem_tangentSpace_unitSphere v.2, Submodule.mem_orthogonal_singleton_iff_inner_right]]
  exact Submodule.finrank_orthogonal_span_singleton (ne_zero_of_mem_unit_sphere v)

/-- The identification of a tangent plane of the sphere with its image in `ℝ^∞`. -/
def tangentEquiv (v : UnitSphere) :
    tangentSpace UnitSphere (v : EuclideanSpace ℝ (Fin 3)) ≃ₗ[ℝ]
      (tangentSpace UnitSphere (v : EuclideanSpace ℝ (Fin 3))).map (finiteCoordinates 3) :=
  Submodule.equivMapOfInjective _ (finiteCoordinates_injective 3) _

/-- The **tangent map of the sphere**: a point goes to the tangent plane, moved to zero, in
`ℝ³ ⊂ ℝ^∞`. -/
def sphereTangent : C(UnitSphere, infiniteGrassmannian 2) where
  toFun v := ⟨(tangentSpace UnitSphere (v : EuclideanSpace ℝ (Fin 3))).map (finiteCoordinates 3), by
    rw [← finrank_eq_rank, ← (tangentEquiv v).finrank_eq, finrank_tangentSpace]⟩
  continuous_toFun := by
    refine continuous_of_frames fun v₀ => ?_
    let b : Basis (Fin 2) ℝ (tangentSpace UnitSphere (v₀ : EuclideanSpace ℝ (Fin 3))) :=
      (finBasis ℝ _).reindex (finCongr (finrank_tangentSpace v₀))
    let F : UnitSphere → Fin 2 → EuclideanSpace ℝ (Fin 3) := fun v i =>
      b i - (inner ℝ (v : EuclideanSpace ℝ (Fin 3)) (b i : EuclideanSpace ℝ (Fin 3)) : ℝ) • v
    have hF : ∀ i, Continuous fun v : UnitSphere => F v i := fun i => by fun_prop
    have hmem : ∀ (v : UnitSphere) i,
        F v i ∈ tangentSpace UnitSphere (v : EuclideanSpace ℝ (Fin 3)) := fun v i => by
      rw [mem_tangentSpace_unitSphere v.2, inner_sub_right, inner_smul_right,
        real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 v.2]
      ring
    have hb : ∀ i, inner ℝ (v₀ : EuclideanSpace ℝ (Fin 3)) (b i : EuclideanSpace ℝ (Fin 3)) = 0 :=
      fun i => (mem_tangentSpace_unitSphere v₀.2).1 (b i).2
    have hli : ∀ v : UnitSphere, inner ℝ (v₀ : EuclideanSpace ℝ (Fin 3))
        (v : EuclideanSpace ℝ (Fin 3)) ≠ 0 → LinearIndependent ℝ (F v) := fun v hv => by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have h1 : ∑ i, c i • (b i : EuclideanSpace ℝ (Fin 3)) =
          (∑ i, c i * inner ℝ (v : EuclideanSpace ℝ (Fin 3)) (b i : EuclideanSpace ℝ (Fin 3))) •
            (v : EuclideanSpace ℝ (Fin 3)) := by
        simp only [F, smul_sub, Finset.sum_sub_distrib, smul_smul] at hc
        rw [Finset.sum_smul]
        exact sub_eq_zero.1 hc
      have h2 := congrArg (inner ℝ (v₀ : EuclideanSpace ℝ (Fin 3))) h1
      rw [inner_sum, inner_smul_right] at h2
      simp only [inner_smul_right, hb, mul_zero, Finset.sum_const_zero] at h2
      rw [(mul_eq_zero.1 h2.symm).resolve_right hv, zero_smul] at h1
      refine Fintype.linearIndependent_iff.1 b.linearIndependent c (Subtype.ext ?_)
      simpa using h1
    refine ⟨3, {v : UnitSphere | inner ℝ (v₀ : EuclideanSpace ℝ (Fin 3))
      (v : EuclideanSpace ℝ (Fin 3)) ≠ 0}, fun v i => finiteCoordinates 3 (F v i), ?_, ?_,
      fun i n => ?_, fun v _ i n hn => ?_, fun v hv => ?_, fun v hv => ?_⟩
    · exact isOpen_ne_fun (by fun_prop) continuous_const
    · change inner ℝ (v₀ : EuclideanSpace ℝ (Fin 3)) (v₀ : EuclideanSpace ℝ (Fin 3)) ≠ 0
      rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 v₀.2]
      norm_num
    · simp only [finiteCoordinates_apply]
      split_ifs with h
      · exact ((PiLp.continuous_apply 2 _ _).comp (hF i)).continuousOn
      · exact continuousOn_const
    · rw [finiteCoordinates_apply, dif_neg (not_lt.2 hn)]
    · exact (hli v hv).map' _ (LinearMap.ker_eq_bot.2 (finiteCoordinates_injective 3))
    · have hs : Submodule.span ℝ (range (F v)) =
          tangentSpace UnitSphere (v : EuclideanSpace ℝ (Fin 3)) :=
        Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (range_subset_iff.2 (hmem v))) (by
          rw [finrank_span_eq_card (hli v hv), finrank_tangentSpace, Fintype.card_fin])
      change Submodule.map _ _ = Submodule.span ℝ (range (finiteCoordinates 3 ∘ F v))
      rw [range_comp, ← Submodule.map_span, hs]

/-- A tangent vector of the sphere, as a vector of the bundle of the tangent map. -/
def toTotalSpace (q : {p : UnitSphere × EuclideanSpace ℝ (Fin 3) //
    p.2 ∈ tangentSpace UnitSphere (p.1 : EuclideanSpace ℝ (Fin 3))}) :
    TotalSpace (EuclideanSpace ℝ (Fin 2)) (ofMap sphereTangent).E :=
  ⟨q.1.1, tangentEquiv q.1.1 ⟨q.1.2, q.2⟩⟩

/-- Tangent vectors depend continuously on their coordinates in `ℝ³`. -/
theorem continuous_toTotalSpace : Continuous toTotalSpace := by
  refine continuous_induced_rng.2 ((continuous_fst.comp continuous_subtype_val).prodMk
    (continuous_pi fun n => ?_))
  change Continuous fun q : {p : UnitSphere × EuclideanSpace ℝ (Fin 3) //
    p.2 ∈ tangentSpace UnitSphere (p.1 : EuclideanSpace ℝ (Fin 3))} =>
      finiteCoordinates 3 q.1.2 n
  simp only [finiteCoordinates_apply]
  split_ifs with h
  · exact (PiLp.continuous_apply 2 _ _).comp (continuous_snd.comp continuous_subtype_val)
  · exact continuous_const

/-- A vector of the bundle of the tangent map, as a tangent vector of the sphere. -/
def ofTotalSpace (p : TotalSpace (EuclideanSpace ℝ (Fin 2)) (ofMap sphereTangent).E) :
    {p : UnitSphere × EuclideanSpace ℝ (Fin 3) //
      p.2 ∈ tangentSpace UnitSphere (p.1 : EuclideanSpace ℝ (Fin 3))} :=
  ⟨(p.proj, (tangentEquiv p.proj).symm p.snd), ((tangentEquiv p.proj).symm p.snd).2⟩

/-- Tangent vectors depend continuously on their coordinates in `ℝ^∞`. -/
theorem continuous_ofTotalSpace : Continuous ofTotalSpace := by
  refine Continuous.subtype_mk ((FiberBundle.continuous_proj _ _).prodMk ?_) _
  have hc : Continuous fun p : TotalSpace (EuclideanSpace ℝ (Fin 2)) (ofMap sphereTangent).E =>
      (WithLp.toLp 2 fun i : Fin 3 => TangentialFibre.vec p.snd i : EuclideanSpace ℝ (Fin 3)) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
      (continuous_apply (i : ℕ)).comp (TangentialFibre.continuous_vec sphereTangent))
  refine hc.congr fun p => PiLp.ext fun i => ?_
  have h := congrArg (fun w => (w.1 : ℕ →₀ ℝ) i) ((tangentEquiv p.proj).apply_symm_apply p.snd)
  change finiteCoordinates 3 ((tangentEquiv p.proj).symm p.snd) i = TangentialFibre.vec p.snd i at h
  rw [finiteCoordinates_apply, dif_pos i.2] at h
  exact h.symm

/-- **Spherophilic types.** The type of `ξ : X → BO(2)` is spherophilic exactly when the sphere has
a structure in every component of `X`: a map `f` to the component such that `ξ ∘ f` is homotopic
to the tangent map of the sphere. -/
theorem isSpherophilic_iff {X : Type} [TopologicalSpace X] (ξ : C(X, infiniteGrassmannian 2)) :
    IsSpherophilic (EuclideanSpace ℝ (Fin 2)) (TangentialFibre ξ) ↔
      ∀ x, ∃ f : C(UnitSphere, X), (∀ v, Joined x (f v)) ∧
        (ξ.comp f).Homotopic sphereTangent := by
  refine forall_congr' fun x => ⟨?_, ?_⟩
  · rintro ⟨f, triv, hf, hj, hc⟩
    refine ⟨⟨f, hf⟩, hj, (homotopic_comp_iff ξ sphereTangent ⟨f, hf⟩).2
      ⟨fun v => (tangentEquiv v).symm.trans (triv v), hc.comp continuous_ofTotalSpace⟩⟩
  · rintro ⟨f, hj, hf⟩
    obtain ⟨h, hh⟩ := (homotopic_comp_iff ξ sphereTangent f).1 hf
    exact ⟨f, fun v => (tangentEquiv v).trans (h v), f.continuous, hj,
      hh.comp continuous_toTotalSpace⟩

end Checks.TangentialTypes
