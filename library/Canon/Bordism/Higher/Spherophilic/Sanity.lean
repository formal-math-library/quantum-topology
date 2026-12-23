import Canon.Bordism.Higher.Spherophilic
import Canon.Lemmas.Bordism.Higher.TautologicalBundle
import Canon.Lemmas.Bordism.Higher.UnitSphereTangent
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.FiberBundle.Constructions
import Mathlib.Topology.VectorBundle.Constructions

/-!
# Tests of spherophilic tangential structures

* The tautological planes over the Grassmannian of planes of `ℝ³`, an approximation of the
  structure that asks nothing, are spherophilic: the Gauss map is a structure on the sphere.
* `X` may have many components: any number of copies of these planes are spherophilic.
* 2-framings, the trivial plane bundle over a point, are not: the hairy ball theorem.
* Each component counts: the tautological planes with a framed component added are not
  spherophilic, though the sphere has a structure.
* For path-connected `X` the condition is that the sphere has a structure; empty `X` qualifies;
  a nonempty `X` qualifies only if the rank is two.
-/

namespace HigherBord

namespace SpherophilicSanity

open Bundle Metric Module
open scoped Bundle

/-- The plane orthogonal to a point of the sphere. -/
noncomputable def gaussPlane (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    RealGrassmannian 2 (EuclideanSpace ℝ (Fin 3)) :=
  RealGrassmannian.ofSubmodule (ℝ ∙ (v : EuclideanSpace ℝ (Fin 3)))ᗮ
    (have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
    Submodule.finrank_orthogonal_span_singleton (ne_zero_of_mem_unit_sphere v))

/-- The Gauss map of the sphere is continuous. -/
theorem continuous_gaussPlane : Continuous gaussPlane := by
  have e : ∀ v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (gaussPlane v).1 = ContinuousLinearMap.id ℝ _ -
        (innerSL ℝ (v : EuclideanSpace ℝ (Fin 3))).smulRight (v : EuclideanSpace ℝ (Fin 3)) :=
    fun v => ContinuousLinearMap.ext fun u => by
      show (ℝ ∙ (v : EuclideanSpace ℝ (Fin 3)))ᗮ.starProjection u = _
      rw [Submodule.starProjection_orthogonal_val,
        Submodule.starProjection_unit_singleton ℝ (mem_sphere_zero_iff_norm.1 v.2)]
      simp
  have e' := funext e
  refine continuous_induced_rng.2 ?_
  show Continuous fun v => (gaussPlane v).1
  rw [e']
  exact continuous_const.sub (((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3))).continuous₂).comp
      (((innerSL ℝ).continuous.comp continuous_subtype_val).prodMk continuous_subtype_val))

/-- Every plane is the plane orthogonal to some point of the sphere. -/
theorem surjective_gaussPlane : Function.Surjective gaussPlane := by
  intro P
  obtain ⟨u, hu, hu0⟩ : ∃ u ∈ P.toSubmoduleᗮ, u ≠ 0 := by
    refine Submodule.exists_mem_ne_zero_of_ne_bot fun h => ?_
    have h2 := P.toSubmodule.finrank_add_finrank_orthogonal
    rw [h, finrank_bot, show finrank ℝ P.toSubmodule = 2 from P.2.2] at h2
    simp at h2
  refine ⟨⟨‖u‖⁻¹ • u, by simp [norm_smul, hu0]⟩,
    (RealGrassmannian.eq_of_toSubmodule_le ?_).symm⟩
  show P.toSubmodule ≤ RealGrassmannian.toSubmodule (gaussPlane _)
  rw [gaussPlane, RealGrassmannian.toSubmodule_ofSubmodule]
  intro w hw
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_smul_left,
    real_inner_comm, hu w hw, mul_zero]

/-- The tangent plane at a point of the sphere is its plane in the Grassmannian. -/
noncomputable def gaussTriv (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    tangentSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (v : EuclideanSpace ℝ (Fin 3)) ≃ₗ[ℝ]
      RealGrassmannian.Tautological 2 (EuclideanSpace ℝ (Fin 3)) (gaussPlane v) :=
  LinearEquiv.ofEq _ _ (by
    rw [gaussPlane, RealGrassmannian.toSubmodule_ofSubmodule]
    ext u
    rw [mem_tangentSpace_unitSphere v.2, Submodule.mem_orthogonal_singleton_iff_inner_right])

/-- The tautological planes over the Grassmannian of planes of `ℝ³` are spherophilic. -/
theorem isSpherophilic_tautological :
    IsSpherophilic (EuclideanSpace ℝ (Fin 2))
      (RealGrassmannian.Tautological 2 (EuclideanSpace ℝ (Fin 3))) := by
  intro P
  refine ⟨gaussPlane, gaussTriv, continuous_gaussPlane, fun v => ?_, ?_⟩
  · have hS : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere (by
        rw [← finrank_eq_rank]
        simp) 0 zero_le_one)
    obtain ⟨w, rfl⟩ := surjective_gaussPlane P
    exact ⟨(PathConnectedSpace.somePath w v).map continuous_gaussPlane⟩
  · rw [RealGrassmannian.Tautological.continuous_iff]
    exact (continuous_gaussPlane.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)

/-- 2-framings are not spherophilic. -/
theorem not_isSpherophilic_framing :
    ¬ IsSpherophilic (EuclideanSpace ℝ (Fin 2))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) := by
  intro h
  obtain ⟨f, triv, -, -, hc⟩ := h PUnit.unit
  refine not_forall_tangent_form_ne_zero
    (fun v => (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap ∘ₗ
      (triv v).toLinearMap) ?_ fun v => ?_
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
      (continuous_snd.comp
        ((Bundle.Trivial.homeomorphProd PUnit (EuclideanSpace ℝ (Fin 2))).continuous.comp hc))
  · obtain ⟨u, hu⟩ := (triv v).surjective (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    exact ⟨u, by simp [hu]⟩

/-- The fibres of a pullback are groups. -/
local instance pullbackGroup {X Y : Type} {E : X → Type} [∀ x, AddCommGroup (E x)] (g : Y → X)
    (y : Y) : AddCommGroup (Bundle.Pullback g E y) :=
  inferInstanceAs (AddCommGroup (E (g y)))

/-- `X` may have many components: with one copy of the planes of `ℝ³` for each point of a space
`D`, the tautological planes are spherophilic. -/
theorem isSpherophilic_copies (D : Type) [TopologicalSpace D] :
    IsSpherophilic (EuclideanSpace ℝ (Fin 2))
      (Bundle.Pullback
        (ContinuousMap.fst : C(RealGrassmannian 2 (EuclideanSpace ℝ (Fin 3)) × D, _))
        (RealGrassmannian.Tautological 2 (EuclideanSpace ℝ (Fin 3)))) := fun x => by
  obtain ⟨f, triv, hf, hj, hc⟩ := isSpherophilic_tautological x.1
  refine ⟨fun v => (f v, x.2), triv, hf.prodMk continuous_const, fun v =>
    (hj v).map (continuous_id.prodMk continuous_const), ?_⟩
  rw [(inducing_pullbackTotalSpaceEmbedding _ _ _).continuous_iff]
  exact ((hf.prodMk continuous_const).comp (continuous_fst.comp continuous_subtype_val)).prodMk hc

/-- The planes of `ℝ³` and one more component over which the bundle is one fixed plane. -/
noncomputable def withFramed (P₀ : RealGrassmannian 2 (EuclideanSpace ℝ (Fin 3))) :
    C(RealGrassmannian 2 (EuclideanSpace ℝ (Fin 3)) ⊕ PUnit,
      RealGrassmannian 2 (EuclideanSpace ℝ (Fin 3))) :=
  ⟨Sum.elim id fun _ => P₀, continuous_id.sumElim continuous_const⟩

/-- A structure on the sphere in one component does not suffice: with a framed component added,
the tautological planes are not spherophilic. -/
theorem not_isSpherophilic_withFramed (P₀ : RealGrassmannian 2 (EuclideanSpace ℝ (Fin 3))) :
    ¬ IsSpherophilic (EuclideanSpace ℝ (Fin 2))
      (Bundle.Pullback (withFramed P₀)
        (RealGrassmannian.Tautological 2 (EuclideanSpace ℝ (Fin 3)))) := by
  intro h
  obtain ⟨f, triv, hf, hj, hc⟩ := h (Sum.inr PUnit.unit)
  have hr : ∀ v, f v = Sum.inr PUnit.unit := fun v => by
    obtain ⟨γ⟩ := hj v
    have hsub := (isClopen_range_inr (X := RealGrassmannian 2 (EuclideanSpace ℝ (Fin 3)))
      (Y := PUnit)).preimage γ.continuous
    rcases isClopen_iff.1 hsub with he | he
    · have h0 : (0 : unitInterval) ∈ (γ : unitInterval → _) ⁻¹' Set.range Sum.inr :=
        ⟨PUnit.unit, γ.source.symm⟩
      rw [he] at h0
      exact h0.elim
    · obtain ⟨y, hy⟩ : (1 : unitInterval) ∈ (γ : unitInterval → _) ⁻¹' Set.range Sum.inr := by
        rw [he]; trivial
      rw [γ.target] at hy
      exact hy.symm
  have hval := (RealGrassmannian.Tautological.continuous_val (EuclideanSpace ℝ (Fin 2))).comp
    ((Pullback.continuous_lift (EuclideanSpace ℝ (Fin 2))
      (RealGrassmannian.Tautological 2 (EuclideanSpace ℝ (Fin 3))) (withFramed P₀)).comp hc)
  obtain ⟨b, hb, hb0⟩ : ∃ b ∈ P₀.toSubmodule, b ≠ 0 := by
    refine Submodule.exists_mem_ne_zero_of_ne_bot fun h0 => ?_
    have := P₀.2.2
    rw [show P₀.1.range = P₀.toSubmodule from rfl, h0, finrank_bot] at this
    omega
  refine not_forall_tangent_form_ne_zero
    (fun v => (innerₗ (EuclideanSpace ℝ (Fin 3)) b) ∘ₗ
      ((withFramed P₀ (f v)).toSubmodule.subtype ∘ₗ (triv v).toLinearMap)) ?_ fun v => ?_
  · exact (innerSL ℝ b).continuous.comp hval
  · have hv : withFramed P₀ (f v) = P₀ := by rw [hr v]; rfl
    obtain ⟨u, hu⟩ := (triv v).surjective
      (RealGrassmannian.Tautological.mk (withFramed P₀ (f v)) b
        (by rw [hv]; exact hb))
    refine ⟨u, ?_⟩
    show inner ℝ b (RealGrassmannian.Tautological.val (triv v u)) ≠ 0
    rw [hu, RealGrassmannian.Tautological.val_mk]
    exact inner_self_ne_zero.2 hb0

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- For path-connected `X` it is enough that the sphere has a structure. -/
theorem isSpherophilic_iff_of_pathConnected [PathConnectedSpace X] :
    IsSpherophilic F E ↔
      ∃ (f : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → X)
        (triv : ∀ v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          tangentSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (v : EuclideanSpace ℝ (Fin 3))
            ≃ₗ[ℝ] E (f v)),
        Continuous f ∧
          Continuous fun q : {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
              EuclideanSpace ℝ (Fin 3) // p.2 ∈ tangentSpace
                (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (p.1 : EuclideanSpace ℝ (Fin 3))} =>
            TotalSpace.mk' F (f q.1.1) (triv q.1.1 ⟨q.1.2, q.2⟩) :=
  ⟨fun h => let ⟨f, triv, hf, _, hc⟩ := h (Classical.arbitrary X); ⟨f, triv, hf, hc⟩,
    fun ⟨f, triv, hf, hc⟩ x =>
      ⟨f, triv, hf, fun v => PathConnectedSpace.joined x (f v), hc⟩⟩

/-- An empty space has no component, so it is spherophilic. -/
theorem isSpherophilic_of_isEmpty [IsEmpty X] : IsSpherophilic F E := isEmptyElim

/-- Off rank two only the empty space is spherophilic. -/
theorem not_isSpherophilic_of_finrank_ne [Nonempty X] (hF : finrank ℝ F ≠ 2) :
    ¬ IsSpherophilic F E := by
  intro h
  obtain ⟨f, triv, -⟩ := h (Classical.arbitrary X)
  obtain ⟨v⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  let e := (triv v).trans
    ((trivializationAt F E (f v)).linearEquivAt ℝ (f v) (mem_baseSet_trivializationAt F E (f v)))
  refine hF (e.finrank_eq.symm.trans ?_)
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  rw [show tangentSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (v : EuclideanSpace ℝ (Fin 3)) =
    (ℝ ∙ (v : EuclideanSpace ℝ (Fin 3)))ᗮ from Submodule.ext fun u => by
      rw [mem_tangentSpace_unitSphere v.2, Submodule.mem_orthogonal_singleton_iff_inner_right]]
  exact Submodule.finrank_orthogonal_span_singleton (ne_zero_of_mem_unit_sphere v)

end SpherophilicSanity

end HigherBord
