/-
Piecewise affine levels in punctured space.
-/
import Canon.Bridge.Proofs.StateSum.FourManifold.Uniqueness.Step
import Canon.Lemmas.Manifold.SphereRadialMap

/-!
# Correcting a complex of class `C¹` in space

A finite complex mapped into space with injective differentials on its faces becomes piecewise
affine over a compact set after a homeomorphism of space which rests outside a neighbourhood.
Punctured space is a collar of each level of the supremum norm.

## Main results

* `Canon.IsC1Complex.exists_piecewiseAffine_correction`: the homeomorphism.
* `EquivariantSphere.exists_bicollar_level`: the collar of a level.
-/

noncomputable section

open Set Function Topology Geometry

namespace Canon

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : SimplicialComplex ℝ E} {f : E → F}

omit [FiniteDimensional ℝ F] in
/-- The identity is an atlas of class `C¹` of a vector space. -/
theorem isC1Atlas_refl : IsC1Atlas ({OpenPartialHomeomorph.refl F} : Set _) :=
  ⟨fun φ hφ ψ hψ p _ _ => by
    rw [mem_singleton_iff] at hφ hψ
    subst hφ hψ
    exact ⟨ContinuousLinearMap.id ℝ F, hasStrictFDerivAt_id p, fun _ _ h => h⟩⟩

/-- A complex of class `C¹` in a vector space is piecewise affine over a compact set after a
homeomorphism of the space supported in a given open set. -/
theorem IsC1Complex.exists_piecewiseAffine_correction
    (hf : IsC1Complex {OpenPartialHomeomorph.refl F} K f) {O C : Set F} (hO : IsOpen O)
    (hOf : O ⊆ f '' K.space) (hC : IsCompact C) (hCO : C ⊆ O) :
    ∃ (Γ : F ≃ₜ F) (V : Set F), (∀ p ∉ O, Γ p = p) ∧ IsOpen V ∧ C ⊆ V ∧
      IsPiecewiseAffineOn (Γ ∘ f) (K.space ∩ (Γ ∘ f) ⁻¹' V) := by
  have : T2Space F := inferInstance
  have : LocallyCompactSpace F := inferInstance
  obtain ⟨-, L, -, Γ, su, -, V, -, -, -, hL, -, -, -, -, -, -, hΓ, hV, hCV, -, -, hsu, heq, -⟩ :=
    IsC1Complex.exists_affine_in_chart isC1Atlas_refl hf hf Subset.rfl
      (U := ∅) isOpen_empty
      (by
        rw [IsCompatibleOn, preimage_empty, inter_empty]
        exact ⟨continuousOn_empty _, fun x hx => absurd hx (notMem_empty x)⟩)
      isCompact_empty Subset.rfl (φ := OpenPartialHomeomorph.refl F) rfl hO (subset_univ _)
      hOf hC hCO
  refine ⟨Γ, V, hΓ, hV, hCV,
    (hsu.mono (inter_subset_left.trans hL.space_eq.ge)).congr fun y hy => ?_⟩
  exact heq y (hL.space_eq.ge hy.1) hy.2

end Canon

namespace EquivariantSphere

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The supremum of the coordinates of a point of space. -/
def supNorm (x : E3) : ℝ :=
  ‖WithLp.ofLp x‖

/-- The supremum norm is continuous. -/
theorem continuous_supNorm : Continuous supNorm :=
  continuous_norm.comp (PiLp.continuous_ofLp 2 _)

/-- The supremum norm vanishes only at the origin. -/
theorem supNorm_pos {x : E3} (hx : x ≠ 0) : 0 < supNorm x :=
  norm_pos_iff.2 fun h => hx (by simpa using congrArg (WithLp.toLp 2) h)

/-- The supremum norm is homogeneous. -/
theorem supNorm_smul {a : ℝ} (ha : 0 ≤ a) (x : E3) : supNorm (a • x) = a * supNorm x := by
  rw [supNorm, WithLp.ofLp_smul, norm_smul, Real.norm_of_nonneg ha, supNorm]

/-- A copy of punctured space is a collar of each level of the supremum norm. -/
theorem exists_bicollar_level {W : Type*} [TopologicalSpace W] (ψ : W ≃ₜ {x : E3 // x ≠ 0})
    {r : ℝ} (hr : 0 < r) :
    ∃ c : Metric.sphere (0 : E3) 1 × ℝ ≃ₜ W,
      range (fun u => c (u, 0)) = {w | supNorm (ψ w : E3) = r} := by
  let δ : Metric.sphere (0 : E3) 1 → ℝ := fun u => Real.log r - Real.log (supNorm (u : E3))
  have hN : ∀ u : Metric.sphere (0 : E3) 1, 0 < supNorm (u : E3) := fun u =>
    supNorm_pos (ne_zero_of_mem_unit_sphere u)
  have hδ : Continuous δ := continuous_const.sub
    ((continuous_supNorm.comp continuous_subtype_val).log fun u => (hN u).ne')
  let τ : Metric.sphere (0 : E3) 1 × ℝ ≃ₜ Metric.sphere (0 : E3) 1 × ℝ :=
    { toFun := fun a => (a.1, a.2 + δ a.1)
      invFun := fun a => (a.1, a.2 - δ a.1)
      left_inv := fun a => by simp
      right_inv := fun a => by simp
      continuous_toFun := continuous_fst.prodMk (continuous_snd.add (hδ.comp continuous_fst))
      continuous_invFun := continuous_fst.prodMk (continuous_snd.sub (hδ.comp continuous_fst)) }
  let c := (τ.trans (Manifold.SphereRadial.polarHomeomorph (E := E3))).trans ψ.symm
  have hc : ∀ a : Metric.sphere (0 : E3) 1 × ℝ,
      supNorm (ψ (c a) : E3) = r * Real.exp a.2 := fun a => by
    show supNorm ((ψ (ψ.symm (Manifold.SphereRadial.polarHomeomorph (τ a))) : {x : E3 // x ≠ 0})
      : E3) = _
    rw [ψ.apply_symm_apply]
    show supNorm (Real.exp (a.2 + δ a.1) • (a.1 : E3)) = _
    rw [supNorm_smul (Real.exp_pos _).le, Real.exp_add, Real.exp_sub, Real.exp_log hr,
      Real.exp_log (hN a.1)]
    field_simp [(hN a.1).ne']
  refine ⟨c, Subset.antisymm ?_ fun w hw => ?_⟩
  · rintro _ ⟨u, rfl⟩
    simp [hc]
  · obtain ⟨⟨u, t⟩, rfl⟩ := c.surjective w
    have ht : Real.exp t = 1 := by
      have h := hw
      rw [mem_ofPred_eq, hc] at h
      exact mul_left_cancel₀ hr.ne' (by rw [h, mul_one])
    exact ⟨u, by rw [Real.exp_eq_one_iff] at ht; subst ht; rfl⟩

end EquivariantSphere
