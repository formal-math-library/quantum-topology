import Canon.Geometry.Manifold.VectorBundle.Connection
import Mathlib.Geometry.Manifold.IsManifold.Basic

namespace FlatBundleWidening

open UniversalCover

/-- Over a path-connected space every point `y` lies under a point of `ξ_ρ`: the class of
`(z, 0)`, with `z` the class of a chosen path from `x₀` to `y`. -/
theorem flatBundle_proj_surjective {X : Type*} [TopologicalSpace X] [PathConnectedSpace X]
    {x₀ : X} {n : ℕ}
    (ρ : FundamentalGroup.Concat X x₀ →* Matrix.SpecialLinearGroup (Fin n) ℝ) :
    Function.Surjective (FlatBundle.proj (ρ := ρ)) :=
  fun y => ⟨FlatBundle.mk ρ (⟨y, .mk (PathConnectedSpace.somePath x₀ y)⟩, 0), rfl⟩

/-- The Sierpiński space is path-connected: `t ↦ (0 < t)` is a path from `False` to `True`
(the set where it is `True` is open in `[0, 1]`). -/
theorem sierpinski_pathConnectedSpace : PathConnectedSpace Prop := by
  have γ : Path False True :=
    { toFun := fun t => 0 < (t : ℝ)
      continuous_toFun := continuous_Prop.2 (isOpen_lt continuous_const continuous_subtype_val)
      source' := by simp
      target' := by simp }
  refine ⟨⟨False⟩, fun x y => ?_⟩
  have hF : ∀ p : Prop, Joined False p := by
    intro p
    by_cases hp : p
    · exact ⟨γ.cast rfl (eq_true hp)⟩
    · exact ⟨(Path.refl False).cast rfl (eq_false hp)⟩
  exact (hF x).symm.trans (hF y)

/-- The Sierpiński space is not T1: `{True}` is not closed, since the only neighbourhood of
`False` is the whole space. -/
theorem sierpinski_not_t1Space : ¬ T1Space Prop := by
  intro h
  have hU : IsOpen ({True}ᶜ : Set Prop) := isOpen_compl_singleton
  have hmem : ({True}ᶜ : Set Prop) ∈ nhds False := hU.mem_nhds (by simp)
  rw [nhds_false, Filter.mem_top] at hmem
  have hT : True ∈ ({True}ᶜ : Set Prop) := hmem ▸ Set.mem_univ True
  exact hT (Set.mem_singleton True)

/-- The assumption that is dropped fails at the Sierpiński space: for no model with corners
`I : ModelWithCorners 𝕜 E H` is there a charted space structure on it modelled on `H`, so it is
not a manifold of any dimension, with or without boundary or corners. -/
theorem sierpinski_not_chartedSpace {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners 𝕜 E H) : ¬ Nonempty (ChartedSpace H Prop) := by
  rintro ⟨c⟩
  exact sierpinski_not_t1Space (I.t1Space Prop)

/-- The flat bundle `ξ_ρ` over the Sierpiński space, based at `False`, is defined for every
`ρ : π₁ → SL(n, ℝ)`, and its projection onto the two-point base is onto. -/
theorem sierpinski_flatBundle_proj_surjective {n : ℕ}
    (ρ : FundamentalGroup.Concat Prop False →* Matrix.SpecialLinearGroup (Fin n) ℝ) :
    Function.Surjective (FlatBundle.proj (ρ := ρ)) := by
  have := sierpinski_pathConnectedSpace
  exact flatBundle_proj_surjective ρ

/-- For the trivial representation of rank one over the Sierpiński space, based at `False`, the
points `[z, 0]` and `[z, 1]` of `ξ_1` over `True` differ, `z` the class of the path
`t ↦ (0 < t)`. -/
theorem sierpinski_flatBundle_one_mk_ne :
    FlatBundle.mk (1 : FundamentalGroup.Concat Prop False →* Matrix.SpecialLinearGroup (Fin 1) ℝ)
        (⟨True, .mk
          { toFun := fun t => 0 < (t : ℝ)
            continuous_toFun :=
              continuous_Prop.2 (isOpen_lt continuous_const continuous_subtype_val)
            source' := by simp
            target' := by simp }⟩, 0) ≠
      FlatBundle.mk 1 (⟨True, .mk
          { toFun := fun t => 0 < (t : ℝ)
            continuous_toFun :=
              continuous_Prop.2 (isOpen_lt continuous_const continuous_subtype_val)
            source' := by simp
            target' := by simp }⟩, 1) := by
  intro h
  have key := congrArg (Quot.lift (fun a : UniversalCover Prop False × (Fin 1 → ℝ) => a.2)
    (by rintro _ _ ⟨g, rfl⟩; simp)) h
  have h0 : (0 : Fin 1 → ℝ) 0 = (1 : Fin 1 → ℝ) 0 := congrFun key 0
  simp at h0

/-- The printed case: over `ℝ`, a manifold modelled on itself, based at `0`, the projection of
`ξ_ρ` is onto for every `ρ`. -/
theorem real_flatBundle_proj_surjective {n : ℕ}
    (ρ : FundamentalGroup.Concat ℝ (0 : ℝ) →* Matrix.SpecialLinearGroup (Fin n) ℝ) :
    Nonempty (ChartedSpace ℝ ℝ) ∧ Function.Surjective (FlatBundle.proj (ρ := ρ)) :=
  ⟨⟨inferInstance⟩, flatBundle_proj_surjective ρ⟩

end FlatBundleWidening
