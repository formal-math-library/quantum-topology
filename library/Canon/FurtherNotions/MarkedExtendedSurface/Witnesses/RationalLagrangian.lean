/-
Real spans of rational Lagrangian subspaces of the first cohomology of a surface.
-/
import Canon.Lemmas.Bordism.SurfaceRealClasses
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.CurveGlueing.Existence
import Canon.Lemmas.LinearAlgebra.Lagrangian

/-!
# Rational Lagrangian subspaces

A Lagrangian subspace of the first rational cohomology of a closed oriented surface spans a
Lagrangian subspace of the first real cohomology, which contains no further rational classes.  The
real Lagrangian subspaces which arise in this way are those spanned by rational classes.

## Main results

* `FurtherNotions.RationalLagrangian.isLagrangianB_span`: the span is Lagrangian.
* `FurtherNotions.RationalLagrangian.mem_span_iff`: its rational classes.
* `FurtherNotions.RationalLagrangian.isLagrangianB_comap`: the converse.
-/

open AlgebraicTopology BordismB Module Submodule
open BordismB.ClosedOrientedManifold (IsCupPairing)
open scoped Manifold

noncomputable section

namespace FurtherNotions.RationalLagrangian

variable {S : ClosedOrientedManifold 2}
  {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S.carrier ℝ 1)}
  {γ : LinearMap.BilinForm ℚ (singularCohomologyB ℚ S.carrier ℚ 1)}
  {L : Submodule ℚ (singularCohomologyB ℚ S.carrier ℚ 1)}

/-- The real intersection form extends the rational one. -/
theorem apply_realClassMap (hβ : S.IsCupPairing (p := 1) (q := 1) ℝ β)
    (hγ : S.IsCupPairing (p := 1) (q := 1) ℚ γ) (a b : singularCohomologyB ℚ S.carrier ℚ 1) :
    β (realClassMap S.carrier 1 a) (realClassMap S.carrier 1 b) = (γ a b : ℝ) := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
  obtain ⟨ψ, rfl⟩ := singularCohomologyB.exists_mk_eq b
  obtain ⟨z, hz, hγ⟩ := hγ
  refine (IsCupPairing.apply_mk_mk (k := 1) hβ hz _ _).trans ?_
  rw [hγ]
  exact (congrArg (fun θ => Finsupp.linearCombination ℤ θ z)
    (cochainCup_realCochain φ.1 ψ.1)).trans (linearCombination_comp_addMonoidHom _ _ _)

/-- A form which vanishes on a set of classes vanishes on their span. -/
theorem apply_eq_zero_of_mem_span {T : Set (singularCohomologyB ℝ S.carrier ℝ 1)}
    (h : ∀ x ∈ T, ∀ y ∈ T, β x y = 0) : ∀ x ∈ span ℝ T, ∀ y ∈ span ℝ T, β x y = 0 :=
  fun x hx y hy => by
    have h₁ : span ℝ T ≤ LinearMap.ker (β.flip y) := span_le.2 fun x hx => by
      have h₂ : span ℝ T ≤ LinearMap.ker (β x) := span_le.2 fun y hy => h x hx y hy
      exact h₂ hy
    exact h₁ hx

/-- **The real span of a rational Lagrangian subspace contains no further rational classes.** -/
theorem mem_span_iff (hβ : S.IsCupPairing (p := 1) (q := 1) ℝ β)
    (hγ : S.IsCupPairing (p := 1) (q := 1) ℚ γ) (hL : γ.IsLagrangianB L)
    (a : singularCohomologyB ℚ S.carrier ℚ 1) :
    realClassMap S.carrier 1 a ∈ span ℝ (realClassMap S.carrier 1 '' L) ↔ a ∈ L := by
  refine ⟨fun h => (hL.mem_iff (IsCupPairing.isAlt hγ) a).2 fun b hb => ?_,
    fun h => subset_span ⟨a, h, rfl⟩⟩
  have h₀ := apply_eq_zero_of_mem_span (β := β) (T := realClassMap S.carrier 1 '' L) (by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [apply_realClassMap hβ hγ, hL.1 x hx y hy, Rat.cast_zero]) _ h _ (subset_span ⟨b, hb, rfl⟩)
  rw [apply_realClassMap hβ hγ] at h₀
  exact_mod_cast h₀

/-- The rational intersection form is nondegenerate. -/
theorem nondegenerate (hβ : S.IsCupPairing (p := 1) (q := 1) ℝ β)
    (hγ : S.IsCupPairing (p := 1) (q := 1) ℚ γ) : γ.Nondegenerate := by
  have := S.finiteDimensional_rat
  refine LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot.2
    ((Submodule.eq_bot_iff _).2 fun x hx => ?_)
  by_contra h
  refine (hβ.linearIndependent_realClassMap (v := fun _ : Unit => x)
    (LinearIndependent.of_subsingleton () h)).ne_zero () (hβ.nondegenerate.1 _ fun y => ?_)
  have h₁ : span ℝ (Set.range (realClassMap S.carrier 1)) ≤
      LinearMap.ker (β (realClassMap S.carrier 1 x)) := span_le.2 <| by
    rintro _ ⟨y, rfl⟩
    refine (apply_realClassMap hβ hγ x y).trans ?_
    rw [LinearMap.mem_ker.1 hx, LinearMap.zero_apply, Rat.cast_zero]
  rw [span_range_realClassMap (𝓡 2) 0] at h₁
  exact h₁ mem_top

/-- **The real span of a rational Lagrangian subspace is Lagrangian.** -/
theorem isLagrangianB_span (hβ : S.IsCupPairing (p := 1) (q := 1) ℝ β)
    (hγ : S.IsCupPairing (p := 1) (q := 1) ℚ γ) (hL : γ.IsLagrangianB L) :
    β.IsLagrangianB (span ℝ (realClassMap S.carrier 1 '' L)) := by
  have := S.finiteDimensional_rat
  have : FiniteDimensional ℝ (singularCohomologyB ℝ S.carrier ℝ 1) :=
    singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) _
  refine LinearMap.BilinForm.isLagrangian_of_two_mul_finrank hβ.nondegenerate
    (apply_eq_zero_of_mem_span ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [apply_realClassMap hβ hγ, hL.1 x hx y hy, Rat.cast_zero]
  · let b := Module.finBasis ℚ L
    have hspan : span ℝ (realClassMap S.carrier 1 '' L) =
        span ℝ (Set.range fun i => realClassMap S.carrier 1 (b i)) := by
      refine le_antisymm (span_le.2 ?_) (span_le.2 ?_)
      · rintro _ ⟨x, hx, rfl⟩
        have h := congrArg (fun y : L => realClassMap S.carrier 1 y) (b.sum_repr ⟨x, hx⟩)
        simp only [coe_sum, coe_smul, map_sum, map_smulₛₗ] at h
        exact h ▸ sum_mem fun i _ => smul_mem _ _ (subset_span ⟨i, rfl⟩)
      · rintro _ ⟨i, rfl⟩
        exact subset_span ⟨b i, (b i).2, rfl⟩
    have hb : LinearIndependent ℚ fun i => (b i : singularCohomologyB ℚ S.carrier ℚ 1) :=
      b.linearIndependent.map' L.subtype (ker_subtype L)
    rw [hspan, finrank_span_eq_card (hβ.linearIndependent_realClassMap hb), Fintype.card_fin,
      hL.two_mul_finrank (IsCupPairing.isAlt hγ) (nondegenerate hβ hγ),
      hβ.finrank_real_eq_finrank_rat]

/-- **The rational classes of a real Lagrangian subspace spanned by rational classes** form a
rational Lagrangian subspace, with the same span. -/
theorem isLagrangianB_comap (hβ : S.IsCupPairing (p := 1) (q := 1) ℝ β)
    (hγ : S.IsCupPairing (p := 1) (q := 1) ℚ γ)
    (hL : β.IsLagrangianB (span ℝ (realClassMap S.carrier 1 '' L))) :
    let L' := (span ℝ (realClassMap S.carrier 1 '' L)).comap (realClassMap S.carrier 1)
    γ.IsLagrangianB L' ∧ span ℝ (realClassMap S.carrier 1 '' L') =
      span ℝ (realClassMap S.carrier 1 '' L) := by
  intro L'
  have hle : L ≤ L' := fun x hx => subset_span ⟨x, hx, rfl⟩
  refine ⟨⟨fun a ha b hb => ?_, fun M hM h a ha => ?_⟩, le_antisymm (span_le.2 ?_)
    (span_mono (Set.image_mono hle))⟩
  · have h := hL.1 _ ha _ hb
    rw [apply_realClassMap hβ hγ] at h
    exact_mod_cast h
  · refine hL.2 (span ℝ (realClassMap S.carrier 1 '' M))
      (span_mono (Set.image_mono (hle.trans hM))) (apply_eq_zero_of_mem_span ?_)
      (subset_span ⟨a, ha, rfl⟩)
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [apply_realClassMap hβ hγ, h x hx y hy, Rat.cast_zero]
  · rintro _ ⟨x, hx, rfl⟩
    exact hx

end FurtherNotions.RationalLagrangian
