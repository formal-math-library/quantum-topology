/-
The classes of the two ends of a three-dimensional bordism which extend over it form a Lagrangian
relation.
-/
import Canon.Lemmas.Bordism.InteriorEnd
import Canon.Lemmas.Bordism.IntersectionFormEnds
import Canon.Lemmas.Bordism.MaslovSum
import Canon.Lemmas.Bordism.SurfaceRealClasses
import Canon.Lemmas.Duality.Oriented.EndHalfDimension

/-!
# Half lives, half dies

For a bordism `W` between closed oriented surfaces the restrictions of the first real cohomology
of `W` to the boundary fill a Lagrangian subspace: they are isotropic by Stokes, and by Poincaré
duality over `ℚ` in the interior of `W` they have at least half the dimension.

## Main results

* `BordismB.finrank_le_two_mul_finrank_range_map_boundary`.
* `BordismB.isLagrangianB_range_map_ends`: the pairs of restrictions to the two ends form a
  Lagrangian subspace for the difference of the two intersection forms.
-/

open scoped Manifold ContDiff
open Topology Set Module AlgebraicTopology

noncomputable section

namespace BordismB

variable {M N : ClosedOrientedManifold 2} (W : BordismB M N)

/-- The rational classes of the two ends which extend over a bordism fill at least half. -/
theorem finrank_le_two_mul_finrank_range_map_boundary_rat :
    finrank ℚ (singularCohomologyB ℚ (M.sum N).carrier ℚ 1) ≤
      2 * finrank ℚ (LinearMap.range (singularCohomologyB.map ℚ ℚ 1
        W.sumEndsMap)) := by
  have hint : ∀ x : W.interiorOpens, (𝓡∂ (2 + 1)).IsInteriorPoint x := fun x =>
    ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2
      ((ModelWithCorners.isInteriorPoint_or_isBoundaryPoint _).resolve_right x.2)
  have : IsManifold (𝓡∂ (2 + 1)) 1 W.interiorOpens := IsManifold.of_le (n := ∞) (by simp)
  have hO' : IsOrientation fun (z : singularChain W.interiorOpens (2 + 1)) x =>
      Manifold.IsLocalCycleAt (W.orientation.restrictOpens W.interiorOpens) z x :=
    Manifold.isOrientation_isLocalCycleAt _ finrank_euclideanSpace_fin (by norm_num) hint
  have hV := (M.sum N).isOrientation_surface
  have hhalf := End.finrank_le_two_mul_finrank_restrictionClasses (k := 1)
    W.isOpenEmbedding_interiorEnd hV hO' two_ne_zero rfl W.isClosed_image_interiorEnd
    W.isCompact_compl_band_interiorEnd
  refine hhalf.trans (Nat.mul_le_mul_left 2 ?_)
  have := (M.sum N).finiteDimensional_rat
  obtain ⟨s, hs⟩ := W.exists_map_interior_comp_boundaryMap (-1)
  have hslice : End.slice W.interiorEnd (-1) = s.comp W.sumEndsMap :=
    ContinuousMap.ext fun v => (hs v).symm
  refine Submodule.finrank_mono ?_
  rintro _ ⟨c, rfl⟩
  refine ⟨singularCohomologyB.map ℚ ℚ 1 s c, ?_⟩
  rw [hslice, singularCohomologyB.map_comp]
  rfl

/-- The real classes of the two ends which extend over a bordism fill at least half. -/
theorem finrank_le_two_mul_finrank_range_map_boundary
    {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ (M.sum N).carrier ℝ 1)}
    (hβ : (M.sum N).IsCupPairing (p := 1) (q := 1) ℝ β) :
    finrank ℝ (singularCohomologyB ℝ (M.sum N).carrier ℝ 1) ≤
      2 * finrank ℝ (LinearMap.range (singularCohomologyB.map ℝ ℝ 1
        W.sumEndsMap)) := by
  rw [hβ.finrank_real_eq_finrank_rat]
  exact W.finrank_le_two_mul_finrank_range_map_boundary_rat.trans
    (Nat.mul_le_mul_left 2 (hβ.finrank_range_map_rat_le W.sumEndsMap))

/-- **Half lives, half dies.**  For a bordism between surfaces the pairs of restrictions of its
first real cohomology to the two ends form a Lagrangian subspace for the intersection form of the
outgoing end minus that of the incoming end. -/
theorem isLagrangianB_range_map_ends
    {βM : LinearMap.BilinForm ℝ (singularCohomologyB ℝ M.carrier ℝ 1)}
    {βN : LinearMap.BilinForm ℝ (singularCohomologyB ℝ N.carrier ℝ 1)}
    (hM : M.IsCupPairing (p := 1) (q := 1) ℝ βM) (hN : N.IsCupPairing (p := 1) (q := 1) ℝ βN) :
    LinearMap.BilinForm.IsLagrangianB
      ((-βM).compl₁₂ (LinearMap.fst ℝ _ _) (LinearMap.fst ℝ _ _) +
        βN.compl₁₂ (LinearMap.snd ℝ _ _) (LinearMap.snd ℝ _ _))
      (LinearMap.range ((singularCohomologyB.map ℝ ℝ 1 W.inEnd).prod
        (singularCohomologyB.map ℝ ℝ 1 W.outEnd))) := by
  have : FiniteDimensional ℝ (singularCohomologyB ℝ M.carrier ℝ 1) :=
    singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) _
  have : FiniteDimensional ℝ (singularCohomologyB ℝ N.carrier ℝ 1) :=
    singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) _
  set B : LinearMap.BilinForm ℝ
      (singularCohomologyB ℝ M.carrier ℝ 1 × singularCohomologyB ℝ N.carrier ℝ 1) :=
    (-βM).compl₁₂ (LinearMap.fst ℝ _ _) (LinearMap.fst ℝ _ _) +
    βN.compl₁₂ (LinearMap.snd ℝ _ _) (LinearMap.snd ℝ _ _) with hB
  set R := LinearMap.range ((singularCohomologyB.map ℝ ℝ 1 W.inEnd).prod
    (singularCohomologyB.map ℝ ℝ 1 W.outEnd)) with hR
  have hnd : B.Nondegenerate := by
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · refine Prod.ext (hM.nondegenerate.1 _ fun a => ?_) (hN.nondegenerate.1 _ fun a => ?_)
      · simpa [hB] using hx (a, 0)
      · simpa [hB] using hx (0, a)
    · refine Prod.ext (hM.nondegenerate.2 _ fun a => ?_) (hN.nondegenerate.2 _ fun a => ?_)
      · simpa [hB] using hy (a, 0)
      · simpa [hB] using hy (0, a)
  have hiso : ∀ x ∈ R, ∀ y ∈ R, B x y = 0 := by
    rintro _ ⟨c, rfl⟩ _ ⟨c', rfl⟩
    simp [hB, intersectionForm_map_outEnd (k := 1) W hM hN c c']
  refine LinearMap.BilinForm.isLagrangian_of_two_mul_finrank hnd hiso (le_antisymm ?_ ?_)
  · have h1 := LinearMap.BilinForm.finrank_orthogonal hnd R
    have h2 : finrank ℝ R ≤ finrank ℝ (B.orthogonal R) :=
      Submodule.finrank_mono fun x hx y hy => hiso y hy x hx
    have h3 := Submodule.finrank_le R
    omega
  · let e : singularCohomologyB ℝ (M.sum N).carrier ℝ 1 ≃ₗ[ℝ]
        singularCohomologyB ℝ M.carrier ℝ 1 × singularCohomologyB ℝ N.carrier ℝ 1 :=
      LinearEquiv.ofBijective _ (bijective_prod_map_sumInl_map_sumInr M N)
    have hrange : R = (LinearMap.range (singularCohomologyB.map ℝ ℝ 1
        W.sumEndsMap)).map e.toLinearMap := by
      rw [hR, ← LinearMap.range_comp]
      congr 1
      refine LinearMap.ext fun c => ?_
      obtain ⟨⟨φ, hφ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      rfl
    rw [hrange, LinearEquiv.finrank_map_eq, ← e.finrank_eq]
    exact W.finrank_le_two_mul_finrank_range_map_boundary (hM.sum hN)

end BordismB
