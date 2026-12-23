/-
The Lagrangian subgroup of a disjoint union of marked surfaces, in the first homology.
-/
import Canon.AlgebraicTopology.SingularChainComplex.Homology
import Canon.Bordism.MarkedSurfaceUnion
import Canon.Lemmas.AlgebraicTopology.CapPush
import Canon.Lemmas.Bordism.PoincareDual

/-!
# The Lagrangian subgroup of a disjoint union, in homology

The Lagrangian subgroup of a marked surface is a subgroup `L` of the first integral cohomology; its
Poincaré duals form a Lagrangian subgroup of the first integral homology.  The dual of a class of a
disjoint union is the sum of the images of the duals of its restrictions, so the duals of the
subgroup of `Σ₁ ⊔ Σ₂` form the direct sum of the duals of the two subgroups.

## Main results

* `BordismB.ClosedOrientedManifold.IsPoincareDual.sum`: Poincaré duality on a disjoint union.
* `BordismB.MarkedSurface.Morphism.sum_mk_and_duals_eq`: the disjoint union of two morphisms, and
  the Lagrangian subgroup of the disjoint union.
-/

open AlgebraicTopology CategoryTheory
open scoped Manifold

noncomputable section

namespace BordismB.ClosedOrientedManifold

variable {q p : ℕ}

/-- The image of the Poincaré dual of a pulled back class is the class of the cap product with the
image of a fundamental cycle. -/
theorem IsPoincareDual.map_eq_cycleClass {M : ClosedOrientedManifold (q + p)} {Y : Type}
    [TopologicalSpace Y] {f : C(M.carrier, Y)} {α : singularCocyclesB ℤ Y ℤ p}
    {x : (singularHomologyB ℤ q).obj (TopCat.of M.carrier)}
    (hx : M.IsPoincareDual (singularCohomologyB.map ℤ ℤ p f (Submodule.Quotient.mk α)) x)
    {μ : singularChain M.carrier (q + p)} (hμ : Manifold.IsFundamentalCycle M.orientation μ) :
    ((singularHomologyB ℤ q).map (TopCat.ofHom f)).hom x =
      cycleClass ℤ (singularChainComplexB ℤ Y) q ((singularChainLinearEquivFinsupp ℤ Y q).symm
        (capChain q p (q + p) α.1 (singularChainPush (q + p) f μ))) := by
  rw [(isPoincareDual_mk_iff (singularCocycleMap ℤ ℤ p f α) hμ).1 hx, capChain_singularChainPush]
  exact homologyMap_cycleClass_symm f _ (singularChainBoundary_capChain_cocycle _ hμ)

/-- **Poincaré duality on a disjoint union**: the dual of a class is the sum of the images of the
duals of its restrictions. -/
theorem IsPoincareDual.sum {M N : ClosedOrientedManifold (q + p)}
    {a : singularCohomologyB ℤ (M.sum N).carrier ℤ p}
    {x : (singularHomologyB ℤ q).obj (TopCat.of M.carrier)}
    {y : (singularHomologyB ℤ q).obj (TopCat.of N.carrier)}
    (hx : M.IsPoincareDual (singularCohomologyB.map ℤ ℤ p
      (⟨Sum.inl, continuous_inl⟩ : C(M.carrier, (M.sum N).carrier)) a) x)
    (hy : N.IsPoincareDual (singularCohomologyB.map ℤ ℤ p
      (⟨Sum.inr, continuous_inr⟩ : C(N.carrier, (M.sum N).carrier)) a) y) :
    (M.sum N).IsPoincareDual a
      (((singularHomologyB ℤ q).map (TopCat.ofHom
          (⟨Sum.inl, continuous_inl⟩ : C(M.carrier, (M.sum N).carrier)))).hom x +
        ((singularHomologyB ℤ q).map (TopCat.ofHom
          (⟨Sum.inr, continuous_inr⟩ : C(N.carrier, (M.sum N).carrier)))).hom y) := by
  obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨μ⟩ := FundamentalCycle.nonempty M
  obtain ⟨ν⟩ := FundamentalCycle.nonempty N
  have hc {K : ClosedOrientedManifold (q + p)} (f : C(K.carrier, (M.sum N).carrier))
      (κ : FundamentalCycle K) : IsCycle ℤ (singularChainComplexB ℤ (M.sum N).carrier) q
        ((singularChainLinearEquivFinsupp ℤ (M.sum N).carrier q).symm
          (capChain q p (q + p) α.1 (singularChainPush (q + p) f κ.chain))) :=
    isCycle_singularChainLinearEquivFinsupp_symm _ <|
      singularChainBoundary_capChain_eq_zero q p (q + p) rfl _ (mem_singularCocycles.1 α.2) _ <| by
        rw [singularChainBoundary_singularChainPush, κ.isFundamentalCycle.boundary_eq_zero,
          map_zero]
  refine (isPoincareDual_mk_iff α (μ.isFundamentalCycle.sum ν.isFundamentalCycle)).2 ?_
  rw [hx.map_eq_cycleClass μ.isFundamentalCycle, hy.map_eq_cycleClass ν.isFundamentalCycle]
  refine (cycleClass_add ℤ q _ _ (hc _ μ) (hc _ ν)).symm.trans (congrArg _ ?_)
  rw [← map_add, ← map_add]
  rfl

end BordismB.ClosedOrientedManifold

namespace BordismB.MarkedSurface.Morphism

open ClosedOrientedManifold

/-- **The disjoint union of morphisms of marked surfaces**: `(f₁, s₁) ⊔ (f₂, s₂)` is the class of
the disjoint union of two diffeomorphisms with the integer `s₁ + s₂`.  It goes between the disjoint
unions of the surfaces, on which the Lagrangian subgroup of the first homology, given by the
Poincaré duals of its classes, is the direct sum of the two. -/
theorem sum_mk_and_duals_eq {S₁ S₂ S₁' S₂' : MarkedSurface} (φ₁ : MarkedDiffeo S₁ S₁')
    (φ₂ : MarkedDiffeo S₂ S₂') (s₁ s₂ : ℤ) :
    (∃ φ : MarkedDiffeo (S₁.union S₂) (S₁'.union S₂'), ⇑φ.1 = Sum.map φ₁.1 φ₂.1 ∧
      Morphism.sum ⟨Quot.mk _ φ₁, s₁⟩ ⟨Quot.mk _ φ₂, s₂⟩ = ⟨Quot.mk _ φ, s₁ + s₂⟩) ∧
    {z | ∃ a ∈ (S₁.union S₂).lagrangian, @IsPoincareDual 1 1 (S₁.union S₂).surface a z} =
      {z | ∃ a ∈ S₁.lagrangian, ∃ b ∈ S₂.lagrangian, ∃ x y, @IsPoincareDual 1 1 S₁.surface a x ∧
        @IsPoincareDual 1 1 S₂.surface b y ∧
        z = ((singularHomologyB ℤ 1).map (TopCat.ofHom (⟨Sum.inl, continuous_inl⟩ :
            C(S₁.surface.carrier, (S₁.union S₂).surface.carrier)))).hom x +
          ((singularHomologyB ℤ 1).map (TopCat.ofHom (⟨Sum.inr, continuous_inr⟩ :
            C(S₂.surface.carrier, (S₁.union S₂).surface.carrier)))).hom y} := by
  refine ⟨⟨φ₁.sum φ₂, rfl, rfl⟩, Set.ext fun z => ⟨?_, ?_⟩⟩
  · rintro ⟨a, ⟨h₁, h₂⟩, hz⟩
    obtain ⟨x, hx⟩ := exists_isPoincareDual (q := 1) (p := 1) S₁.surface _
    obtain ⟨y, hy⟩ := exists_isPoincareDual (q := 1) (p := 1) S₂.surface _
    exact ⟨_, h₁, _, h₂, x, y, hx, hy, hz.eq (hx.sum hy)⟩
  · rintro ⟨a, ha, b, hb, x, y, hx, hy, rfl⟩
    obtain ⟨c, rfl, rfl⟩ := singularCohomologyB.exists_map_inl_eq_and_map_inr_eq ℤ ℤ 1 a b
    exact ⟨c, ⟨ha, hb⟩, hx.sum hy⟩

end BordismB.MarkedSurface.Morphism
