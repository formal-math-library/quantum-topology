/-
Cap products of chains modulo a subset, and those of the three-torus.
-/
import Canon.Lemmas.AlgebraicTopology.CapLeibniz
import Canon.Lemmas.AlgebraicTopology.RelChainClassMap
import Canon.Lemmas.FurtherTheorems.MasseyInvariant.ThreeTorus
import Canon.Lemmas.SingularCohomology.One
import Canon.Lemmas.SingularHomology.TorusDegree
import Canon.Lemmas.MixedLemmas.Duality.CapDual
import Canon.Lemmas.TopManifold.OrientationTransport
import Canon.Lemmas.TopManifold.RelativeFundamentalClass
import Canon.Manifold3.IntegralFirstCohomology
import Canon.TopManifold.RelativeFundamentalClass

/-!
# Cap products modulo a subset

The class modulo a subset of the cap product of a cocycle of degree one with a three-chain depends
on the two classes alone, and the class of the cocycle on its values on loops.  On the three-torus
the cap product of the winding number of a coordinate with the cube is the torus of the two others.

## Main results

* `ComparisonTheorems.ThurstonNorm.relChainClass_capChain_congr`: dependence on the classes.
* `ComparisonTheorems.ThurstonNorm.exists_isRelativeFundamentalClass_cubeCycle`: the cube represents the
  fundamental class of an orientation of the torus.
* `ComparisonTheorems.ThurstonNorm.relChainClass_coordTorusChain_ne_neg`: the class of a coordinate torus
  is not its own negative.
-/

open AlgebraicTopology Manifold3 Set TopManifold

noncomputable section

namespace ComparisonTheorems.ThurstonNorm

variable {M : Type} [TopologicalSpace M] {x₀ : M}

/-! ### Cap products of chains -/

/-- The cap product of a cocycle with a chain with boundary in `A` has its boundary in `A`. -/
theorem singularChainBoundary_capChain_mem {A : Set M} {α : singularCochain M ℤ 1}
    (hα : singularCoboundary ℤ M ℤ 1 α = 0) {c : singularChain M 3}
    (hc : singularChainBoundary M 3 c ∈ singularChainsIn M A 2) :
    singularChainBoundary M 2 (capChain 2 1 3 α c) ∈ singularChainsIn M A 1 := by
  rw [singularChainBoundary_capChain 1 1 3 rfl α c, hα, capChain_zero_left, smul_zero, add_zero]
  exact MixedLemmas.Duality.capChain_mem α hc

/-- The class of a cap product depends on the classes of the cocycle and of the chain alone. -/
theorem relChainClass_capChain_congr {A : Set M} {α β : singularCocyclesB ℤ M ℤ 1}
    (hαβ : (Submodule.Quotient.mk α : singularCohomologyB ℤ M ℤ 1) = Submodule.Quotient.mk β)
    {c d : singularChain M 3} (hc : singularChainBoundary M 3 c ∈ singularChainsIn M A 2)
    (hd : singularChainBoundary M 3 d ∈ singularChainsIn M A 2)
    (hcd : relChainClass A 3 c = relChainClass A 3 d) :
    relChainClass A 2 (capChain 2 1 3 (α : singularCochain M ℤ 1) c) =
      relChainClass A 2 (capChain 2 1 3 (β : singularCochain M ℤ 1) d) := by
  have hα := mem_singularCocycles_iff.1 α.2
  refine (relChainClass_eq_of_homologousRel (n := 2) (singularChainBoundary_capChain_mem hα hc)
    (z' := capChain 2 1 3 (α : singularCochain M ℤ 1) d) ?_).trans
    (relChainClass_eq_of_homologousRel (n := 2) (singularChainBoundary_capChain_mem hα hd) ?_)
  · obtain ⟨w, u, hu, hw⟩ := homologousRel_of_relChainClass_eq (d := 2) hc hd hcd
    refine ⟨capChain 3 1 4 (α : singularCochain M ℤ 1) w,
      capChain 2 1 3 (α : singularCochain M ℤ 1) u, MixedLemmas.Duality.capChain_mem _ hu, ?_⟩
    rw [← capChain_singularChainBoundary 2 1 4 rfl _ hα w, ← map_sub, ← map_sub]
    exact congrArg _ hw
  · obtain ⟨f, hf⟩ : ∃ f : singularCochain M ℤ 0, singularCoboundary ℤ M ℤ 0 f =
        (α : singularCochain M ℤ 1) - β := (Submodule.Quotient.eq _).1 hαβ
    refine ⟨capChain 3 0 3 f d, -capChain 2 0 2 f (singularChainBoundary M 3 d),
      neg_mem (MixedLemmas.Duality.capChain_mem _ hd), ?_⟩
    rw [singularChainBoundary_capChain 2 0 3 rfl f d, hf, capChain_sub_left]
    module

/-- The class of the negative of a chain. -/
theorem relChainClass_neg {A : Set M} {n : ℕ} {c : singularChain M n}
    (hc : singularChainBoundary M n c ∈ singularChainsIn M A (n - 1)) :
    relChainClass A n (-c) = -relChainClass A n c := by
  have h := relChainClass_zsmul hc (-1)
  rwa [neg_one_zsmul, neg_one_zsmul] at h

/-- The negative of a relative fundamental class is one for the opposite orientation. -/
theorem isRelativeFundamentalClass_neg {n : ℕ} {μ ν : ROrientation ℤ n ↥(manifoldBoundary n M)ᶜ}
    (hν : ∀ x, (ν.toFun x).val = -(μ.toFun x).val)
    {z : relativeHomology ℤ (univ : Set M) (manifoldBoundary n M) (subset_univ _) n}
    (hz : IsRelativeFundamentalClass μ z) : IsRelativeFundamentalClass ν (-z) := by
  intro x
  rw [map_neg, hz x, hν x, map_neg]

/-! ### Cocycles and homomorphisms -/

/-- The cocycle `α` has the values of `φ` on the loops at the base point. -/
def HasLoopValues (α : singularCocyclesB ℤ M ℤ 1) (φ : IntegralFirstCohomology M x₀) : Prop :=
  ∀ γ : Path x₀ x₀, (α : singularCochain M ℤ 1) (SingularSimplex.ofPath γ) =
    (φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))).toAdd

/-- Every class of `H¹(M; ℤ)` comes from a cocycle. -/
theorem exists_hasLoopValues [PathConnectedSpace M] (φ : IntegralFirstCohomology M x₀) :
    ∃ α : singularCocyclesB ℤ M ℤ 1, HasLoopValues α φ := by
  obtain ⟨α, hα⟩ := Submodule.Quotient.mk_surjective _
    ((singularCohomologyOneEquivHom ℤ M ℤ x₀).symm (MonoidHom.toAdditiveLeft φ))
  refine ⟨α, fun γ => ?_⟩
  rw [← singularCohomologyOneEquivHom_mk x₀ α γ, hα, LinearEquiv.apply_symm_apply]
  rfl

/-- Cocycles with the values of one homomorphism are cohomologous. -/
theorem HasLoopValues.mk_eq_mk [PathConnectedSpace M] {φ : IntegralFirstCohomology M x₀}
    {α β : singularCocyclesB ℤ M ℤ 1} (hα : HasLoopValues α φ) (hβ : HasLoopValues β φ) :
    (Submodule.Quotient.mk α : singularCohomologyB ℤ M ℤ 1) = Submodule.Quotient.mk β := by
  refine (singularCohomologyOneEquivHom ℤ M ℤ x₀).injective (AddMonoidHom.ext fun γ => ?_)
  obtain ⟨γ, rfl⟩ := Additive.ofMul.surjective γ
  obtain ⟨p⟩ := γ
  exact (singularCohomologyOneEquivHom_mk x₀ α p).trans
    (((hα p).trans (hβ p).symm).trans (singularCohomologyOneEquivHom_mk x₀ β p).symm)

/-! ### The three-torus -/

section Torus

open Manifold.FlatTorus FurtherTheorems.ThreeTorus
open Manifold (FlatTorus)

/-- The torus has no boundary. -/
theorem boundary_flatTorus : boundary 3 (FlatTorus 3) = ∅ :=
  boundary_eq_empty_of_chartedSpace

/-- The zero chain of the torus lies in the boundary of the torus. -/
theorem mem_singularChainsIn_boundary_flatTorus {n : ℕ} {c : singularChain (FlatTorus 3) n}
    (hc : c = 0) : c ∈ singularChainsIn (FlatTorus 3) (boundary 3 (FlatTorus 3)) n :=
  hc ▸ Submodule.zero_mem _

/-- The cube represents the fundamental class of an orientation of the three-torus. -/
theorem exists_isRelativeFundamentalClass_cubeCycle :
    ∃ μ : ROrientation ℤ 3 ↥(boundary 3 (FlatTorus 3))ᶜ, IsRelativeFundamentalClass (n := 3) μ
      (relChainClass (boundary 3 (FlatTorus 3)) 3 (cubeCycle 3)) := by
  have hb := mem_singularChainsIn_boundary_flatTorus (singularChainBoundary_cubeCycle 2)
  obtain ⟨μ, hμ⟩ := exists_rOrientation_of_span_map_eq_top (R := ℤ)
    (B := boundary 3 (FlatTorus 3)) (boundary_flatTorus ▸ isClosed_empty)
    (relChainClass (boundary 3 (FlatTorus 3)) 3 (cubeCycle 3)) fun x => by
      have h := map_relChainClass (n := 3) (ContinuousMap.id (FlatTorus 3))
        (mapsTo_id_compl_singleton_val x) hb
      rw [show singularChainPush 3 (ContinuousMap.id (FlatTorus 3)) (cubeCycle 3) = cubeCycle 3 from
        Finsupp.mapDomain_id] at h
      rw [h]
      exact (isFundamentalCycle_cubeCycle 2).span_relChainClass x
  exact ⟨μ, fun x => (hμ x).symm⟩

attribute [local instance] isPathConnected_torus

/-- The class of the winding number of the coordinate `i`. -/
def windingHom (i : Fin 3) : IntegralFirstCohomology (FlatTorus 3) 0 :=
  AddMonoidHom.toMultiplicativeRight
    (singularCohomologyOneEquivHom ℤ (FlatTorus 3) ℤ 0 (windingClass i))

/-- The winding cocycle of a coordinate has the values of the class. -/
theorem hasLoopValues_winding (i : Fin 3) : HasLoopValues (winding i) (windingHom i) :=
  fun γ => (singularCohomologyOneEquivHom_mk 0 (winding i) γ).symm

/-- The area cocycle of two coordinates takes the value one on their torus. -/
theorem linearCombination_pairCochain (i : Fin 3) :
    Finsupp.linearCombination ℤ (pairCochain (i + 1) (i + 2)) (coordTorusChain i) = 1 := by
  have h := kronecker_pairCochain_coordTorusClass i i
  erw [singularCohomologyB.kronecker_mk_cycleClass ℝ _ _ (isCycle_coordTorusChain i),
    singularChainEval_singularChainToReal, if_pos rfl] at h
  exact h

/-- The class of a coordinate torus is not its own negative; in particular it is not zero. -/
theorem relChainClass_coordTorusChain_ne_neg (i : Fin 3) :
    relChainClass (boundary 3 (FlatTorus 3)) 2 (coordTorusChain i) ≠
      -relChainClass (boundary 3 (FlatTorus 3)) 2 (coordTorusChain i) := by
  intro h
  have hb := mem_singularChainsIn_boundary_flatTorus (boundary_coordTorusChain i)
  rw [← relChainClass_neg hb] at h
  obtain ⟨w, u, hu, hw⟩ := homologousRel_of_relChainClass_eq (d := 1) hb
    (by rw [map_neg]; exact neg_mem hb) h
  have hu0 : u = 0 := by
    rw [boundary_flatTorus] at hu
    exact eq_zero_of_mem_singularChainsIn_of_disjoint (disjoint_empty ∅) hu hu
  have h2 := congrArg (Finsupp.linearCombination ℤ (pairCochain (i + 1) (i + 2))) hw
  rw [← linearCombination_singularCoboundary_eq (R := ℝ),
    mem_singularCocycles_iff.1 (pairCochain_mem_singularCocycles (i + 1) (i + 2)), hu0, sub_zero,
    map_sub, map_neg, linearCombination_pairCochain] at h2
  norm_num at h2

end Torus

end ComparisonTheorems.ThurstonNorm
