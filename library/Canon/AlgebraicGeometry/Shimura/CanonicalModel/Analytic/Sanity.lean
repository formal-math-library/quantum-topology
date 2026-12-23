import Canon.AlgebraicGeometry.Analytic.Analytification.Sanity
import Canon.AlgebraicGeometry.Analytic.Analytification
import Canon.AlgebraicGeometry.Shimura.CanonicalModel
import Canon.AlgebraicGeometry.Shimura.Holomorphic
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-!
# The topologies on valued points and on Shimura points
-/

namespace ComplementaryLemmas

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct _root_.ShimuraDatum
open LinearMap.GeneralLinearGroup TopologicalSpace Topology
open LinearMap (GeneralLinearGroup)
open scoped IsDedekindDomain.FiniteAdeleRing
open AlgebraicGeometry.Scheme.ValuedPoints Analytification.Sanity

/-- The complex points of a scheme form a T₁ space in the analytic topology. -/
theorem ValuedPoints.t1Space {X : Scheme.{0}} {s : X ⟶ Spec (.of ℂ)} :
    T1Space (X.ValuedPoints (R := ℂ) s ℂ) := by
  refine t1Space_iff_exists_open.2 fun p q hpq => ?_
  let x : Spec (.of ℂ) := ⟨⊥, Ideal.isPrime_bot⟩
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (x := p.1 x) (U := ⊤) trivial
  have hp : ⊤ ≤ p.1 ⁻¹ᵁ U := fun y _ => by rwa [Subsingleton.elim y x]
  by_cases hq : ⊤ ≤ q.1 ⁻¹ᵁ U
  · obtain ⟨f, hf⟩ : ∃ f : Γ(X, U), eval (K := ℂ) f p hp ≠ eval f q hq := by
      by_contra! H
      have e : p.1.appLE U ⊤ hp = q.1.appLE U ⊤ hq := by
        rw [← cancel_mono (Scheme.ΓSpecIso (.of ℂ)).hom]
        ext f
        exact H f
      have hp' := hU.SpecMap_appLE_fromSpec p.1 (isAffineOpen_top _) hp
      have hq' := hU.SpecMap_appLE_fromSpec q.1 (isAffineOpen_top _) hq
      rw [e, hq'] at hp'
      exact hpq (Subtype.ext ((cancel_epi _).1 hp').symm)
    refine ⟨{r | ∃ h : ⊤ ≤ r.1 ⁻¹ᵁ U, eval (K := ℂ) f r h ∈ ({eval f q hq} : Set ℂ)ᶜ},
      isOpen_generateFrom_of_mem ⟨U, f, _, isOpen_compl_singleton, rfl⟩, ⟨hp, hf⟩, ?_⟩
    rintro ⟨h, hne⟩
    exact hne rfl
  · refine ⟨{r | ∃ h : ⊤ ≤ r.1 ⁻¹ᵁ U, eval (K := ℂ) (0 : Γ(X, U)) r h ∈ Set.univ},
      isOpen_generateFrom_of_mem ⟨U, 0, _, isOpen_univ, rfl⟩, ⟨hp, trivial⟩, ?_⟩
    rintro ⟨h, -⟩
    exact hq h

namespace ShimuraDatum.Model

variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : AlgebraicSubgroup ℚ V} {h : HodgeStructure ℚ V} {E : Subfield ℂ}
 (K : levels G)

attribute [local instance] ShimuraPoints.topology

variable {K}

variable (K)

/-- If `X` is a point, `Sh_K(ℂ)` is discrete. -/
theorem discreteTopology_shimuraPoints [Subsingleton (shimuraDomain G h)] :
    DiscreteTopology (ShimuraPoints G h K.1) := by
  refine discreteTopology_iff_isOpen_singleton.2 fun s => isOpen_coinduced.2 ?_
  refine isOpen_iff_mem_nhds.2 fun ⟨x, a⟩ hxa => ?_
  have hK : (a⁻¹ * ·) ⁻¹' ((↑) ⁻¹' (K.1 : Set (GeneralLinearGroup 𝔸ᶠ[ℤ, ℚ] (𝔸ᶠ[ℤ, ℚ] ⊗[ℚ] V))) :
      Set (G.points 𝔸ᶠ[ℤ, ℚ])) ∈ 𝓝 a :=
    (K.2.2.2.preimage (continuous_const.mul continuous_id)).mem_nhds (by simp)
  filter_upwards [prod_mem_nhds Filter.univ_mem hK] with ⟨y, b⟩ hb
  obtain rfl : x = y := Subsingleton.elim _ _
  refine .trans (.symm ?_) hxa
  refine Quot.sound ⟨1, one_mem _, _, hb.2, ?_, ?_⟩
  · ext z : 1
    simp
  · simp

end ShimuraDatum.Model

end ComplementaryLemmas
