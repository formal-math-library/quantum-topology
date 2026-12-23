import Canon.Bridge.Proofs.MullerSkein.SeedBounds.BalancedTrace
import Canon.Bridge.Proofs.MullerSkein.SeedBounds.Exchange
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.Walls
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.Assembly
import Canon.Other.Proofs.QuantumGroup.Cluster.ExchangeType

/-!
# Seeds and bounds over rings in any universe

Over every commutative domain, of any universe, the Muller algebra of a triangulated surface has a
skew field of fractions with the seed of the triangulation. In it the quantum cluster algebra lies
in the image of the localised skein algebra, and this in the quantum upper cluster algebra, with
equality when each component has two marked points.

## Main results

* `Canon.MarkedSurface.exists_seed_and_bounds_any`.
-/

noncomputable section

open scoped LaurentPolynomial

universe w

namespace Canon.MarkedSurface

open IdealTriangulation

variable {S : MarkedSurface} {k : Type w} [CommRing k] [IsDomain k] {v : kˣ}

omit [IsDomain k] in
/-- In a skew field of fractions every seed mutation equivalent to that of a triangulation models
a triangulation. -/
theorem exists_isSeedModel_any (hb : S.BoundaryMarked) {D : Type*} [DivisionRing D] [Algebra k D]
    {ι : MullerAlgebra S k v →ₐ[k] D}
    (hseed : ∀ T : IdealTriangulation S,
      ∃ Q : QuantumSeed v D T.gluing.interiorEdges, T.IsTriangulationSeed ι Q)
    {T : IdealTriangulation S} {Q Q' : QuantumSeed v D T.gluing.interiorEdges}
    (hQ : T.IsTriangulationSeed ι Q) (h : QuantumSeed.MutationEquivalent Q Q') :
    ∃ (T' : IdealTriangulation S) (σ : Fin T'.numEdges ≃ Fin T.numEdges),
      T'.IsSeedModel ι σ Q' := by
  obtain ⟨⟨D₀, _, _, ι₀, -, hι₀, -⟩, -⟩ := exists_seed_and_bounds_of_traces hb
    (hb.hasBalancedTraces _) halfVariable (hb.hasBalancedTraces _) T
  have hseed₀ : ∀ U : IdealTriangulation S,
      ∃ Q₀ : QuantumSeed halfVariable D₀ U.gluing.interiorEdges, U.IsTriangulationSeed ι₀ Q₀ :=
    fun U => by
      obtain ⟨μ, hμ, hbal, hval⟩ := hb.hasBalancedTraces halfVariable U
      exact ((U.exists_seed_and_localized_of_balancedTrace hb (fun i => U.exists_isEdgeLink hb i)
        μ hμ hbal hval).2 ι₀).1 hι₀
  rw [QuantumSeed.mutationEquivalent_iff_reflTransGen] at h
  induction h with
  | refl => exact ⟨T, Equiv.refl _, hQ.isSeedModel⟩
  | @tail P P' _ hstep ih =>
    obtain ⟨U, σ, hm⟩ := ih
    rcases hstep with ⟨⟨i, hi⟩, hmut⟩ | ⟨π, hπ⟩
    swap
    · exact ⟨U, _, hm.reindex hπ⟩
    obtain rfl := hmut.eq_mutate
    obtain ⟨i, rfl⟩ := σ.surjective i
    have hi' : i ∈ U.gluing.interiorEdges := (hm.mem_iff i).1 hi
    obtain ⟨f₁, k₁, f₂, k₂, hne, rfl, h₂⟩ := U.exists_side_eq_side hb hi'
    obtain ⟨U', hn, X, Y, A, B, C, D', τ, σ₁, σ₂, hflip, hedge, hY, hE⟩ :=
      hasExchangeFlips hb U f₁ k₁ f₂ k₂ hne h₂.symm
    obtain ⟨Q₁, h₁⟩ := hseed U
    obtain ⟨Q₁', h₁'⟩ := hseed U'
    obtain ⟨Q₀, h₀⟩ := hseed₀ U
    obtain ⟨Q₀', h₀'⟩ := hseed₀ U'
    exact ⟨U', _, hm.mutate hflip hn hedge h₁ h₁' h₀ h₀' hY hi'
      (hE.map_eq_exchangeSum_any hne h₂.symm h₀ h₁ ⟨_, hi'⟩ rfl)
      (hE.map_eq_exchangeSum hne h₂.symm h₀ h₀ ⟨_, hi'⟩ rfl)⟩

/-- The skew field of fractions, the seed and the inclusions, with equalities when each component
has two marked points, over a domain in any universe. -/
theorem exists_seed_and_bounds_any (hb : S.BoundaryMarked) (v : kˣ) (T : IdealTriangulation S) :
    (∃ (D : Type w) (_ : DivisionRing D) (_ : Algebra k D) (ι : MullerAlgebra S k v →ₐ[k] D)
      (Q₀ : QuantumSeed v D T.gluing.interiorEdges),
      IsFractionDivisionRing ι ∧ T.IsTriangulationSeed ι Q₀) ∧
    ∀ {D : Type*} [DivisionRing D] [Algebra k D] (ι : MullerAlgebra S k v →ₐ[k] D),
      IsFractionDivisionRing ι →
      (∃ Q₀ : QuantumSeed v D T.gluing.interiorEdges, T.IsTriangulationSeed ι Q₀) ∧
      ∀ Q₀ : QuantumSeed v D T.gluing.interiorEdges, T.IsTriangulationSeed ι Q₀ →
      ∃ e : LocalizedSkeinAlgebra S k v →ₐ[k] D, Function.Injective e ∧
        e.comp (MullerAlgebra.toLocalized k v) = ι ∧
        (Q₀.quantumClusterAlgebra ≤ e.range ∧ e.range ≤ Q₀.quantumUpperClusterAlgebra) ∧
        ((∀ x : S.carrier, ∃ p ∈ S.marked, ∃ p' ∈ S.marked,
            p ≠ p' ∧ p ∈ connectedComponent x ∧ p' ∈ connectedComponent x) →
          Q₀.quantumClusterAlgebra = e.range ∧ e.range = Q₀.quantumUpperClusterAlgebra) := by
  choose μ hμ hbal hval using hb.hasBalancedTraces_any v
  refine ⟨?_, fun {D} _ _ ι hι => ?_⟩
  · obtain ⟨ι, Q, hι, hQ⟩ := (exists_seed_and_localized_of_balancedTrace.{w, w} T hb
      (fun i => T.exists_isEdgeLink hb i) (μ T) (hμ T) (hbal T) (hval T)).1
    exact ⟨_, inferInstance, inferInstance, ι, Q, hι, hQ⟩
  have key : ∀ U : IdealTriangulation S, _ := fun U =>
    (U.exists_seed_and_localized_of_balancedTrace hb (fun i => U.exists_isEdgeLink hb i) (μ U)
      (hμ U) (hbal U) (hval U)).2 ι
  have hseed : ∀ U : IdealTriangulation S,
      ∃ Q : QuantumSeed v D U.gluing.interiorEdges, U.IsTriangulationSeed ι Q :=
    fun U => (key U).1 hι
  refine ⟨hseed T, fun Q₀ hQ₀ => ?_⟩
  obtain ⟨e, he, hcomp, -⟩ := (key T).2 Q₀ hQ₀
  have hlower : Q₀.quantumClusterAlgebra ≤ e.range := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨Q', α, h, hα, rfl⟩
    obtain ⟨T', σ, hm⟩ := exists_isSeedModel_any hb hseed hQ₀ h
    obtain ⟨Q₁, h₁⟩ := hseed T'
    refine QuantumSeed.M_mem_of_single Q' _ (fun j => ?_) (fun j hj => ?_) hα <;>
      obtain ⟨j, rfl⟩ := σ.surjective j
    · obtain ⟨L, hL⟩ := (h₁.2.2.2 j).1
      rw [hm.variable_eq j L hL, ← hcomp]
      exact ⟨_, rfl⟩
    · obtain ⟨L, hL, hLb⟩ := T'.exists_isEdgeLink_isBoundaryCurve hb
        (T'.isBoundary_of_notMem_interiorEdges fun h' => hj ((hm.mem_iff j).2 h'))
      obtain ⟨u, hu⟩ := isUnit_toLocalized_boundaryCurve (R := k) (v := v) L hLb
      rw [hm.variable_eq j L hL, ← hcomp]
      refine ⟨↑u⁻¹, eq_inv_of_mul_eq_one_left ?_⟩
      show e ↑u⁻¹ * _ = 1
      rw [AlgHom.comp_apply, ← hu, ← map_mul, u.inv_mul, map_one]
  have hupper : e.range ≤ Q₀.quantumUpperClusterAlgebra := by
    refine le_iInf₂ fun Q' h => ?_
    obtain ⟨T', σ, hm⟩ := exists_isSeedModel_any hb hseed hQ₀ h
    obtain ⟨Q₁, h₁⟩ := hseed T'
    obtain ⟨e', -, he', hle⟩ := (key T').2 Q₁ h₁
    obtain rfl : e' = e := localized_algHom_ext fun x =>
      (AlgHom.congr_fun he' x).trans (AlgHom.congr_fun hcomp x).symm
    exact hle.trans (hm.laurentTorus_le h₁)
  refine ⟨e, he, hcomp, ⟨hlower, hupper⟩, fun h2 => ?_⟩
  have hc := T.not_transGen_nextCorner hb
  have heq := T.gluing.quantumClusterAlgebra_eq_upper_of_gluing hc (T.gluing_hasTwoWalls hb h2 hc)
    Q₀ ⟨Q₀, Equiv.refl _, .refl _, fun a b => by rw [hQ₀.2.1]; rfl⟩
  exact ⟨le_antisymm hlower (hupper.trans heq.ge), le_antisymm hupper (heq.ge.trans hlower)⟩

end Canon.MarkedSurface

end
