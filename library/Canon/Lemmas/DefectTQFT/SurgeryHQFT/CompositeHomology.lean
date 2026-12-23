/-
Extended coloured surfaces and their cobordisms, with Lagrangian subspaces in homology.
-/
import Canon.DefectTQFT.HQFT.Surgery.Theory.Bordism
import Canon.Lemmas.Checks.BordismB.HomologyWeight
import Canon.Lemmas.Supplements.GraphHQFT.LagrangianExchange

/-!
# Composites of extended coloured cobordisms in homology

The extended coloured surfaces of the library carry a Lagrangian subspace of the first real
cohomology.  The sources take it in the first real homology, where a cobordism `P` with the
inclusions `f₋` and `f₊` of its surfaces carries `λ` forwards to `(f₊)⁻¹ (f₋ (λ))` and backwards to
`(f₋)⁻¹ (f₊ (λ))`.  Under Poincaré duality the two descriptions agree, and so do the weights of
composites.

## Main results

* `DefectTQFT.ExtendedColouredSurface.exists_equiv_lagrangianHomology`: the surfaces.
* `DefectTQFT.ExtendedColouredXGraph.isComposite_iff_homology`: composites with their weights.
-/

open AlgebraicTopology CategoryTheory MonoidalCategory TensorCat Checks
open FurtherTheory.GraphHQFT Supplements.GraphHQFT DefectTQFT.SurgeryHQFT

universe w w' v' v u

noncomputable section

namespace DefectTQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- **Extended coloured surfaces, in homology**, are the coloured surfaces with a Lagrangian
subspace of the first real homology for the intersection form: the subspace of cohomology in
`ExtendedColouredSurface` corresponds to its Poincaré dual. -/
theorem ExtendedColouredSurface.exists_equiv_lagrangianHomology :
    ∃ e : ExtendedColouredSurface S φ ≃ {p : Σ M : ColouredSurface S φ,
        Submodule ℝ (HomologyOne (closedSurface M).carrier) // ∃ D β,
          IsDuality (closedSurface p.1) D ∧
          @BordismB.ClosedOrientedManifold.IsCupPairing 1 1 (closedSurface p.1) ℝ _ β ∧
          (homologyForm D β).IsLagrangianB p.2},
      ∀ E D, IsDuality (closedSurface E.toColouredSurface) D →
        (e E).1 = ⟨E.toColouredSurface, Submodule.map D.toLinearMap E.lagrangian⟩ := by
  choose D hD hD' using fun M : ColouredSurface S φ => existsUnique_isDuality (closedSurface M)
  have key (M : ColouredSurface S φ) (Λ : Submodule ℝ (HomologyOne (closedSurface M).carrier))
      (h : ∃ D β, IsDuality (closedSurface M) D ∧
        (closedSurface M).IsCupPairing (p := 1) (q := 1) ℝ β ∧ (homologyForm D β).IsLagrangianB Λ) :
      (closedSurface M).IsLagrangianB (Λ.comap (D M).toLinearMap) := by
    obtain ⟨D', β, h, hβ, hL⟩ := h
    rw [isLagrangianB_iff_map (D := D M) hβ,
      Submodule.map_comap_eq_of_surjective (f := (D M).toLinearMap) (D M).surjective, ← hD' M D' h]
    exact hL
  refine ⟨{
    toFun E := ⟨⟨E.toColouredSurface, Submodule.map (D E.toColouredSurface).toLinearMap
      E.lagrangian⟩, ?_⟩
    invFun p := ⟨p.1.1, p.1.2.comap (D p.1.1).toLinearMap, key _ _ p.2⟩
    left_inv E := ?_
    right_inv p := ?_ }, fun E D' h => ?_⟩
  · obtain ⟨β, hβ, -⟩ := id E.isLagrangian
    exact ⟨_, β, hD _, hβ, (isLagrangianB_iff_map hβ _).1 E.isLagrangian⟩
  · obtain ⟨M, L, hL⟩ := E
    have h : (Submodule.map (D M).toLinearMap L).comap (D M).toLinearMap = L :=
      Submodule.comap_map_eq_of_injective (f := (D M).toLinearMap) (D M).injective L
    dsimp only
    congr 1
  · obtain ⟨⟨M, L⟩, hL⟩ := p
    exact Subtype.ext (Sigma.ext rfl (heq_of_eq
      (Submodule.map_comap_eq_of_surjective (f := (D M).toLinearMap) (D M).surjective L)))
  · rw [hD' _ _ h]
    rfl

namespace ExtendedColouredXGraph

variable [RightRigidCategory C] {L M N : ExtendedColouredSurface S φ}
  {DL : singularCohomologyB ℝ L.M ℝ 1 ≃ₗ[ℝ] HomologyOne L.M}
  {DM : singularCohomologyB ℝ M.M ℝ 1 ≃ₗ[ℝ] HomologyOne M.M}
  {DN : singularCohomologyB ℝ N.M ℝ 1 ≃ₗ[ℝ] HomologyOne N.M}
  {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ M.M ℝ 1)}

/-- **Composites of extended coloured cobordisms, in homology**: `(Q, m)` is composed of `(P, n)`
and `(R, n')` if and only if the coloured cobordism `Q` is composed of `P` and `R`, and
`m = n + n' - μ (P_* λ, λ', R^* λ'')` for the Lagrangian subspaces `λ`, `λ'`, `λ''` of the first
real homology of the three surfaces, which are the Poincaré duals of the ones in cohomology, and the
Maslov index `μ` of the intersection form of the middle surface.  Here `P_* λ` consists of the
classes which are homologous in `P` to a class of `λ`, and `R^* λ''` of those which are homologous
in `R` to a class of `λ''`. -/
theorem isComposite_iff_homology (hL : IsDuality (closedSurface L.toColouredSurface) DL)
    (hM : IsDuality (closedSurface M.toColouredSurface) DM)
    (hN : IsDuality (closedSurface N.toColouredSurface) DN)
    (hβ : @BordismB.ClosedOrientedManifold.IsCupPairing 1 1 (closedSurface M.toColouredSurface) ℝ _
      β)
    (P : ExtendedColouredXGraph L M) (R : ExtendedColouredXGraph M N)
    (Q : ExtendedColouredXGraph L N) :
    P.IsComposite R Q ↔ Nonempty (P.toCobordism.Composite R.toCobordism Q.toCobordism) ∧
      Q.weight = P.weight + R.weight -
        (@homologyForm (closedSurface M.toColouredSurface) DM β).maslovIndexB
          (((L.lagrangian.map DL.toLinearMap).map (HomologyOne.map (endMap P.source))).comap
            (HomologyOne.map (endMap P.target)))
          (M.lagrangian.map DM.toLinearMap)
          (((N.lagrangian.map DN.toLinearMap).map (HomologyOne.map (endMap R.target))).comap
            (HomologyOne.map (endMap R.source))) := by
  have hin {M N : ColouredSurface S φ} (P : ColouredCobordism M N) :
      (underlyingBordism P).inEnd = endMap P.source :=
    ContinuousMap.ext fun m => cobordismBordism_inCollar P.bare _
  have hout {M N : ColouredSurface S φ} (P : ColouredCobordism M N) :
      (underlyingBordism P).outEnd = endMap P.target :=
    ContinuousMap.ext fun m => cobordismBordism_outCollar P.bare _
  have h := exists_maslovIndexB_iff (M := bareSurface L.toColouredSurface)
    (N := bareSurface M.toColouredSurface) (P := bareSurface N.toColouredSurface) hL hM hN hβ
    (underlyingBordism P.toCobordism) (underlyingBordism R.toCobordism) L.lagrangian M.lagrangian
    N.lagrangian Q.weight (P.weight + R.weight)
  rw [pushLagrangian_underlyingBordism, pullLagrangian_underlyingBordism, hin, hout, hin, hout] at h
  exact and_congr_right fun _ => h

end ExtendedColouredXGraph

end DefectTQFT

end
