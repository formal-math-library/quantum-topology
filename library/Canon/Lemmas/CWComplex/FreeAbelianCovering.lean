/-
The Milnor torsion in the covering whose group is the first homology modulo torsion.
-/
import Canon.Lemmas.CWComplex.MilnorTorsionUnique
import Canon.Lemmas.CWComplex.TorsionQuotient
import Canon.Lemmas.Covering.MaximalAbelianLift

/-!
# The Milnor torsion and the free abelian covering

Let `H` be the first homology of a finite connected CW complex modulo its torsion.  The Milnor
torsion is often defined by the covering with group `H` whose monodromy is the projection of the
fundamental group onto `H`.  The library takes a maximal abelian covering and extends the scalars
along the projection to `H`.  The torsions are the same.

## Main results

* `Topology.CWComplex.isMilnorTorsion_iff_isReidemeisterTorsion`.
-/

open CategoryTheory AlgebraicTopology
open SingularHomology (integralH1)

namespace Topology.CWComplex

variable {F X : Type} [TopologicalSpace F] [TopologicalSpace X] [ConnectedSpace X] [T2Space X]
  [CWComplex (Set.univ : Set X)] [Finite (Set.univ : Set X)]
  [AddAction (integralH1 X ⧸ AddCommGroup.torsion (integralH1 X)) F] {q : C(F, X)}

/-- **The Milnor torsion and the free abelian covering.**  Let `H = H₁(X) / Tors H₁(X)` and let
`q : F → X` be the covering with group `H` whose monodromy is the projection of the fundamental
group onto `H`: if a path in `F` ends at the translate by `h` of its starting point, the class in
`H` of the loop below it is `h`.  The Milnor torsions of `X` are the torsions of the complex
`Q(ℤ[H]) ⊗ C_*(F)`, based by lifts of the cells. -/
theorem isMilnorTorsion_iff_isReidemeisterTorsion
    (hq : IsAddQuotientCoveringMap q (integralH1 X ⧸ AddCommGroup.torsion (integralH1 X)))
    (hmon : ∀ (σ : C(stdSimplex ℝ (Fin 2), F))
      (h : integralH1 X ⧸ AddCommGroup.torsion (integralH1 X)),
      σ (stdSimplex.vertex 1) = h +ᵥ σ (stdSimplex.vertex 0) →
      ∃ z : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).cycles 1,
        ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).iCycles 1).hom z =
            simplexChain (q.comp σ) ∧
        QuotientAddGroup.mk (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).homologyπ 1).hom z) = h) {τ} :
    @IsMilnorTorsion X _ _ _ _ _ τ ↔
      IsReidemeisterTorsion hq.toMultiplicative (algebraMap _ (FractionRing _)) τ := by
  have : LocallyPathConnectedSpace X := locallyPathConnectedSpace X
  have key {E : Type} [TopologicalSpace E] [AddAction (integralH1 X) E] {p : C(E, X)}
      (hp : IsMaximalAbelianCovering p) :
      IsReidemeisterTorsion hp.1.toMultiplicative (milnorHom X) τ ↔
        IsReidemeisterTorsion hq.toMultiplicative (algebraMap _ (FractionRing _)) τ := by
    obtain ⟨θ, L, hL, hθ, -⟩ := hp.exists_equivariant_lift hq.toMultiplicative
    have := hp.2.1
    obtain ⟨x⟩ := (inferInstance : Nonempty E)
    let π : integralH1 X →+ integralH1 X ⧸ AddCommGroup.torsion (integralH1 X) :=
      QuotientAddGroup.mk' _
    have e : θ = π.toMultiplicative := by
      refine MonoidHom.ext fun c => ?_
      obtain ⟨γ⟩ := PathConnectedSpace.joined x (c.toAdd +ᵥ x)
      let σ : C(stdSimplex ℝ (Fin 2), E) :=
        ⟨fun s => γ (stdSimplexHomeomorphUnitInterval s), by fun_prop⟩
      have h0 : σ (stdSimplex.vertex 0) = x := γ.source
      have h1 : σ (stdSimplex.vertex 1) = c.toAdd +ᵥ x := γ.target
      obtain ⟨z, hz, hc⟩ := hp.2.2 σ c.toAdd (h1.trans (by rw [h0]))
      obtain ⟨z', hz', hc'⟩ := hmon (L.comp σ) (θ c).toAdd (by
        rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, h0, h1]
        exact hθ c x)
      rw [show q.comp (L.comp σ) = p.comp σ from ContinuousMap.ext fun s => hL _] at hz'
      rw [Torsion.iCycles_injective _ 1 (hz'.trans hz.symm), hc] at hc'
      exact hc'.symm
    have h := IsReidemeisterTorsion.iff_of_equivariant hp.1.toMultiplicative hq.toMultiplicative θ
      (e ▸ QuotientAddGroup.mk'_surjective (AddCommGroup.torsion (integralH1 X)))
        (algebraMap _ (FractionRing _)) L hL hθ τ
    rw [e] at h
    exact h
  constructor
  · rintro ⟨E, _, _, p, hp, h⟩
    exact (key hp).1 h
  · intro h
    obtain ⟨E, _, _, p, hp⟩ := exists_isMaximalAbelianCovering (X := X)
    exact ⟨E, _, _, p, hp, (key hp).2 h⟩

end Topology.CWComplex
