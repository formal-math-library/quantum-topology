/-
Lagrangian subspaces of extended surfaces in the first homology.
-/
import Canon.DefectTQFT.HQFT.ExtendedHQFT
import Canon.Lemmas.Checks.BordismB.HomologyLagrangian

/-!
# Extended surfaces with a Lagrangian subspace of the first homology

An extended surface, with or without a map to a target, carries a Lagrangian subspace of the first
real cohomology.  Poincaré duality turns these subspaces into the Lagrangian subspaces of the first
real homology for the intersection form.

## Main results

* `BordismB.exists_duality_extendedSurface_iff`
* `DefectTQFT.exists_duality_extendedXSurface_iff`
-/

open AlgebraicTopology BordismB HQFT Manifold

noncomputable section

/-- **The Lagrangian subspace of an extended surface in the first homology.**  Poincaré duality
`P c = c ∩ [S]` takes the subspaces `L` that make an extended surface of the surface `S` to the
subspaces of `H₁(S; ℝ)` that are their own orthogonal for the intersection form
`ω (P a) (P c) = ⟨a, P c⟩`. -/
theorem BordismB.exists_duality_extendedSurface_iff (S : ClosedOrientedManifold 2) :
    ∃ (P : singularCohomologyB ℝ S.carrier ℝ 1 ≃ₗ[ℝ] Checks.HomologyOne S.carrier)
      (ω : LinearMap.BilinForm ℝ (Checks.HomologyOne S.carrier)),
      (∀ (z : singularChain S.carrier (1 + 1)) (φ ψ : singularCocyclesB ℝ S.carrier ℝ 1),
        IsFundamentalCycle S.orientation z →
          singularCohomologyB.kronecker ℝ S.carrier ℝ 1 (Submodule.Quotient.mk φ)
              (P (Submodule.Quotient.mk ψ)) =
            Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 1 1 φ.1 ψ.1) z) ∧
      (∀ a c, ω (P a) (P c) = singularCohomologyB.kronecker ℝ S.carrier ℝ 1 a (P c)) ∧
      ∀ V : Submodule ℝ (Checks.HomologyOne S.carrier), (∀ v, v ∈ V ↔ ∀ w ∈ V, ω v w = 0) ↔
        ∃ (L : _) (h : S.IsLagrangianB L),
          (ExtendedSurface.mk S L h).lagrangian.map P.toLinearMap = V := by
  obtain ⟨P, ⟨β, hβ, h⟩, -⟩ := Checks.existsUnique_isDuality S
  have hω : (Checks.homologyForm P β).IsAlt := fun x => hβ.isAlt _
  refine ⟨P, Checks.homologyForm P β,
    fun z φ ψ hz => (h _ _).trans (hβ.apply_mk_mk (k := 1) hz φ ψ),
    fun a c => (Checks.homologyForm_apply a c).trans (h a c).symm, fun V => ?_⟩
  refine (LinearMap.BilinForm.IsAlt.isLagrangian_iff hω).symm.trans ⟨?_, ?_⟩
  · intro hV
    refine ⟨V.comap P.toLinearMap, (Checks.isLagrangianB_iff_map (D := P) hβ _).2 ?_,
      Submodule.map_comap_eq_of_surjective P.surjective V⟩
    rwa [Submodule.map_comap_eq_of_surjective P.surjective V]
  · rintro ⟨L, hL, rfl⟩
    exact (Checks.isLagrangianB_iff_map hβ _).1 hL

/-- **The Lagrangian subspace of an extended X-surface in the first homology.**  Poincaré duality
`P c = c ∩ [M]` takes the subspaces `L` that make an extended X-surface of the X-surface `M` to the
subspaces of `H₁(M; ℝ)` that are their own orthogonal for the intersection form
`ω (P a) (P c) = ⟨a, P c⟩`. -/
theorem DefectTQFT.exists_duality_extendedXSurface_iff {X : Type*} [TopologicalSpace X] {x : X}
    (M : XManifold.{0} X x 2) :
    ∃ (P : singularCohomologyB ℝ M.M ℝ 1 ≃ₗ[ℝ] Checks.HomologyOne M.M)
      (ω : LinearMap.BilinForm ℝ (Checks.HomologyOne M.M)),
      (∀ (z : singularChain M.M (1 + 1)) (φ ψ : singularCocyclesB ℝ M.M ℝ 1),
        IsFundamentalCycle M.orientation.toOrientation z →
          singularCohomologyB.kronecker ℝ M.M ℝ 1 (Submodule.Quotient.mk φ)
              (P (Submodule.Quotient.mk ψ)) =
            Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 1 1 φ.1 ψ.1) z) ∧
      (∀ a c, ω (P a) (P c) = singularCohomologyB.kronecker ℝ M.M ℝ 1 a (P c)) ∧
      ∀ V : Submodule ℝ (Checks.HomologyOne M.M), (∀ v, v ∈ V ↔ ∀ w ∈ V, ω v w = 0) ↔
        ∃ (L : _) (h : (toClosedSurface M).IsLagrangianB L),
          (ExtendedXSurface.mk M L h).lagrangian.map P.toLinearMap = V := by
  obtain ⟨P, ω, h₁, h₂, h₃⟩ := exists_duality_extendedSurface_iff (toClosedSurface M)
  exact ⟨P, ω, h₁, h₂, h₃⟩
