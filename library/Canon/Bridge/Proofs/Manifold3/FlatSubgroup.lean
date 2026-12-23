/-
Free abelian subgroups of rank two in groups of Seifert fibred and toroidal manifolds.
-/
import Canon.Bridge.Proofs.Manifold3.Incompressible
import Canon.Lemmas.Manifold3.SeifertFibred.ExistsNormalised
import Canon.Lemmas.NormalSurfaces.SeifertClass.FlatSubgroup
import Canon.Lemmas.Riemannian.Geometrisation.AtoroidalGroup
import Canon.Lemmas.Riemannian.Geometrisation.TorusFlat
import Canon.Manifold3.SeifertInvariants.Proofs.MarkedPresentation.Exists

/-!
# Free abelian subgroups of rank two

The group of a closed orientable Seifert fibred 3-manifold contains `ℤ × ℤ` or has a cyclic
subgroup of finite index; when it is torsion-free it contains `ℤ × ℤ` or is cyclic. A two-sided
incompressible torus gives `ℤ × ℤ` by the loop theorem. So a closed manifold without such a
subgroup is atoroidal, and is Seifert fibred only with a cyclic group or torsion in it.

## Main results

* `Manifold3.SeifertFibration.exists_injective_int_prod_or_finiteIndex`;
* `Manifold3.SeifertFibration.exists_injective_int_prod_of_not_isCyclic`;
* `Manifold3.IsIncompressible.exists_injective_int_prod`.
-/

open Function Subgroup
open scoped Manifold ContDiff

namespace Manifold3

section Seifert

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] [CompactSpace M] [ConnectedSpace M]

/-- **The group of a closed Seifert fibred manifold** contains a free abelian subgroup of rank
two or has a cyclic subgroup of finite index. -/
theorem SeifertFibration.exists_injective_int_prod_or_finiteIndex
    (hor : Manifold.IsOrientableB (𝓡 3) M) (S : SeifertFibration M) (x : M) :
    (∃ f : Multiplicative (ℤ × ℤ) →* FundamentalGroup M x, Injective f) ∨
      ∃ z : FundamentalGroup M x, (zpowers z).FiniteIndex := by
  have := S.t2Space
  obtain ⟨o⟩ := hor
  obtain ⟨I, ⟨hnorm, hinv⟩, -⟩ := S.existsUnique_normalised o
  obtain ⟨r, α, β, hpairs, ⟨P⟩⟩ :=
    NormalSurfaces.SeifertClass.exists_markedPresentation hinv
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  let e := P.presentation.trans
    (FundamentalGroup.fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath (P.basePoint : M) x))
  rcases NormalSurfaces.SeifertClass.exists_injective_int_prod_or_finiteIndex β I.b
      (NormalSurfaces.SeifertClass.two_le_of_pairs hnorm hpairs)
      (NormalSurfaces.SeifertClass.genus_ne_zero_of_hasInvariants hinv) with
    ⟨f, hf⟩ | ⟨z, hz⟩
  · exact Or.inl ⟨e.toMonoidHom.comp f, e.injective.comp hf⟩
  · refine Or.inr ⟨e z, ⟨?_⟩⟩
    have h := Subgroup.index_map_equiv (zpowers z) e
    rw [MonoidHom.map_zpowers] at h
    exact fun h0 => hz.index_ne_zero (h.symm.trans h0)

/-- A torsion-free group of a closed Seifert fibred manifold that is not cyclic contains a free
abelian subgroup of rank two. -/
theorem SeifertFibration.exists_injective_int_prod_of_not_isCyclic
    (hor : Manifold.IsOrientableB (𝓡 3) M) (S : SeifertFibration M) (x : M)
    (htf : ∀ γ : FundamentalGroup M x, IsOfFinOrder γ → γ = 1)
    (hc : ¬ IsCyclic (FundamentalGroup M x)) :
    ∃ f : Multiplicative (ℤ × ℤ) →* FundamentalGroup M x, Injective f :=
  (S.exists_injective_int_prod_or_finiteIndex hor x).resolve_right fun ⟨z, _⟩ =>
    hc (Geometrisation.isCyclic_of_finiteIndex_of_isCyclic htf (zpowers z))

end Seifert

/-- **A two-sided incompressible torus** gives a free abelian subgroup of rank two. -/
theorem IsIncompressible.exists_injective_int_prod {M : Type*} [TopologicalSpace M]
    [PathConnectedSpace M] {T : Set M} (h : IsIncompressible T) (h2 : IsTwoSided T)
    (hT : Nonempty (T ≃ₜ Circle × Circle)) (x : M) :
    ∃ f : Multiplicative (ℤ × ℤ) →* FundamentalGroup M x, Injective f := by
  obtain ⟨e⟩ := hT
  have hc : IsConnected T :=
    isConnected_iff_connectedSpace.2 (e.symm.surjective.connectedSpace e.symm.continuous)
  exact Geometrisation.exists_injective_int_prod_of_isPi1Injective_torus e
    (h.toOther h2 hc).isPi1Injective x

end Manifold3
