/-
The fundamental group of a surface with boundary.
-/
import Canon.Bridge.Proofs.Topology.SurfaceDoubleCover
import Canon.Lemmas.Surface.FirstHomology
import Canon.Lemmas.Surface.InteriorType
import Canon.Lemmas.Surface.StandardSmooth

/-!
# The group of a surface with boundary

The interior of a compact connected surface with boundary is a closed surface less finitely many
points, so its fundamental group is free, and the first homology counts the generators.

## Main results

* `Surface.IsOfType.nonempty_mulEquiv_freeGroup`: the fundamental group of a surface with
  boundary is free on `2 g + n - 1` generators.
-/

noncomputable section

open Set Function Topology Filter
open scoped Manifold ContDiff Real unitInterval

namespace Surface

/-- **The fundamental group of a surface with boundary is free** on `2 g + n - 1` generators. -/
theorem IsOfType.nonempty_mulEquiv_freeGroup {S : Type} [TopologicalSpace S] {g n : ℕ}
    (hS : IsOfType S g n 0) (hn : 0 < n) (x : S) :
    Nonempty (FundamentalGroup S x ≃* FreeGroup (Fin (2 * g + n - 1))) := by
  have := hS.compactSpace
  have := hS.t2Space
  have := hS.connectedSpace
  have := hS.pathConnectedSpace
  have := hS.locallyPathConnectedSpace
  have : CompactSpace (standard g) := isCompact_iff_compactSpace.1 (isCompact_standard g)
  have : ConnectedSpace (standard g) :=
    (isOfType_of_homeomorph_standard (Homeomorph.refl (standard g))).connectedSpace
  -- the interior is the standard surface without finitely many points
  have hU := hS.setOf_isPlanarAt
  have := hU.connectedSpace
  obtain ⟨D, P, -, -, -, hP, ⟨e⟩⟩ := hU
  let W : Set (standard g) := (P : Set (standard g))ᶜ
  let e' : {y : S // IsPlanarAt y} ≃ₜ W := e.trans (Homeomorph.setCongr (by simp [W]))
  have : ConnectedSpace W := e'.surjective.connectedSpace e'.continuous
  have : NoncompactSpace W := by
    refine not_compactSpace_iff.1 fun h => ?_
    have hclopen : IsClopen (P : Set (standard g)) := ⟨P.finite_toSet.isClosed,
      by simpa [W] using (isCompact_iff_compactSpace.2 h).isClosed.isOpen_compl⟩
    obtain ⟨y⟩ : Nonempty W := inferInstance
    exact y.2 ((hclopen.eq_univ (Finset.coe_nonempty.2 (Finset.card_pos.1 (by omega)))).ge
      (mem_univ _))
  let U : TopologicalSpace.Opens (standard g) := ⟨W, P.finite_toSet.isClosed.isOpen_compl⟩
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) W :=
    (inferInstance : ChartedSpace (EuclideanSpace ℝ (Fin 2)) U)
  have : IsManifold (𝓡 2) ∞ W := (inferInstance : IsManifold (𝓡 2) ∞ U)
  have : SecondCountableTopology (standard g) :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) (standard g)
  obtain ⟨r₀, C, hC, hrC, hr₀⟩ := Canon.exists_homotopic_isCompact_of_finite
    (EuclideanSpace ℝ (Fin 2)) (S := standard g) (V := (P : Set (standard g))) P.finite_toSet
  -- the group of the surface is a subgroup of that of the interior
  obtain ⟨r, hr, hpl⟩ := hS.exists_homotopic_id_isPlanarAt
  let j : C(S, W) := ⟨fun y => e' ⟨r y, hpl y⟩, by fun_prop⟩
  let i : C(W, S) := ⟨fun y => (e'.symm y).1, by fun_prop⟩
  have hij : i.comp j = r := by ext y; simp [i, j]
  have hinj : Injective (FundamentalGroup.map j x) := by
    rw [← hij] at hr
    have hbij : Bijective (FundamentalGroup.map (i.comp j) x) := by
      let E : ContinuousMap.HomotopyEquiv S S := ⟨i.comp j, .id S, by simpa using hr.symm,
        by simpa using hr.symm⟩
      exact (FundamentalGroupoidFunctor.equivOfHomotopyEquiv E).fullyFaithfulFunctor.map_bijective
        _ _
    intro a b hab
    refine hbij.1 ?_
    induction a using Path.Homotopic.Quotient.ind with | mk a =>
    induction b using Path.Homotopic.Quotient.ind with | mk b =>
    exact congrArg (FundamentalGroup.map i (j x)) hab
  have := Canon.isFreeGroup_of_homotopic_isCompact hC hrC hr₀ (j x)
  have : IsFreeGroup (FundamentalGroup S x) :=
    IsFreeGroup.ofMulEquiv (MonoidHom.ofInjective hinj).symm
  obtain ⟨k, ⟨f⟩⟩ := Canon.exists_mulEquiv_freeGroup_fin_of_fg
    (hS.semilocallySimplyConnected.fundamentalGroup_fg x)
  obtain ⟨k', ⟨f'⟩, hk', -⟩ := hS.exists_addEquiv_abelianization x
  have := ((Canon.abelianizedEquivOfFreeGroup f).symm.trans f').toIntLinearEquiv.finrank_eq
  simp only [Module.finrank_pi, Fintype.card_fin] at this
  have := hk' hn
  exact ⟨f.trans (FreeGroup.freeGroupCongr (finCongr (by omega)))⟩

end Surface

end
