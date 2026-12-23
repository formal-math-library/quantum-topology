import Canon.Bridge.Proofs.JSJ.Compare
import Canon.Bridge.Proofs.JSJ.Complement
import Canon.Bridge.Proofs.JSJ.Convert
import Canon.Bridge.Proofs.JSJ.SeifertPiece
import Canon.Other.Proofs.Lemmas.Manifold.GeometricDecomposition
import Canon.Other.Proofs.Lemmas.Manifold.SeifertFibred

/-!
# The JSJ volume of a manifold with a total hyperbolic volume

A Seifert fibred manifold has the empty family as its only minimal decomposition in both
parts of the library, and the value is zero. In any other connected orientable manifold without boundary the
group of a hyperbolic piece lies in no group of a Seifert piece of any decomposition, so all
geometric decompositions have one total volume. In both cases the JSJ volume is the total
hyperbolic volume of the other part of the library.

## Main results

* `Manifold3.IsGeometricDecomposition.tsum_volume_eq`
* `Manifold3.jsjVolume_eq_of_hasJSJVolume`
-/

noncomputable section

open Set Topology
open Path.Homotopic.Quotient renaming mk → qmk
open scoped Manifold ENNReal

namespace Manifold3

open JSJBridge

variable {M : Type*} [TopologicalSpace M] [T2Space M]

omit [T2Space M] in
/-- An orientable manifold without boundary is its whole interior. -/
theorem manifoldInterior_eq_univ_of_boundary_eq_empty (hor : Canon.IsOrientableManifold 3 M)
    (hb : TopManifold.boundary 3 M = ∅) : Canon.manifoldInterior 3 M = univ := by
  rw [← (TopManifold.IsTopologicalManifold.ofOther hor.1).compl_boundary_eq_other, hb, compl_empty]

variable [ConnectedSpace M]

omit [T2Space M] in
/-- The only piece of the empty family is the whole space. -/
theorem eq_univ_of_sUnion_eq_empty {T : Set (Set M)} (h : ⋃₀ T = ∅) {P : Set M}
    (hP : P ∈ Canon.decompositionPieces T) : P = univ := by
  obtain ⟨x, -, rfl⟩ := hP
  rw [h, compl_empty, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]

/-- If an orientable manifold without boundary is not Seifert fibred, all its geometric
decompositions have one total hyperbolic volume. -/
theorem IsGeometricDecomposition.tsum_volume_eq {T T' : Set (Set M)}
    (h : IsGeometricDecomposition T) (h' : IsGeometricDecomposition T')
    (hb : TopManifold.boundary 3 M = ∅) (hor : Canon.IsOrientableManifold 3 M)
    (hns : ¬Canon.IsSeifertFibred M) :
    ∑' P : hyperbolicPieces T, Hyperbolic.volume ↥P.1 =
      ∑' P : hyperbolicPieces T', Hyperbolic.volume ↥P.1 := by
  have := hor.1.locallyPathConnectedSpace
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hint := manifoldInterior_eq_univ_of_boundary_eq_empty hor hb
  have hloc : ∀ z : M, ∃ N ∈ 𝓝 z, ∀ (a : M) (l : Path a a), range l ⊆ N →
      l.Homotopic (Path.refl a) :=
    letI := hor.1.atlas
    fun z => Canon.exists_nhds_loops_nullhomotopic_of_model (𝓡∂ 3) z
  have hcut : ∀ U : Set (Set M), IsGeometricDecomposition U → ∃ C : Canon.TwoSidedCut M,
      C.surface = ⋃₀ U ∧ Canon.IsPi1Injective C.surface ∧
      (∀ (x : C.surface) (a b : FundamentalGroup C.surface x), Commute a b) ∧
      HasGeometricPieces C ∧
      (∀ s ∈ C.surface, ∃ S : Set M, s ∈ S ∧ S ⊆ C.surface ∧
        IsOpen (Subtype.val ⁻¹' S : Set C.surface) ∧ Nonempty (S ≃ₜ Circle × Circle)) ∧
      hyperbolicPieces U = hyperbolicComponents C := by
    intro U hU
    have htor := hU.forall_torus
    have hclosed : ∀ S ∈ U, IsClosed S := fun S hS =>
      (isCompact_iff_compactSpace.2 (htor S hS).1.some.symm.compactSpace).isClosed
    obtain ⟨C, hC, hinj, hcomm⟩ := Canon.exists_twoSidedCut_sUnion hU.1 hU.2.1
      (fun S hS => (htor S hS).1) (fun S hS => (htor S hS).2.1) (fun S hS => (htor S hS).2.2)
    refine ⟨C, hC, hinj, hcomm, ?_, fun s hs => ?_, ?_⟩
    · rw [HasGeometricPieces, hC]
      exact hU.forall_piece hb hor
    · obtain ⟨S, hS, hsS⟩ := hC ▸ hs
      refine ⟨S, hsS, hC ▸ subset_sUnion_of_mem hS, ?_, (htor S hS).1⟩
      have heq : (Subtype.val ⁻¹' S : Set C.surface) = Subtype.val ⁻¹' (⋃₀ (U \ {S}))ᶜ := by
        ext ⟨z, hz⟩
        obtain ⟨R, hR, hzR⟩ := hC ▸ hz
        constructor
        · rintro hzS ⟨R', ⟨hR', hne⟩, hzR'⟩
          exact (hU.2.1 hS hR' (Ne.symm hne)).ne_of_mem hzS hzR' rfl
        · intro hn
          by_contra hzS
          exact hn ⟨R, ⟨hR, fun e => hzS (e ▸ hzR)⟩, hzR⟩
      rw [heq]
      have hcl : IsClosed (⋃₀ (U \ {S})) := by
        rw [sUnion_eq_biUnion]
        exact hU.1.sdiff.isClosed_biUnion fun R hR => hclosed R hR.1
      exact hcl.isOpen_compl.preimage continuous_subtype_val
    · rw [hyperbolicComponents, hC]
      rfl
  obtain ⟨C, -, hinj, hcomm, hgeo, htC, hTC⟩ := hcut T h
  obtain ⟨D, -, hinj', hcomm', hgeo', htD, hTD⟩ := hcut T' h'
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  have hexcl : ∀ C D : Canon.TwoSidedCut M, Canon.IsPi1Injective C.surface →
      (∀ (x : C.surface) (a b : FundamentalGroup C.surface x), Commute a b) →
      Canon.IsPi1Injective D.surface →
      (∀ s ∈ D.surface, ∃ S : Set M, s ∈ S ∧ S ⊆ D.surface ∧
        IsOpen (Subtype.val ⁻¹' S : Set D.surface) ∧ Nonempty (S ≃ₜ Circle × Circle)) →
      ExcludesSeifert x₀ C D := by
    rintro C D hC hCc hD hDt v P w Q ⟨x, hx, γ, rfl, rfl⟩ ⟨-, r, hr⟩ ⟨y, hy, δ, rfl, rfl⟩ hQ
    rcases D.surface.eq_empty_or_nonempty with he | hne
    · refine absurd (Canon.IsSeifertFibred.of_homeomorph hQ
        ((Homeomorph.setCongr ?_).trans (Homeomorph.Set.univ M))) hns
      rw [he, compl_empty, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
    · obtain ⟨e, he, ho, he₁⟩ := Canon.TwoSidedCut.exists_torusEnd D hne hDt hD hy
      exact Canon.TwoSidedCut.not_stabilizer_le_of_isSeifertFibred C D hor hint hC hCc hD hx γ hr
        hy δ hQ e he ho he₁
  rw [hTC, hTD]
  exact tsum_volume_eq_of_cuts hor hloc x₀ C D hinj hinj' hcomm hcomm' hgeo hgeo'
    (hexcl C D hinj hcomm hinj' htD) (hexcl D C hinj' hcomm' hinj htC)

/-- A total hyperbolic volume of a connected orientable manifold without boundary is its JSJ
volume. -/
theorem jsjVolume_eq_of_hasJSJVolume {v : ℝ} (h : Canon.HasJSJVolume M v)
    (hM : TopManifold.IsTopologicalManifold 3 M) (hb : TopManifold.boundary 3 M = ∅)
    (hor : Canon.IsOrientableManifold 3 M) (hor' : IsOrientableManifold M) :
    jsjVolume M = ENNReal.ofReal v := by
  have := hor.1.locallyPathConnectedSpace
  by_cases hns : Canon.IsSeifertFibred M
  swap
  · exact jsjVolume_eq_of_forall_tsum_eq h hM hb hor hor'
      fun T T' hT hT' => hT.tsum_volume_eq hT' hb hor hns
  -- both minimal decompositions are empty
  obtain ⟨T₀, ⟨hT₀, hmin⟩, pieces, vol, hp, h₀, -, rfl⟩ := h
  have huniv : ∀ {P : Set M}, P = univ → Canon.IsSeifertFibred P := fun {P} hP => by
    subst hP
    exact hns.of_homeomorph (Homeomorph.Set.univ M).symm
  have hempty : Canon.IsGeometricDecomposition (∅ : Set (Set M)) :=
    ⟨finite_empty, pairwiseDisjoint_empty, fun S hS => hS.elim,
      fun P hP => .inl (huniv (eq_univ_of_sUnion_eq_empty sUnion_empty hP))⟩
  obtain rfl : T₀ = ∅ := subset_empty_iff.1 (hmin hempty (empty_subset _))
  have hempty' : IsGeometricDecomposition (∅ : Set (Set M)) :=
    ⟨finite_empty, pairwiseDisjoint_empty, fun S hS => hS.elim, fun x hx => .inl <| by
      have hP := eq_univ_of_sUnion_eq_empty sUnion_empty (P := connectedComponentIn (⋃₀ ∅)ᶜ x)
        ⟨x, hx, rfl⟩
      obtain ⟨-, F, hF⟩ := huniv hP
      exact hF.nonempty_seifertFibration (hor'.of_isOpen (hP ▸ isOpen_univ))⟩
  have hsum : ∑' P : hyperbolicPieces (∅ : Set (Set M)), Hyperbolic.volume ↥P.1 = 0 :=
    ENNReal.tsum_eq_zero.2 fun P =>
      absurd P.2 (notMem_hyperbolicPieces (huniv (eq_univ_of_sUnion_eq_empty sUnion_empty P.2.1)))
  rw [show ∑ P ∈ pieces, vol P = 0 from Finset.sum_eq_zero fun P hP => h₀ P hP
    (huniv (eq_univ_of_sUnion_eq_empty sUnion_empty (hp ▸ hP))), ENNReal.ofReal_zero,
    jsjVolume_eq_iInf hb]
  exact le_antisymm (iInf₂_le_of_le ∅ ⟨hempty', fun U _ _ => empty_subset U⟩ hsum.le) bot_le

end Manifold3

end
