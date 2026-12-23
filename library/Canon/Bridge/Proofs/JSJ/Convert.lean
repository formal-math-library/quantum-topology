import Canon.Bridge.Proofs.Hyperbolic.Knot
import Canon.Bridge.Proofs.JSJ.Seifert
import Canon.Bridge.Proofs.Manifold3.Incompressible
import Canon.Lemmas.Manifold3.Pi1Injective
import Canon.Manifold3.GeometricVolume
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NotSeifert
import Canon.Other.Proofs.Lemmas.Manifold.Open.Submanifold
import Canon.Other.Proofs.Manifold.Hyperbolic.JSJVolume

/-!
# Geometric decompositions of the two parts of the library as cuts along tori

In an orientable 3-manifold without boundary both notions of a geometric decomposition give a
finite family of disjoint two-sided π₁-injective tori whose pieces are Seifert fibred or have a
hyperbolic volume, and no piece is both. A decomposition with a total hyperbolic volume in the
sense of the other part of the library is one of ours, so it contains a minimal one. `Manifold3.jsjVolume` is
then read over the pieces with a hyperbolic volume.

## Main definitions

* `Manifold3.hyperbolicPieces`: the pieces of a family with a hyperbolic volume.

## Main results

* `Manifold3.IsGeometricDecomposition.forall_torus`,
  `Manifold3.IsGeometricDecomposition.forall_piece`: what a decomposition of ours gives.
* `Canon.HasJSJVolume.exists_geometricDecomposition`: what a total volume gives.
* `Manifold3.jsjVolume_eq_of_forall_tsum_eq`: the value from the equality of the sums.
-/

noncomputable section

open Set Topology
open scoped ENNReal

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] {T : Set (Set M)}

variable (T) in
/-- The pieces of a family of tori that have a hyperbolic volume. -/
def hyperbolicPieces : Set (Set M) :=
  {P | P ∈ Canon.decompositionPieces T ∧ ∃ v : ℝ, Canon.HasHyperbolicVolume P v}

/-- The pieces of a family, written in the two ways. -/
theorem mem_decompositionPieces_iff {P : Set M} :
    P ∈ Canon.decompositionPieces T ↔ ∃ x ∉ ⋃₀ T, P = connectedComponentIn (⋃₀ T)ᶜ x :=
  ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, h.symm⟩, fun ⟨x, hx, h⟩ => ⟨x, hx, h.symm⟩⟩

/-- The union of finitely many tori in a Hausdorff space is compact. -/
theorem isCompact_sUnion_tori (hfin : T.Finite)
    (htor : ∀ S ∈ T, Nonempty (S ≃ₜ Circle × Circle)) : IsCompact (⋃₀ T) :=
  hfin.isCompact_sUnion fun S hS =>
    isCompact_iff_compactSpace.2 (htor S hS).some.symm.compactSpace

/-- The pieces of finitely many tori are open. -/
theorem isOpen_of_mem_decompositionPieces [T2Space M] [LocallyConnectedSpace M] (hfin : T.Finite)
    (htor : ∀ S ∈ T, Nonempty (S ≃ₜ Circle × Circle)) {P : Set M}
    (hP : P ∈ Canon.decompositionPieces T) : IsOpen P := by
  obtain ⟨x, -, rfl⟩ := hP
  exact (isCompact_sUnion_tori hfin htor).isClosed.isOpen_compl.connectedComponentIn

/-- The pieces are nonempty. -/
theorem nonempty_of_mem_decompositionPieces {P : Set M}
    (hP : P ∈ Canon.decompositionPieces T) : P.Nonempty := by
  obtain ⟨x, hx, rfl⟩ := hP
  exact ⟨x, mem_connectedComponentIn hx⟩

/-- An open subset of an orientable manifold without boundary is orientable. -/
theorem isOrientableManifold_coe_of_isOpen (hM : Canon.IsOrientableManifold 3 M) {P : Set M}
    (hP : IsOpen P) (hne : P.Nonempty) : Canon.IsOrientableManifold 3 P :=
  have := hne.to_subtype
  hM.of_isOpenEmbedding hP.isOpenEmbedding_subtypeVal

/-- A piece of a manifold without boundary is its whole interior. -/
theorem manifoldInterior_coe_eq_univ (hM : TopManifold.IsTopologicalManifold 3 M)
    (hb : TopManifold.boundary 3 M = ∅) {P : Set M} (hP : IsOpen P) :
    Canon.manifoldInterior 3 P = univ := by
  have := hM.toOther.of_isOpenEmbedding hP.isOpenEmbedding_subtypeVal
  rw [← (TopManifold.IsTopologicalManifold.ofOther this).compl_boundary_eq_other,
    TopManifold.boundary_subtype_of_isOpen hP, hb, preimage_empty, compl_empty]

/-- An incompressible two-sided torus in a 3-manifold is two-sided and π₁-injective in the sense
of the other part of the library. -/
theorem IsIncompressible.isTwoSided_and_isPi1Injective {S : Set M} (h : IsIncompressible S)
    (h2 : IsTwoSided S) (hc : IsConnected S) : Canon.IsTwoSided S ∧ Canon.IsPi1Injective S :=
  ⟨h2.toOther h.1 h.2.1, (h.toOther h2 hc).isPi1Injective⟩

variable [T2Space M] [LocallyConnectedSpace M]

omit [T2Space M] [LocallyConnectedSpace M] in
/-- The tori of a geometric decomposition are two-sided and π₁-injective. -/
theorem IsGeometricDecomposition.forall_torus (h : IsGeometricDecomposition T) :
    ∀ S ∈ T, Nonempty (S ≃ₜ Circle × Circle) ∧ Canon.IsTwoSided S ∧ Canon.IsPi1Injective S :=
  fun S hS => ⟨(h.2.2.1 S hS).1,
    (h.2.2.1 S hS).2.2.isTwoSided_and_isPi1Injective (h.2.2.1 S hS).2.1 <|
      isConnected_iff_connectedSpace.2
        ((h.2.2.1 S hS).1.some.symm.surjective.connectedSpace
          (h.2.2.1 S hS).1.some.symm.continuous)⟩

omit [T2Space M] [LocallyConnectedSpace M] in
/-- In a manifold without boundary a piece with a complete hyperbolic structure of finite volume
off the boundary has a hyperbolic volume, and conversely. -/
theorem exists_completeStructure_iff (hb : TopManifold.boundary 3 M = ∅) {P : Set M} :
    (∃ S : Hyperbolic.CompleteStructure ↥(P \ TopManifold.boundary 3 M), S.volume < ⊤) ↔
      ∃ v : ℝ, Canon.HasHyperbolicVolume P v := by
  let e : ↥(P \ TopManifold.boundary 3 M) ≃ₜ P := Homeomorph.setCongr (by rw [hb, sdiff_empty])
  constructor
  · rintro ⟨S, hS⟩
    exact ⟨_, (S.hasHyperbolicVolume hS).congr e⟩
  · rintro ⟨v, hv⟩
    obtain ⟨S, hS⟩ :=
      Hyperbolic.CompleteStructure.exists_volume_eq_of_hasHyperbolicVolume (hv.congr e.symm)
    exact ⟨S, hS ▸ ENNReal.ofReal_lt_top⟩

/-- The pieces of a geometric decomposition of an orientable manifold without boundary are
Seifert fibred or have a hyperbolic volume, and not both. -/
theorem IsGeometricDecomposition.forall_piece (h : IsGeometricDecomposition T)
    (hb : TopManifold.boundary 3 M = ∅) (hor : Canon.IsOrientableManifold 3 M) :
    ∀ P ∈ Canon.decompositionPieces T,
      Canon.IsSeifertFibred P ∨ ∃ v : ℝ, Canon.HasHyperbolicVolume P v := by
  intro P hP
  have hopen := isOpen_of_mem_decompositionPieces h.1 (fun S hS => (h.2.2.1 S hS).1) hP
  have hor' := isOrientableManifold_coe_of_isOpen hor hopen (nonempty_of_mem_decompositionPieces hP)
  obtain ⟨x, hx, rfl⟩ := hP
  rcases h.2.2.2 x hx with ⟨⟨F⟩⟩ | ⟨S, hS | ⟨-, y, hy, -⟩⟩
  · exact .inl (F.isSeifertFibred hor')
  · exact .inr ((exists_completeStructure_iff hb).1 ⟨S, hS⟩)
  · rw [hb] at hy
    exact hy.elim

omit [T2Space M] [LocallyConnectedSpace M] in
/-- A Seifert fibred piece has no hyperbolic volume. -/
theorem notMem_hyperbolicPieces {P : Set M} (hP : Canon.IsSeifertFibred P) :
    P ∉ hyperbolicPieces T :=
  fun ⟨_, _, hv⟩ => hv.not_isSeifertFibred hP

omit [T2Space M] [LocallyConnectedSpace M] in
/-- Without boundary the volume is the infimum over the minimal decompositions of the sums over
the pieces with a hyperbolic volume. -/
theorem jsjVolume_eq_iInf (hb : TopManifold.boundary 3 M = ∅) :
    jsjVolume M = ⨅ (T : Set (Set M)) (_ : Minimal IsGeometricDecomposition T),
      ∑' P : hyperbolicPieces T, Hyperbolic.volume ↥P.1 := by
  refine iInf_congr fun T => iInf_congr fun _ => ?_
  refine Eq.trans ?_ ((Equiv.subtypeEquivRight fun P : Set M => and_congr
    (mem_decompositionPieces_iff (T := T) (P := P)).symm (exists_completeStructure_iff hb)).tsum_eq
    (fun P : hyperbolicPieces T => Hyperbolic.volume ↥P.1))
  refine tsum_congr fun P => ?_
  exact congrArg (fun A : Set M => Hyperbolic.volume ↥A) (show P.1 \ TopManifold.boundary 3 M =
    P.1 by simp [hb])

end Manifold3

namespace Canon

variable {M : Type*} [TopologicalSpace M] {v : ℝ}

/-- An incompressible torus of the other part of the library is two-sided and incompressible. -/
theorem IsIncompressibleTorus.toManifold3 {S : Set M} (h : IsIncompressibleTorus S)
    (hM : TopManifold.IsTopologicalManifold 3 M) :
    Manifold3.IsTwoSided S ∧ Manifold3.IsIncompressible S :=
  ⟨h.isTwoSided.toManifold3,
    (Manifold3.IsPi1Injective.isLoopContractible (S := S) h.isPi1Injective
      ).isIncompressible_of_torus hM h.nonempty_homeomorph⟩

variable [T2Space M] [LocallyConnectedSpace M]

/-- A total hyperbolic volume of an orientable manifold without boundary comes with a geometric
decomposition of ours whose sum over the pieces with a hyperbolic volume is that number. -/
theorem HasJSJVolume.exists_geometricDecomposition (h : HasJSJVolume M v)
    (hM : TopManifold.IsTopologicalManifold 3 M) (hb : TopManifold.boundary 3 M = ∅)
    (hor : IsOrientableManifold 3 M) (hor' : Manifold3.IsOrientableManifold M) :
    ∃ T : Set (Set M), Manifold3.IsGeometricDecomposition T ∧
      ∑' P : Manifold3.hyperbolicPieces T, Hyperbolic.volume ↥P.1 = ENNReal.ofReal v := by
  obtain ⟨T, ⟨hT, -⟩, pieces, vol, hp, h₀, h₁, rfl⟩ := h
  have htor := fun S hS => (hT.isIncompressibleTorus S hS).nonempty_homeomorph
  have hopen : ∀ P ∈ decompositionPieces T, IsOpen P := fun P hP =>
    Manifold3.isOpen_of_mem_decompositionPieces hT.finite htor hP
  have hvol : ∀ P ∈ pieces, ¬IsSeifertFibred P → HasHyperbolicVolume P (vol P) := fun P hP hns => by
    refine (h₁ P hP hns).congr ((Homeomorph.setCongr ?_).trans (Homeomorph.Set.univ P))
    exact Manifold3.manifoldInterior_coe_eq_univ hM hb (hopen P (hp ▸ hP))
  refine ⟨T, ⟨hT.finite, hT.pairwiseDisjoint, fun S hS => ⟨htor S hS,
    (hT.isIncompressibleTorus S hS).toManifold3 hM⟩, fun x hx => ?_⟩, ?_⟩
  · have hxP : connectedComponentIn (⋃₀ T)ᶜ x ∈ decompositionPieces T := ⟨x, hx, rfl⟩
    by_cases hs : IsSeifertFibred (connectedComponentIn (⋃₀ T)ᶜ x)
    · obtain ⟨-, F, hF⟩ := hs
      exact .inl (hF.nonempty_seifertFibration (hor'.of_isOpen (hopen _ hxP)))
    · obtain ⟨S, hS⟩ := (Manifold3.exists_completeStructure_iff hb).2
        ⟨_, hvol _ (by rw [← Finset.mem_coe, hp]; exact hxP) hs⟩
      exact .inr ⟨S, .inl hS⟩
  · classical
    have hset : Manifold3.hyperbolicPieces T =
        ↑(pieces.filter fun P : Set M => ¬IsSeifertFibred P) := by
      ext P
      rw [Finset.coe_filter, mem_ofPred_eq, ← Finset.mem_coe, hp]
      refine ⟨fun ⟨hP, w, hw⟩ => ⟨hP, hw.not_isSeifertFibred⟩, fun ⟨hP, hns⟩ => ⟨hP, vol P, ?_⟩⟩
      exact hvol P (by rw [← Finset.mem_coe, hp]; exact hP) hns
    rw [hset, Finset.tsum_subtype' (pieces.filter fun P : Set M => ¬IsSeifertFibred P)
      fun P : Set M => Hyperbolic.volume ↥P, Finset.sum_filter,
      ENNReal.ofReal_sum_of_nonneg fun P hP => ?_]
    · refine Finset.sum_congr rfl fun P hP => ?_
      by_cases hs : IsSeifertFibred P
      · rw [if_neg (not_not.2 hs), h₀ P hP hs, ENNReal.ofReal_zero]
      · rw [if_pos hs]
        have hPp : P ∈ decompositionPieces T := hp ▸ hP
        exact Hyperbolic.volume_eq_ofReal_of_hasHyperbolicVolume
          (Manifold3.isOrientableManifold_coe_of_isOpen hor (hopen P hPp)
            (Manifold3.nonempty_of_mem_decompositionPieces hPp)) (hvol P hP hs)
    · by_cases hs : IsSeifertFibred P
      · rw [h₀ P hP hs]
      · exact (hvol P hP hs).1

end Canon

namespace Manifold3

variable {M : Type*} [TopologicalSpace M]

/-- A family with the properties of a geometric decomposition contains a minimal one. -/
theorem IsGeometricDecomposition.exists_minimal_subset {T : Set (Set M)}
    (h : IsGeometricDecomposition T) :
    ∃ T' ⊆ T, Minimal IsGeometricDecomposition T' := by
  obtain ⟨T', ⟨hle, hT'⟩, hmin⟩ := (h.1.finite_subsets.subset
    (t := {U | U ⊆ T ∧ IsGeometricDecomposition U}) fun U hU => hU.1).exists_minimal
      ⟨T, subset_rfl, h⟩
  exact ⟨T', hle, hT', fun U hU hUT => hmin ⟨hUT.trans hle, hU⟩ hUT⟩

variable [T2Space M] [LocallyConnectedSpace M]

/-- If all geometric decompositions have one sum over the pieces with a hyperbolic volume, a total
hyperbolic volume of an orientable manifold without boundary is its JSJ volume. -/
theorem jsjVolume_eq_of_forall_tsum_eq {v : ℝ} (h : Canon.HasJSJVolume M v)
    (hM : TopManifold.IsTopologicalManifold 3 M) (hb : TopManifold.boundary 3 M = ∅)
    (hor : Canon.IsOrientableManifold 3 M) (hor' : IsOrientableManifold M)
    (hsum : ∀ T T' : Set (Set M), IsGeometricDecomposition T → IsGeometricDecomposition T' →
      ∑' P : hyperbolicPieces T, Hyperbolic.volume ↥P.1 =
        ∑' P : hyperbolicPieces T', Hyperbolic.volume ↥P.1) :
    jsjVolume M = ENNReal.ofReal v := by
  obtain ⟨T, hT, hTv⟩ := h.exists_geometricDecomposition hM hb hor hor'
  obtain ⟨T', -, hT'⟩ := hT.exists_minimal_subset
  rw [jsjVolume_eq_iInf hb]
  refine le_antisymm (iInf₂_le_of_le T' hT' ((hsum T' T hT'.1 hT).trans hTv).le) ?_
  exact le_iInf₂ fun U hU => ((hsum U T hU.1 hT).trans hTv).ge

end Manifold3

end
