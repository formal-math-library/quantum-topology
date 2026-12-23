/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.FreeTriangles
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.FreeFace
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.Paste
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.Bordism
import Canon.Lemmas.Manifold.FundamentalCycleMaps
import Canon.Lemmas.Manifold.RealFundamentalClass.Basic
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.EndRim
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.FreeFaces
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.GluedCells

/-!
# The signs at a free triangle

A triangle of the outgoing end of one bordism and its image on the incoming end of another, along
an orientation preserving diffeomorphism, are left by oriented systems on the two sides in
opposite directions: near it the boundary of the first chain is a fundamental cycle of the end,
and that of the second is the negative of one.  Two oriented systems of one bordism leave a free
triangle that they share in the same direction.

## Main results

* `FieldTheoryResults.Orbifold.outgoing_eq_not_of_seam`: the opposite signs for two bordisms.
* `FieldTheoryResults.Orbifold.outgoing_eq_of_faceMapping`: the sign of a shared free triangle.
* `FieldTheoryResults.RimSystem.outgoing_eq_not_of_faceMapping`: the same for two X-cobordisms.
-/

open Function Set AlgebraicTopology HQFT
open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT
open scoped Manifold ContDiff

universe v'

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {P Q P' Q' : BordismB.ClosedOrientedManifold 2} {V : BordismB P Q} {V' : BordismB P' Q'}
  {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}
  {R : TetraSystem V'.carrier ((𝓡∂ (2 + 1)).boundary V'.carrier)}

/-- **Opposite signs at a seam of two bordisms.** -/
theorem outgoing_eq_not_of_seam (hT : T.IsOriented V.orientation) (hR : R.IsOriented V'.orientation)
    (φ : Q.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ P'.carrier)
    (hφ : ∀ {c : singularChain Q.carrier 2}, Manifold.IsFundamentalCycle Q.orientation c →
      Manifold.IsFundamentalCycle P'.orientation
        (singularChainPush 2 ⟨φ, φ.continuous⟩ c))
    {a : Fin T.card × Fin 4} {b : Fin R.card × Fin 4} (ha : T.mate a = none)
    (hb : R.mate b = none) (t : C(stdSimplex ℝ (Fin 3), Q.carrier))
    (e₀ : ∀ q, T.triangle a q = V.outEnd (t q))
    (e₁ : ∀ q, R.triangle b q = V'.inEnd (φ (t q))) :
    T.outgoing a = !R.outgoing b := by
  classical
  obtain ⟨y, y', -, hy', hD⟩ := V.exists_isFundamentalCycle_ends hT
  obtain ⟨z, z', hz, -, hD'⟩ := V'.exists_isFundamentalCycle_ends hR
  obtain ⟨q, hq, -⟩ := exists_card_zero_le_one a.2
  let ψ : C(Q.carrier, P'.carrier) := ⟨φ, φ.continuous⟩
  have h₁ := RimSystem.homologousRel_of_free_triangle T ha (j := V.outEnd) (j' := V.inEnd)
    (e := 1) (y := y') (y' := -y) V.isClosedEmbedding_outCollar_zero.injective
    (fun s s' h => V.inCollar_ne_outCollar _ _ h.symm)
    (by rw [hD, one_smul, map_neg, sub_eq_add_neg]) e₀ hq
  have h₂ := RimSystem.homologousRel_of_free_triangle R hb (j := V'.inEnd) (j' := V'.outEnd)
    (e := -1) (y := z) (y' := z') (t := ψ.comp t) V'.isClosedEmbedding_inCollar_zero.injective
    (fun s s' h => V'.inCollar_ne_outCollar _ _ h)
    (by rw [hD', neg_one_zsmul]; exact sub_eq_neg_add _ _) e₁
    (card_zero_map_succAbove hq b.2).1
  rw [← singularChainPush_single_ofMap] at h₂
  have hxi : (𝓡 2).IsInteriorPoint (φ (t q)) := BoundarylessManifold.isInteriorPoint
  have h₁' : HomologousRel {φ (t q)}ᶜ
      ((if T.outgoing a then (1 : ℤ) else -1) •
        singularChainPush 2 ψ (Finsupp.single (SingularSimplex.ofMap t) 1))
      ((1 : ℤ) • singularChainPush 2 ψ y') := by
    obtain ⟨w, u, hu, hw⟩ := h₁
    refine ⟨singularChainPush 3 ψ w, singularChainPush 2 ψ u,
      singularChainPush_mem_singularChainsIn 2 ψ ?_ hu, ?_⟩
    · exact fun p hp hpx => hp (φ.injective hpx)
    · rw [singularChainBoundary_singularChainPush, hw, map_sub, map_sub, map_smul, map_smul]
  have hy₁ := hφ hy'
  have hyz : HomologousRel {φ (t q)}ᶜ (singularChainPush 2 ψ y') z :=
    Manifold.IsLocalCycleAt.homologousRel hz.1 hxi (hy₁.2.2 _ hxi) (hz.2.2 _ hxi)
  by_contra hne
  have hsame : T.outgoing a = R.outgoing b := by
    revert hne
    cases T.outgoing a <;> cases R.outgoing b <;> simp
  rw [hsame, one_smul] at h₁'
  have h₃ : HomologousRel {φ (t q)}ᶜ z ((-1 : ℤ) • z) := (h₁'.trans hyz).symm.trans h₂
  refine Manifold.IsLocalCycleAt.zsmul_not_homologousRel_zero (d := 1)
    finrank_euclideanSpace_fin hxi (hz.2.2 _ hxi) (two_ne_zero (α := ℤ)) ?_
  have h₄ := h₃.add (HomologousRel.refl {φ (t q)}ᶜ z)
  rwa [neg_one_zsmul, neg_add_cancel, ← two_zsmul] at h₄

/-- Two oriented systems leave a free triangle of one end in the same direction. -/
theorem outgoing_eq_of_end {S S' : BordismB.ClosedOrientedManifold 2}
    {R : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)} {j : C(S.carrier, V.carrier)}
    (hj : Topology.IsEmbedding j) {j' : C(S'.carrier, V.carrier)} (hdisj : ∀ a b, j a ≠ j' b)
    {e : ℤ} (he : e ≠ 0) {y z : singularChain S.carrier 2} {y' z' : singularChain S'.carrier 2}
    (hy : Manifold.IsFundamentalCycle S.orientation y)
    (hz : Manifold.IsFundamentalCycle S.orientation z)
    (hD : singularChainBoundary V.carrier 3 T.chain =
      e • singularChainPush 2 j y + singularChainPush 2 j' y')
    (hD' : singularChainBoundary V.carrier 3 R.chain =
      e • singularChainPush 2 j z + singularChainPush 2 j' z')
    {a : Fin T.card × Fin 4} {b : Fin R.card × Fin 4} (ha : T.mate a = none)
    (hb : R.mate b = none) (h : T.triangle a = R.triangle b)
    (hr : range (T.triangle a) ⊆ range j) : T.outgoing a = R.outgoing b := by
  obtain ⟨q, hq, -⟩ := exists_card_zero_le_one a.2
  let t : C(stdSimplex ℝ (Fin 3), S.carrier) :=
    ⟨fun w => hj.toHomeomorph.symm ⟨T.triangle a w, hr ⟨w, rfl⟩⟩, by fun_prop⟩
  have ht : ∀ w, T.triangle a w = j (t w) := fun w =>
    (congrArg Subtype.val (hj.toHomeomorph.apply_symm_apply ⟨T.triangle a w, hr ⟨w, rfl⟩⟩)).symm
  have h₁ := RimSystem.homologousRel_of_free_triangle T ha hj.injective hdisj hD ht hq
  have h₂ := RimSystem.homologousRel_of_free_triangle R hb hj.injective hdisj hD'
    (fun w => (congrArg (· w) h).symm.trans (ht w)) (card_zero_map_succAbove hq b.2).1
  have hxi : (𝓡 2).IsInteriorPoint (t q) := BoundarylessManifold.isInteriorPoint
  have hyz : HomologousRel {t q}ᶜ y z :=
    Manifold.IsLocalCycleAt.homologousRel hy.1 hxi (hy.2.2 _ hxi) (hz.2.2 _ hxi)
  by_contra hne
  have hneg : (if R.outgoing b then (1 : ℤ) else -1) = -(if T.outgoing a then (1 : ℤ) else -1) := by
    revert hne
    cases T.outgoing a <;> cases R.outgoing b <;> simp
  rw [hneg, neg_smul, ← neg_one_zsmul] at h₂
  refine Manifold.IsLocalCycleAt.zsmul_not_homologousRel_zero (d := 1)
    finrank_euclideanSpace_fin hxi (hz.2.2 _ hxi) (mul_ne_zero (two_ne_zero (α := ℤ)) he) ?_
  have h₃ := (h₂.symm.trans (h₁.zsmul (-1))).trans ((hyz.zsmul e).zsmul (-1))
  have h₄ := h₃.add (HomologousRel.refl {t q}ᶜ (e • z))
  rwa [neg_one_zsmul, neg_add_cancel, ← two_zsmul, smul_smul] at h₄

/-- **The sign of a shared free triangle.**  Two oriented systems of a bordism leave it in the same
direction. -/
theorem outgoing_eq_of_faceMapping {R : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}
    (hT : T.IsOriented V.orientation) (hR : R.IsOriented V.orientation) {a : Fin T.card × Fin 4}
    {b : Fin R.card × Fin 4} (ha : T.mate a = none) (hb : R.mate b = none)
    (e : faceMapping T a = faceMapping R b) : T.outgoing a = R.outgoing b := by
  obtain ⟨y, y', hy, hy', hD⟩ := V.exists_isFundamentalCycle_ends hT
  obtain ⟨z, z', hz, hz', hD'⟩ := V.exists_isFundamentalCycle_ends hR
  have h : T.triangle a = R.triangle b := ContinuousMap.ext (congrFun e)
  have hdisj : ∀ s s', V.inEnd s ≠ V.outEnd s' := fun _ _ => V.inCollar_ne_outCollar _ _
  have hsub : range (T.triangle a) ⊆ range V.inEnd ∪ range V.outEnd := by
    rintro _ ⟨w, rfl⟩
    obtain ⟨s | s, hs⟩ := (Set.ext_iff.1 (range_endsMap V) _).2
      (T.free_face_mem (isClosed_boundary_bordism V) ha w)
    exacts [.inl ⟨s, hs⟩, .inr ⟨s, hs⟩]
  rcases isPreconnected_iff_subset_of_disjoint_closed.1
    (isPreconnected_range (T.triangle a).continuous) _ _
    V.isClosedEmbedding_inCollar_zero.isClosed_range
    V.isClosedEmbedding_outCollar_zero.isClosed_range hsub
    (eq_empty_iff_forall_notMem.2 fun _ ⟨_, ⟨s, hs⟩, ⟨s', hs'⟩⟩ => hdisj s s' (hs.trans hs'.symm))
    with hr | hr
  · exact outgoing_eq_of_end V.isClosedEmbedding_inCollar_zero.isEmbedding hdisj
      (by decide : (-1 : ℤ) ≠ 0) hy hz (by rw [hD, neg_one_zsmul]; exact sub_eq_neg_add _ _)
      (by rw [hD', neg_one_zsmul]; exact sub_eq_neg_add _ _) ha hb h hr
  · exact outgoing_eq_of_end V.isClosedEmbedding_outCollar_zero.isEmbedding
      (fun s s' h => hdisj s' s h.symm) one_ne_zero (y' := -y) (z' := -z) hy' hz'
      (by rw [hD, one_smul, map_neg, sub_eq_add_neg])
      (by rw [hD', one_smul, map_neg, sub_eq_add_neg]) ha hb h hr

end FieldTheoryResults.Orbifold

namespace FieldTheoryResults.RimSystem

variable {X : Type v'} [TopologicalSpace X] {x : X} {W₀ W₁ : XCobordism.{0} X x 2}
  {T : TetraSystem W₀.W ((𝓡∂ 3).boundary W₀.W)} {R : TetraSystem W₁.W ((𝓡∂ 3).boundary W₁.W)}

/-- **Opposite signs at a seam.** -/
theorem outgoing_eq_not_of_faceMapping (f : W₀.xBase₁.XHomeomorph W₁.xBase₀)
    (hT : T.IsOriented W₀.orientation.toOrientation)
    (hR : R.IsOriented W₁.orientation.toOrientation) {a : Fin T.card × Fin 4}
    {b : Fin R.card × Fin 4} (ha : T.mate a = none) (hb : R.mate b = none)
    (t : C(stdSimplex ℝ (Fin 3), W₀.xBase₁.M))
    (e₀ : Orbifold.faceMapping T a = W₀.incl₁ ∘ t)
    (e₁ : Orbifold.faceMapping R b = W₁.incl₀ ∘ f.toDiffeomorph ∘ t) :
    T.outgoing a = !R.outgoing b :=
  Orbifold.outgoing_eq_not_of_seam (V := cobordismBordism W₀) (V' := cobordismBordism W₁) hT hR
    f.toDiffeomorph
    (fun hc => hc.push_diffeomorph f.toDiffeomorph
      ((ManifoldOrientation.isPreserving_iff_preservesAt _ _).1 f.isPreserving))
    ha hb t (fun q => (congrFun e₀ q).trans (cobordismBordism_outCollar W₀ _).symm)
    (fun q => (congrFun e₁ q).trans (cobordismBordism_inCollar W₁ _).symm)

end FieldTheoryResults.RimSystem

end
