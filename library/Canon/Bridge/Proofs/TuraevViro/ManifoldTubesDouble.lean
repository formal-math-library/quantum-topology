/-
The double of the exterior of tubes in a closed oriented 3-manifold as a glued bordism.
-/
import Canon.Bridge.Proofs.TuraevViro.Double
import Canon.Bridge.Proofs.TuraevViro.ManifoldTubesExterior
import Canon.Bridge.Proofs.TuraevViro.TubesStretching
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.ClosedSides

/-!
# The double of the exterior of tubes in a closed oriented 3-manifold

The exterior of framed tubes in a closed oriented 3-manifold, read as a bordism out of their tori
and glued to itself reversed, is as a closed oriented manifold the double of the space outside the
open unit tubes.  Nothing need be connected: away from the seam both copies are included by local
diffeomorphisms, the first reversing and the second preserving orientation.

## Main results

* `Canon.TubeExterior.exists_isDouble_closedTubesExterior`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.TubeExterior

variable {k : ℕ} [Nonempty (Fin k)] {M : ClosedOrientedManifold 3}
  {t : Fin k → Circle × ℂ → M.carrier}

/-- **The double of the exterior of tubes in a closed oriented manifold.**  The exterior as a
bordism out of the tori, composed with its reverse, is as a closed oriented manifold a double of
the space outside the open unit tubes with the orientation of the manifold. -/
theorem exists_isDouble_closedTubesExterior (h : IsFramedLinkTubes M.orientation t) :
    CompactSpace ↥(⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ ∧
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 3) ↥(⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ)
      (_ : IsManifold (𝓡∂ 3) ∞ ↥(⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ)
      (o : ManifoldOrientation (𝓡∂ 3) ↥(⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ)
      (N : ClosedOrientedManifold 3)
      (κ : N.carrier ≃ₘ^∞⟮𝓡 3, collarModel 2⟯ ((closedTubesExterior h).reverse.comp
        (closedTubesExterior h).reverse.reverse).carrier),
      IsOrientationPreserving N.orientation ((closedTubesExterior h).reverse.comp
        (closedTubesExterior h).reverse.reverse).orientation κ ∧
      IsDouble o N.orientation := by
  set B := closedTubesExterior h
  set G := B.reverse.gluing B.reverse.reverse
  obtain ⟨hcomp, cs, hM, o, hval, hpos, hbd⟩ := h.exists_oriented_exterior
  obtain ⟨N, κ, hκ⟩ :=
    (B.reverse.comp B.reverse.reverse).exists_closedOrientedManifold_diffeomorph
  refine ⟨hcomp, cs, hM, o, N, κ, hκ, ?_⟩
  obtain ⟨σ, hσ⟩ := exists_homeomorph_closedTubesExterior h
  have hedge : ∀ a : B.carrier,
      σ a ∈ (𝓡∂ 3).boundary ↥(⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ ↔ ∃ y, B.inCollar (y, 0) = a :=
    fun a => by
      rw [hbd, hσ]
      exact tubesStretching_mem_torus_iff h a
  have hseam : ∀ a b : B.carrier, G.inl a = G.inr b ↔
      a = b ∧ σ a ∈ (𝓡∂ 3).boundary ↥(⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ := fun a b => by
    rw [hbd, hσ]
    exact inl_eq_inr_iff_mem_torus h a b
  let g₁ : ↥(⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ → N.carrier := fun z => κ.symm (G.inl (σ.symm z))
  let g₂ : ↥(⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ → N.carrier := fun z => κ.symm (G.inr (σ.symm z))
  have h₁ : IsClosedEmbedding g₁ :=
    (κ.symm.continuous.comp (G.continuous_inl.comp σ.symm.continuous)).isClosedEmbedding
      (κ.symm.injective.comp (G.inl_injective.comp σ.symm.injective))
  have h₂ : IsClosedEmbedding g₂ :=
    (κ.symm.continuous.comp (G.continuous_inr.comp σ.symm.continuous)).isClosedEmbedding
      (κ.symm.injective.comp (G.inr_injective.comp σ.symm.injective))
  have heq : ∀ z z', g₂ z = g₁ z' ↔
      z = z' ∧ z ∈ (𝓡∂ 3).boundary ↥(⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ := fun z z' => by
    refine (eq_comm.trans (κ.symm.injective.eq_iff.trans (hseam _ _))).trans ?_
    rw [σ.symm.injective.eq_iff, σ.apply_symm_apply]
    exact ⟨fun ⟨e, hz⟩ => ⟨e.symm, e ▸ hz⟩, fun ⟨e, hz⟩ => ⟨e.symm, e ▸ hz⟩⟩
  -- at an interior point the stretching is a positive local diffeomorphism
  have hlocal : ∀ x, (𝓡∂ 3).IsInteriorPoint x →
      ∃ (F : M.carrier → B.carrier), MDifferentiableAt (𝓡 3) (collarModel 2) F x.1 ∧
        PreservesOrientationAt M.orientation B.orientation F x.1 ∧
        F x.1 = σ.symm x ∧ (σ.symm x ∉ range fun y => B.inCollar (y, 0)) ∧
        (fun z => σ.symm z) =ᶠ[𝓝 x] F ∘ Subtype.val := fun x hx => by
    have hny : σ.symm x ∉ range fun y => B.inCollar (y, 0) := fun ⟨y, hy⟩ => by
      have hb := (hedge (σ.symm x)).2 ⟨y, hy⟩
      rw [σ.apply_symm_apply] at hb
      exact (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 hb hx
    have hint : σ.symm x ∈ (collarModel 2).interior B.carrier := by
      rw [← ModelWithCorners.compl_boundary, B.boundary_eq, mem_compl_iff]
      rintro (⟨⟨y, s⟩, hs, hy⟩ | ⟨⟨y, -⟩, -, -⟩)
      · obtain rfl : s = 0 := hs
        exact hny ⟨y, hy⟩
      · exact isEmptyElim y
    obtain ⟨hd, ho⟩ :=
      isLocalDiffeomorphAt_and_preservesOrientationAt_tubesStretching h hint
    have hdd := hd.mdifferentiableAt (by simp)
    obtain ⟨Φ, hy, hΦ⟩ := hd
    have hxv : tubesStretching h (σ.symm x) = x.1 :=
      (hσ _).symm.trans (congrArg Subtype.val (σ.apply_symm_apply x))
    have hxt : x.1 ∈ Φ.target := hxv ▸ (hΦ hy).symm ▸ Φ.map_source hy
    have hFx : Φ.invFun x.1 = σ.symm x := by
      rw [← hxv, hΦ hy]
      exact Φ.left_inv hy
    have hFd : MDifferentiableAt (𝓡 3) (collarModel 2) Φ.invFun x.1 :=
      (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hxt)).mdifferentiableAt (by simp)
    have hid : tubesStretching h ∘ Φ.invFun =ᶠ[𝓝 x.1] id := by
      filter_upwards [Φ.open_target.mem_nhds hxt] with z hz
      exact (hΦ (Φ.map_target hz)).trans (Φ.right_inv hz)
    refine ⟨Φ.invFun, hFd, ?_, hFx, hny, ?_⟩
    · exact PreservesOrientationAt.of_comp_left (hFx.symm ▸ ho)
        ((preservesOrientationAt_id x.1).congr hid) (hFx.symm ▸ hdd) hFd
    · filter_upwards [(Φ.open_target.preimage continuous_subtype_val).mem_nhds hxt] with z hz
      refine σ.injective ((σ.apply_symm_apply z).trans (Subtype.ext ?_))
      rw [hσ]
      exact ((hΦ (Φ.map_target hz)).trans (Φ.right_inv hz)).symm
  have hκs : ∀ w, MDifferentiableAt (collarModel 2) (𝓡 3) κ.symm w :=
    fun w => κ.symm.mdifferentiable (by simp) w
  have hvd : ∀ x, MDifferentiableAt (𝓡∂ 3) (𝓡 3)
      (Subtype.val : ↥(⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ → M.carrier) x :=
    fun x => hval.mdifferentiableAt (by simp)
  refine ⟨g₂, g₁, h₂, h₁, isTopologicallyOrientationPreserving_of_interior h₂.continuous
    fun x hx => ?_, isTopologicallyOrientationPreserving_of_interior h₁.continuous fun x hx => ?_,
    ?_, ?_, fun x hx => (heq x x).2 ⟨rfl, hx⟩⟩
  · obtain ⟨F, hF, hFo, hFx, hny, he⟩ := hlocal x hx
    have haway : σ.symm x ∈ G.away₂ := hny
    have hin := (G.isLocalDiffeomorphAt_inr haway).mdifferentiableAt (by simp)
    have hgF : MDifferentiableAt (𝓡 3) (𝓡 3) (κ.symm ∘ G.inr ∘ F) x.1 :=
      (hκs _).comp _ ((hFx.symm ▸ hin).comp _ hF)
    have hev : g₂ =ᶠ[𝓝 x] (κ.symm ∘ G.inr ∘ F) ∘ Subtype.val :=
      he.mono fun z hz => congrArg (fun v => κ.symm (G.inr v)) hz
    refine ⟨(hgF.comp x (hvd x)).congr_of_eventuallyEq hev, ?_⟩
    refine PreservesOrientationAt.congr (PreservesOrientationAt.comp ?_ (hpos x) hgF (hvd x)) hev
    refine PreservesOrientationAt.comp (hκ.symm_diffeomorph _) ?_ (hκs _)
      ((hFx.symm ▸ hin).comp _ hF)
    refine PreservesOrientationAt.comp (o' := B.orientation) ?_ hFo (hFx.symm ▸ hin) hF
    rw [hFx, ← neg_neg B.orientation]
    exact G.preservesOrientationAt_inr
      (hc₁ := B.reverse.isOrientationPreserving_gluing₁ B.reverse.reverse)
      (hc₂ := B.reverse.isOrientationReversing_gluing₂ B.reverse.reverse) haway
  · obtain ⟨F, hF, hFo, hFx, hny, he⟩ := hlocal x hx
    have haway : σ.symm x ∈ G.away₁ := hny
    have hin := (G.isLocalDiffeomorphAt_inl haway).mdifferentiableAt (by simp)
    have hgF : MDifferentiableAt (𝓡 3) (𝓡 3) (κ.symm ∘ G.inl ∘ F) x.1 :=
      (hκs _).comp _ ((hFx.symm ▸ hin).comp _ hF)
    have hev : g₁ =ᶠ[𝓝 x] (κ.symm ∘ G.inl ∘ F) ∘ Subtype.val :=
      he.mono fun z hz => congrArg (fun v => κ.symm (G.inl v)) hz
    refine ⟨(hgF.comp x (hvd x)).congr_of_eventuallyEq hev, ?_⟩
    refine PreservesOrientationAt.congr (PreservesOrientationAt.comp (o' := -M.orientation) ?_
      (isOrientationPreserving_neg_neg_iff.2 hpos x) hgF (hvd x)) hev
    refine PreservesOrientationAt.comp (hκ.symm_diffeomorph _) ?_ (hκs _)
      ((hFx.symm ▸ hin).comp _ hF)
    refine PreservesOrientationAt.comp (o' := -B.orientation) ?_
      (preservesOrientation_neg_iff.2 hFo) (hFx.symm ▸ hin) hF
    rw [hFx]
    exact G.preservesOrientationAt_inl
      (hc₁ := B.reverse.isOrientationPreserving_gluing₁ B.reverse.reverse)
      (hc₂ := B.reverse.isOrientationReversing_gluing₂ B.reverse.reverse) haway
  · refine eq_univ_of_forall fun z => ?_
    rcases G.exists_inl_or_inr (κ z) with ⟨w, hw⟩ | ⟨w, hw⟩
    · exact .inr ⟨σ w, ((congrArg (fun v => κ.symm (G.inl v)) (σ.symm_apply_apply w)).trans
        (congrArg κ.symm hw)).trans (κ.symm_apply_apply z)⟩
    · exact .inl ⟨σ w, ((congrArg (fun v => κ.symm (G.inr v)) (σ.symm_apply_apply w)).trans
        (congrArg κ.symm hw)).trans (κ.symm_apply_apply z)⟩
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨x, rfl⟩, y, hy⟩
      exact mem_image_of_mem _ ((heq x y).1 hy.symm).2
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨mem_range_self x, x, ((heq x x).2 ⟨rfl, hx⟩).symm⟩

end Canon.TubeExterior

end
