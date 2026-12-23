/-
Destabilisation does not raise the total genus of the surface of a link.
-/
import Canon.Other.Proofs.Lemmas.Knot.Virtual.Destabilisation

/-!
# The genus of the surface under destabilisation

The total genus of a closed oriented surface is half of twice the number of its components less its
Euler characteristic.  Cutting along a circle and capping adds two to the Euler characteristic and
makes at most one new component, so it does not raise the total genus.  Hence a link in a thickened
surface has a cellular destabilisation, with the same Gauss diagrams, on a surface of no larger
total genus.

## Main results

* `Checks.VirtualGenus.exists_isCellular_le`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

/-- Cutting along a circle and capping makes at most one new component. -/
theorem SimpleClosedCurve.CutAndCap.card_connectedComponents_le {S : ClosedOrientedManifold 2}
    {γ : SimpleClosedCurve (𝓡 2) S.carrier} (c : γ.CutAndCap) :
    Nat.card (ConnectedComponents c.surface.carrier) ≤
      Nat.card (ConnectedComponents S.carrier) + 1 := by
  classical
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  have he := c.isAnnularBand_band
  have hpos := he.image_prod_subset_compl c.band_core (S := Ioi 0) self_notMem_Ioi
  have hneg := he.image_prod_subset_compl c.band_core (S := Iio 0) self_notMem_Iio
  -- a connected set off the circle goes into one component
  have hcomp : ∀ {A : Set S.carrier}, IsPreconnected A → A ⊆ γ.rangeᶜ → ∀ {x y}, x ∈ A → y ∈ A →
      (c.toFun x : ConnectedComponents c.surface.carrier) = c.toFun y := fun hA hAγ x y hx hy =>
    ConnectedComponents.coe_eq_coe'.2 ((hA.image c.toFun
      (c.contMDiffOn_toFun.continuousOn.mono hAγ)).subset_connectedComponent
        (mem_image_of_mem _ hy) (mem_image_of_mem _ hx))
  let F : Option (ConnectedComponents S.carrier) → ConnectedComponents c.surface.carrier := fun o =>
    o.elim (c.toFun (c.band (0, -1))) fun k =>
      if k = (γ 0 : S.carrier) then c.toFun (c.band (0, 1)) else c.toFun k.out
  have hF : Surjective F := fun k => by
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe k
    obtain ⟨x, hx, hxy⟩ := c.exists_mem_connectedComponent y
    rw [← ConnectedComponents.coe_eq_coe'.2 hxy]
    by_cases hxγ : (x : ConnectedComponents S.carrier) = (γ 0 : S.carrier)
    · obtain ⟨_, ⟨⟨t, s⟩, rfl⟩, hq⟩ := mem_closure_iff.1
        (he.range_subset_closure_connectedComponentIn c.band_core hx
          ⟨γ 0, ConnectedComponents.coe_eq_coe'.1 hxγ.symm, 0, rfl⟩ ⟨0, rfl⟩) _
        he.isLocalDiffeomorph.isOpen_range ⟨(0, 0), c.band_core 0⟩
      have hxq := hcomp isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
        (mem_connectedComponentIn hx) hq
      rw [hxq]
      rcases lt_trichotomy s 0 with hs | rfl | hs
      · exact ⟨none, hcomp (he.isConnected_image_prod isConnected_Iio).isPreconnected hneg
          ⟨(0, -1), ⟨trivial, mem_Iio.2 neg_one_lt_zero⟩, rfl⟩ ⟨(t, s), ⟨trivial, hs⟩, rfl⟩⟩
      · exact absurd ⟨t, (c.band_core t).symm⟩ (connectedComponentIn_subset _ _ hq)
      · exact ⟨some (γ 0 : S.carrier), (if_pos rfl).trans
          (hcomp (he.isConnected_image_prod isConnected_Ioi).isPreconnected hpos
            ⟨(0, 1), ⟨trivial, mem_Ioi.2 one_pos⟩, rfl⟩ ⟨(t, s), ⟨trivial, hs⟩, rfl⟩)⟩
    · have hx' : (Quotient.out (x : ConnectedComponents S.carrier)) ∈ connectedComponent x :=
        ConnectedComponents.coe_eq_coe'.1 (Quotient.out_eq _)
      refine ⟨some x, (if_neg hxγ).trans (hcomp isPreconnected_connectedComponent ?_ hx'
        mem_connectedComponent)⟩
      rintro _ hz ⟨t, rfl⟩
      exact hxγ ((ConnectedComponents.coe_eq_coe'.2 hz).symm.trans
        (ConnectedComponents.coe_eq_coe'.2 ((isPreconnected_range
          γ.contMDiff_toFun.continuous).subset_connectedComponent ⟨0, rfl⟩ ⟨t, rfl⟩)))
  have : Finite (ConnectedComponents S.carrier) := inferInstance
  exact (Nat.card_le_card_of_surjective F hF).trans_eq Finite.card_option

end Canon

namespace Checks.VirtualGenus

open Canon

/-- A link in a thickened surface that is not cellular has a destabilisation with the same Gauss
diagrams on a surface of no larger total genus. -/
theorem exists_isDestabilisation_le (L : LinkInThickenedSurface) (h : ¬L.link.IsCellular) :
    ∃ L' : LinkInThickenedSurface, L.IsDestabilisation L' ∧
      (∀ G : Canon.GaussDiagram, G.IsGaussDiagramOf L.link → G.IsGaussDiagramOf L'.link) ∧
      2 * (Nat.card (ConnectedComponents L'.surface.carrier) : ℤ) - L'.eulerChar ≤
        2 * (Nat.card (ConnectedComponents L.surface.carrier) : ℤ) - L.eulerChar := by
  simp only [SurfaceLink.IsCellular, not_forall] at h
  obtain ⟨x, hx, hno⟩ := h
  obtain ⟨γ, hγ, hreach⟩ := (plane_or_curve_of_region L.link.isCompact_shadowImage.isClosed
    L.connectedComponent_inter_shadowImage_nonempty hx).resolve_left hno
  obtain ⟨c⟩ := γ.nonempty_cutAndCap
  have hmeet : ∀ z ∉ γ.range, ∃ i t, L.link.shadow i t ∈ connectedComponentIn γ.rangeᶜ z :=
    fun z hz => by
      obtain ⟨_, hw, hwZ⟩ := hreach z hz
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hwZ
      exact ⟨i, t, hw⟩
  have hd := L.isDestabilisation_cutAndCap c hγ hmeet
  refine ⟨_, hd, fun _ hG => c.isGaussDiagramOf_link hγ hG, ?_⟩
  have hχ := (L.cutAndCap c hγ hmeet).hasEulerChar_eulerChar.unique
    (hd.hasEulerChar_add_two L.hasEulerChar_eulerChar)
  have hcard := c.card_connectedComponents_le
  have hcard' : Nat.card (ConnectedComponents (L.cutAndCap c hγ hmeet).surface.carrier) ≤
      Nat.card (ConnectedComponents L.surface.carrier) + 1 := hcard
  omega

/-- Every link in a thickened surface is stably equivalent to a cellular one with the same Gauss
diagrams on a surface of no larger total genus. -/
theorem exists_isCellular_le (L : LinkInThickenedSurface) :
    ∃ L₀ : LinkInThickenedSurface, L₀.link.IsCellular ∧ L.IsStablyEquivalent L₀ ∧
      (∀ G : Canon.GaussDiagram, G.IsGaussDiagramOf L.link → G.IsGaussDiagramOf L₀.link) ∧
      2 * (Nat.card (ConnectedComponents L₀.surface.carrier) : ℤ) - L₀.eulerChar ≤
        2 * (Nat.card (ConnectedComponents L.surface.carrier) : ℤ) - L.eulerChar := by
  induction hn : L.descent using Nat.strong_induction_on generalizing L with | _ n ih =>
  by_cases hc : L.link.IsCellular
  · exact ⟨L, hc, .refl _, fun _ hG => hG, le_rfl⟩
  obtain ⟨L₁, hd, hG₁, hle₁⟩ := exists_isDestabilisation_le L hc
  obtain ⟨L₀, hc₀, hs, hG₀, hle₀⟩ := ih _ (hn ▸ hd.descent_lt) L₁ rfl
  exact ⟨L₀, hc₀, .trans _ _ _ (.rel _ _ (.inr (.inr hd))) hs, fun G hG => hG₀ G (hG₁ G hG),
    hle₀.trans hle₁⟩

end Checks.VirtualGenus

end
