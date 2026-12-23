/-
One model serves all networks of a prescription.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.BoundaryStandard
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.BulkStandard
import Canon.DefectTQFT.Proofs.FRS.NormalForm.NormalModel
import Canon.DefectTQFT.Proofs.FRS.NormalForm.StarCoupons

/-!
# The normal form

Every network of a prescription has the vectors of a normal one: its bulk insertions are standard
in fixed discs, it has a fixed figure near the boundary and its other coupons are stars.  So one
model serves all networks of the prescription.

## Main results

* `DefectTQFT.FRS.exists_model`: the model.

## See more

* J. Fjelstad, J. Fuchs, I. Runkel, C. Schweigert, *TFT construction of RCFT correlators V*,
  Section 4.
-/

open CategoryTheory MonoidalCategory Set Filter DGGPR
open scoped ContDiff Manifold Topology

noncomputable section

universe v

namespace DefectTQFT.FRS

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} (Z : RTTheory k θ d)
  (hθ : TensorCat.IsModular k θ) (hd : d ^ 2 = TensorCat.premodularDim k θ)
  {A : C} [FrobeniusObj A] {X : WorldSheet k A}

include hθ hd in
/-- **One model serves all networks of the prescription**: each has the vectors of a tidy network
in the region, drawn in the model with straight cuts along a net with plane faces.  Its zones are
discs in frames at the insertions, which lie deeper than its collar, in which its reference is in
the region and shows the fragments with the bend pushed down as soon as a network of the
prescription is carried. -/
theorem exists_model (D : Double X) :
    ∃ (F : ∀ b, BulkFrame X b) (m a : X.Bulk → ℝ) (h₀ : IsColumnData D F m a) (P : Model D),
      (∀ b, P.zone b = (F b).insertionDisc.shrink (29 / 10) (F b).insertionRadius_bound.1
        (F b).insertionRadius_bound.2.le) ∧
      (∀ b, ∀ x ∈ (P.zone b).carrier, P.push =ᶠ[𝓝 x] id) ∧
      (∀ b, ∀ x ∈ (F b).insertionDisc.carrier, 1 < P.depth x) ∧
      (∀ (N : Network X) (M : DecoratedCobordism DecoratedSurface.empty D.surface),
        N.IsFRS D → IsCarried D N M →
          P.ref.IsInRegion D ∧
            Network.AgreeOn D.height P.ref (fragmentModel isBend_slitBend h₀) P.zones) ∧
      ∀ (N : Network X) (M : DecoratedCobordism DecoratedSurface.empty D.surface),
        N.IsFRS D → IsCarried D N M →
        ∃ (G V E : Set X.carrier) (disc : X.carrier → Net.Disc X.carrier) (K : Network X),
          Net.IsNet G ∧ markSet X ⊆ G ∧
          (∀ x ∉ G, Nonempty (connectedComponentIn Gᶜ x ≃ₜ ℝ × ℝ)) ∧
          IsDrawnAlong P G V E disc K ∧ P.IsTidy K ∧ P.HasStraightCuts G disc K ∧
          K.IsInRegion D ∧ HaveEqualVectors Z.map Z.unit D N K := by
  obtain ⟨F, m, a, h₀, -, hTc⟩ :=
    exists_bulkStandard Z hθ hd D (fun _ => univ) fun _ => Filter.univ_mem
  set W : X.Bulk → Net.Disc X.carrier := fun b => (F b).insertionDisc
  have hr : ∀ b, 0 < (29 / 10 : ℝ) ∧ (29 / 10 : ℝ) < (W b).radius := fun b =>
    (F b).insertionRadius_bound
  obtain ⟨c, hc⟩ := exists_collar_around (W := W) h₀.isInsertionDiscs
  obtain ⟨Tb, hTb⟩ := exists_boundaryStandard Z (D := D) (W := W) c.isCollar
    fun b x hx => (hc b x hx).1
  obtain ⟨P, hP, hdeep, hzone, hregion, hdrawn⟩ := exists_model_of_normal D h₀.isInsertionDiscs hc
    (r := fun _ => 29 / 10) hr Tb (fragmentModel isBend_slitBend h₀)
  have hzones : P.zones ⊆ ⋃ b, (W b).openPart := iUnion_mono fun b x hx => by
    rw [hzone] at hx
    exact ⟨hx.1, (Metric.mem_ball.1 hx.2).trans_le (hr b).2.le⟩
  have hZ : P.zones = ⋃ b, ((W b).shrink (29 / 10) (hr b).1 (hr b).2.le).openPart :=
    iUnion_congr fun b => by rw [hzone]
  have key : ∀ (N : Network X) (M : DecoratedCobordism DecoratedSurface.empty D.surface),
      N.IsFRS D → IsCarried D N M →
      ∃ (G V E : Set X.carrier) (disc : X.carrier → Net.Disc X.carrier) (K : Network X),
        Net.IsNet G ∧ markSet X ⊆ G ∧
        (∀ x ∉ G, Nonempty (connectedComponentIn Gᶜ x ≃ₜ ℝ × ℝ)) ∧
        IsDrawnAlong P G V E disc K ∧ P.IsTidy K ∧ P.HasStraightCuts G disc K ∧
        K.IsInRegion D ∧ HaveEqualVectors Z.map Z.unit D N K ∧
        Network.AgreeOn D.height K (fragmentModel isBend_slitBend h₀) P.zones ∧
        P.ref.IsInRegion D := by
    intro N M hN hM
    obtain ⟨N₂, depth, proj, h₂, hx₂, e₂, a₂⟩ := hTc N M hN hM
    obtain ⟨M₂, hM₂⟩ := e₂.carried_iff.1 ⟨M, hM⟩
    obtain ⟨N₃, h₃, hl₃, e₃, hh₃, ab₃, ai₃, hx₃⟩ := hTb N₂ M₂ depth proj h₂ hM₂
    obtain ⟨N₄, U, h₄, hl₄, hU, e₄, a₄, hx₄⟩ := exists_starCoupons Z h₃ hl₃ hh₃
    have hag : Network.AgreeOn D.height N₄ (fragmentModel isBend_slitBend h₀) P.zones :=
      ((a₄.mono (hzones.trans subset_union_right)).trans (ai₃.mono hzones)).trans
        (a₂.mono hzones)
    obtain ⟨G, V, E, disc, hG, hmark, hfaces, hd', ht, hcuts⟩ := hdrawn N₄ h₄ hl₄ U hU
      (hx₄ _ (hx₃ _ hx₂)) ((a₄.mono subset_union_left).trans ab₃) (hZ ▸ hag)
    exact ⟨G, V, E, disc, N₄, hG, hmark, hfaces, hd', ht, hcuts, h₄.region,
      (e₂.trans e₃).trans e₄, hag,
      hregion N₄ h₄.region ((a₄.mono subset_union_left).trans ab₃) (hZ ▸ hag)⟩
  refine ⟨F, m, a, h₀, P, hzone, hP, hdeep, fun N M hN hM => ?_, fun N M hN hM => ?_⟩
  · obtain ⟨G, V, E, disc, K, -, -, -, hK, -, -, -, -, hag, href⟩ := key N M hN hM
    exact ⟨href, (hK.agree.mono fun x hx => Or.inr hx).symm.trans hag⟩
  · obtain ⟨G, V, E, disc, K, h1, h2, h3, h4, h5, h6, h7, h8, -, -⟩ := key N M hN hM
    exact ⟨G, V, E, disc, K, h1, h2, h3, h4, h5, h6, h7, h8⟩

end DefectTQFT.FRS

end
