/-
The value of a cobordism cut along a separating sphere, from a flat reading.
-/
import Canon.Bridge.Proofs.CGP.SphereSum.StagedLinks
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.ReadingPicture
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.RowDual
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.SelfPull
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.SumSplit
import Canon.DGGPR.Proofs.ClosedInvariant.TradeClosed
import Canon.DGGPR.Proofs.NormalisedTrace
import Canon.DGGPR.Proofs.Spanning.Neck.RowColour
import Canon.Lyubashenko.Proofs.Bichrome.FreshColours
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SplitInertia
import Canon.Bridge.Proofs.Surgery.FramedImage

/-!
# The value of a separating cut

The sum is read beside the joined links of the pieces in coordinates in which the row runs down
straight lanes across the collar.  The value there splits over dual families into those of the
halves, which read the pieces with the pushed coupons; one component fewer in each piece costs `D`.

## Main results

* `DGGPR.SphereSum.eq_sum_of_flatReading`
-/

open scoped Manifold ContDiff Topology Real
open CategoryTheory MonoidalCategory Limits TensorCat Set Function Filter Metric
open Canon Canon.SlicedTangle Canon.RibbonCategory Lyubashenko Lyubashenko.Bichrome
open Lyubashenko.Contraction Canon.Skein Canon.Skein.RibbonLevel
open BordismB RibbonGraphB DGGPR.Spanning
open RibbonSkein.OtherBridge (labelArrow)

noncomputable section

universe v

namespace DGGPR.SphereSum

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] (hC : TensorCat.IsFiniteTensorCategory k C)
  (h1 : Simple (𝟙_ C)) {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) (hu : IsDistinguishedInvertible (𝟙_ C))
  {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} (hF : IsDualCoend (𝟭 C) F i) {w : F ⊗ F ⟶ 𝟙_ C}
  {m : F ⊗ F ⟶ F}
  (hm : IsDualCoendMul (𝟭 C) hF m) {ε : F ⟶ 𝟙_ C} (hε : IsCoendCounit (𝟭 C) F i ε) {θF : F ≅ F}
  (hθF : ∀ X : C, i X ≫ θF.hom = ((θ.hom.app X : X ⟶ X) ▷ (ᘁX : C)) ≫ i X)
  {Λ : 𝟙_ C ⟶ F} (hΛ : Λ ≠ 0) (hΛi : IsTwoSidedIntegral m ε Λ)
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k} {dp dm D : k}
  (hdp : Λ ≫ θF.hom ≫ ε = dp • 𝟙 (𝟙_ C)) (hdm : Λ ≫ θF.inv ≫ ε = dm • 𝟙 (𝟙_ C))
  (hd : dp * dm ≠ 0) (hD : D ^ 2 = dp * dm)
  (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t)
  (hN : ∀ (P : C) (p : P ⟶ 𝟙_ C) (hp : IsUniversalProjectiveCover p) (L : P ⟶ P),
    i P ≫ (λ_ F).inv ≫ (Λ ▷ F) ≫ w = (L ▷ (ᘁP : C)) ≫ ε_ (ᘁP : C) P →
    t ⟨P, hp.projective⟩ L = dp * dm)
  {Z : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty → k}
  (hZ : IsInvariantExtension θ hF Λ t D dm Z)

include hC h1 hθ hu hm hε hθF hΛ hΛi hdp hdm hd hD ht hN hZ in
/-- **The value from a flat reading.**  The glued cobordism is read beside the joined links of the
pieces by a graph `G₀`, moved by `B` to a flat reading `G`, whose halves picture the pieces with
the pushed coupons.  Then the value is `D` times the sum of the products of theirs. -/
theorem eq_sum_of_flatReading :
    letI := toOtherRibbonCategory θ hθ
    ∀ {X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
        DecoratedSurface.empty} {n : ℕ} {P Q : Fin n → DecoratedCobordism
          (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty},
      X.IsAdmissible → (∀ a, (P a).IsAdmissible) → (∀ a, (Q a).IsAdmissible) →
      (∀ a, (P a).weight + (Q a).weight = X.weight) → ConnectedSpace X.toBordismB.carrier →
    ∀ {M N₁ N₂ : BordismB.ClosedOrientedManifold 3} [ConnectedSpace N₁.carrier]
      [ConnectedSpace N₂.carrier]
      {f : X.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ M.carrier}
      {hf : X.toBordismB.orientation.Preserves M.orientation f}
      {g₁ : ∀ a, (P a).toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ N₁.carrier}
      {hg₁ : ∀ a, (P a).toBordismB.orientation.Preserves N₁.orientation (g₁ a)}
      {g₂ : ∀ a, (Q a).toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ N₂.carrier}
      {hg₂ : ∀ a, (Q a).toBordismB.orientation.Preserves N₂.orientation (g₂ a)}
      {TX : InManifold C X.toBordismB.orientation}
      {T₁ : ∀ a, InManifold C (P a).toBordismB.orientation}
      {T₂ : ∀ a, InManifold C (Q a).toBordismB.orientation},
      X.HasClosedGraph TX → (∀ a, (P a).HasClosedGraph (T₁ a)) →
      (∀ a, (Q a).HasClosedGraph (T₂ a)) →
    ∀ {row : List (C × Bool)} (h : ∃ a ∈ row, Projective a.1)
      (x : Module.Basis (Fin n) k (𝟙_ C ⟶ rowObj row)) (y : Fin n → (rowObj row ⟶ 𝟙_ C)),
      (∀ a b, t ⟨rowObj row, isProjective_rowObj row h⟩ (y a ≫ x b) = if a = b then 1 else 0) →
    ∀ {φ₁ : E3 → N₁.carrier} {φ₂ : E3 → N₂.carrier} {e₁ : N₁.carrier → M.carrier}
      {e₂ : N₂.carrier → M.carrier} {wp kp : ℝ → ℝ},
      IsPlaceProfile row.length wp → IsDepthProfile kp →
    ∀ {Φ₁ : N₁.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N₁.carrier} (hΦ₁ : N₁.orientation.Preserves N₁.orientation Φ₁)
      {Φ₂ : N₂.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N₂.carrier} (hΦ₂ : N₂.orientation.Preserves N₂.orientation Φ₂)
      {L₁ L₂ : SpatialFramedLink} {τ₁ : Fin L₁.numComponents → ℝ × ℂ → E3}
      {τ₂ : Fin L₂.numComponents → ℝ × ℂ → E3} {ψ₁ : SphereThree → N₁.toOther.carrier}
      {ψ₂ : SphereThree → N₂.toOther.carrier}
      {σ₁ : Fin L₁.numComponents → ℝ × ℂ → N₁.toOther.carrier}
      {σ₂ : Fin L₂.numComponents → ℝ × ℂ → N₂.toOther.carrier},
      L₁.toLink.HasTubeFramings τ₁ L₁.framingNumber →
      L₁.toLink.IsSurgeryGluing N₁.toOther.orientation τ₁ ψ₁ σ₁ →
      L₂.toLink.HasTubeFramings τ₂ L₂.framingNumber →
      L₂.toLink.IsSurgeryGluing N₂.toOther.orientation τ₂ ψ₂ σ₂ →
      (∀ a s, L₁.curve a s ∉ closedBall (0 : E3) 4) → (∀ a s, L₂.curve a s ∈ ball (0 : E3) 1) →
    ∀ {hap : L₁.IsApart L₂} {τ : Fin (L₁.join L₂ hap).numComponents → ℝ × ℂ → E3}
      {ψ : SphereThree → M.toOther.carrier}
      {σ : Fin (L₁.join L₂ hap).numComponents → ℝ × ℂ → M.toOther.carrier},
      (L₁.join L₂ hap).toLink.HasTubeFramings τ (L₁.join L₂ hap).framingNumber →
      (L₁.join L₂ hap).toLink.IsSurgeryGluing M.toOther.orientation τ ψ σ →
    ∀ {DX : InManifold.Drawing C M.orientation} {RX : DX.diagram.Realisation},
      DX.graph = TX.mapDiffeomorph f hf →
    ∀ {G₀ : ClosedGraph C} (hd₀ : Disjoint (L₁.join L₂ hap).toFramedLink.image G₀.1.image),
      EmbeddedRibbonGraph.IsCarriedBy (ψ ∘ toSphereThree) G₀.1
        (RX.embedded DX.diagram.colourLabelling DX.isEmbeddingOn DX.support_subset_nhd
          DX.diagram.not_isFree_empty).1 →
    ∀ (B : AmbientIsotopy) {G : ClosedGraph C}
      (hdG : Disjoint ((L₁.join L₂ hap).stage B.symm 1).toFramedLink.image G.1.image),
      IsFlatPicture φ₁ φ₂ e₁ e₂ (TX.mapDiffeomorph f hf) row wp kp (B.toFun 1)
        (ψ ∘ toSphereThree ∘ B.toFun 1) (ψ₁ ∘ toSphereThree ∘ B.toFun 1)
        (ψ₂ ∘ toSphereThree ∘ B.toFun 1) G →
      G₀.IsIsotopic G →
      (∀ ρ, (RibbonValue.redLoops ρ G₀ (L₁.join L₂ hap) hd₀).IsIsotopic
        (RibbonValue.redLoops ρ G ((L₁.join L₂ hap).stage B.symm 1) hdG)) →
      (∀ f' : CouponColour C row [], ∃ H, IsFarHalf (B.toFun 1) G H row f') →
      (∀ g' : CouponColour C [] row, ∃ K, IsNearHalf (B.toFun 1) G K row g') →
      (∀ a (H : ClosedGraph C) (f' : CouponColour C row []),
        IsFarHalf (B.toFun 1) G H row f' →
        labelArrow (⟨row, [], f'⟩ : CouponLabel C (CouponColour C)) = Arrow.mk (y a) →
        IsPicturedAlong (ψ₁ ∘ toSphereThree ∘ B.toFun 1) H
          (((T₁ a).mapDiffeomorph (g₁ a) (hg₁ a)).mapDiffeomorph Φ₁ hΦ₁)) →
      (∀ a (K : ClosedGraph C) (g' : CouponColour C [] row),
        IsNearHalf (B.toFun 1) G K row g' →
        labelArrow (⟨[], row, g'⟩ : CouponLabel C (CouponColour C)) = Arrow.mk (x a) →
        IsPicturedAlong (ψ₂ ∘ toSphereThree ∘ B.toFun 1) K
          (((T₂ a).mapDiffeomorph (g₂ a) (hg₂ a)).mapDiffeomorph Φ₂ hΦ₂)) →
      Z X = ∑ a, D * (Z (P a) * Z (Q a)) := by
  let _ := toOtherRibbonCategory θ hθ
  intro X n P Q hX hP hQ hwt hXc M N₁ N₂ _ _ f hf g₁ hg₁ g₂ hg₂ TX T₁ T₂ hTX hT₁ hT₂ row h x y hxy
    φ₁ φ₂ e₁ e₂ wp kp hwp hkp Φ₁ hΦ₁ Φ₂ hΦ₂ L₁ L₂ τ₁ τ₂ ψ₁ ψ₂ σ₁ σ₂ hτ₁ hgl₁ hτ₂ hgl₂ hout₁
    hin₂ hap τ ψ σ hτ hgl DX RX hDX G₀ hd₀ hcar₀ B G hdG hG hiso₀ hiso hfarEx hnearEx hfar hnear
  have hl := isProjective_lineObj row h
  obtain ⟨x', y', hxy', hy', hx'⟩ := exists_line_dualFamily ht.2.2.1 hl x y hxy
  choose H hH using fun a => hfarEx (y' a)
  choose K hK using fun a => hnearEx (x' a)
  -- the moved links
  let e12 : Fin ((L₁.join L₂ hap).stage B.symm 1).toFramedLink.numComponents ≃
      Fin (L₁.stage B.symm 1).toFramedLink.numComponents ⊕
        Fin (L₂.stage B.symm 1).toFramedLink.numComponents :=
    finSumFinEquiv.symm
  have hband : ∀ a, ((L₁.join L₂ hap).stage B.symm 1).toFramedLink.band a =
      Sum.elim (L₁.stage B.symm 1).toFramedLink.band (L₂.stage B.symm 1).toFramedLink.band
        (e12 a) :=
    SpatialFramedLink.band_join_stage_one hap B.symm
  have hsplit := hdG
  rw [FramedLink.image_eq_union e12 hband, disjoint_union_left] at hsplit
  have hnorm₁ : ∀ z ∈ (L₁.stage B.symm 1).toFramedLink.image, 4 < ‖B.toFun 1 z‖ := fun z hz => by
    rw [SpatialFramedLink.image_stage_one] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    obtain ⟨a, s, rfl⟩ := mem_iUnion.1 hu
    rw [show B.toFun 1 (B.symm.toFun 1 (L₁.curve a s)) = _ from B.right_inv 1 _]
    exact not_le.1 fun hle => hout₁ a s (mem_closedBall_zero_iff.2 hle)
  have hnorm₂ : ∀ z ∈ (L₂.stage B.symm 1).toFramedLink.image, ‖B.toFun 1 z‖ < 1 := fun z hz => by
    rw [SpatialFramedLink.image_stage_one] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    obtain ⟨a, s, rfl⟩ := mem_iUnion.1 hu
    rw [show B.toFun 1 (B.symm.toFun 1 (L₂.curve a s)) = _ from B.right_inv 1 _]
    exact mem_ball_zero_iff.1 (hin₂ a s)
  -- the colours to avoid
  have hrow : IsStraightRow (RibbonPicture.ofGraph G.1) row
      (fun l => legPlace row.length l - 1 / 2) (-(16 / 15)) (-(11 / 20)) := hG.straight
  obtain ⟨SG, hSG, hSG'⟩ := exists_finite_forall_isAdmissibleGraph (I := isProjective C) G
    (by norm_num : (-(16 / 15) : ℝ) ≤ -(11 / 20)) hrow h
  obtain ⟨SX, hSX, hvX⟩ := hZ.eq_redValue_of_reading hC h1 hθ hu hm hε hθF hΛ hΛi hdp hdm hd hD
    ht hX M f hf hTX DX hDX RX
  have : Nonempty N₁.carrier := inferInstance
  have : Nonempty N₂.carrier := inferInstance
  have hdH : ∀ a, ∀ z ∈ (H a).1.image, B.toFun 1 z ∉ L₁.toLink.image := fun a z hz hm => by
    obtain ⟨c, s, hc⟩ := mem_iUnion.1 hm
    have h4 : 4 < ‖B.toFun 1 z‖ := not_le.1 fun hle =>
      hout₁ c s (by rw [hc]; exact mem_closedBall_zero_iff.2 hle)
    rw [← RibbonPicture.points_ofGraph] at hz
    have hzG : z ∈ G.1.image := by
      rcases hz with ⟨d, hd, rfl⟩ | hz
      · exact RibbonPicture.points_ofGraph G.1 ▸ .inl ⟨d, ((hH a).ribbons.subset hd).1, rfl⟩
      · obtain ⟨q, hq, p, rfl⟩ := mem_iUnion₂.1 hz
        rcases (hH a).coupons.subset hq with ⟨hqG, -⟩ | hq'
        · exact RibbonPicture.points_ofGraph G.1 ▸ .inr (mem_iUnion₂.2 ⟨q, hqG, p, rfl⟩)
        · rw [mem_singleton_iff.1 hq'] at h4
          exact absurd (hG.norm_square_mem hwp hkp (Or.inl ⟨rfl, rfl⟩) p).2 h4.not_ge
    refine disjoint_left.1 hsplit.1 ?_ hzG
    rw [SpatialFramedLink.image_stage_one]
    exact ⟨_, mem_iUnion.2 ⟨c, s, hc⟩, B.left_inv 1 z⟩
  have hdK : ∀ a, ∀ z ∈ (K a).1.image, B.toFun 1 z ∉ L₂.toLink.image := fun a z hz hm => by
    obtain ⟨c, s, hc⟩ := mem_iUnion.1 hm
    have h1' : ‖B.toFun 1 z‖ < 1 := by rw [← hc]; exact mem_ball_zero_iff.1 (hin₂ c s)
    rw [← RibbonPicture.points_ofGraph] at hz
    have hzG : z ∈ G.1.image := by
      rcases hz with ⟨d, hd, rfl⟩ | hz
      · exact RibbonPicture.points_ofGraph G.1 ▸ .inl ⟨d, ((hK a).ribbons.subset hd).1, rfl⟩
      · obtain ⟨q, hq, p, rfl⟩ := mem_iUnion₂.1 hz
        rcases (hK a).coupons.subset hq with ⟨hqG, -⟩ | hq'
        · exact RibbonPicture.points_ofGraph G.1 ▸ .inr (mem_iUnion₂.2 ⟨q, hqG, p, rfl⟩)
        · rw [mem_singleton_iff.1 hq'] at h1'
          exact absurd (hG.norm_square_mem hwp hkp (Or.inr ⟨rfl, rfl⟩) p).1 h1'.not_ge
    refine disjoint_left.1 hsplit.2 ?_ hzG
    rw [SpatialFramedLink.image_stage_one]
    exact ⟨_, mem_iUnion.2 ⟨c, s, hc⟩, B.left_inv 1 z⟩
  let refl : AmbientIsotopy := AmbientIsotopy.refl
  choose Q₁ RQ₁ hQ₁ hcar₁ using fun a => exists_pulledReading hgl₁ refl B.symm
    (G := H a) (T := ((T₁ a).mapDiffeomorph (g₁ a) (hg₁ a)).mapDiffeomorph Φ₁ hΦ₁) (hdH a)
    (hfar a (H a) (y' a) (hH a) (hy' a))
  choose Q₂ RQ₂ hQ₂ hcar₂ using fun a => exists_pulledReading hgl₂ refl B.symm
    (G := K a) (T := ((T₂ a).mapDiffeomorph (g₂ a) (hg₂ a)).mapDiffeomorph Φ₂ hΦ₂) (hdK a)
    (hnear a (K a) (x' a) (hK a) (hx' a))
  have hc₁ : ∀ a, ConnectedSpace (P a).toBordismB.carrier := fun a =>
    (g₁ a).symm.surjective.connectedSpace (g₁ a).symm.continuous
  have hc₂ : ∀ a, ConnectedSpace (Q a).toBordismB.carrier := fun a =>
    (g₂ a).symm.surjective.connectedSpace (g₂ a).symm.continuous
  choose S₁ hS₁ hvS₁ using fun a =>
    hZ.eq_redValue_of_reading hC h1 hθ hu hm hε hθF hΛ hΛi hdp hdm hd hD ht (hP a)
      (hc := hc₁ a) N₁ ((g₁ a).trans Φ₁) ((hg₁ a).diffeomorph_trans hΦ₁) (hT₁ a) (Q₁ a)
      ((hQ₁ a).trans (InManifold.mapDiffeomorph_mapDiffeomorph_of_eq _ _ _ _ _ _ _ fun _ => rfl))
      (RQ₁ a)
  choose S₂ hS₂ hvS₂ using fun a =>
    hZ.eq_redValue_of_reading hC h1 hθ hu hm hε hθF hΛ hΛi hdp hdm hd hD ht (hQ a)
      (hc := hc₂ a) N₂ ((g₂ a).trans Φ₂) ((hg₂ a).diffeomorph_trans hΦ₂) (hT₂ a) (Q₂ a)
      ((hQ₂ a).trans (InManifold.mapDiffeomorph_mapDiffeomorph_of_eq _ _ _ _ _ _ _ fun _ => rfl))
      (RQ₂ a)
  obtain ⟨ρ, hρ⟩ := exists_freshColour hC h1
    (((hSX.union hSG).union (finite_iUnion hS₁)).union (finite_iUnion hS₂))
  simp only [mem_union, mem_iUnion, not_or, not_exists] at hρ
  obtain ⟨⟨⟨hρX, hρG⟩, hρS₁⟩, hρS₂⟩ := hρ
  obtain ⟨hGA, hblue⟩ := hSG' ρ hρG
  have hj := isRightDualCoend_toRightCoendLeg hF
  have hG₀A : IsAdmissibleGraph (fun W => W = ρ) (isProjective C) G₀ :=
    hGA.of_isIsotopic (Relation.EqvGen.symm _ _ hiso₀)
  obtain ⟨e₀, he₀, heI⟩ := h
  have hHA : ∀ a, IsAdmissibleGraph (fun W => W = ρ) (isProjective C) (H a) := fun a =>
    (hG.isAdmissibleGraph_halves hwp hkp (H := H a) (K := K a) hblue he₀ heI hGA).1 (hH a)
  have hKA : ∀ a, IsAdmissibleGraph (fun W => W = ρ) (isProjective C) (K a) := fun a =>
    (hG.isAdmissibleGraph_halves hwp hkp (H := H a) (K := K a) hblue he₀ heI hGA).2 (hK a)
  have hd₁₂ : Disjoint (L₂.stage B.symm 1).toFramedLink.image
      (RibbonValue.withLoops G (L₁.stage B.symm 1).toFramedLink (fun _ => ρ) hsplit.1).1.image := by
    rw [RibbonValue.image_withLoops, disjoint_union_right]
    exact ⟨FramedLink.disjoint_image_parts e12 hband, hsplit.2⟩
  -- split in the coordinates
  obtain ⟨hdH', hdK', hsum⟩ := hG.graphValue_split (α := Λ) (red := fun W => W = ρ) hj ht.2.1 t
    ht.2.2.1 hwp hkp hblue he₀ heI hGA (fun a => x' a) y'
    (fun v => by
      rw [← sub_eq_zero]
      refine (trace_pairing_nondegenerate hC h1 hu ht (normalised_ne_zero hu hd hN)
        ⟨lineObj row, hl⟩).2 _ fun z => ?_
      rw [← x'.sum_repr z, Preadditive.comp_sum, map_sum]
      refine Finset.sum_eq_zero fun c _ => ?_
      simp [Preadditive.sub_comp, Preadditive.sum_comp, hxy'])
    hH hK _ _ (fun _ => ρ) (fun _ => ρ) hnorm₁ hnorm₂ hsplit.1 hd₁₂
  have hsplitV : graphValue (toRightCoendLeg i) Λ (fun W => W = ρ) (fun P f => t P f)
      (RibbonValue.redLoops ρ G₀ (L₁.join L₂ hap) hd₀) =
      graphValue (toRightCoendLeg i) Λ (fun W => W = ρ) (fun P f => t P f)
        (RibbonValue.withLoops (RibbonValue.withLoops G (L₁.stage B.symm 1).toFramedLink
          (fun _ => ρ) hsplit.1) (L₂.stage B.symm 1).toFramedLink (fun _ => ρ) hd₁₂) := by
    refine Lyubashenko.Bichrome.graphValue_eq_of_isIsotopic hj ht.2.1 ht.2.2.1
      (hG₀A.withLoops _ _ _) (Relation.EqvGen.trans _ _ _ (hiso ρ) ?_)
    have e := RibbonValue.withLoops_withLoops_isIsotopic (G := G) e12 hband
      (fun _ => ρ) (fun _ => ρ) hdG hsplit.1 hd₁₂
    rwa [show (fun a => Sum.elim (fun _ : Fin (L₁.stage B.symm 1).toFramedLink.numComponents => ρ)
      (fun _ : Fin (L₂.stage B.symm 1).toFramedLink.numComponents => ρ) (e12 a)) = fun _ => ρ from
        funext fun a => by rcases e12 a <;> rfl] at e
  choose hm₁ hA₁ hv₁ using fun a => exists_graphValue_pullback (α := Λ) (red := fun W => W = ρ)
    hj ht.2.1 ht.2.2.1 ρ (hHA a) (L := L₁) (L' := L₁.stage B.symm 1) rfl (refl.trans B.symm)
    (fun _ _ => rfl) (fun c => L₁.framingNumber_stage B.symm c) (hdH' a)
  choose hm₂ hA₂ hv₂ using fun a => exists_graphValue_pullback (α := Λ) (red := fun W => W = ρ)
    hj ht.2.1 ht.2.2.1 ρ (hKA a) (L := L₂) (L' := L₂.stage B.symm 1) rfl (refl.trans B.symm)
    (fun _ _ => rfl) (fun c => L₂.framingNumber_stage B.symm c) (hdK' a)
  obtain ⟨hsp, hsn⟩ := SpatialFramedLink.sigma_join_of_ball hap (R := 2)
    (fun a s => lt_of_lt_of_le (by norm_num : (2 : ℝ) < 4)
      (not_le.1 fun hle => hout₁ a s (mem_closedBall_zero_iff.2 hle)).le)
    (fun a s => by linarith [mem_ball_zero_iff.1 (hin₂ a s)])
  rw [hvX ρ hρX _ _ _ _ G₀ hd₀ hτ hgl hcar₀ hG₀A, hsplitV, hsum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hvS₁ a ρ (hρS₁ a) L₁ τ₁ ψ₁ σ₁ _ (hm₁ a) hτ₁ hgl₁ (hcar₁ a) (hA₁ a),
    hvS₂ a ρ (hρS₂ a) L₂ τ₂ ψ₂ σ₂ _ (hm₂ a) hτ₂ hgl₂ (hcar₂ a) (hA₂ a), hsp, hsn, ← hwt a,
    show (L₁.join L₂ hap).numComponents = L₁.numComponents + L₂.numComponents from rfl,
    hv₁ a, hv₂ a]
  have hD0 : D ≠ 0 := fun h0 => hd (by rw [← hD, h0]; simp)
  have hdm0 : dm ≠ 0 := fun h0 => hd (by rw [h0, mul_zero])
  have hq : D / dm ≠ 0 := div_ne_zero hD0 hdm0
  have hq' : dm / D ≠ 0 := div_ne_zero hdm0 hD0
  rw [show ((L₁.sigmaPos + L₂.sigmaPos : ℕ) : ℤ) - ((L₁.sigmaNeg + L₂.sigmaNeg : ℕ) : ℤ) =
      ((L₁.sigmaPos : ℤ) - L₁.sigmaNeg) + ((L₂.sigmaPos : ℤ) - L₂.sigmaNeg) by push_cast; ring,
    zpow_add₀ hq', zpow_add₀ hq]
  simp only [RibbonValue.redLoops]
  field_simp
  ring

end DGGPR.SphereSum

end
