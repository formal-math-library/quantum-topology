/-
The closed value of a cobordism cut along a separating sphere.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.ReadingPicture
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.SelfPull
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.SumFigureModel
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.SumFlat
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.SumFlatPicture
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.SumGlue
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.SumLift
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.SumPush
import Canon.Homfly.GraphBasis.Proofs.Theory.Spans.Cut.Column
import Canon.Homfly.GraphBasis.Proofs.Theory.Spans.Cut.Split
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SplitInertia

/-!
# The closed value of cuts along a separating sphere

A connected cobordism cut along a separating sphere crossed by a row has `D` times the sum, over
families that resolve the morphisms of the row into the unit, of the closed values of the cuts
with the two coupons: read in space beside the links of the two pieces, the value with Kirby
colours splits at the row into those of the halves.

## Main results

* `SkeinStructure.GraphBasis.closedValue_eq_sum_of_sumFigureCuts`
* `SkeinStructure.GraphBasis.closedValue_eq_sum_of_separatingCuts`
-/

open scoped Manifold ContDiff Topology
open CategoryTheory MonoidalCategory Set Function Filter Metric
open Canon Canon.SlicedTangle Canon.RibbonValue Canon.Skein Canon.Skein.RibbonLevel
open BordismB RibbonGraphB DGGPR DGGPR.SphereSum DGGPR.Spanning
open Lyubashenko.Contraction (lineObj)
open RibbonSkein.OtherBridge (labelArrow)

noncomputable section

namespace SkeinStructure.GraphBasis

universe w v u

/-- Euclidean three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [IsModularCategory k C]
  [Fintype (Canon.SimpleClass C)] [∀ s : Canon.SimpleClass C, HasScalarEnd_o k s.rep] {D : k}

omit [Abelian C] [BraidedCategory C] [Canon.RibbonCategory C] in
/-- A graph made of parts of a graph and of squares avoids a set that both avoid. -/
private theorem notMem_of_half {G H : ClosedGraph C} {b : E3 → E3} {S : Set E3}
    (hr : (RibbonPicture.ofGraph H.1).ribbons ⊆ (RibbonPicture.ofGraph G.1).ribbons)
    (hc : ∀ q ∈ (RibbonPicture.ofGraph H.1).coupons,
      q ∈ (RibbonPicture.ofGraph G.1).coupons ∨ ∀ p, b (q.1 p) ∉ S)
    (hG : ∀ z ∈ G.1.image, b z ∉ S) {z : E3} (hz : z ∈ H.1.image) : b z ∉ S := by
  rw [← RibbonPicture.points_ofGraph] at hz
  rcases hz with ⟨d, hd, rfl⟩ | hz
  · exact hG _ (RibbonPicture.points_ofGraph G.1 ▸ .inl ⟨d, hr hd, rfl⟩)
  · obtain ⟨q, hq, p, rfl⟩ := mem_iUnion₂.1 hz
    exact (hc q hq).elim (fun h => hG _ (RibbonPicture.points_ofGraph G.1 ▸
      .inr (mem_iUnion₂.2 ⟨q, h, p, rfl⟩))) fun h => h p

variable (hmod : TensorCat.IsModular k (TensorCat.otherTwist C))
  (hS : ∀ X : C, Simple X → IsSimpleObject k X)
  (hD : D ^ 2 = TensorCat.premodularDim k (TensorCat.otherTwist C))

include hmod hS hD

/-- **The value from a flat reading.**  The glued cobordism is read beside the joined links of the
pieces by a graph `G₀`, moved by `B` to a flat reading `G`, whose halves picture the pieces with
the pushed coupons.  Then the value is `D` times the sum of the products of theirs. -/
private theorem closedValue_eq_sum_of_flatReading {X : Closed C} {n : ℕ} {P Q : Fin n → Closed C}
    (hwt : ∀ a, (P a).weight + (Q a).weight = X.weight) [ConnectedSpace X.toBordismB.carrier]
    {M N₁ N₂ : BordismB.ClosedOrientedManifold 3} [ConnectedSpace N₁.carrier]
    [ConnectedSpace N₂.carrier] {f : X.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ M.carrier}
    {hf : X.toBordismB.orientation.Preserves M.orientation f}
    {g₁ : ∀ a, (P a).toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ N₁.carrier}
    {hg₁ : ∀ a, (P a).toBordismB.orientation.Preserves N₁.orientation (g₁ a)}
    {g₂ : ∀ a, (Q a).toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ N₂.carrier}
    {hg₂ : ∀ a, (Q a).toBordismB.orientation.Preserves N₂.orientation (g₂ a)}
    {TX : InManifold C X.toBordismB.orientation}
    {T₁ : ∀ a, InManifold C (P a).toBordismB.orientation}
    {T₂ : ∀ a, InManifold C (Q a).toBordismB.orientation}
    (hTX : X.HasClosedGraph TX) (hT₁ : ∀ a, (P a).HasClosedGraph (T₁ a))
    (hT₂ : ∀ a, (Q a).HasClosedGraph (T₂ a))
    {row : List (C × Bool)} (hrow : row ≠ []) {x : Fin n → (𝟙_ C ⟶ rowObj row)}
    {y : Fin n → (rowObj row ⟶ 𝟙_ C)} {x' : Fin n → (𝟙_ C ⟶ lineObj row)}
    {y' : Fin n → (lineObj row ⟶ 𝟙_ C)}
    (hx : ∀ a, labelArrow (⟨[], row, x' a⟩ : CouponLabel C (CouponColour C)) = Arrow.mk (x a))
    (hy : ∀ a, labelArrow (⟨row, [], y' a⟩ : CouponLabel C (CouponColour C)) = Arrow.mk (y a))
    (hsum : ∀ v : lineObj row ⟶ 𝟙_ C, v = ∑ a, endScalar k (x' a ≫ v) • y' a)
    {φ₁ : E3 → N₁.carrier} {φ₂ : E3 → N₂.carrier} {e₁ : N₁.carrier → M.carrier}
    {e₂ : N₂.carrier → M.carrier} {wp kp : ℝ → ℝ}
    (hwp : IsPlaceProfile row.length wp) (hkp : IsDepthProfile kp)
    {Φ₁ : N₁.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N₁.carrier} (hΦ₁ : N₁.orientation.Preserves N₁.orientation Φ₁)
    {Φ₂ : N₂.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N₂.carrier} (hΦ₂ : N₂.orientation.Preserves N₂.orientation Φ₂)
    {L₁ L₂ : SpatialFramedLink} {τ₁ : Fin L₁.numComponents → ℝ × ℂ → E3}
    {τ₂ : Fin L₂.numComponents → ℝ × ℂ → E3} {ψ₁ : SphereThree → N₁.toOther.carrier}
    {ψ₂ : SphereThree → N₂.toOther.carrier}
    {σ₁ : Fin L₁.numComponents → ℝ × ℂ → N₁.toOther.carrier}
    {σ₂ : Fin L₂.numComponents → ℝ × ℂ → N₂.toOther.carrier}
    (hτ₁ : L₁.toLink.HasTubeFramings τ₁ L₁.framingNumber)
    (hgl₁ : L₁.toLink.IsSurgeryGluing N₁.toOther.orientation τ₁ ψ₁ σ₁)
    (hτ₂ : L₂.toLink.HasTubeFramings τ₂ L₂.framingNumber)
    (hgl₂ : L₂.toLink.IsSurgeryGluing N₂.toOther.orientation τ₂ ψ₂ σ₂)
    (hout₁ : ∀ a s, L₁.curve a s ∉ closedBall (0 : E3) 4)
    (hin₂ : ∀ a s, L₂.curve a s ∈ ball (0 : E3) 1)
    {hap : L₁.IsApart L₂} {τ : Fin (L₁.join L₂ hap).numComponents → ℝ × ℂ → E3}
    {ψ : SphereThree → M.toOther.carrier}
    {σ : Fin (L₁.join L₂ hap).numComponents → ℝ × ℂ → M.toOther.carrier}
    (hτ : (L₁.join L₂ hap).toLink.HasTubeFramings τ (L₁.join L₂ hap).framingNumber)
    (hgl : (L₁.join L₂ hap).toLink.IsSurgeryGluing M.toOther.orientation τ ψ σ)
    {DX : InManifold.Drawing C M.orientation} {RX : DX.diagram.Realisation}
    (hDX : DX.graph = TX.mapDiffeomorph f hf) {G₀ : ClosedGraph C}
    (hd₀ : Disjoint (L₁.join L₂ hap).toFramedLink.image G₀.1.image)
    (hcar₀ : EmbeddedRibbonGraph.IsCarriedBy (ψ ∘ toSphereThree) G₀.1
      (RX.embedded DX.diagram.colourLabelling DX.isEmbeddingOn DX.support_subset_nhd
        DX.diagram.not_isFree_empty).1)
    (B : AmbientIsotopy) {G : ClosedGraph C}
    (hdG : Disjoint ((L₁.join L₂ hap).stage B.symm 1).toFramedLink.image G.1.image)
    (hG : IsFlatPicture φ₁ φ₂ e₁ e₂ (TX.mapDiffeomorph f hf) row wp kp (B.toFun 1)
      (ψ ∘ toSphereThree ∘ B.toFun 1) (ψ₁ ∘ toSphereThree ∘ B.toFun 1)
      (ψ₂ ∘ toSphereThree ∘ B.toFun 1) G)
    (hiso : ∀ ρ, (RibbonValue.redLoops ρ G₀ (L₁.join L₂ hap) hd₀).IsIsotopic
      (RibbonValue.redLoops ρ G ((L₁.join L₂ hap).stage B.symm 1) hdG))
    (hfar : ∀ a (H : ClosedGraph C) (f' : CouponColour C row []),
      IsFarHalf (B.toFun 1) G H row f' →
      labelArrow (⟨row, [], f'⟩ : CouponLabel C (CouponColour C)) = Arrow.mk (y a) →
      IsPicturedAlong (ψ₁ ∘ toSphereThree ∘ B.toFun 1) H
        (((T₁ a).mapDiffeomorph (g₁ a) (hg₁ a)).mapDiffeomorph Φ₁ hΦ₁))
    (hnear : ∀ a (K : ClosedGraph C) (g' : CouponColour C [] row),
      IsNearHalf (B.toFun 1) G K row g' →
      labelArrow (⟨[], row, g'⟩ : CouponLabel C (CouponColour C)) = Arrow.mk (x a) →
      IsPicturedAlong (ψ₂ ∘ toSphereThree ∘ B.toFun 1) K
        (((T₂ a).mapDiffeomorph (g₂ a) (hg₂ a)).mapDiffeomorph Φ₂ hΦ₂)) :
    closedValue k (TensorCat.otherTwist C) D X =
      ∑ a, D * (closedValue k (TensorCat.otherTwist C) D (P a) *
        closedValue k (TensorCat.otherTwist C) D (Q a)) := by
  choose H hH using fun a => hG.exists_farHalf hwp hkp 0 (y' a)
  choose K hK using fun a => hG.exists_nearHalf hwp hkp (x' a) 0
  -- the moved links
  have hstage : ∀ (L : SpatialFramedLink), ∀ z ∈ (L.stage B.symm 1).toFramedLink.image,
      B.toFun 1 z ∈ L.toLink.image := fun L z hz => by
    rw [SpatialFramedLink.image_stage_one] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    rwa [show B.toFun 1 (B.symm.toFun 1 u) = u from B.right_inv 1 u]
  have hstage' : ∀ (L : SpatialFramedLink) z, B.toFun 1 z ∈ L.toLink.image →
      z ∈ (L.stage B.symm 1).toFramedLink.image := fun L z hz => by
    rw [SpatialFramedLink.image_stage_one]
    exact ⟨_, hz, B.left_inv 1 z⟩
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
  have hnorm₁ : ∀ z ∈ L₁.toLink.image, 4 < ‖z‖ := fun z hz => by
    obtain ⟨a, s, rfl⟩ := mem_iUnion.1 hz
    exact not_le.1 fun hle => hout₁ a s (mem_closedBall_zero_iff.2 hle)
  have hnorm₂ : ∀ z ∈ L₂.toLink.image, ‖z‖ < 1 := fun z hz => by
    obtain ⟨a, s, rfl⟩ := mem_iUnion.1 hz
    exact mem_ball_zero_iff.1 (hin₂ a s)
  have hdH : ∀ a, ∀ z ∈ (H a).1.image, B.toFun 1 z ∉ L₁.toLink.image := fun a z hz => by
    refine notMem_of_half (fun d hd => ((hH a).ribbons.subset hd).1) (fun q hq => ?_)
      (fun u hu hm => disjoint_left.1 hsplit.1 (hstage' L₁ u hm) hu) hz
    rcases (hH a).coupons.subset hq with ⟨hqG, -⟩ | hq'
    · exact .inl hqG
    · refine .inr fun p hm => ?_
      have h4 := hnorm₁ _ hm
      rw [mem_singleton_iff.1 hq'] at h4
      exact (hG.norm_square_mem hwp hkp (Or.inl ⟨rfl, rfl⟩) p).2.not_gt h4
  have hdK : ∀ a, ∀ z ∈ (K a).1.image, B.toFun 1 z ∉ L₂.toLink.image := fun a z hz => by
    refine notMem_of_half (fun d hd => ((hK a).ribbons.subset hd).1) (fun q hq => ?_)
      (fun u hu hm => disjoint_left.1 hsplit.2 (hstage' L₂ u hm) hu) hz
    rcases (hK a).coupons.subset hq with ⟨hqG, -⟩ | hq'
    · exact .inl hqG
    · refine .inr fun p hm => ?_
      have h1 := hnorm₂ _ hm
      rw [mem_singleton_iff.1 hq'] at h1
      exact (hG.norm_square_mem hwp hkp (Or.inr ⟨rfl, rfl⟩) p).1.not_gt h1
  -- the readings of the halves
  let refl : AmbientIsotopy := AmbientIsotopy.refl
  have : Nonempty N₁.carrier := ConnectedSpace.toNonempty
  have : Nonempty N₂.carrier := ConnectedSpace.toNonempty
  choose Q₁ RQ₁ hQ₁ hcar₁ using fun a => exists_pulledReading hgl₁ refl B.symm
    (G := H a) (T := ((T₁ a).mapDiffeomorph (g₁ a) (hg₁ a)).mapDiffeomorph Φ₁ hΦ₁) (hdH a)
    (hfar a (H a) (y' a) (hH a) (hy a))
  choose Q₂ RQ₂ hQ₂ hcar₂ using fun a => exists_pulledReading hgl₂ refl B.symm
    (G := K a) (T := ((T₂ a).mapDiffeomorph (g₂ a) (hg₂ a)).mapDiffeomorph Φ₂ hΦ₂) (hdK a)
    (hnear a (K a) (x' a) (hK a) (hx a))
  -- the values with loops of the halves, pulled back to the readings
  have hpull : ∀ (L : SpatialFramedLink) (S : ClosedGraph C),
      (∀ z ∈ S.1.image, B.toFun 1 z ∉ L.toLink.image) →
      ∃ _ : Disjoint L.toFramedLink.image (moved S (refl.trans B.symm).symm).1.image,
        RibbonValue.kirbyValue k (moved S (refl.trans B.symm).symm) L =
          RibbonValue.kirbyValue k S (L.stage B.symm 1) := fun L S hS =>
    exists_kirbyValue_pullback (L := L) (L' := L.stage B.symm 1) rfl (refl.trans B.symm)
      (fun _ _ => rfl) (fun c => L.framingNumber_stage B.symm c)
      (disjoint_left.2 fun z hz hzS => hS z hzS (hstage L z hz))
  have : ∀ a, ConnectedSpace (P a).toBordismB.carrier := fun a =>
    (g₁ a).symm.surjective.connectedSpace (g₁ a).symm.continuous
  have : ∀ a, ConnectedSpace (Q a).toBordismB.carrier := fun a =>
    (g₂ a).symm.surjective.connectedSpace (g₂ a).symm.continuous
  choose hm₁ hv₁ using fun a => hpull L₁ (H a) (hdH a)
  choose hm₂ hv₂ using fun a => hpull L₂ (K a) (hdK a)
  have hP := fun a => closedValue_eq_kirbyValue_link hmod hS hD N₁ ((g₁ a).trans Φ₁)
    ((hg₁ a).diffeomorph_trans hΦ₁) (hT₁ a) (Q₁ a)
    ((hQ₁ a).trans (InManifold.mapDiffeomorph_mapDiffeomorph_of_eq _ _ _ _ _ _ _ fun _ => rfl))
    (RQ₁ a) L₁ _ (hm₁ a) hτ₁ hgl₁ (hcar₁ a)
  have hQ := fun a => closedValue_eq_kirbyValue_link hmod hS hD N₂ ((g₂ a).trans Φ₂)
    ((hg₂ a).diffeomorph_trans hΦ₂) (hT₂ a) (Q₂ a)
    ((hQ₂ a).trans (InManifold.mapDiffeomorph_mapDiffeomorph_of_eq _ _ _ _ _ _ _ fun _ => rfl))
    (RQ₂ a) L₂ _ (hm₂ a) hτ₂ hgl₂ (hcar₂ a)
  obtain ⟨hsp, hsn⟩ := SpatialFramedLink.sigma_join_of_ball hap (R := 2)
    (fun a s => lt_of_lt_of_le (by norm_num : (2 : ℝ) < 4)
      (not_le.1 fun hle => hout₁ a s (mem_closedBall_zero_iff.2 hle)).le)
    (fun a s => by linarith [mem_ball_zero_iff.1 (hin₂ a s)])
  have hsplitV : RibbonValue.kirbyValue k G₀ (L₁.join L₂ hap) = ∑ c,
      RibbonValue.kirbyValue k (H c) (L₁.stage B.symm 1) *
        RibbonValue.kirbyValue k (K c) (L₂.stage B.symm 1) :=
    (kirbyValue_eq_of_isIsotopic_redLoops hd₀ hdG hiso).trans
      (valueWithLoops_split hwp hkp hG hrow x' y' hsum hH hK e12 hband
        (fun z hz => hnorm₁ _ (hstage L₁ z hz)) (fun z hz => hnorm₂ _ (hstage L₂ z hz))
        hsplit.1 hsplit.2 _ _)
  rw [closedValue_eq_kirbyValue_link hmod hS hD M f hf hTX DX hDX RX (L₁.join L₂ hap) G₀ hd₀ hτ
    hgl hcar₀, hsplitV, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← hv₁ a, ← hv₂ a, hP a, hQ a, hsp, hsn, ← hwt a,
    show (L₁.join L₂ hap).numComponents = L₁.numComponents + L₂.numComponents from rfl]
  have hD0 : D ≠ 0 := ne_zero_of_sq_eq (hD.trans premodularDim_eq_gaussSum_mul)
  have hg0 : gaussSumInv k C ≠ 0 :=
    gaussSumInv_ne_zero (k := k) (C := C) IsModularCategory.isUnit_sMatrix
  rw [show ((L₁.sigmaPos + L₂.sigmaPos : ℕ) : ℤ) - ((L₁.sigmaNeg + L₂.sigmaNeg : ℕ) : ℤ) =
      ((L₁.sigmaPos : ℤ) - L₁.sigmaNeg) + ((L₂.sigmaPos : ℤ) - L₂.sigmaNeg) by push_cast; ring,
    zpow_add₀ (div_ne_zero hg0 hD0), zpow_add₀ (div_ne_zero hD0 hg0)]
  field_simp
  ring

/-- **Cuts along a separating sphere in models.**  When the models show a connected cobordism cut
along a sphere crossed by the row into the graphs of two pieces for all pairs of coupons, its
closed value is `D` times the sum over the families of the products of those of the pieces. -/
theorem closedValue_eq_sum_of_sumFigureCuts {row : List (C × Bool)} (hrow : row ≠ []) {n : ℕ}
    {x : Fin n → (𝟙_ C ⟶ rowObj row)} {y : Fin n → (rowObj row ⟶ 𝟙_ C)}
    {x' : Fin n → (𝟙_ C ⟶ lineObj row)} {y' : Fin n → (lineObj row ⟶ 𝟙_ C)}
    (hx : ∀ a, labelArrow (⟨[], row, x' a⟩ : CouponLabel C (CouponColour C)) = Arrow.mk (x a))
    (hy : ∀ a, labelArrow (⟨row, [], y' a⟩ : CouponLabel C (CouponColour C)) = Arrow.mk (y a))
    (hsum : ∀ v : lineObj row ⟶ 𝟙_ C, v = ∑ a, endScalar k (x' a ≫ v) • y' a)
    (X : Closed C) (P Q : (rowObj row ⟶ 𝟙_ C) × (𝟙_ C ⟶ rowObj row) → Closed C)
    (hwt : ∀ a, (P a).weight + (Q a).weight = X.weight) [ConnectedSpace X.toBordismB.carrier]
    (M N₁ N₂ : BordismB.ClosedOrientedManifold 3) [ConnectedSpace N₁.carrier]
    [ConnectedSpace N₂.carrier]
    (f : X.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ M.carrier)
    (hf : X.toBordismB.orientation.Preserves M.orientation f)
    (g₁ : ∀ a, (P a).toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ N₁.carrier)
    (hg₁ : ∀ a, (P a).toBordismB.orientation.Preserves N₁.orientation (g₁ a))
    (g₂ : ∀ a, (Q a).toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ N₂.carrier)
    (hg₂ : ∀ a, (Q a).toBordismB.orientation.Preserves N₂.orientation (g₂ a))
    (TX : InManifold C X.toBordismB.orientation)
    (T₁ : ∀ a, InManifold C (P a).toBordismB.orientation)
    (T₂ : ∀ a, InManifold C (Q a).toBordismB.orientation)
    (φ₁ : E3 → N₁.carrier) (φ₂ : E3 → N₂.carrier) (e₁ : N₁.carrier → M.carrier)
    (e₂ : N₂.carrier → M.carrier)
    (hTX : X.HasClosedGraph TX) (hT₁ : ∀ a, (P a).HasClosedGraph (T₁ a))
    (hT₂ : ∀ a, (Q a).HasClosedGraph (T₂ a))
    (hcut : ∀ a, IsSumFigureCut M N₁ N₂ φ₁ φ₂ e₁ e₂ (TX.mapDiffeomorph f hf)
      ((T₁ a).mapDiffeomorph (g₁ a) (hg₁ a)) ((T₂ a).mapDiffeomorph (g₂ a) (hg₂ a))
      (capFigure row hrow a.1) (cupFigure row hrow a.2)) :
    closedValue k (TensorCat.otherTwist C) D X =
      ∑ j, D * (closedValue k (TensorCat.otherTwist C) D (P (y j, x j)) *
        closedValue k (TensorCat.otherTwist C) D (Q (y j, x j))) := by
  -- the base cut and the readings of the pieces
  have h₀ := hcut (0, 0)
  obtain ⟨L₁, L₂, τ₁, τ₂, ψ₁, ψ₂, σ₁, σ₂, hap, ψ, σ, R⟩ := h₀.exists_sumRead
  have : ConnectedSpace M.carrier := f.surjective.connectedSpace f.continuous
  obtain ⟨DX, hDX⟩ := (TX.mapDiffeomorph f hf).exists_graph_eq
  obtain ⟨RX⟩ := DX.diagram.exists_realisation
  obtain ⟨G₀, hd₀, hcar₀, hpic₀⟩ :=
    exists_reading_isPicturedAlong R.gluing DX RX hDX R.core_notMem R.pole_notMem
  -- the box
  obtain ⟨wp, hwp⟩ := exists_isPlaceProfile (List.length_pos_iff.2 hrow)
  obtain ⟨kp, hkp⟩ := exists_isDepthProfile
  obtain ⟨B, hB⟩ := exists_motion_sumBox hwp hkp
  have hout₁ : ∀ a s, L₁.curve a s ∉ closedBall (0 : E3) 4 := fun a s hm =>
    R.tube₁ a (s, 0) (by rw [R.gluing₁.tubes.core a s]; exact hm)
  have hin₂ : ∀ a s, L₂.curve a s ∈ ball (0 : E3) 1 := fun a s => by
    have := R.tube₂ a (s, 0)
    rwa [R.gluing₂.tubes.core a s] at this
  have hshell : ∀ v ∈ collarShell, v ∉ (L₁.join L₂ hap).toLink.image ∧
      (ψ ∘ toSphereThree : E3 → M.carrier) =ᶠ[𝓝 v] e₁ ∘ φ₁ := fun v hv => by
    refine ⟨fun hm => ?_, ?_⟩
    · rw [SpatialFramedLink.image_join] at hm
      rcases hm with hm | hm <;> obtain ⟨a, s, rfl⟩ := mem_iUnion.1 hm
      · exact hout₁ a s (mem_closedBall_zero_iff.2 hv.2.le)
      · exact (mem_ball_zero_iff.1 (hin₂ a s)).not_gt hv.1
    · refine Filter.eventually_of_mem (((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)).mem_nhds hv) fun u hu => ?_
      show ψ (toSphereThree u) = e₁ (φ₁ u)
      rw [R.outside _ fun ⟨u', hu', e⟩ =>
          hu.1.not_ge (mem_closedBall_zero_iff.1 (toSphereThree_injective e ▸ hu')),
        (R.standard u (mem_closedBall_zero_iff.2 hu.2.le)).2]
  obtain ⟨G, hdG, hpicG, -, -, -, hiso, hlane, hcov, hstr, hcpn, hnr, hfr⟩ :=
    h₀.exists_flatReading hwp hkp B hB
      (fun _ hx _ hy e => R.gluing.injOn_comp_toSphereThree hx hy e)
      (fun _ hz => R.gluing.isLocalDiffeomorphAt_comp_toSphereThree hz) hshell G₀
      (HandleCalculus.image_toFramedLink (L₁.join L₂ hap) ▸ hd₀) hpic₀
  have hG := R.isFlatPicture hB hdG hpicG hlane hcov hstr hcpn hnr hfr
  -- the pushes
  obtain ⟨⟨D₁, hD₁, hrest₁, hpush₁⟩, D₂, hD₂, hrest₂, hpush₂⟩ :=
    exists_sumPush h₀.cut h₀.chart₁.1 h₀.chart₂.1
  exact closedValue_eq_sum_of_flatReading hmod hS hD (fun j => hwt (y j, x j)) hTX
    (fun j => hT₁ (y j, x j)) (fun j => hT₂ (y j, x j)) hrow hx hy hsum hwp hkp hD₁ hD₂
    R.framings₁ R.gluing₁ R.framings₂ R.gluing₂ hout₁ hin₂ R.framings R.gluing hDX
    (HandleCalculus.image_toFramedLink (L₁.join L₂ hap) ▸ hd₀) hcar₀ B hdG hG hiso
    (fun j H f' hH hf' => (hcut (y j, x j)).isPicturedAlong_farHalf hwp hkp hG hH hf'
      ((hcut (y j, x j)).strands_push₁ hrest₁ hpush₁ hD₁)
      ((hcut (y j, x j)).coupons_push₁ hwp hkp hrest₁ hpush₁ hD₁))
    (fun j K g' hK hg' => (hcut (y j, x j)).isPicturedAlong_nearHalf hwp hkp hG hK hg'
      ((hcut (y j, x j)).strands_push₂ hrest₂ hpush₂ hD₂)
      ((hcut (y j, x j)).coupons_push₂ hwp hkp hrest₂ hpush₂ hD₂))

/-- **Cuts along a separating sphere.**  A connected cobordism cut along a sphere with the balls in
two components of each cut, the figures the pairs of coupons to the row, has `D` times the sum
over the families of the closed values of the cuts. -/
theorem closedValue_eq_sum_of_separatingCuts {row : List (C × Bool)} (hrow : row ≠ []) {n : ℕ}
    {x : Fin n → (𝟙_ C ⟶ rowObj row)} {y : Fin n → (rowObj row ⟶ 𝟙_ C)}
    {x' : Fin n → (𝟙_ C ⟶ lineObj row)} {y' : Fin n → (lineObj row ⟶ 𝟙_ C)}
    (hx : ∀ a, labelArrow (⟨[], row, x' a⟩ : CouponLabel C (CouponColour C)) = Arrow.mk (x a))
    (hy : ∀ a, labelArrow (⟨row, [], y' a⟩ : CouponLabel C (CouponColour C)) = Arrow.mk (y a))
    (hsum : ∀ v : lineObj row ⟶ 𝟙_ C, v = ∑ a, endScalar k (x' a ≫ v) • y' a)
    (X : Closed C) (X' : (rowObj row ⟶ 𝟙_ C) × (𝟙_ C ⟶ rowObj row) → Closed C)
    (hXc : ConnectedSpace X.toBordismB.carrier) (ι : ℝ × ℝ × ℝ → X.toBordismB.carrier)
    (e : ∀ a, (X' a).toBordismB.carrier → X.toBordismB.carrier)
    (φ φ' : ∀ a, ℝ × ℝ × ℝ → (X' a).toBordismB.carrier)
    (hcut : ∀ a, X.IsSphereCut (X' a) (e a) (φ a) (φ' a) (capFigure row hrow a.1)
      (cupFigure row hrow a.2))
    (hι : ∀ a, ∀ z ∈ cutShell, e a (φ a z) = ι z)
    (hcomp : ∀ a, φ' a 0 ∉ connectedComponent (φ a 0)) :
    closedValue k (TensorCat.otherTwist C) D X =
      ∑ j, D * closedValue k (TensorCat.otherTwist C) D (X' (y j, x j)) := by
  obtain ⟨M, N₁, N₂, -, hN₁, hN₂, f, hf, P, Q, g₁, hg₁, g₂, hg₂, TX, T₁, T₂, φ₁, φ₂, e₁, e₂, hglue,
    -, hwt, -, hTX, hT₁, hT₂, hfig⟩ := exists_sumFigureModel hcut hι (0, 0) (hcomp _)
  rw [closedValue_eq_sum_of_sumFigureCuts hmod hS hD hrow hx hy hsum X P Q hwt M N₁
    N₂ f hf g₁ hg₁ g₂ hg₂ TX T₁ T₂ φ₁ φ₂ e₁ e₂ hTX hT₁ hT₂ hfig]
  exact Finset.sum_congr rfl fun j _ =>
    congrArg (D * ·) (closedValue_mul (anomaly_ne_zero hmod hS hD) (hglue _)).symm

end SkeinStructure.GraphBasis
