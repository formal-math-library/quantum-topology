/-
The closed value of a cobordism cut along a non-separating sphere.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.PieceReading
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.ReadingPicture
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.SelfColumn
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.SelfPeriod
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.SelfRead
import Canon.Homfly.GraphBasis.Proofs.Theory.Spans.Cut.Column
import Canon.Lyubashenko.Proofs.Bichrome.CouponPairCube

/-!
# The relation of cuts along a non-separating sphere

The cuts are read in models over space: the piece beside its two balls, the glued manifold beside
one more flat circle round the row in coordinates of the column.  The circle of Kirby colour is
cut by families of coupons and gives the dimension `D²` of the category, one component more
costs `D`, so the closed value is `D` times the sum of the values of the cuts.

## Main results

* `SkeinStructure.GraphBasis.closedValue_eq_sum_of_selfFigureCuts`
-/

open scoped Manifold ContDiff Topology
open CategoryTheory MonoidalCategory Set Function Filter
open Canon Canon.RibbonValue Canon.Skein Canon.Skein.RibbonLevel Canon.SlicedTangle
open BordismB RibbonGraphB DGGPR DGGPR.Spanning DGGPR.SphereSum
open Canon.CircleSurgery (windowMap boxShell)
open RibbonSkein.OtherBridge (labelArrow)
open Lyubashenko.Contraction (lineObj)

noncomputable section

namespace SkeinStructure.GraphBasis

universe w v u

/-- Euclidean three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Outside the cube a changed graph has the points of the graph. -/
private theorem image_subset_union_box {κ : Type*}
    {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*}
    {G G' : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) E3}
    (h : (RibbonPicture.ofGraph G'.1).restrict closedBoxᶜ =
      (RibbonPicture.ofGraph G.1).restrict closedBoxᶜ) :
    G'.1.image ⊆ G.1.image ∪ closedBox := fun z hz => by
  by_cases hb : z ∈ closedBox
  · exact .inr hb
  refine .inl ?_
  rw [← RibbonPicture.points_ofGraph] at hz ⊢
  rcases hz with ⟨d, hd, rfl⟩ | hz
  · exact .inl ⟨d, ((congrArg RibbonPicture.ribbons h).subset ⟨hd, hb⟩).1, rfl⟩
  · obtain ⟨w, hw, p, rfl⟩ := mem_iUnion₂.1 hz
    exact .inr (mem_iUnion₂.2
      ⟨w, ((congrArg RibbonPicture.coupons h).subset ⟨hw, p, hb⟩).1, p, rfl⟩)

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [IsModularCategory k C]
  [Fintype (Canon.SimpleClass C)] [∀ s : Canon.SimpleClass C, HasScalarEnd_o k s.rep] {D : k}
  (hmod : TensorCat.IsModular k (TensorCat.otherTwist C))
  (hS : ∀ X : C, Simple X → IsSimpleObject k X)
  (hD : D ^ 2 = TensorCat.premodularDim k (TensorCat.otherTwist C))

include hmod hS hD in
/-- **Cuts along a non-separating sphere.**  Families of coupons `y j`, `x j` on a row are, on the
line of the row, `y' j`, `x' j`, which cut a circle of Kirby colour round it.  When the models show
a connected closed cobordism cut along a sphere crossed by the row into the cuts with the figures
of all pairs of coupons, its value is `D` times the sum of the values of the cuts at the
families. -/
theorem closedValue_eq_sum_of_selfFigureCuts {row : List (C × Bool)} (hrow : row ≠ []) {n : ℕ}
    {x : Fin n → (𝟙_ C ⟶ rowObj row)} {y : Fin n → (rowObj row ⟶ 𝟙_ C)}
    {x' : Fin n → (𝟙_ C ⟶ lineObj row)} {y' : Fin n → (lineObj row ⟶ 𝟙_ C)}
    (hx' : ∀ j, labelArrow (⟨[], row, x' j⟩ : CouponLabel C (CouponColour C)) = Arrow.mk (x j))
    (hy' : ∀ j, labelArrow (⟨row, [], y' j⟩ : CouponLabel C (CouponColour C)) = Arrow.mk (y j))
    (hcutting : ∑ a : Canon.SimpleClass C, qdim k a.rep •
        (SlicedTangle.encircling (Coupon := CouponColour C) true row a.rep).eval _root_.id
          (fun _ _ f => f) = sphericalDim k C • ∑ j, y' j ≫ x' j)
    (X : Closed C) (X' : (rowObj row ⟶ 𝟙_ C) × (𝟙_ C ⟶ rowObj row) → Closed C)
    (hwt : ∀ a, (X' a).weight = X.weight) (hXc : ConnectedSpace X.toBordismB.carrier)
    (M N : BordismB.ClosedOrientedManifold 3) [ConnectedSpace M.carrier]
    [ConnectedSpace N.carrier]
    (f : X.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ M.carrier)
    (hf : X.toBordismB.orientation.Preserves M.orientation f)
    (g : ∀ a, (X' a).toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ N.carrier)
    (hg : ∀ a, (X' a).toBordismB.orientation.Preserves N.orientation (g a))
    (TX : InManifold C X.toBordismB.orientation)
    (T : ∀ a, InManifold C (X' a).toBordismB.orientation)
    (φ₁ φ₂ : E3 → N.carrier) (e : N.carrier → M.carrier)
    (hTX : X.HasClosedGraph TX) (hT : ∀ a, (X' a).HasClosedGraph (T a))
    (hcut : ∀ a, IsSelfFigureCut M N φ₁ φ₂ e (TX.mapDiffeomorph f hf)
      ((T a).mapDiffeomorph (g a) (hg a)) (capFigure row hrow a.1) (cupFigure row hrow a.2)) :
    closedValue k (TensorCat.otherTwist C) D X =
      ∑ j, D * closedValue k (TensorCat.otherTwist C) D (X' (y j, x j)) := by
  have : Nonempty N.carrier := inferInstance
  obtain ⟨fc, kc, hp⟩ := exists_isColumnProfile (List.length_pos_iff.2 hrow)
  -- the base cut
  have h₀ := hcut (0, 0)
  obtain ⟨R, hR⟩ := ((T (0, 0)).mapDiffeomorph (g (0, 0)) (hg (0, 0))).exists_graph_eq
  obtain ⟨RR⟩ := R.diagram.exists_realisation
  obtain ⟨L, τ, ψ, σ, hτ, hgl, hcore, -, hk₁, hk₂⟩ := h₀.exists_periodRead RR hR
  obtain ⟨Φ, hΦ, hΦp⟩ := exists_columnPush h₀.cut hp
  obtain ⟨L', U, hap, hn, τ', ψ', σ', Q, RQ, G₀, Mo, hU, ⟨hτJ, hgJ, hsp, hsn⟩, hwin,
      ⟨hQ, hd₀, hcar₀, hpic₀⟩, hMoL, hLf, hsub, hMo⟩ :=
    exists_pushedPeriod (A := Fin n) h₀ (fun j => hcut (y j, x j)) hp hΦp hΦ hgl hτ hk₁ hk₂ hcore
  obtain ⟨B, G, hdG, hpic, -, hiso, hstraight, hcol, ⟨-, hcurve, hframe⟩, hgerm⟩ :=
    h₀.exists_columnReading hp hU hgJ hwin G₀ hd₀ hpic₀
  have hd₀' : Disjoint (L'.join U hap).toFramedLink.image G₀.1.image :=
    HandleCalculus.image_toFramedLink (L'.join U hap) ▸ hd₀
  -- the graphs of the cuts
  have hrow' : IsStraightRow (RibbonPicture.ofGraph G.1) row (Encircled.lane row.length)
      (-(1 + 1 / 2)) (1 + 1 / 2) := by
    norm_num at hstraight ⊢
    exact hstraight
  choose G' hout hin hbelow habove hcoup hcores hframed using fun j =>
    exists_graph_couponPair_in_cube G (δ := 1 / 2) (by norm_num) hrow' (f := y' j) (g := x' j)
      (a₁ := 1 / 5) (b₁ := 2 / 5) (a₂ := 3 / 5) (b₂ := 4 / 5) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  choose Q' RQ' hQ' hcar' using fun j =>
    (hcut (y j, x j)).exists_pieceReading hp hΦp hΦ hgl hgJ hwin Mo B
      (subset_iUnion (fun j => (((T (y j, x j)).mapDiffeomorph (g (y j, x j))
        (hg (y j, x j))).mapDiffeomorph Φ hΦ).carrier) j)
      hsub hMo hdG hpic hstraight (fun z hz => hgerm z hz) (G' := G' j)
      ⟨hout j, hcoup j, hcores j, hframed j⟩ (hy' j) (hx' j)
  -- the link moved with the column
  let e12 : Fin ((L'.join U hap).stage B 1).toFramedLink.numComponents ≃
      Fin (L'.stage B 1).toFramedLink.numComponents ⊕
        Fin (U.stage B 1).toFramedLink.numComponents :=
    finSumFinEquiv.symm
  have hband : ∀ a, ((L'.join U hap).stage B 1).toFramedLink.band a =
      Sum.elim (L'.stage B 1).toFramedLink.band (U.stage B 1).toFramedLink.band (e12 a) :=
    SpatialFramedLink.band_join_stage_one hap B
  have hsplit := hdG
  rw [FramedLink.image_eq_union e12 hband, disjoint_union_left] at hsplit
  have hd' : ∀ j, Disjoint (L'.stage B 1).toFramedLink.image (G' j).1.image := fun j =>
    (disjoint_union_right.2 ⟨hsplit.1, hcol.mono_right ((closedBox_subset_columnBox
      (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans (by norm_num))⟩).mono_right
      (image_subset_union_box (hout j))
  choose hd₁ hv₁ using fun j => exists_kirbyValue_pullback (k := k) (G := G' j) (L := L)
    (L' := L'.stage B 1) hn (Mo.trans B)
    (fun b s => congrArg (B.toFun 1) (hMoL b s))
    (fun b => (L'.framingNumber_stage B b).trans (hLf b)) (hd' j)
  have hneck := kirbyValue_bundleCircle (k := k) hcutting (δ := 1 / 2) (by norm_num) hrow'
    (L := L'.stage B 1) (K := U.stage B 1) (L' := (L'.join U hap).stage B 1) hU.1 hcurve hframe
    (by norm_num at hcol ⊢; exact hcol) e12 hband hdG (G' := G') hd' hout hin
    (fun j => ⟨hbelow j, habove j⟩)
  have hsum : RibbonValue.kirbyValue k G₀ (L'.join U hap) = sphericalDim k C * ∑ j,
      RibbonValue.kirbyValue k (RibbonValue.moved (G' j) (Mo.trans B).symm) L := by
    rw [kirbyValue_eq_of_isIsotopic_redLoops hd₀' hdG (fun ρ => hiso ρ hd₀'), hneck]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => (hv₁ j).symm)
  have hconn : ∀ a, ConnectedSpace (X' a).toBordismB.carrier := fun a =>
    (g a).symm.surjective.connectedSpace (g a).symm.continuous
  have hterm : ∀ j, closedValue k (TensorCat.otherTwist C) D (X' (y j, x j)) =
      (D / gaussSumInv k C) ^ X.weight * ((D ^ (L.numComponents + 1))⁻¹ *
        (gaussSumInv k C / D) ^ ((L.sigmaPos : ℤ) - L.sigmaNeg) *
        RibbonValue.kirbyValue k (RibbonValue.moved (G' j) (Mo.trans B).symm) L) := fun j => by
    rw [← hwt (y j, x j)]
    have := hconn (y j, x j)
    exact closedValue_eq_kirbyValue_link hmod hS hD N ((g _).trans Φ)
      ((hg _).diffeomorph_trans hΦ) (hT _) (Q' j)
      ((hQ' j).trans (InManifold.mapDiffeomorph_mapDiffeomorph_of_eq _ _ _ _ _ _ _ fun _ => rfl))
      (RQ' j) L _ (hd₁ j) hτ hgl (hcar' j)
  rw [closedValue_eq_kirbyValue_link hmod hS hD M f hf hTX Q hQ RQ _ G₀ hd₀' hτJ hgJ
      hcar₀, hsum, hsp, hsn, show (L'.join U hap).numComponents = L.numComponents + 1 by
      show L'.numComponents + U.numComponents = _
      rw [hn, hU.1]]
  have hD' : D ^ 2 = sphericalDim k C :=
    (hD.trans premodularDim_eq_gaussSum_mul).trans
      (Canon.gaussSum_mul_gaussSumInv IsModularCategory.isUnit_sMatrix)
  simp only [hterm, ← hD', Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hD0 : D ≠ 0 := ne_zero_of_sq_eq (hD.trans premodularDim_eq_gaussSum_mul)
  field_simp
  ring

end SkeinStructure.GraphBasis

end
