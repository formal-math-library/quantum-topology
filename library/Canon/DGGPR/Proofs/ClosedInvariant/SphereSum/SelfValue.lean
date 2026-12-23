/-
The value of a cobordism cut along a non-separating sphere, from a reading across the column.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.PartValue
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.PieceReading
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.PulledValue
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.ReadingPicture
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.RowDual
import Canon.DGGPR.Proofs.ClosedInvariant.TradeClosed
import Canon.DGGPR.Proofs.NeckCircle
import Canon.DGGPR.Proofs.Spanning.Neck.RowColour
import Canon.Lyubashenko.Proofs.Bichrome.CouponPairCube
import Canon.Lyubashenko.Proofs.Bichrome.FreshColours
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.SumMoved

/-!
# The value of a non-separating cut

The glued manifold is read in coordinates in which the row runs straight through a flat circle of
framing zero, with the rest of the link that of the piece moved.  Cutting the circle by dual
families gives the readings of the pushed cuts, so the value is `D` times the sum of theirs: the
circle gives `Δ₊ Δ₋ = D²` and one component more costs `D`.

## Main results

* `DGGPR.SphereSum.eq_sum_of_column`
-/

open scoped Manifold ContDiff Topology Real
open CategoryTheory MonoidalCategory Limits TensorCat Set Function Filter
open Canon Canon.SlicedTangle Canon.RibbonCategory Lyubashenko Lyubashenko.Bichrome
open Lyubashenko.Contraction Canon.Skein Canon.Skein.RibbonLevel
open BordismB RibbonGraphB DGGPR.Spanning
open Canon.CircleSurgery (windowMap boxShell)
open RibbonSkein.OtherBridge (labelArrow)

noncomputable section

universe v

namespace DGGPR.SphereSum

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

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] (hC : TensorCat.IsFiniteTensorCategory k C)
  (h1 : Simple (𝟙_ C)) {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) (hu : IsDistinguishedInvertible (𝟙_ C))
  {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} (hF : IsDualCoend (𝟭 C) F i) {w : F ⊗ F ⟶ 𝟙_ C}
  (hw : IsLeftCoendPairing F i w) (hnd : IsNondegeneratePairing w) {m : F ⊗ F ⟶ F}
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

include hC h1 hθ hu hw hnd hm hε hθF hΛ hΛi hdp hdm hd hD ht hN hZ in
/-- **The value from a reading across the column.**  The glued cobordism is read beside the link
`L'` and a circle `U`; in the coordinates `B` the graph runs straight through the column and the
circle is flat round it, and the motion `Mo` carries the piece's readings of the pushed cuts to
those of their images.  Then the value is `D` times the sum of the values of the cuts. -/
theorem eq_sum_of_column :
    letI := toOtherRibbonCategory θ hθ
    ∀ {X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
        DecoratedSurface.empty} {n : ℕ} {X' : Fin n → DecoratedCobordism
          (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty},
      X.IsAdmissible → (∀ a, (X' a).IsAdmissible) → (∀ a, (X' a).weight = X.weight) →
      ConnectedSpace X.toBordismB.carrier →
    ∀ {M N : BordismB.ClosedOrientedManifold 3} [ConnectedSpace N.carrier]
      {f : X.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ M.carrier}
      {hf : X.toBordismB.orientation.Preserves M.orientation f}
      {g : ∀ a, (X' a).toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ N.carrier}
      {hg : ∀ a, (X' a).toBordismB.orientation.Preserves N.orientation (g a)}
      {TX : InManifold C X.toBordismB.orientation}
      {T : ∀ a, InManifold C (X' a).toBordismB.orientation},
      X.HasClosedGraph TX → (∀ a, (X' a).HasClosedGraph (T a)) →
    ∀ {row : List (C × Bool)} {hrow : row ≠ []} (h : ∃ a ∈ row, Projective a.1)
      (x : Module.Basis (Fin n) k (𝟙_ C ⟶ rowObj row)) (y : Fin n → (rowObj row ⟶ 𝟙_ C)),
      (∀ a b, t ⟨rowObj row, isProjective_rowObj row h⟩ (y a ≫ x b) = if a = b then 1 else 0) →
    ∀ {φ₁ φ₂ : E3 → N.carrier} {e : N.carrier → M.carrier} {fc kc : ℝ → ℝ},
      IsColumnProfile row.length fc kc →
      (∀ a, IsSelfFigureCut M N φ₁ φ₂ e (TX.mapDiffeomorph f hf)
        ((T a).mapDiffeomorph (g a) (hg a)) (capFigure row hrow (y a)) (cupFigure row hrow (x a))) →
    ∀ {Φ : N.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N.carrier}, IsColumnPush φ₁ φ₂ kc Φ →
    ∀ (hΦ : N.orientation.Preserves N.orientation Φ)
      {L L' U : SpatialFramedLink} {τ : Fin L.numComponents → ℝ × ℂ → E3}
      {ψ : SphereThree → N.toOther.carrier} {σ : Fin L.numComponents → ℝ × ℂ → N.toOther.carrier}
      (_ : L.toLink.HasTubeFramings τ L.framingNumber)
      (_ : L.toLink.IsSurgeryGluing N.toOther.orientation τ ψ σ)
      {hap : L'.IsApart U} (hn : L'.numComponents = L.numComponents)
      {τ' : Fin (L'.join U hap).numComponents → ℝ × ℂ → E3}
      {ψ' : SphereThree → M.toOther.carrier}
      {σ' : Fin (L'.join U hap).numComponents → ℝ × ℂ → M.toOther.carrier},
      (L'.join U hap).toLink.HasTubeFramings τ' (L'.join U hap).framingNumber →
      (L'.join U hap).toLink.IsSurgeryGluing M.toOther.orientation τ' ψ' σ' →
      (L'.join U hap).sigmaPos = L.sigmaPos → (L'.join U hap).sigmaNeg = L.sigmaNeg →
      U.numComponents = 1 →
      (∀ z ∈ range boxShell, ‖z‖ ≤ 3 → windowMap z ∉ (L'.join U hap).toLink.image ∧
        ψ' (toSphereThree (windowMap z)) = e (φ₁ z)) →
    ∀ {Q : InManifold.Drawing C M.orientation} {RQ : Q.diagram.Realisation},
      Q.graph = TX.mapDiffeomorph f hf →
    ∀ {G₀ : ClosedGraph C} (hd₀ : Disjoint (L'.join U hap).toFramedLink.image G₀.1.image),
      EmbeddedRibbonGraph.IsCarriedBy (ψ' ∘ toSphereThree) G₀.1
        (RQ.embedded Q.diagram.colourLabelling Q.isEmbeddingOn Q.support_subset_nhd
          Q.diagram.not_isFree_empty).1 →
    ∀ (Mo B : AmbientIsotopy),
      (∀ a s, L'.curve a s = Mo.toFun 1 (L.curve (Fin.cast hn a) s)) →
      (∀ a, L'.framingNumber a = L.framingNumber (Fin.cast hn a)) →
      (⋃ a, (((T a).mapDiffeomorph (g a) (hg a)).mapDiffeomorph Φ hΦ).carrier) ⊆
        (ψ ∘ toSphereThree) '' L.toLink.imageᶜ →
      (∀ z ∉ L.toLink.image, ψ (toSphereThree z) ∈
        (⋃ a, (((T a).mapDiffeomorph (g a) (hg a)).mapDiffeomorph Φ hΦ).carrier) →
        Mo.toFun 1 z ∉ (L'.join U hap).toLink.image ∧
          ∀ᶠ z' in 𝓝 z, ψ' (toSphereThree (Mo.toFun 1 z')) = e (ψ (toSphereThree z'))) →
    ∀ {G : ClosedGraph C} (hdG : Disjoint ((L'.join U hap).stage B 1).toFramedLink.image G.1.image),
      IsPicturedAlong (ψ' ∘ toSphereThree ∘ B.symm.toFun 1) G (TX.mapDiffeomorph f hf) →
      G₀.IsIsotopic G →
      (∀ ρ, (RibbonValue.redLoops ρ G₀ (L'.join U hap) hd₀).IsIsotopic
        (RibbonValue.redLoops ρ G ((L'.join U hap).stage B 1) hdG)) →
      IsStraightRow (RibbonPicture.ofGraph G.1) row (Encircled.lane row.length)
        (-(3 / 2)) (3 / 2) →
      Disjoint (L'.stage B 1).toFramedLink.image (columnBox (-(3 / 2)) (3 / 2)) →
      (∀ a u, (U.stage B 1).curve a u =
        !₂[3 / 4 * Real.cos (2 * π * u), 0, -(3 / 4 * Real.sin (2 * π * u))]) →
      (∀ a, (U.stage B 1).framingNumber a = 0) →
      (∀ z : E3, z ∈ G.1.image ∩ columnBox (-(3 / 2)) (3 / 2) ∨ z ∈ columnBox (1 / 5) (4 / 5) →
        B.symm.toFun 1 =ᶠ[𝓝 z] windowMap ∘ columnPlace fc kc) →
      Z X = ∑ a, D * Z (X' a) := by
  let _ := toOtherRibbonCategory θ hθ
  intro X n X' hX hX' hwt hXc M N _ f hf g hg TX T hTX hT row hrow h x y hxy φ₁ φ₂ e fc kc hp hcut
    Φ hΦp hΦ L L' U τ ψ σ hτ hgl hap hn τ' ψ' σ' hτJ hgJ hsp hsn hU hwin Q RQ hQ G₀ hd₀ hcar₀
    Mo B hMoL hLf hsub hMo G hdG hpic hiso₀ hiso hstraight hcol hcurve hframe hgerm
  have he : ∀ X : C, i X ≫ ε = ε_ (ᘁX : C) X := fun X => by simpa using hε.2 X
  obtain ⟨γ, hγ, hΛγ⟩ := exists_antipode_fixing hC h1 hu hF hm he hΛi
  have hl := isProjective_lineObj row h
  obtain ⟨x', y', hxy', hy', hx'⟩ := exists_line_dualFamily ht.2.2.1 hl x y hxy
  have hrow' : IsStraightRow (RibbonPicture.ofGraph G.1) row (Encircled.lane row.length)
      (-(1 + 1 / 2)) (1 + 1 / 2) := by
    norm_num at hstraight ⊢
    exact hstraight
  choose G' hout hin hbelow habove hcoup hcores hframed using fun a =>
    exists_graph_couponPair_in_cube G (δ := 1 / 2) (by norm_num) hrow' (f := y' a) (g := x' a)
      (a₁ := 1 / 5) (b₁ := 2 / 5) (a₂ := 3 / 5) (b₂ := 4 / 5) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hNne : Nonempty N.carrier := inferInstance
  choose Q' RQ' hQ' hcar' using fun a =>
    (hcut a).exists_pieceReading hp hΦp hΦ hgl hgJ hwin Mo B
      (subset_iUnion (fun a => (((T a).mapDiffeomorph (g a) (hg a)).mapDiffeomorph Φ hΦ).carrier) a)
      hsub hMo hdG hpic hstraight hgerm (G' := G' a)
      ⟨hout a, hcoup a, hcores a, hframed a⟩ (hy' a) (hx' a)
  -- the colours to avoid
  obtain ⟨SG, hSG, hSG'⟩ := exists_finite_forall_isAdmissibleGraph (I := isProjective C) G
    (by norm_num : (-(3 / 2) : ℝ) ≤ 3 / 2) hstraight h
  obtain ⟨SX, hSX, hvX⟩ := hZ.eq_redValue_of_reading hC h1 hθ hu hm hε hθF hΛ hΛi hdp hdm hd hD
    ht hX M f hf hTX Q hQ RQ
  have hconn : ∀ a, ConnectedSpace (X' a).toBordismB.carrier := fun a =>
    (g a).symm.surjective.connectedSpace (g a).symm.continuous
  choose S hS hvS using fun a =>
    hZ.eq_redValue_of_reading hC h1 hθ hu hm hε hθF hΛ hΛi hdp hdm hd hD ht (hX' a)
      (hc := hconn a) N ((g a).trans Φ) ((hg a).diffeomorph_trans hΦ) (hT a) (Q' a)
      ((hQ' a).trans (InManifold.mapDiffeomorph_mapDiffeomorph_of_eq _ _ _ _ _ _ _ fun _ => rfl))
      (RQ' a)
  obtain ⟨ρ, hρ⟩ := exists_freshColour hC h1 ((hSX.union hSG).union (finite_iUnion hS))
  simp only [mem_union, mem_iUnion, not_or, not_exists] at hρ
  obtain ⟨⟨hρX, hρG⟩, hρS⟩ := hρ
  obtain ⟨hGA, hblue⟩ := hSG' ρ hρG
  have hG₀A : IsAdmissibleGraph (fun W => W = ρ) (isProjective C) G₀ :=
    hGA.of_isIsotopic (Relation.EqvGen.symm _ _ hiso₀)
  have hG'A : ∀ a, IsAdmissibleGraph (fun W => W = ρ) (isProjective C) (G' a) := fun a =>
    hGA.of_couponPair hblue (by norm_num : (0 : ℝ) < 1 / 2) hrow' (hout a) (habove a) (by
      intro c hc b hb
      rw [hcoup a] at hc
      rcases hc with rfl | rfl <;> simpa using hb)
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
  have hd' : ∀ a, Disjoint (L'.stage B 1).toFramedLink.image (G' a).1.image := fun a =>
    (disjoint_union_right.2 ⟨hsplit.1, hcol.mono_right ((closedBox_subset_columnBox
      (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans (by norm_num))⟩).mono_right
      (image_subset_union_box (hout a))
  choose hd₁ hA₁ hv₁ using fun a => exists_graphValue_pullback (α := Λ) (red := fun W => W = ρ)
    (isRightDualCoend_toRightCoendLeg hF) ht.2.1 ht.2.2.1 ρ (hG'A a) (L := L)
    (L' := L'.stage B 1) hn (Mo.trans B)
    (fun b s => congrArg (B.toFun 1) (hMoL b s))
    (fun b => (L'.framingNumber_stage B b).trans (hLf b)) (hd' a)
  have hneck := graphValue_neckCircle hC h1 hθ hu hF hw hnd hm hε hΛ hΛi hγ hΛγ ht
    (δ := dp * dm) hd hN (red := fun W => W = ρ) rfl hblue hl
    (x'.reindex Equiv.ulift.{v}.symm) (fun a => y' a.down)
    (fun a b => by
      rw [Module.Basis.reindex_apply]
      exact (hxy' a.down b.down).trans (if_congr ULift.down_inj rfl rfl))
    hGA (by norm_num : (0 : ℝ) < 1 / 2) hrow'
    (L := L'.stage B 1) (K := U.stage B 1) (L' := (L'.join U hap).stage B 1) hU hcurve hframe
    (by norm_num at hcol ⊢; exact hcol) e12 hband hdG
    (G' := fun a => G' a.down) (fun a => hG'A _) (fun a => hd' _) (fun a => hout _)
    (fun a => by simpa using hin a.down) (fun a => ⟨hbelow _, habove _⟩)
  have hsum : graphValue (toRightCoendLeg i) Λ (fun W => W = ρ) (fun P f => t P f)
      (RibbonValue.redLoops ρ G₀ (L'.join U hap) hd₀) = dp * dm * ∑ a,
        graphValue (toRightCoendLeg i) Λ (fun W => W = ρ) (fun P f => t P f)
          (RibbonValue.redLoops ρ (RibbonValue.moved (G' a) (Mo.trans B).symm) L (hd₁ a)) := by
    rw [Lyubashenko.Bichrome.graphValue_eq_of_isIsotopic (isRightDualCoend_toRightCoendLeg hF)
      ht.2.1 ht.2.2.1 (hG₀A.withLoops _ _ _) (hiso ρ), hneck]
    exact congrArg _ ((Equiv.ulift.sum_comp fun a =>
      graphValue (toRightCoendLeg i) Λ (fun W => W = ρ) (fun P f => t P f)
        (RibbonValue.redLoops ρ (G' a) (L'.stage B 1) (hd' a))).trans
      (Finset.sum_congr rfl fun a _ => (hv₁ a).symm))
  rw [hvX ρ hρX _ _ _ _ G₀ hd₀ hτJ hgJ hcar₀ hG₀A, hsum,
    Finset.sum_congr rfl fun a _ => congrArg (D * ·)
      (hvS a ρ (hρS a) L τ ψ σ _ (hd₁ a) hτ hgl (hcar' a) (hA₁ a)),
    hsp, hsn, show (L'.join U hap).numComponents = L.numComponents + 1 by
      show L'.numComponents + U.numComponents = _
      rw [hn, hU]]
  simp only [hwt, Finset.mul_sum, ← hD]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hD0 : D ≠ 0 := fun h0 => hd (by rw [← hD, h0]; simp)
  field_simp
  ring

end DGGPR.SphereSum

end
