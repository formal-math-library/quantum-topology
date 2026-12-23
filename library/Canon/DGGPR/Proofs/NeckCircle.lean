import Canon.DGGPR.Proofs.NormalisedTrace
import Canon.Lyubashenko.Proofs.Bichrome.BundleCircle
import Canon.Lyubashenko.Proofs.Bichrome.GraphValue
import Canon.Lyubashenko.Proofs.Bichrome.SurgeryLaws

/-!
# Cutting a red circle round a row in space

With the trace normalised by `δ` at the cover of the unit, a flat red circle of framing number
zero round a blue row with a projective line is cut in graphs in space: the value is `δ` times
the sum over dual families of the values of the graphs with the two coupons.

## Main results

* `DGGPR.graphValue_neckCircle`: cutting the circle round a row in space.
-/

open CategoryTheory MonoidalCategory Limits TensorCat Real
open Canon Canon.SlicedTangle Canon.RibbonCategory Lyubashenko Lyubashenko.Bichrome
open Lyubashenko.Contraction Canon.Skein Canon.Skein.RibbonLevel


noncomputable section

universe v

namespace DGGPR

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] (hC : TensorCat.IsFiniteTensorCategory k C)
  (h1 : Simple (𝟙_ C)) {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) (hu : IsDistinguishedInvertible (𝟙_ C))
  {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} (hF : IsDualCoend (𝟭 C) F i) {w : F ⊗ F ⟶ 𝟙_ C}
  (hw : IsLeftCoendPairing F i w) (hnd : IsNondegeneratePairing w) {m : F ⊗ F ⟶ F}
  (hm : IsDualCoendMul (𝟭 C) hF m) {ε : F ⟶ 𝟙_ C} (hε : IsCoendCounit (𝟭 C) F i ε)
  {Λ : 𝟙_ C ⟶ F} (hΛ0 : Λ ≠ 0) (hΛ : IsTwoSidedIntegral m ε Λ)
  {γ : F ⟶ F} (hγ : IsDualCoendAntipode (𝟭 C) F i γ) (hΛγ : Λ ≫ γ = Λ)
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
  (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t) {δ : k} (hδ : δ ≠ 0)
  (hN : ∀ (P : C) (p : P ⟶ 𝟙_ C) (hp : IsUniversalProjectiveCover p) (L : P ⟶ P),
    i P ≫ (λ_ F).inv ≫ Λ ▷ F ≫ w = L ▷ (ᘁP : C) ≫ ε_ (ᘁP : C) P →
    t ⟨P, hp.projective⟩ L = δ)

include hC h1 hu ht hF hw hnd hm hε hγ hΛ0 hΛ hΛγ hδ hN in
/-- **Cutting a circle round a row in space.**  The flat circle `K` of framing number zero round
the straight blue row `s` of `G`, added to the link `L` in the red colour `ρ`, gives `δ` times
the sum over dual families `x`, `y` of the values with `L` of the graphs `G' n` that agree with
`G` off the cube and show the coupons `y n` and `x n` in it. -/
theorem graphValue_neckCircle :
    letI := toOtherRibbonCategory θ hθ
    ∀ {red : C → Prop} {ρ : C}, red ρ → ∀ {s : List (TangleEnd C)}, (∀ a ∈ s, ¬ red a.1) →
      ∀ hs : isProjective C (lineObj s),
      ∀ {A : Type v} [Fintype A] [DecidableEq A] (x : Module.Basis A k (𝟙_ C ⟶ lineObj s))
        (y : A → (lineObj s ⟶ 𝟙_ C)),
      (∀ a b, t ⟨lineObj s, hs⟩ (y a ≫ x b) = if a = b then 1 else 0) →
      ∀ {G : ClosedGraph C}, IsAdmissibleGraph red (isProjective C) G → ∀ {d : ℝ}, 0 < d →
        IsStraightRow (RibbonPicture.ofGraph G.1) s (Encircled.lane s.length) (-(1 + d))
          (1 + d) →
      ∀ {L K L' : SpatialFramedLink}, K.numComponents = 1 →
        (∀ i u, K.curve i u = !₂[3 / 4 * cos (2 * π * u), 0, -(3 / 4 * sin (2 * π * u))]) →
        (∀ i, K.framingNumber i = 0) →
        Disjoint L.toFramedLink.image (columnBox (-(1 + d)) (1 + d)) →
      ∀ (e : Fin L'.numComponents ≃ Fin L.numComponents ⊕ Fin K.numComponents),
        (∀ i, L'.toFramedLink.band i =
          Sum.elim L.toFramedLink.band K.toFramedLink.band (e i)) →
      ∀ (hd' : Disjoint L'.toFramedLink.image G.1.image) {G' : A → ClosedGraph C},
        (∀ n, IsAdmissibleGraph red (isProjective C) (G' n)) →
      ∀ (hd : ∀ n, Disjoint L.toFramedLink.image (G' n).1.image),
        (∀ n, (RibbonPicture.ofGraph (G' n).1).restrict closedBoxᶜ =
          (RibbonPicture.ofGraph G.1).restrict closedBoxᶜ) →
        (∀ n, IsDrawing ((RibbonPicture.ofGraph (G' n).1).restrict closedBox)
          ((SlicedTangle.couponDiagram (s := s) (t := []) (y n)).comp
            (SlicedTangle.couponDiagram (s := []) (t := s) (x n)))) →
        (∀ n, IsStraightRow (RibbonPicture.ofGraph (G' n).1) s (Encircled.lane s.length)
            (-(1 + d)) (-1) ∧
          IsStraightRow (RibbonPicture.ofGraph (G' n).1) s (Encircled.lane s.length) 1 (1 + d)) →
        graphValue (toRightCoendLeg i) Λ red (fun P f => t P f)
            (RibbonValue.redLoops ρ G L' hd') =
          δ * ∑ n, graphValue (toRightCoendLeg i) Λ red (fun P f => t P f)
            (RibbonValue.redLoops ρ (G' n) L (hd n)) := by
  let _ := toOtherRibbonCategory θ hθ
  intro red ρ hρ s hsb hs A _ _ x y hxy G hG d hd₀ hrow L K L' hK hcurve hframe hL e he hd'
    G' hG' hd hout hin hrow'
  exact graphValue_bundleCircle (isRightDualCoend_toRightCoendLeg hw.1) ht.2.1 ht.2.2.1 hρ
    (neckCutting_of_normalised hC h1 hθ hu hF hw hnd hm hε hΛ0 hΛ ht hδ hN hγ hΛγ
      true hρ hsb hs x y hxy)
    hG hd₀ hrow hK hcurve hframe hL e he hd' hG' hd hout hin hrow'

end DGGPR

end
