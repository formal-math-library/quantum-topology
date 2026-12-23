/-
Local modifications of readings.
-/
import Canon.Bridge.Proofs.CGP.Colours
import Canon.Bridge.Proofs.CGP.Exists.GraphLift
import Canon.Bridge.Proofs.CGP.Exists.Lift
import Canon.Bridge.Proofs.CGP.State.ValueModification.Box
import Canon.Bridge.Proofs.CGP.State.ValueModification.InsertColours
import Canon.Bridge.Proofs.CGP.State.ValueModification.InsertPicture
import Canon.Bridge.Proofs.CGP.State.ValueModification.Legs
import Canon.Bridge.Proofs.CGP.State.ValueModification.ModelModification
import Canon.Bridge.Proofs.CGP.Picture.LiftGraph
import Canon.Bridge.Proofs.CGP.State.ValueSurgery
import Canon.Bridge.Proofs.Skein.Ribbon.Drawable
import Canon.Bridge.Proofs.Skein.Ribbon.PictureUnique
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.BoxStrand
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.ModificationGraph
import Canon.Other.Proofs.Manifold.RibbonGraphCover

/-!
# A local modification is read by a local modification

A local modification of a drawn compatible triple in a manifold modelled on space is read by a
local modification, at a projective strand, of a triple diffeomorphic to a reading of the first.

## Main results

* `CGP.exists_pulledBack`, `CGP.exists_drawing_of_isPictureOf`: the pulled-back graph, its drawing.
* `CGP.exists_isLocalModification_reading`: the two readings and the local modification.
-/

open CategoryTheory MonoidalCategory Set Function AlgebraicTopology QuantumGroup UnrolledSl2
open scoped Manifold ContDiff
open RibbonSkein.OtherBridge (SpaceChart IsPictureOf isPictureOf_embedded exists_isUprightIn
  exists_lift_graph_eq not_isFree_graphOf)
open Canon (ClosedEmbeddedRibbonGraph CouponColour CouponLabel EmbeddedRibbonGraph)

noncomputable section

namespace CGP

namespace ModelBox

section

variable {κ : Type*} {Coupon : List (Canon.TangleEnd κ) → List (Canon.TangleEnd κ) → Type*}
  {P V W : κ}

/-- What two coupons, one over the other, draw as coupons: their two boxes. -/
theorem drawnCoupons_twoCoupons (f : Coupon [(P, true)] [(V, true), (W, true)])
    (g : Coupon [(V, true), (W, true)] [(P, true)]) :
    (⟨[⟨[], .coupon f, []⟩, ⟨[], .coupon g, []⟩], rfl, rfl, rfl⟩ :
        Canon.SlicedTangle κ Coupon [(P, true)] [(P, true)]).drawnCoupons =
      {(CouponLabel.mk _ _ f, fun p : (Icc (0 : ℝ × ℝ) 1 : Set (ℝ × ℝ)) =>
          Canon.SlicedTangle.couponBox (0 : ℕ) 0 (p : ℝ × ℝ)),
       (CouponLabel.mk _ _ g, fun p : (Icc (0 : ℝ × ℝ) 1 : Set (ℝ × ℝ)) =>
          Canon.SlicedTangle.couponBox (1 : ℕ) 0 (p : ℝ × ℝ))} := by
  ext ⟨l, C⟩
  constructor
  · rintro ⟨k, x, hx, hgen, hC⟩
    obtain ⟨s, t, bx⟩ := l
    simp only at hgen
    rcases k with _ | _ | k
    · cases hx; cases hgen
      exact Or.inl (Prod.ext rfl (funext fun p => (hC p).trans (by simp)))
    · cases hx; cases hgen
      exact Or.inr (Prod.ext rfl (funext fun p => (hC p).trans (by simp)))
    · cases hx
  · rintro (h | h)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
      exact ⟨0, _, rfl, rfl, fun p => by simp⟩
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
      exact ⟨1, _, rfl, rfl, fun p => by simp⟩

end

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C]
  [Canon.RibbonCategory C] {C' : Type*} [Category C'] [MonoidalCategory C'] [RightRigidCategory C']
  [BraidedCategory C'] [Canon.RibbonCategory C'] {Φ : C ⥤ C'} [Φ.Braided]
  (D : Bridge.RibbonTransfer Φ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {A B : RibbonGraphB.Boundary C} {Δ : RibbonGraphB.Diagram A B} (R : Δ.Realisation)
  {ψ : ℝ × ℝ × ℝ → M} {N : Set (ℝ × ℝ × ℝ)} (hψ : RibbonGraphB.IsEmbeddingOn I ψ N)
  (hU : Δ.support ⊆ N) (hfree : ∀ b, ¬Δ.graph.IsFree b)

/-- The strands of a realisation with translated colours are the translated strands. -/
theorem strandsAlong_labelling (U : Set M) :
    (R.embedded (D.labelling Δ.colouring) hψ hU hfree).1.strandsAlong I id U =
      Prod.map Φ.obj id '' (R.embedded Δ.colourLabelling hψ hU hfree).1.strandsAlong I id U := by
  ext q
  constructor
  · rintro ⟨e, t, ht, hU', rfl⟩
    rcases e with i | i
    · exact ⟨_, ⟨Sum.inl i, t, ht, hU', rfl⟩, rfl⟩
    · exact ⟨_, ⟨Sum.inr i, t, ht, hU', rfl⟩, rfl⟩
  · rintro ⟨_, ⟨e, t, ht, hU', rfl⟩, rfl⟩
    rcases e with i | i
    · exact ⟨Sum.inl i, t, ht, hU', rfl⟩
    · exact ⟨Sum.inr i, t, ht, hU', rfl⟩

/-- The coupons of a realisation with translated colours are the translated coupons. -/
theorem couponsAlong_labelling :
    (R.embedded (D.labelling Δ.colouring) hψ hU hfree).1.couponsAlong id =
      Prod.map (CouponLabel.mapColours Φ.obj D.translateCoupon) id ''
        (R.embedded Δ.colourLabelling hψ hU hfree).1.couponsAlong id := by
  rw [EmbeddedRibbonGraph.couponsAlong, EmbeddedRibbonGraph.couponsAlong, ← Set.range_comp]
  exact congrArg range (funext fun c => Prod.ext (D.labelling_eq_mapColours Δ c) rfl)

end ModelBox

attribute [local instance] Bridge.weightRibbon

variable {r : ℕ} [NeZero r] [r.AtLeastTwo]

omit [NeZero r] in
/-- A modification in a box by coupons through a colour that is equal to `V_α`. -/
private theorem isLocalModification_of_eq {Y : Canon.ColouredTriple r}
    {φ : EuclideanSpace ℝ (Fin 3) → Y.manifold.carrier}
    {P V W : Canon.UnrolledWeightModule r} {α : ℂ}
    (hV : V = Canon.UnrolledWeightModule.highestWeightModule r α)
    (f : CouponColour (Canon.UnrolledWeightModule r) [(P, true)] [(V, true), (W, true)])
    (g : CouponColour (Canon.UnrolledWeightModule r) [(V, true), (W, true)] [(P, true)])
    (hbox : Y.IsModificationBox P φ) (hα : ∀ n : ℤ, α ≠ n) (hfg : f ≫ g = 𝟙 _)
    {G : EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
      (CouponColour (Canon.UnrolledWeightModule r)) (𝓡 3) Y.manifold.carrier}
    {ω' : Canon.singularHomology 1 ↥G.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hs : G.strandsAlong (𝓡 3) id (φ '' Canon.ColouredTriple.modificationBox) =
      Canon.placeStrand φ '' (Canon.ColouredTriple.modificationDiagram f g).drawnStrands)
    (hc : G.strandsAlong (𝓡 3) id (φ '' Canon.ColouredTriple.modificationBox)ᶜ =
      Y.graph.strandsAlong (𝓡 3) id (φ '' Canon.ColouredTriple.modificationBox)ᶜ)
    (hk : G.couponsAlong id = Y.graph.couponsAlong id ∪
      (fun q ↦ (q.1, φ ∘ q.2)) '' (Canon.ColouredTriple.modificationDiagram f g).drawnCoupons)
    (hcomp : ∃ hG, Canon.ColouredTriple.IsCompatible ⟨Y.manifold, G, hG, ω'⟩)
    (hag : Y.AgreesOutside G ω' (φ '' Canon.ColouredTriple.modificationBox)) :
    Y.IsLocalModification G ω' := by
  subst hV
  exact Canon.ColouredTriple.isLocalModification_iff.2
    ⟨φ, P, W, α, f, g, hbox, hα, hfg, hs, hc, hk, hcomp, hag⟩

variable {X₀ : Canon.ClosedOrientedManifold 3}
  {T T' : RibbonGraphB.InManifold (WeightModuleB r) (Manifold.Orientation.ofOther X₀.orientation)}
  {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
  {w' : singularCohomologyB ℤ ↥(T'.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}

open ModelBox in
/-- **The graph with the two coupons, its colours pulled back.**  A graph that covers in a box what
two translated coupons draw, and off it what a reading of a drawing covers, is the translation of a
graph that covers the same with the colours of the drawing. -/
theorem exists_pulledBack {P₁ : RibbonGraphB.InManifold.Drawing (WeightModuleB r)
      (Manifold.Orientation.ofOther X₀.orientation)} (R₁ : P₁.diagram.Realisation)
    {φ : EuclideanSpace ℝ (Fin 3) → X₀.carrier} {P V W : WeightModuleB r}
    (k : CouponColour (WeightModuleB r) [(P, true)] [(V, true), (W, true)])
    (l : CouponColour (WeightModuleB r) [(V, true), (W, true)] [(P, true)])
    {G : EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
      (CouponColour (Canon.UnrolledWeightModule r)) (𝓡 3) X₀.carrier} (hG : G.numEnds = 0)
    (hs : G.strandsAlong (𝓡 3) id (φ '' Canon.ColouredTriple.modificationBox) =
      Canon.placeStrand φ '' (Canon.ColouredTriple.modificationDiagram
        ((Bridge.transfer r).translateCoupon k)
        ((Bridge.transfer r).translateCoupon l)).drawnStrands)
    (hcs : G.strandsAlong (𝓡 3) id (φ '' Canon.ColouredTriple.modificationBox)ᶜ =
      (R₁.embedded (weightLabelling P₁.diagram.colouring) P₁.isEmbeddingOn P₁.support_subset_nhd
        P₁.diagram.not_isFree_empty).1.strandsAlong (𝓡 3) id
          (φ '' Canon.ColouredTriple.modificationBox)ᶜ)
    (hck : G.couponsAlong id =
      (R₁.embedded (weightLabelling P₁.diagram.colouring) P₁.isEmbeddingOn P₁.support_subset_nhd
        P₁.diagram.not_isFree_empty).1.couponsAlong id ∪
      (fun q ↦ (q.1, φ ∘ q.2)) '' (Canon.ColouredTriple.modificationDiagram
        ((Bridge.transfer r).translateCoupon k)
        ((Bridge.transfer r).translateCoupon l)).drawnCoupons) :
    ∃ S : ClosedEmbeddedRibbonGraph (WeightModuleB r) (CouponColour (WeightModuleB r)) (𝓡 3)
        X₀.carrier,
      S.1.strandsAlong (𝓡 3) id (φ '' Canon.ColouredTriple.modificationBox) =
        Canon.placeStrand φ '' {q | ∃ i : Fin 6, ∃ z ∈ Icc (legBase i) (legBase i + 1 / 3),
          q = (![P, V, W, V, W, P] i, legPoint (legSide i) z,
            Canon.directionOf (legVelocity (legSide i) z))} ∧
      S.1.strandsAlong (𝓡 3) id (φ '' Canon.ColouredTriple.modificationBox)ᶜ =
        (R₁.embedded P₁.diagram.colourLabelling P₁.isEmbeddingOn P₁.support_subset_nhd
          P₁.diagram.not_isFree_empty).1.strandsAlong (𝓡 3) id
            (φ '' Canon.ColouredTriple.modificationBox)ᶜ ∧
      S.1.couponsAlong id =
        (R₁.embedded P₁.diagram.colourLabelling P₁.isEmbeddingOn P₁.support_subset_nhd
          P₁.diagram.not_isFree_empty).1.couponsAlong id ∪
        {(CouponLabel.mk _ _ k, fun p : (Icc (0 : ℝ × ℝ) 1 : Set (ℝ × ℝ)) =>
            φ (Canon.SlicedTangle.couponBox (0 : ℕ) 0 (p : ℝ × ℝ))),
         (CouponLabel.mk _ _ l, fun p : (Icc (0 : ℝ × ℝ) 1 : Set (ℝ × ℝ)) =>
            φ (Canon.SlicedTangle.couponBox (1 : ℕ) 0 (p : ℝ × ℝ)))} ∧
      EmbeddedRibbonGraph.IsCarriedBy id G
        (S.substitute (Bridge.toOtherModule r).obj (Bridge.transfer r).translateCoupon).1 := by
  -- its colours pulled back
  obtain ⟨f₂, g₂, h₁, h₂, h₃, h₄⟩ := Canon.exists_inverse_mapColours
    (f := (Bridge.toOtherModule r).obj) (g := (Bridge.transfer r).translateCoupon)
    (Bridge.moduleEquiv r).bijective fun s t =>
      ⟨(Bridge.transfer r).translateCoupon_injective,
        (Bridge.transfer r).translateCoupon_surjective⟩
  let S : ClosedEmbeddedRibbonGraph (WeightModuleB r) (CouponColour (WeightModuleB r)) (𝓡 3)
      X₀.carrier := Canon.ClosedEmbeddedRibbonGraph.substitute f₂ g₂ ⟨G, hG⟩
  set B := φ '' Canon.ColouredTriple.modificationBox
  let S₁ := R₁.embedded P₁.diagram.colourLabelling P₁.isEmbeddingOn P₁.support_subset_nhd
    P₁.diagram.not_isFree_empty
  let G₁ := R₁.embedded (weightLabelling P₁.diagram.colouring) P₁.isEmbeddingOn
    P₁.support_subset_nhd P₁.diagram.not_isFree_empty
  have hG₁s : ∀ U, G₁.1.strandsAlong (𝓡 3) id U =
      Prod.map (Bridge.toOtherModule r).obj id '' S₁.1.strandsAlong (𝓡 3) id U :=
    strandsAlong_labelling (Bridge.transfer r) R₁ _ _ _
  have hSin : S.1.strandsAlong (𝓡 3) id B = Canon.placeStrand φ ''
      {q | ∃ i : Fin 6, ∃ z ∈ Icc (legBase i) (legBase i + 1 / 3),
        q = (![P, V, W, V, W, P] i, legPoint (legSide i) z,
          Canon.directionOf (legVelocity (legSide i) z))} := by
    rw [strandsAlong_substitute, hs]
    show Prod.map f₂ id '' (Canon.placeStrand φ '' _) = _
    refine (congrArg (fun X => Prod.map f₂ id '' (Canon.placeStrand φ '' X))
      (drawnStrands_twoCoupons _ _)).trans ?_
    have key : ∀ i : Fin 6, f₂ (![(Bridge.toOtherModule r).obj P,
        (Bridge.toOtherModule r).obj V, (Bridge.toOtherModule r).obj W,
        (Bridge.toOtherModule r).obj V, (Bridge.toOtherModule r).obj W,
        (Bridge.toOtherModule r).obj P] i) =
          ![P, V, W, V, W, P] i := fun i => by
      fin_cases i <;> exact h₁ _
    ext q
    constructor
    · rintro ⟨_, ⟨_, ⟨i, z, hz, rfl⟩, rfl⟩, rfl⟩
      exact ⟨_, ⟨i, z, hz, rfl⟩, Prod.ext (key i).symm rfl⟩
    · rintro ⟨_, ⟨i, z, hz, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, ⟨i, z, hz, rfl⟩, rfl⟩, Prod.ext (key i) rfl⟩
  have hSout : S.1.strandsAlong (𝓡 3) id Bᶜ = S₁.1.strandsAlong (𝓡 3) id Bᶜ := by
    rw [strandsAlong_substitute, hcs]
    show Prod.map f₂ id '' (G₁.1.strandsAlong (𝓡 3) id Bᶜ) = _
    rw [hG₁s, image_image]
    refine (image_congr (g := id) ?_).trans (image_id _)
    exact fun q _ => Prod.ext (h₁ q.1) rfl
  have hScoup : S.1.couponsAlong id = S₁.1.couponsAlong id ∪
      {(CouponLabel.mk _ _ k, fun p : (Icc (0 : ℝ × ℝ) 1 : Set (ℝ × ℝ)) =>
          φ (Canon.SlicedTangle.couponBox (0 : ℕ) 0 (p : ℝ × ℝ))),
       (CouponLabel.mk _ _ l, fun p : (Icc (0 : ℝ × ℝ) 1 : Set (ℝ × ℝ)) =>
          φ (Canon.SlicedTangle.couponBox (1 : ℕ) 0 (p : ℝ × ℝ)))} := by
    rw [couponsAlong_substitute, hck, image_union]
    show Prod.map (CouponLabel.mapColours f₂ g₂) id '' G₁.1.couponsAlong id ∪ _ = _
    rw [couponsAlong_labelling]
    refine (congrArg (fun X => _ ∪ Prod.map (CouponLabel.mapColours f₂ g₂) id ''
      ((fun q => (q.1, φ ∘ q.2)) '' X)) (drawnCoupons_twoCoupons _ _)).trans ?_
    rw [image_image, image_pair, image_pair]
    refine congrArg₂ (· ∪ ·) ((image_congr (g := id) ?_).trans (image_id _)) ?_
    · exact fun q _ => Prod.ext (h₄ q.1) rfl
    exact congrArg₂ (fun x y => ({x, y} : Set _)) (Prod.ext (h₄ (CouponLabel.mk _ _ k)) rfl)
      (Prod.ext (h₄ (CouponLabel.mk _ _ l)) rfl)
  refine ⟨S, hSin, hSout, hScoup, ?_⟩
  refine EmbeddedRibbonGraph.isCarriedBy_id_of_strandsAlong_eq ?_ ?_
  · rw [strandsAlong_substitute, strandsAlong_substitute, image_image]
    refine Eq.symm ?_
    refine (image_congr (g := id) ?_).trans (image_id _)
    exact fun q _ => Prod.ext (h₂ q.1) rfl
  · rw [couponsAlong_substitute, couponsAlong_substitute, image_image]
    refine Eq.symm ?_
    refine (image_congr (g := id) ?_).trans (image_id _)
    exact fun q _ => Prod.ext (h₃ q.1) rfl

/-- **A picture of a translated graph is read by it**: a graph that is carried onto the
translation of a pictured graph is carried onto a reading of a drawing of the picture. -/
theorem exists_drawing_of_isPictureOf [Nonempty X₀.carrier]
    {S : ClosedEmbeddedRibbonGraph (WeightModuleB r) (CouponColour (WeightModuleB r)) (𝓡 3)
      X₀.carrier}
    {G : EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
      (CouponColour (Canon.UnrolledWeightModule r)) (𝓡 3) X₀.carrier}
    (hS : EmbeddedRibbonGraph.IsCarriedBy id G
      (S.substitute (Bridge.toOtherModule r).obj (Bridge.transfer r).translateCoupon).1)
    (hpic : IsPictureOf S T') :
    G.image = T'.support ∧ ∃ (Q : RibbonGraphB.InManifold.Drawing (WeightModuleB r)
      (Manifold.Orientation.ofOther X₀.orientation)) (R : Q.diagram.Realisation), Q.graph = T' ∧
        EmbeddedRibbonGraph.IsCarriedBy id G (R.embedded (weightLabelling Q.diagram.colouring)
          Q.isEmbeddingOn Q.support_subset_nhd Q.diagram.not_isFree_empty).1 := by
  obtain ⟨χ, hχ⟩ := exists_isUprightIn (Manifold.Orientation.ofOther X₀.orientation) S
  obtain ⟨L, hL⟩ := exists_lift_graph_eq hχ hpic
  obtain ⟨R'⟩ := (L.drawing hχ).diagram.exists_realisation
  have hcar : EmbeddedRibbonGraph.IsCarriedBy id G (R'.embedded
      (weightLabelling (L.drawing hχ).diagram.colouring) (L.drawing hχ).isEmbeddingOn
      (L.drawing hχ).support_subset_nhd (L.drawing hχ).diagram.not_isFree_empty).1 := by
    have hLc := L.isCarriedBy_embedded hχ R' (Bridge.toOtherModule r).obj
      (Bridge.transfer r).translateCoupon (weightLabelling (L.diagram hχ).colouring)
      (fun _ => rfl) ((Bridge.transfer r).labelling_colouringOf S)
    exact hS.trans contMDiff_id contMDiff_id
      (fun y => by rw [Canon.differential, mfderiv_id]; exact fun _ _ h => h)
      (EmbeddedRibbonGraph.IsCarriedBy.symm
        (φ := Diffeomorph.refl (𝓡 3) X₀.carrier ∞) hLc)
  have hGi : G.image = T'.support := by
    have h := hcar.image_eq
    rw [image_id, R'.image_embedded, ← (L.drawing hχ).support_graph, hL] at h
    exact h
  exact ⟨hGi, L.drawing hχ, R', hL, hcar⟩

open ModelBox in
/-- **A local modification is read by a local modification.**  A drawn compatible triple has a
reading diffeomorphic to a triple `⟨X₀, G₁, θ₁⟩` with a local modification that reads the
modified triple. -/
theorem exists_isLocalModification_reading
    (hT : ∃ P : RibbonGraphB.InManifold.Drawing (WeightModuleB r)
      (Manifold.Orientation.ofOther X₀.orientation), P.graph = T)
    (hc : IsCompatible r T w) (hmod : IsModelModification T w T' w') :
    ∃ (G₀ : EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
          (CouponColour (Canon.UnrolledWeightModule r)) (𝓡 3) X₀.carrier) (hG₀ : G₀.numEnds = 0)
      (θ₀ : Canon.singularHomology 1 ↥G₀.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (G₁ : EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
          (CouponColour (Canon.UnrolledWeightModule r)) (𝓡 3) X₀.carrier) (hG₁ : G₁.numEnds = 0)
      (θ₁ : Canon.singularHomology 1 ↥G₁.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (G : EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
          (CouponColour (Canon.UnrolledWeightModule r)) (𝓡 3) X₀.carrier) (hG : G.numEnds = 0)
      (ω' : Canon.singularHomology 1 ↥G.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
      IsTripleReading ⟨X₀, G₀, hG₀, θ₀⟩ T w ∧
        Canon.ColouredTriple.IsCompatible ⟨X₀, G₀, hG₀, θ₀⟩ ∧
        Canon.ColouredTriple.IsDiffeomorphic ⟨X₀, G₀, hG₀, θ₀⟩ ⟨X₀, G₁, hG₁, θ₁⟩ ∧
        Canon.ColouredTriple.IsLocalModification ⟨X₀, G₁, hG₁, θ₁⟩ G ω' ∧
        IsTripleReading ⟨X₀, G, hG, ω'⟩ T' w' := by
  have hcu : cube = ModelBox.cube := by
    ext ⟨x, y, z⟩
    simp [cube, ModelBox.cube, RibbonGraphB.unitSquare, Prod.le_def] <;> tauto
  have hpart (S : RibbonGraphB.InManifold (WeightModuleB r)
      (Manifold.Orientation.ofOther X₀.orientation)) (U : Set X₀.carrier) :
      RibbonGraphB.ManifoldFigure.part S.figure U =
        ({x | x ∈ S.figure.1 ∧ x.1 ∈ U}, {c | c ∈ S.figure.2 ∧ ∃ p, c.1 p ∈ U}) := by
    refine Prod.ext (Set.ext fun x => ?_) (Set.ext fun c => ?_) <;>
      simp [RibbonGraphB.ManifoldFigure.part, Set.Nonempty, Set.not_disjoint_iff]
  rw [IsModelModification, hcu] at hmod
  obtain ⟨P, W, α, f, g, ψ, hP, hα, hfg, hcube, hin₀, hin', hoff, ⟨ι, ι', hι, hι', hιw⟩, hc'⟩ :=
    hmod
  replace hin₀ := (hpart T _).trans hin₀
  replace hin' := (hpart T' _).trans hin'
  replace hoff := (hpart T _).trans (hoff.trans (hpart T' _).symm)
  obtain ⟨H, hH, ε, hε, hmem, P₁, R₁, θ₁, hid, hgr, -, hbox, hθ₁, G₀, hG₀, θ₀, hread₀, hY₀,
    hdiff⟩ := exists_boxReading hT hc hcube hP hin₀
  obtain ⟨k, l, -, hkl, hka, hlb⟩ := (Bridge.transfer r).exists_bigonColours f g hfg
  set φ := spaceMap (boxChart ψ hε hmem)
  set B := φ '' Canon.ColouredTriple.modificationBox
  have hB : B = ψ.chart '' ModelBox.cube := image_boxMap ψ hε hmem
  let S₁ := R₁.embedded P₁.diagram.colourLabelling P₁.isEmbeddingOn P₁.support_subset_nhd
    P₁.diagram.not_isFree_empty
  let G₁ := R₁.embedded (weightLabelling P₁.diagram.colouring) P₁.isEmbeddingOn
    P₁.support_subset_nhd P₁.diagram.not_isFree_empty
  -- the graph with the two coupons
  obtain ⟨e, a, b, η, c, v, hb⟩ := hbox.exists_boxStrand
  obtain ⟨G, hG, hs, hcs, hck⟩ := hbox.exists_graph hb
    ((Bridge.transfer r).translateCoupon k) ((Bridge.transfer r).translateCoupon l)
  obtain ⟨S, hSin, hSout, hScoup, hS⟩ := exists_pulledBack R₁ k l hG hs hcs hck
  have hpic : IsPictureOf S T' := isPictureOf_insert ψ hε hmem f g hcube hid hin₀ hin' hoff
    (hgr ▸ isPictureOf_embedded P₁ R₁ P₁.isEmbeddingOn) hka hlb hSin hSout hScoup
  -- a drawing of the modified graph
  have : Nonempty X₀.carrier := ⟨ψ.chart 0⟩
  obtain ⟨hGi, Q, R', hL, hcar⟩ := exists_drawing_of_isPictureOf hS hpic
  -- the class
  obtain ⟨ω', hω'⟩ := exists_omega (X₀ := X₀) (e := Diffeomorph.refl (𝓡 3) X₀.carrier ∞)
    (T := T') (K := G.image) (by simpa using hGi) w'
  have hread : IsTripleReading ⟨X₀, G, hG, ω'⟩ T' w' :=
    ⟨Q, R', hL, hcar, fun γ γ' h => hω' γ γ' h⟩
  refine ⟨G₀, hG₀, θ₀, G₁.1, G₁.2, θ₁, G, hG, ω', hread₀, hY₀, hdiff,
    isLocalModification_of_eq (Bridge.toOtherObj_typicalModule α) _ _ hbox hα hkl hs hcs hck
      ⟨hG, hread.isCompatible hc'⟩ ?_, hread⟩
  -- the classes agree outside the box
  have hHB : ∀ x, x ∉ B → H x = x := fun x hx => hid x (hB ▸ hx)
  have hG₁i : G₁.1.image = H '' T.support := by
    rw [R₁.image_embedded, ← P₁.support_graph, hgr,
      RibbonGraphB.InManifold.mapDiffeomorph_support]
  have hsub : ∀ x, x ∉ G₁.1.image ∪ B → x ∉ T.support ∪ ψ.chart '' ModelBox.cube := by
    rintro x hx (h | h)
    · exact hx (Or.inl (hG₁i.superset ⟨x, h, hHB x fun h' => hx (Or.inr h')⟩))
    · exact hx (Or.inr (hB.superset h))
  let m : C(↥(G₁.1.image ∪ B)ᶜ, ↥(T.support ∪ ψ.chart '' ModelBox.cube)ᶜ) :=
    ⟨fun p => ⟨p, hsub p p.2⟩, continuous_subtype_val.subtype_mk _⟩
  let j : C(↥(G₁.1.image ∪ B)ᶜ, ↥G₁.1.imageᶜ) :=
    ⟨fun p => ⟨p, fun h => p.2 (Or.inl h)⟩, continuous_subtype_val.subtype_mk _⟩
  let j' : C(↥(G₁.1.image ∪ B)ᶜ, ↥G.imageᶜ) :=
    ⟨fun p => ⟨p, fun h => (ι' (m p)).2 ((hι' (m p)).symm ▸ hGi.subset h)⟩,
      continuous_subtype_val.subtype_mk _⟩
  have heq : ω'.comp (Canon.singularHomologyMap 1 j') =
      θ₁.comp (Canon.singularHomologyMap 1 j) := by
    refine Canon.addMonoidHom_ext_closedCurveClass fun γ => ?_
    rw [Canon.closedCurveClass_eq_loopHomologyClass]
    show ω' (Canon.singularHomologyMap 1 j' (Canon.loopHomologyClass γ)) =
      θ₁ (Canon.singularHomologyMap 1 j (Canon.loopHomologyClass γ))
    have hv := congrArg (singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (FundamentalGroup.circleLoop (m.comp γ))) hιw
    rw [singularCohomologyB.evalLoop_map, singularCohomologyB.evalLoop_map] at hv
    rw [Canon.singularHomologyMap_loopHomologyClass, Canon.singularHomologyMap_loopHomologyClass,
      hω' (j'.comp γ) (ι'.comp (m.comp γ)) fun z => hι' _,
      hθ₁ (j.comp γ) (ι.comp (m.comp γ)) fun z =>
        (congrArg H (hι _)).trans (hHB _ fun h => (γ z).2 (Or.inr h))]
    exact hv.symm
  exact ⟨j, j', fun _ => rfl, fun _ => rfl, DFunLike.congr_fun heq⟩

end CGP

end
