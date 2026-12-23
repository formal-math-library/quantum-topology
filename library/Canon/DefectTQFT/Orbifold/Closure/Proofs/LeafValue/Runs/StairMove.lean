/-
The runs of stairs through a move that rests at their turns and coupons.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Runs.LineBranches
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.StairTransport

/-!
# Stairs moved for their runs

The runs are read on a diagram that arises from one with a picture of stairs by a map of space
that keeps the heights, the order across and which of two points at one place is in front, and
that rests near the turns and at the coupons of the runs.  Its lines are the images of the lines
of the stairs.

## Main definitions

* `FurtherProofs.Orbifold.StairPicture.IsRunMove`: the diagrams that are read.

## Main results

* `FurtherProofs.Orbifold.isRunMove_cutMove`: a move at the cuts is one.
* `FurtherProofs.Orbifold.StairPicture.IsRunMove.rowLines`: the lines moved.
-/

open CategoryTheory MonoidalCategory Set Filter Topology RibbonGraphB RibbonGraphB.Diagram
open FieldTheoryResults.Orbifold
open scoped ContDiff

universe v u

noncomputable section

namespace FurtherProofs.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {g : ℕ} {T : C} {sl : Fin g → C} {coupon : RegionIndex g → Bool → Arrow C}
  {D E : Diagram A B} {P : StairPicture D.figure T sl coupon} {G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- **A diagram in which the runs of stairs are read**: the image of the stairs by `G`, which
keeps the heights, the orders across and in front and rests near the turns and at the heights of
the coupons of the runs, with all ribbons directed upwards. -/
structure StairPicture.IsRunMove (P : StairPicture D.figure T sl coupon) (E : Diagram A B)
    (G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) : Prop where
  height : ∀ y, (G y).2.2 = y.2.2
  lt_iff : ∀ p q : ℝ × ℝ × ℝ, p.2.2 = q.2.2 → ((G p).2.1 < (G q).2.1 ↔ p.2.1 < q.2.1)
  front : ∀ p q : ℝ × ℝ × ℝ, p.2 = q.2 → ((G p).1 < (G q).1 ↔ p.1 < q.1)
  shows : ∀ {X : C} {d : Bool} {γ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ},
    ShowsPath D.figure X d γ I → ShowsPath E.figure X d (G ∘ γ) I
  strand : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ∃ r', ∃ s' ∈ Icc (0 : ℝ) 1,
    E.strand r s = G (D.strand r' s') ∧ E.graph.annular r = D.graph.annular r'
  plaque : ∀ c, ∃ c', Arrow.mk (E.colouring.coupon c) = Arrow.mk (D.colouring.coupon c') ∧
    ∀ q ∈ unitSquare, E.plaque c q = G (D.plaque c' q)
  plaque_exists : ∀ c', ∃ c, Arrow.mk (E.colouring.coupon c) = Arrow.mk (D.colouring.coupon c') ∧
    ∀ q ∈ unitSquare, E.plaque c q = G (D.plaque c' q)
  steep : ∀ z, IsSteepLevel D z → IsSteepLevel E z
  dir : ∀ r, E.graph.dir r = true
  rest_apex : ∀ h i, ∀ t ∈ Icc (0 : ℝ) 1, G =ᶠ[𝓝 (P.apex h i t)] id
  rest_coupon : ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ∉ Ioo (P.cut 1) (P.cut 2) →
    ∀ q' ∈ unitSquare, ∀ y : ℝ × ℝ × ℝ, y.2.2 = (D.plaque c q').2.2 → G y = y

/-- **A move at the cuts off the turns and the coupons** is one. -/
theorem isRunMove_cutMove {β ξ : ℝ × ℝ → ℝ} {F : Fin D.graph.ribbons → ℝ → ℝ × ℝ × ℝ}
    (hE : E.shape = Shape.mk D.graph D.colouring (fun r s => cutMove β ξ 1 (D.strand r s)) F
      (fun c q => cutMove β ξ 1 (D.plaque c q)))
    (hβ : ContDiff ℝ ∞ β) (hξ : ContDiff ℝ ∞ ξ) (hslope : ∀ p, 0 < 1 + fderiv ℝ ξ p (1, 0))
    (hview : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, IsToViewer (deriv (D.strand r) s) (D.framing r s) →
      IsToViewer (deriv ((E.ofShape _ hE).strand r) s) (F r s))
    (hdir : ∀ r, D.graph.dir r = true) {U : Set ℝ}
    (hoff : ∀ p : ℝ × ℝ, p.2 ∉ U → β =ᶠ[𝓝 p] 0 ∧ ξ =ᶠ[𝓝 p] 0)
    (hapex : ∀ h i, ∀ t ∈ Icc (0 : ℝ) 1, (P.apex h i t).2.2 ∉ U)
    (hbox : ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ∈ U →
      ∀ q' ∈ unitSquare, (D.plaque c q').2.2 ∈ Ioo (P.cut 1) (P.cut 2)) :
    P.IsRunMove (E.ofShape _ hE) (cutMove β ξ 1) where
  height _ := rfl
  lt_iff _ _ h := cutMove_lt_iff (hξ.differentiable (by simp)) hslope h
  front _ _ h := cutMove_front h
  shows h := h.cutMoved hE hβ hξ hslope hview
  strand r s hs := ⟨r, s, hs, rfl, rfl⟩
  plaque c := ⟨c, rfl, fun _ _ => rfl⟩
  plaque_exists c := ⟨c, rfl, fun _ _ => rfl⟩
  steep z hz r s hs he := by
    obtain ⟨hi, hd⟩ := hz r s hs he
    refine ⟨hi, fun h0 => hd ?_⟩
    have e₂ : HasDerivAt (fun t => (D.strand r t).2.2)
        (deriv ((E.ofShape _ hE).strand r) s).2.2 s :=
      (E.ofShape _ hE).hasDerivAt_strand_height r s
    rw [(D.hasDerivAt_strand_height r s).unique e₂, h0]
  dir r := hdir r
  rest_apex h i t ht :=
    cutMove_eventuallyEq (hoff _ (hapex h i t ht)).1 (hoff _ (hapex h i t ht)).2
  rest_coupon c q hq hn q' hq' y hy := by
    have hU : y.2.2 ∉ U := fun h => hn (hbox c q' hq' (hy ▸ h) q hq)
    exact (cutMove_eventuallyEq (hoff y.2 hU).1 (hoff y.2 hU).2).self_of_nhds

namespace StairPicture.IsRunMove

/-- A thread is moved to one. -/
theorem thread (hM : P.IsRunMove E G) {c : C × Bool} {γ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (h : ShowsThread D.figure c γ I) : ShowsThread E.figure c (G ∘ γ) I :=
  ⟨hM.shows h.1, fun z hz => (hM.height _).trans (h.2 z hz)⟩

/-- **Lines in order are moved to such.** -/
theorem rowLines (hM : P.IsRunMove E G) {I : Set ℝ}
    {L : List ((C × Bool) × (ℝ → ℝ × ℝ × ℝ))} (h : IsRowLines D.figure I L) :
    IsRowLines E.figure I (L.map fun c => (c.1, G ∘ c.2)) := by
  refine ⟨fun c hc => ?_, fun z hz => List.pairwise_map.2 ?_⟩
  · obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
    exact hM.thread (h.1 c' hc')
  · refine (h.2 z hz).imp_of_mem fun {x y} hx hy hxy => ?_
    exact (hM.lt_iff _ _ (((h.1 x hx).2 z hz).trans ((h.1 y hy).2 z hz).symm)).2 hxy

end StairPicture.IsRunMove

end FurtherProofs.Orbifold

end
