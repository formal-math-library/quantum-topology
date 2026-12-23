/-
Two fillings glued, compared with the two fillings glued through the join and its reverse.
-/
import Canon.Bridge.Proofs.Manifold.BoundaryJoin.Ball
import Canon.Bridge.Proofs.Manifold.BoundaryJoin.Half
import Canon.Other.Proofs.TQFT.BordismReversal

/-!
# The double of the join

For bordisms `x`, `y` into `X ⊔ X'` put `A = x ∘ cylinders`, `B = x ∘ join` and likewise `A'`,
`B'` for `y`.  The manifold `B ∘ B'⁻` is `A ∘ A'⁻` without two balls centred on the middle
surface, the two spheres identified.

## Main definitions

* `Canon.BoundaryJoin.seamBall`: the two balls;
* `Canon.BoundaryJoin.glueMap`: the map.

## Main results

* `glueMap_eq_iff`, `exists_glueMap_eq`, `continuousOn_glueMap`,
  `preservesOrientationAt_glueMap`, `mem_closure_glueGood`.
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped Manifold ContDiff

namespace Canon.BoundaryJoin

open Canon.Manifold

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {E E' X X' F : ClosedOrientedManifold 2} {iL : Plane → X.carrier}
  {iR : Plane → X'.carrier}
  {ψ₁ : puncturedAt (𝓡 2) (iL 0) → F.carrier} {ψ₂ : puncturedAt (𝓡 2) (iR 0) → F.carrier}
  (h : IsOrientedConnectedSumBy X.orientation X'.orientation F.orientation iL iR ψ₁ ψ₂)
  (x : Bordism E (X.disjointUnion X')) (y : Bordism E' (X.disjointUnion X'))

/-- The gluing of the two fillings through cylinders. -/
abbrev doubleGluing : CollarGluing (𝓡 2) (X.disjointUnion X').carrier
    (x.comp (unjoined X X')).carrier (y.comp (unjoined X X')).reverse.carrier :=
  (x.comp (unjoined X X')).gluing (y.comp (unjoined X X')).reverse

/-- The gluing of the two fillings through the join. -/
abbrev joinGluing : CollarGluing (𝓡 2) F.carrier
    (x.comp (join h)).carrier (y.comp (join h)).reverse.carrier :=
  (x.comp (join h)).gluing (y.comp (join h)).reverse

/-- The fillings glued through cylinders. -/
abbrev doubleBordism : Bordism E E' :=
  (x.comp (unjoined X X')).comp (y.comp (unjoined X X')).reverse

/-- The fillings glued through the join. -/
abbrev joinBordism : Bordism E E' := (x.comp (join h)).comp (y.comp (join h)).reverse

/-- The two balls centred at the middle surface. -/
def seamBall (iL : Plane → X.carrier) (iR : Plane → X'.carrier) (b : Bool) (v : E3) :
    (doubleBordism x y).carrier :=
  (doubleGluing x y).seam (foot iL iR b (ballMap v).1, (ballMap v).2)

/-- The collapse of the double. -/
def glueMap : (doubleBordism x y).carrier → (joinBordism h x y).carrier :=
  (doubleGluing x y).desc (fun w => (joinGluing h x y).inl (halfMap h x w))
    (fun w => (joinGluing h x y).inr (halfMap h y w)) fun a => by
      refine (congrArg (joinGluing h x y).inl (halfMap_outCollar_zero h x a)).trans ?_
      refine ((joinGluing h x y).inl_collar_zero (toSum h a)).trans ?_
      exact congrArg (joinGluing h x y).inr (halfMap_outCollar_zero h y a).symm

/-- The collapse sends the first filling by `halfMap` into the first side of the gluing through the
join. -/
theorem glueMap_inl (w : (x.comp (unjoined X X')).carrier) :
    glueMap h x y ((doubleGluing x y).inl w) = (joinGluing h x y).inl (halfMap h x w) :=
  rfl

/-- The collapse sends the second filling by `halfMap` into the second side of the gluing through
the join. -/
theorem glueMap_inr (w : (y.comp (unjoined X X')).carrier) :
    glueMap h x y ((doubleGluing x y).inr w) = (joinGluing h x y).inr (halfMap h y w) :=
  rfl

/-- The inverse ball chart has norm twice the gauge. -/
theorem norm_ballMapInv (w : Plane × ℝ) : ‖ballMapInv w‖ = 2 * gauge w := by
  have h := gauge_ballMap (ballMapInv w)
  rw [ballMap_ballMapInv] at h
  linarith

/-- A half-ball point on the first side is the ball point at the negated height. -/
theorem inl_halfTwin (b : Bool) (p : Half) :
    (doubleGluing x y).inl (halfTwin x iL iR b p) =
      seamBall x y iL iR b (ballMapInv (p.1, -halfLineCoord p.2)) := by
  rw [seamBall, ballMap_ballMapInv]
  exact (doubleGluing x y).inl_collar₁ (foot iL iR b p.1) p.2

/-- A half-ball point on the second side is the ball point at the height itself. -/
theorem inr_halfTwin (b : Bool) (p : Half) :
    (doubleGluing x y).inr (halfTwin y iL iR b p) =
      seamBall x y iL iR b (ballMapInv (p.1, halfLineCoord p.2)) := by
  rw [seamBall, ballMap_ballMapInv]
  exact (doubleGluing x y).inr_collar₂ (foot iL iR b p.1) p.2

/-- A point of the balls is a point of the half balls, on the same side for both. -/
theorem exists_halfTwin_eq (v : E3) : ∃ p, gauge (toSpace p) = ‖v‖ / 2 ∧
    ((∀ b, seamBall x y iL iR b v = (doubleGluing x y).inl (halfTwin x iL iR b p)) ∨
      ∀ b, seamBall x y iL iR b v = (doubleGluing x y).inr (halfTwin y iL iR b p)) := by
  have hv := (ballMapInv_ballMap v).symm
  rcases le_total (ballMap v).2 0 with ht | ht
  · have hp : halfLineCoord (halfLineMk (-(ballMap v).2)) = -(ballMap v).2 := by
      rw [halfLineCoord_mk, max_eq_left (neg_nonneg.2 ht)]
    refine ⟨((ballMap v).1, halfLineMk (-(ballMap v).2)), ?_, .inl fun b => ?_⟩
    · rw [toSpace, hp, gauge_reflect, gauge_ballMap]
    · rw [inl_halfTwin, hp, neg_neg]
      exact congrArg (seamBall x y iL iR b) hv
  · have hp : halfLineCoord (halfLineMk (ballMap v).2) = (ballMap v).2 := by
      rw [halfLineCoord_mk, max_eq_left ht]
    refine ⟨((ballMap v).1, halfLineMk (ballMap v).2), ?_, .inr fun b => ?_⟩
    · rw [toSpace, hp, gauge_ballMap]
    · rw [inr_halfTwin, hp]
      exact congrArg (seamBall x y iL iR b) hv

/-- A point of the first side avoids the ball points with a norm condition `P` iff it avoids the
half-ball points with the same condition on twice the gauge. -/
theorem inl_ne_seamBall_iff {w : (x.comp (unjoined X X')).carrier} (P : ℝ → Prop) :
    (∀ b v, P ‖v‖ → (doubleGluing x y).inl w ≠ seamBall x y iL iR b v) ↔
      ∀ b p, P (2 * gauge (toSpace p)) → w ≠ halfTwin x iL iR b p := by
  refine ⟨fun hw b p hp e => hw b (ballMapInv (p.1, -halfLineCoord p.2)) ?_ ?_,
    fun hw b v hv e => ?_⟩
  · rw [norm_ballMapInv, show gauge (p.1, -halfLineCoord p.2) = gauge (toSpace p) from
      gauge_reflect (toSpace p)]
    exact hp
  · rw [e, inl_halfTwin]
  · obtain ⟨ht, he⟩ := (doubleGluing x y).seam_eq_inl e.symm
    refine hw b ((ballMap v).1, halfLineMk (-(ballMap v).2)) ?_ he.symm
    rw [toSpace, halfLineCoord_mk, max_eq_left (neg_nonneg.2 ht), gauge_reflect, gauge_ballMap,
      mul_div_cancel₀ _ (two_ne_zero' ℝ)]
    exact hv

/-- A point of the second side avoids the ball points with a norm condition `P` iff it avoids the
half-ball points with the same condition on twice the gauge. -/
theorem inr_ne_seamBall_iff {w : (y.comp (unjoined X X')).carrier} (P : ℝ → Prop) :
    (∀ b v, P ‖v‖ → (doubleGluing x y).inr w ≠ seamBall x y iL iR b v) ↔
      ∀ b p, P (2 * gauge (toSpace p)) → w ≠ halfTwin y iL iR b p := by
  refine ⟨fun hw b p hp e => hw b (ballMapInv (p.1, halfLineCoord p.2)) ?_ ?_,
    fun hw b v hv e => ?_⟩
  · rw [norm_ballMapInv]
    exact hp
  · rw [e, inr_halfTwin]
  · obtain ⟨ht, he⟩ := (doubleGluing x y).seam_eq_inr e.symm
    refine hw b ((ballMap v).1, halfLineMk (ballMap v).2) ?_ he.symm
    rw [toSpace, halfLineCoord_mk, max_eq_left ht, gauge_ballMap,
      mul_div_cancel₀ _ (two_ne_zero' ℝ)]
    exact hv

/-- The double without the two open balls. -/
def glueOutside (iL : Plane → X.carrier) (iR : Plane → X'.carrier) :
    Set (doubleBordism x y).carrier :=
  {z | ∀ b v, ‖v‖ < 1 → z ≠ seamBall x y iL iR b v}

/-- The double without the two closed balls. -/
def glueInner (iL : Plane → X.carrier) (iR : Plane → X'.carrier) :
    Set (doubleBordism x y).carrier :=
  {z | ∀ b v, ‖v‖ ≤ 1 → z ≠ seamBall x y iL iR b v}

/-- Avoiding the two closed balls implies avoiding the two open balls. -/
theorem glueInner_subset : glueInner x y iL iR ⊆ glueOutside x y iL iR :=
  fun _ hz b v hv => hz b v hv.le

/-- A point of the first side lies outside the open balls iff it lies outside the half balls. -/
theorem inl_mem_glueOutside_iff {w : (x.comp (unjoined X X')).carrier} :
    (doubleGluing x y).inl w ∈ glueOutside x y iL iR ↔ w ∈ halfOutside x iL iR := by
  refine (inl_ne_seamBall_iff x y (· < 1)).trans (forall₂_congr fun b p => ?_)
  exact imp_congr_left ⟨fun _ => by linarith, fun _ => by linarith⟩

/-- A point of the second side lies outside the open balls iff it lies outside the half balls. -/
theorem inr_mem_glueOutside_iff {w : (y.comp (unjoined X X')).carrier} :
    (doubleGluing x y).inr w ∈ glueOutside x y iL iR ↔ w ∈ halfOutside y iL iR := by
  refine (inr_ne_seamBall_iff x y (· < 1)).trans (forall₂_congr fun b p => ?_)
  exact imp_congr_left ⟨fun _ => by linarith, fun _ => by linarith⟩

/-- The collapse takes equal values at corresponding points of the two boundary spheres. -/
theorem glueMap_seamBall {v : E3} (hv : ‖v‖ = 1) (b : Bool) :
    glueMap h x y (seamBall x y iL iR b v) = glueMap h x y (seamBall x y iL iR (!b) v) := by
  obtain ⟨p, hp, e | e⟩ := exists_halfTwin_eq x y (iL := iL) (iR := iR) v <;> rw [hv] at hp <;>
    rw [e, e]
  · refine congrArg (joinGluing h x y).inl
      ((halfMap_eq_iff h x ?_ ?_).2 (.inr ⟨b, p, hp, rfl, rfl⟩))
    all_goals
      refine (inl_mem_glueOutside_iff x y).1 ?_
      rw [← e]
      intro b' v' hv' he
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj ((doubleGluing x y).seam_injective he)
      have hvv := congrArg gauge (Prod.ext
        (by
          cases b <;> cases b' <;> first
            | exact (isOpenEmbedding_foot h _).injective h₁
            | exact absurd h₁ foot_ne) h₂ : ballMap v = ballMap v')
      rw [gauge_ballMap, gauge_ballMap, hv] at hvv
      linarith
  · refine congrArg (joinGluing h x y).inr
      ((halfMap_eq_iff h y ?_ ?_).2 (.inr ⟨b, p, hp, rfl, rfl⟩))
    all_goals
      refine (inr_mem_glueOutside_iff x y).1 ?_
      rw [← e]
      intro b' v' hv' he
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj ((doubleGluing x y).seam_injective he)
      have hvv := congrArg gauge (Prod.ext
        (by
          cases b <;> cases b' <;> first
            | exact (isOpenEmbedding_foot h _).injective h₁
            | exact absurd h₁ foot_ne) h₂ : ballMap v = ballMap v')
      rw [gauge_ballMap, gauge_ballMap, hv] at hvv
      linarith

/-- A point of the middle surface lies outside the half balls of the first side iff of the second.
-/
theorem outCollar_zero_mem_halfOutside_iff (a : (X.disjointUnion X').carrier) :
    (x.comp (unjoined X X')).outCollar (a, 0) ∈ halfOutside x iL iR ↔
      (y.comp (unjoined X X')).outCollar (a, 0) ∈ halfOutside y iL iR := by
  rw [← inl_mem_glueOutside_iff x y, ← inr_mem_glueOutside_iff x y]
  exact iff_of_eq (congrArg (· ∈ glueOutside x y iL iR) ((doubleGluing x y).inl_collar_zero a))

/-- The collapse is surjective already outside the two open balls. -/
theorem exists_glueMap_eq (z : (joinBordism h x y).carrier) :
    ∃ p ∈ glueOutside x y iL iR, glueMap h x y p = z := by
  obtain ⟨q, rfl⟩ | ⟨q, rfl⟩ := (joinGluing h x y).exists_inl_or_inr z
  · obtain ⟨w, hw, rfl⟩ := exists_halfMap_eq h x q
    exact ⟨_, (inl_mem_glueOutside_iff x y).2 hw, rfl⟩
  · obtain ⟨w, hw, rfl⟩ := exists_halfMap_eq h y q
    exact ⟨_, (inr_mem_glueOutside_iff x y).2 hw, rfl⟩

/-- Outside the open balls the collapse identifies only corresponding points of the two spheres. -/
theorem glueMap_eq_iff {p q : (doubleBordism x y).carrier} (hp : p ∈ glueOutside x y iL iR)
    (hq : q ∈ glueOutside x y iL iR) :
    glueMap h x y p = glueMap h x y q ↔
      p = q ∨ ∃ b, ∃ v : E3, ‖v‖ = 1 ∧ p = seamBall x y iL iR b v ∧
        q = seamBall x y iL iR (!b) v := by
  set G := doubleGluing x y
  refine ⟨fun e => ?_, ?_⟩
  swap
  · rintro (rfl | ⟨b, v, hv, rfl, rfl⟩)
    exacts [rfl, glueMap_seamBall h x y hv b]
  have hl : ∀ {w w' : (x.comp (unjoined X X')).carrier}, w ∈ halfOutside x iL iR →
      w' ∈ halfOutside x iL iR → halfMap h x w = halfMap h x w' →
      G.inl w = G.inl w' ∨ ∃ b, ∃ v : E3, ‖v‖ = 1 ∧ G.inl w = seamBall x y iL iR b v ∧
        G.inl w' = seamBall x y iL iR (!b) v := by
    intro w w' hw hw' e
    refine ((halfMap_eq_iff h x hw hw').1 e).imp (congrArg G.inl) ?_
    rintro ⟨b, t, ht, rfl, rfl⟩
    refine ⟨b, _, ?_, inl_halfTwin x y b t, inl_halfTwin x y (!b) t⟩
    rw [norm_ballMapInv, show gauge (t.1, -halfLineCoord t.2) = gauge (toSpace t) from
      gauge_reflect (toSpace t)]
    exact (congrArg (2 * ·) ht).trans (by norm_num)
  have hr : ∀ {w w' : (y.comp (unjoined X X')).carrier}, w ∈ halfOutside y iL iR →
      w' ∈ halfOutside y iL iR → halfMap h y w = halfMap h y w' →
      G.inr w = G.inr w' ∨ ∃ b, ∃ v : E3, ‖v‖ = 1 ∧ G.inr w = seamBall x y iL iR b v ∧
        G.inr w' = seamBall x y iL iR (!b) v := by
    intro w w' hw hw' e
    refine ((halfMap_eq_iff h y hw hw').1 e).imp (congrArg G.inr) ?_
    rintro ⟨b, t, ht, rfl, rfl⟩
    refine ⟨b, _, ?_, inr_halfTwin x y b t, inr_halfTwin x y (!b) t⟩
    rw [norm_ballMapInv]
    exact (congrArg (2 * ·) ht).trans (by norm_num)
  -- a point of each side over one point lies on the middle surface
  have hlr : ∀ {w : (x.comp (unjoined X X')).carrier} {w' : (y.comp (unjoined X X')).carrier},
      w ∈ halfOutside x iL iR → w' ∈ halfOutside y iL iR →
      glueMap h x y (G.inl w) = glueMap h x y (G.inr w') →
      ∃ w'' ∈ halfOutside x iL iR, G.inl w'' = G.inr w' ∧ halfMap h x w = halfMap h x w'' := by
    intro w w' hw hw' e
    obtain ⟨f, e₁, e₂⟩ := (joinGluing h x y).inl_eq_inr_iff.1 e
    obtain ⟨a', ha', rfl⟩ := exists_eq_outCollar_of_halfMap_eq h y hw' e₂
    refine ⟨(x.comp (unjoined X X')).outCollar (a', 0),
      (outCollar_zero_mem_halfOutside_iff x y a').2 hw', G.inl_collar_zero a', ?_⟩
    exact e₁.trans ((congrArg (fun f => (x.comp (join h)).outCollar (f, 0)) ha').symm.trans
      (halfMap_outCollar_zero h x a').symm)
  obtain ⟨w, rfl⟩ | ⟨w, rfl⟩ := G.exists_inl_or_inr p <;>
    obtain ⟨w', rfl⟩ | ⟨w', rfl⟩ := G.exists_inl_or_inr q
  · exact hl ((inl_mem_glueOutside_iff x y).1 hp) ((inl_mem_glueOutside_iff x y).1 hq)
      ((joinGluing h x y).inl_injective e)
  · obtain ⟨w'', hw'', he, e'⟩ :=
      hlr ((inl_mem_glueOutside_iff x y).1 hp) ((inr_mem_glueOutside_iff x y).1 hq) e
    rw [← he]
    exact hl ((inl_mem_glueOutside_iff x y).1 hp) hw'' e'
  · obtain ⟨w'', hw'', he, e'⟩ :=
      hlr ((inl_mem_glueOutside_iff x y).1 hq) ((inr_mem_glueOutside_iff x y).1 hp) e.symm
    rw [← he]
    exact hl hw'' ((inl_mem_glueOutside_iff x y).1 hq) e'.symm
  · exact hr ((inr_mem_glueOutside_iff x y).1 hp) ((inr_mem_glueOutside_iff x y).1 hq)
      ((joinGluing h x y).inr_injective e)

include h in
/-- The complement of the open half balls is closed. -/
theorem isClosed_halfOutside : IsClosed (halfOutside x iL iR) := by
  rw [← isOpen_compl_iff]
  have e : (halfOutside x iL iR)ᶜ =
      ⋃ b, halfTwin x iL iR b '' {p | gauge (toSpace p) < 1 / 2} := by
    ext c
    simp only [halfOutside, mem_compl_iff, mem_ofPred_eq, not_forall, not_not, mem_iUnion,
      mem_image]
    exact exists₂_congr fun b p => ⟨fun ⟨hp, e⟩ => ⟨hp, e.symm⟩, fun ⟨hp, e⟩ => ⟨hp, e.symm⟩⟩
  rw [e]
  exact isOpen_iUnion fun b => ((x.comp (unjoined X X')).isOpenEmbedding_outCollar.comp
    ((isOpenEmbedding_foot h b).prodMap IsOpenEmbedding.id)).isOpenMap _
    (isOpen_lt (continuous_gauge.comp continuous_toSpace) continuous_const)

/-- The collapse is continuous outside the two open balls. -/
theorem continuousOn_glueMap : ContinuousOn (glueMap h x y) (glueOutside x y iL iR) := by
  set G := doubleGluing x y
  have hG₁ : IsClosedEmbedding G.inl := G.continuous_inl.isClosedEmbedding G.inl_injective
  have hG₂ : IsClosedEmbedding G.inr := G.continuous_inr.isClosedEmbedding G.inr_injective
  have h₁ : ContinuousOn (glueMap h x y) (G.inl '' halfOutside x iL iR) :=
    hG₁.isEmbedding.isInducing.continuousOn_image_iff.2
      ((joinGluing h x y).continuous_inl.comp_continuousOn (continuousOn_halfMap h x))
  have h₂ : ContinuousOn (glueMap h x y) (G.inr '' halfOutside y iL iR) :=
    hG₂.isEmbedding.isInducing.continuousOn_image_iff.2
      ((joinGluing h x y).continuous_inr.comp_continuousOn (continuousOn_halfMap h y))
  refine (h₁.union_of_isClosed h₂ (hG₁.isClosedMap _ (isClosed_halfOutside h x))
    (hG₂.isClosedMap _ (isClosed_halfOutside h y))).mono fun z hz => ?_
  obtain ⟨w, rfl⟩ | ⟨w, rfl⟩ := G.exists_inl_or_inr z
  exacts [.inl ⟨w, (inl_mem_glueOutside_iff x y).1 hz, rfl⟩,
    .inr ⟨w, (inr_mem_glueOutside_iff x y).1 hz, rfl⟩]

/-- The points near which the collapse is smooth. -/
def glueGood (iL : Plane → X.carrier) (iR : Plane → X'.carrier) :
    Set (doubleBordism x y).carrier :=
  (doubleGluing x y).inl '' ((doubleGluing x y).away₁ ∩ halfGood x iL iR) ∪
    (doubleGluing x y).inr '' ((doubleGluing x y).away₂ ∩ halfGood y iL iR)

/-- Outside the half balls, `halfMap` keeps the first side away from the seam. -/
theorem halfMap_mem_away₁ {w : (x.comp (unjoined X X')).carrier}
    (hw : w ∈ halfOutside x iL iR) (ha : w ∈ (doubleGluing x y).away₁) :
    halfMap h x w ∈ (joinGluing h x y).away₁ := by
  rintro ⟨f, e⟩
  obtain ⟨a, -, rfl⟩ := exists_eq_outCollar_of_halfMap_eq h x hw e.symm
  exact ha ⟨a, rfl⟩

/-- Outside the half balls, `halfMap` keeps the second side away from the seam. -/
theorem halfMap_mem_away₂ {w : (y.comp (unjoined X X')).carrier}
    (hw : w ∈ halfOutside y iL iR) (ha : w ∈ (doubleGluing x y).away₂) :
    halfMap h y w ∈ (joinGluing h x y).away₂ := by
  rintro ⟨f, e⟩
  obtain ⟨a, -, rfl⟩ := exists_eq_outCollar_of_halfMap_eq h y hw e.symm
  exact ha ⟨a, rfl⟩

/-- The collapse is a local diffeomorphism at every good point. -/
theorem isLocalDiffeomorphAt_glueMap {z : (doubleBordism x y).carrier}
    (hz : z ∈ glueGood x y iL iR) :
    IsLocalDiffeomorphAt (collarModel 2) (collarModel 2) ∞ (glueMap h x y) z := by
  rcases hz with ⟨w, ⟨ha, hw⟩, rfl⟩ | ⟨w, ⟨ha, hw⟩, rfl⟩
  · exact ((doubleGluing x y).isLocalDiffeomorphAt_inl ha).of_comp_right
      ((isLocalDiffeomorphAt_halfMap h x hw).comp _ _ ((joinGluing h x y).isLocalDiffeomorphAt_inl
        (halfMap_mem_away₁ h x y (halfGood_subset x hw) ha)))
  · exact ((doubleGluing x y).isLocalDiffeomorphAt_inr ha).of_comp_right
      ((isLocalDiffeomorphAt_halfMap h y hw).comp _ _ ((joinGluing h x y).isLocalDiffeomorphAt_inr
        (halfMap_mem_away₂ h x y (halfGood_subset y hw) ha)))

/-- The collapse preserves orientation at every good point. -/
theorem preservesOrientationAt_glueMap {z : (doubleBordism x y).carrier}
    (hz : z ∈ glueGood x y iL iR) :
    PreservesOrientationAt (doubleBordism x y).orientation (joinBordism h x y).orientation
      (glueMap h x y) z := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hd := (isLocalDiffeomorphAt_glueMap h x y hz).mdifferentiableAt hn
  have hU₁ := (x.comp (unjoined X X')).isOrientationPreserving_gluing₁
    (y.comp (unjoined X X')).reverse
  have hU₂ := (x.comp (unjoined X X')).isOrientationReversing_gluing₂
    (y.comp (unjoined X X')).reverse
  have hJ₁ := (x.comp (join h)).isOrientationPreserving_gluing₁ (y.comp (join h)).reverse
  have hJ₂ := (x.comp (join h)).isOrientationReversing_gluing₂ (y.comp (join h)).reverse
  rcases hz with ⟨w, ⟨ha, hw⟩, rfl⟩ | ⟨w, ⟨ha, hw⟩, rfl⟩
  · have hj := halfMap_mem_away₁ h x y (halfGood_subset x hw) ha
    exact PreservesOrientationAt.of_comp_right
      ((doubleGluing x y).preservesOrientationAt_inl (hc₁ := hU₁) (hc₂ := hU₂) ha)
      (PreservesOrientationAt.comp (f := halfMap h x) (x := w)
        ((joinGluing h x y).preservesOrientationAt_inl (hc₁ := hJ₁) (hc₂ := hJ₂) hj)
        (preservesOrientationAt_halfMap h x hw)
        (((joinGluing h x y).isLocalDiffeomorphAt_inl hj).mdifferentiableAt hn)
        ((isLocalDiffeomorphAt_halfMap h x hw).mdifferentiableAt hn)) hd
      (((doubleGluing x y).isLocalDiffeomorphAt_inl ha).mdifferentiableAt hn)
  · have hj := halfMap_mem_away₂ h x y (halfGood_subset y hw) ha
    exact PreservesOrientationAt.of_comp_right
      ((doubleGluing x y).preservesOrientationAt_inr (hc₁ := hU₁) (hc₂ := hU₂) ha)
      (PreservesOrientationAt.comp (M := (y.comp (unjoined X X')).reverse.carrier)
        (N := (y.comp (join h)).reverse.carrier) (f := halfMap h y) (x := w)
        ((joinGluing h x y).preservesOrientationAt_inr (hc₁ := hJ₁) (hc₂ := hJ₂) hj)
        (preservesOrientationAt_neg_neg_iff.2 (preservesOrientationAt_halfMap h y hw) :)
        (((joinGluing h x y).isLocalDiffeomorphAt_inr hj).mdifferentiableAt hn)
        ((isLocalDiffeomorphAt_halfMap h y hw).mdifferentiableAt hn)) hd
      (((doubleGluing x y).isLocalDiffeomorphAt_inr ha).mdifferentiableAt hn)

include h in
/-- The complement of the two closed balls is open. -/
theorem isOpen_glueInner : IsOpen (glueInner x y iL iR) := by
  have e : glueInner x y iL iR = (⋃ b, seamBall x y iL iR b '' closedBall 0 1)ᶜ := by
    ext z
    simp only [glueInner, mem_compl_iff, mem_iUnion, mem_image, mem_closedBall_zero_iff,
      mem_ofPred_eq, not_exists, not_and]
    exact forall₂_congr fun b v => imp_congr_right fun _ => ne_comm
  rw [e]
  exact (isClosed_iUnion_of_finite fun b => ((isCompact_closedBall (0 : E3) 1).image
    ((doubleGluing x y).continuous_seam.comp
      (((isOpenEmbedding_foot h b).continuous.comp (continuous_fst.comp continuous_ballMap)).prodMk
        (continuous_snd.comp continuous_ballMap)))).isClosed).isOpen_compl

include h in
/-- The smooth points are dense off the two balls. -/
theorem mem_closure_glueGood {z : (doubleBordism x y).carrier}
    (hz : z ∈ glueInner x y iL iR) : z ∈ closure (glueGood x y iL iR) := by
  set G := doubleGluing x y
  have hinl : ∀ {w}, G.inl w ∈ glueInner x y iL iR → w ∈ G.away₁ →
      G.inl w ∈ closure (glueGood x y iL iR) := fun {w} hz hw => by
    have h₁ : w ∈ closure (halfGood x iL iR) :=
      mem_closure_halfGood x fun b p hp => (inl_ne_seamBall_iff x y (· ≤ 1)).1 hz b p (by linarith)
    exact closure_mono subset_union_left (image_closure_subset_closure_image G.continuous_inl
      ⟨w, G.away₁.isOpen.inter_closure ⟨hw, h₁⟩, rfl⟩)
  obtain ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ | ⟨a, rfl⟩ := G.exists_away_or_zero z
  · exact hinl hz hw
  · have h₁ : w ∈ closure (halfGood y iL iR) :=
      mem_closure_halfGood y fun b p hp => (inr_ne_seamBall_iff x y (· ≤ 1)).1 hz b p (by linarith)
    exact closure_mono subset_union_right (image_closure_subset_closure_image G.continuous_inr
      ⟨w, G.away₂.isOpen.inter_closure ⟨hw, h₁⟩, rfl⟩)
  · have h₁ : G.seam (a, 0) ∈ closure (glueInner x y iL iR ∩ G.inl '' G.away₁) :=
      (isOpen_glueInner h x y).inter_closure ⟨hz, G.mem_closure_inl_away a⟩
    refine closure_minimal ?_ isClosed_closure h₁
    rintro _ ⟨hz', w, hw, rfl⟩
    exact hinl hz' hw

end Canon.BoundaryJoin

end
