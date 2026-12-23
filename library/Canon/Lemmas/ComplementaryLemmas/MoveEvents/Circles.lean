import Canon.Lemmas.ComplementaryLemmas.MoveEvents.EventMove
import Canon.Lemmas.Diagram.EventBigon
import Canon.Lemmas.Diagram.EventTriangle
import Canon.Lemmas.Diagram.MoveCrossings
import Canon.Lemmas.FloerLinks.MoveStep.Placement.Assembly
import Canon.Lemmas.FloerLinks.Reidemeister.StandardMoves
import Canon.Lemmas.Links3.Knot.MovingCircles
import Canon.Lemmas.FurtherProofs.StagedLoops.StandingMoves

/-!
# Second and third moves of round circles

Unit circles lie in horizontal planes, each below the one before it.  When the lower of two circles
moves under the other one, the two make a second Reidemeister move; when the top one of three slides
over the crossing of the other two, they make a third move.

## Main results

* `ComplementaryLemmas.MoveEvents.exists_secondMoveEvent`: the second move.
* `ComplementaryLemmas.MoveEvents.exists_thirdMoveEvent`: the third move.
-/

noncomputable section

open FoamCat FloerLinks FloerLinks.MoveStep
open scoped Manifold ContDiff

open Diagram (IsTangencyTime IsTripleTime planeDet vertProj SameParam)
open Diagram.PlaneCurve (vec_ext circleAt)
open Knot (Link LinkCobordism)
open Published3.MovingCircles
open Real (cos sin pi arccos)

namespace ComplementaryLemmas.MoveEvents

variable {n : ℕ}

/-! ### Circles in horizontal planes -/

/-- Unit circles with the centres `P i`, the `i`-th one at the height `-i`. -/
def flatCircles (P : Fin n → ℝ × ℝ) (i : Fin n) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(P i).1 + cos t, (P i).2 + sin t, -((i : ℕ) : ℝ)]

/-- The circles project to those of the plane. -/
theorem vertProj_flatCircles (P : Fin n → ℝ × ℝ) (i : Fin n) :
    (fun t => vertProj (flatCircles P i t)) = circlesAt P i :=
  funext fun _ => vec_ext rfl rfl

/-- Circles whose centres move smoothly move smoothly. -/
theorem contDiff_flatCircles {P : ℝ → Fin n → ℝ × ℝ} (hP : ∀ i, ContDiff ℝ ∞ fun u => P u i)
    (i : Fin n) : ContDiff ℝ ∞ fun p : ℝ × ℝ => flatCircles (P p.1) i p.2 := by
  rw [contDiff_euclidean]
  intro l
  fin_cases l
  exacts [((hP i).fst.comp contDiff_fst).add (Real.contDiff_cos.comp contDiff_snd),
    ((hP i).snd.comp contDiff_fst).add (Real.contDiff_sin.comp contDiff_snd), contDiff_const]

/-- The link of the circles. -/
def circlesLink (P : Fin n → ℝ × ℝ) : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n :=
  have hd : ∀ i, ContDiff ℝ ∞ (flatCircles P i) := fun i =>
    (contDiff_flatCircles (P := fun _ => P) (fun _ => contDiff_const) i).comp
      (f := fun t : ℝ => ((0 : ℝ), t)) (contDiff_const.prodMk contDiff_id)
  Link.ofContDiff (flatCircles P) hd
    (fun i t => by simp only [flatCircles, Real.cos_add_two_pi, Real.sin_add_two_pi])
    (fun i t h => Diagram.PlaneCurve.deriv_circleAt_ne_zero (P i).1 (P i).2 t <| by
      have := Diagram.deriv_vertProj_comp ((hd i).differentiable (by simp) t)
      rw [vertProj_flatCircles, h] at this
      exact this.trans (vec_ext rfl rfl))
    (fun i j s t h => by
      have h2 : -((i : ℕ) : ℝ) = -((j : ℕ) : ℝ) := congrArg (fun x => x 2) h
      obtain rfl : i = j := Fin.ext (by exact_mod_cast neg_injective h2)
      exact ⟨rfl, Diagram.PlaneCurve.circleAt_injective (a := (P i).1) (b := (P i).2)
        (vec_ext (congrArg (fun x => x 0) h) (congrArg (fun x => x 1) h))⟩)

/-- The moving circles form a smooth family of links. -/
theorem isLinkFamily_circlesLink {P : ℝ → Fin n → ℝ × ℝ}
    (hP : ∀ i, ContDiff ℝ ∞ fun u => P u i) : Link.IsLinkFamily fun u => circlesLink (P u) :=
  fun i => by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff]
    exact contDiff_flatCircles hP i

/-- The link of circles projects to the circles of the plane. -/
theorem vertProj_circlesLink (P : Fin n → ℝ × ℝ) (i : Fin n) :
    (fun t => vertProj (circlesLink P i t)) = circlesAt P i :=
  vertProj_flatCircles P i

/-- The Reidemeister moves have maps. -/
theorem hasMoveMaps {N : ℕ} (hN : 0 < N) : MovePlacement.HasMoveMaps N :=
  MovePlacement.hasMoveMaps_of_models (MovePlacement.hasMoveModels_of_triangle hN
    (ThirdMove.exists_triangleModel_of_localMaps (ThirdMove.hasLocalMaps_side N).1))

/-! ### Two circles -/

/-- The centres of two unit circles that touch at the time `0`. -/
def touching (u : ℝ) : Fin 2 → ℝ × ℝ := ![(0, 0), (2 - u, 0)]

/-- **A second move.**  There is a Reidemeister move from a diagram without crossings to one with
two: it pushes one of two disjoint circles under the other. -/
theorem exists_secondMoveEvent {N : ℕ} (hN : 0 < N) :
    ∃ (X Y : DrawnLink) (E : LinkCobordism X.link Y.link),
      (X.diagram.numCrossings = 0 ∧ Y.diagram.numCrossings = 2) ∧
        ∀ (k : Type) [CommRing k], ∃ f, IsMoveEvent N k X Y E f := by
  have hs : ∀ i, ContDiff ℝ ∞ fun u => touching u i := fun i => by
    fin_cases i
    exacts [contDiff_const, (contDiff_const.sub contDiff_id).prodMk contDiff_const]
  have he : IsTangencyTime (fun u i t => vertProj (circlesLink (touching u) i t)) 0 0 1 0 pi :=
    (funext fun u => funext (vertProj_circlesLink (touching u)) :
      (fun u i t => vertProj (circlesLink (touching u) i t)) = fun u => pair (2 - u)) ▸
        isTangencyTime_pair ((hasDerivAt_id (0 : ℝ)).const_sub 2) (by norm_num) (by norm_num)
  refine exists_moveEvent_of_eventTime (Q := fun a b => a = 0 ∧ b = 2) (hasMoveMaps hN)
    (isLinkFamily_circlesLink hs) (.inr (.inl ⟨_, _, _, _, he, rfl⟩)) ?_
  obtain ⟨ρ₀, hρ₀, key⟩ := he.exists_addsBigon (fun u => circlesLink (touching u))
    (contDiff_flatCircles hs) (show -((1 : ℕ) : ℝ) < -((0 : ℕ) : ℝ) by norm_num)
  refine ⟨ρ₀, hρ₀, fun ρ hρ hle χ hχ => ?_⟩
  obtain ⟨δ, hδ, key⟩ := key ρ hρ hle χ hχ
  refine ⟨δ, hδ, fun s t h₁ h₂ h₃ h₄ G D H hG hD hH ho => ?_⟩
  have hdisj : ∀ a b, circlesAt (touching s) 0 a ≠ circlesAt (touching s) 1 b := fun a b h => by
    have h' : 0 + cos a = 2 - s + cos b := congrArg (fun x => x 0) h
    linarith [Real.cos_le_one a, Real.neg_one_le_cos b]
  have h0 : D.crossingNumber = 0 := by
    refine (congrArg Set.ncard (Set.eq_empty_of_forall_notMem ?_)).trans (Set.ncard_empty _)
    rintro _ ⟨i, j, a, b, rfl, hj, hne⟩
    have h : circlesAt (touching s) i a = circlesAt (touching s) j b :=
      (hD.1 i a).symm.trans (hj.symm.trans (hD.1 j b))
    have hij := ne_of_not_sameParam h hne
    rcases (by omega : i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hdisj a b h, hdisj b a h.symm]
  obtain ⟨R, a, b, a', b', p, q, hR, hb | hb⟩ := key s t h₁ h₂ h₃ h₄ G D H hG hD hH ho
  · exact ⟨R, _, _, _, _, hR, exists_isMoveArcs_bigon hb, h0, by rw [hb.crossingNumber_eq, h0]⟩
  · have := hb.crossingNumber_eq
    omega

/-! ### Three circles -/

/-- The centres of three unit circles that meet at the origin at the time `0`, when the first one
slides through it. -/
def centres (u : ℝ) : Fin 3 → ℝ × ℝ := ![(1 + u, 0), (3 / 5, 4 / 5), (0, 1)]

/-- The parameters of the origin on the three circles at the time `0`. -/
def originParam : Fin 3 → ℝ := ![pi, arccos (3 / 5) + pi, -(pi / 2)]

/-- The parameters of the origin have these cosines and sines. -/
theorem cos_originParam (i : Fin 3) :
    cos (originParam i) = -(centres 0 i).1 ∧ sin (originParam i) = -(centres 0 i).2 := by
  fin_cases i <;> simp [centres, originParam, Real.cos_add_pi, Real.sin_add_pi,
    cos_arccos_three_fifths, sin_arccos_three_fifths]

/-- At the time `0` the circles pass through the origin. -/
theorem circlesAt_originParam (i : Fin 3) : circlesAt (centres 0) i (originParam i) = 0 :=
  vec_ext (show (centres 0 i).1 + cos _ = 0 by rw [(cos_originParam i).1, add_neg_cancel])
    (show (centres 0 i).2 + sin _ = 0 by rw [(cos_originParam i).2, add_neg_cancel])

/-- At the time `0` the origin is the only point on all three circles. -/
theorem eq_zero_of_common {x : EuclideanSpace ℝ (Fin 2)}
    (h : ∀ i, ∃ t, circlesAt (centres 0) i t = x) : x = 0 := by
  have key : ∀ i, (x 0 - (centres 0 i).1) ^ 2 + (x 1 - (centres 0 i).2) ^ 2 = 1 := fun i => by
    obtain ⟨t, rfl⟩ := h i
    show ((centres 0 i).1 + cos t - (centres 0 i).1) ^ 2 +
      ((centres 0 i).2 + sin t - (centres 0 i).2) ^ 2 = 1
    simp [Real.cos_sq_add_sin_sq]
  have h0 := key 0
  have h1 := key 1
  have h2 := key 2
  simp only [centres, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
  exact vec_ext (show x 0 = 0 by linarith) (show x 1 = 0 by linarith)

/-- The three circles have a triple point at the time `0`. -/
theorem isTripleTime_circles : IsTripleTime (fun u => circlesAt (centres u)) 0 0 1 2
    (originParam 0) (originParam 1) (originParam 2) where
  not_sameParam₁₂ h := absurd h.1 (by decide)
  not_sameParam₁₃ h := absurd h.1 (by decide)
  not_sameParam₂₃ h := absurd h.1 (by decide)
  eq₁₂ := (circlesAt_originParam 0).trans (circlesAt_originParam 1).symm
  eq₂₃ := (circlesAt_originParam 1).trans (circlesAt_originParam 2).symm
  injective_fderiv := by
    have hf : (fun x : ℝ × ℝ × ℝ × ℝ =>
        (circlesAt (centres x.1) 0 x.2.1 - circlesAt (centres x.1) 1 x.2.2.1,
          circlesAt (centres x.1) 1 x.2.2.1 - circlesAt (centres x.1) 2 x.2.2.2)) =
        fun x => (!₂[1 + x.1 + cos x.2.1 - (3 / 5 + cos x.2.2.1),
            sin x.2.1 - (4 / 5 + sin x.2.2.1)],
          !₂[3 / 5 + cos x.2.2.1 - cos x.2.2.2,
            4 / 5 + sin x.2.2.1 - (1 + sin x.2.2.2)]) := by
      funext x
      refine Prod.ext (vec_ext ?_ ?_) (vec_ext ?_ ?_) <;>
        simp [circlesAt, circleAt, centres]
    rw [hf]
    refine injective_fderiv_of ?_ ?_
    · refine DifferentiableAt.prodMk ?_ ?_ <;> rw [differentiableAt_euclidean] <;> intro i <;>
        fin_cases i
      · exact (by fun_prop : Differentiable ℝ fun x : ℝ × ℝ × ℝ × ℝ =>
          1 + x.1 + cos x.2.1 - (3 / 5 + cos x.2.2.1)) _
      · exact (by fun_prop : Differentiable ℝ fun x : ℝ × ℝ × ℝ × ℝ =>
          sin x.2.1 - (4 / 5 + sin x.2.2.1)) _
      · exact (by fun_prop : Differentiable ℝ fun x : ℝ × ℝ × ℝ × ℝ =>
          3 / 5 + cos x.2.2.1 - cos x.2.2.2) _
      · exact (by fun_prop : Differentiable ℝ fun x : ℝ × ℝ × ℝ × ℝ =>
          4 / 5 + sin x.2.2.1 - (1 + sin x.2.2.2)) _
    · rintro ⟨a, b, c, d⟩ h
      have hl : ∀ x y : ℝ, HasDerivAt (fun r : ℝ => x + r * y) y 0 := fun x y => by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const y).const_add x
      have k0 := HasDerivAt.unique (Knot.hasDerivAt_euclidean_iff.1 h.fst 0)
        ((((hl 0 a).const_add 1).add (hl (originParam 0) b).cos).sub
          ((hl (originParam 1) c).cos.const_add (3 / 5)))
      have k1 := HasDerivAt.unique (Knot.hasDerivAt_euclidean_iff.1 h.fst 1)
        ((hl (originParam 0) b).sin.sub ((hl (originParam 1) c).sin.const_add (4 / 5)))
      have k2 := HasDerivAt.unique (Knot.hasDerivAt_euclidean_iff.1 h.snd 0)
        (((hl (originParam 1) c).cos.const_add (3 / 5)).sub (hl (originParam 2) d).cos)
      have k3 := HasDerivAt.unique (Knot.hasDerivAt_euclidean_iff.1 h.snd 1)
        (((hl (originParam 1) c).sin.const_add (4 / 5)).sub
          ((hl (originParam 2) d).sin.const_add 1))
      simp only [zero_mul, add_zero, cos_originParam, centres, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] at k0 k1 k2 k3
      change (0 : ℝ) = _ at k0 k1 k2 k3
      obtain rfl : c = 0 := by linarith
      rw [show a = 0 by linarith, show b = 0 by linarith, show d = 0 by linarith]
      rfl
  deriv_ne_zero l q := Diagram.PlaneCurve.deriv_circleAt_ne_zero _ _ q
  transversal l m q q' h hne := by
    refine transversal_circlesAt (fun i j hij => ?_) h hne
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num [sqDist, centres]
  sameParam_of_eq l q h := by
    have key : SameParam l l (originParam l) q := ⟨rfl, Diagram.PlaneCurve.circleAt_injective
      ((circlesAt_originParam l).trans ((circlesAt_originParam 0).symm.trans h.symm))⟩
    fin_cases l
    exacts [.inl key, .inr (.inl key), .inr (.inr key)]
  eq_of_triple l m o q q' q'' h h' h₁ h₂ h₃ := (eq_zero_of_common (forall_of_ne
    (p := fun i => ∃ t, circlesAt (centres 0) i t = circlesAt (centres 0) l q)
    (ne_of_not_sameParam h h₁) (ne_of_not_sameParam h' h₂) (ne_of_not_sameParam (h.trans h') h₃)
    ⟨q, rfl⟩ ⟨q', h.symm⟩ ⟨q'', (h.trans h').symm⟩)).trans (circlesAt_originParam 0).symm

/-- **A third move.**  There is a Reidemeister move between diagrams with equally many crossings: it
slides one of three circles over the crossing of the other two. -/
theorem exists_thirdMoveEvent {N : ℕ} (hN : 0 < N) :
    ∃ (X Y : DrawnLink) (E : LinkCobordism X.link Y.link),
      X.diagram.numCrossings = Y.diagram.numCrossings ∧
        ∀ (k : Type) [CommRing k], ∃ f, IsMoveEvent N k X Y E f := by
  have hs : ∀ i, ContDiff ℝ ∞ fun u => centres u i := fun i => by
    fin_cases i
    exacts [(contDiff_const.add contDiff_id).prodMk contDiff_const, contDiff_const, contDiff_const]
  have he : IsTripleTime (fun u i t => vertProj (circlesLink (centres u) i t)) 0 0 1 2
      (originParam 0) (originParam 1) (originParam 2) :=
    (funext fun u => funext (vertProj_circlesLink (centres u)) :
      (fun u i t => vertProj (circlesLink (centres u) i t)) = fun u => circlesAt (centres u)) ▸
        isTripleTime_circles
  refine exists_moveEvent_of_eventTime (hasMoveMaps hN) (isLinkFamily_circlesLink hs)
    (.inr (.inr ⟨_, _, _, _, _, _, he, rfl⟩)) ?_
  obtain ⟨ρ₀, hρ₀, key⟩ := he.exists_slidesTriangle (fun u => circlesLink (centres u))
    (contDiff_flatCircles hs) (show -((1 : ℕ) : ℝ) < -((0 : ℕ) : ℝ) by norm_num)
    (show -((2 : ℕ) : ℝ) < -((1 : ℕ) : ℝ) by norm_num)
  refine ⟨ρ₀, hρ₀, fun ρ hρ hle χ hχ => ?_⟩
  obtain ⟨δ, hδ, key⟩ := key ρ hρ hle χ hχ
  refine ⟨δ, hδ, fun s t h₁ h₂ h₃ h₄ G D H hG hD hH ho => ?_⟩
  obtain ⟨R, a, b, a', b', a'', b'', x, y, z, x', y', z', hR, hs, g₁, g₂, g₃⟩ :=
    key s t h₁ h₂ h₃ h₄ G D H hG hD hH ho
  refine ⟨R, _, _, _, _, hR, exists_isMoveArcs_triangle hs ⟨g₁.1 ?_, g₂.1 ?_, g₃.1 ?_⟩,
    hs.crossingNumber_eq.symm⟩
  all_goals
    rw [vertProj_circlesLink, vertProj_circlesLink]
    simp only [deriv_circlesAt, planeDet, cos_originParam, centres, PiLp.toLp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num

end ComplementaryLemmas.MoveEvents
