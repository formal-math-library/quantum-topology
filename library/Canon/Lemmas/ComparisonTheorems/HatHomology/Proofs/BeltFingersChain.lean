/-
Round pairs added one after another become belt pairs.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.BeltTower
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.BeltFingersStep
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Glue.PushIsotopy

/-!
# Fingers around several tubes

A diagram that comes from a smaller one by round pairs, in disjoint rings, is isotopic to one that
comes from it by belt pairs.

## Main definitions

* `ComparisonTheorems.HatHomology.HasBeltSteps`: a diagram isotopic to one that comes from `E` by belt
  pairs.

## Main results

* `ComparisonTheorems.HatHomology.exists_beltSteps`: the belt pairs.
-/

open Set Metric Topology Filter Function Manifold3 HeegaardFloer
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace ComparisonTheorems.HatHomology

open FloerAnalysis FloerAnalysis.BP FloerAnalysis.Isotopy

variable {D : PointedDiagram} {Z : Set D.Surface} {P : PairData D} {φ : ℂ → D.Surface}

/-- The diagram with a pair added to moved upper circles is the diagram with the pair added, with
its upper circles replaced. -/
theorem exists_addPair_eq (P : PairData D) {c : Fin D.d → Circle → D.Surface}
    (hc : IsDiagramFamily D c) (hx : CurveFamily.Crosses D.lower c)
    (Q : PairData (withCircles (isDiagramFamily_lower D) hc hx)) (ha : Q.a = P.a) (hp : Q.p = P.p)
    (Z W : Set D.Surface) :
    ∃ (hc' : IsDiagramFamily P.addPair (Fin.cons Q.b c : Fin (D.d + 1) → Circle → D.Surface))
      (hx' : CurveFamily.Crosses P.addPair.lower
        (Fin.cons Q.b c : Fin (D.d + 1) → Circle → D.Surface)),
      (⟨Q.addPair, Z, W⟩ : (D : PointedDiagram) × Set D.Surface × Set D.Surface) =
        ⟨withCircles (isDiagramFamily_lower P.addPair) hc' hx', Z, W⟩ := by
  have h := isDiagramFamily_upper Q.addPair
  have h' := Q.addPair.crosses
  obtain ⟨a, b, p, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂⟩ := Q
  obtain rfl : a = P.a := ha
  obtain rfl : p = P.p := hp
  exact ⟨⟨h.isSmoothEmbedding, h.disjoint, h.w_notMem, h.component⟩, h', rfl⟩

/-- The places of the fingers lie near the upper circle: on its two sides. -/
theorem IsRoundPair.places_subset (h : IsRoundPair Z P φ) (M : Set D.Surface) :
    leftPlace P φ M ∪ rightPlace P φ M ⊆
      upperSide P (φ 1) ∪ upperSide P (φ (-1)) ∪ range P.b := by
  have hring : ∀ v ∈ ball (0 : ℂ) 2 \ {0},
      φ v ∈ upperSide P (φ 1) ∪ upperSide P (φ (-1)) ∪ range P.b := by
    intro v hv
    obtain ⟨h1, h2⟩ := h.mem_upperSide_iff hv
    rcases lt_trichotomy (dist v (1 / 2)) 1 with h3 | h3 | h3
    · exact Or.inl (Or.inl (h1.2 h3))
    · exact Or.inr ((h.mem_iff hv).2.1.2 h3)
    · exact Or.inl (Or.inr (h2.2 (not_le.2 h3)))
  rintro x ((hx | ⟨v, hv, rfl⟩) | (hx | ⟨v, hv, rfl⟩))
  exacts [Or.inl (Or.inl hx.1.1), hring v (boxes_spec.1.2.2 hv), Or.inl (Or.inr hx.1.1),
    hring v (boxes_spec.2.2.2 hv)]

/-- **The moved round pair.**  A diffeomorphism that fixes the ring, the basepoints and the points
of `Z` moves the old upper circles, and the pair stays round. -/
theorem IsRoundPair.exists_moved (h : IsRoundPair Z P φ)
    (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface)
    (hφ : ∀ x ∈ φ '' (closedBall 0 2 \ {0}), e x = x) (hw : ∀ m, e (D.w m) = D.w m)
    (hz : ∀ x ∈ Z, e x = x) {c : Fin D.d → Circle → D.Surface} (hc : IsDiagramFamily D c)
    (hx : CurveFamily.Crosses D.lower c) (hce : ∀ i, c i = e ∘ D.upper i) :
    ∃ Q : PairData (withCircles (isDiagramFamily_lower D) hc hx), Q.a = P.a ∧ Q.b = P.b ∧
      Q.p = P.p ∧ IsRoundPair (D := withCircles (isDiagramFamily_lower D) hc hx) Z Q φ ∧
        ∀ q x, e q = q → e x = x → x ∈ upperSide P q →
          x ∈ upperSide (D := withCircles (isDiagramFamily_lower D) hc hx) Q q := by
  have hab : ∀ c : ℂ, ‖c‖ = 1 / 2 → ∀ u, e (discCircle φ c u) = discCircle φ c u := fun c hc u =>
    hφ _ (range_discCircle_subset φ hc ⟨u, rfl⟩)
  have hb : e ∘ P.b = P.b := by
    rw [h.b_eq]
    exact funext (hab _ (by simp))
  have hcr : ∀ i, range (c i) = e '' range (D.upper i) := fun i => by rw [hce, range_comp]
  have hfix : ∀ {x : D.Surface} {T : Set D.Surface}, e x = x → x ∈ e '' T → x ∈ T :=
    fun hx hT => e.injective.mem_set_image.1 (hx.symm ▸ hT)
  have hp : e P.p = P.p := h.p_eq ▸ hφ _ (mem_image_of_mem φ (by simp))
  have hac : ∀ j, Disjoint (range P.a) (range (c j)) := fun j => disjoint_left.2 fun x hxa hxc => by
    rw [hcr] at hxc
    refine disjoint_left.1 (P.a_disjoint_upper j) hxa (hfix ?_ hxc)
    rw [h.a_eq] at hxa
    obtain ⟨u, rfl⟩ := hxa
    exact hab _ (by simp) u
  obtain ⟨Q, hQa, hQb, hQp⟩ := exists_movedPair P e hc hx hcr hp hw hac (hb.symm ▸ P.transverse)
    (hb.symm ▸ P.lower_transverse)
  rw [hb] at hQb
  have hU : (⋃ i, range (c i)) = e '' ⋃ i, range (D.upper i) := by
    rw [image_iUnion]
    exact iUnion_congr hcr
  have hside : ∀ q x, e q = q → e x = x → x ∈ upperSide P q →
      x ∈ connectedComponentIn (range Q.b ∪ ⋃ i, range (c i))ᶜ q := by
    intro q x hq hx hxq
    have he := e.toHomeomorph.image_connectedComponentIn
      (connectedComponentIn_nonempty_iff.1 ⟨x, hxq⟩)
    have hc : (range Q.b ∪ ⋃ i, range (c i))ᶜ =
        e.toHomeomorph '' (range P.b ∪ ⋃ i, range (D.upper i))ᶜ := by
      rw [e.toHomeomorph.image_compl, image_union, hU, hQb]
      nth_rw 1 [← hb]
      rw [range_comp]
      rfl
    rw [← hc, show e.toHomeomorph q = q from hq] at he
    exact he.le ⟨x, hxq, hx⟩
  refine ⟨Q, hQa, hQb, hQp, ⟨h.isRing, hQa.trans h.a_eq, hQb.trans h.b_eq, hQp.trans h.p_eq,
    h.mem_range_w, disjoint_left.2 fun x hxφ hn => ?_, fun ε hε => ?_⟩, hside⟩
  · have hn' := disjoint_left.1 h.disjoint hxφ
    rcases hn with ((hn | hn) | hn) | hn
    exacts [hn' (Or.inl (Or.inl (Or.inl hn))),
      hn' (Or.inl (Or.inl (Or.inr (hfix (hφ x hxφ) (hU.le hn))))), hn' (Or.inl (Or.inr hn)),
      hn' (Or.inr hn)]
  · obtain ⟨x, hx, hxε⟩ := h.exists_mem ε hε
    exact ⟨x, hx, hside _ x (hφ _ (mem_image_of_mem φ (by rcases hε with rfl | rfl <;> simp)))
      (hz x hx) hxε⟩

/-- The basepoints, the points of `Z` and the components off the upper circles that hold a basepoint
off the set `s`. -/
def restSet (D : PointedDiagram) (Z s : Set D.Surface) : Set D.Surface :=
  range D.w ∪ Z ∪ {x | ∃ m, D.w m ∉ s ∧
    x ∈ connectedComponentIn (⋃ i, range (D.upper i))ᶜ (D.w m)}

/-- The diagram of `R` is isotopic to one that comes from `E` by belt pairs.  The isotopy moves only
the upper circles, and only on the components whose basepoints are used. -/
structure HasBeltSteps {E : PointedDiagram} (Z : Set E.Surface)
    (R : (D : PointedDiagram) × Set D.Surface × Set D.Surface) : Prop where
  finite : R.2.1.Finite
  disjoint : Disjoint R.2.1 (circleSet R.1.lower ∪ circleSet R.1.upper)
  exists_steps : ∃ (A : AmbientIsotopy 𝓘(ℝ, ℂ) (restSet R.1 R.2.1 R.2.2))
    (c : Fin R.1.d → Circle → R.1.Surface) (hc : IsDiagramFamily R.1 c)
    (hx : CurveFamily.Crosses R.1.lower c) (W : Set R.1.Surface),
    (∀ i, c i = A.map 1 ∘ R.1.upper i) ∧ (∀ m, R.1.w m ∉ R.2.2 → R.1.w m ∈ W) ∧
      Relation.ReflTransGen BeltStep ⟨E, Z, range E.w⟩
        ⟨withCircles (isDiagramFamily_lower R.1) hc hx, R.2.1, W⟩

/-- **One more belt pair.** -/
theorem HasBeltSteps.step {E : PointedDiagram} {Z : Set E.Surface}
    {R R' : (D : PointedDiagram) × Set D.Surface × Set D.Surface} (hR : HasBeltSteps Z R)
    (h : IsRoundStep R R') : HasBeltSteps Z R' := by
  obtain ⟨D, z, s⟩ := R
  obtain ⟨P, φ, hP, hs, rfl⟩ := h
  obtain ⟨hfin, hdis, A, c, hc, hcr, W, hcA, hW, hsteps⟩ := hR
  simp only at P φ hP hs hfin hdis A c hc hcr W hcA hW hsteps
  -- the isotopy fixes the ring
  obtain ⟨j, hj⟩ := hP.mem_range_w
  have hjs : D.w j ∉ s := fun hn => disjoint_left.1 hs ⟨-1, by simp, hj.symm⟩ hn
  have hring : φ '' (closedBall 0 2 \ {0}) ⊆ restSet D z s := by
    refine fun x hx => Or.inr ⟨j, hjs, ?_⟩
    rw [hj]
    exact (isPreconnected_closedBall_diff_singleton.image φ
      hP.isRing.continuousOn).subset_connectedComponentIn (mem_image_of_mem φ (by simp))
      (fun y hy hn => disjoint_left.1 hP.disjoint hy (Or.inl (Or.inl (Or.inr hn)))) hx
  obtain ⟨Q, hQa, hQb, hQp, hQ, hside⟩ := hP.exists_moved (A.map 1)
    (fun x hx => A.map_eq_self 1 x (hring hx))
    (fun m => A.map_eq_self 1 _ (Or.inl (Or.inl ⟨m, rfl⟩)))
    (fun x hx => A.map_eq_self 1 x (Or.inl (Or.inr hx))) hc hcr hcA
  -- the belt pair
  obtain ⟨B, Q', ha, hb, hp, hbelt⟩ := exists_isBeltPair
    (D := withCircles (isDiagramFamily_lower D) hc hcr) hQ hfin
    (fun x hx hn => disjoint_left.1 hdis hx (Or.inl hn)) (W := W) (hj ▸ hW j hjs)
  obtain ⟨hc', hx', he⟩ := exists_addPair_eq P hc hcr Q' (ha.trans hQa) (hp.trans hQp) z W
  have hM := fun v (hv : v ∈ ball (0 : ℂ) 2 \ {0}) hm => hQ.eq_or_eq_of_mem_marks hv hm
  -- what stays
  have hsub : restSet P.addPair z (s ∪ φ '' (closedBall 0 2 \ {0})) ⊆ restSet D z s ∩
      (leftPlace (D := withCircles (isDiagramFamily_lower D) hc hcr) Q φ (marks Q z) ∪
        rightPlace (D := withCircles (isDiagramFamily_lower D) hc hcr) Q φ (marks Q z))ᶜ := by
    have hmarks : ∀ x ∈ marks Q z, x ∈ restSet D z s := by
      rintro x (rfl | hx | hx)
      exacts [hring ⟨1, by simp, hQ.p_eq.symm⟩, Or.inl (Or.inl hx), Or.inl (Or.inr hx)]
    rintro x ((⟨m, rfl⟩ | hx) | ⟨m, hm, hx⟩)
    · have hm : P.addPair.w m ∈ marks Q z := by
        refine Fin.cases (Or.inl hQp.symm) (fun k => Or.inr (Or.inl ⟨k, rfl⟩)) m
      exact ⟨hmarks _ hm, hQ.notMem_places hM (Or.inl hm)⟩
    · exact ⟨Or.inl (Or.inr hx), hQ.notMem_places hM (Or.inl (Or.inr (Or.inr hx)))⟩
    · revert hm hx
      refine Fin.cases (fun hm => absurd (Or.inr ⟨1, by simp, hP.p_eq.symm⟩) hm)
        (fun k hm hx => ?_) m
      rw [show (⋃ i, range (P.addPair.upper i)) = range P.b ∪ circleSet D.upper from
        P.circleSet_upper] at hx
      have hxs : x ∈ restSet D z s := Or.inr ⟨k, fun hn => hm (Or.inl hn),
        connectedComponentIn_mono _ (compl_subset_compl.2 subset_union_right) hx⟩
      have hxQ := hside _ _ (A.map_eq_self 1 (D.w k) (Or.inl (Or.inl ⟨k, rfl⟩)))
        (A.map_eq_self 1 x hxs) hx
      refine ⟨hxs, fun hn => ?_⟩
      rcases hQ.places_subset _ hn with (h1 | h1) | h1
      · exact Fin.succ_ne_zero k (eq_of_mem_upperSide
          (D := withCircles (isDiagramFamily_lower D) hc hcr) Q (m := k.succ) (n := 0) hxQ
          (by rwa [Fin.cons_zero, hQ.p_eq]))
      · obtain rfl : k = j := Fin.succ_injective _ (eq_of_mem_upperSide
          (D := withCircles (isDiagramFamily_lower D) hc hcr) Q (m := k.succ) (n := j.succ) hxQ
          (by rwa [Fin.cons_succ, hj]))
        exact hm (Or.inr ⟨-1, by simp, hj.symm⟩)
      · exact connectedComponentIn_subset _ _ hxQ (Or.inl h1)
  obtain ⟨C, hC⟩ := (A.restrict (hsub.trans inter_subset_left)).exists_trans subset_rfl
    (B.restrict (hsub.trans inter_subset_right))
  have hCi : ∀ x, C.map 1 x = B.map 1 (A.map 1 x) := fun x => (hC x).1
  refine ⟨hfin, ?_, C, _, hc', hx', W, fun i => ?_, fun m hm => ?_,
    he ▸ hsteps.tail ⟨Q', hbelt, rfl⟩⟩
  · have hd : ∀ c : ℂ, ‖c‖ = 1 / 2 → Disjoint z (range (discCircle φ c)) := fun c hc =>
      (hP.disjoint.mono (range_discCircle_subset φ hc) subset_union_right).symm
    rw [P.circleSet_lower, P.circleSet_upper, hP.a_eq, hP.b_eq]
    exact ((hd _ (by simp)).union_right (hdis.mono_right subset_union_left)).union_right
      ((hd _ (by simp)).union_right (hdis.mono_right subset_union_right))
  · refine Fin.cases ?_ (fun k => ?_) i <;> refine funext fun u => ?_
    · have hu : P.b u ∈ φ '' (closedBall 0 2 \ {0}) := by
        rw [hP.b_eq]
        exact range_discCircle_subset φ (by simp) ⟨u, rfl⟩
      show Q'.b u = C.map 1 (P.b u)
      rw [hCi, A.map_eq_self 1 _ (hring hu), hb, ← hQb]
      rfl
    · show c k u = C.map 1 (D.upper k u)
      rw [hCi, show A.map 1 (D.upper k u) = c k u from (congrFun (hcA k) u).symm]
      exact (B.map_eq_self 1 _ (hQ.notMem_places hM (Or.inr (Or.inl (mem_iUnion.2
        ⟨k, u, rfl⟩))))).symm
  · revert hm
    refine Fin.cases (fun hm => ?_) (fun k hm => hW k fun hn => hm (Or.inl hn)) m
    exact absurd (Or.inr ⟨1, by simp, hP.p_eq.symm⟩) hm

/-- **Belt pairs from round pairs.**  A diagram that comes from `E` by round pairs in disjoint rings
is isotopic to one that comes from `E` by belt pairs. -/
theorem exists_beltSteps {E : PointedDiagram} {Z : Set E.Surface} (hZ : Z.Finite)
    (hE : Disjoint Z (circleSet E.lower ∪ circleSet E.upper))
    {R : (D : PointedDiagram) × Set D.Surface × Set D.Surface}
    (h : Relation.ReflTransGen IsRoundStep ⟨E, Z, ∅⟩ R) :
    ∃ S, Relation.ReflTransGen BeltStep ⟨E, Z, range E.w⟩ S ∧
      PointedDiagram.IsIsotopic R.1 R.2.1 S.1 S.2.1 := by
  have hb : HasBeltSteps Z R := by
    induction h with
    | refl =>
      exact ⟨hZ, hE, AmbientIsotopy.refl, E.upper, isDiagramFamily_upper E, E.crosses, range E.w,
        fun i => rfl, fun m _ => ⟨m, rfl⟩, Relation.ReflTransGen.refl⟩
    | tail _ h ih => exact ih.step h
  obtain ⟨-, hdis, A, c, hc, hx, W, hcA, -, hsteps⟩ := hb
  have hoff : ∀ T ⊆ circleSet R.1.lower ∪ circleSet R.1.upper,
      Disjoint (range R.1.w ∪ R.2.1) T := fun T hT => by
    refine Disjoint.union_left (disjoint_left.2 ?_) (hdis.mono_right hT)
    rintro _ ⟨m, rfl⟩ hn
    exact R.1.w_notMem m (hT hn)
  obtain rfl : c = fun i => A.map 1 ∘ R.1.upper i := funext hcA
  exact ⟨_, hsteps, Diffeomorph.refl _ _ _, image_id _, image_id _,
    FloerTheory.BorderedUniqueness.Glue.isSmoothCircleIsotopy_of_ambient AmbientIsotopy.refl
      R.1.lower_isSmoothEmbedding (fun i j hij => R.1.lower_disjoint hij)
      (hoff _ subset_union_left),
    FloerTheory.BorderedUniqueness.Glue.isSmoothCircleIsotopy_of_ambient
      (A.restrict subset_union_left) R.1.upper_isSmoothEmbedding
      (fun i j hij => R.1.upper_disjoint hij) (hoff _ subset_union_right)⟩

end ComparisonTheorems.HatHomology
