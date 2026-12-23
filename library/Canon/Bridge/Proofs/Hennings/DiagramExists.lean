/-
Every framed link of the sphere has a plane diagram with the framings as self-writhes.
-/
import Canon.Bridge.Proofs.Diagram.Projection
import Canon.Bridge.Proofs.Hennings.TurnedFraming
import Canon.Bridge.Proofs.Surgery.Framing
import Canon.Lemmas.Diagram.PlaneNatural
import Canon.Lemmas.Diagram.PlaneSymmetry
import Canon.Other.Proofs.Lemmas.Knot.BlackboardDiagram
import Canon.Other.Proofs.Lemmas.Knot.BottomTanglePresentation

/-!
# Diagrams with the blackboard framing of a framed link

A framed link is, up to isotopy and reversal of components, a link in general position with its
blackboard framing. Turned over and reversed, this link is the turned link of a plane diagram, so
the self-writhes of the diagram are the framings; renumbering and reversal keep them.

## Main results

* `Hennings.exists_selfWrithe_eq_framing`: the diagram.
-/

noncomputable section

open scoped Manifold ContDiff
open Real Set

namespace Diagram.PlaneDiagram

variable {n : ℕ} (D : PlaneDiagram n)

/-- Relabelling the components relabels the self-writhes. -/
theorem selfWrithe_reindex (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (D.reindex σ).selfWrithe i = D.selfWrithe (σ i) := by
  have h : {p | ∃ s t, D.reindex σ i s = p ∧ D.reindex σ i t = p ∧ ¬ SameParam i i s t} =
      {p | ∃ s t, D (σ i) s = p ∧ D (σ i) t = p ∧ ¬ SameParam (σ i) (σ i) s t} := by
    ext p
    simp [SameParam, PlaneDiagram.reindex]
  rw [selfWrithe, selfWrithe, h]
  exact finsum_mem_congr rfl fun p _ => D.localWrithe_reindex σ p

/-- Reversing components keeps the self-writhes. -/
theorem selfWrithe_reorient (ε : Fin n → Bool) (i : Fin n) :
    (D.reorient ε).selfWrithe i = D.selfWrithe i := by
  have h : {p | ∃ s t, D.reorient ε i s = p ∧ D.reorient ε i t = p ∧ ¬ SameParam i i s t} =
      {p | ∃ s t, D i s = p ∧ D i t = p ∧ ¬ SameParam i i s t} := by
    ext p
    constructor
    · rintro ⟨s, t, h1, h2, h3⟩
      exact ⟨flipParam (ε i) s, flipParam (ε i) t, h1, h2,
        fun h => h3 ((sameParam_flipParam ε).1 h)⟩
    · rintro ⟨s, t, h1, h2, h3⟩
      exact ⟨flipParam (ε i) s, flipParam (ε i) t,
        by rw [reorient_apply, flipParam_flipParam, h1],
        by rw [reorient_apply, flipParam_flipParam, h2],
        fun h => h3 ((sameParam_flipParam ε).1 h)⟩
  rw [selfWrithe, selfWrithe, h]
  refine finsum_mem_congr rfl ?_
  rintro p ⟨s, t, rfl, h2, h3⟩
  exact D.localWrithe_reorient_self ε h2.symm h3

end Diagram.PlaneDiagram

namespace Hennings

variable {n : ℕ}

/-- A link in general position is, turned over and reversed, drawn with its blackboard framing
numbers as self-writhes. -/
theorem exists_selfWrithe_eq_framingNumber (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (hK : K.toPeriodOne.IsGeneric) :
    ∃ (K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (D : Diagram.PlaneDiagram n),
      D.IsProjectionOf K₀ ∧ (K.reorient fun _ => true).IsotopicB K₀ ∧
        ∀ i, D.selfWrithe i = (K.toPeriodOne.blackboard hK.immersed).framingNumber i := by
  have hR : ∀ p, Knot.turnRot 0 π (Knot.turnRot 0 π p) = p := fun p => by
    ext j
    fin_cases j <;> simp [Knot.turnRot_apply]
  have he : (K.mapEquiv (Knot.turnRot 0 π)).reorient (fun _ => true) =
      (K.reorient fun _ => true).mapEquiv (Knot.turnRot 0 π) := Knot.Link.ext fun i t => rfl
  set K₀ := (K.reorient fun _ => true).mapEquiv (Knot.turnRot 0 π) with hK₀
  have hturn : K₀.turned 0 = K.toPeriodOne := by
    refine Canon.Link.mk_congr ?_ ..
    intro i t
    show (K₀.turned 0).curve i t = _
    rw [Knot.Link.turned_curve]
    show Knot.turnRot 0 π (Knot.turnRot 0 π (K i (Knot.Link.flip true (-(2 * π * t))))) = _
    rw [hR, Knot.Link.flip_true, neg_neg]
  obtain ⟨D', hD'⟩ := Diagram.exists_isProjectionOf_of_isGeneric_toPeriodOne hK
  have hgen : K₀.toPeriodOne.IsGeneric := by
    have h := K.isGeneric_turned 0 hD'
    suffices e : K₀.toPeriodOne = K.turned 0 by rwa [e]
    refine Canon.Link.mk_congr ?_ ..
    intro i t
    show _ = (K.turned 0).curve i t
    rw [Knot.Link.turned_curve]
    show Knot.turnRot 0 π (K i (Knot.Link.flip true (2 * π * t))) = _
    rw [Knot.Link.flip_true]
  obtain ⟨D, hD⟩ := Diagram.exists_isProjectionOf_of_isGeneric_toPeriodOne hgen
  refine ⟨K₀, D, hD, (Knot.Link.isotopicB_mapEquiv_turnRot _ 0 π), fun i => ?_⟩
  obtain ⟨d, hd⟩ := (hturn ▸ hK : (K₀.turned 0).IsGeneric).exists_isProjectionOf
  refine (K₀.framingNumber_blackboard_turned 0 hD hd i).symm.trans ?_
  have hc : (K₀.turned 0).curve i = K.toPeriodOne.curve i := by
    funext t
    rw [Knot.Link.turned_curve]
    show Knot.turnRot 0 π (Knot.turnRot 0 π (K i (Knot.Link.flip true (-(2 * π * t))))) = _
    rw [hR, Knot.Link.flip_true, neg_neg]
    rfl
  exact congrArg (fun γ' : ℝ → EuclideanSpace ℝ (Fin 3) => round (Filter.limUnder
    (nhdsWithin 0 (Ioi (0 : ℝ))) fun ε => Canon.gaussLinkingIntegral γ'
      fun t => γ' t + ε • Canon.blackboardField γ' t)) hc

/-- Every framed link of the sphere has a diagram whose self-writhes are its framings. -/
theorem exists_selfWrithe_eq_framing
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃ (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (D : Diagram.PlaneDiagram n),
      L.toLink.IsotopicB K.toSphere ∧ D.IsProjectionOf K ∧
        ∀ i, D.selfWrithe i = L.framing i := by
  obtain ⟨k₀, hk₀⟩ := L.toLink.exists_isotopic_toSphere
  obtain ⟨F, e, hFe⟩ := Knot.IntFramedLink.exists_eq_ofPeriodOne ⟨k₀, L.framing⟩
  have hlink : Knot.Link.ofPeriodOne F.toLink e = k₀ := congrArg Knot.IntFramedLink.toLink hFe
  have hfr : ∀ i, F.framingNumber (e i) = L.framing i := fun i =>
    congrFun (congrArg Knot.IntFramedLink.framing hFe) i
  obtain ⟨_, T, hT⟩ := F.exists_bottomTangle
  obtain ⟨d, -, r, M, hM, hiso⟩ := hT
  obtain ⟨e₀, hvia⟩ := hiso.symm
  have hfn : ∀ j, (M.blackboard hM.1.immersed).framingNumber (e₀ j) = F.framingNumber j := by
    intro j
    obtain ⟨ψ, g, H, K⟩ := hvia
    exact (Canon.SpatialFramedLink.framingNumber_eq_of_isotopy e₀ ψ g H K j).trans
      (F.framingNumber_reverseComponents r j)
  have h1 := (Knot.FramedLink.isotopicB_ofPeriodOneFramed (n := n) hvia e).toLink
  let a : Fin n ≃ Fin M.numComponents := e.trans e₀
  have hn : M.numComponents = n := by simpa using (Fintype.card_congr a).symm
  let ε : Fin n → Bool := fun j => r (e j)
  have hrev : (Knot.Link.ofPeriodOne F.toLink e).reorient ε =
      (Knot.FramedLink.ofPeriodOneFramed (F.reverseComponents r) e).toLink := by
    refine Knot.Link.ext fun j t => ?_
    show F.curve (e j) ((2 * π)⁻¹ * Knot.Link.flip (r (e j)) t) =
      if r (e j) then F.curve (e j) (-((2 * π)⁻¹ * t)) else F.curve (e j) ((2 * π)⁻¹ * t)
    cases r (e j) <;> simp [Knot.Link.flip]
  let K₁ := Knot.Link.ofPeriodOne M (finCongr hn.symm)
  have hgen : K₁.toPeriodOne.IsGeneric := by
    obtain ⟨m, c, p1, p2, p3, p4⟩ := M
    cases hn
    exact (Knot.Link.toPeriodOne_ofPeriodOne (⟨m, c, p1, p2, p3, p4⟩ : Canon.Link)).symm ▸ hM.1
  obtain ⟨K₀, D, hD, hK₀, hDf⟩ := exists_selfWrithe_eq_framingNumber K₁ hgen
  let σ : Equiv.Perm (Fin n) := a.trans (finCongr hn)
  let ε' : Fin n → Bool := fun j => !ε j
  refine ⟨(K₀.reindex σ).reorient ε', (D.reindex σ).reorient ε', ?_,
    (hD.reindex σ).reorient ε', fun i => ?_⟩
  · have h2 : (k₀.reorient ε).IsotopicB (Knot.Link.ofPeriodOne M a) := by
      rw [← hlink, hrev]
      exact h1
    have h3 : k₀.IsotopicB ((Knot.Link.ofPeriodOne M a).reorient ε) := by
      have := h2.reorient ε
      rwa [show (k₀.reorient ε).reorient ε = k₀ from Knot.Link.ext fun j t => by
        show k₀ j (Knot.Link.flip (ε j) (Knot.Link.flip (ε j) t)) = k₀ j t
        cases ε j <;> simp [Knot.Link.flip]] at this
    have h4 : (Knot.Link.ofPeriodOne M a).reorient ε =
        ((K₁.reorient fun _ => true).reindex σ).reorient ε' := by
      refine Knot.Link.ext fun j t => ?_
      show M.curve (a j) ((2 * π)⁻¹ * Knot.Link.flip (ε j) t) =
        M.curve (finCongr hn.symm (σ j))
          ((2 * π)⁻¹ * Knot.Link.flip true (Knot.Link.flip (!ε j) t))
      have : finCongr hn.symm (σ j) = a j := by simp [σ]
      rw [this]
      cases ε j <;> simp [Knot.Link.flip]
    exact hk₀.trans ((h3.trans (h4 ▸ ((hK₀.reindex σ).reorient ε'))).toSphere)
  · rw [Diagram.PlaneDiagram.selfWrithe_reorient, Diagram.PlaneDiagram.selfWrithe_reindex, hDf]
    refine Eq.trans ?_ ((hfn (e i)).trans (hfr i))
    obtain ⟨m, c, p1, p2, p3, p4⟩ := M
    cases hn
    exact congrArg (fun γ' : ℝ → EuclideanSpace ℝ (Fin 3) => round (Filter.limUnder
      (nhdsWithin 0 (Ioi (0 : ℝ))) fun ε => Canon.gaussLinkingIntegral γ'
        fun t => γ' t + ε • Canon.blackboardField γ' t)) (funext fun t => by
          show c _ ((2 * π)⁻¹ * (2 * π * t)) = _
          rw [inv_mul_cancel_left₀ two_pi_pos.ne']
          simp [σ, a]
          rfl)

end Hennings

end
