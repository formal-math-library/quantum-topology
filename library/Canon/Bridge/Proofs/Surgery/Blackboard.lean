import Canon.Bridge.Proofs.Diagram.Projection
import Canon.Bridge.Proofs.Surgery.VectorFramed
import Canon.Diagram.FramedDiagram
import Canon.Lemmas.Diagram.ComponentEquiv
import Canon.Diagram.Linking
import Canon.Other.Proofs.Lemmas.Knot.BlackboardWrithe
import Canon.Other.Proofs.Lemmas.Knot.Framing.HomotopicNumber

/-!
# The blackboard framing in the two parts of the library

The vertical field of `Knot.FramedLink.IsBlackboard` and the horizontal normal field of
`Canon.Link.blackboard` are homotopic framings, so they have one framing number. On a link whose
diagram is a marked code this number is the writhe `Diagram.PD.linking o s s` of the component.
So a diagram represents a framed link exactly when, with the writhes written on its components,
it is a diagram of that link with its framing numbers.
-/

noncomputable section

open scoped Manifold ContDiff
open Real Set Function

namespace Knot.FramedLink

variable {n : ℕ}

/-- The vertical projection of a link with the vertical framing is immersed. -/
theorem IsBlackboard.deriv_shadow_ne_zero {K : FramedLink (EuclideanSpace ℝ (Fin 3)) n}
    (hK : K.IsBlackboard) :
    ∀ i t, deriv (K.toLink.toPeriodOne.shadow i) t ≠ 0 := by
  intro i t hz
  have hz := (Canon.Link.deriv_shadow K.toLink.toPeriodOne i t).symm.trans hz
  rw [Prod.mk_eq_zero] at hz
  set v := deriv (K.toLink.toPeriodOne.curve i) t with hv
  have hv2 : v 2 ≠ 0 := fun h2 => K.toLink.toPeriodOne.deriv_ne_zero i t (by
    rw [← hv]; ext j; fin_cases j <;> simp [hz.1, hz.2, h2])
  refine (K.toPeriodOneFramed.isFraming i).ne_smul_deriv t (v 2)⁻¹ ?_
  show K.framing i _ = (v 2)⁻¹ • v
  rw [hK i]
  ext j
  fin_cases j <;> simp [hz.1, hz.2, hv2]

/-- The vertical field and the horizontal normal field of an immersed projection give one framing
number. -/
theorem IsBlackboard.framingNumber_eq {K : FramedLink (EuclideanSpace ℝ (Fin 3)) n}
    (hK : K.IsBlackboard) (i : Fin n) :
    K.toPeriodOneFramed.framingNumber i =
      (K.toLink.toPeriodOne.blackboard hK.deriv_shadow_ne_zero).framingNumber i := by
  set γ := K.toLink.toPeriodOne.curve i with hγ
  refine (Canon.SpatialFramedLink.framingNumber_eq_of_areFramingsHomotopic
    (G := K.toLink.toPeriodOne) ?_).symm
  show Canon.AreFramingsHomotopic γ (Canon.blackboardField γ) fun t => K.framing i (2 * π * t)
  let θ : ℝ → ℝ := fun u => Real.smoothTransition u * (π / 2)
  have hθ : ContDiff ℝ ∞ θ := Real.smoothTransition.contDiff.mul contDiff_const
  have hd : ContDiff ℝ ∞ (deriv γ) :=
    (contDiff_infty_iff_deriv.mp (K.toLink.toPeriodOne.smooth i)).2
  refine ⟨fun u t => !₂[-(Real.cos (θ u) * deriv γ t 1), Real.cos (θ u) * deriv γ t 0,
    Real.sin (θ u)], ?_, fun u => ?_, ?_, ?_⟩
  · have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.cos (θ p.1) :=
      Real.contDiff_cos.comp (hθ.comp contDiff_fst)
    have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.sin (θ p.1) :=
      Real.contDiff_sin.comp (hθ.comp contDiff_fst)
    have hp : ∀ j : Fin 3, ContDiff ℝ ∞ fun p : ℝ × ℝ => deriv γ p.2 j := fun j =>
      (contDiff_euclidean.1 hd j).comp contDiff_snd
    refine contDiff_euclidean.2 fun j => ?_
    fin_cases j
    · exact (hc.mul (hp 1)).neg
    · exact hc.mul (hp 0)
    · exact hs
  · have hper : ∀ t, deriv γ (t + 1) = deriv γ t := fun t => by
      rw [← deriv_comp_add_const]
      exact congrArg (fun f => deriv f t) (funext (K.toLink.toPeriodOne.periodic i))
    refine ⟨contDiff_euclidean.2 fun j => ?_, fun t => by simp only [hper], fun t c hc => ?_⟩
    · fin_cases j <;> simp <;> fun_prop
    · have e0 := congrArg (fun p : (EuclideanSpace ℝ (Fin 3)) => p 0) hc
      have e1 := congrArg (fun p : (EuclideanSpace ℝ (Fin 3)) => p 1) hc
      have e2 := congrArg (fun p : (EuclideanSpace ℝ (Fin 3)) => p 2) hc
      simp at e0 e1 e2
      have hxy : deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2 ≠ 0 := by
        intro h
        refine hK.deriv_shadow_ne_zero i t ?_
        refine (Canon.Link.deriv_shadow K.toLink.toPeriodOne i t).trans ?_
        rw [← hγ]
        refine Prod.ext ?_ ?_ <;>
          simp only [Prod.fst_zero, Prod.snd_zero] <;>
          nlinarith [sq_nonneg (deriv γ t 0), sq_nonneg (deriv γ t 1)]
      have hcos : Real.cos (θ u) = 0 := by
        have : Real.cos (θ u) * (deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) = 0 := by
          linear_combination deriv γ t 0 * e1 - deriv γ t 1 * e0
        exact (mul_eq_zero.1 this).resolve_right hxy
      rw [hcos, zero_mul, neg_zero] at e0
      rw [hcos, zero_mul] at e1
      rcases eq_or_ne c 0 with rfl | hc0
      · rw [zero_mul] at e2
        nlinarith [Real.sin_sq_add_cos_sq (θ u)]
      · refine hxy ?_
        rw [(mul_eq_zero.1 e0.symm).resolve_left hc0, (mul_eq_zero.1 e1.symm).resolve_left hc0]
        ring
  · funext t
    ext j
    fin_cases j <;> simp [θ, Canon.blackboardField]
  · funext t
    rw [hK i]
    ext j
    fin_cases j <;> simp [θ]

end Knot.FramedLink

namespace Diagram.PD

variable {n : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram n}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- The blackboard framing number of a component of a link is the writhe of the component of a
code that draws it. -/
theorem IsMarking.framingNumber_blackboard {comp : P.Dart → Fin n} {par : P.Dart → ℝ}
    (hm : P.IsMarking o D comp par) (hD : D.IsProjectionOf L) (e : P.Component ≃ Fin n)
    (he : ∀ d, e (P.componentOf d) = comp d) (h : ∀ i t, deriv (L.toPeriodOne.shadow i) t ≠ 0)
    (s : P.Component) :
    (L.toPeriodOne.blackboard h).framingNumber (e s) = P.linking o s s := by
  obtain ⟨V, hcomp⟩ := hm.exists_visits_toLinkDiagram hD
  let strand : Fin P.numCrossings × Bool → Fin n × ℝ := V.strand
  have hV := V.framingNumber_blackboard (e s)
  refine hV.trans ?_
  rw [linking, Finset.sum_filter]
  refine Finset.sum_congr rfl fun (c : P.Crossing) _ => ?_
  have ho : ∀ b : Bool, (strand (c, b)).1 =
      e (P.componentOf (c, if (b == P.oddOver c) then 1 else 0)) := fun b => by
    rw [he, ← hcomp]
    congr 3
    show b = P.isOver (c, _)
    rw [P.isOver_eq]
    cases b <;> cases P.oddOver c <;> decide
  have ho' : ∀ b : Bool, (strand (c, b)).1 = e s ↔
      P.componentOf (c, if (b == P.oddOver c) then 1 else 0) = s := fun b => by
    rw [ho b]; exact e.apply_eq_iff_eq
  have hiff : (strand (c, true)).1 = e s ∧ (strand (c, false)).1 = e s ↔
      P.overComponent c = s ∧ P.underComponent c = s := by
    rw [overComponent, underComponent]
    refine (and_congr (ho' true) (ho' false)).trans ?_
    cases P.oddOver c <;> rfl
  by_cases hc : P.overComponent c = s ∧ P.underComponent c = s
  · rw [if_pos hc]
    exact if_pos (hiff.2 hc)
  · rw [if_neg hc]
    exact if_neg (mt hiff.1 hc)

/-- A diagram with the writhes written on its components draws each link that it is read off,
with its blackboard framing numbers. -/
theorem IsMarking.isFramedDiagramOfSphere_linking {comp : P.Dart → Fin n} {par : P.Dart → ℝ}
    (hm : P.IsMarking o D comp par) (hD : D.IsProjectionOf L) (e : P.Component ≃ Fin n)
    (he : ∀ d, e (P.componentOf d) = comp d) (h : ∀ i t, deriv (L.toPeriodOne.shadow i) t ≠ 0) :
    P.IsFramedDiagramOfSphere o (fun s => P.linking o s s)
      ⟨L.toSphere, (L.toPeriodOne.blackboard h).framingNumber⟩ :=
  ⟨L, D, comp, par, e, Knot.Link.IsotopicB.refl _, hD, hm, he,
    fun s => (hm.framingNumber_blackboard hD e he h s).symm⟩

/-- A diagram with the writhes written on its components draws each link that it is read off and
that carries the vertical framing, with the framing numbers of that framing. -/
theorem IsMarking.isFramedDiagramOfSphere_of_isBlackboard {comp : P.Dart → Fin n}
    {par : P.Dart → ℝ} {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n} (hK : K.IsBlackboard)
    (hm : P.IsMarking o D comp par) (hD : D.IsProjectionOf K.toLink) (e : P.Component ≃ Fin n)
    (he : ∀ d, e (P.componentOf d) = comp d) :
    P.IsFramedDiagramOfSphere o (fun s => P.linking o s s)
      ⟨K.toLink.toSphere, K.toPeriodOneFramed.framingNumber⟩ := by
  have h := hm.isFramedDiagramOfSphere_linking hD e he hK.deriv_shadow_ne_zero
  have hn : K.toPeriodOneFramed.framingNumber =
      (K.toLink.toPeriodOne.blackboard hK.deriv_shadow_ne_zero).framingNumber :=
    funext hK.framingNumber_eq
  exact (congrArg (fun f => P.IsFramedDiagramOfSphere o (fun s => P.linking o s s)
    (⟨K.toLink.toSphere, f⟩ : Knot.IntFramedLink (𝓡 3)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)) hn).mpr h

/-- If the writhes of a code are the framings of a framed link of the sphere that it draws, its
translation represents, with the blackboard framing, a framed link of period one with that link
and those framing numbers. -/
theorem IsFramedDiagramOfSphere.exists_representsFramed
    {F : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (hF : P.IsFramedDiagramOfSphere o (fun s => P.linking o s s) F) :
    ∃ (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (G : Canon.SpatialFramedLink) (a : Fin n ≃ Fin G.numComponents),
      G.toLink = K.toPeriodOne ∧ (∀ i, Knot.Link.ofPeriodOne G.toLink a i = K i) ∧
        F.toLink.IsotopicB K.toSphere ∧ (∀ i, G.framingNumber (a i) = F.framing i) ∧
        (P.toLinkDiagram o).RepresentsFramed G := by
  obtain ⟨K, D, comp, par, e, hiso, hD, hm, he, hf⟩ := hF
  have hg := hD.isGeneric_toPeriodOne
  refine ⟨K, K.toPeriodOne.blackboard hg.immersed, Equiv.refl (Fin n), rfl, fun i => ?_, hiso,
    fun i => ?_, K.toPeriodOne,
    Presents.isProjectionOf_toLinkDiagram ⟨comp, par, hm⟩ hD,
    Canon.SpatialFramedLink.isIsotopic_refl _⟩
  · exact congrArg (fun M : Knot.Link _ _ n => M i) (Knot.Link.ofPeriodOne_toPeriodOne K)
  · obtain ⟨s, rfl⟩ := e.surjective i
    show (K.toPeriodOne.blackboard hg.immersed).framingNumber (e s) = _
    rw [hm.framingNumber_blackboard hD e he hg.immersed s]
    exact hf s

/-- A code whose translation represents a framed link draws, with the writhes written on its
components, a framed link of the sphere with the link and the framing numbers of that one. -/
theorem exists_isFramedDiagramOfSphere_of_representsFramed {G : Canon.SpatialFramedLink}
    (hG : (P.toLinkDiagram o).RepresentsFramed G) :
    ∃ a : Fin G.numComponents ≃ Fin G.numComponents,
      P.IsFramedDiagramOfSphere o (fun s => P.linking o s s)
        ⟨(Knot.Link.ofPeriodOne G.toLink a).toSphere, fun i => G.framingNumber (a i)⟩ := by
  obtain ⟨M, hM, hMG⟩ := hG
  obtain ⟨g, hg⟩ := hMG
  have hnum : ∀ i, G.framingNumber (g i) = (M.blackboard hM.1.immersed).framingNumber i := by
    obtain ⟨ψ, r, H, K⟩ := hg
    exact Canon.SpatialFramedLink.framingNumber_eq_of_isotopy g ψ r H K
  have hm : M.numComponents = G.numComponents :=
    (by simpa using Fintype.card_congr g :
      (M.blackboard hM.1.immersed).numComponents = G.numComponents)
  obtain ⟨m, γ, p1, p2, p3, p4⟩ := M
  cases hm
  let M : Canon.Link := ⟨G.numComponents, γ, p1, p2, p3, p4⟩
  let L₀ := Knot.Link.ofPeriodOne M (Equiv.refl _)
  have hL₀ : L₀.toPeriodOne = M := Knot.Link.toPeriodOne_ofPeriodOne M
  obtain ⟨D, hD, hP⟩ := isProjectionOf_toLinkDiagram_iff.1 (hL₀.symm ▸ hM :
    (P.toLinkDiagram o).IsProjectionOf L₀.toPeriodOne)
  obtain ⟨comp, par, hmk⟩ := hP
  obtain ⟨e, he⟩ := hmk.exists_componentEquiv
  have himm : ∀ i t, deriv (L₀.toPeriodOne.shadow i) t ≠ 0 := hD.isGeneric_toPeriodOne.immersed
  have heq : ∀ i, (L₀.toPeriodOne.blackboard himm).framingNumber i =
      (M.blackboard hM.1.immersed).framingNumber i := by
    intro i
    have hc : ∀ t, L₀ i (2 * π * t) = γ i t := fun t => by
      show γ i ((2 * π)⁻¹ * (2 * π * t)) = γ i t
      rw [inv_mul_cancel_left₀ (by positivity)]
    exact congrArg (fun γ' : ℝ → EuclideanSpace ℝ (Fin 3) => round (Filter.limUnder
      (nhdsWithin 0 (Ioi (0 : ℝ))) fun ε => Canon.gaussLinkingIntegral γ'
        fun t => γ' t + ε • Canon.blackboardField γ' t)) (funext hc)
  refine ⟨g, L₀, D, comp, par, e, ?_, hD, hmk, he, fun s => ?_⟩
  · have h1 := Knot.FramedLink.isotopicB_ofPeriodOneFramed hg (Equiv.refl (Fin G.numComponents))
    exact Knot.Link.isotopic_toSphere_iff.2 h1.toLink.symm
  · show P.linking o s s = G.framingNumber (g (e s))
    exact ((hnum (e s)).trans
      ((heq (e s)).symm.trans (hmk.framingNumber_blackboard hD e he himm s))).symm

end Diagram.PD
