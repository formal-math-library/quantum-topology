/-
A connected diagram without crossings is one kink away from one with a crossing.
-/
import Canon.Diagram.MoveBound.Proofs.Reduction
import Canon.Diagram.PlaneConnected
import Canon.Lemmas.Diagram.FamilyIsotopy
import Canon.Lemmas.Diagram.MoveReorient
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Diagram.PlaneProjectionEq
import Canon.Lemmas.Diagram.PlaneSymmetry
import Canon.Lemmas.Diagram.WitnessMoves
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.Schoenflies

/-!
# A kink on a diagram without crossings

A connected diagram without crossings is one smooth simple closed curve.  By the smooth Schoenflies
theorem it is plane isotopic to the round circle in one of its two directions, to which one first
move gives a crossing.

## Main results

* `LowDimensionalTopology.Tower.exists_joinedWithin_crossingNumber_pos`.
-/

open Set Diagram Diagram.PlaneDiagram Diagram.Witness Canon.PlaneCurves
open scoped Manifold ContDiff Real

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The point of space over a point of the complex plane at height zero. -/
private def flatPoint : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  Complex.reCLM.smulRight (EuclideanSpace.single 0 (1 : ℝ)) +
    Complex.imCLM.smulRight (EuclideanSpace.single 1 (1 : ℝ))

private theorem vertProj_flatPoint (z : ℂ) : vertProj (flatPoint z) = !₂[z.re, z.im] := by
  ext j
  fin_cases j <;> simp [flatPoint, vertProj]

/-- The diagrams of isotopic loops are plane isotopic. -/
private theorem numberedIsotopic_of_loopIsotopic {c c' : ℝ → ℂ} (h : LoopIsotopic c c')
    {A B : PlaneDiagram 1} (hA : A.crossings = ∅) (hB : B.crossings = ∅)
    (hAc : ∀ t, A 0 t = !₂[(c (t / (2 * π))).re, (c (t / (2 * π))).im])
    (hBc : ∀ t, B 0 t = !₂[(c' (t / (2 * π))).re, (c' (t / (2 * π))).im]) :
    A.NumberedIsotopic B := by
  obtain ⟨Φ, hΦ, hl, rfl, rfl⟩ := h
  set γ : ℝ → Fin 1 → ℝ → EuclideanSpace ℝ (Fin 3) := fun u _ t => flatPoint (Φ u (t / (2 * π)))
    with hγ
  have hvp : ∀ u t, vertProj (γ u 0 t) = !₂[(Φ u (t / (2 * π))).re, (Φ u (t / (2 * π))).im] :=
    fun u t => vertProj_flatPoint _
  have hper : ∀ u i, Function.Periodic (γ u i) (2 * π) := fun u i t => by
    simp only [γ]
    rw [show (t + 2 * π) / (2 * π) = t / (2 * π) + 1 by field_simp, (hl u).periodic]
  have hinj : ∀ u i j s t, vertProj (γ u i s) = vertProj (γ u j t) → SameParam i j s t := by
    intro u i j s t e
    have e' : Φ u (s / (2 * π)) = Φ u (t / (2 * π)) := by
      have e0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) e
      have e1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) e
      simp only [γ, vertProj_flatPoint] at e0 e1
      exact Complex.ext (by simpa using e0) (by simpa using e1)
    obtain ⟨m, hm⟩ := (hl u).inj _ _ e'
    refine ⟨Subsingleton.elim _ _, -m, ?_⟩
    field_simp at hm
    push_cast
    linarith
  have hd : ∀ u i t, deriv (γ u i) t = flatPoint ((1 / (2 * π)) • deriv (Φ u) (t / (2 * π))) :=
    fun u i t => (flatPoint.hasFDerivAt.comp_hasDerivAt t
      ((((hl u).contDiff.differentiable (by simp) _).hasDerivAt).scomp t
        ((hasDerivAt_id t).div_const (2 * π)))).deriv
  have himm : ∀ u i t, vertProj (deriv (γ u i) t) ≠ 0 := fun u i t h0 => by
    rw [hd u i t, vertProj_flatPoint] at h0
    have e0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) h0
    have e1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) h0
    have hz : (1 / (2 * π)) • deriv (Φ u) (t / (2 * π)) = 0 :=
      Complex.ext (by simpa using e0) (by simpa using e1)
    exact (hl u).deriv_ne _ ((smul_eq_zero.1 hz).resolve_left (by positivity))
  have hsm : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => γ p.1 i p.2 := fun i =>
    flatPoint.contDiff.comp (hΦ.comp (contDiff_fst.prodMk (contDiff_snd.div_const _)))
  let F : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 := fun u =>
    Knot.Link.ofContDiff (γ u) (fun i => (hsm i).comp (contDiff_const.prodMk contDiff_id)) (hper u)
      (fun i t h0 => himm u i t (by rw [h0]; ext j; fin_cases j <;> simp [vertProj]))
      fun i j s t e => hinj u i j s t (congrArg vertProj e)
  let E : ℝ → PlaneDiagram 1 := fun u =>
    ofLinkInjective (F u) (himm u) (hinj u)
  have hE : ∀ u, (E u).IsProjectionOf (F u) := fun u => isProjectionOf_ofLink _ _ _ _
  have hend : ∀ (D : PlaneDiagram 1) u, D.crossings = ∅ →
      (∀ t, D 0 t = vertProj (γ u 0 t)) → D = E u := fun D u hD hc =>
    IsProjectionOf.diagram_eq (L := F u)
      ⟨fun i t => by rw [Subsingleton.elim i 0]; exact hc t, fun i j s t e hne =>
        absurd (D.mem_crossings e hne) (by simp [hD])⟩ (hE u)
  rw [hend A 0 hA fun t => (hAc t).trans (hvp 0 t).symm,
    hend B 1 hB fun t => (hBc t).trans (hvp 1 t).symm]
  exact numberedIsotopic_of_family F hsm zero_le_one E fun u _ => hE u

/-- **A kink.**  A connected diagram without crossings is joined by one step to a connected
diagram with one crossing. -/
theorem exists_joinedWithin_crossingNumber_pos {k : ℕ} {A : PlaneDiagram k} (hA : A.IsConnected)
    (h0 : A.crossingNumber = 0) : ∃ B : PlaneDiagram k, B.IsConnected ∧ 0 < B.crossingNumber ∧
      B.crossingNumber ≤ 2 ∧ JoinedWithin 1 A B := by
  have hcr : A.crossings = ∅ := (ncard_eq_zero A.finite_crossings).1 h0
  obtain rfl : k = 1 := by
    obtain ⟨x, hx⟩ := hA.nonempty
    obtain ⟨i, -⟩ := mem_iUnion.1 hx
    by_contra hk
    obtain ⟨j, hj⟩ : ∃ j : Fin k, j ≠ i := by
      by_cases hi : i.val = 0
      · exact ⟨⟨1, by omega⟩, fun e => by simp [← e] at hi⟩
      · exact ⟨⟨0, i.pos⟩, fun e => hi (by simp [← e])⟩
    have hcl : ∀ S : Set (Fin k), IsClosed (⋃ l ∈ S, range (A l)) := fun S =>
      (Set.toFinite S).isClosed_biUnion fun l _ => by
        rw [← (A.periodic l).image_Icc Real.two_pi_pos 0]
        exact (isCompact_Icc.image (A.contDiff l).continuous).isClosed
    obtain ⟨y, -, hyi, hyj⟩ := isPreconnected_closed_iff.1 hA.isPreconnected
      (⋃ l ∈ ({i} : Set (Fin k)), range (A l)) (⋃ l ∈ ({i}ᶜ : Set (Fin k)), range (A l))
      (hcl _) (hcl _) (fun y hy => by
        obtain ⟨l, hl⟩ := mem_iUnion.1 hy
        by_cases e : l = i
        · exact Or.inl (mem_biUnion e hl)
        · exact Or.inr (mem_biUnion e hl))
      ⟨A i 0, mem_iUnion.2 ⟨i, 0, rfl⟩, mem_biUnion rfl ⟨0, rfl⟩⟩
      ⟨A j 0, mem_iUnion.2 ⟨j, 0, rfl⟩, mem_biUnion hj ⟨0, rfl⟩⟩
    obtain ⟨l, hl, s, hs⟩ := mem_iUnion₂.1 hyi
    obtain ⟨l', hl', t, ht⟩ := mem_iUnion₂.1 hyj
    have : A l s ∈ A.crossings :=
      A.mem_crossings (hs.trans ht.symm) fun e => hl' (e.1.symm.trans hl)
    simp [hcr] at this
  set c : ℝ → ℂ := fun t => ⟨A 0 (2 * π * t) 0, A 0 (2 * π * t) 1⟩ with hc
  have hloop : IsLoop c := by
    have hsm : ContDiff ℝ ∞ fun t => A 0 (2 * π * t) :=
      (A.contDiff 0).comp (contDiff_const.mul contDiff_id)
    have heq : c = fun t => Complex.equivRealProdCLM.symm
        (A 0 (2 * π * t) 0, A 0 (2 * π * t) 1) := funext fun t => rfl
    refine ⟨?_, fun t => ?_, fun s t e => ?_, fun t h => ?_⟩
    · rw [heq]
      exact Complex.equivRealProdCLM.symm.contDiff.comp
        (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hsm).prodMk
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hsm))
    · simp only [c]
      rw [show 2 * π * (t + 1) = 2 * π * t + 2 * π by ring, A.periodic 0]
    · have e' : A 0 (2 * π * s) = A 0 (2 * π * t) := by
        ext j
        fin_cases j
        · exact congrArg Complex.re e
        · exact congrArg Complex.im e
      by_contra hm
      have := A.mem_crossings e' fun ⟨_, m, hm'⟩ => hm ⟨-m, by
        have := Real.pi_pos
        push_cast
        nlinarith⟩
      simp [hcr] at this
    · have hd : HasDerivAt c ⟨(2 * π) * deriv (A 0) (2 * π * t) 0,
          (2 * π) * deriv (A 0) (2 * π * t) 1⟩ t := by
        have h1 : HasDerivAt (fun t => A 0 (2 * π * t)) ((2 * π) • deriv (A 0) (2 * π * t)) t :=
          (((A.contDiff 0).differentiable (by simp) _).hasDerivAt).scomp t
            (by simpa using (hasDerivAt_id t).const_mul (2 * π))
        rw [heq]
        exact Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt t
          (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt t h1).prodMk
            ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt t h1))
      rw [hd.deriv] at h
      refine A.deriv_ne_zero 0 (2 * π * t) ?_
      ext j
      fin_cases j
      · simpa [Real.pi_ne_zero] using congrArg Complex.re h
      · simpa [Real.pi_ne_zero] using congrArg Complex.im h
  have hAc : ∀ t, A 0 t = !₂[(c (t / (2 * π))).re, (c (t / (2 * π))).im] := fun t => by
    have e : 2 * π * (t / (2 * π)) = t := by field_simp
    ext j
    fin_cases j <;> simp [c, e]
  set K₀ := kinkDiagram false false true true
  have hK₀ : K₀.crossings = ∅ := crossings_kinkDiagram_false_false _ _
  have hround : ∀ (i : Fin 1) t, K₀ i t = !₂[Real.cos t, Real.sin t] := fun i t => by
    rw [kinkDiagram_apply]
    simp [kinkProfile]
  have hconn : ∀ D : PlaneDiagram 1, D.IsConnected := fun D => by
    unfold PlaneDiagram.IsConnected
    rw [show (⋃ i, range (D i)) = range (D 0) from
      iSup_unique (f := fun i : Fin 1 => range (D i))]
    exact isConnected_range (D.contDiff _).continuous
  have hkink : AddsKink K₀ (kinkDiagram true false true true) kinkCentre (197 / 100) 0 (-kinkArc)
      kinkArc (π / 6) (5 * π / 6) :=
    ⟨kinkDiagram_changed true false true true, kinkDiagram_doublePoints_false_false true true,
      kinkDiagram_doublePoints_true_false true true⟩
  have hjoin : ∀ (E B : PlaneDiagram 1), E.NumberedIsotopic A → E.IsOmega1 B →
      JoinedWithin 1 A B := fun E B h hm => by
    refine ⟨1, le_rfl, ![A, B], rfl, fun i => ?_, PlaneIsotopic.refl B⟩
    fin_cases i
    exact ⟨E, B, h.symm.planeIsotopic, Or.inl hm, PlaneIsotopic.refl B⟩
  rcases hloop.exists_isotopic_circle with h | h
  · refine ⟨kinkDiagram true false true true, hconn _, ?_, ?_,
      hjoin K₀ _ (numberedIsotopic_of_loopIsotopic h hK₀ hcr (fun t => ?_) hAc)
        (Or.inl ⟨_, _, _, _, _, _, _, hkink⟩)⟩ <;>
      try rw [crossingNumber_kinkDiagram_true_false]
    · exact one_pos
    · omega
    · have e : 2 * π * (t / (2 * π)) = t := by field_simp
      rw [hround]
      ext j
      fin_cases j <;> simp [circleMap, e, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  · obtain ⟨a₁, b₁, s₁, t₁, hk'⟩ := hkink.exists_reorient (ε := fun _ => true)
    refine ⟨(kinkDiagram true false true true).reorient fun _ => true, hconn _, ?_, ?_,
      hjoin (K₀.reorient fun _ => true) _ (numberedIsotopic_of_loopIsotopic h
        (by rw [crossings_reorient]; exact hK₀) hcr (fun t => ?_) hAc)
        (Or.inl ⟨_, _, _, _, _, _, _, hk'⟩)⟩ <;>
      try rw [crossingNumber_reorient, crossingNumber_kinkDiagram_true_false]
    · exact one_pos
    · omega
    · have e : 2 * π * (t / (2 * π)) = t := by field_simp
      rw [reorient_apply, hround]
      ext j
      fin_cases j <;> simp [flipParam, circleMap, e, Complex.exp_re, Complex.exp_im]

end LowDimensionalTopology.Tower
