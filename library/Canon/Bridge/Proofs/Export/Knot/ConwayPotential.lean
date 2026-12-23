/-
The Conway potential of a numbered diagram and the older Alexander–Conway function.
-/
import Canon.Bridge.Proofs.Export.Knot.AmbientIsotopy
import Canon.Bridge.Proofs.Lescop.Zeta
import Canon.Lemmas.Export.Knot.NumberedStateSum
import Canon.Diagram.NumberedDiagram

/-!
# The potential of a numbered diagram is the Alexander–Conway function

A numbered diagram has the factor of a closed braid with the same numbers, and at exponentials
this is the numerator of the word over the last variable less its inverse, which is the value of
the older Alexander–Conway function.  For two or more components both are Laurent polynomials in
the variables, so they agree at all points where the potential is read from the equations.

## Main results

* `Export.exists_isPotentialPolynomial_value`: the potential polynomial with its numbering.
* `Export.conwayPotential_eq_of_isAlexanderConwayFunction`: the comparison.
-/

noncomputable section

open Complex
open scoped Manifold ContDiff

namespace Export

open Diagram Lescop Canon

variable {k : ℕ}

/-- The variables of the exponentials of a point. -/
def expVariables {ι : Type*} (v : ι → ℂ) (a : ι) : ℂˣ := Units.mk0 (exp (v a)) (exp_ne_zero _)

/-- The quotient of a closed braid isotopic to a link, the strands numbered like its components,
is the Alexander–Conway function of the link at exponentials. -/
theorem topRatio_expVariables_eq {n : ℕ} {w : List (Fin (n + 1 - 1) × Bool)}
    {f : Fin k → Fin (n + 1)}
    {B L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} {lab : Fin (n + 1) → Fin k}
    (hB : _root_.Braid.IsClosedBraidFrom w f B) (hLB : L.IsotopicB B)
    (hlab : ∀ q, lab (_root_.Braid.strandPerm w q) = lab q)
    (hcyc : ∀ q, (_root_.Braid.strandPerm w).SameCycle (f (lab q)) q)
    {F : (Fin k → ℂ) → ℂ} (hF : L.toPeriodOne.IsAlexanderConwayFunction F) {v : Fin k → ℂ}
    (hv : ∀ c, exp (v c) ≠ exp (-v c)) :
    topRatio (expVariables v) ⟨n + 1, w, lab⟩ = F v := by
  obtain ⟨φ, hφ, g, hg, hcl, -⟩ := hB.exists_isLabelledClosure
  obtain rfl : g = lab := funext fun q => (hB.1 q).unique (hg q) (hcyc q)
  obtain ⟨FB, hFB⟩ := B.toPeriodOne.exists_isAlexanderConwayFunction
    (show k ≠ 0 from fun h0 => by subst h0; exact (g 0).elim0)
  obtain ⟨ψ, hψ⟩ := exists_ambientIsotopy_of_isotopicB hLB
  have hFF : F v = FB v := by
    exact (Canon.Link.IsAlexanderConwayFunction.apply_eq_of_isotopy (M := L.toPeriodOne)
      (M' := B.toPeriodOne) (Equiv.refl (Fin k)) ψ (fun _ => .id) hψ hF hFB hv :)
  have hnum := hFB.2 φ hφ n w g hcl v (hv _)
  have htop := topSum_last_eq_potentialNumerator w (v ∘ g) fun q => congrArg v (hlab q)
  have hd : exp (v (g (Fin.last n))) - exp (-v (g (Fin.last n))) ≠ 0 := sub_ne_zero.2 (hv _)
  rw [hFF, topRatio, eq_comm]
  refine (eq_div_iff ?_).2 ?_
  · simpa [expVariables, ← exp_neg] using hd
  · refine Eq.trans ?_ (hnum.trans htop.symm)
    simp [expVariables, ← exp_neg]

/-- The variables of the exponentials differ from their inverses away from the poles. -/
theorem expVariables_sub_inv_ne_zero {ι : Type*} {v : ι → ℂ} {a : ι}
    (h : exp (v a) ≠ exp (-v a)) :
    ((expVariables v a : ℂˣ) : ℂ) - ((expVariables v a : ℂˣ) : ℂ)⁻¹ ≠ 0 := by
  simpa [expVariables, ← exp_neg, sub_eq_zero] using h

/-- The equations of a potential polynomial at exponentials. -/
theorem hasFactor_of_isPotentialPolynomial {D : PD} {o : D.Orientation}
    {Q : AddMonoidAlgebra ℤ (D.Component → ℤ)} (hQ : IsPotentialPolynomial D o Q)
    (u : D.Component → ℂ) :
    HasFactor D o (expVariables u)
      (Q.coeff.sum fun v z => (z : ℂ) * exp (∑ a, (v a : ℂ) * u a)) := by
  intro b
  have h := congrArg (valueHom u).toRingHom (hQ b)
  rw [map_potentialSum_hom, map_mul, map_sub] at h
  have happly : ∀ P, (valueHom u).toRingHom P =
      P.coeff.sum fun v z => (z : ℂ) * exp (∑ a, (v a : ℂ) * u a) := fun P => by
    simp [valueHom, AddMonoidAlgebra.lift_apply, zsmul_eq_mul]
  have hvar : ∀ a, Units.map (valueHom u).toRingHom.toMonoidHom (componentVariable D a) =
      expVariables u a := fun a => Units.ext (by
    simp [componentVariable, valueHom, expVariables, Pi.single_apply])
  have hval : ∀ y : (AddMonoidAlgebra ℤ (D.Component → ℤ))ˣ,
      (valueHom u).toRingHom (y : AddMonoidAlgebra ℤ (D.Component → ℤ)) =
        (Units.map (valueHom u).toRingHom.toMonoidHom y : ℂˣ) := fun y => rfl
  rw [happly, hval, hval, map_inv] at h
  simp only [hvar] at h
  exact h

/-- A base arc lies on every component. -/
theorem exists_baseArc (D : PD) (a : D.Component) :
    ∃ b : D.Dart ⊕ Fin D.loops, Sum.elim D.componentOf D.loopComponent b = a := by
  obtain ⟨d, rfl⟩ | ⟨l, rfl⟩ := D.exists_eq_componentOf_or_loopComponent a
  exacts [⟨.inl d, rfl⟩, ⟨.inr l, rfl⟩]

/-- Two common factors agree as soon as one variable differs from its inverse. -/
theorem HasFactor.unique {D : PD} {o : D.Orientation} {x : D.Component → ℂˣ} {r r' : ℂ}
    (h : HasFactor D o x r) (h' : HasFactor D o x r') {a : D.Component}
    (ha : (x a : ℂ) - (x a : ℂ)⁻¹ ≠ 0) : r = r' := by
  obtain ⟨b, rfl⟩ := exists_baseArc D a
  refine mul_right_cancel₀ ?_ ((h b).symm.trans (h' b))
  simpa only [Units.val_inv_eq_inv_val] using ha

/-- **The potential polynomial of a numbered diagram** with two or more components takes at
exponentials the values of the Alexander–Conway function, at every point. -/
theorem exists_isPotentialPolynomial_value (hk : 2 ≤ k) {P : PD} {o : P.Orientation}
    {D : PlaneDiagram k} {comp : P.Dart → Fin k} {par : P.Dart → ℝ}
    (hm : P.IsMarking o D comp par) {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}
    (hL : D.IsDiagramOf L) {e : P.Component ≃ Fin k}
    (he : ∀ d, e (P.componentOf d) = comp d)
    {F : (Fin k → ℂ) → ℂ} (hF : L.toPeriodOne.IsAlexanderConwayFunction F) :
    ∃ Q, IsPotentialPolynomial P o Q ∧ ∀ v : Fin k → ℂ,
      F v = Q.coeff.sum fun x z => (z : ℂ) * exp (∑ a, (x a : ℂ) * v (e a)) := by
  obtain ⟨Q, hQ, -⟩ := exists_isPotentialPolynomial_of_isDiagramOf hk
    (show P.IsDiagramOf o L from ⟨D, ⟨comp, par, hm⟩, hL⟩)
  obtain ⟨n, w, f, B, lab, hB, hLB, hlab, -, hcyc, hfac⟩ :=
    exists_closedBraid_hasFactor_of_isMarking.{0} (by omega : 0 < k) hm hL he
  obtain ⟨p, -, -, rfl⟩ := hF.1.2
  have hne : k ≠ 1 := by omega
  have hval : ∀ v : Fin k → ℂ, alexanderConwayValue (halveExponents e Q) v =
      Q.coeff.sum fun x z => (z : ℂ) * exp (∑ a, (x a : ℂ) * v (e a)) := fun v => by
    rw [alexanderConwayValue_eq_squaresHom, if_neg hne, div_one, squaresHom_halveExponents]
  suffices alexanderConwayValue p = alexanderConwayValue (halveExponents e Q) from
    ⟨Q, hQ, fun v => (congrFun this v).trans (hval v)⟩
  refine alexanderConwayValue_eq_of_forall fun v hv => ?_
  refine Eq.trans ?_ (hval v).symm
  refine (topRatio_expVariables_eq hB hLB hlab hcyc hF hv).symm.trans ?_
  exact HasFactor.unique (hfac ℂ (expVariables v) fun c => expVariables_sub_inv_ne_zero (hv c))
    (hasFactor_of_isPotentialPolynomial hQ fun a => v (e a))
    (a := e.symm ⟨0, by omega⟩) (expVariables_sub_inv_ne_zero (hv _))

/-- **The potential of a numbered diagram of a link of the sphere is the older Alexander–Conway
function** of a link of space isotopic to it, at every point where some variable differs from its
inverse. -/
theorem conwayPotential_eq_of_isAlexanderConwayFunction
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k} {P : PD}
    {o : P.Orientation} {e : P.Component ≃ Fin k} (hP : P.IsNumberedDiagramOfSphere o K e)
    {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} (hK : K.IsotopicB L₀.toSphere)
    {F : (Fin k → ℂ) → ℂ} (hF : L₀.toPeriodOne.IsAlexanderConwayFunction F) {v : Fin k → ℂ}
    {i : Fin k} (hi : exp (v i) ≠ exp (-v i)) :
    LinkPoly.conwayPotential P o
        (fun a => Units.mk0 (exp (v (e a))) (exp_ne_zero _)) = F v := by
  obtain ⟨L, D, comp, par, hKL, hL, hm, he⟩ := hP
  have hLL₀ : L.IsotopicB L₀ := Knot.Link.isotopic_of_isotopic_toSphere (hKL.symm.trans hK)
  set x : P.Component → ℂˣ := expVariables fun a => v (e a)
  have hxi : (x (e.symm i) : ℂ) - (x (e.symm i) : ℂ)⁻¹ ≠ 0 :=
    expVariables_sub_inv_ne_zero (by simpa using hi)
  obtain ⟨FL, hFL⟩ := L.toPeriodOne.exists_isAlexanderConwayFunction
    (show k ≠ 0 from fun h0 => by subst h0; exact i.elim0)
  suffices hfac : HasFactor P o x (F v) by
    have h : ∃! r : ℂ, HasFactor P o x r := ⟨F v, hfac, fun r hr => HasFactor.unique hr hfac hxi⟩
    unfold LinkPoly.conwayPotential
    split_ifs with h₁
    · exact (h₁.unique h₁.choose_spec.1 hfac)
    · exact absurd h h₁
    · exact absurd h h₁
  have hD₀ : D.IsDiagramOf L₀ := hL.of_isotopic hLL₀
  rcases Nat.lt_or_ge k 2 with hk1 | hk2
  · obtain rfl : k = 1 := by have := i.isLt; omega
    have hv : ∀ c, exp (v c) ≠ exp (-v c) := fun c => Subsingleton.elim i c ▸ hi
    obtain ⟨n, w, f, B, lab, hB, hLB, hlab, -, hcyc, hfac⟩ :=
      exists_closedBraid_hasFactor_of_isMarking.{0} Nat.one_pos hm hD₀ he
    rw [← topRatio_expVariables_eq hB hLB hlab hcyc hF hv]
    exact hfac ℂ (expVariables v) fun c => expVariables_sub_inv_ne_zero (hv c)
  · obtain ⟨Q, hQ, hval⟩ := exists_isPotentialPolynomial_value hk2 hm hD₀ he hF
    rw [hval v]
    exact hasFactor_of_isPotentialPolynomial hQ fun a => v (e a)

end Export

end
