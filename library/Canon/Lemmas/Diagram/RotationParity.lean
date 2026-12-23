/-
The parity of the invariant circles of the diagram of a rotation invariant link.
-/
import Canon.Lemmas.Diagram.PeriodicLinking
import Canon.Lemmas.Diagram.RotationQuotient
import Canon.Lemmas.Knot.AxisWinding

/-!
# Invariant circles and the linking number with the axis

For a link invariant under the rotation by `2π / p` about the vertical axis with regular projection,
every lifted state of the diagram has an odd number of invariant circles if the linking number
with the axis is odd.

* `Diagram.PD.IsMarking.exists_cyclicCover_odd_fixedCircles`
-/

open scoped Manifold ContDiff

namespace Diagram

/-- The rotation of the plane by `2π / p` in the complex coordinate. -/
theorem planeToComplex_planeRotation (p : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    planeToComplex (planeRotation (2 * Real.pi / p) x) =
      Complex.exp (2 * Real.pi * Complex.I / p) * planeToComplex x := by
  obtain ⟨z, rfl⟩ := Complex.orthonormalBasisOneI.repr.surjective x
  have e : ∀ z : ℂ, planeToComplex (Complex.orthonormalBasisOneI.repr z) = z := fun z => by
    apply Complex.ext <;> simp [planeToComplex_re, planeToComplex_im]
  rw [← Function.iterate_one (⇑(planeRotation (2 * Real.pi / p))), planeRotation_iterate_repr,
    pow_one, e, e]
  push_cast
  rw [div_mul_eq_mul_div]

/-- The map `z ↦ z ^ p` of the plane in the complex coordinate. -/
theorem planeToComplex_planePow (p : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    planeToComplex (planePow p x) = planeToComplex x ^ p := by
  have e : ∀ z : ℂ, planeToComplex (Complex.orthonormalBasisOneI.repr z) = z := fun z => by
    apply Complex.ext <;> simp [planeToComplex_re, planeToComplex_im]
  obtain ⟨z, rfl⟩ := Complex.orthonormalBasisOneI.repr.surjective x
  rw [planePow, e, e, LinearIsometryEquiv.symm_apply_apply]

namespace PD

variable {n k p : ℕ} {θ : ℝ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}
  {D : PlaneDiagram n} {D' : PlaneDiagram k} {π : Equiv.Perm (Fin n)} {φ : Fin n → ℝ → ℝ}
  {κ : Fin n → Fin k} {ψ : Fin n → ℝ → ℝ} {P P' : PD} {o : P.Orientation} {o' : P'.Orientation}
  {comp : P.Dart → Fin n} {par : P.Dart → ℝ} {comp' : P'.Dart → Fin k} {par' : P'.Dart → ℝ}

/-- **Odd linking with the axis gives odd numbers of invariant circles.**  The code of the diagram
covers that of the quotient diagram, keeping directions, and every lifted state has an odd number
of invariant circles if the linking number with the axis is odd. -/
theorem IsMarking.exists_cyclicCover_odd_fixedCircles (hp : p.Prime) (hθp : θ = 2 * Real.pi / p)
    (hθ : Complex.exp (θ * Complex.I) ^ p = 1) (hθ1 : Complex.exp (θ * Complex.I) ≠ 1)
    (hL : ∀ i t, Knot.horiz (L i t) ≠ 0) (hD : D.IsProjectionOf L)
    (hD' : D'.IsProjectionOf L') (hsym : ∀ i t, Knot.rotZ θ (L i t) = L (π i) (φ i t))
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (hpos : ∀ i t, 0 < deriv (φ i) t)
    (hper : ∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi)
    (hκ : Function.Surjective κ) (hκπ : ∀ i, κ (π i) = κ i)
    (hκfib : ∀ i j, κ i = κ j → ∃ m, (⇑π)^[m] i = j)
    (hq : ∀ i t, Knot.axisPow p (L i t) = L' (κ i) (ψ i t))
    (hψd : ∀ i, ContDiff ℝ ∞ (ψ i)) (hψpos : ∀ i t, 0 < deriv (ψ i) t)
    (hψ : ∀ i, Function.Surjective (ψ i))
    (hψper : ∀ i, ∃ N : ℤ, ∀ t, ψ i (t + 2 * Real.pi) = ψ i t + N * (2 * Real.pi))
    (h : P.IsMarking o D comp par) (h' : P'.IsMarking o' D' comp' par') :
    ∃ C : CyclicCover P P' p, (∀ d, o'.out (C.proj d) = o.out d) ∧
      (Odd L.axisLinkingNumber → ∀ s, Odd (C.fixedCircles s)) := by
  subst hθp
  have hψd' : ∀ i, Differentiable ℝ (ψ i) := fun i => (hψd i).differentiable (by simp)
  obtain ⟨C, ho, hdeck, hproj, hloops⟩ := h.exists_cyclicCover_of_rotation hp hθ hθ1 hL hD hD'
    hsym hφ hpos hper hκ hκπ hκfib hq hψd' hψpos hψ hψper h'
  refine ⟨C, ho, fun hodd s => ?_⟩
  have hcross := mem_crossings_quotient_iff hp hθ hθ1 hL hD hD' hsym hκ hq hψ
  have hpow : ∀ i t, planeToComplex (D' (κ i) (ψ i t)) = planeToComplex (D i t) ^ p :=
    fun i t => by rw [hD'.1, ← hq, vertProj_axisPow, planeToComplex_planePow, hD.1]
  have h0 : ∀ i t, D i t ≠ 0 := fun i t e => hL i t <| by
    rw [hD.1, vertProj_eq_repr_horiz, ← map_zero Complex.orthonormalBasisOneI.repr] at e
    exact Complex.orthonormalBasisOneI.repr.injective e
  have h0' : ∀ c x, D' c x ≠ 0 := fun c x e => by
    obtain ⟨i, rfl⟩ := hκ c
    obtain ⟨t, rfl⟩ := hψ i x
    have a := hpow i t
    rw [e, map_zero] at a
    exact h0 i t (planeToComplex_injective ((eq_zero_of_pow_eq_zero a.symm).trans (map_zero _).symm))
  obtain ⟨w, hw, hlk⟩ := hD.exists_winding h0
  obtain ⟨A', hA', -, hAc, hAp⟩ := (IsMarking.toRaw h').exists_complexDrawing
  have hA0 : (0 : ℂ) ∉ A'.support := by
    rintro ⟨c, x, e⟩
    exact h0' c x (planeToComplex_injective ((hA' c x).symm.trans e |>.trans (map_zero _).symm))
  obtain ⟨u, hu, hlog⟩ := exists_cutNumber A' hA0
  exact C.odd_fixedCircles_of_marking hp h h' ho (planeToComplex_planeRotation p) hdeck κ ψ hψd'
    (fun i => (hψd i).continuous_deriv (by simp))
    (fun i => strictMono_of_deriv_pos (hψpos i)) hpow hcross h0 h0' hproj A' hA' hAc hAp hu hlog
    (C.odd_cutTotal_add_fixedLoops hp h h' ho (planeToComplex_planeRotation p)
      (hD.map_planeRotation hsym) (fun i => (hφ i).continuous) hloops κ ψ hψd'
      (fun i => (hψd i).continuous_deriv (by simp))
      (fun i => strictMono_of_deriv_pos (hψpos i)) hpow hcross h0 h0' hproj A' hA' hAc hAp hlog w
      hw (hlk ▸ hodd)) s

end PD

end Diagram
