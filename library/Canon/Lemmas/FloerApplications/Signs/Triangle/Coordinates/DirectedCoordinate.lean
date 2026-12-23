/-
A falling evaluation as a coordinate of sign one that moves with the neck.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Coordinates.PositiveCoordinates

/-!
# Coordinates of sign one along a neck

At a triangle of the space let a form at a point complete the linearised equation to a bijection,
with border of sign `s`, and let its value fall as a length grows.  Then a coordinate of sign one,
times `-s`, grows with the length.

## Main results

* `FarFloer.Signs.exists_positiveTriangleCoordinate_directed`: the coordinate and its direction.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open FarFloer.ContactIndependence (TriangleOrientation triangleOperator triangleSections
  triangleTargets triangleForms)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X}
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {oab : CoherentOrientation 𝒥ab Tα Tβ} {obc : CoherentOrientation 𝒥bc Tβ Tγ}
  {oac : CoherentOrientation 𝒥ac Tα Tγ} {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)} {G : Set ↥(Tα ∩ Tβ)}
  {o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G}
  {x : ↥(Tα ∩ Tβ)} {y : ↥(Tβ ∩ Tγ)} {v : ↥(Tα ∩ Tγ)}
  {A : Type*} [TopologicalSpace A] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {ψ : TriangleClass Tα Tβ Tγ (x : X) y v}
  {ev : A → C(closedBall (0 : ℂ) 1, X)} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
  {ρ R : ℝ}

/-- **A coordinate of sign one moves with the neck** by minus the sign of a falling evaluation. -/
theorem exists_positiveTriangleCoordinate_directed
    (hS : IsTriangleSetting Tα Tβ Tγ (x : X) y v Jab Jbc Jac K) (hA : IsTriangleSpace p K ψ ev)
    (hK : K ∈ 𝒦) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hc : IsTriangleChart Tα Tβ Tγ (x : X) y v Φ Ψ V W ρ R) {C : Finset ℝ} {hC : IsSpaced C}
    (hC₁ : C = {0}) {u : A} {ξ : Punctured.PuncturedSections d hC p}
    (hξ : IsTriangleSection Φ ρ (Punctured.rep ξ) (ev u)) {q₀ : ℝ × ℝ}
    (hq₀ : q₀ ∈ ContactIndependence.triangleStrip) {ℓ : (Fin d → ℂ) →L[ℝ] ℝ}
    (hb : Function.Bijective fun w : Punctured.PuncturedSections d hC p =>
      (fderiv ℝ (fun η => Punctured.puncturedMap
          (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
          (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K) (0, η)) ξ w,
        ℓ (Punctured.rep w q₀)))
    {N : Set A} (hN : N ∈ 𝓝 u) {length : A → ℝ → Prop}
    (hfall : ∀ a ∈ N, ∀ b ∈ N, ∀ Ta Tb, Ta < Tb → length a Ta → length b Tb →
      ℓ (Ψ (q₀, stripForm (ev b) q₀)) < ℓ (Ψ (q₀, stripForm (ev a) q₀))) :
    ∃ c ∈ positiveTriangleCoordinates o p K ψ ev, u ∈ c.1 ∧ ∃ U ∈ 𝓝 u, ∀ a ∈ U, ∀ b ∈ U,
      ∀ Ta Tb, Ta < Tb → length a Ta → length b Tb →
        ((-o.sign ψ K (triangleRep Φ K (Punctured.rep ξ)) (Continuation.evalBorder q₀ ℓ) : ℤ) :
            ℝ) * c.2 a <
          ((-o.sign ψ K (triangleRep Φ K (Punctured.rep ξ)) (Continuation.evalBorder q₀ ℓ) : ℤ) :
            ℝ) * c.2 b := by
  subst hC₁
  obtain ⟨hu, hψ⟩ := hA.class_eq u
  have hgood := hA.good _ _ _ _ _ _ hc u ξ hξ
  have hsm := exists_norm_rep_le_of_isTriangleSection hc hξ
  obtain ⟨r, hr, hle⟩ := id hsm
  have ho : ContactIndependence.IsOverTriangle (triangleRep Φ K (Punctured.rep ξ)) K ψ :=
    hψ ▸ isOverTriangle_of_section hS hp hp' hc hu hξ hgood.1 hr (fun q _ => hle q)
  have hfr := isFraming_triangleRep_eval hS hp hp' hc hgood.1 hsm hq₀ hb
  set s := o.sign ψ K (triangleRep Φ K (Punctured.rep ξ)) (Continuation.evalBorder q₀ ℓ) with hs
  -- a form with sign one
  obtain ⟨ℓ', hb', hs', hℓ'⟩ : ∃ ℓ' : (Fin d → ℂ) →L[ℝ] ℝ,
      (Function.Bijective fun w : Punctured.PuncturedSections d isSpaced_zero p =>
        (fderiv ℝ (triangleEquation (p := p) Φ K) ξ w, ℓ' (Punctured.rep w q₀))) ∧
      o.sign ψ K (triangleRep Φ K (Punctured.rep ξ)) (Continuation.evalBorder q₀ ℓ') = 1 ∧
      ∀ w, (s : ℝ) * ℓ w = ℓ' w := by
    rcases o.sign_eq_one_or ψ K _ _ hK ho hfr with e | e
    · exact ⟨ℓ, hb, e, fun w => by rw [hs, e, Int.cast_one, one_mul]⟩
    obtain ⟨η, hη⟩ := hb.2 (0, 1)
    obtain ⟨hη0, hη1⟩ := Prod.mk.inj hη
    have hbn : Function.Bijective fun w : Punctured.PuncturedSections d isSpaced_zero p =>
        (fderiv ℝ (triangleEquation (p := p) Φ K) ξ w, (-ℓ) (Punctured.rep w q₀)) :=
      Function.Bijective.comp (g := fun z : _ × ℝ => (z.1, -z.2))
        ((Equiv.refl _).prodCongr (Equiv.neg ℝ)).bijective hb
    obtain ⟨hηs, hDη⟩ := kernel_mem_triangleSections hS hp hp' hc hgood.1 hsm
      (isFredholm_of_eval hp hp' hb) hη0
    refine ⟨-ℓ, hbn, ?_, fun w => by rw [hs, e]; simp⟩
    rw [sign_evalBorder_neg (o := o) (ψ := ψ) hK ho hfr hηs hDη rfl
      (isFraming_triangleRep_eval hS hp hp' hc hgood.1 hsm hq₀ hbn)
      (hη1.symm ▸ one_ne_zero), e]
    norm_num
  obtain ⟨c, hcm, huc⟩ :=
    exists_positiveTriangleCoordinate_of_sign hS hA hK hp hp' u hc hξ hq₀ hb' hs'
  obtain ⟨Φ', Ψ', V', W', ρ', R', ξ', p₁, ℓ₁, hc', hξ', hp₁, hb₁, hs₁, hcev⟩ := hcm.2.2.2 u huc
  obtain ⟨U, hU, hord⟩ := exists_nhds_triangle_order_iff hS hA hK hp hp' u hc hc' hξ hξ' hq₀ hp₁
    hb' hb₁ (hs₁.trans hs'.symm)
  refine ⟨c, hcm, huc, _, inter_mem hN (inter_mem hU hcev), fun a ha b hb'' Ta Tb hab hLa hLb => ?_⟩
  have hlt := hfall a ha.1 b hb''.1 Ta Tb hab hLa hLb
  have ea : c.2 a = _ := ha.2.2
  have eb : c.2 b = _ := hb''.2.2
  have key := hord b hb''.2.1 a ha.2.1
  have key' := hord a ha.2.1 b hb''.2.1
  simp only [triangleCoordinate, ← hℓ'] at key key'
  push_cast
  rcases o.sign_eq_one_or ψ K _ _ hK ho hfr with e | e <;> rw [← hs] at e <;>
    simp only [e, Int.cast_one, Int.cast_neg] at key key' ⊢
  · have h := key.1 (by simpa using hlt)
    rw [ea, eb]
    simp only [triangleCoordinate]
    linarith
  · have h := key'.1 (by simpa using hlt)
    rw [ea, eb]
    simp only [triangleCoordinate]
    linarith

end FarFloer.Signs
