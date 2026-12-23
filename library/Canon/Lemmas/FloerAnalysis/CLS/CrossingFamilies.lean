/-
Crossing charts of crossing families of circles.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Straightening
import Canon.Manifold3.PointedHeegaardDiagram

/-!
# Crossing charts of crossing families

Where two families of smoothly embedded circles cross, coordinates of the surface straighten both.

## Main results

* `FloerAnalysis.MOV.exists_isCrossingChart_of_crosses`: crossing charts of crossing families.
-/

open Set

namespace FloerAnalysis.MOV

open HeegaardFloer.CurveFamily

/-- At a common point of two crossing families of smoothly embedded circles there is a crossing
chart. -/
theorem exists_isCrossingChart_of_crosses {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] {n : ℕ} {a b : Fin n → Circle → X}
    (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b) {p : X}
    (hp : p ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b) :
    ∃ c, Manifold3.IsCrossingChart univ (Manifold3.circleSet a) (Manifold3.circleSet b) p c := by
  obtain ⟨⟨i, s, rfl⟩, j, t, ht⟩ : (∃ i s, a i s = p) ∧ ∃ j t, b j t = p := by
    simpa [Manifold3.circleSet] using hp
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
  obtain ⟨φ, rfl⟩ := Circle.exp_surjective t
  obtain ⟨r, σ, Ψ, -, -, -, -, hΨ, -, -, -, hax⟩ :=
    exists_straightening_crossing (n := 1) one_ne_zero ha hb hab ha.contMDiff hb.contMDiff
      ht.symm (U := univ) Filter.univ_mem
  refine ⟨(Homeomorph.Set.univ X).toOpenPartialHomeomorph.trans Ψ, ?_, ?_, ?_⟩
  · simp [hΨ.target_eq]
  · simpa [hΨ.map_self] using Ψ.left_inv hΨ.mem_source
  · intro z hz
    have hz' : Ψ.symm z ∈ Ψ.source := Ψ.map_target (hΨ.target_eq ▸ hz)
    have := hax _ hz'
    rw [Ψ.right_inv (hΨ.target_eq ▸ hz)] at this
    exact this

end FloerAnalysis.MOV
