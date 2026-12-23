/-
Plus-stated tangles of the half-plane.
-/
import Canon.Lemmas.Skein.MonogonSpan
import Canon.Lemmas.Skein.StateGrading

/-!
# Plus-stated tangles of the half-plane vanish

The stated skein module of the half-plane is spanned by the empty tangle, of degree zero for the
grading by the sum of all states.  A tangle with arcs all of whose states are `+` has positive
degree, so its class is zero.

## Main statement

* `Export.mk_halfPlane_eq_zero`: the vanishing.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Export

/-- The class of a plus-stated tangle of the half-plane with one arc or more is zero. -/
theorem mk_halfPlane_eq_zero (R : Type*) [CommRing R] (r : Rˣ)
    (A : Skein.StatedSurfaceTangle (𝓡∂ 2) (EuclideanHalfSpace 2)) {m : ℕ}
    {c : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ}
    {a : Fin (m + 1) → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ}
    (h : Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) c a)
    (hA : A.1.2 = Skein.bandEnds a fun _ _ => (1 : ℤˣ)) :
    Skein.StatedSkein.mk Skein.halfPlaneOrientation R r A = 0 := by
  classical
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  set C : Unit → Set (EuclideanHalfSpace 2) := fun _ => univ
  have hC : ∀ i, ∀ x ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2), x ∈ C i →
      connectedComponentIn ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) x ⊆ C i :=
    fun i x _ _ => subset_univ _
  set E₀ := Skein.StatedTangle.empty (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) ℤˣ
  have h1 : (1 : Skein.StatedSkein Skein.halfPlaneOrientation R r) =
      Skein.StatedSkein.mk Skein.halfPlaneOrientation R r E₀ := rfl
  have hne : Skein.StatedTangle.stateDegree C E₀ ≠ Skein.StatedTangle.stateDegree C A := by
    intro e
    have e' : E₀.stateSum univ = A.stateSum univ := congrFun e ()
    obtain ⟨n', m', c', a', σ', h', hB', he'⟩ := E₀.2
    have hm : IsEmpty (Fin m') := ⟨fun j => by
      have hmem : a' j (0, 0) ∈ E₀.1.1 := by
        rw [hB']
        exact .inr (mem_iUnion.2 ⟨j, mem_image_of_mem _ ⟨by simp, by simp⟩⟩)
      exact hmem⟩
    rw [E₀.stateSum_eq h' he', A.stateSum_eq h hA, Skein.paramStateSum, Skein.paramStateSum] at e'
    simp at e'
    omega
  obtain ⟨x, hx, -⟩ := Skein.StatedSkein.existsUnique_smul_one_eq_halfPlane R r
    (Skein.StatedSkein.mk Skein.halfPlaneOrientation R r A)
  have h2 := Skein.StatedSkein.stateSumPart_mk_self Skein.halfPlaneOrientation R r C hC A
  rw [← hx, map_smul, h1, Skein.StatedSkein.stateSumPart_mk, if_neg hne, smul_zero] at h2
  rw [← hx, h1]
  exact h2.symm

end Export

end
