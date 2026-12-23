/-
Doubles of diagrams with the same values.
-/
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Doubling.Stack
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Twist

/-!
# Doubles and equal values

Whether one diagram is a double of another depends only on the values of the two.

## Main results

* `FiniteTypeFoundations.QTangleDecomposition.IsDouble.congr`
-/

noncomputable section

namespace FiniteTypeFoundations

open StrandChord Jacobi
open StrandChord.CompletedChordAlgebra (glue IsCabledGluing pushExponent)

namespace QTangleDecomposition

variable {X Y X' Y' : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype X'] [DecidableEq X'] [Fintype Y'] [DecidableEq Y'] {R : Type*} [CommRing R] [Algebra ℚ R]
  {Φ : CompletedChordAlgebra R (Fin 3)} {D : QTangleDecomposition X} {E : QTangleDecomposition Y}

/-- Diagrams without circles that have the same value have the same series of chord diagrams, up
to naming the components. -/
theorem SameValue.exists_withNu_eq (h : SameValue Φ D E) (hE : ∀ y, E.closed y = false) :
    ∃ π : Y ≃ X, D.IsMatching E π ∧ E.withNu Φ E.numMinima =
      glue R (fun x => (π.symm x, 0)) (fun _ => false) (D.withNu Φ D.numMinima) := by
  obtain ⟨π, hπ, e⟩ := h.exists_matching
  refine ⟨π, hπ, ?_⟩
  have hcl : E.closed = fun _ => false := funext hE
  refine completedChordsToJacobi_injective ?_
  rw [← hcl]
  exact Subtype.ext (funext fun d => (e d).trans (hπ.completedChordsToJacobi_glue _ d).symm)

variable {D' : QTangleDecomposition X'} {E' : QTangleDecomposition Y'}
  {χ : (CompletedChordAlgebra R (Fin 2))ˣ} {t b : NonAssocWord (Bool × Bool)}

/-- **Doubles depend only on values.** -/
theorem IsDouble.congr (hχ : pullU R ![some 1, some 0] χ = χ) (h : D.IsDouble Φ χ t b D')
    (hE : SameValue Φ D E) (hE' : SameValue Φ D' E') : E.IsDouble Φ χ t b E' := by
  obtain ⟨f, hf, hx, hv⟩ := h.exists_over
  have arc : ∀ y, E.closed y = false := fun y => by
    obtain ⟨π, hπ, -⟩ := hE.exists_matching
    rw [← hπ.closed, h.arc]
  have arc' : ∀ y, E'.closed y = false := fun y => by
    obtain ⟨π, hπ, -⟩ := hE'.exists_matching
    rw [← hπ.closed, h.arc']
  obtain ⟨π, hπ, e⟩ := hE.exists_withNu_eq arc
  obtain ⟨π', hπ', e'⟩ := hE'.exists_withNu_eq arc'
  have hentry : ∀ x, E.entryPlace (π.symm x) = D.entryPlace x := fun x => by
    rw [← hπ.entry _ (arc _), π.apply_symm_apply]
  have hexit : ∀ x, E.exitPlace (π.symm x) = D.exitPlace x := fun x => by
    rw [← hπ.exit _ (arc _), π.apply_symm_apply]
  have hglue : IsCabledGluing (fun x => (π.symm x, 0)) (fun x => (π'.symm x, 0)) f
      (fun y => π.symm (f (π' y))) :=
    ⟨fun a b hab => π.symm.injective (Prod.mk.inj hab).1,
      fun a b hab => π'.symm.injective (Prod.mk.inj hab).1, fun a => by simp, fun _ => rfl,
      fun s k hk => ⟨π' k, π.symm.injective hk, by simp⟩⟩
  refine ⟨hE.top.symm.trans h.top, hE.bottom.symm.trans h.bottom, hE'.top.symm.trans h.top',
    hE'.bottom.symm.trans h.bottom', arc, arc', fun y => π.symm (f (π' y)), fun y => ?_,
    fun y => ?_, ?_⟩
  · rw [hentry, hf, hπ'.entry y (arc' y)]
  · rw [hexit, hx, hπ'.exit y (arc' y)]
  · have hturn : pushExponent (fun x => (π.symm x, 0)) D.halfTurns = E.halfTurns := by
      funext y
      have e : ∀ x, D.halfTurns x = E.halfTurns (π.symm x) := fun x => by
        simp only [halfTurns, hentry, hexit]
      simp only [pushExponent, e]
      rw [Finset.sum_eq_single (π y)]
      · rw [π.symm_apply_apply]
      · intro x hx hne
        exact absurd (π.symm_apply_eq.mp (Finset.mem_filter.mp hx).2) hne
      · exact fun hy => (hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)).elim
    rw [e', hv, hglue.glue_fibreTwist_mul_pull hχ, hturn, e]

end QTangleDecomposition

end FiniteTypeFoundations

end
