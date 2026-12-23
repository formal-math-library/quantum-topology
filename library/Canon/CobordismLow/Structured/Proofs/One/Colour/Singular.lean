import Canon.CobordismLow.Structured.Proofs.One.Colour.Basic
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.GroupTheory.GroupAction.Defs

/-!
# The colours as a simplicial set with an action

The singular simplices of a space form a simplicial set on which the orthogonal group of the
line acts pointwise. When it acts freely on the space, each simplex is uniquely a translate of
the chosen representative of its orbit.

## Main definitions

* `CobordismLow.DimensionOne.singColourSSet P`, `singColourAction P`: the simplicial set and the
  action.
* `CobordismLow.DimensionOne.SingColour.Orbit`, `SingColour.rep`: orbits and representatives.

## Main results

* `CobordismLow.DimensionOne.bijective_smul_rep`: translates of representatives are unique.
-/

open CategoryTheory Simplicial Opposite Canon.Bordism

namespace CobordismLow.DimensionOne

variable (P : Type) [TopologicalSpace P] [MulAction (Matrix.orthogonalGroup (Fin 1) ℝ) P]
    [ContinuousConstSMul (Matrix.orthogonalGroup (Fin 1) ℝ) P]

/-- The singular simplices of a space of colours, as a simplicial set. -/
noncomputable def singColourSSet : SSet.{0} where
  obj q := SingColour P q.unop
  map f := ↾fun u ↦ SingColour.restrict f.unop u
  map_id q := by
    ext u
    refine ContinuousMap.ext fun s ↦ congrArg (u : _ → P) ?_
    rw [show (𝟙 q : q ⟶ q).unop = 𝟙 q.unop from rfl, Canon.TopologicalSimplex.map_id]
    rfl
  map_comp f g := by
    ext u
    refine ContinuousMap.ext fun s ↦ congrArg (u : _ → P) ?_
    rw [show (f ≫ g).unop = g.unop ≫ f.unop from rfl, Canon.TopologicalSimplex.map_comp]
    rfl

/-- The translate of the singular colours by an element of the group. -/
noncomputable def smulColour (g : (Matrix.orthogonalGroup (Fin 1) ℝ)) : singColourSSet P ⟶
    singColourSSet P where
  app q := ↾(fun u ↦ g • u : SingColour P q.unop → SingColour P q.unop)
  naturality q q' f := by
    ext u
    exact ((SingColour.restrict (P := P) f.unop).map_smul g u).symm

/-- The orthogonal group of the line acts on the singular colours. -/
noncomputable def singColourAction : (Matrix.orthogonalGroup (Fin 1) ℝ) →* Aut (singColourSSet P)
    where
  toFun g :=
    { hom := smulColour P g
      inv := smulColour P g⁻¹
      hom_inv_id := by
        ext q u
        exact inv_smul_smul g (show SingColour P q.unop from u)
      inv_hom_id := by
        ext q u
        exact smul_inv_smul g (show SingColour P q.unop from u) }
  map_one' := Iso.ext (by
    ext q u
    exact one_smul (Matrix.orthogonalGroup (Fin 1) ℝ) (show SingColour P q.unop from u))
  map_mul' g h := Iso.ext (by
    ext q u
    exact mul_smul g h (show SingColour P q.unop from u))

/-- The orbits of singular colours in one degree. -/
def SingColour.Orbit (q : SimplexCategory) : Type :=
  Quotient (MulAction.orbitRel (Matrix.orthogonalGroup (Fin 1) ℝ) (SingColour P q))

/-- The chosen representative of an orbit. -/
noncomputable def SingColour.rep {q : SimplexCategory} (j : SingColour.Orbit P q) :
    SingColour P q :=
  Quotient.out j

/-- For a free action each singular colour is uniquely a translate of a representative. -/
theorem bijective_smul_rep (hfree : ∀ (g : (Matrix.orthogonalGroup (Fin 1) ℝ)) (p : P), g • p = p →
    g = 1)
    (q : SimplexCategoryᵒᵖ) :
    Function.Bijective fun z : (Matrix.orthogonalGroup (Fin 1) ℝ) × SingColour.Orbit P q.unop ↦
      (singColourAction P z.1).hom.app q (SingColour.rep P z.2) := by
  refine ⟨fun ⟨g, j⟩ ⟨h, i⟩ e ↦ ?_, fun u ↦ ?_⟩
  · have e' : g • SingColour.rep P j = h • SingColour.rep P i := e
    obtain rfl : j = i := by
      have hij : Quotient.mk (MulAction.orbitRel (Matrix.orthogonalGroup (Fin 1) ℝ) _)
          (SingColour.rep P j) =
          Quotient.mk (MulAction.orbitRel (Matrix.orthogonalGroup (Fin 1) ℝ) _) (SingColour.rep P i)
              :=
        Quotient.sound ⟨g⁻¹ * h, by
          change (g⁻¹ * h) • SingColour.rep P i = _
          rw [mul_smul, ← e', inv_smul_smul]⟩
      exact ((Quotient.out_eq j).symm.trans hij).trans (Quotient.out_eq i)
    have s := Classical.arbitrary (Canon.TopologicalSimplex q.unop.len)
    have es : g • (SingColour.rep P j) s = h • (SingColour.rep P j) s :=
      congrArg (fun c : SingColour P q.unop ↦ c s) e'
    refine Prod.ext (inv_mul_eq_one.1 (hfree (g⁻¹ * h) ((SingColour.rep P j) s) ?_)) rfl
    rw [mul_smul, ← es, inv_smul_smul]
  · change SingColour P q.unop at u
    obtain ⟨g, hg⟩ := Quotient.exact (Quotient.out_eq
      (Quotient.mk (MulAction.orbitRel (Matrix.orthogonalGroup (Fin 1) ℝ) _) u))
    refine ⟨(g⁻¹, Quotient.mk _ u), ?_⟩
    change g⁻¹ • SingColour.rep P (Quotient.mk _ u) = u
    rw [inv_smul_eq_iff]
    exact hg.symm

end CobordismLow.DimensionOne
