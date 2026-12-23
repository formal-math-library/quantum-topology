import Canon.Lemmas.ComplementaryLemmas.Operad.AlgebraFamily
import Canon.Lemmas.ComplementaryLemmas.Operad.SmashUnit
import Canon.Lemmas.ComplementaryLemmas.Operad.TrivialFibration
import Canon.Lemmas.InfinityCat.TrivialFibrationSpan

/-!
# The symmetric monoidal infinity-category of associative algebras

For a symmetric monoidal infinity-category `r : C ⟶ N(Fin∗)`, the associative algebras over an
object `⟨n⟩` of `N(Fin∗)` are functors `N(Assoc^⊗) ⟶ C` over the smash product with `⟨n⟩`.

## Main results

* `ComplementaryLemmas.FoldAlgebras.homOfVertex_comp_eq_assProj`: those over `⟨1⟩` lie over `N(Fin∗)`.
* `ComplementaryLemmas.FoldAlgebras.trivialFibrations_proj`: the algebras in a trivial fibration form a
  trivial fibration.
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory MonoidalClosed CartesianMonoidalCategory
  Opposite

namespace ComplementaryLemmas.FoldAlgebras

variable {C : SSet.{u}} (r : C ⟶ finPointedNerve.{u})

/-- The associative algebras over an object of `N(Fin∗)`, without the condition on inert edges. -/
noncomputable abbrev algebraFamily : SSet.{u} :=
  relativeAlgebraFamily (assProj ▷ finPointedNerve.{u} ≫ Preoperad.finPointedSmash) r

/-- The associative algebras over an object of `N(Fin∗)`. -/
noncomputable abbrev algebraOperad : (algebraFamily r).Subcomplex :=
  relativeAlgebraOperad (assProj ▷ finPointedNerve.{u} ≫ Preoperad.finPointedSmash) r assProj (𝟙 _)

/-- The functor of an associative algebra over `⟨1⟩` lies over `N(Fin∗)`. -/
theorem homOfVertex_comp_eq_assProj {v : (algebraFamily r) _⦋0⦌}
    (h : (pullback.snd _ _ : algebraFamily r ⟶ _).app _ v = finStarVertex 1) :
    homOfVertex ((pullback.fst _ _ : algebraFamily r ⟶ _).app _ v) ≫ r = assProj := by
  refine (homOfVertex_relativeAlgebraFamily _ _ _).trans ?_
  refine (congrArg (fun x => lift (𝟙 assNerve.{u}) (SSet.const x) ≫ assProj ▷ finPointedNerve.{u} ≫
    Preoperad.finPointedSmash) h).trans ?_
  rw [lift_whiskerRight_assoc, Category.id_comp]
  refine Eq.trans ?_ ((congrArg (assProj.{u} ≫ ·) lift_const_comp_finPointedSmash).trans
    (Category.comp_id _))
  rw [comp_lift_assoc, comp_const, Category.comp_id]

variable {r} (hr : trivialFibrations r)
include hr

/-- In a trivial fibration every functor over the smash product with an object is an algebra. -/
theorem algebraOperad_eq_top : algebraOperad r = ⊤ :=
  top_le_iff.1 (le_sSup fun v _ e he => by
    refine ⟨?_, by rw [Category.comp_id]; exact isCocartesianEdge_of_trivialFibrations hr _⟩
    exact (congrArg (fun x : finPointedNerve.{u} _⦋1⦌ => FinPointed.inert x.down.hom)
      (congrArg (fun φ => φ.app (op ⦋1⦌) e) (homOfVertex_relativeAlgebraFamily
        (assProj ▷ finPointedNerve.{u} ≫ Preoperad.finPointedSmash) r v))).mpr
          (inert_finPointedSmash he.1 (inert_const _ e)))

/-- The algebras in a trivial fibration form a trivial fibration. -/
theorem trivialFibrations_proj : trivialFibrations (relativeAlgebraOperad.proj
    (assProj ▷ finPointedNerve.{u} ≫ Preoperad.finPointedSmash) r assProj (𝟙 _)) := by
  have : IsIso (algebraOperad r).ι := by
    rw [algebraOperad_eq_top hr]
    infer_instance
  exact trivialFibrations_comp (MorphismProperty.rlp_of_isIso _ _)
    (trivialFibrations_of_isPullback (IsPullback.of_hasPullback _ _)
      (trivialFibrations_ihom_map hr _))

end ComplementaryLemmas.FoldAlgebras
