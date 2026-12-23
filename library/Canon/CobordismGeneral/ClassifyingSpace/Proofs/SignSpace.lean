import Canon.CobordismGeneral.ClassifyingSpace.Proofs.SignGroupoid
import Canon.Lemmas.HigherCat.GammaNerve
import Canon.Lemmas.HigherCat.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

/-!
# The sign Picard groupoid as a `Γ`-space

The nerves of the sign groupoids form a special `Γ`-object of Kan complexes in which every
component has an inverse.

## Main definitions

* `CobordismGeneral.signGamma`: the nerves of the sign groupoids.

## Main results

* `CobordismGeneral.kanComplex_signNerveGamma_obj`: its values are Kan complexes.
* `CobordismGeneral.isWeakEquivalence_segal_signNerveGamma`: its Segal maps are weak equivalences.
* `CobordismGeneral.exists_inverse_signNerveGamma`: its components at `⟨1⟩` have inverses.
-/

open CategoryTheory Simplicial Opposite HigherCat Limits

namespace CobordismGeneral

/-- The `Γ`-space of the sign Picard groupoid. -/
def signNerveGamma : SegalGamma ⥤ SSet.{0} := signGammaCat ⋙ nerveFunctor

/-- Its values are Kan complexes. -/
theorem kanComplex_signNerveGamma_obj (m : ℕ) : SSet.KanComplex (signNerveGamma.obj m) :=
  kanComplex_nerve_of_groupoid (SignWord m)

/-- Its Segal maps are weak equivalences. -/
theorem isWeakEquivalence_segal_signNerveGamma (m : ℕ) :
    IsWeakEquivalence
      (Pi.lift fun β : Fin m => signNerveGamma.map (SegalGamma.segalMorphism m β)) :=
  isWeakEquivalence_pi_lift_nerveMap (H := fun _ : Fin m => SignWord 1)
    (fun β => SignWord.push (SegalGamma.segalMorphism m β).hom.toFun)
    (SignWord.isEquivalence_segal m)

/-- A word as a vertex of the `Γ`-space. -/
def signVertex {m : ℕ} (w : SignWord m) : (signNerveGamma.obj m) _⦋0⦌ := ComposableArrows.mk₀ w

/-- Words with the same parities lie in one component. -/
theorem π₀_mk_signVertex_eq {m : ℕ} {w w' : SignWord m}
    (h : parityVec w.letters = parityVec w'.letters) :
    (SSet.π₀.mk (signVertex w) : SSet.π₀ (signNerveGamma.obj m)) = SSet.π₀.mk (signVertex w') :=
  SSet.π₀.sound (nerve.edgeMk (⟨0, h⟩ : w ⟶ w'))

/-- Every component at `⟨1⟩` has an inverse: some vertex at `⟨2⟩` has it as first projection and
is sent by the fold map to the component of the unit. -/
theorem exists_inverse_signNerveGamma (x : (signNerveGamma.obj (1 : ℕ)) _⦋0⦌) :
    ∃ z : (signNerveGamma.obj (2 : ℕ)) _⦋0⦌,
      (SSet.π₀.mk ((signNerveGamma.map (SegalGamma.segalMorphism 2 0)).app (op ⦋0⦌) z) :
          SSet.π₀ (signNerveGamma.obj (1 : ℕ))) = SSet.π₀.mk x ∧
        ∀ e : (signNerveGamma.obj (0 : ℕ)) _⦋0⦌,
          (SSet.π₀.mk ((signNerveGamma.map SegalGamma.fold).app (op ⦋0⦌) z) :
              SSet.π₀ (signNerveGamma.obj (1 : ℕ))) =
            SSet.π₀.mk ((signNerveGamma.map SegalGamma.fromZero).app (op ⦋0⦌) e) := by
  obtain ⟨u, rfl⟩ : ∃ u : SignWord 1, signVertex u = x :=
    ⟨x.obj 0, ComposableArrows.ext₀ rfl⟩
  have hu : ∀ c : Fin 2,
      parityVec (u.letters.flatMap fun _ => ([0, 1] : List (Fin 2))) c =
        parityVec u.letters 0 := by
    intro c
    obtain ⟨v⟩ := u
    induction v with
    | nil => rfl
    | cons a v ih =>
      obtain rfl := Fin.fin_one_eq_zero a
      fin_cases c <;> simp [parityVec_cons] at ih ⊢ <;> exact ih
  refine ⟨signVertex ⟨u.letters.flatMap fun _ => [0, 1]⟩, ?_, fun e => ?_⟩
  · refine (congrArg SSet.π₀.mk (nerveMap_app_mk₀ _ _)).trans (π₀_mk_signVertex_eq ?_)
    funext d
    obtain rfl := Fin.fin_one_eq_zero d
    exact (SignWord.parityVec_segalMorphism 2 0 _).trans (hu 0)
  · obtain ⟨w, rfl⟩ : ∃ w : SignWord 0, signVertex w = e :=
      ⟨e.obj 0, ComposableArrows.ext₀ rfl⟩
    refine (congrArg SSet.π₀.mk (nerveMap_app_mk₀ _ _)).trans
      (Eq.trans ?_ (congrArg SSet.π₀.mk (nerveMap_app_mk₀ _ _)).symm)
    refine π₀_mk_signVertex_eq ((SignWord.parityVec_recolour _ _).trans
      (Eq.trans ?_ (SignWord.parityVec_recolour _ _).symm))
    funext d
    obtain rfl := Fin.fin_one_eq_zero d
    simp [gammaPush, SegalGamma.fold, hu, CharTwo.two_eq_zero]

end CobordismGeneral
