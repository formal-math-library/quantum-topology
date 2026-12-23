import Canon.CobordismProgram.InfiniteLoop
import Canon.Lemmas.CobordismProgram.SphereGamma.Interleaving
import Canon.Lemmas.InfinityCat.SingularKan
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.Types.Filtered

/-!
# The stages of an infinite loop space

Every infinite loop space, and every level of the Γ-space of a spectrum, is a Kan complex as a
colimit of a sequence of Kan complexes, and a simplex of an infinite loop space has a
representative at a finite stage, two representatives agreeing at a later one.

## Main results

* `CobordismProgram.SphereGamma.kanComplex_infiniteLoop_obj`: `Ω^∞ E` is a Kan complex.
* `CobordismProgram.exists_eq_ι_infiniteLoop`, `CobordismProgram.ι_infiniteLoop_eq_iff`:
  representatives.
-/

open CategoryTheory Limits Simplicial Opposite HigherCat

namespace CobordismProgram

namespace SphereGamma

/-- A transition of the system of loop spaces is a suspension. -/
theorem loopSystem_map_succ (E : SequentialSpectrum.{0}) (q : ℕ) :
    (loopSystem E).map (homOfLE q.le_succ) = TopCat.toSSet.map (loopStageSucc E q) :=
  Functor.ofSequence_map_homOfLE_succ (fun q => TopCat.toSSet.map (loopStageSucc E q)) q

/-- The loops of a spectrum are Kan complexes. -/
instance kanComplex_loopSystem (E : SequentialSpectrum.{0}) (q : ℕ) :
    SSet.KanComplex ((loopSystem E).obj q) :=
  TopCat.kanComplex_toSSet_obj _

/-- The infinite loop space is a Kan complex. -/
instance kanComplex_infiniteLoop_obj (E : SequentialSpectrum.{0}) :
    SSet.KanComplex (infiniteLoop.obj E) :=
  kanComplex_pt (colimit.isColimit (loopSystem E))

/-- The infinite loop Gamma-space is a Kan complex in each degree. -/
instance kanComplex_infiniteLoopGamma_obj (E : SequentialSpectrum.{0}) (m : SegalGamma) :
    SSet.KanComplex ((infiniteLoopGamma E).obj m) :=
  kanComplex_infiniteLoop_obj _

end SphereGamma

variable {E E' : SequentialSpectrum.{0}}

/-- Every simplex of an infinite loop space comes from a stage. -/
theorem exists_eq_ι_infiniteLoop {l : SimplexCategoryᵒᵖ} (z : (infiniteLoop.obj E).obj l) :
    ∃ (q : ℕ) (x : ((loopSystem E).obj q).obj l), (colimit.ι (loopSystem E) q).app l x = z :=
  Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves ((evaluation _ _).obj l) (colimit.isColimit (loopSystem E))) z

/-- Two representatives agree exactly when they agree at a later stage. -/
theorem ι_infiniteLoop_eq_iff {l : SimplexCategoryᵒᵖ} {q q' : ℕ}
    {x : ((loopSystem E).obj q).obj l} {y : ((loopSystem E).obj q').obj l} :
    (colimit.ι (loopSystem E) q).app l x = (colimit.ι (loopSystem E) q').app l y ↔
      ∃ (r : ℕ) (h : q ≤ r) (h' : q' ≤ r),
        ((loopSystem E).map (homOfLE h)).app l x = ((loopSystem E).map (homOfLE h')).app l y := by
  refine (Types.FilteredColimit.isColimit_eq_iff _
    (isColimitOfPreserves ((evaluation _ _).obj l) (colimit.isColimit (loopSystem E)))).trans ?_
  exact ⟨fun ⟨r, a, b, h⟩ => ⟨r, leOfHom a, leOfHom b, h⟩,
    fun ⟨r, h, h', e⟩ => ⟨r, homOfLE h, homOfLE h', e⟩⟩

/-- A map of infinite loop spaces on representatives. -/
theorem infiniteLoop_map_ι (f : E ⟶ E') {l : SimplexCategoryᵒᵖ} {q : ℕ}
    (x : ((loopSystem E).obj q).obj l) :
    (infiniteLoop.map f).app l ((colimit.ι (loopSystem E) q).app l x) =
      (colimit.ι (loopSystem E') q).app l (((loopSystemMap f).app q).app l x) :=
  ConcreteCategory.congr_hom (congrArg (fun g : (loopSystem E).obj q ⟶ infiniteLoop.obj E' =>
    g.app l) (ι_colimMap (loopSystemMap f) q)) x

end CobordismProgram
