import Canon.CobordismProgram.Excision.Proofs.ConstantTarget
import Canon.Lemmas.CobordismProgram.InfiniteLoop.Stages
import Canon.Lemmas.CobordismProgram.SphereGamma.SegalWedge
import Canon.Lemmas.CobordismProgram.SphereGamma.WedgeLoops

/-!
# The Γ-space of an infinite loop space is special

For every spectrum `E` the `Γ`-space `⟨m⟩ ↦ Ω^∞ (E ∧ ⟨m⟩)` has Kan levels and Segal maps that are
weak homotopy equivalences: `E ∧ ⟨m + 1⟩` is the wedge of `E ∧ ⟨1⟩` and `E ∧ ⟨m⟩`, and the infinite
loop space of a wedge is the product.

## Main results

* `CobordismProgram.SphereGamma.isWeakEquivalence_lift_infiniteLoop`: wedges go to products.
* `CobordismProgram.isSegalSpecial_infiniteLoopGamma`: the Γ-space is special.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
open scoped Topology

noncomputable section

namespace CobordismProgram

namespace SphereGamma

open SequentialSpectrum

variable {U V W : SequentialSpectrum.{0}} {i : U ⟶ W} {j : V ⟶ W} {p : W ⟶ U} {q : W ⟶ V}

/-- The infinite loop space of a wedge is the product of those of the summands. -/
theorem IsWedge.isWeakEquivalence_lift_infiniteLoop (h : IsWedge U V W i j p q) :
    HigherCat.IsWeakEquivalence (lift (infiniteLoop.map p) (infiniteLoop.map q)) :=
  h.isWeakEquivalence_lift_colimMap (su := loopStageSucc U) (sv := loopStageSucc V)
    (sw := loopStageSucc W) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (loopSystemMap p) (loopSystemMap q) (fun _ => rfl) (fun _ => rfl)

/-- `E ∧ ⟨m + 1⟩` is the wedge of `E ∧ ⟨1⟩` and `E ∧ ⟨m⟩`. -/
theorem isWedge_smashFiniteSet (E : SequentialSpectrum.{0}) (m : ℕ) :
    IsWedge ((smashFiniteSet E).obj (1 : ℕ)) ((smashFiniteSet E).obj (m : ℕ))
      ((smashFiniteSet E).obj (m + 1 : ℕ)) ((smashFiniteSet E).map (headIncl m))
      ((smashFiniteSet E).map (tailIncl m))
      ((smashFiniteSet E).map (SegalGamma.segalMorphism (m + 1) 0))
      ((smashFiniteSet E).map (tailProj m)) :=
  isWedge_smash E m _ _ _ _ (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    fun _ _ _ => rfl

/-- The infinite loop space of the wedge of no copies is a point. -/
theorem subsingleton_infiniteLoopGamma_zero (E : SequentialSpectrum.{0}) (k : SimplexCategoryᵒᵖ) :
    Subsingleton (((infiniteLoopGamma E).obj (0 : ℕ)).obj k) := by
  have hpt (q : ℕ) : Subsingleton (((smashFiniteSet E).obj (0 : ℕ)).space q) :=
    ⟨Quot.ind fun ⟨x, a⟩ => Quot.ind fun ⟨y, b⟩ => Quot.sound
      ⟨Or.inr (Subsingleton.elim (α := Fin 1) a 0), Or.inr (Subsingleton.elim (α := Fin 1) b 0)⟩⟩
  refine ⟨fun a b => ?_⟩
  have hc := isColimitOfPreserves ((evaluation _ _).obj k)
    (colimit.isColimit (loopSystem ((smashFiniteSet E).obj (0 : ℕ))))
  obtain ⟨q, a, rfl⟩ := Types.jointly_surjective_of_isColimit hc a
  obtain ⟨q', b, rfl⟩ := Types.jointly_surjective_of_isColimit hc b
  refine (Types.FilteredColimit.isColimit_eq_iff _ hc).2
    ⟨max q q', homOfLE (le_max_left q q'), homOfLE (le_max_right q q'), ?_⟩
  refine ((TopCat.of (GenLoop (Fin (max q q')) _ _)).toSSetObjEquiv k).injective ?_
  ext t y
  exact (hpt _).elim _ _

end SphereGamma

open SphereGamma in
/-- **The Γ-space of an infinite loop space is special.** -/
theorem isSegalSpecial_infiniteLoopGamma (E : SequentialSpectrum.{0}) :
    IsSegalSpecial (infiniteLoopGamma E) where
  kan _ := kanComplex_infiniteLoop_obj _
  segal := isWeakEquivalence_pi_lift_segalMorphism _
    ((colimit.ι (loopSystem ((smashFiniteSet E).obj (0 : ℕ))) 0).app _
      (TopCat.toSSetObj₀Equiv.symm GenLoop.const))
    (subsingleton_infiniteLoopGamma_zero E)
    fun m => (isWedge_smashFiniteSet E m).isWeakEquivalence_lift_infiniteLoop

end CobordismProgram
