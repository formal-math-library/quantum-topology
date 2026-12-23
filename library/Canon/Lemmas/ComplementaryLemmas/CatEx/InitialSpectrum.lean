import Canon.Lemmas.FoundationalLemmas.Spectrification.FinalSquare
import Canon.Lemmas.FoundationalLemmas.Spectrification.GridStages
import Canon.Lemmas.InfinityCat.Limits.FinalConeUnique
import Canon.Lemmas.InfinityCat.PointedSquareLift
import Canon.Lemmas.InfinityCat.PointwiseFinal
import Canon.Lemmas.InfinityCat.Stable.RightExactFunctors

/-!
# Initial and terminal spectrum objects on the grid

The spectrum objects of a quasicategory are diagrams on `ℤ × ℤ`.  A spectrum object with terminal
values is terminal.  When the quasicategory has a zero object, the constant diagram at it is an
initial spectrum object, so all the values of an initial spectrum object are zero.

## Main results

* `ComplementaryLemmas.isHomTerminal_evalAt_of_isStronglyInitial`: the values of an initial object.
* `ComplementaryLemmas.isHomTerminal_of_evalAt_stabilization`: objects with terminal values.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open FoundationalLemmas.Spectrification

namespace ComplementaryLemmas

variable {C : SSet.{u}} [Quasicategory C]

/-- The constant diagram at a terminal object is a spectrum object. -/
theorem const_mem_stabilization {t : C _⦋0⦌} (ht : IsHomTerminal C t) :
    diagramVertex (SSet.const (X := nerve (ULift.{u} (ℤ × ℤ))) t) ∈
      (stabilization C).obj (op ⦋0⦌) := by
  refine (vertex_mem_fullSubcomplex_iff_pred _ _).2 ⟨fun i j _ => ?_, fun i => ?_⟩
  · rw [homOfVertex_diagramVertex_eq]
    exact (congrArg (IsHomTerminal C) (SSet.const_app_vertex t _)).mpr ht
  · refine (hasPullbackSquaresBelow_iff (i + 1) _).1 (fun k _ => ?_) i (lt_add_one i)
    rw [homOfVertex_diagramVertex_eq]
    have := isPullbackSquare_snd (C := C) (SSet.const t)
    rwa [SSet.comp_const] at this ⊢

/-- A diagram with initial values is initial. -/
theorem isStronglyInitial_of_evalAt {K : SSet.{u}} {G : ((ihom K).obj C) _⦋0⦌}
    (hG : ∀ k, IsStronglyInitial ((SSet.evalAt C k).app _ G)) : IsStronglyInitial G := by
  let S : SSet.{u} := (∂Δ[0] : SSet.{u})
  have : IsEmpty (S _⦋0⦌) := ⟨fun x => x.2 (fun i => ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩)⟩
  have : IsEmpty ((S ⊗ Δ[1]) _⦋0⦌) :=
    inferInstanceAs (IsEmpty (S _⦋0⦌ × (Δ[1] : SSet.{u}) _⦋0⦌))
  obtain ⟨h⟩ := nonempty_hom_of_isEmpty (X := S ⊗ Δ[1]) ((ihom K).obj C)
  exact (isColimitCocone_iff_isStronglyInitial_of_isEmpty h _).1 (isColimitCocone_of_evalAt
    (hom_ext_of_isEmpty_vertex _ _)
    fun k => (isColimitCocone_iff_isStronglyInitial_of_isEmpty _ _).2 (hG k))

/-- The values of an initial spectrum object are terminal when there is a zero object. -/
theorem isHomTerminal_evalAt_of_isStronglyInitial {z : C _⦋0⦌} (hz : IsZeroVertex C z)
    {E : (stabilization C : SSet.{u}) _⦋0⦌} (hE : IsStronglyInitial E)
    (j : (nerve (ULift.{u} (ℤ × ℤ))) _⦋0⦌) :
    IsHomTerminal C (((stabilization C).ι ≫ SSet.evalAt C j).app _ E) := by
  have : Quasicategory (stabilization C : SSet.{u}) := fullSubcomplex_isQuasicategory _
  let Z : (stabilization C : SSet.{u}) _⦋0⦌ := ⟨_, const_mem_stabilization hz.2⟩
  have hval : ∀ k, (SSet.evalAt C k).app _ Z.1 = z := fun k => by
    rw [evalAt_app_diagramVertex, SSet.const_app_vertex]
  have key {X : SSet.{u}} {P : X _⦋0⦌ → Prop} {x : (SSet.fullSubcomplex X P : SSet.{u}) _⦋0⦌}
      (hx : IsStronglyInitial x.1) : IsStronglyInitial x :=
    isStronglyInitial_of_val (P := {v | P v}) hx
  have hZ : IsStronglyInitial Z := key (isStronglyInitial_of_evalAt fun k =>
    (hval k).symm ▸ isStronglyInitial_of_isHomInitial hz.1)
  obtain ⟨e⟩ := hE.nonempty_edge Z
  obtain ⟨I⟩ := IsInvertibleEdge.nonempty_invStruct (hE.isInvertibleEdge hZ e)
  refine (isStronglyFinal_iff_isHomTerminal _).1 (IsStronglyFinal.of_edge_to ?_
    (isInvertibleEdge_of_invStruct (I.map ((stabilization C).ι ≫ SSet.evalAt C j))))
  exact (congrArg IsStronglyFinal (hval j)).mpr ((isStronglyFinal_iff_isHomTerminal _).2 hz.2)

/-- A spectrum object with terminal values is terminal. -/
theorem isHomTerminal_of_evalAt_stabilization {E : (stabilization C : SSet.{u}) _⦋0⦌}
    (hE : ∀ j, IsHomTerminal C (((stabilization C).ι ≫ SSet.evalAt C j).app _ E)) :
    IsHomTerminal (stabilization C : SSet.{u}) E := by
  have : Quasicategory (stabilization C : SSet.{u}) := fullSubcomplex_isQuasicategory _
  have key {K X : SSet.{u}} {P : ((ihom K).obj X) _⦋0⦌ → Prop}
      {x : (SSet.fullSubcomplex ((ihom K).obj X) P : SSet.{u}) _⦋0⦌}
      (hx : ∀ j, IsStronglyFinal ((homOfVertex x.1).app (op ⦋0⦌) j)) : IsStronglyFinal x :=
    isStronglyFinal_fullSubcomplex_of_app {v | P v} x hx
  refine (isStronglyFinal_iff_isHomTerminal _).1 (key fun j => ?_)
  rw [← evalAt_app_eq_homOfVertex_app]
  exact (isStronglyFinal_iff_isHomTerminal _).2 (hE j)

end ComplementaryLemmas
