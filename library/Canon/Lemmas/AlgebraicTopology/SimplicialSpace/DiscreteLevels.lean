/-
Simplicial sets as simplicial spaces with discrete levels: the Segal condition.
-/
import Canon.Lemmas.AlgebraicTopology.SimplicialSpace.ConstantPaths
import Mathlib.AlgebraicTopology.SimplicialSet.StrictSegal

/-!
# Simplicial sets as simplicial spaces with discrete levels

A simplicial set `Y`, each of its levels with the discrete topology, is a simplicial space in
whose levels every path is constant.  Its homotopy Segal maps are weak homotopy equivalences
exactly when they are bijections, and this says that every simplex of `Y` is determined by its
spine and every path of edges of `Y` is a spine: `Y` is strict Segal.

## Main statements

* `CategoryTheory.SimplicialObject.isSegalSpace_discreteSpace_iff`: the simplicial space of `Y`
  with discrete levels is a Segal space exactly when `Y` is strict Segal.
-/

universe u

open CategoryTheory Opposite Simplicial SimplexCategory unitInterval

namespace CategoryTheory.SimplicialObject

variable (Y : SSet.{u})

/-- The simplicial set `Y`, each level with the discrete topology, as a simplicial space. -/
abbrev discreteSpace : SimplicialObject TopCat.{u} :=
  Y ⋙ TopCat.discrete ⋙ TopCat.toDeltaGenerated ⋙ DeltaGenerated.deltaGeneratedToTop

variable {Y}

/-- Every path in a level of a simplicial space with discrete levels is constant. -/
theorem discreteSpace.eq_of_joined {k : ℕ} (a b : (discreteSpace Y) _⦋k⦌) (h : Joined a b) :
    a = b :=
  TopCat.eq_of_joined_toDeltaGenerated (T := TopCat.discrete.obj (Y _⦋k⦌))
    TopCat.eq_of_joined_discrete a b h

variable (Y)

/-- A strict Segal simplicial set with discrete levels is a Segal space. -/
theorem isSegalSpace_discreteSpace_of_isStrictSegal [Y.IsStrictSegal] :
    (discreteSpace Y).IsSegalSpace := by
  refine isSegalSpace_of_forall_joined_eq _ discreteSpace.eq_of_joined discreteSpace.eq_of_joined
    (fun n s t h => ?_) (fun n e h => ?_)
  · exact (SSet.IsStrictSegal.segal (X := Y) (n + 1)).injective (SSet.Path.ext' h)
  · let p : SSet.Path Y (n + 1) :=
      { vertex := Fin.cases (Y.δ 1 (e 0)) fun i => Y.δ 0 (e i)
        arrow := e
        arrow_src := fun i => by
          induction i using Fin.cases with
          | zero => rfl
          | succ k => exact (h k).symm
        arrow_tgt := fun i => rfl }
    obtain ⟨s, hs⟩ := (SSet.IsStrictSegal.segal (X := Y) (n + 1)).surjective p
    exact ⟨s, fun i => SSet.Path.congr_arrow hs i⟩

/-- If a simplicial set with discrete levels is a Segal space, it is strict Segal: a weak
homotopy equivalence between spaces in which every path is constant is a bijection. -/
theorem isStrictSegal_of_isSegalSpace_discreteSpace (hX : (discreteSpace Y).IsSegalSpace) :
    Y.IsStrictSegal := by
  refine ⟨fun n => ?_⟩
  cases n with
  | zero =>
    have hv : ∀ x : Y _⦋0⦌, (Y.spine 0 x).vertex 0 = x := fun x => by
      rw [SSet.spine_vertex, SimplexCategory.const_eq_id, op_id, Y.map_id]
      rfl
    refine ⟨fun x y h => ?_, fun p => ⟨p.vertex 0, SSet.Path.ext₀ (hv _)⟩⟩
    rw [← hv x, ← hv y, h]
  | succ n =>
    have hw := hX n
    have hT : ∀ a b : TopCat.toDeltaGenerated.obj (TopCat.of
        {e : (Fin (n + 1) → (discreteSpace Y) _⦋1⦌) × (Fin n → C(I, (discreteSpace Y) _⦋0⦌)) //
          ∀ i : Fin n, e.2 i 0 = (discreteSpace Y).δ 0 (e.1 i.castSucc) ∧
            e.2 i 1 = (discreteSpace Y).δ 1 (e.1 i.succ)}), Joined a b → a = b :=
      TopCat.eq_of_joined_toDeltaGenerated fun a b ⟨γ⟩ =>
        Subtype.ext (Prod.ext (funext fun i => discreteSpace.eq_of_joined _ _
          (Joined.map ⟨γ⟩ (f := fun e => e.1.1 i) (by fun_prop))) (funext fun i =>
            ContinuousMap.ext fun t => discreteSpace.eq_of_joined _ _
              (Joined.map ⟨γ⟩ (f := fun e => e.1.2 i t) (by fun_prop))))
    refine ⟨fun s t h => ?_, fun p => ?_⟩
    · have himg :
          (discreteSpace Y).homotopySegalMap n s = (discreteSpace Y).homotopySegalMap n t :=
        Subtype.ext (Prod.ext (funext fun i => SSet.Path.congr_arrow h i) (funext fun i =>
          ContinuousMap.ext fun _ => congrArg ((discreteSpace Y).δ 0)
            (SSet.Path.congr_arrow h i.castSucc)))
      have hq := hw.1.1 (a₁ := ZerothHomotopy.mk s) (a₂ := ZerothHomotopy.mk t)
        (congrArg ZerothHomotopy.mk himg)
      exact TopCat.eq_of_joined_toDeltaGenerated (T := TopCat.of ((discreteSpace Y) _⦋n + 1⦌))
        discreteSpace.eq_of_joined s t (Quotient.exact hq)
    · obtain ⟨c, hc⟩ := hw.1.2 (.mk ⟨(p.arrow, fun i => ContinuousMap.const I
        (Y.δ 0 (p.arrow i.castSucc))), fun i => ⟨rfl, by
          show Y.δ 0 (p.arrow i.castSucc) = Y.δ 1 (p.arrow i.succ)
          rw [p.arrow_tgt, p.arrow_src, Fin.succ_castSucc]⟩⟩)
      induction c with | mk s => ?_
      have hs := hT _ _ (Quotient.exact hc)
      exact ⟨s, SSet.Path.ext' fun i => congrFun (congrArg (fun w => w.1.1) hs) i⟩

/-- **The Segal condition for discrete levels.**  The simplicial space of a simplicial set `Y`
with discrete levels is a Segal space exactly when `Y` is strict Segal. -/
theorem isSegalSpace_discreteSpace_iff : (discreteSpace Y).IsSegalSpace ↔ Y.IsStrictSegal :=
  ⟨isStrictSegal_of_isSegalSpace_discreteSpace Y,
    fun _ => isSegalSpace_discreteSpace_of_isStrictSegal Y⟩

end CategoryTheory.SimplicialObject
