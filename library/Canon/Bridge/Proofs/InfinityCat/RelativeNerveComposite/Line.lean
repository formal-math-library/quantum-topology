import Canon.Bridge.Proofs.InfinityCat.RelativeNerveComposite.Base
import Canon.InfinityCat.RelativeTensor
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Tensor.BarDirection
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.EquivalenceReindex

/-!
# The directions of a relative nerve

The relative nerve of a diagram on `(Δ^op)^n` restricted to the `k`-th axis is the pullback of the
relative nerve along the inclusion of that axis, and the restriction of an `E_n`-monoidal
quasicategory to an axis is a monoidal quasicategory.

## Main results

* `InfinityCat.isPullback_lineNerve`
* `Canon.EnMonoidalQuasicategory.lineMonoidal`
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits
open HigherCat.Bridge (diagramBase downFunctor)
open Canon (MultiSimplex)

namespace InfinityCat

variable {n : ℕ} (F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}) (k : Fin n)

/-- The relative nerve of a diagram restricted to an axis maps to that of the diagram. -/
def lineNerve : Canon.relativeNerve ((MultiSimplex.lineThrough k).op ⋙ F) ⟶
    Canon.relativeNerve F where
  app _ := ↾fun s =>
    { base := s.base ⋙ (MultiSimplex.lineThrough k).op
      fibre := s.fibre
      compat := s.compat }
  naturality _ _ _ := rfl

/-- The relative nerve of a diagram restricted to an axis is the pullback of the relative nerve
along the inclusion of the axis. -/
theorem isPullback_lineNerve :
    IsPullback (lineNerve F k) (diagramBase ((MultiSimplex.lineThrough k).op ⋙ F)) (diagramBase F)
      (NDelta.incl.{u} k) := by
  refine IsPullback.of_forall_isPullback_app fun m =>
    (Types.isPullback_iff _ _ _ _).2 ⟨rfl, fun s t h => ?_, fun s c h => ?_⟩
  · obtain ⟨b, f, hf⟩ := s
    obtain ⟨b', f', hf'⟩ := t
    obtain ⟨h₁, h₂⟩ := h
    obtain rfl : b = b' := congrArg (fun y : ComposableArrows (DeltaN.{u} 1)ᵒᵖ m.unop.len =>
      y ⋙ (downFunctor.{u} 1).op) h₂
    obtain rfl : f = f' := eq_of_heq (Canon.RelativeNerve.Simplex.mk.inj h₁).2
    rfl
  · obtain ⟨b, f, hf⟩ := s
    obtain rfl : b = ((show ComposableArrows (DeltaN.{u} 1)ᵒᵖ m.unop.len from c) ⋙
        (downFunctor.{u} 1).op) ⋙ (MultiSimplex.lineThrough k).op :=
      congrArg (fun y : ComposableArrows (DeltaN.{u} n)ᵒᵖ m.unop.len =>
        y ⋙ (downFunctor.{u} n).op) h
    exact ⟨⟨(show ComposableArrows (DeltaN.{u} 1)ᵒᵖ m.unop.len from c) ⋙ (downFunctor.{u} 1).op,
      f, hf⟩, rfl, rfl⟩

end InfinityCat

namespace Canon

open MultiSimplex

namespace MultiSimplex

variable {n : ℕ} (k : Fin n) (m : MultiSimplex 1)

theorem lineThrough_obj_len (j : Fin n) :
    ((lineThrough k).obj m j).len = if j = k then (m 0).len else 1 := by
  rw [lineThrough_obj]
  by_cases h : j = k <;> simp [h]

/-- The cells of an object on a line are those of the object. -/
def lineCells : Cell ((lineThrough k).obj m) ≃ Cell m where
  toFun c i := ⟨c k, by
    obtain rfl := Subsingleton.elim i 0
    exact (c k).2.trans_eq ((lineThrough_obj_len k m k).trans (if_pos rfl))⟩
  invFun c j := ⟨if j = k then c 0 else 0, by
    refine lt_of_lt_of_eq ?_ (lineThrough_obj_len k m j).symm
    by_cases h : j = k
    · simp [h]
    · simp [h]⟩
  left_inv c := funext fun j => Fin.ext <| by
    by_cases h : j = k
    · subst h; simp
    · have := (c j).2
      have e := lineThrough_obj_len k m j
      simp [h] at e ⊢
      omega
  right_inv c := funext fun i => Fin.ext <| by
    obtain rfl := Subsingleton.elim i 0
    simp

/-- A cell of a line is the line of a cell. -/
theorem lineThrough_map_cellMap (c : Cell m) :
    (lineThrough k).map (cellMap c) =
      eqToHom ((lineThrough_obj k _).trans (by simp)) ≫ cellMap ((lineCells k m).symm c) :=
  funext fun j => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun y => Fin.ext (by
    show _ = ((cellMap ((lineCells k m).symm c) j).toOrderHom ((eqToHom _ : _ ⟶ one n) j
      |>.toOrderHom y) : ℕ)
    rw [lineThrough_map_apply, cellMap_apply, eqToHom_apply_val]
    by_cases h : j = k
    · subst h; rw [dif_pos rfl, cellMap_apply]; simp [lineCells]
    · simp [lineCells, h])))

end MultiSimplex

/-- An axis of an `E_n`-monoidal quasicategory is a monoidal quasicategory. -/
def EnMonoidalQuasicategory.lineMonoidal {n : ℕ} (C : EnMonoidalQuasicategory.{u} n) (k : Fin n) :
    EnMonoidalQuasicategory.{u} 1 where
  diagram := (lineThrough k).op ⋙ C.diagram
  isQuasicategory _ := C.isQuasicategory _
  segal m := by
    have h := SSet.IsCategoricalEquivalence_o.lift_reindex (C.segal ((lineThrough k).obj m))
      (lineCells k m).symm fun _ => eqToIso (C.line_one_eq k).symm
    refine Eq.mpr (congrArg SSet.IsCategoricalEquivalence_o (congrArg Pi.lift
      (funext fun c => ?_))) h
    show C.diagram.map ((lineThrough k).map (cellMap c)).op = _
    rw [lineThrough_map_cellMap, op_comp, C.diagram.map_comp, eqToHom_op, eqToHom_map]
    rfl

end Canon
