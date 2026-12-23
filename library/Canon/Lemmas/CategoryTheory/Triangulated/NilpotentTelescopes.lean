import Canon.Lemmas.CategoryTheory.Triangulated.CompactThick
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Nilpotent sequences and their telescopes

The telescope of a sequence is one minus the shift of its coproduct.  It becomes an isomorphism
under an additive functor that keeps the coproduct and kills all long enough steps; if it is one
itself, finitely many steps kill a compact object at the start.

## Main results

* `CategoryTheory.Triangulated.CompactThick.exists_stepTo_eq_zero`
* `CategoryTheory.Triangulated.CompactThick.isIso_map_telescopeMap`
-/

universe w v u v' u'

open CategoryTheory Limits

namespace CategoryTheory.Triangulated.CompactThick

variable {C : Type u} [Category.{v} C] [Preadditive C] (W : ℕ → C) (s : ∀ n, W n ⟶ W (n + 1))

/-- Steps along the image of a sequence. -/
theorem map_stepTo {D : Type u'} [Category.{v'} D] [Preadditive D] (F : C ⥤ D)
    [F.PreservesZeroMorphisms] (k n : ℕ) :
    F.map (stepTo W s k n) = stepTo (fun n => F.obj (W n)) (fun n => F.map (s n)) k n := by
  rcases lt_or_ge n k with h | h
  · rw [stepTo_of_lt _ _ h, stepTo_of_lt _ _ h, F.map_zero]
  · induction n, h using Nat.le_induction with
    | base => rw [stepTo_self, stepTo_self, F.map_id]
    | succ n h ih => rw [← stepTo_comp W s h, F.map_comp, ih, stepTo_comp _ _ h]

variable [HasCoproducts.{w} C]

/-- A compact object at the start of a sequence is killed by finitely many steps if its inclusion
factors through the telescope. -/
theorem exists_stepTo_eq_zero_of_comp (h : factorsFiniteSums.{w} C (W 0))
    {x : W 0 ⟶ ∐ fun n : ULift.{w} ℕ => W n.down}
    (hx : x ≫ telescopeMap.{w} W s = Sigma.ι (fun n : ULift.{w} ℕ => W n.down) ⟨0⟩) :
    ∃ n, stepTo W s 0 n = 0 := by
  let Y := fun n : ULift.{w} ℕ => W n.down
  have hx' : ∀ n, x ≫ sigmaProj Y ⟨n⟩ = stepTo W s 0 n := fun n => by
    rw [← telescopeMap_telescopeTo.{w} W s n, ← Category.assoc, hx]
    exact Sigma.ι_desc _ _
  obtain ⟨t, ht⟩ := h Y x
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset t
  refine ⟨n.down, (hx' n.down).symm.trans ?_⟩
  rw [← ht, Category.assoc]
  have h₁ : sigmaRestrict Y t ≫ sigmaProj Y n = 0 := by
    rw [sigmaRestrict, Preadditive.sum_comp]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Category.assoc, ι_sigmaProj_of_ne _ fun h : i = n => hn (h ▸ hi), comp_zero]
  exact (congrArg (x ≫ ·) h₁).trans comp_zero

/-- **If the telescope of a sequence vanishes, a compact object at its start is killed** by finitely
many steps. -/
theorem exists_stepTo_eq_zero (h : factorsFiniteSums.{w} C (W 0))
    (ht : IsIso (telescopeMap.{w} W s)) : ∃ n, stepTo W s 0 n = 0 :=
  exists_stepTo_eq_zero_of_comp W s h
    (x := Sigma.ι (fun n : ULift.{w} ℕ => W n.down) ⟨0⟩ ≫ inv (telescopeMap.{w} W s)) (by simp)

/-- The shift of the coproduct of a sequence, repeated. -/
theorem ι_pow_one_sub_telescopeMap (k n : ℕ) :
    Sigma.ι (fun n : ULift.{w} ℕ => W n.down) ⟨k⟩ ≫
        ((1 - End.of (telescopeMap.{w} W s)) ^ n).asHom =
      stepTo W s k (k + n) ≫ Sigma.ι (fun n : ULift.{w} ℕ => W n.down) ⟨k + n⟩ := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.add_zero, stepTo_self, Category.id_comp]
    exact Category.comp_id _
  | succ n ih =>
    rw [pow_succ']
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ih).trans ?_)
    rw [← Nat.add_assoc, ← stepTo_comp W s (Nat.le_add_right k n), Category.assoc, Category.assoc]
    refine congrArg (stepTo W s k (k + n) ≫ ·) ?_
    refine (Preadditive.comp_sub _ _ _).trans ?_
    rw [show Sigma.ι (fun n : ULift.{w} ℕ => W n.down) ⟨k + n⟩ ≫ telescopeMap.{w} W s = _ from
      Sigma.ι_desc _ _]
    refine (congrArg (· - _) (Category.comp_id _)).trans (sub_sub_cancel _ _)

/-- A functor that keeps the coproduct of a sequence inverts its telescope if it kills all long
enough steps. -/
theorem isIso_map_telescopeMap {D : Type u'} [Category.{v'} D] [Preadditive D] (F : C ⥤ D)
    [F.Additive] [PreservesColimit (Discrete.functor fun n : ULift.{w} ℕ => W n.down) F] {n : ℕ}
    (h : ∀ k, F.map (stepTo W s k (k + n)) = 0) : IsIso (F.map (telescopeMap.{w} W s)) := by
  let Y := fun n : ULift.{w} ℕ => W n.down
  let T : End (∐ Y) := End.of (telescopeMap.{w} W s)
  let hY := isColimitOfPreserves F (colimit.isColimit (Discrete.functor Y))
  have h₁ : (F.mapEnd (∐ Y) (1 - T)) ^ n = 0 := by
    rw [← map_pow]
    refine hY.hom_ext fun ⟨⟨k⟩⟩ => ?_
    change F.map (Sigma.ι Y ⟨k⟩) ≫ F.map ((1 - T) ^ n).asHom = F.map (Sigma.ι Y ⟨k⟩) ≫ 0
    rw [← F.map_comp, ι_pow_one_sub_telescopeMap, F.map_comp, h, zero_comp, comp_zero]
  have h₂ : F.mapEnd (∐ Y) (1 - T) = 1 - End.of (F.map (telescopeMap.{w} W s)) :=
    (F.map_sub).trans (congrArg (· - _) (F.map_id _))
  have h₃ := IsNilpotent.isUnit_one_sub ⟨n, h₁⟩
  rw [h₂, sub_sub_cancel] at h₃
  exact (isUnit_iff_isIso _).1 h₃

end CategoryTheory.Triangulated.CompactThick
