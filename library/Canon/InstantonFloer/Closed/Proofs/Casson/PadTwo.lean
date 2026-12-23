/-
Tuples of a surface beside two more handles.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.LayerTransverse
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.StabiliseCurve
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Stabilisation

/-!
# Two more handles

A tuple of a surface of genus `g` and one of two handles give one of genus `g + 1 + 1`.  Old twist
curves act on the first part, the relation multiplies, and the restrictions of the twice
stabilised words are those of the old words beside the standard tuples.

## Main definitions

* `FarTopology.InstantonClosed.Casson.padTwo`: the tuple of genus `g + 1 + 1`.

## Main statements

* `FarTopology.InstantonClosed.Casson.relatorValue_padTwo`
* `FarTopology.InstantonClosed.Casson.layerWord_stabilise_padTwo`
* `FarTopology.InstantonClosed.Casson.restriction_stabiliseLeft_snoc`
-/

noncomputable section

open Canon Canon.CassonHeegaard SU2Rep
open scoped commutatorElement

namespace FarTopology.InstantonClosed.Casson

variable {g N : ℕ}

/-- The tuple `x` beside the two handles `b`, put last. -/
def padTwo (x : SUTwoTuple (Fin g × Fin 2)) (b : SUTwoTuple (Fin 2 × Fin 2)) :
    SUTwoTuple (Fin (g + 1 + 1) × Fin 2) :=
  addHandle (addHandle x fun s => b (0, s)) fun s => b (1, s)

/-- An old entry. -/
@[simp]
theorem padTwo_castSucc (x : SUTwoTuple (Fin g × Fin 2)) (b : SUTwoTuple (Fin 2 × Fin 2))
    (i : Fin g) (s : Fin 2) : padTwo x b (i.castSucc.castSucc, s) = x (i, s) := by
  simp [padTwo, addHandle_castSucc]

/-- The first new handle. -/
@[simp]
theorem padTwo_castSucc_last (x : SUTwoTuple (Fin g × Fin 2)) (b : SUTwoTuple (Fin 2 × Fin 2))
    (s : Fin 2) : padTwo x b ((Fin.last g).castSucc, s) = b (0, s) := by
  simp [padTwo, addHandle_castSucc, addHandle_last]

/-- The second new handle. -/
@[simp]
theorem padTwo_last (x : SUTwoTuple (Fin g × Fin 2)) (b : SUTwoTuple (Fin 2 × Fin 2))
    (s : Fin 2) : padTwo x b (Fin.last (g + 1), s) = b (1, s) := by
  simp [padTwo, addHandle_last]

/-- Old curves act on the old part alone. -/
theorem layerWord_stabilise_padTwo (T : Fin N → TwistCurve g) (s : Fin N → ℝ)
    (x : SUTwoTuple (Fin g × Fin 2)) (b : SUTwoTuple (Fin 2 × Fin 2)) :
    layerWord (fun i => (T i).stabilise.stabilise) s (padTwo x b) =
      padTwo (layerWord T s x) b := by
  obtain ⟨ha, hb⟩ := layerWord_stabilise (fun i => (T i).stabilise) s (padTwo x b)
  obtain ⟨hc, hd⟩ := layerWord_stabilise T s
    fun j : Fin (g + 1) × Fin 2 => padTwo x b (j.1.castSucc, j.2)
  funext ⟨i, l⟩
  induction i using Fin.lastCases with
  | last => rw [hb, padTwo_last, padTwo_last]
  | cast i =>
    rw [ha (i, l)]
    induction i using Fin.lastCases with
    | last => rw [hd, padTwo_castSucc_last, padTwo_castSucc_last]
    | cast i =>
      rw [hc (i, l), padTwo_castSucc]
      simp

/-- The relation multiplies. -/
theorem relatorValue_padTwo (x : SUTwoTuple (Fin g × Fin 2)) (b : SUTwoTuple (Fin 2 × Fin 2)) :
    relatorValue (padTwo x b) = relatorValue x * relatorValue b := by
  have h : relatorValue b = ⁅b (0, 0), b (0, 1)⁆ * ⁅b (1, 0), b (1, 1)⁆ := by
    rw [← relator_eq_relatorValue]
    simp [WittenVolume.relator, WittenVolume.handle, List.ofFn_succ,
      commutatorElement_def, mul_assoc]
  rw [padTwo, relatorValue_addHandle, relatorValue_addHandle, h, mul_assoc]

/-- A word in the old generators does not see the new ones. -/
theorem lift_snoc_map_castSucc (a : SUTwoTuple (Fin g)) (p : SUTwoGroup)
    (w : FreeGroup (Fin g)) :
    FreeGroup.lift (Fin.snoc (α := fun _ => SUTwoGroup) a p) (FreeGroup.map Fin.castSucc w) =
      FreeGroup.lift a w :=
  DFunLike.congr_fun (FreeGroup.ext_hom
    ((FreeGroup.lift (Fin.snoc (α := fun _ => SUTwoGroup) a p)).comp
      (FreeGroup.map Fin.castSucc)) (FreeGroup.lift a) fun i => by simp) w

/-- The words of a twice stabilised first handlebody. -/
theorem restriction_stabiliseLeft_snoc (w : Fin g × Fin 2 → FreeGroup (Fin g))
    (a : SUTwoTuple (Fin g)) (p q : SUTwoGroup) :
    restriction (stabiliseLeft (stabiliseLeft w))
        (Fin.snoc (α := fun _ => SUTwoGroup) (Fin.snoc (α := fun _ => SUTwoGroup) a p) q) =
      padTwo (restriction w a) fun j => ![![p, 1], ![q, 1]] j.1 j.2 := by
  funext ⟨i, l⟩
  induction i using Fin.lastCases with
  | last => fin_cases l <;> simp [restriction, stabiliseLeft]
  | cast i =>
    induction i using Fin.lastCases with
    | last => fin_cases l <;> simp [restriction, stabiliseLeft]
    | cast i =>
      simp [restriction, stabiliseLeft, lift_snoc_map_castSucc]

/-- The words of a twice stabilised second handlebody. -/
theorem restriction_stabiliseRight_snoc (w : Fin g × Fin 2 → FreeGroup (Fin g))
    (a : SUTwoTuple (Fin g)) (p q : SUTwoGroup) :
    restriction (stabiliseRight (stabiliseRight w))
        (Fin.snoc (α := fun _ => SUTwoGroup) (Fin.snoc (α := fun _ => SUTwoGroup) a p) q) =
      padTwo (restriction w a) fun j => ![![1, p], ![1, q]] j.1 j.2 := by
  funext ⟨i, l⟩
  induction i using Fin.lastCases with
  | last => fin_cases l <;> simp [restriction, stabiliseRight]
  | cast i =>
    induction i using Fin.lastCases with
    | last => fin_cases l <;> simp [restriction, stabiliseRight]
    | cast i =>
      simp [restriction, stabiliseRight, lift_snoc_map_castSucc]

end FarTopology.InstantonClosed.Casson

end
