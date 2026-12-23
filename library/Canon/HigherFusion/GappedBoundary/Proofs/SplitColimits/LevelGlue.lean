/-
A right module over a monad at two levels, among the words of the adjunction.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.BarResolution.TwoModules

/-!
# The square of the right adjoint

A cell of the right module over the monad of an adjunction together with a level `0` or `1` at
each vertex is a cell of the adjunction: vertices at `2` of level `0` go to the target of the left
adjoint and all others to its source. At level `0` this is the left adjoint as a right module; if
exactly the vertices at `2` have level `1`, it is the free right module; a change of level at `2`
is the right adjoint.

## Main definitions

* `HigherFusion.SplitColimits.levelsToAdjunction`: the map of shapes.
-/

noncomputable section

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open SSet.stdSimplex (objEquiv)
open HigherFusion.BarResolution Canon Canon.MultiSimplicialSpace

namespace HigherFusion

namespace MonadModulesCell

variable {a b : ℕ} (w : MonadModulesCell a b) (h₀ : ∀ i, w.obj i ≠ 0)
  (h : Fin (a + 1) →o Fin 2)

/-- The objects: vertices at `2` of level `0` stay, the others go to `1`. -/
def levelObj (i : Fin (a + 1)) : Fin 3 :=
  if w.obj i = 2 ∧ h i = 0 then 2 else 1

theorem levelObj_eq_two {i : Fin (a + 1)} : w.levelObj h i = 2 ↔ w.obj i = 2 ∧ h i = 0 := by
  rw [levelObj]
  split_ifs with e <;> simp [e]

theorem levelObj_ne_one {i : Fin (a + 1)} : w.levelObj h i ≠ 1 ↔ w.obj i = 2 ∧ h i = 0 := by
  rw [levelObj]
  split_ifs with e <;> simp [e]

/-- The lengths: a segment leaving a vertex at `2` is the right adjoint or an identity. -/
def levelLen (r : Fin (b + 1)) (i j : Fin (a + 1)) (hij : i ≤ j) : ℕ :=
  if w.obj i = 2 then (if h i = 0 then 1 else 0) else w.len r i j hij

theorem levelLen_of_two {r : Fin (b + 1)} {i j : Fin (a + 1)} {hij : i ≤ j} (e : w.obj i = 2) :
    w.levelLen h r i j hij = if h i = 0 then 1 else 0 :=
  if_pos e

theorem levelLen_of_ne {r : Fin (b + 1)} {i j : Fin (a + 1)} {hij : i ≤ j} (e : w.obj i ≠ 2) :
    w.levelLen h r i j hij = w.len r i j hij :=
  if_neg e

theorem obj_eq_two_of_le {i j : Fin (a + 1)} (hij : i ≤ j) (e : w.obj i = 2) : w.obj j = 2 :=
  le_antisymm (Fin.le_last _) (e.symm.le.trans (w.obj_monotone hij))

theorem len_of_obj_eq_two {r : Fin (b + 1)} {i j : Fin (a + 1)} {hij : i ≤ j}
    (e : w.obj i = 2) : w.len r i j hij = 0 :=
  w.len_idle r i j hij (by rw [e]; decide) (e.trans (w.obj_eq_two_of_le hij e).symm)

/-- The maps: unchanged, or the only one. -/
def levelMap (r s : Fin (b + 1)) (hrs : r ≤ s) (i j : Fin (a + 1)) (hij : i ≤ j) :
    Fin (w.levelLen h r i j hij) →o Fin (w.levelLen h s i j hij) :=
  if e : w.obj i = 2 then
    ⟨Fin.cast ((w.levelLen_of_two h e).trans (w.levelLen_of_two h e).symm), fun _ _ he => he⟩
  else ⟨fun x => Fin.cast (w.levelLen_of_ne h e).symm
      (w.map r s hrs i j hij (Fin.cast (w.levelLen_of_ne h e) x)),
    fun _ _ he => (w.map r s hrs i j hij).monotone he⟩

theorem levelMap_val_two {r s : Fin (b + 1)} {hrs : r ≤ s} {i j : Fin (a + 1)} {hij : i ≤ j}
    (e : w.obj i = 2) (x : Fin (w.levelLen h r i j hij)) :
    (w.levelMap h r s hrs i j hij x : ℕ) = x := by
  simp only [levelMap, e, dite_true]
  rfl

theorem levelMap_val_ne {r s : Fin (b + 1)} {hrs : r ≤ s} {i j : Fin (a + 1)} {hij : i ≤ j}
    (e : w.obj i ≠ 2) (x : Fin (w.levelLen h r i j hij)) :
    (w.levelMap h r s hrs i j hij x : ℕ) =
      w.map r s hrs i j hij (Fin.cast (w.levelLen_of_ne h e) x) := by
  simp only [levelMap, e, dite_false]
  rfl

include h₀ in
theorem obj_eq_one_of_ne_two {i : Fin (a + 1)} (e : w.obj i ≠ 2) : w.obj i = 1 := by
  have := h₀ i
  revert this e
  generalize w.obj i = o
  fin_cases o <;> simp

/-- The cell of the adjunction given by a cell of the right module and its levels. -/
def levelGlue : FreeAdjunctionCell a b where
  obj := w.levelObj h
  obj_ne_zero i := by rw [levelObj]; split_ifs <;> decide
  len := w.levelLen h
  map := w.levelMap h
  len_self r i := by
    by_cases e : w.obj i = 2
    · rw [w.levelLen_of_two h e]
      simp [levelObj_eq_two, e]
    · rw [w.levelLen_of_ne h e, w.len_self]
      simp [levelObj_eq_two, e]
  len_add r i j k hij hjk := by
    simp only [levelObj_eq_two]
    by_cases ei : w.obj i = 2
    · have ej := w.obj_eq_two_of_le hij ei
      rw [w.levelLen_of_two h ei, w.levelLen_of_two h ej, w.levelLen_of_two h ei]
      simp only [ej, true_and]
    · rw [w.levelLen_of_ne h ei, w.levelLen_of_ne h ei]
      by_cases ej : w.obj j = 2
      · rw [w.levelLen_of_two h ej]
        have := w.len_add r i j k hij hjk
        simp only [w.len_of_obj_eq_two (hij := hjk) ej, add_zero] at this
        simp only [ej, true_and, this]
      · rw [w.levelLen_of_ne h ej]
        simpa [ej] using w.len_add r i j k hij hjk
  map_refl r i j hij x := by
    refine Fin.ext ?_
    by_cases e : w.obj i = 2
    · rw [w.levelMap_val_two h e]
    · rw [w.levelMap_val_ne h e, w.map_refl]
      rfl
  map_trans r s t hrs hst i j hij x := by
    refine Fin.ext ?_
    by_cases e : w.obj i = 2
    · rw [w.levelMap_val_two h e, w.levelMap_val_two h e, w.levelMap_val_two h e]
    · rw [w.levelMap_val_ne h e, w.levelMap_val_ne h e, w.map_trans r s t hrs hst]
      congr 2
      exact Fin.ext (w.levelMap_val_ne h e x).symm
  map_fst r s hrs i j k hij hjk x y exy := by
    by_cases ei : w.obj i = 2
    · rw [w.levelMap_val_two h ei, w.levelMap_val_two h ei, exy]
    · rw [w.levelMap_val_ne h ei, w.levelMap_val_ne h ei]
      exact w.map_fst r s hrs i j k hij hjk _ _ exy
  map_snd r s hrs i j k hij hjk x y exy := by
    simp only [levelObj_eq_two] at exy ⊢
    by_cases ei : w.obj i = 2
    · have ej := w.obj_eq_two_of_le hij ei
      rw [w.levelMap_val_two h ei, w.levelMap_val_two h ej,
        w.levelLen_of_two h (r := s) (hij := hij) ei]
      rw [w.levelLen_of_two h (r := r) (hij := hij) ei] at exy
      omega
    · rw [w.levelMap_val_ne h ei, w.levelLen_of_ne h (r := s) (hij := hij) ei]
      rw [w.levelLen_of_ne h (r := r) (hij := hij) ei] at exy
      by_cases ej : w.obj j = 2
      · rw [w.levelMap_val_two h ej]
        have hx := x.isLt.trans_eq (w.levelLen_of_two h ej)
        have hk : ∀ t, w.len t i k (hij.trans hjk) = w.len t i j hij := fun t => by
          have := w.len_add t i j k hij hjk
          simp only [w.len_of_obj_eq_two (hij := hjk) ej, add_zero] at this
          exact this.symm
        simp only [ej, true_and] at exy ⊢
        split_ifs at hx exy ⊢ <;> [skip; omega]
        have hm := w.map_last r s hrs i k (hij.trans hjk) (Fin.cast (w.levelLen_of_ne h ei) y)
          ei (w.obj_eq_two_of_le hjk ej)
          (by
            simp only [Fin.val_cast, hk]
            omega)
        have := hk s
        omega
      · rw [w.levelMap_val_ne h ej]
        simp only [ej, false_and, if_false, add_zero] at exy ⊢
        simpa using w.map_snd r s hrs i j k hij hjk _ _ (by simpa using exy)
  first_pos r i j hij hi := by
    obtain ⟨ei, hhi⟩ := (w.levelObj_eq_two h).1 hi
    rw [w.levelLen_of_two h ei, if_pos hhi]
    exact Nat.one_pos
  map_first r s hrs i j hij x hi hx := by
    obtain ⟨ei, -⟩ := (w.levelObj_eq_two h).1 hi
    rw [w.levelMap_val_two h ei, hx]
  last_pos r i j hij hj := by
    obtain ⟨ej, hhj⟩ := (w.levelObj_eq_two h).1 hj
    by_cases ei : w.obj i = 2
    · rw [w.levelLen_of_two h ei,
        if_pos (le_antisymm ((h.monotone hij).trans_eq hhj) (Fin.zero_le _))]
      exact Nat.one_pos
    · rw [w.levelLen_of_ne h ei]
      exact w.last_pos r i j hij ei ej
  map_last r s hrs i j hij x hj hx := by
    obtain ⟨ej, -⟩ := (w.levelObj_eq_two h).1 hj
    by_cases ei : w.obj i = 2
    · rw [w.levelMap_val_two h ei, hx]
      exact (w.levelLen_of_two h ei).trans (w.levelLen_of_two h ei).symm
    · rw [w.levelMap_val_ne h ei, w.levelLen_of_ne h (r := s) (hij := hij) ei]
      exact w.map_last r s hrs i j hij _ ei ej
        (hx.trans (w.levelLen_of_ne h ei))

include h₀ in
/-- At level `0` it is the relabelling of the modules. -/
theorem levelGlue_const_zero (hh : ∀ i, h i = 0) : w.levelGlue h = w.glueModules := by
  have hidle : ∀ {i j}, i ≤ j → (w.IsIdle i j ↔ w.obj i = 2) := fun {i j} hij => by
    refine ⟨fun e => ?_, fun e => ⟨e.trans (w.obj_eq_two_of_le hij e).symm, by rw [e]; decide⟩⟩
    by_contra hi
    exact e.2 (w.obj_eq_one_of_ne_two h₀ hi)
  refine FreeAdjunctionCell.ext_of_val (funext fun i => ?_)
    (funext fun r => funext fun i => funext fun j =>
    funext fun hij => ?_) fun r s hrs i j hij x y exy => ?_
  · change w.levelObj h i = glueObj (w.obj i)
    rcases eq_or_ne (w.obj i) 2 with e | e
    · simp [levelObj, glueObj, e, hh i]
    · simp [levelObj, glueObj, w.obj_eq_one_of_ne_two h₀ e]
  · change w.levelLen h r i j hij = if w.IsIdle i j then 1 else w.len r i j hij
    by_cases e : w.obj i = 2
    · rw [w.levelLen_of_two h e, if_pos (hh i), if_pos ((hidle hij).2 e)]
    · rw [w.levelLen_of_ne h e, if_neg fun e' => e ((hidle hij).1 e')]
  · by_cases e : w.obj i = 2
    · have := x.isLt.trans_eq ((w.levelLen_of_two h e).trans (if_pos (hh i)))
      refine (w.levelMap_val_two h e x).trans
        (Eq.trans ?_ (glueMap_val_pos w ((hidle hij).2 e) y).symm)
      omega
    · refine (w.levelMap_val_ne h e x).trans
        (Eq.trans ?_ (glueMap_val_neg w (fun e' => e ((hidle hij).1 e')) y).symm)
      exact congrArg (fun z => (w.map r s hrs i j hij z : ℕ)) (Fin.ext exy)

/-- The objects with the right module read as the monad. -/
def forgetRightObj (o : Fin 3) : Fin 3 :=
  if o = 2 then 1 else o

theorem forgetRightObj_ne_two (o : Fin 3) : forgetRightObj o ≠ 2 := by
  fin_cases o <;> decide

theorem forgetRightObj_monotone : Monotone forgetRightObj := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [forgetRightObj]

theorem eq_zero_of_forgetRightObj_ne_one {o : Fin 3} (h : forgetRightObj o ≠ 1) : o = 0 := by
  fin_cases o <;> simp_all [forgetRightObj]

theorem forgetRightObj_eq {o o' : Fin 3} (h : forgetRightObj o ≠ 1)
    (e : forgetRightObj o = forgetRightObj o') : o = o' := by
  fin_cases o <;> fin_cases o' <;> simp_all [forgetRightObj]

/-- A cell of two modules as a cell of the left module, with the right module regular. -/
def forgetRight : MonadModulesCell a b where
  obj i := forgetRightObj (w.obj i)
  obj_monotone := forgetRightObj_monotone.comp w.obj_monotone
  len := w.len
  map := w.map
  len_add := w.len_add
  map_refl := w.map_refl
  map_trans := w.map_trans
  map_fst := w.map_fst
  map_snd := w.map_snd
  first_pos r i j hij hi hj := w.first_pos r i j hij
    (eq_zero_of_forgetRightObj_ne_one (by rw [hi]; decide))
    fun e => hj (by simp [forgetRightObj, e])
  map_first r s hrs i j hij x hi hj := w.map_first r s hrs i j hij x
    (eq_zero_of_forgetRightObj_ne_one (by rw [hi]; decide))
    fun e => hj (by simp [forgetRightObj, e])
  last_pos r i j hij _ hj := absurd hj (forgetRightObj_ne_two _)
  map_last r s hrs i j hij x _ hj := absurd hj (forgetRightObj_ne_two _)
  two_le r i j hij _ hj := absurd hj (forgetRightObj_ne_two _)
  len_idle r i j hij hi e := w.len_idle r i j hij
    (by rw [eq_zero_of_forgetRightObj_ne_one hi]; decide) (forgetRightObj_eq hi e)

/-- When the vertices at `2` have level `1` it is the free right module, in the monad. -/
theorem levelGlue_free (hh : ∀ i, w.obj i = 2 → h i = 1)
    (h₁ : ∀ i, w.forgetRight.obj i = 1) :
    w.levelGlue h = MonadModulesCell.ofMonad w.forgetRight h₁ := by
  refine FreeAdjunctionCell.ext_of_val (funext fun i => ?_)
    (funext fun r => funext fun i => funext fun j =>
    funext fun hij => ?_) fun r s hrs i j hij x y exy => ?_
  · refine Eq.trans ?_ (h₁ i).symm
    refine if_neg fun e => ?_
    rw [hh i e.1] at e
    exact absurd e.2 (by decide)
  · change w.levelLen h r i j hij = w.len r i j hij
    by_cases ei : w.obj i = 2
    · rw [w.levelLen_of_two h ei, hh i ei, w.len_of_obj_eq_two ei]
      rfl
    · exact w.levelLen_of_ne h ei
  · change (w.levelMap h r s hrs i j hij x : ℕ) = w.map r s hrs i j hij y
    by_cases ei : w.obj i = 2
    · exact absurd (y.isLt.trans_eq (w.len_of_obj_eq_two ei)) (Nat.not_lt_zero _)
    · refine (w.levelMap_val_ne h ei x).trans ?_
      exact congrArg (fun z => (w.map r s hrs i j hij z : ℕ)) (Fin.ext exy)

/-- On the monad the levels play no part. -/
theorem levelGlue_monad (h₁ : ∀ i, w.obj i = 1) : w.levelGlue h = MonadModulesCell.ofMonad w h₁ :=
    by
  refine FreeAdjunctionCell.ext_of_val (funext fun i => (if_neg fun e => ?_).trans (h₁ i).symm)
    (funext fun r => funext fun i => funext fun j => funext fun hij =>
      w.levelLen_of_ne h (by rw [h₁ i]; decide)) fun r s hrs i j hij x y exy => ?_
  · exact absurd (e.1.symm.trans (h₁ i)) (by decide)
  · refine (w.levelMap_val_ne h (by rw [h₁ i]; decide) x).trans ?_
    exact congrArg (fun z => (w.map r s hrs i j hij z : ℕ)) (Fin.ext exy)

end MonadModulesCell

namespace SplitColimits

/-- A right module at two levels maps to the walking adjunction. -/
def levelsToAdjunction :
    rowShape₀ (Δ[1] : SSet.{0}) ⊗ rightModuleShape ⟶ adjunctionShape where
  app _ :=
    { app := fun _ => ↾fun y =>
        (MonadModulesCell.levelGlue y.2.1 (objEquiv y.1.2).toOrderHom)
      naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

/-- The free right module: the walking monad with two modules, read in the left module. -/
def moduleToLeftModule : moduleShape ⟶ moduleSubShape {2}ᶜ :=
  Functor.whiskerRight
    ({ app := fun K => ↾fun (w : {v : MonadModulesCell (K.unop 0).len (K.unop 1).len //
          ∀ i, v.obj i ∈ Set.univ}) =>
          (⟨w.1.forgetRight, fun _ => MonadModulesCell.forgetRightObj_ne_two _⟩ :
            {v : MonadModulesCell (K.unop 0).len (K.unop 1).len // ∀ i, v.obj i ∈ ({2}ᶜ : Set _)})
       naturality := fun _ _ _ => rfl } : moduleCells Set.univ ⟶ moduleCells {2}ᶜ) _

end SplitColimits

end HigherFusion
