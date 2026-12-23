import Canon.HigherFusion.GappedBoundary.BarShape

/-!
# The two modules among the words of the adjunction

Sending the objects `0` and `2` of the walking monad with two modules to `2` and `1` to `1`, with
the marked letters kept, maps it to the walking adjunction: the monad is the one of the
adjunction, the left module its right adjoint and the right module its left adjoint.

## Main definitions

* `HigherFusion.MonadModulesCell.glueModules`: the map on cells.
* `HigherFusion.moduleToAdjunction`: the map of shapes.

## Main results

* `HigherFusion.monadToRightModule_moduleToAdjunction`
-/

noncomputable section

namespace HigherFusion

open CategoryTheory Simplicial Opposite HigherCat

namespace MonadModulesCell

/-- Cells over a single object are determined by that object. -/
theorem eq_of_obj_eq {b : ℕ} (v w : MonadModulesCell 0 b) (h : v.obj = w.obj) : v = w := by
  have hl : ∀ (u : MonadModulesCell 0 b) r i j hij, u.len r i j hij = 0 := fun u r i j hij => by
    obtain rfl := Subsingleton.elim (α := Fin 1) i j
    exact u.len_self r i
  refine ext_of_val h ?_ fun r s hrs i j hij x y _ => absurd x.isLt (by simp [hl])
  funext r i j hij
  rw [hl, hl]

variable {a b : ℕ} (w : MonadModulesCell a b)

/-- A segment at a module object, which becomes an identity of `2`. -/
def IsIdle (i j : Fin (a + 1)) : Prop :=
  w.obj i = w.obj j ∧ w.obj i ≠ 1

instance (i j : Fin (a + 1)) : Decidable (w.IsIdle i j) :=
  inferInstanceAs (Decidable (_ ∧ _))

variable {w}

/-- The relabelled objects. -/
def glueObj (o : Fin 3) : Fin 3 :=
  if o = 0 then 2 else o

theorem glueObj_ne_zero (o : Fin 3) : glueObj o ≠ 0 := by
  fin_cases o <;> decide

theorem glueObj_eq_two {o : Fin 3} : glueObj o = 2 ↔ o ≠ 1 := by
  fin_cases o <;> decide

theorem glueObj_ne_one {o : Fin 3} : glueObj o ≠ 1 ↔ o ≠ 1 := by
  fin_cases o <;> decide

/-- A segment that leaves or reaches a module object and is not idle keeps two distinct ends. -/
theorem obj_ne_of_not_isIdle {i j : Fin (a + 1)} (h : ¬ w.IsIdle i j)
    (hij : w.obj i ≠ 1 ∨ w.obj j ≠ 1) : w.obj i ≠ w.obj j := fun e =>
  hij.elim (fun hi => h ⟨e, hi⟩) fun hj => h ⟨e, e ▸ hj⟩

/-- A longer segment than one that is not idle is not idle. -/
theorem not_isIdle_of_le {i j k l : Fin (a + 1)} (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l)
    (h : ¬ w.IsIdle j k) : ¬ w.IsIdle i l := fun e => h
  ⟨le_antisymm (w.obj_monotone hjk) ((w.obj_monotone hkl).trans
      (e.1.symm.le.trans (w.obj_monotone hij))),
    fun hj => e.2 (le_antisymm ((w.obj_monotone hij).trans_eq hj)
      (hj.symm.le.trans ((w.obj_monotone hjk).trans
        ((w.obj_monotone hkl).trans_eq e.1.symm))))⟩

/-- The object between the ends of two segments neither of which is idle is `1`. -/
theorem obj_eq_one_of_not_isIdle {i j k : Fin (a + 1)} (hij : i ≤ j) (hjk : j ≤ k)
    (h : ¬ w.IsIdle i j) (h' : ¬ w.IsIdle j k) : w.obj j = 1 := by
  have h₁ := w.obj_monotone hij
  have h₂ := w.obj_monotone hjk
  by_contra hj
  have e₁ := obj_ne_of_not_isIdle h (Or.inr hj)
  have e₂ := obj_ne_of_not_isIdle h' (Or.inl hj)
  simp only [Fin.le_def, ← Fin.val_ne_iff, Fin.val_one] at h₁ h₂ hj e₁ e₂
  have := (w.obj i).isLt
  have := (w.obj k).isLt
  omega

/-- The source of a word that leaves a module object is `0`. -/
theorem obj_eq_zero_of_ne {i j : Fin (a + 1)} (h : i ≤ j) (hi : w.obj i ≠ 1)
    (hne : w.obj i ≠ w.obj j) : w.obj i = 0 ∧ w.obj j ≠ 0 := by
  have := w.obj_monotone h
  revert this hi hne
  generalize w.obj i = s, w.obj j = t
  decide +revert

/-- The target of a word that reaches a module object is `2`. -/
theorem obj_eq_two_of_ne {i j : Fin (a + 1)} (h : i ≤ j) (hj : w.obj j ≠ 1)
    (hne : w.obj i ≠ w.obj j) : w.obj i ≠ 2 ∧ w.obj j = 2 := by
  have := w.obj_monotone h
  revert this hj hne
  generalize w.obj i = s, w.obj j = t
  decide +revert

variable (w)

/-- The maps of the relabelled words: those of `w`, and none on an identity. -/
def glueMap (r s : Fin (b + 1)) (h : r ≤ s) (i j : Fin (a + 1)) (h' : i ≤ j) :
    Fin (if w.IsIdle i j then 1 else w.len r i j h') →o
      Fin (if w.IsIdle i j then 1 else w.len s i j h') where
  toFun x :=
    if e : w.IsIdle i j then Fin.cast (if_pos e).symm 0
    else Fin.cast (if_neg e).symm (w.map r s h i j h' (Fin.cast (if_neg e) x))
  monotone' x y hxy := by
    by_cases e : w.IsIdle i j
    · simp [e]
    · simp only [dif_neg e]
      exact (w.map r s h i j h').monotone hxy

section

variable {r s : Fin (b + 1)} {h : r ≤ s} {i j : Fin (a + 1)} {h' : i ≤ j}

theorem glueMap_val_pos (e : w.IsIdle i j) (x) : (w.glueMap r s h i j h' x : ℕ) = 0 := by
  simp [glueMap, e]

theorem glueMap_val_neg (e : ¬ w.IsIdle i j) (x) :
    (w.glueMap r s h i j h' x : ℕ) = w.map r s h i j h' (Fin.cast (if_neg e) x) := by
  simp [glueMap, e]

end

/-- The cell of the walking adjunction of a cell of the monad with two modules: the objects `0`
and `2` become `2`, whose identity is one letter. -/
def glueModules : FreeAdjunctionCell a b where
  obj i := glueObj (w.obj i)
  obj_ne_zero i := glueObj_ne_zero _
  len r i j h := if w.IsIdle i j then 1 else w.len r i j h
  map := w.glueMap
  len_self r i := by
    simp only [IsIdle, glueObj_eq_two, true_and, w.len_self r i]
  len_add r i j k h h' := by
    have e := w.len_add r i j k h h'
    simp only [glueObj_eq_two]
    by_cases hij : w.IsIdle i j
    · have hi : w.len r i j h = 0 := w.len_idle r i j h hij.2 hij.1
      have hj : w.obj j ≠ 1 := hij.1 ▸ hij.2
      have hiff : w.IsIdle i k ↔ w.IsIdle j k := by simp only [IsIdle, hij.1]
      simp only [hij, if_true, if_pos hj, hiff]
      split_ifs <;> omega
    · by_cases hjk : w.IsIdle j k
      · have hk : w.len r j k h' = 0 := w.len_idle r j k h' hjk.2 hjk.1
        have hiff : w.IsIdle i k ↔ w.IsIdle i j := by simp only [IsIdle, hjk.1]
        simp only [hjk, if_true, if_pos hjk.2, hiff, hij, if_false]
        omega
      · simp only [hij, hjk, if_false, not_isIdle_of_le le_rfl h h' hij,
          obj_eq_one_of_not_isIdle h h' hij hjk, ne_eq, not_true_eq_false]
        omega
  map_refl r i j h x := by
    refine Fin.ext ?_
    by_cases e : w.IsIdle i j
    · have := x.isLt.trans_eq (if_pos e)
      rw [glueMap_val_pos w e]
      omega
    · rw [glueMap_val_neg w e, w.map_refl]
      rfl
  map_trans r s t h h' i j hij x := by
    refine Fin.ext ?_
    by_cases e : w.IsIdle i j
    · rw [glueMap_val_pos w e, glueMap_val_pos w e]
    · rw [glueMap_val_neg w e, glueMap_val_neg w e, w.map_trans r s t h h']
      congr 2
      exact Fin.ext (glueMap_val_neg w e x).symm
  map_fst r s h i j k hij hjk x y e := by
    have hlt := x.isLt
    by_cases eij : w.IsIdle i j
    · rw [glueMap_val_pos w eij]
      simp only [if_pos eij] at hlt
      by_cases eik : w.IsIdle i k
      · rw [glueMap_val_pos w eik]
      · rw [glueMap_val_neg w eik]
        obtain ⟨h₀, h₁⟩ := obj_eq_zero_of_ne (hij.trans hjk) eij.2
          (obj_ne_of_not_isIdle eik (Or.inl eij.2))
        exact (w.map_first r s h i k _ _ h₀ h₁
          (by simp only [Fin.val_cast]; omega)).symm
    · rw [glueMap_val_neg w eij, glueMap_val_neg w (not_isIdle_of_le le_rfl hij hjk eij)]
      exact w.map_fst r s h i j k hij hjk _ _ (by simpa using e)
  map_snd r s h i j k hij hjk x y e := by
    simp only [glueObj_eq_two] at e ⊢
    have hlt := x.isLt
    by_cases eij : w.IsIdle i j
    · have hi : ∀ r, w.len r i j hij = 0 := fun r => w.len_idle r i j hij eij.2 eij.1
      have hiff : w.IsIdle i k ↔ w.IsIdle j k := by simp only [IsIdle, eij.1]
      have hj : w.obj j ≠ 1 := eij.1 ▸ eij.2
      rw [if_pos eij, if_pos hj] at e
      rw [if_pos eij, if_pos hj]
      by_cases ejk : w.IsIdle j k
      · rw [glueMap_val_pos w ejk, glueMap_val_pos w (hiff.2 ejk)]
      · rw [glueMap_val_neg w ejk, glueMap_val_neg w (fun h' => ejk (hiff.1 h'))]
        have := w.map_snd r s h i j k hij hjk (Fin.cast (if_neg ejk) x)
          (Fin.cast (if_neg fun h' => ejk (hiff.1 h')) y) (by
            simp only [Fin.val_cast, hi]; omega)
        simp only [hi] at this
        omega
    · rw [if_neg eij] at e
      rw [if_neg eij]
      by_cases ejk : w.IsIdle j k
      · have hk : ∀ r, w.len r j k hjk = 0 := fun r => w.len_idle r j k hjk ejk.2 ejk.1
        have hik : ¬ w.IsIdle i k := not_isIdle_of_le le_rfl hij hjk eij
        have hl : ∀ r, w.len r i k (hij.trans hjk) = w.len r i j hij := fun r => by
          have := w.len_add r i j k hij hjk
          simp only [hk] at this
          omega
        simp only [if_pos ejk] at hlt
        rw [if_pos ejk.2] at e
        rw [if_pos ejk.2, glueMap_val_pos w ejk, glueMap_val_neg w hik]
        have hne : w.obj i ≠ w.obj k := fun h' => obj_ne_of_not_isIdle eij (Or.inr ejk.2)
          (h'.trans ejk.1.symm)
        obtain ⟨h₁, h₂⟩ := obj_eq_two_of_ne (hij.trans hjk) (ejk.1 ▸ ejk.2) hne
        have := w.map_last r s h i k _ (Fin.cast (if_neg hik) y) h₁ h₂
          (by simp only [Fin.val_cast, hl]; omega)
        have := hl s
        omega
      · have hj := obj_eq_one_of_not_isIdle hij hjk eij ejk
        have hik : ¬ w.IsIdle i k := not_isIdle_of_le le_rfl hij hjk eij
        rw [if_neg (not_not_intro hj)] at e
        rw [if_neg (not_not_intro hj), glueMap_val_neg w ejk, glueMap_val_neg w hik]
        have := w.map_snd r s h i j k hij hjk (Fin.cast (if_neg ejk) x)
          (Fin.cast (if_neg hik) y) (by
            simp only [Fin.val_cast]; omega)
        simpa using this
  first_pos r i j h hi := by
    by_cases e : w.IsIdle i j
    · simp [e]
    · rw [if_neg e]
      have hi' := glueObj_eq_two.1 hi
      obtain ⟨h₀, h₁⟩ := obj_eq_zero_of_ne h hi' (obj_ne_of_not_isIdle e (Or.inl hi'))
      exact w.first_pos r i j h h₀ h₁
  map_first r s h i j hij x hi hx := by
    by_cases e : w.IsIdle i j
    · rw [glueMap_val_pos w e]
    · rw [glueMap_val_neg w e]
      have hi' := glueObj_eq_two.1 hi
      obtain ⟨h₀, h₁⟩ := obj_eq_zero_of_ne hij hi' (obj_ne_of_not_isIdle e (Or.inl hi'))
      exact w.map_first r s h i j hij _ h₀ h₁ (by simpa using hx)
  last_pos r i j h hj := by
    by_cases e : w.IsIdle i j
    · simp [e]
    · rw [if_neg e]
      have hj' := glueObj_eq_two.1 hj
      obtain ⟨h₀, h₁⟩ := obj_eq_two_of_ne h hj' (obj_ne_of_not_isIdle e (Or.inr hj'))
      exact w.last_pos r i j h h₀ h₁
  map_last r s h i j hij x hj hx := by
    by_cases e : w.IsIdle i j
    · rw [glueMap_val_pos w e, if_pos e]
    · rw [glueMap_val_neg w e]
      refine Eq.trans ?_ (if_neg e).symm
      have hj' := glueObj_eq_two.1 hj
      obtain ⟨h₀, h₁⟩ := obj_eq_two_of_ne hij hj' (obj_ne_of_not_isIdle e (Or.inr hj'))
      exact w.map_last r s h i j hij _ h₀ h₁ (hx.trans (if_neg e))

end MonadModulesCell

/-- The monad with two modules maps to the walking adjunction. -/
def moduleToAdjunction : moduleShape ⟶ adjunctionShape :=
  Functor.whiskerRight
    ({ app := fun K => ↾fun (w : {v : MonadModulesCell (K.unop 0).len (K.unop 1).len //
          ∀ i, v.obj i ∈ Set.univ}) => w.1.glueModules
       naturality := fun _ _ _ => rfl } : moduleCells Set.univ ⟶ adjunctionCells) _

/-- On a cell of the monad the two relabellings agree. -/
theorem MonadModulesCell.glueModules_of_forall_eq_one {a b : ℕ} (w : MonadModulesCell a b)
    (h : ∀ i, w.obj i = 1) : w.glueModules = MonadModulesCell.ofMonad w h := by
  have e : ∀ i j, ¬ w.IsIdle i j := fun i j hij => hij.2 (h i)
  refine FreeAdjunctionCell.ext_of_val ?_ ?_ ?_
  · funext i
    simp [glueModules, ofMonad, glueObj, h i]
  · funext r i j hij
    exact if_neg (e i j)
  · intro r s hrs i j hij x y hxy
    refine (glueMap_val_neg w (e i j) x).trans ?_
    exact congrArg (fun z => (w.map r s hrs i j hij z : ℕ)) (Fin.ext hxy)

/-- The monad of the adjunction is that of the modules. -/
theorem monadToRightModule_moduleToAdjunction :
    monadToRightModule ≫ rightModuleIncl ≫ moduleToAdjunction = monadToAdjunction := by
  refine NatTrans.ext (funext fun K => ?_)
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _
    fun (w : {v : MonadModulesCell (K.unop 0).len (K.unop 1).len //
      ∀ i, v.obj i ∈ ({1} : Set (Fin 3))}) => ?_)
  exact MonadModulesCell.glueModules_of_forall_eq_one w.1 w.2

end HigherFusion
