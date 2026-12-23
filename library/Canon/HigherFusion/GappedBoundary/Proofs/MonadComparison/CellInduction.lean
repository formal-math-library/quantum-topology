import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.CellSection

/-!
# Induction over the steps of the right module

Every step of the walking right module from `1` to the module is a step of the monad beside an
iterate of the action: the last fibre of its map of words is the part the module takes. So a
property of such steps holds everywhere once it holds at the identity and at the action and is
kept by the two composites.

## Main results

* `HigherFusion.forall_moduleStep`
-/

noncomputable section

open CategoryTheory Simplicial Opposite

namespace HigherFusion

open CellElements

/-- The cells themselves have the product property. -/
theorem isProductOverSteps_id : IsProductOverSteps (𝟙 rightModuleCells₂) := fun _ w _ hx =>
  ⟨w, ⟨rfl, fun i r => (hx i r).symm⟩, fun _ hy => hy.1⟩

/-- There is a step from a word to one letter. -/
theorem exists_step_toOne {o : Fin 3} (ho : o ≠ 0) (L : ℕ) (hL : o = 2 → 0 < L) :
    ∃ x : rightModuleCells₂.obj (op (biIndex 1 1)), (gridOf x).obj 0 = 1 ∧ (gridOf x).obj 1 = o ∧
      stepLen (gridOf x) 0 = L ∧ stepLen (gridOf x) 1 = 1 := by
  let S : StepData 1 1 :=
    { obj := fun i => if i = 0 then 1 else o
      obj_ne_zero := fun i _ => by
        split_ifs
        exacts [Fin.succ_ne_zero (0 : Fin 2), ho]
      obj_le := fun i hi => by
        obtain rfl : i = 0 := by omega
        simp only [if_true, Nat.zero_add, Nat.one_ne_zero, if_false]
        revert ho
        clear hL
        revert o
        decide
      len := fun _ r => if r = 0 then L else 1
      map := fun _ _ _ => 0
      map_lt := fun _ _ r hr _ _ => by
        obtain rfl : r = 0 := by omega
        simp
      map_mono := fun _ _ _ _ _ _ _ _ => le_rfl
      len_pos := fun i hi r _ _ h => by
        obtain rfl : i = 0 := by omega
        split_ifs
        exacts [hL (by simpa using h), Nat.one_pos]
      map_last := fun _ _ r hr _ _ => by
        obtain rfl : r = 0 := by omega
        simp
      len_idle := fun i hi _ _ h => by
        obtain rfl : i = 0 := by omega
        exact absurd (h : (if (0 : ℕ) = 0 then (1 : Fin 3) else o) = 2) (by simp) }
  exact ⟨⟨S.cell, fun i => S.obj_ne_zero i (Nat.le_of_lt_succ i.isLt)⟩, rfl, rfl,
    S.cell_len 0 0 (Fin.zero_le _), S.cell_len 1 0 (Fin.zero_le _)⟩

/-- **A property of the steps into the module** that holds at the identity and at the action and is
closed under composites with steps of the monad along segments and with module steps along rows
holds at all steps from `1` to the module. -/
theorem forall_moduleStep (P : rightModuleCells₂.obj (op (biIndex 1 1)) → Prop)
    (hid : ∀ e, IsIdentityStep e → HasShape e 2 0 0 → P e)
    (hact : ∀ a, HasShape a 2 1 0 → P a)
    (hh : ∀ g x z n m n' m', HasShape g 1 n m → HasShape x 2 n' m' → IsHComp g x z → P x → P z)
    (hv : ∀ x y z n m q, HasShape x 2 n m → HasShape y 2 m q → IsVComp x y z → P x → P y → P z)
    (w : rightModuleCells₂.obj (op (biIndex 1 1))) {n m : ℕ} (hw : HasShape w 2 n m) : P w := by
  have hp := isProductOverSteps_id
  obtain ⟨a, a₀, a₁, al₀, al₁⟩ := exists_step_toOne (o := 2) (by decide) 2 fun _ => two_pos
  choose c c₀ c₁ cl₀ cl₁ using fun k => exists_step_toOne (o := 1) one_ne k fun h => by
    exact absurd h (by decide)
  have sa : Shaped (𝟙 rightModuleCells₂) a 2 1 0 := shaped_mk a₀ a₁ al₀ al₁
  have sc : ∀ k, Shaped (𝟙 rightModuleCells₂) (c k) 1 k 1 := fun k =>
    shaped_mk (c₀ k) (c₁ k) (cl₀ k) (cl₁ k)
  have hH : ∀ {g x n m n' m'}, Shaped (𝟙 rightModuleCells₂) g 1 n m →
      Shaped (𝟙 rightModuleCells₂) x 2 n' m' → P x → P (hcomp g x) :=
    fun {g x n m n' m'} hg hx h => by
      obtain ⟨z, rfl, rfl⟩ := exists_hcomp hp hg hx
      exact hh _ _ _ _ _ _ _ hg hx ⟨z, rfl, rfl, (hcomp_face hp z 0 1 2 _ _ 0 1 _).symm⟩ h
  have hV : ∀ {x y n m q}, Shaped (𝟙 rightModuleCells₂) x 2 n m →
      Shaped (𝟙 rightModuleCells₂) y 2 m q → P x → P y → P (vcomp x y) :=
    fun {x y n m q} hx hy h h' => by
      obtain ⟨z, rfl, rfl⟩ := exists_vcomp hp hx hy
      exact hv _ _ _ _ _ _ hx hy ⟨z, rfl, rfl, (vcomp_face hp z 0 1 _ 0 1 2 _ _).symm⟩ h h'
  have hpow : ∀ k, P (actionPower hp a k) := fun k => by
    induction k with
    | zero => exact hid _ (isIdentityStep_idModule hp 0) (shaped_idModule hp 0)
    | succ k ih =>
      exact hV ((shaped_idMonad hp 1).hcomp hp (shaped_actionPower hp sa k))
        (by rw [Nat.add_zero]; exact sa) (hH (shaped_idMonad hp 1) (shaped_actionPower hp sa k) ih)
        (hact a sa)
  let f := (gridOf w).map 0 1 (Fin.zero_le _) 0 1 (Fin.zero_le _)
  have hs : Shaped (𝟙 rightModuleCells₂) w 2 n m := hw
  have l₀ : stepLen (gridOf w) 0 = n + 1 := hs.len_zero
  have l₁ : stepLen (gridOf w) 1 = m + 1 := hs.len_one
  have o₀ : (gridOf w).obj 0 = 1 := hs.obj_zero
  have o₁ : (gridOf w).obj 1 = 2 := hs.obj_one
  have ht : cutCount f m ≤ n := by
    by_contra hlt
    have h := (lt_cutCount_iff f (c := m) (x := ⟨n, by change n < stepLen (gridOf w) 0; omega⟩)).1
      (Nat.lt_of_not_le hlt)
    have := (gridOf w).map_last 0 1 (Fin.zero_le _) 0 1 (Fin.zero_le _)
      ⟨n, by change n < stepLen (gridOf w) 0; omega⟩ (by rw [o₀]; decide) o₁
        (by change n + 1 = stepLen (gridOf w) 0; omega)
    change (f ⟨n, _⟩ : ℕ) + 1 = stepLen (gridOf w) 1 at this
    omega
  have hlast : cutCount f (m + 1) = n + 1 :=
    (congrArg (cutCount f) l₁.symm).trans ((cutCount_self f).trans l₀)
  let L := differences (cutCount f) m
  have hL : (gridOf w).fibreSizes 0 1 (Fin.zero_le _) 0 1 (Fin.zero_le _) =
      L ++ [n + 1 - cutCount f m] := by
    refine (congrArg (differences _) l₁).trans ?_
    rw [differences_succ, hlast]
  have hsum : L.sum = cutCount f m := by
    rw [sum_differences (cutCount_monotone f), cutCount_zero, Nat.sub_zero]
  have sg := shaped_product hp sc L
  have sv := shaped_actionPower hp sa (n - cutCount f m)
  have sz := sg.hcomp hp sv
  suffices e : hcomp (product hp c L) (actionPower hp a (n - cutCount f m)) = w from
    e ▸ hH sg sv (hpow _)
  refine Subtype.ext (MonadModulesCell.eq_of_fibreSizes (funext fun k => ?_) (fun r => ?_) ?_)
  · fin_cases k
    exacts [sz.obj_zero.trans hs.obj_zero.symm, sz.obj_one.trans hs.obj_one.symm]
  · fin_cases r
    · refine sz.len_zero.trans (Eq.trans ?_ l₀.symm)
      rw [hsum, if_pos rfl]
      omega
    · refine sz.len_one.trans (Eq.trans ?_ l₁.symm)
      rw [length_differences, if_pos rfl, Nat.add_zero]
  · obtain ⟨z, hz₀, hz₁⟩ := exists_hcomp hp sg sv
    have hlast : (gridOf (actionPower hp a (n - cutCount f m))).fibreSizes 0 1 (Fin.zero_le _) 0 1
        (Fin.zero_le _) = [n + 1 - cutCount f m] := by
      obtain ⟨t, ht'⟩ : ∃ t, (gridOf (actionPower hp a (n - cutCount f m))).fibreSizes 0 1
          (Fin.zero_le _) 0 1 (Fin.zero_le _) = [t] := List.length_eq_one_iff.1
        ((MonadModulesCell.length_fibreSizes _ (Fin.zero_le _) (Fin.zero_le _)).trans sv.len_one)
      have hv' := (gridOf (actionPower hp a (n - cutCount f m))).sum_fibreSizes (i := 0) (j := 1)
        (Fin.zero_le _) (r := 0) (s := 1) (Fin.zero_le _)
      rw [ht', List.sum_singleton] at hv'
      rw [ht', hv'.trans sv.len_zero, if_pos rfl]
      congr 1
      omega
    have hg := fibreSizes_product hp sc L
    rw [← hz₁] at hlast
    rw [← hz₀] at hg
    rw [← hz₀, ← hz₁, hcomp_face hp]
    refine (fibreSizes_face (p := 𝟙 rightModuleCells₂) z _ _ _ _ _ _).trans ?_
    rw [MonadModulesCell.fibreSizes_append _ (Fin.zero_le _) (by decide : (1 : Fin 3) ≤ 2), hL]
    exact congrArg₂ (· ++ ·)
      ((fibreSizes_face (p := 𝟙 rightModuleCells₂) z _ _ _ _ _ _).symm.trans hg)
      ((fibreSizes_face (p := 𝟙 rightModuleCells₂) z _ _ _ _ _ _).symm.trans hlast)

end HigherFusion
