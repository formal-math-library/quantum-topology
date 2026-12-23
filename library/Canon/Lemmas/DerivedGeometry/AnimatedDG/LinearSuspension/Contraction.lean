import Canon.Lemmas.DerivedGeometry.AnimatedDG.LinearSuspension.Cells

/-!
# The cells outside the faces through a vertex have no homotopy

The cells of `Δⁿ⁺¹` outside the faces opposite the vertices other than `0` are contracted to the
vertex `0`: with coefficients in any simplicial abelian group every element without faces is the
face `0` of one whose other faces vanish, the alternating sum of its prisms.

* `DerivedGeometry.simplexCells.isMooreNull_of_hasNoFaces`
-/

universe u

open CategoryTheory Simplicial Opposite

noncomputable section

namespace DerivedGeometry.simplexCells

variable {N : SimplicialObject AddCommGrpCat.{u}} {n : ℕ}

/-- A chain of vertices, moved to `0` before the position `j` and repeated there. -/
private def cone {i : ℕ} (j : ℕ) (θ : ⦋i⦌ ⟶ ⦋n + 1⦌) : ⦋i + 1⦌ ⟶ ⦋n + 1⦌ :=
  SimplexCategory.mkHom
    { toFun := fun l => if l.val ≤ j then 0 else θ.toOrderHom ⟨l.val - 1, by
        have := l.isLt
        simp only at this ⊢
        omega⟩
      monotone' := fun a b h => by
        have h' : a.val ≤ b.val := h
        dsimp only
        split_ifs with ha hb hb
        · exact le_rfl
        · exact Fin.zero_le _
        · omega
        · refine θ.toOrderHom.monotone ?_
          show a.val - 1 ≤ b.val - 1
          omega }

/-- A chain of vertices, moved to `0` before the position `j`. -/
private def freeze {i : ℕ} (j : ℕ) (θ : ⦋i⦌ ⟶ ⦋n + 1⦌) : ⦋i⦌ ⟶ ⦋n + 1⦌ :=
  SimplexCategory.mkHom
    { toFun := fun l => if l.val < j then 0 else θ.toOrderHom l
      monotone' := fun a b h => by
        have h' : a.val ≤ b.val := h
        dsimp only
        split_ifs with ha hb hb
        · exact le_rfl
        · exact Fin.zero_le _
        · omega
        · exact θ.toOrderHom.monotone h }

private theorem covers_of_cone {i j : ℕ} {θ : ⦋i⦌ ⟶ ⦋n + 1⦌}
    (h : CoversVertices ({0}ᶜ : Set (Fin (n + 2))) (cone j θ)) :
    CoversVertices ({0}ᶜ : Set (Fin (n + 2))) θ := fun t ht => by
  obtain ⟨l, hl⟩ := h ht
  change (if l.val ≤ j then 0 else _) = t at hl
  split_ifs at hl
  · exact absurd hl.symm ht
  · exact ⟨_, hl⟩

private theorem covers_of_freeze {i j : ℕ} {θ : ⦋i⦌ ⟶ ⦋n + 1⦌}
    (h : CoversVertices ({0}ᶜ : Set (Fin (n + 2))) (freeze j θ)) :
    CoversVertices ({0}ᶜ : Set (Fin (n + 2))) θ := fun t ht => by
  obtain ⟨l, hl⟩ := h ht
  change (if l.val < j then 0 else _) = t at hl
  split_ifs at hl
  · exact absurd hl.symm ht
  · exact ⟨_, hl⟩

private theorem freeze_zero {i : ℕ} (θ : ⦋i⦌ ⟶ ⦋n + 1⦌) : freeze 0 θ = θ :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l => by
    show (if l.val < 0 then (0 : Fin (n + 2)) else θ.toOrderHom l) = θ.toOrderHom l
    exact if_neg (Nat.not_lt_zero _)))

private theorem not_covers_freeze_top {i : ℕ} (θ : ⦋i⦌ ⟶ ⦋n + 1⦌) :
    ¬CoversVertices ({0}ᶜ : Set (Fin (n + 2))) (freeze (i + 1) θ) := fun h => by
  obtain ⟨l, hl⟩ := h (show (1 : Fin (n + 2)) ∈ ({0}ᶜ : Set (Fin (n + 2))) by simp)
  change (if l.val < i + 1 then 0 else _) = _ at hl
  rw [if_pos (show l.val < i + 1 from l.isLt)] at hl
  exact absurd hl (by simp)

private theorem δ_castSucc_cone {i : ℕ} (j : Fin (i + 1)) (θ : ⦋i⦌ ⟶ ⦋n + 1⦌) :
    SimplexCategory.δ j.castSucc ≫ cone j θ = freeze j θ := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun (l : Fin (i + 1)) => ?_))
  change (if (j.castSucc.succAbove l).val ≤ j.val then 0 else
    θ.toOrderHom ⟨(j.castSucc.succAbove l).val - 1, _⟩) =
    if l.val < j.val then 0 else θ.toOrderHom l
  by_cases h : l.val < j.val
  · rw [if_pos h, if_pos]
    simp [Fin.succAbove_of_castSucc_lt _ _ (show l.castSucc < j.castSucc from h), h.le]
  · have e := Fin.succAbove_of_le_castSucc j.castSucc l (not_lt.1 h)
    rw [if_neg h, if_neg]
    · exact congrArg θ.toOrderHom (Fin.ext (by simp [e]))
    · simp [e]
      omega

private theorem δ_succ_cone {i : ℕ} (j : Fin (i + 1)) (θ : ⦋i⦌ ⟶ ⦋n + 1⦌) :
    SimplexCategory.δ j.succ ≫ cone j θ = freeze (j + 1) θ := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun (l : Fin (i + 1)) => ?_))
  change (if (j.succ.succAbove l).val ≤ j.val then 0 else
    θ.toOrderHom ⟨(j.succ.succAbove l).val - 1, _⟩) =
    if l.val < j.val + 1 then 0 else θ.toOrderHom l
  by_cases h : l.val < j.val + 1
  · rw [if_pos h, if_pos]
    simp [Fin.succAbove_of_castSucc_lt _ _ (show l.castSucc < j.succ from h), Nat.lt_succ_iff.1 h]
  · have e := Fin.succAbove_of_le_castSucc j.succ l (not_lt.1 h)
    rw [if_neg h, if_neg]
    · exact congrArg θ.toOrderHom (Fin.ext (by simp [e]))
    · simp [e]
      omega

private theorem δ_cone_of_le {i : ℕ} {a : Fin (i + 2)} {j : Fin (i + 1)} (h : a ≤ j.castSucc)
    (θ : ⦋i + 1⦌ ⟶ ⦋n + 1⦌) :
    SimplexCategory.δ a.castSucc ≫ cone (j + 1) θ = cone j (SimplexCategory.δ a ≫ θ) := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun (l : Fin (i + 2)) => ?_))
  have h' : a.val ≤ j.val := h
  change (if (a.castSucc.succAbove l).val ≤ j.val + 1 then 0 else
    θ.toOrderHom ⟨(a.castSucc.succAbove l).val - 1, _⟩) =
    if l.val ≤ j.val then 0 else θ.toOrderHom (a.succAbove ⟨l.val - 1, _⟩)
  by_cases hl : l.val ≤ j.val
  · rw [if_pos hl, if_pos]
    simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
    split_ifs <;> simp <;> omega
  · rw [if_neg hl, if_neg]
    · refine congrArg θ.toOrderHom (Fin.ext ?_)
      simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
      split_ifs <;> simp <;> omega
    · simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
      split_ifs <;> simp <;> omega

private theorem δ_cone_of_gt {i : ℕ} {a : Fin (i + 2)} {j : Fin (i + 1)} (h : j.castSucc < a)
    (θ : ⦋i + 1⦌ ⟶ ⦋n + 1⦌) :
    SimplexCategory.δ a.succ ≫ cone j θ = cone j (SimplexCategory.δ a ≫ θ) := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun (l : Fin (i + 2)) => ?_))
  have h' : j.val < a.val := h
  change (if (a.succ.succAbove l).val ≤ j.val then 0 else
    θ.toOrderHom ⟨(a.succ.succAbove l).val - 1, _⟩) =
    if l.val ≤ j.val then 0 else θ.toOrderHom (a.succAbove ⟨l.val - 1, _⟩)
  by_cases hl : l.val ≤ j.val
  · rw [if_pos hl, if_pos]
    simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> simp <;> omega
  · rw [if_neg hl, if_neg]
    · refine congrArg θ.toOrderHom (Fin.ext ?_)
      simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> simp <;> omega
    · simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> simp <;> omega

/-- The prisms. -/
private def prism {i : ℕ} (j : Fin (i + 1)) :
    Carrier N ({0}ᶜ : Set (Fin (n + 2))) (op ⦋i⦌) →+
      Carrier N ({0}ᶜ : Set (Fin (n + 2))) (op ⦋i + 1⦌) :=
  carrierLift fun θ => (cell (d := op ⦋i + 1⦌) (cone j θ)).comp (N.σ j).hom

private theorem prism_cell {i : ℕ} (j : Fin (i + 1)) (θ : ⦋i⦌ ⟶ ⦋n + 1⦌) (z : N _⦋i⦌) :
    prism (N := N) j (cell (d := op ⦋i⦌) θ z) = cell (d := op ⦋i + 1⦌) (cone j θ) (N.σ j z) :=
  carrierLift_cell (d := op ⦋i⦌) _ (fun θ h => by
    rw [cell_of_not fun h' => h (covers_of_cone h'), AddMonoidHom.zero_comp]) θ z

/-- The ends of the prisms. -/
private def ends {i : ℕ} (j : ℕ) :
    Carrier N ({0}ᶜ : Set (Fin (n + 2))) (op ⦋i⦌) →+
      Carrier N ({0}ᶜ : Set (Fin (n + 2))) (op ⦋i⦌) :=
  carrierLift fun θ => cell (d := op ⦋i⦌) (freeze j θ)

private theorem ends_cell {i : ℕ} (j : ℕ) (θ : ⦋i⦌ ⟶ ⦋n + 1⦌) (z : N _⦋i⦌) :
    ends (N := N) j (cell (d := op ⦋i⦌) θ z) = cell (d := op ⦋i⦌) (freeze j θ) z :=
  carrierLift_cell (d := op ⦋i⦌) _ (fun _ h => cell_of_not fun h' => h (covers_of_freeze h')) θ z

/-- The faces, as maps of combinations of cells. -/
private def faceMap {i : ℕ} (a : Fin (i + 2)) :
    Carrier N ({0}ᶜ : Set (Fin (n + 2))) (op ⦋i + 1⦌) →+
      Carrier N ({0}ᶜ : Set (Fin (n + 2))) (op ⦋i⦌) :=
  ((simplexCells N (n + 1) {0}ᶜ).δ a).hom

private theorem faceMap_cell {i : ℕ} (a : Fin (i + 2)) (θ : ⦋i + 1⦌ ⟶ ⦋n + 1⦌)
    (z : N _⦋i + 1⦌) :
    faceMap (N := N) a (cell (d := op ⦋i + 1⦌) θ z) =
      cell (d := op ⦋i⦌) (SimplexCategory.δ a ≫ θ) (N.δ a z) :=
  map_cell (SimplexCategory.δ a).op θ z

private theorem faceMap_castSucc_prism {i : ℕ} (j : Fin (i + 1)) :
    (faceMap (N := N) (n := n) j.castSucc).comp (prism j) = ends j.val :=
  carrier_hom_ext (d := op ⦋i⦌) fun θ _ z => by
    rw [AddMonoidHom.comp_apply, prism_cell, faceMap_cell, ends_cell, δ_castSucc_cone,
      δ_σ_castSucc]

private theorem faceMap_succ_prism {i : ℕ} (j : Fin (i + 1)) :
    (faceMap (N := N) (n := n) j.succ).comp (prism j) = ends (j.val + 1) :=
  carrier_hom_ext (d := op ⦋i⦌) fun θ _ z => by
    rw [AddMonoidHom.comp_apply, prism_cell, faceMap_cell, ends_cell, δ_succ_cone, δ_σ_succ]

private theorem faceMap_prism_eq_zero : ∀ {i : ℕ}
    {x : Carrier N ({0}ᶜ : Set (Fin (n + 2))) (op ⦋i⦌)},
    HasNoFaces (A := simplexCells N (n + 1) {0}ᶜ) x → ∀ (j : Fin (i + 1)) (a : Fin (i + 2)),
      a ≠ j.castSucc → a ≠ j.succ → faceMap a (prism j x) = 0
  | 0, _, _, j, a, h₁, h₂ => by
    exfalso
    fin_cases j
    fin_cases a <;> simp at h₁ h₂
  | i + 1, x, hx, j, a, h₁, h₂ => by
    rcases lt_or_gt_of_ne h₁ with h | h
    · have hj : j ≠ 0 := fun e => by
        subst e
        exact absurd h (Fin.not_lt_zero _)
      obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.2 hj
      obtain ⟨a', rfl⟩ : ∃ a' : Fin (i + 2), a'.castSucc = a :=
        ⟨a.castPred (ne_of_lt (lt_of_lt_of_le h (Fin.le_last _))), Fin.castSucc_castPred _ _⟩
      have hle : a' ≤ j'.castSucc := by
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h
        simp only [Fin.le_def, Fin.val_castSucc]
        omega
      have key : (faceMap (N := N) (n := n) a'.castSucc).comp (prism j'.succ) =
          (prism j').comp (faceMap a') := carrier_hom_ext (d := op ⦋i + 1⦌) fun θ _ z => by
        rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, prism_cell, faceMap_cell,
          faceMap_cell, prism_cell, Fin.val_succ, δ_cone_of_le hle]
        exact congrArg (cell _) (ConcreteCategory.congr_hom (N.δ_comp_σ_of_le hle) z)
      exact (DFunLike.congr_fun key x).trans ((congrArg (prism j') (hx a')).trans (map_zero _))
    · have hlt : j.val + 1 < a.val := by
        have h' : j.val < a.val := h
        have : a.val ≠ j.val + 1 := fun e => h₂ (Fin.ext e)
        omega
      obtain ⟨a', rfl⟩ : ∃ a' : Fin (i + 2), a'.succ = a :=
        Fin.exists_succ_eq.2 (fun e => by simp [e] at hlt)
      obtain ⟨j', rfl⟩ : ∃ j' : Fin (i + 1), j'.castSucc = j :=
        ⟨j.castPred (fun e => by subst e; have := a'.isLt; simp at hlt; omega),
          Fin.castSucc_castPred _ _⟩
      have hlt' : j'.castSucc < a' := by
        simp only [Fin.val_castSucc, Fin.val_succ] at hlt
        simp only [Fin.lt_def, Fin.val_castSucc]
        omega
      have key : (faceMap (N := N) (n := n) a'.succ).comp (prism j'.castSucc) =
          (prism j').comp (faceMap a') := carrier_hom_ext (d := op ⦋i + 1⦌) fun θ _ z => by
        rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, prism_cell, faceMap_cell,
          faceMap_cell, prism_cell, Fin.val_castSucc, δ_cone_of_gt hlt']
        exact congrArg (cell _) (ConcreteCategory.congr_hom (N.δ_comp_σ_of_gt hlt') z)
      exact (DFunLike.congr_fun key x).trans ((congrArg (prism j') (hx a')).trans (map_zero _))

/-- An alternating sum of terms whose faces telescope. -/
private theorem sum_telescope {M : Type u} [AddCommGroup M] {i : ℕ} (G : ℕ → M)
    (term : Fin (i + 1) → Fin (i + 2) → M)
    (h : ∀ j a, term j a =
      if a = Fin.castSucc j then G j.val else if a = Fin.succ j then G (j.val + 1) else 0)
    (hG : G (i + 1) = 0) (a : Fin (i + 2)) :
    ∑ j : Fin (i + 1), ((-1 : ℤ) ^ j.val) • term j a = if a = 0 then G 0 else 0 := by
  simp only [h]
  induction a using Fin.cases with
  | zero =>
    rw [Finset.sum_eq_single_of_mem (0 : Fin (i + 1)) (Finset.mem_univ _)]
    · simp
    · intro b _ hb
      have h : (0 : Fin (i + 2)) ≠ b.castSucc := fun e => hb (Fin.ext (congrArg Fin.val e).symm)
      simp [(Fin.succ_ne_zero b).symm, h]
  | succ l =>
    rw [if_neg (Fin.succ_ne_zero l)]
    by_cases hl : l = Fin.last i
    · subst hl
      rw [Finset.sum_eq_single_of_mem (Fin.last i) (Finset.mem_univ _)]
      · simp [Fin.ext_iff, hG]
      · intro b _ hb
        simp [Fin.ext_iff] at hb ⊢
        have := b.isLt
        simp [show i + 1 ≠ b.val by omega, Ne.symm hb]
    · have hlt : l.val < i := Fin.val_lt_last hl
      rw [Finset.sum_eq_add_of_mem l ⟨l.val + 1, by omega⟩ (Finset.mem_univ _)
        (Finset.mem_univ _) (by simp [Fin.ext_iff])]
      · simp [Fin.ext_iff, pow_succ]
      · intro b _ hb
        obtain ⟨h₁, h₂⟩ := hb
        simp only [ne_eq, Fin.ext_iff] at h₁ h₂
        simp [Fin.ext_iff, Ne.symm h₁, Ne.symm h₂]

/-- The cells outside the faces opposite the vertices other than `0` have no homotopy, with
coefficients in any simplicial abelian group. -/
theorem isMooreNull_of_hasNoFaces {i : ℕ} {x : (simplexCells N (n + 1) {0}ᶜ) _⦋i⦌}
    (hx : HasNoFaces x) : IsMooreNull x := by
  let y : Carrier N ({0}ᶜ : Set (Fin (n + 2))) (op ⦋i + 1⦌) :=
    ∑ j : Fin (i + 1), ((-1 : ℤ) ^ j.val) • prism j x
  have h0 : ends (N := N) (n := n) (i := i) 0 = AddMonoidHom.id _ :=
    carrier_hom_ext (d := op ⦋i⦌) fun θ _ z => by rw [ends_cell, freeze_zero]; rfl
  have htop : ends (N := N) (n := n) (i := i) (i + 1) = 0 :=
    carrier_hom_ext (d := op ⦋i⦌) fun θ _ z => by
      rw [ends_cell, cell_of_not (not_covers_freeze_top θ)]
      rfl
  have hy : ∀ a, faceMap a y = if a = 0 then ends 0 x else 0 := fun a => by
    rw [map_sum]
    simp only [map_zsmul]
    refine sum_telescope (fun j => ends j x) (fun j a => faceMap a (prism j x))
      (fun j a => ?_) (DFunLike.congr_fun htop x) a
    split_ifs with h₁ h₂
    · subst h₁
      exact DFunLike.congr_fun (faceMap_castSucc_prism j) x
    · subst h₂
      exact DFunLike.congr_fun (faceMap_succ_prism j) x
    · exact faceMap_prism_eq_zero hx j a h₁ h₂
  exact ⟨y, (hy 0).trans ((if_pos rfl).trans (DFunLike.congr_fun h0 x)),
    fun j hj => (hy j).trans (if_neg hj)⟩

end DerivedGeometry.simplexCells

end
