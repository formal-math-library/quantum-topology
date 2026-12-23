import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsThirds

/-!
# Thirds of the rows of multi-simplices

The cells of pairs of simplices, with a row in one of the two directions cut out as the middle
third, form a functor to cells in thirds when the cut is preserved. Grids obey the rule of thirds
there, after the coordinate of that direction is made the second one.

## Main definitions

* `Canon.LittleDiscs.RowCut`, `Canon.LittleDiscs.RowCut.functor`
* `Canon.LittleDiscs.coordSwap`

## Main results

* `Canon.LittleDiscs.RowCut.isThirds_moveCentre_of_isGrid`
-/

open CategoryTheory Opposite

namespace Canon

theorem RectilinearFamily.moveCentre_moveCentre {n l : ℕ} {X Y : SegalGamma}
    (L L' : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (φ : RectilinearFamily n X Y l) :
    (φ.moveCentre L).moveCentre L' = φ.moveCentre (L.trans L') :=
  RectilinearFamily.ext rfl (funext fun _ ↦ ContinuousMap.ext fun _ ↦ rfl) rfl

namespace LittleDiscs

/-- The isometry of the plane making the coordinate of the direction `d` the second one. -/
noncomputable def coordSwap (d : Fin 2) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap 1 d)

theorem coordSwap_apply_zero (d : Fin 2) (v : EuclideanSpace ℝ (Fin 2)) :
    coordSwap d v 0 = v d.rev := by
  match d with
  | 0 => rfl
  | 1 => rfl

theorem coordSwap_apply_one (d : Fin 2) (v : EuclideanSpace ℝ (Fin 2)) :
    coordSwap d v 1 = v d := by
  match d with
  | 0 => rfl
  | 1 => rfl

/-- The cells of a pair of simplices, the row `K` of the direction `d` being the middle third. -/
def rowsGrid (v : MultiSimplex 2) (d : Fin 2) (K : ℕ) : ThirdsGrid where
  card := ∏ i, (v i).len
  x β := finPiFinEquiv.symm β d.rev
  y β := finPiFinEquiv.symm β d
  third β := if (finPiFinEquiv.symm β d : ℕ) < K then 0
    else if (finPiFinEquiv.symm β d : ℕ) = K then 1 else 2
  ext_cell β β' h h' := finPiFinEquiv.symm.injective (funext fun i ↦ by
    match d with
    | 0 => match i with
      | 0 => exact Fin.ext h'
      | 1 => exact Fin.ext h
    | 1 => match i with
      | 0 => exact Fin.ext h
      | 1 => exact Fin.ext h')
  third_le_two β := by split_ifs <;> omega
  third_mono β β' h := by split_ifs <;> omega
  middle_eq β β' h h' := by
    split_ifs at h h' <;> omega

theorem third_rowsGrid_le_one (v : MultiSimplex 2) (d : Fin 2) (K : ℕ)
    (β : Fin (∏ i, (v i).len)) :
    (rowsGrid v d K).third β ≤ 1 ↔ (finPiFinEquiv.symm β d : ℕ) ≤ K := by
  show (if _ then 0 else if _ then 1 else 2) ≤ 1 ↔ _
  split_ifs <;> omega

theorem one_le_third_rowsGrid (v : MultiSimplex 2) (d : Fin 2) (K : ℕ)
    (β : Fin (∏ i, (v i).len)) :
    1 ≤ (rowsGrid v d K).third β ↔ K ≤ (finPiFinEquiv.symm β d : ℕ) := by
  show 1 ≤ (if _ then 0 else if _ then 1 else 2) ↔ _
  split_ifs <;> omega

theorem covers_mono {a b : SimplexCategory} {θ : a ⟶ b} {i i' : Fin a.len} {j j' : Fin b.len}
    (h : SegalGamma.Covers θ i j) (h' : SegalGamma.Covers θ i' j') (hle : j ≤ j') : i ≤ i' := by
  by_contra hlt
  have h₃ := Fin.le_def.1 (θ.toOrderHom.monotone (Fin.succ_le_castSucc_iff.2 (not_le.1 hlt)))
  exact absurd (h'.2.trans_le (h₃.trans (h.1.trans (Fin.le_def.1 hle)))) (lt_irrefl _)

/-- A row in the direction `d` of the pairs of simplices of a functor, such that edges not above it
are covered by edges not above it, and likewise below. -/
structure RowCut {J : Type} [SmallCategory J] (P : J ⥤ (MultiSimplex 2)ᵒᵖ) (d : Fin 2) where
  /-- The number of the row. -/
  middle : J → ℕ
  le_middle : ∀ {a b : J} (f : a ⟶ b) {i : Fin ((P.obj b).unop d).len}
    {j : Fin ((P.obj a).unop d).len}, SegalGamma.Covers ((P.map f).unop d) i j →
      (j : ℕ) ≤ middle a → (i : ℕ) ≤ middle b
  middle_le : ∀ {a b : J} (f : a ⟶ b) {i : Fin ((P.obj b).unop d).len}
    {j : Fin ((P.obj a).unop d).len}, SegalGamma.Covers ((P.map f).unop d) i j →
      middle a ≤ (j : ℕ) → middle b ≤ (i : ℕ)

namespace RowCut

variable {J : Type} [SmallCategory J] {P : J ⥤ (MultiSimplex 2)ᵒᵖ} {d : Fin 2} (M : RowCut P d)

theorem covers {a b : J} (f : a ⟶ b) {β : Fin ((SegalGamma.ofSimplices 2).obj (P.obj a)).card}
    {γ : Fin ((SegalGamma.ofSimplices 2).obj (P.obj b)).card}
    (h : ((SegalGamma.ofSimplices 2).map (P.map f)).toFun β = some γ) (i : Fin 2) :
    SegalGamma.Covers ((P.map f).unop i) (finPiFinEquiv.symm γ i) (finPiFinEquiv.symm β i) :=
  (SegalGamma.ofSimplicesHom_eq_some_iff _ _ _).1 h i

/-- The cells in thirds of the pairs of simplices of a functor. -/
noncomputable def functor : J ⥤ ThirdsGrid where
  obj a := rowsGrid (P.obj a).unop d (M.middle a)
  map {a b} f :=
    { toFun := ((SegalGamma.ofSimplices 2).map (P.map f)).toFun
      x_mono := fun h h' e ↦
        Fin.le_def.1 (covers_mono (covers f h _) (covers f h' _) (Fin.le_def.2 e))
      y_mono := fun h h' e ↦
        Fin.le_def.1 (covers_mono (covers f h _) (covers f h' _) (Fin.le_def.2 e))
      lower := fun {β γ} h e ↦ (third_rowsGrid_le_one _ _ _ γ).2
        (M.le_middle f (covers f h d) ((third_rowsGrid_le_one _ _ _ β).1 e))
      upper := fun {β γ} h e ↦ (one_le_third_rowsGrid _ _ _ γ).2
        (M.middle_le f (covers f h d) ((one_le_third_rowsGrid _ _ _ β).1 e)) }
  map_id a := ThirdsGrid.Hom.ext (by
    show ((SegalGamma.ofSimplices 2).map (P.map (𝟙 a))).toFun = some
    rw [P.map_id, CategoryTheory.Functor.map_id]
    rfl)
  map_comp f g := ThirdsGrid.Hom.ext (by
    show ((SegalGamma.ofSimplices 2).map (P.map (f ≫ g))).toFun = _
    rw [P.map_comp, CategoryTheory.Functor.map_comp]
    rfl)

theorem functor_comp_cells : M.functor ⋙ ThirdsGrid.cells = P ⋙ SegalGamma.ofSimplices 2 :=
  CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl

open ThirdsGrid in
/-- **Grids obey the rule of thirds**, the coordinate of the cut direction being the second. -/
theorem isThirds_moveCentre_of_isGrid {a b : J} (f : a ⟶ b)
    {φ : RectilinearFamily 2 ((SegalGamma.ofSimplices 2).obj (P.obj a))
      ((SegalGamma.ofSimplices 2).obj (P.obj b)) 0} (hφ : φ.IsGrid (P.map f)) :
    IsThirds (M.functor.map f) (φ.moveCentre (coordSwap d)) := by
  refine ⟨hφ.map_eq, fun s ↦ ?_⟩
  by_cases hd : ∃ β, φ.map.toFun β ≠ none
  swap
  · refine ⟨1, fun q hq ↦ absurd ⟨q, by rw [hφ.map_eq]; exact hq⟩ hd, ?_⟩
    constructor <;> intro q q' t t' hq <;>
      exact absurd ⟨q, by rw [hφ.map_eq]; exact ne_of_eq_of_ne hq (Option.some_ne_none t)⟩ hd
  obtain ⟨β₀, hβ₀⟩ := hd
  have hm : ∀ {q t}, (M.functor.map f).toFun q = some t → φ.map.toFun q = some t := fun h ↦ by
    rw [hφ.map_eq]
    exact h
  have hne : ∀ {q t}, (M.functor.map f).toFun q = some t → φ.map.toFun q ≠ none := fun h ↦
    ne_of_eq_of_ne (hm h) (Option.some_ne_none _)
  have key : ∀ {q q' t t'} (i : Fin 2), (M.functor.map f).toFun q = some t →
      (M.functor.map f).toFun q' = some t' → finPiFinEquiv.symm t i = finPiFinEquiv.symm t' i →
      (finPiFinEquiv.symm q i : ℕ) ≤ finPiFinEquiv.symm q' i →
      φ.centre q s i ≤ φ.centre q' s i ∧
        ((finPiFinEquiv.symm q i : ℕ) < finPiFinEquiv.symm q' i →
          φ.centre q s i + 2 * φ.radius β₀ s ≤ φ.centre q' s i) := by
    intro q q' t t' i hq hq' e hle
    have k := hφ.spaced q q' t t' i s (hm hq) (hm hq') e
    rw [hφ.radius_eq q β₀ s (hne hq) hβ₀] at k
    refine ⟨?_, fun hlt ↦ k (Fin.lt_def.2 hlt)⟩
    rcases hle.lt_or_eq with hlt | he
    · have := k (Fin.lt_def.2 hlt)
      have := φ.radius_pos β₀ s
      linarith
    · exact (hφ.centre_eq q q' i s (hne hq) (hne hq') (Fin.ext he)).le
  refine ⟨φ.radius β₀ s,
    fun q hq ↦ hφ.radius_eq q β₀ s (by rw [hφ.map_eq]; exact hq) hβ₀, ⟨?_, ?_, ?_, ?_⟩⟩
  all_goals intro q q' t t' hq hq'
  all_goals simp only [RectilinearFamily.moveCentre, ContinuousMap.coe_mk, coordSwap_apply_zero,
    coordSwap_apply_one]
  · exact fun e hr ↦ key d.rev hq hq' (Fin.ext e) hr.1
  · intro e hlt
    have hy : (finPiFinEquiv.symm q d : ℕ) < finPiFinEquiv.symm q' d :=
      lt_of_not_ge fun hle ↦
        absurd hlt (not_lt.2 ((M.functor.obj a).third_mono q' q hle))
    exact (key d hq hq' (Fin.ext e) hy.le).2 hy
  · intro e e'
    exact hφ.centre_eq q q' d s (hne hq) (hne hq')
      (Fin.ext ((M.functor.obj a).middle_eq q q' e e'))
  · exact fun e hc ↦ key d hq hq' (Fin.ext e) hc.1

end RowCut

end LittleDiscs

end Canon
