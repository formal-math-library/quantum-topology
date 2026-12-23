import Canon.Bridge.Proofs.HigherCat.PointedMorita.Planar.Ride

/-!
# The line of a fold

The curve in `[1]` which visits the vertex `0` going up and then going down lifts over `ξ` to a
line through the vertices over `0` and back. Its middle cell is the one by which `ξ` leaves the
vertex `0`; the cells before it go to the cells of `[l]` over `0` in their order, and those after it
to the same cells in the opposite order. Maps over `[1]` keep the cells on either side of the
middle one on that side or send them to the middle.

## Main definitions

* `Canon.Planar.foldCurve`, `Canon.Planar.foldSize`

## Main results

* `Canon.Planar.afterValue_foldCurve_iff`
* `Canon.Planar.covers_lineMap_foldCurve`
* `Canon.Planar.folds_naturality`
-/

open CategoryTheory Opposite Simplicial

noncomputable section

namespace Canon.Planar

/-- The curve of a fold: up at the vertex `0` and down at it again. -/
def foldCurve : Curve (SegalGamma.mk 1) (SegalGamma.mk 1) ⦋1⦌ where
  length := 2
  visit t := ⟨0, decide ((t : ℕ) = 0), 𝟙 _⟩

theorem isValid_foldCurve : foldCurve.IsValid where
  start t ht := Or.inl (by simp [Visit.inGap, foldCurve, ht])
  step s t e := by
    have ht : (t : ℕ) < 2 := t.isLt
    exact Or.inl ⟨by simp [Visit.outGap, Visit.inGap, foldCurve, show (s : ℕ) = 0 by omega,
      show (t : ℕ) = 1 by omega], rfl⟩

/-- The number of vertices over `0`. -/
def foldSize {l : SimplexCategory} (ξ : l ⟶ ⦋1⦌) : ℕ := countBelow ξ 1

variable {l l' : SimplexCategory} (ξ : l ⟶ ⦋1⦌)

theorem foldSize_le : foldSize ξ ≤ l.len + 1 := countBelow_le _ _

theorem apply_eq_zero_iff (z : Fin (l.len + 1)) :
    ξ.toOrderHom z = 0 ↔ (z : ℕ) < foldSize ξ := by
  rw [foldSize, lt_countBelow_iff, Nat.lt_one_iff]
  exact Fin.ext_iff

/-- The lifts of the fold: up through the vertices over `0` and down again. -/
def foldPoint (i : Fin (foldSize ξ + foldSize ξ)) : foldCurve.Point ξ :=
  if h : (i : ℕ) < foldSize ξ then
    ⟨(0 : Fin 2), ⟨i, h.trans_le (foldSize_le ξ)⟩, (apply_eq_zero_iff ξ _).2 h⟩
  else
    ⟨(1 : Fin 2), ⟨foldSize ξ + foldSize ξ - 1 - i, by have := foldSize_le ξ; omega⟩,
      (apply_eq_zero_iff ξ _).2 (show foldSize ξ + foldSize ξ - 1 - i < foldSize ξ by omega)⟩

theorem foldPoint_strictMono : StrictMono (foldPoint ξ) := by
  intro i i' h
  have h' : (i : ℕ) < i' := h
  have hne : ∀ j j', foldPoint ξ j = foldPoint ξ j' → (j : ℕ) = j' := fun j j' e ↦ by
    have e₁ := congrArg (fun x : foldCurve.Point ξ ↦ (x.idx : ℕ)) e
    have e₂ := congrArg (fun x : foldCurve.Point ξ ↦ (x.vtx : ℕ)) e
    have := j.isLt
    have := j'.isLt
    unfold foldPoint at e₁ e₂
    split_ifs at e₁ e₂ <;> simp at e₁ e₂ <;> omega
  refine lt_of_le_of_ne ?_ fun e ↦ h'.ne (hne _ _ e)
  have := i'.isLt
  by_cases h₁ : (i : ℕ) < foldSize ξ <;> by_cases h₂ : (i' : ℕ) < foldSize ξ <;>
    rw [Curve.Point.le_iff]
  · rw [show foldPoint ξ i = _ from dif_pos h₁, show foldPoint ξ i' = _ from dif_pos h₂]
    exact Or.inr ⟨rfl, (show (i : ℕ) ≤ i' from h'.le)⟩
  · rw [show foldPoint ξ i = _ from dif_pos h₁, show foldPoint ξ i' = _ from dif_neg h₂]
    exact Or.inl (show 0 < 1 from Nat.zero_lt_one)
  · omega
  · rw [show foldPoint ξ i = _ from dif_neg h₁, show foldPoint ξ i' = _ from dif_neg h₂]
    exact Or.inr ⟨rfl, (show foldSize ξ + foldSize ξ - 1 - i' ≤ foldSize ξ + foldSize ξ - 1 - i by
      omega)⟩

theorem foldPoint_surjective : Function.Surjective (foldPoint ξ) := by
  rintro ⟨t, z, hz⟩
  have hz' : (z : ℕ) < foldSize ξ := (apply_eq_zero_iff ξ z).1 hz
  change Fin 2 at t
  match t with
  | 0 =>
    refine ⟨⟨z, by omega⟩, ?_⟩
    rw [foldPoint, dif_pos hz']
  | 1 =>
    refine ⟨⟨foldSize ξ + foldSize ξ - 1 - z, by omega⟩, ?_⟩
    rw [foldPoint, dif_neg (show ¬ (foldSize ξ + foldSize ξ - 1 - z < foldSize ξ) by omega)]
    exact Curve.Point.ext rfl (Fin.ext (show foldSize ξ + foldSize ξ - 1 -
      (foldSize ξ + foldSize ξ - 1 - z) = z by omega))

theorem card_foldCurve : foldCurve.card ξ = foldSize ξ + foldSize ξ := by
  rw [Curve.card, ← Fintype.card_congr
    ((foldPoint_strictMono ξ).orderIsoOfSurjective _ (foldPoint_surjective ξ)).toEquiv,
    Fintype.card_fin]

theorem enum_foldCurve (i : Fin (foldSize ξ + foldSize ξ)) :
    foldCurve.enum ξ (Fin.cast (card_foldCurve ξ).symm i) = foldPoint ξ i := by
  have h : (Fin.castOrderIso (card_foldCurve ξ).symm).trans (foldCurve.enum ξ) =
      (foldPoint_strictMono ξ).orderIsoOfSurjective _ (foldPoint_surjective ξ) :=
    Subsingleton.elim _ _
  exact congrArg (fun e ↦ e i) h

theorem cellBelow_eq_some_iff {z : ℕ} {i : Fin l.len} :
    cellBelow l z = some i ↔ (i : ℕ) + 1 = z := by
  unfold cellBelow
  have := i.isLt
  split_ifs with h
  · rw [Option.some.injEq, Fin.ext_iff]
    simp only
    omega
  · simp only [false_iff]
    omega

/-- **The fold of the line**: cell `j` up to the middle goes to the cell `j - 1`, cell `j` beyond it
to the cell `2 K - j - 1`. -/
theorem afterValue_foldCurve_iff (j : ℕ) (c c' : Fin 1) (i : Fin l.len) :
    foldCurve.afterValue ξ j c = some (c', i) ↔
      ((i : ℕ) + 1 = j ∧ j ≤ foldSize ξ) ∨
        (foldSize ξ < j ∧ j + i + 1 = foldSize ξ + foldSize ξ) := by
  have hc : c' = c := Subsingleton.elim _ _
  unfold Curve.afterValue
  by_cases h : 1 ≤ j ∧ j ≤ foldCurve.card ξ
  · rw [dif_pos h]
    have hK := card_foldCurve ξ
    have he : foldCurve.enum ξ ⟨j - 1, by omega⟩ = foldPoint ξ ⟨j - 1, by omega⟩ :=
      enum_foldCurve ξ ⟨j - 1, by omega⟩
    simp only [he]
    have key : ∀ z : ℕ, ((cellBelow l z).bind fun i' ↦
        ((𝟙 (SegalGamma.mk 1) : SegalGamma.mk 1 ⟶ _).toFun c).map fun d ↦ (d, i')) =
          some (c', i) ↔ (i : ℕ) + 1 = z := fun z ↦ by
      rw [← cellBelow_eq_some_iff]
      show ((cellBelow l z).bind fun i' ↦ (some c).map fun d ↦ (d, i')) = _ ↔ _
      cases cellBelow l z <;> simp [hc]
    refine (key _).trans ?_
    by_cases h₁ : j - 1 < foldSize ξ
    · rw [show foldPoint ξ ⟨j - 1, by omega⟩ = _ from dif_pos h₁]
      show (i : ℕ) + 1 = j - 1 + 1 ↔ _
      omega
    · rw [show foldPoint ξ ⟨j - 1, by omega⟩ = _ from dif_neg h₁]
      show (i : ℕ) + 1 = foldSize ξ + foldSize ξ - 1 - (j - 1) ↔ _
      omega
  · rw [dif_neg h]
    rw [card_foldCurve] at h
    exact iff_of_false nofun (by omega)

theorem linePos_foldCurve_le {ξ' : l' ⟶ ⦋1⦌} {ξ : l ⟶ ⦋1⦌} (f : l' ⟶ l) (hf : f ≫ ξ = ξ')
    (j : ℕ) : foldCurve.linePos f hf j ≤ foldSize ξ ↔ j ≤ foldSize ξ' := by
  unfold Curve.linePos
  have hK := card_foldCurve ξ
  have hK' := card_foldCurve ξ'
  split_ifs with h h₀
  · obtain ⟨k, hk⟩ := foldPoint_surjective ξ
      (Curve.Point.map f hf (foldCurve.enum ξ' ⟨j - 1, by omega⟩))
    have e : ((foldCurve.enum ξ).symm
        (Curve.Point.map f hf (foldCurve.enum ξ' ⟨j - 1, by omega⟩)) : ℕ) = k := by
      rw [← hk, ← enum_foldCurve ξ k, OrderIso.symm_apply_apply]
      rfl
    rw [e]
    have h₁ := congrArg (fun x : foldCurve.Point ξ ↦ (x.idx : ℕ)) hk
    have he : foldCurve.enum ξ' ⟨j - 1, by omega⟩ = foldPoint ξ' ⟨j - 1, by omega⟩ :=
      enum_foldCurve ξ' ⟨j - 1, by omega⟩
    rw [he] at h₁
    have h₂ : ∀ (ζ : l ⟶ ⦋1⦌) (i : Fin (foldSize ζ + foldSize ζ)),
        ((foldPoint ζ i).idx : ℕ) = if (i : ℕ) < foldSize ζ then 0 else 1 := fun ζ i ↦ by
      unfold foldPoint
      split_ifs <;> rfl
    have h₃ : ((foldPoint ξ' ⟨j - 1, by omega⟩).idx : ℕ) =
        if j - 1 < foldSize ξ' then 0 else 1 := by
      unfold foldPoint
      split_ifs <;> rfl
    rw [show ((Curve.Point.map f hf (foldPoint ξ' ⟨j - 1, by omega⟩)).idx : ℕ) =
      (foldPoint ξ' ⟨j - 1, by omega⟩).idx from rfl, h₂, h₃] at h₁
    split_ifs at h₁ <;> omega
  · simp [h₀]
  · omega

/-- **Maps over `[1]` keep the sides of the line of the fold**, up to the middle cell. -/
theorem covers_lineMap_foldCurve {ξ' : l' ⟶ ⦋1⦌} {ξ : l ⟶ ⦋1⦌} (f : l' ⟶ l) (hf : f ≫ ξ = ξ')
    {i : Fin (foldCurve.lineObj ξ').len} {j : Fin (foldCurve.lineObj ξ).len}
    (h : SegalGamma.Covers (foldCurve.lineMap f hf) i j) :
    ((j : ℕ) ≤ foldSize ξ → (i : ℕ) ≤ foldSize ξ') ∧
      (foldSize ξ ≤ (j : ℕ) → foldSize ξ' ≤ (i : ℕ)) := by
  obtain ⟨h₁, h₂⟩ := h
  rw [Curve.lineMap_apply, Fin.val_castSucc] at h₁
  rw [Curve.lineMap_apply, Fin.val_succ] at h₂
  refine ⟨fun hj ↦ (linePos_foldCurve_le f hf i).1 (by omega), fun hj ↦ ?_⟩
  by_contra hi
  have := (linePos_foldCurve_le f hf ((i : ℕ) + 1)).2 (by omega)
  omega

variable {m : ℕ} {k k₀ : MultiSimplex m} {p p' : SegalGamma} {A : SimplexCategory}
  {C : Curve p p' A} (hC : C.IsValid) {r : k ⟶ k₀} {y : Fin m} {a : k y ⟶ A}

include hC in
/-- The cells of a curve with others fold naturally, cell by cell. -/
theorem folds_naturality {g' g : Over k} (f : g' ⟶ g) (c : Fin p.card)
    (j : MultiSimplex.Cell ((piOver (rideFamily C r y a)).obj g).left) (d : Fin p'.card)
    (t' : MultiSimplex.Cell g'.left) :
    (∃ j' : MultiSimplex.Cell ((piOver (rideFamily C r y a)).obj g').left,
        (∀ i, SegalGamma.Covers (((piOver (rideFamily C r y a)).map f).left i) (j' i) (j i)) ∧
          Folds C r y a g' c j' (d, t')) ↔
      ∃ t, Folds C r y a g c j (d, t) ∧ ∀ i, SegalGamma.Covers (f.left i) (t' i) (t i) := by
  have h := congrArg (fun u ↦ u.toFun (finProdFinEquiv (c, finPiFinEquiv j)) =
    some (finProdFinEquiv (d, finPiFinEquiv t'))) (rideFoldMap_naturality C r y a hC f)
  change ((((levelIndex p m).map _).toFun _).bind (rideFoldMap C r y a g').toFun = _) =
    (((rideFoldMap C r y a g).toFun _).bind ((levelIndex p' m).map _).toFun = _) at h
  constructor
  · rintro ⟨j', hj, hf⟩
    obtain ⟨z, hz, hz'⟩ := Option.bind_eq_some_iff.1 (h.mp (Option.bind_eq_some_iff.2
      ⟨_, (levelIndex_map_eq_some_iff _ _ _ _ _).2 ⟨rfl, hj⟩,
        (rideFoldMap_eq_some_iff C r y a g' c j' (d, t')).2 hf⟩))
    obtain ⟨⟨d₀, w⟩, rfl⟩ := finProdFinEquiv.surjective z
    obtain ⟨t, rfl⟩ := finPiFinEquiv.surjective w
    obtain ⟨rfl, ht⟩ := (levelIndex_map_eq_some_iff _ _ _ _ _).1 hz'
    exact ⟨t, (rideFoldMap_eq_some_iff C r y a g c j (d, t)).1 hz, ht⟩
  · rintro ⟨t, hf, ht⟩
    obtain ⟨z, hz, hz'⟩ := Option.bind_eq_some_iff.1 (h.mpr (Option.bind_eq_some_iff.2
      ⟨_, (rideFoldMap_eq_some_iff C r y a g c j (d, t)).2 hf,
        (levelIndex_map_eq_some_iff _ _ _ _ _).2 ⟨rfl, ht⟩⟩))
    obtain ⟨⟨c', w⟩, rfl⟩ := finProdFinEquiv.surjective z
    obtain ⟨j', rfl⟩ := finPiFinEquiv.surjective w
    obtain ⟨rfl, hj⟩ := (levelIndex_map_eq_some_iff _ _ _ _ _).1 hz
    exact ⟨j', hj, (rideFoldMap_eq_some_iff C r y a g' c' j' (d, t')).1 hz'⟩

end Canon.Planar
