import Canon.Bridge.Proofs.HigherCat.PointedMorita.Planar.Ride

/-!
# Deleting visits which go to the base point

When a curve `D` is obtained from a valid curve `C` by deleting visits whose tags send everything
to the base point, the lifts of `D` include into those of `C` naturally, every kept cell of a line
of `D` is a single cell of the line of `C`, and the inclusion carries the fold of `D` to that of
`C`.

## Main definitions and results

* `Canon.Planar.Curve.Deletes`, `Canon.Planar.Curve.Deletes.incl`
* `Canon.Planar.Curve.Deletes.exists_covers_incl_iff`, `Canon.Planar.Curve.Deletes.incl_succ`
-/

open CategoryTheory Opposite Simplicial

noncomputable section

namespace Canon.Planar.Curve

variable {p p' : SegalGamma} {A : SimplexCategory} {l l' : SimplexCategory}

/-- A cell after a lift of a visit with the zero tag goes to the base point. -/
theorem afterValue_eq_none_of_prev (C : Curve p p' A) (ξ : l ⟶ A) {j : ℕ} (c : Fin p.card)
    (h : 1 ≤ j ∧ j ≤ C.card ξ)
    (hz : ∀ c, (C.visit (C.enum ξ ⟨j - 1, by omega⟩).idx).tag.toFun c = none) :
    C.afterValue ξ j c = none := by
  rw [afterValue, dif_pos h]
  simp only [hz c, Option.map_none, Option.bind_fun_none]

/-- A cell before a lift of a visit with the zero tag goes to the base point. -/
theorem afterValue_eq_none_of_next {C : Curve p p' A} (hC : C.IsValid) (ξ : l ⟶ A)
    (i : Fin (C.card ξ)) (c : Fin p.card)
    (hz : ∀ c, (C.visit (C.enum ξ i).idx).tag.toFun c = none) :
    C.afterValue ξ i c = none := by
  by_cases hp : ∃ h : 1 ≤ (i : ℕ),
      (C.enum ξ ⟨(i : ℕ) - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩).idx = (C.enum ξ i).idx
  · obtain ⟨h, he⟩ := hp
    exact afterValue_eq_none_of_prev C ξ c ⟨h, i.isLt.le⟩ (by rw [he]; exact hz)
  · have hb : C.before ξ ((C.enum ξ i).idx : ℕ) = i := by
      refine le_antisymm ?_ ?_
      · by_contra hh
        exact lt_irrefl _ ((C.lt_before_iff ξ _ i).1 (not_le.1 hh))
      · by_contra hh
        have h₁ : 1 ≤ (i : ℕ) := by omega
        have h₂ : ¬((C.enum ξ ⟨(i : ℕ) - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩).idx : ℕ) <
            (C.enum ξ i).idx := fun h => by
          have h₃ := (C.lt_before_iff ξ _ ⟨(i : ℕ) - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩).2 h
          simp only at h₃
          omega
        rcases (Point.le_iff _ _).1 ((C.enum ξ).monotone
          (show (⟨(i : ℕ) - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩ : Fin (C.card ξ)) ≤ i from
            Fin.le_def.2 (Nat.sub_le _ _))) with h | ⟨h, -⟩
        · exact h₂ h
        · exact hp ⟨h₁, h⟩
    have := afterValue_before hC ξ c (C.enum ξ i).idx
    rw [hb] at this
    rw [this, gapValue]
    simp only [hz c, Option.map_none, Option.bind_fun_none]

/-- `D` is obtained from `C` by deleting visits whose tags send everything to the base point. -/
structure Deletes (D C : Curve p p' A) where
  /-- The visit of `C` which is a visit of `D`. -/
  keep : Fin D.length → Fin C.length
  /-- The order is kept. -/
  strictMono : StrictMono keep
  /-- The visits are kept. -/
  visit_eq : ∀ t, C.visit (keep t) = D.visit t
  /-- The other visits go to the base point. -/
  killed : ∀ s, (∀ t, keep t ≠ s) → ∀ c, (C.visit s).tag.toFun c = none

namespace Deletes

variable {D C : Curve p p' A} (P : Deletes D C)

/-- A lift of a kept visit. -/
def toPoint {ξ : l ⟶ A} (x : D.Point ξ) : C.Point ξ :=
  ⟨P.keep x.idx, x.vtx, by rw [P.visit_eq]; exact x.over⟩

theorem toPoint_strictMono {ξ : l ⟶ A} : StrictMono (P.toPoint (ξ := ξ)) := by
  intro x y h
  obtain ⟨hle, hne⟩ := lt_iff_le_and_ne.1 h
  refine lt_of_le_of_ne ((Point.le_iff _ _).2 ?_) fun e => hne ?_
  · rcases (Point.le_iff _ _).1 hle with h₁ | ⟨h₁, h₂⟩
    · exact Or.inl (P.strictMono (Fin.lt_def.2 h₁))
    · refine Or.inr ⟨congrArg P.keep h₁, ?_⟩
      show if (C.visit (P.keep x.idx)).up then x.vtx ≤ y.vtx else y.vtx ≤ x.vtx
      rw [P.visit_eq]
      exact h₂
  · exact Point.ext (P.strictMono.injective (congrArg Point.idx e :)) (congrArg Point.vtx e :)

/-- The position of a lift of `D` on the line of `C`, extended by the end points. -/
def pos (ξ : l ⟶ A) (j : ℕ) : ℕ :=
  if h : 1 ≤ j ∧ j ≤ D.card ξ then
    ((C.enum ξ).symm (P.toPoint (D.enum ξ ⟨j - 1, by omega⟩)) : ℕ) + 1
  else if j = 0 then 0 else C.card ξ + 1

theorem pos_zero (ξ : l ⟶ A) : P.pos ξ 0 = 0 := by
  simp [pos]

theorem pos_le (ξ : l ⟶ A) (j : ℕ) : P.pos ξ j ≤ C.card ξ + 1 := by
  unfold pos
  split_ifs <;> omega

theorem pos_lt (ξ : l ⟶ A) {i j : ℕ} (h : i < j) (hj : j ≤ D.card ξ + 1) :
    P.pos ξ i < P.pos ξ j := by
  unfold pos
  split_ifs <;> try omega
  exact Nat.add_lt_add_right (Fin.lt_def.1 ((C.enum ξ).symm.strictMono
    (P.toPoint_strictMono ((D.enum ξ).strictMono (Fin.lt_def.2 (show i - 1 < j - 1 by omega)))))) 1

/-- The inclusion of the line of `D` into that of `C`. -/
def incl (ξ : l ⟶ A) : D.lineObj ξ ⟶ C.lineObj ξ :=
  SimplexCategory.Hom.mk
    { toFun := fun j => ⟨P.pos ξ j, Nat.lt_succ_of_le (P.pos_le ξ j)⟩
      monotone' := fun i j h => Fin.le_def.2 (by
        rcases (Fin.le_def.1 h).lt_or_eq with hlt | heq
        · exact (P.pos_lt ξ hlt (Nat.lt_succ_iff.1 j.isLt)).le
        · rw [Fin.ext heq]) }

theorem incl_naturality {ξ' : l' ⟶ A} {ξ : l ⟶ A} (f : l' ⟶ l) (hf : f ≫ ξ = ξ') :
    P.incl ξ' ≫ C.lineMap f hf = D.lineMap f hf ≫ P.incl ξ := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => Fin.ext ?_))
  show C.linePos f hf (P.pos ξ' j) = P.pos ξ (D.linePos f hf j)
  unfold linePos pos
  by_cases h : 1 ≤ (j : ℕ) ∧ (j : ℕ) ≤ D.card ξ'
  · simp only [dif_pos h]
    rw [dif_pos ⟨Nat.le_add_left _ _, Nat.succ_le_of_lt (Fin.isLt _)⟩]
    rw [dif_pos (show 1 ≤ ((D.enum ξ).symm (Point.map f hf (D.enum ξ' ⟨(j : ℕ) - 1, by omega⟩)) : ℕ)
        + 1 ∧ _ from ⟨Nat.le_add_left _ _, Nat.succ_le_of_lt (Fin.isLt _)⟩)]
    refine congrArg (fun x : C.Point ξ => ((C.enum ξ).symm x : ℕ) + 1) ?_
    simp only [Nat.add_sub_cancel, Fin.eta, OrderIso.apply_symm_apply]
    rfl
  · simp only [dif_neg h]
    by_cases h0 : (j : ℕ) = 0
    · simp [h0]
    · simp only [if_neg h0]
      rw [dif_neg (by omega), if_neg (by omega), dif_neg (by omega), if_neg (by omega)]

/-- The lifts between two kept ones go to the base point. -/
theorem killed_of_between (ξ : l ⟶ A) {I : ℕ} (hI : I ≤ D.card ξ) (i : Fin (C.card ξ))
    (h₁ : P.pos ξ I < i + 1) (h₂ : (i : ℕ) + 1 < P.pos ξ (I + 1)) :
    ∀ c, (C.visit (C.enum ξ i).idx).tag.toFun c = none := by
  refine P.killed _ fun t ht => ?_
  let x : D.Point ξ := ⟨t, (C.enum ξ i).vtx, by rw [← P.visit_eq, ht]; exact (C.enum ξ i).over⟩
  have hx : P.toPoint x = C.enum ξ i := Point.ext ht rfl
  let J := (D.enum ξ).symm x
  have hp : P.pos ξ ((J : ℕ) + 1) = (i : ℕ) + 1 := by
    unfold pos
    rw [dif_pos ⟨Nat.le_add_left _ _, J.isLt⟩]
    simp only [Nat.add_sub_cancel, Fin.eta, J, OrderIso.apply_symm_apply, hx,
      OrderIso.symm_apply_apply]
  rcases Nat.lt_or_ge I ((J : ℕ) + 1) with h | h
  · rcases Nat.lt_or_ge (I + 1) ((J : ℕ) + 1) with h' | h'
    · have := P.pos_lt ξ h' (by have := J.isLt; omega)
      omega
    · rw [show (J : ℕ) + 1 = I + 1 by omega] at hp
      omega
  · rcases h.lt_or_eq with h' | h'
    · have := P.pos_lt ξ h' (by omega)
      omega
    · rw [h'] at hp
      omega

theorem afterValue_pos (ξ : l ⟶ A) {I : ℕ} (hI : I ≤ D.card ξ) (c : Fin p.card) :
    D.afterValue ξ I c = C.afterValue ξ (P.pos ξ I) c := by
  unfold pos afterValue
  by_cases h : 1 ≤ I ∧ I ≤ D.card ξ
  · simp only [dif_pos h]
    rw [dif_pos ⟨Nat.le_add_left _ _, Nat.succ_le_of_lt (Fin.isLt _)⟩]
    simp only [Nat.add_sub_cancel, Fin.eta, OrderIso.apply_symm_apply, toPoint, P.visit_eq]
  · simp only [dif_neg h]
    rw [if_pos (by omega), dif_neg (by omega)]

theorem afterValue_of_covers (hC : C.IsValid) (ξ : l ⟶ A) {I J : ℕ} (hI : I ≤ D.card ξ)
    (h₁ : P.pos ξ I ≤ J) (h₂ : J < P.pos ξ (I + 1)) (c : Fin p.card) :
    C.afterValue ξ J c = D.afterValue ξ I c := by
  rw [P.afterValue_pos ξ hI]
  rcases h₁.lt_or_eq with h | h
  · have hle := P.pos_le ξ (I + 1)
    have hJ : C.afterValue ξ J c = none :=
      afterValue_eq_none_of_prev C ξ c ⟨by omega, by omega⟩
        (P.killed_of_between ξ hI ⟨J - 1, by omega⟩ (by simp only; omega) (by simp only; omega))
    rw [hJ]
    exact (afterValue_eq_none_of_next hC ξ ⟨P.pos ξ I, by omega⟩ c
      (P.killed_of_between ξ hI _ (by simp only; omega) (by simp only; omega))).symm
  · rw [h]

/-- The inclusion carries the fold of `D` to that of `C`. -/
theorem exists_covers_incl_iff (hC : C.IsValid) (ξ : l ⟶ A) (c : Fin p.card)
    (j : Fin (C.lineObj ξ).len) (v : Fin p'.card × Fin l.len) :
    (∃ i : Fin (D.lineObj ξ).len, SegalGamma.Covers (P.incl ξ) i j ∧
        D.afterValue ξ i c = some v) ↔ C.afterValue ξ j c = some v := by
  constructor
  · rintro ⟨i, ⟨h₁, h₂⟩, h⟩
    rw [← h]
    exact P.afterValue_of_covers hC ξ (Nat.lt_succ_iff.1 i.isLt) h₁ h₂ c
  · intro h
    obtain ⟨i, -, -, hi⟩ := SegalGamma.exists_covers_of_between (P.incl ξ) j _ 0 (Fin.last _)
      (Nat.zero_add _).symm (by show P.pos ξ 0 ≤ _; rw [P.pos_zero]; exact Nat.zero_le _) (by
        show (j : ℕ) < P.pos ξ (D.card ξ + 1)
        unfold pos
        rw [dif_neg (by omega), if_neg (by omega)]
        exact j.isLt)
    refine ⟨i, hi, ?_⟩
    rw [← h]
    exact (P.afterValue_of_covers hC ξ (Nat.lt_succ_iff.1 i.isLt) hi.1 hi.2 c).symm

/-- A kept cell of `D` is a single cell of `C`. -/
theorem incl_succ (hC : C.IsValid) (ξ : l ⟶ A) (i : Fin (D.lineObj ξ).len) {c : Fin p.card}
    {v : Fin p'.card × Fin l.len} (h : D.afterValue ξ i c = some v) :
    ((P.incl ξ).toOrderHom i.succ : ℕ) = (P.incl ξ).toOrderHom i.castSucc + 1 := by
  show P.pos ξ ((i : ℕ) + 1) = P.pos ξ i + 1
  have hi : (i : ℕ) ≤ D.card ξ := Nat.lt_succ_iff.1 i.isLt
  have h₁ := P.pos_lt ξ (show (i : ℕ) < i + 1 by omega) (by omega)
  by_contra hne
  have hle := P.pos_le ξ ((i : ℕ) + 1)
  rw [P.afterValue_pos ξ hi, afterValue_eq_none_of_next hC ξ ⟨P.pos ξ i, by omega⟩ c
    (P.killed_of_between ξ hi _ (by simp only; omega) (by simp only; omega))] at h
  cases h

end Deletes

end Canon.Planar.Curve
