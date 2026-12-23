import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsFoldLine
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Planar.Shapes
import Mathlib.AlgebraicTopology.SimplexCategory.Rev

/-!
# The line of a reversed fold

The cup, down and up at the vertex `1`, is the fold with the simplices and the line itself
reversed: its lifts over `ξ` are those of the fold over the reversed map, in the opposite order.

## Main results

* `Canon.Planar.card_cupCurve`, `Canon.Planar.linePos_cupCurve`
* `Canon.Planar.afterValue_cupCurve_iff`
-/

open CategoryTheory Opposite Simplicial

noncomputable section

namespace Canon.Planar

/-- The curve of a reversed fold: down at the vertex `1` and up at it again. -/
abbrev cupCurve : Curve (SegalGamma.mk 1) (SegalGamma.mk 1) ⦋1⦌ := Curve.cup (𝟙 _)

variable {l l' : SimplexCategory} (ξ : l ⟶ ⦋1⦌)

/-- The number of vertices over `1`, as that of vertices over `0` of the reversed map. -/
abbrev cupSize : ℕ := foldSize (l := SimplexCategory.rev.obj l) (SimplexCategory.rev.map ξ)

theorem cupSize_le : cupSize ξ ≤ l.len + 1 := foldSize_le _

theorem visit_cupCurve (t : Fin cupCurve.length) :
    (cupCurve.visit t).vertex = 1 ∧ ((cupCurve.visit t).up = true ↔ (t : ℕ) = 1) := by
  match t with
  | ⟨0, _⟩ => exact ⟨rfl, iff_of_false Bool.false_ne_true Nat.zero_ne_one⟩
  | ⟨1, _⟩ => exact ⟨rfl, iff_of_true rfl rfl⟩

theorem apply_eq_one_iff (z : Fin (l.len + 1)) :
    ξ.toOrderHom z = 1 ↔ l.len < (z : ℕ) + cupSize ξ := by
  have h := apply_eq_zero_iff (l := SimplexCategory.rev.obj l) (SimplexCategory.rev.map ξ) z.rev
  have hz := z.isLt
  change _ ↔ l.len + 1 - ((z : ℕ) + 1) < cupSize ξ at h
  rw [Fin.ext_iff]
  refine Iff.trans (Iff.trans ?_ h) (by omega)
  rw [Fin.ext_iff]
  show _ ↔ ((SimplexCategory.rev.map ξ).toOrderHom z.rev : ℕ) = 0
  have e : ((SimplexCategory.rev.map ξ).toOrderHom z.rev : ℕ) =
      1 + 1 - ((ξ.toOrderHom z.rev.rev : ℕ) + 1) := rfl
  rw [Fin.rev_rev] at e
  rw [e]
  have : (ξ.toOrderHom z : ℕ) < 2 := (ξ.toOrderHom z).isLt
  show _ = (1 : ℕ) ↔ _
  omega

/-- The lifts of the cup: down through the vertices over `1` and up again. -/
def cupPoint (i : Fin (cupSize ξ + cupSize ξ)) : cupCurve.Point ξ :=
  if h : (i : ℕ) < cupSize ξ then
    ⟨(0 : Fin 2), ⟨l.len - i, by omega⟩, (apply_eq_one_iff ξ _).2
      (show l.len < l.len - i + cupSize ξ by have := cupSize_le ξ; omega)⟩
  else
    ⟨(1 : Fin 2), ⟨l.len + i + 1 - (cupSize ξ + cupSize ξ), by have := cupSize_le ξ; omega⟩,
      (apply_eq_one_iff ξ _).2 (show l.len < l.len + i + 1 - (cupSize ξ + cupSize ξ) + cupSize ξ by
        have := cupSize_le ξ; omega)⟩

/-- The visit and the vertex of a lift of the cup. -/
theorem cupPoint_val (i : Fin (cupSize ξ + cupSize ξ)) :
    ((i : ℕ) < cupSize ξ ∧ ((cupPoint ξ i).idx : ℕ) = 0 ∧
        ((cupPoint ξ i).vtx : ℕ) + i = l.len) ∨
      (cupSize ξ ≤ i ∧ ((cupPoint ξ i).idx : ℕ) = 1 ∧
        ((cupPoint ξ i).vtx : ℕ) + (cupSize ξ + cupSize ξ) = l.len + i + 1) := by
  have := cupSize_le ξ
  unfold cupPoint
  split_ifs with h
  · exact Or.inl ⟨h, rfl, show l.len - i + i = l.len by omega⟩
  · exact Or.inr ⟨by omega, rfl, show l.len + i + 1 - (cupSize ξ + cupSize ξ) +
      (cupSize ξ + cupSize ξ) = l.len + i + 1 by omega⟩

theorem cupPoint_strictMono : StrictMono (cupPoint ξ) := by
  intro i i' h
  have h' : (i : ℕ) < i' := h
  have hi := cupPoint_val ξ i
  have hi' := cupPoint_val ξ i'
  refine lt_of_le_of_ne ?_ fun e ↦ ?_
  · rw [Curve.Point.le_iff]
    rcases hi with ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> rcases hi' with ⟨a', b', c'⟩ | ⟨a', b', c'⟩
    · refine Or.inr ⟨Fin.ext (b.trans b'.symm), ?_⟩
      rw [if_neg fun hu ↦ by have := (visit_cupCurve _).2.1 hu; omega, Fin.le_def]
      omega
    · exact Or.inl (by omega)
    · omega
    · refine Or.inr ⟨Fin.ext (b.trans b'.symm), ?_⟩
      rw [if_pos ((visit_cupCurve _).2.2 b), Fin.le_def]
      omega
  · rw [e] at hi
    omega

theorem cupPoint_surjective : Function.Surjective (cupPoint ξ) := by
  intro x
  have hz := (apply_eq_one_iff ξ x.vtx).1 (x.over.trans (visit_cupCurve x.idx).1)
  have hx : (x.vtx : ℕ) < l.len + 1 := x.vtx.isLt
  have ht : (x.idx : ℕ) < 2 := x.idx.isLt
  rcases Nat.eq_zero_or_pos (x.idx : ℕ) with h0 | h1
  · refine ⟨⟨l.len - x.vtx, by omega⟩, ?_⟩
    have hp := cupPoint_val ξ ⟨l.len - x.vtx, by omega⟩
    exact Curve.Point.ext (Fin.ext (by simp only at hp ⊢; omega))
      (Fin.ext (by simp only at hp ⊢; omega))
  · refine ⟨⟨cupSize ξ + cupSize ξ + x.vtx - l.len - 1, by omega⟩, ?_⟩
    have hp := cupPoint_val ξ ⟨cupSize ξ + cupSize ξ + x.vtx - l.len - 1, by omega⟩
    exact Curve.Point.ext (Fin.ext (by simp only at hp ⊢; omega))
      (Fin.ext (by simp only at hp ⊢; omega))

theorem card_cupCurve : cupCurve.card ξ = cupSize ξ + cupSize ξ := by
  rw [Curve.card, ← Fintype.card_congr
    ((cupPoint_strictMono ξ).orderIsoOfSurjective _ (cupPoint_surjective ξ)).toEquiv,
    Fintype.card_fin]

theorem enum_cupCurve (i : Fin (cupSize ξ + cupSize ξ)) :
    cupCurve.enum ξ (Fin.cast (card_cupCurve ξ).symm i) = cupPoint ξ i := by
  have h : (Fin.castOrderIso (card_cupCurve ξ).symm).trans (cupCurve.enum ξ) =
      (cupPoint_strictMono ξ).orderIsoOfSurjective _ (cupPoint_surjective ξ) :=
    Subsingleton.elim _ _
  exact congrArg (fun e ↦ e i) h

/-- The lifts of the cup are those of the fold over the reversed map, in the opposite order. -/
theorem foldPoint_rev (i : Fin (cupSize ξ + cupSize ξ)) :
    ((foldPoint (SimplexCategory.rev.map ξ) i.rev).idx : ℕ) + (cupPoint ξ i).idx = 1 ∧
      ((foldPoint (SimplexCategory.rev.map ξ) i.rev).vtx : ℕ) + (cupPoint ξ i).vtx = l.len := by
  have h := cupPoint_val ξ i
  have hi := i.isLt
  have hK : foldSize (SimplexCategory.rev.map ξ) = cupSize ξ := rfl
  have hr : (i.rev : ℕ) = cupSize ξ + cupSize ξ - (i + 1) := Fin.val_rev i
  unfold foldPoint
  split_ifs with hlt
  · show 0 + _ = 1 ∧ (i.rev : ℕ) + _ = l.len
    omega
  · show 1 + _ = 1 ∧ cupSize ξ + cupSize ξ - 1 - (i.rev : ℕ) + _ = l.len
    omega

/-- **Maps of lines of the cup are those of the fold over the reversed maps, read backwards.** -/
theorem linePos_cupCurve {ξ' : l' ⟶ ⦋1⦌} {ξ : l ⟶ ⦋1⦌} (f : l' ⟶ l) (hf : f ≫ ξ = ξ')
    (hf' : SimplexCategory.rev.map f ≫ SimplexCategory.rev.map ξ = SimplexCategory.rev.map ξ')
    {j j' : ℕ} (hj : j + j' = cupSize ξ' + cupSize ξ' + 1) :
    cupCurve.linePos f hf j + foldCurve.linePos (SimplexCategory.rev.map f) hf' j' =
      cupSize ξ + cupSize ξ + 1 := by
  have hK : cupCurve.card ξ = cupSize ξ + cupSize ξ := card_cupCurve ξ
  have hK' : cupCurve.card ξ' = cupSize ξ' + cupSize ξ' := card_cupCurve ξ'
  have hF : foldCurve.card (SimplexCategory.rev.map ξ) = cupSize ξ + cupSize ξ := card_foldCurve _
  have hF' : foldCurve.card (SimplexCategory.rev.map ξ') = cupSize ξ' + cupSize ξ' :=
    card_foldCurve _
  have hs : foldSize (SimplexCategory.rev.map ξ) = cupSize ξ := rfl
  have hs' : foldSize (SimplexCategory.rev.map ξ') = cupSize ξ' := rfl
  unfold Curve.linePos
  by_cases h : 1 ≤ j ∧ j ≤ cupCurve.card ξ'
  · rw [dif_pos h, dif_pos (show 1 ≤ j' ∧ j' ≤ _ by omega)]
    obtain ⟨q, hq⟩ := cupPoint_surjective ξ
      (Curve.Point.map f hf (cupPoint ξ' ⟨j - 1, by omega⟩))
    have e₁ : cupCurve.enum ξ' ⟨j - 1, by omega⟩ = cupPoint ξ' ⟨j - 1, by omega⟩ :=
      enum_cupCurve ξ' ⟨j - 1, by omega⟩
    have e₂ : foldCurve.enum (SimplexCategory.rev.map ξ') ⟨j' - 1, by omega⟩ =
        foldPoint (SimplexCategory.rev.map ξ') ⟨j' - 1, by omega⟩ :=
      enum_foldCurve (SimplexCategory.rev.map ξ') ⟨j' - 1, by omega⟩
    have hrev : (⟨j' - 1, by omega⟩ : Fin (cupSize ξ' + cupSize ξ')) =
        (⟨j - 1, by omega⟩ : Fin (cupSize ξ' + cupSize ξ')).rev :=
      Fin.ext (by simp only [Fin.val_rev]; omega)
    rw [e₁, e₂, hrev]
    have hmap : Curve.Point.map (C := foldCurve) (SimplexCategory.rev.map f) hf'
        (foldPoint (SimplexCategory.rev.map ξ')
          (⟨j - 1, by omega⟩ : Fin (cupSize ξ' + cupSize ξ')).rev) =
        foldPoint (SimplexCategory.rev.map ξ) q.rev := by
      set i : Fin (cupSize ξ' + cupSize ξ') := ⟨j - 1, by omega⟩
      have a := foldPoint_rev ξ' i
      have b := foldPoint_rev ξ q
      have hidx : ((cupPoint ξ q).idx : ℕ) = (cupPoint ξ' i).idx :=
        congrArg (fun x ↦ (x.idx : ℕ)) hq
      have hvtx : ((cupPoint ξ q).vtx : ℕ) = f.toOrderHom (cupPoint ξ' i).vtx :=
        congrArg (fun x ↦ (x.vtx : ℕ)) hq
      refine Curve.Point.ext (Fin.ext (show
        ((foldPoint (SimplexCategory.rev.map ξ') i.rev).idx : ℕ) = _ by omega)) (Fin.ext ?_)
      have hz : (foldPoint (SimplexCategory.rev.map ξ') i.rev).vtx.rev = (cupPoint ξ' i).vtx :=
        Fin.ext (by
          rw [Fin.val_rev]
          show l'.len + 1 - (_ + 1) = _
          omega)
      show l.len + 1 -
        ((f.toOrderHom (foldPoint (SimplexCategory.rev.map ξ') i.rev).vtx.rev : ℕ) + 1) = _
      rw [hz]
      omega
    have hpos : ∀ {n : ℕ} {β : Type} [LinearOrder β] (e : Fin n ≃o β) (k : Fin n) (x : β),
        e k = x → (e.symm x : ℕ) = k := fun e k _ h ↦ h ▸ congrArg Fin.val (e.symm_apply_apply k)
    rw [hpos (cupCurve.enum ξ) _ _ ((enum_cupCurve ξ q).trans hq),
      hpos (foldCurve.enum (SimplexCategory.rev.map ξ)) _ _
        ((enum_foldCurve (SimplexCategory.rev.map ξ) q.rev).trans hmap.symm)]
    have := q.isLt
    simp only [Fin.val_cast, Fin.val_rev]
    omega
  · rw [dif_neg h, dif_neg (show ¬ (1 ≤ j' ∧ j' ≤ _) by omega)]
    split_ifs <;> omega

/-- **The fold of the line of the cup**: cell `j` up to the middle goes to the cell `l - j`, cell
`j` beyond it to the cell `l + j - 2 K`. -/
theorem afterValue_cupCurve_iff (j : ℕ) (c c' : Fin 1) (i : Fin l.len) :
    cupCurve.afterValue ξ j c = some (c', i) ↔
      ((i : ℕ) + j = l.len ∧ j ≤ cupSize ξ) ∨
        (cupSize ξ < j ∧ (i : ℕ) + (cupSize ξ + cupSize ξ) = l.len + j) := by
  have hc : c' = c := Subsingleton.elim _ _
  have := cupSize_le ξ
  have := i.isLt
  unfold Curve.afterValue
  by_cases h : 1 ≤ j ∧ j ≤ cupCurve.card ξ
  · rw [dif_pos h]
    have hK := card_cupCurve ξ
    have he : cupCurve.enum ξ ⟨j - 1, by omega⟩ = cupPoint ξ ⟨j - 1, by omega⟩ :=
      enum_cupCurve ξ ⟨j - 1, by omega⟩
    simp only [he]
    have htag : ∀ t, (cupCurve.visit t).tag.toFun c = some c := fun t ↦ by
      match t with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
    have key : ∀ z : ℕ, ((cellBelow l z).bind fun i' ↦
        (some c).map fun d ↦ (d, i')) = some (c', i) ↔ (i : ℕ) + 1 = z := fun z ↦ by
      rw [← cellBelow_eq_some_iff]
      cases cellBelow l z <;> simp [hc]
    rw [htag]
    refine (key _).trans ?_
    have hv := cupPoint_val ξ ⟨j - 1, by omega⟩
    simp only at hv
    split_ifs with hu
    · have := (visit_cupCurve _).2.1 hu
      omega
    · have h0 : ((cupPoint ξ ⟨j - 1, by omega⟩).idx : ℕ) ≠ 1 :=
        fun e ↦ hu ((visit_cupCurve _).2.2 e)
      omega
  · rw [dif_neg h]
    rw [card_cupCurve] at h
    exact iff_of_false nofun (by omega)

end Canon.Planar
