import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsEdgePair
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Planar.Shapes

/-!
# The two sides of a cap

Over a vertex the two directions side by side, each with the tag of its sign, have the lines of
the fold of an edge restricted to its source, and a cell of the lines goes to the copy of the
first sign up to the middle and to the other beyond it.

## Main results

* `Canon.Planar.foldCurve_eq_cap`
* `Canon.FoldGrid.folds_sideCurve_iff`
-/

open CategoryTheory Opposite Simplicial

noncomputable section

namespace Canon

namespace Planar

/-- The curve of a fold is the cap with the identity tag. -/
theorem foldCurve_eq_cap : foldCurve = Curve.cap (𝟙 (SegalGamma.mk 1)) := by
  show Curve.mk 2 _ = Curve.mk 2 _
  congr 1
  funext t
  fin_cases t <;> rfl

end Planar

namespace FoldGrid

open Planar

/-- The two directions side by side, with the tags of their signs. -/
abbrev sideCurve : Curve (SegalGamma.mk 1) (SegalGamma.mk 2) ⦋0⦌ :=
  Curve.pair true (sideTag true) (sideTag false)

/-- The two sides folded are the fold restricted to its source. -/
def sideRestricts : Curve.Restricts (sideCurve.push signFold) foldCurve
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 _) (𝟙 _) where
  under := id
  vertex_eq t := by fin_cases t <;> rfl
  up_eq t := by fin_cases t <;> rfl
  tag_eq t := by fin_cases t <;> exact SegalGamma.Hom.ext (funext fun c ↦ by fin_cases c; rfl)
  order _ _ h := Or.inl h
  cover s _ h := ⟨s, rfl, Subsingleton.elim (α := Fin 1) _ _⟩

variable {l : SimplexCategory} {ξ : l ⟶ ⦋0⦌} {j : ℕ} {c : Fin 1}

theorem card_sideCurve (ξ : l ⟶ ⦋0⦌) :
    sideCurve.card ξ = foldCurve.card (ξ ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) :=
  ((congrArg sideCurve.card (Category.comp_id ξ).symm).trans
    ((Curve.Restricts.ofPush sideCurve signFold).card_eq ξ).symm).trans (sideRestricts.card_eq ξ)

theorem idx_enum_sideCurve (ξ : l ⟶ ⦋0⦌) (i : Fin (sideCurve.card ξ)) :
    ((sideCurve.enum ξ i).idx : ℕ) =
      (foldCurve.enum _ (Fin.cast (card_sideCurve ξ) i)).idx := by
  have h₂ := (Curve.Restricts.ofPush sideCurve signFold).card_eq ξ
  let i' : Fin ((sideCurve.push signFold).card ξ) :=
    Fin.cast (((congrArg sideCurve.card (Category.comp_id ξ)).symm).trans h₂.symm) i
  have e₁ := (Curve.Restricts.ofPush sideCurve signFold).enum_eq ξ i'
  have e₂ := sideRestricts.enum_eq ξ i'
  have key : ∀ (ζ : l ⟶ ⦋0⦌) (h : ζ = ξ) (k : Fin (sideCurve.card ζ)), (k : ℕ) = i →
      ((sideCurve.enum ζ k).idx : ℕ) = (sideCurve.enum ξ i).idx := by
    rintro ζ rfl k hk
    rw [Fin.ext hk]
  refine (key _ (Category.comp_id ξ)
    (Fin.cast ((Curve.Restricts.ofPush sideCurve signFold).card_eq ξ) i') rfl).symm.trans ?_
  rw [e₁]
  refine Eq.trans ?_ (congrArg (fun x : foldCurve.Point _ ↦ (x.idx : ℕ)) e₂).symm
  rfl

/-- The copy of a cell of the two sides is that of its side. -/
theorem side_of_afterValue {d : Fin 2} {t : Fin l.len}
    (h : sideCurve.afterValue ξ j c = some (d, t)) :
    d = if j ≤ foldSize (ξ ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) then 0 else 1 := by
  unfold Curve.afterValue at h
  split_ifs at h with hj
  obtain ⟨i, -, hi⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨e, he, h'⟩ := Option.map_eq_some_iff.1 hi
  obtain ⟨rfl, -⟩ := Prod.ext_iff.1 h'
  have hidx := idx_enum_sideCurve ξ ⟨j - 1, by omega⟩
  have hK := card_foldCurve (ξ ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
  have hcard := card_sideCurve ξ
  have hf := enum_foldCurve (ξ ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) ⟨j - 1, by omega⟩
  rw [show Fin.cast (card_sideCurve ξ) ⟨j - 1, _⟩ = Fin.cast hK.symm ⟨j - 1, by omega⟩ from rfl,
    hf] at hidx
  generalize sideCurve.enum ξ ⟨j - 1, _⟩ = x at he hidx
  obtain ⟨⟨v, hv⟩, z, hz⟩ := x
  change v = _ at hidx
  unfold foldPoint at hidx
  by_cases hle : j - 1 < foldSize (ξ ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
  · rw [dif_pos hle] at hidx
    simp only [Fin.val_zero] at hidx
    subst hidx
    rw [if_pos (by omega)]
    exact (Option.some.inj he).symm
  · rw [dif_neg hle] at hidx
    change v = 1 at hidx
    subst hidx
    rw [if_neg (by omega)]
    exact (Option.some.inj he).symm

/-- **The values of the two sides**: those of the fold, in the copy of the side. -/
theorem afterValue_sideCurve_iff {d : Fin 2} {t : Fin l.len} :
    sideCurve.afterValue ξ j c = some (d, t) ↔
      foldCurve.afterValue (ξ ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) j c = some ((0 : Fin 1), t) ∧
        d = if j ≤ foldSize (ξ ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) then 0 else 1 := by
  have h₂ : (sideCurve.push signFold).afterValue ξ j c =
      (sideCurve.afterValue ξ j c).map fun d ↦ ((0 : Fin 1), d.2) := by
    rw [(Curve.Restricts.ofPush sideCurve signFold).afterValue_eq, Category.comp_id]
    cases hv : sideCurve.afterValue ξ j c with
    | none => exact (congrArg (Option.bind · _) hv).trans rfl
    | some w => exact (congrArg (Option.bind · _) hv).trans rfl
  have h₁ : (sideCurve.push signFold).afterValue ξ j c =
      foldCurve.afterValue (ξ ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) j c := by
    rw [sideRestricts.afterValue_eq]
    cases hv : foldCurve.afterValue (ξ ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) j c with
    | none => exact (congrArg (Option.bind · _) hv).trans rfl
    | some w => exact (congrArg (Option.bind · _) hv).trans rfl
  rw [← h₁, h₂]
  refine ⟨fun h ↦ ⟨congrArg (Option.map _) h, side_of_afterValue h⟩, fun ⟨h, hd⟩ ↦ ?_⟩
  obtain ⟨⟨d', t'⟩, h', e⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨-, rfl⟩ := Prod.ext_iff.1 e
  rw [h', hd, side_of_afterValue h']

variable {k k₀ k' : MultiSimplex 2} {r : k ⟶ k₀} {d : Fin 2} {a : k d ⟶ ⦋1⦌} {g : k' ⟶ k}
  {a' : k' d ⟶ ⦋0⦌}

/-- **A cell of the two sides folds as that of the fold, to the copy of its side.** -/
theorem folds_sideCurve_iff (sq : a' ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = g d ≫ a) (z : Over k')
    (j' : MultiSimplex.Cell ((piOver (rideFamily sideCurve (g ≫ r) d a')).obj z).left)
    (j : MultiSimplex.Cell ((piOver (rideFamily foldCurve r d a)).obj ((Over.map g).obj z)).left)
    (hj : ∀ i, (j' i : ℕ) = j i) (b : Fin 2) (t : MultiSimplex.Cell z.left) :
    Folds sideCurve (g ≫ r) d a' z (0 : Fin 1) j' (b, t) ↔
      Folds foldCurve r d a ((Over.map g).obj z) (0 : Fin 1) j ((0 : Fin 1), t) ∧
        b = if (j d : ℕ) ≤ foldSize (((Over.map g).obj z).hom d ≫ a) then 0 else 1 := by
  have hξ : (z.hom d ≫ a') ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 =
      ((Over.map g).obj z).hom d ≫ a := by
    rw [Category.assoc, sq, ← Category.assoc]
    rfl
  unfold Folds
  rw [afterValue_sideCurve_iff, hj d, hξ]
  simp only [hj]
  exact ⟨fun ⟨⟨h₁, h₃⟩, h₂⟩ ↦ ⟨⟨h₁, h₂⟩, h₃⟩, fun ⟨⟨h₁, h₂⟩, h₃⟩ ↦ ⟨⟨h₁, h₃⟩, h₂⟩⟩

/-- The lines of the two sides are those of the fold restricted to its source. -/
theorem rideOver_sideCurve (sq : a' ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = g d ≫ a) :
    rideOver sideCurve (g ≫ r) d a' =
      (Over.map g).op ⋙ rideOver foldCurve r d a := by
  have e₁ := rideOver_restricts (h := g) (r := r) (g₀ := 𝟙 k₀) (a := a) (a' := a') sideRestricts sq
    rfl
  have e₂ := rideOver_restricts (h := 𝟙 k') (r := g ≫ r) (g₀ := 𝟙 k₀) (a := a') (a' := a')
    (Curve.Restricts.ofPush sideCurve signFold)
    ((Category.comp_id _).trans (Category.id_comp _).symm) rfl
  rw [Category.comp_id] at e₁
  rw [Category.id_comp, Category.comp_id, e₁] at e₂
  simp only [Over.mapId_eq] at e₂
  exact (e₂.symm.trans rfl)

end FoldGrid

end Canon
