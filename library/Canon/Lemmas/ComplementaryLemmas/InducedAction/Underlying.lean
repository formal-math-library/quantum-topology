import Canon.Lemmas.ComplementaryLemmas.InducedAction.Fibre
import Canon.Lemmas.FurtherTheory.RelativeTensor.RightSegal
import Canon.Lemmas.InfinityCat.CoCartesianTransfer
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres

/-!
# A module in the families of an action

Let `B` act on the right module `M` over `A`, commuting with the action of `A`.  The objects of `M`
with their scalars are the families `(b₁, …, bᵢ, m, a₁, …, aⱼ)` without `bᵢ`; this is compatible
with the action of `A`, and the infinity-category underlying `M` is that of the families with
neither `bᵢ` nor `aⱼ`.

## Main results

* `ComplementaryLemmas.InducedAction.isCoCartesianEdge_underlying`
* `ComplementaryLemmas.InducedAction.exists_isEquivalence_underlying`
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat

namespace ComplementaryLemmas.InducedAction

/-- The fibres of a fibre in the other direction. -/
theorem exists_isIso_fibre_fibre {X S T : SSet.{u}} (a : X ⟶ S) (b : X ⟶ T) (s : S _⦋0⦌)
    (t : T _⦋0⦌) :
    ∃ k : (fibre ((fibre a s).ι ≫ b) t : SSet.{u}) ⟶ fibre ((fibre b t).ι ≫ a) s,
      IsIso k ∧ k ≫ (fibre ((fibre b t).ι ≫ a) s).ι ≫ (fibre b t).ι =
        (fibre ((fibre a s).ι ≫ b) t).ι ≫ (fibre a s).ι := by
  have key : ∀ {S T : SSet.{u}} (a : X ⟶ S) (b : X ⟶ T) (s : S _⦋0⦌) (t : T _⦋0⦌),
      ∃ k : (fibre ((fibre a s).ι ≫ b) t : SSet.{u}) ⟶ fibre ((fibre b t).ι ≫ a) s,
        k ≫ (fibre ((fibre b t).ι ≫ a) s).ι ≫ (fibre b t).ι =
          (fibre ((fibre a s).ι ≫ b) t).ι ≫ (fibre a s).ι := fun a b s t => by
    let k₀ := Subcomplex.lift ((fibre ((fibre a s).ι ≫ b) t).ι ≫ (fibre a s).ι)
      (range_le_fibre b t _ (by rw [Category.assoc, fibre_ι_comp]))
    refine ⟨Subcomplex.lift k₀ (range_le_fibre _ _ _ ?_), rfl⟩
    rw [← Category.assoc, Subcomplex.lift_ι, Category.assoc, fibre_ι_comp, comp_const]
  obtain ⟨k, hk⟩ := key a b s t
  obtain ⟨k', hk'⟩ := key b a t s
  refine ⟨k, ⟨k', ?_, ?_⟩, hk⟩
  · rw [← cancel_mono (fibre ((fibre a s).ι ≫ b) t).ι, ← cancel_mono (fibre a s).ι]
    simp only [Category.assoc, hk', hk, Category.id_comp]
  · rw [← cancel_mono (fibre ((fibre b t).ι ≫ a) s).ι, ← cancel_mono (fibre b t).ι]
    simp only [Category.assoc, hk', hk, Category.id_comp]

variable {A B M : SSet.{u}} {q : B ⟶ NDelta.{u} 1} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}
  (c : ActionOnModule q p r)

/-- An object of `M` as a family lies over the same scalars. -/
theorem underlying_comp : c.underlying ≫ (tensoredUnderlying q c.toLeft).ι ≫ c.toRight ≫ p =
    r ≫ p := by
  have h := congrArg (· ≫ p) c.underlying_toRight
  simpa only [Category.assoc] using h

/-- The map of `M` to the families preserves the coCartesian edges over the scalars. -/
theorem isCoCartesianEdge_underlying {e : M _⦋1⦌} (he : IsCoCartesianEdge (r ≫ p) e) :
    IsCoCartesianEdge (c.toRight ≫ p)
      ((c.underlying ≫ (tensoredUnderlying q c.toLeft).ι).app _ e) := by
  refine ((isCoCartesianFibration_fibre
    (FurtherTheory.RightTensored.isCoCartesianFibration c.isRightTensored)
    (isInvertibleEdge_left c) (NDelta.pt fun _ => ⦋0⦌)).2 _).1 ?_
  exact c.isEquivalence_underlying.isCoCartesianEdge_app (fun _ => Iso.refl _)
    (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)
    ((congrArg (fun φ => IsCoCartesianEdge φ e) (underlying_comp c)).mpr he)

/-- **The underlying infinity-category of `M`** is that of the families with neither `bᵢ` nor
`aⱼ`. -/
theorem exists_isEquivalence_underlying (hr : IsCoCartesianFibration (r ≫ p)) :
    ∃ e : (tensoredUnderlying p r : SSet.{u}) ⟶
        tensoredUnderlying q ((tensoredUnderlying p c.toRight).ι ≫ c.toLeft),
      IsEquivalence e ∧ e ≫ (tensoredUnderlying q _).ι =
        fibreMap (c.underlying ≫ (tensoredUnderlying q c.toLeft).ι) (underlying_comp c) _ := by
  have := quasicategory_nDelta_one.{u}
  have hY := (isCoCartesianFibration_fibre
    (FurtherTheory.RightTensored.isCoCartesianFibration c.isRightTensored)
    (isInvertibleEdge_left c) (NDelta.pt fun _ => ⦋0⦌)).1
  have := hr.1
  have := hY.1
  have h := (c.isEquivalence_underlying.isEquivalenceOver hr hY
    (underlying_comp c)).isEquivalence_fibreMap (NDelta.pt fun _ => ⦋0⦌)
  obtain ⟨k, hk, hkι⟩ := exists_isIso_fibre_fibre (c.toLeft ≫ q) (c.toRight ≫ p)
    (NDelta.pt fun _ => ⦋0⦌) (NDelta.pt fun _ => ⦋0⦌)
  obtain ⟨_, _, -⟩ := id h
  have := quasicategory_of_iso (asIso k)
  refine ⟨_, h.comp (isEquivalence_of_isIso k), ?_⟩
  rw [← cancel_mono (tensoredUnderlying p c.toRight).ι]
  exact (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hkι))

end ComplementaryLemmas.InducedAction
