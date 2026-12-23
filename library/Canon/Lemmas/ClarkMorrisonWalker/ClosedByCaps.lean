/-
Surfaces closed from above by discs with one dot: values modulo two.
-/
import Canon.Lemmas.ClarkMorrisonWalker.ClosedValue
import Canon.Lemmas.ClarkMorrisonWalker.DottedDiscs

/-!
# Closing from above by dotted discs

Let the upper end of a surface be circles without marks and close it by discs with one dot each.
If two of these circles lie on one component, seams forgotten, the value modulo two is zero,
whatever is glued below.  If the lower end is circles too, the surface has no seams and Euler
characteristic zero and each of its regions has exactly one upper circle, the value with discs
below is one.

## Main results

* `ClarkMorrisonWalker.DottedDiscs.value_caps_eq_zero`;
* `ClarkMorrisonWalker.DottedDiscs.value_caps_eq_one`.
-/

namespace ClarkMorrisonWalker.DottedDiscs

open CategoryTheory Sum DisorientedSurface

variable {U S : DisorientedSmoothing} [IsEmpty S.Source] [IsEmpty S.Sink] [Finite S.Circle]

/-- Two circles of the upper end on one component get two dots from the discs: the value is
zero. -/
theorem value_caps_eq_zero (A : DisorientedSurface DisorientedSmoothing.empty U)
    (Y : DisorientedSurface U S) {t t' : S.Circle} (hne : t ≠ t')
    (hY : Y.compOf (Y.regionOf (inr (inl t))) = Y.compOf (Y.regionOf (inr (inl t')))) :
    ((A.comp Y).comp (caps fun _ => 1)).closedWeight = 0 := by
  classical
  let L := caps (S := S) fun _ => 1
  let Z := (A.comp Y).comp L
  let up : Y.Component → Z.Component :=
    Quot.lift (fun r => Z.compOf (Quot.mk _ (inl (Quot.mk _ (inr r))))) (by
      rintro _ _ ⟨z, rfl, rfl⟩
      exact Quot.sound ⟨Quot.mk _ (inl (Quot.mk _ (inr z))), rfl, rfl⟩)
  have hup : ∀ x, Z.compOf (Quot.mk _ (inr x)) =
      up (Y.compOf (Y.regionOf (inr (inl x)))) :=
    fun x => (congrArg Z.compOf (Quot.sound (.inl ⟨x, rfl, rfl⟩))).symm
  have hsame : Z.compOf (Quot.mk _ (inr t)) = Z.compOf (Quot.mk _ (inr t')) :=
    (hup t).trans ((congrArg up hY).trans (hup t').symm)
  refine if_neg fun hw => ?_
  have h1 : Z.dotsOn (Z.compOf (Quot.mk _ (inr t))) = 1 := hw.2 _
  have := Fintype.ofFinite S.Circle
  have h2 : 2 ≤ Z.dotsOn (Z.compOf (Quot.mk _ (inr t))) := by
    refine le_of_le_of_eq ?_ (fiberSum_fiberSum (Sum.elim (A.comp Y).dots L.dots) (Quot.mk _)
      Z.compOf _).symm
    rw [fiberSum_elim]
    refine le_trans ?_ (Nat.le_add_left _ _)
    refine le_of_le_of_eq ?_ (finsum_eq_sum_of_fintype (α := S.Circle) _).symm
    refine le_trans ?_ (Finset.sum_le_sum_of_subset (Finset.subset_univ {t, t'}))
    rw [Finset.sum_pair hne]
    refine le_trans (le_of_eq (show 2 = 1 + 1 from rfl)) (Nat.add_le_add ?_ ?_)
    · exact (if_pos rfl).ge
    · exact (if_pos hsame.symm).ge
  omega

variable {S' : DisorientedSmoothing} [IsEmpty S'.Source] [IsEmpty S'.Sink] [Finite S'.Circle]

/-- A product of circles, closed below by discs without dots and above by discs with one dot,
has value one. -/
theorem value_caps_eq_one (Y : DisorientedSurface S' S) [IsEmpty Y.Seam]
    (e : Y.Region ≃ S.Circle) (he : ∀ t, e (Y.regionOf (inr (inl t))) = t)
    (hcard : Nat.card S'.Circle = Nat.card S.Circle) (hχ : Y.eulerChar = 0)
    (hd : ∀ r, Y.dots r = 0) :
    (((cups fun _ => 0).comp Y).comp (caps fun _ => 1)).closedWeight = 1 := by
  classical
  let B := cups (S := S') fun _ => 0
  let L := caps (S := S) fun _ => 1
  let Z := (B.comp Y).comp L
  let lowRead : B.Region ⊕ Y.Region → S.Circle :=
    Sum.elim (fun c => e (Y.regionOf (inl c))) e
  have hlow : ∀ x y, B.RegionJoined Y x y → lowRead x = lowRead y := by
    rintro _ _ (⟨c, rfl, rfl⟩ | ⟨m, i, -, -⟩)
    · rfl
    · exact isEmptyElim (α := EndMark DisorientedSmoothing.empty S') (inr m)
  let read : (B.comp Y).Region ⊕ L.Region → S.Circle := Sum.elim (Quot.lift lowRead hlow) id
  have hread : ∀ x y, (B.comp Y).RegionJoined L x y → read x = read y := by
    rintro _ _ (⟨c, rfl, rfl⟩ | ⟨m, i, -, -⟩)
    · exact he c
    · exact isEmptyElim (α := EndMark DisorientedSmoothing.empty S) (inr m)
  let toCircle : Z.Component → S.Circle := Quot.lift (Quot.lift read hread) (by
    rintro _ _ ⟨z, -, -⟩
    induction z using Quot.ind with
    | mk z =>
      rcases z with z | z
      · induction z using Quot.ind with
        | mk z =>
          rcases z with z | z
          · exact z.elim
          · exact isEmptyElim z
      · exact z.elim)
  have hup : ∀ r : Y.Region, (Quot.mk _ (inl (Quot.mk _ (inr r))) : Z.Region) =
      Quot.mk _ (inr (e r)) := fun r => by
    have hr : r = Y.regionOf (inr (inl (e r))) := e.injective (he _).symm
    conv_lhs => rw [hr]
    exact Quot.sound (.inl ⟨e r, rfl, rfl⟩)
  have hinv : ∀ r : Z.Region, r = Quot.mk _ (inr (Quot.lift read hread r)) := Quot.ind fun x => by
    rcases x with x | x
    · induction x using Quot.ind with
      | mk x =>
        rcases x with x | x
        · refine Eq.trans ?_ (hup _)
          exact congrArg (fun y => Quot.mk _ (inl y)) (Quot.sound (.inl ⟨x, rfl, rfl⟩))
        · exact hup x
    · rfl
  let f : Z.Component ≃ S.Circle :=
    ⟨toCircle, fun c => Z.compOf (Quot.mk _ (inr c)),
      fun k => Quot.inductionOn k fun r => congrArg Z.compOf (hinv r).symm, fun _ => rfl⟩
  have := Fintype.ofFinite S.Circle
  have := Fintype.ofFinite S'.Circle
  have hdots : ∀ k, Z.dotsOn k = 1 := fun k => by
    refine (fiberSum_fiberSum (Sum.elim (B.comp Y).dots L.dots) (Quot.mk _) Z.compOf k).trans ?_
    rw [fiberSum_elim]
    refine (congrArg₂ (· + ·) ?_ ?_).trans (zero_add 1)
    · refine finsum_eq_zero_of_forall_eq_zero fun r => ?_
      have hr : (B.comp Y).dots r = 0 := finsum_eq_zero_of_forall_eq_zero fun x => by
        rcases x with x | x
        · split <;> rfl
        · split
          · exact hd x
          · rfl
      split
      · exact hr
      · rfl
    · refine (finsum_eq_single _ (f k) fun c hc => if_neg fun hk => hc ?_).trans (if_pos ?_)
      · rw [← hk]; rfl
      · exact f.injective rfl
  refine if_pos ⟨?_, hdots⟩
  show Z.eulerChar = 2 * (Nat.card Z.Component : ℤ)
  rw [Nat.card_congr f, eulerChar_comp, eulerChar_comp, hχ, eulerChar, eulerChar, natCard_entry,
    natCard_entry]
  show ∑ᶠ _r : S'.Circle, (1 : ℤ) - ((Nat.card PEmpty + Nat.card S'.Source : ℕ) : ℤ) + 0 +
    (∑ᶠ _r : S.Circle, (1 : ℤ) - ((Nat.card S.Sink + Nat.card PEmpty : ℕ) : ℤ)) = _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard
  simp [finsum_eq_sum_of_fintype, two_mul, hcard]

end ClarkMorrisonWalker.DottedDiscs
