/-
The dichromatic invariant of a dotted link for a finite group counts colourings.
-/
import Canon.Lemmas.Dichromatic.CutTrace
import Canon.Lemmas.Dichromatic.Dimensions
import Canon.Lemmas.TensorCat.EndScalar

/-!
# The dichromatic invariant of a finite group on a closed braid

Expanding the regular object into the colours turns the closed braid coloured by it into the
Kirby evaluation; so the evaluation is `|G|^m` times, and the normalised invariant is exactly,
the number of colourings of the strands by `G` that are fixed by the braid, trivial on the
components without a dot, and kill the loop of every strand.

## Main results

* `Dichromatic.IsUnitDegreeInclusion.kirbyEvaluation_eq`.
* `Dichromatic.IsUnitDegreeInclusion.linkInvariant_eq`.
-/

open CategoryTheory MonoidalCategory Limits
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)
open TensorCat TensorCat.VecG groupCohomology ReshetikhinTuraev

namespace Dichromatic

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {G : Type} [Group G] [Finite G]
  {F : FDRep k G ⥤ DrinfeldCenter (VecG k (1 : mulCocycles₃ G kˣ))} [F.Monoidal]

/-- The Kirby evaluation counts the colourings, times `|G|` for every component. -/
theorem IsUnitDegreeInclusion.kirbyEvaluation_eq (hF : IsUnitDegreeInclusion F)
    {hC : IsTwist (Iso.refl (𝟭 (FDRep k G)))}
    [Fintype (SimpleClass (DrinfeldCenter (VecG k (1 : mulCocycles₃ G kˣ))))]
    [Fintype (SimpleClass (FDRep k G))] [HasBiproduct (colour F)]
    {n : ℕ} (w : List (Fin (n - 1) × Bool)) (d : Set (Component w)) :
    letI : PivotalCategoryB (FDRep k G) := twistPivotal (Iso.refl _) hC
    kirbyEvaluation k (doubleTwist k G) F w d =
      ((Nat.card G ^ Fintype.card (Component w) *
        Nat.card {ψ : Fin n → G //
          (∀ j, FreeGroup.lift ψ (Braid.artinWordEquiv w (FreeGroup.of j)) = ψ j) ∧
            (∀ j, Component.mk w j ∈ d ∨ ψ j = 1) ∧
            ∀ j, FreeGroup.lift ψ (loopWord w j) = 1} : ℕ) : k) := by
  classical
  let _ : PivotalCategoryB (FDRep k G) := twistPivotal (Iso.refl _) hC
  let _ : Fintype G := Fintype.ofFinite G
  have hunit := (isModular_doubleTwist k G).1.1.unit_end
  choose N κ ι π h ho hp hw using fun b => hF.exists_decomposition_kirbyProj (hC := hC) b
  let wh : Component w → Bool := fun c => decide (c ∈ d)
  have key := endScalar_cutTrace_kirbyObj (k := k) (G := G) w wh
  rw [cutTrace_eq_sum_colouredTrace (pivotalTwist (DrinfeldCenter (VecG k (1 : mulCocycles₃ G kˣ)))
      pivotalIso pivotalIso_naturality) (colour F) w (S := fun c => Fin (N (wh c)))
    (fun c => κ (wh c)) _ (fun c => ι (wh c)) (fun c => π (wh c)) (fun c => h (wh c))
    (fun c => ho (wh c)) (fun c => hp (wh c)), endScalar_sum hunit] at key
  simp only [wh, decide_eq_true_eq] at key
  refine Eq.trans ?_ key
  refine Finset.sum_congr rfl fun col _ => ?_
  rw [← Nat.cast_smul_eq_nsmul k, endScalar_smul hunit, Nat.cast_prod]
  simp only [← Nat.card_eq_fintype_card, hw]
  change _ = (∏ c, if (col c).isLeft = decide (c ∈ d) then weight k (doubleTwist k G) (col c)
    else 0) * endScalar k (braidClosureValue.colouredTrace (doubleTwist k G) (colour F) w col)
  by_cases hcol : ∀ c, ((col c).isLeft = true ↔ c ∈ d)
  · rw [if_pos hcol]
    refine congrArg (· * _) (Finset.prod_congr rfl fun c _ => (if_pos ?_).symm)
    exact Bool.eq_iff_iff.2 ((hcol c).trans (decide_eq_true_eq (p := c ∈ d)).symm.to_iff)
  · rw [if_neg hcol]
    obtain ⟨c, hc⟩ := not_forall.1 hcol
    rw [Finset.prod_eq_zero (Finset.mem_univ c) (if_neg fun e => hc (by simp [e])), zero_mul]

/-- The normalised invariant of a dotted link is the number of colourings. -/
theorem IsUnitDegreeInclusion.linkInvariant_eq (hF : IsUnitDegreeInclusion F)
    {hC : IsTwist (Iso.refl (𝟭 (FDRep k G)))}
    [Fintype (SimpleClass (DrinfeldCenter (VecG k (1 : mulCocycles₃ G kˣ))))]
    [Fintype (SimpleClass (FDRep k G))] [HasBiproduct (colour F)]
    {n : ℕ} (w : List (Fin (n - 1) × Bool)) (d : Set (Component w)) :
    letI : PivotalCategoryB (FDRep k G) := twistPivotal (Iso.refl _) hC
    linkInvariant k (doubleTwist k G) F w d =
      (Nat.card {ψ : Fin n → G //
          (∀ j, FreeGroup.lift ψ (Braid.artinWordEquiv w (FreeGroup.of j)) = ψ j) ∧
            (∀ j, Component.mk w j ∈ d ∨ ψ j = 1) ∧
            ∀ j, FreeGroup.lift ψ (loopWord w j) = 1} : k) := by
  let _ : PivotalCategoryB (FDRep k G) := twistPivotal (Iso.refl _) hC
  have hG : (Nat.card G : k) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  rw [linkInvariant, hF.kirbyEvaluation_eq, kirbyDim_fdRep, premodularDim_doubleTwist,
    hF.transparentDim_eq_one, mul_one, Nat.cast_mul, Nat.cast_pow, ← Nat.card_eq_fintype_card,
    ← Set.ncard_add_ncard_compl d, ← pow_mul, ← zpow_natCast _ (2 * d.ncard), ← zpow_add₀ hG,
    ← zpow_natCast, show (dᶜ.ncard : ℤ) - d.ncard + (2 * d.ncard : ℕ) = (d.ncard + dᶜ.ncard : ℕ) by
      push_cast; ring]
  exact mul_div_cancel_left₀ _ (zpow_ne_zero _ hG)

end Dichromatic
