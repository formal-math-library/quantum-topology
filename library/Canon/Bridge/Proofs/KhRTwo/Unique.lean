/-
Comparisons with the labelled states are unique up to one sign.
-/
import Canon.Bridge.Proofs.KhRTwo.Dictionary
import Canon.Bridge.Proofs.KhRTwo.DiscOutside

/-!
# Uniqueness of comparisons

Two comparisons of the foam complex of a drawn link with the labelled states of its mirror image
differ by a chain map of the labelled states that keeps everything, so by an integer with an
inverse.

## Main results

* `KhRTwo.IsComparison.eq_or_eq_neg`: comparisons are unique up to one sign.
-/

noncomputable section

open FloerLinks FoamCat Set
open Canon.LinkHomology

namespace KhRTwo

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {X : DrawnLink} {φ φ' : ∀ i, X.diagram.Chain 2 ℤ i →+ MirrorChains X}

/-- Everything of a drawn link is matched with itself. -/
theorem matchesOver_whole (X : DrawnLink) :
    MatchesOver (X := X) (Y := X) (Window.Outside.whole X.diagram) id univ where
  crossing x x' _ hx := by
    obtain rfl := crossingPoint_injective (mirrorDrawn X).drawing hx
    obtain ⟨c, hc⟩ := exists_isAt x'
    exact ⟨c, c, hc, hc, rfl, .rfl⟩
  arc y _ q q' hq hq' := by
    obtain ⟨e, he, h⟩ := exists_isOver q
    have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have h := h _ (Ioo_subset_Icc_self hhalf)
    exact ⟨e, e, he, he, rfl, ⟨_, hhalf, h⟩, _, hhalf, h.of_samePlace (hq.samePlace hq')⟩

/-- Two comparisons differ by an integer. -/
theorem IsComparison.exists_carry_eq_smul (h : IsComparison X φ) (h' : IsComparison X φ') :
    ∃ n : ℤ, carry h φ' (FoamKom.identity 2 X.diagram).toFun = n • LinearMap.id := by
  obtain ⟨A⟩ := exists_arcDictionary X
  refine (keepsOutside_carry h h' (fun c => ⟨A.cross c, (A.isAt_iff c _).2 rfl⟩)
    Window.isOutsideLinear_identity (matchesOver_whole X)).exists_eq_smul
    (fun x _ hx => absurd (mem_univ _) hx) (fun B k => ?_) (keepsDegrees_carry h h')
    (khovanovDifferential_comp_carry h h' _)
  obtain ⟨q, hq⟩ := markedCircle_surjective B k
  obtain ⟨e, -, he⟩ := exists_isOver q
  exact ⟨q, _, mem_univ _, he 0 ⟨le_rfl, zero_le_one⟩, hq⟩

/-- **Comparisons are unique up to one sign.** -/
theorem IsComparison.eq_or_eq_neg (h : IsComparison X φ) (h' : IsComparison X φ') :
    ∃ ε : ℤˣ, ∀ i x, φ' i x = (ε : ℤ) • φ i x := by
  obtain ⟨n, hn⟩ := h.exists_carry_eq_smul h'
  obtain ⟨m, hm⟩ := h'.exists_carry_eq_smul h
  have key : m * n = 1 := by
    have e := carry_comp h h' h (FoamKom.identity 2 X.diagram).toFun
      (FoamKom.identity 2 X.diagram).toFun
    have e₁ := (carry_id h).symm.trans e
    rw [hn, hm] at e₁
    have e₂ := congrFun (LinearMap.congr_fun e₁ fun _ => 1) ⟨∅, fun _ => .one⟩
    simpa using e₂.symm
  refine ⟨⟨n, m, by rwa [mul_comm], key⟩, fun i x => ?_⟩
  have e := carry_apply h h' (FoamKom.identity 2 X.diagram).toFun i x
  rw [hn] at e
  exact e.symm

end KhRTwo

end
