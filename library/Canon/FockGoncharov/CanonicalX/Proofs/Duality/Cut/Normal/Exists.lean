import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Normal.Branches
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Normal.Swap

/-!
# The normal chart

Every graph has flips after which it has a band chart in normal form: every tree has band sides
only as leaves, or is an edge from a band side to a loop whose degree is at most that of the
outer face, or an edge between two loops.

## Main results

* `exists_more_bands`: a loop that is not alone next to a band side or a loop gives one band more.
* `exists_normalChart`: the normal chart.
-/

namespace ConjectureProofs.FGDuality.Cut

open FockGoncharov FockGoncharov.TrivalentRibbonGraph

variable {E : Type*} {Γ : TrivalentRibbonGraph E} {B : Finset E}

variable [DecidableEq E]

/-- A property of the graph and the degrees along two words is one along their concatenation. -/
theorem flips_append_transfer (Φ : ∀ Δ : TrivalentRibbonGraph E, (Δ.Hole → ℤ) → Prop) (v w : List E)
    (Γ : TrivalentRibbonGraph E) (D : Γ.Hole → ℤ)
    (h : Φ (flips (flips Γ v) w)
      ((D ∘ (flipsHole Γ v).symm) ∘ (flipsHole (flips Γ v) w).symm)) :
    Φ (flips Γ (v ++ w)) (D ∘ (flipsHole Γ (v ++ w)).symm) := by
  induction v generalizing Γ with
  | nil => exact h
  | cons k v ih => exact ih (Γ.flip k) (D ∘ (flipHole Γ k).symm) h

variable [Fintype E]

/-- **A loop that is not alone next to a band side or a loop gives one band more.** The stem `x`
of the loop of `y` arrives at a vertex with a further free edge `q`. -/
theorem exists_more_bands (hc : IsBandChart Γ B) {y x q : E × Bool}
    (hy : IsVertex Γ y (otherEnd y) x) (hx : IsTreeEdge Γ B x.1)
    (hq : IsTreeEdge Γ B q.1) (hxq : Γ.rot (otherEnd x) = q) :
    ∃ (w : List E) (B' : Finset E), IsBandChart (flips Γ w) B' ∧ B.card + 2 ≤ B'.card := by
  classical
  induction hn : (Finset.univ.filter fun z => Below Γ B q z).card
    using Nat.strong_induction_on generalizing Γ q with
  | _ n ih =>
    set p := Γ.rot q with hp
    have hN : IsVertex Γ (otherEnd x) q p := ⟨hxq, rfl⟩
    have hleft : Γ.left x = p := (left_eq_iff Γ x p).2 hN.rot_last
    have hpf : IsTreeEdge Γ B p.1 := by
      rcases hc.head_cases hx with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -, -⟩
      · rwa [hleft] at h
      · exact absurd h (by rw [right_apply, hxq]; exact hq.1)
      · exact absurd h (by rw [right_apply, hxq]; exact hq.2)
    have hM : IsVertex Γ (otherEnd q) (Γ.right q) (Γ.left q) := by
      refine ⟨(right_apply Γ q).symm, ?_⟩
      refine Γ.rot.injective ?_
      rw [rot_left, right_apply, Γ.rot_rot_rot]
    rcases hc.head_cases hq with ⟨hr, hs⟩ | ⟨hl, hm⟩ | ⟨hu, hv, hb⟩
    · set r := Γ.right q
      set s := Γ.left q
      have h₁ : IsVertex Γ q p (otherEnd x) := hN.rotate
      obtain ⟨hc', hfree⟩ := hc.flip h₁ hM hq hpf hx hr hs
      obtain ⟨g₁, -⟩ := h₁.flip hM hq.1
      have hyl : Γ.IsLoop y.1 := (Reversal.isLoop_iff_rot Γ y).2 (Or.inl hy.1)
      have yne : ∀ z : E × Bool, IsTreeEdge Γ B z.1 → y ≠ z := fun z hz e => hz.1 (e ▸ hyl)
      have hy' : IsVertex (Γ.flip q.1) y (otherEnd y) x := hy.flip_outside
        (outside_of_isVertex h₁ hM (yne q hq) (yne p hpf) (yne _ hx) (yne _ hq) (yne r hr)
          (yne s hs))
      obtain ⟨h, hh⟩ := hc.exists_height
      have hrq : h r < h q := hh q r hq hr (Or.inr rfl)
      have stp : ∀ z, Below Γ B r z → Below Γ B q z := fun z hz =>
        Relation.ReflTransGen.head ⟨hr, Or.inr rfl⟩ hz
      -- the heads beyond `r` are away from the flip
      have away : ∀ z, Below Γ B r z → Outside Γ q (otherEnd z) := by
        refine fun z hz => ⟨fun hv => ?_, fun hv => ?_⟩
        · by_cases he : otherEnd z = q
          · refine not_below_otherEnd hh hq ?_
            rw [show otherEnd q = z by rw [← he, otherEnd_otherEnd_eq]]
            exact stp z hz
          · have := hh z q (hz.free hr) hq (turn_of_sameVertex hv.symm (Ne.symm he))
            have := hz.height_le hh hr
            omega
        · by_cases he : z = q
          · have := hz.height_le hh hr
            rw [he] at this
            omega
          · exact not_below_otherEnd hh hq ((stp z hz).tail
              ⟨hq, turn_of_sameVertex hv.symm fun e => he (otherEnd.injective e).symm⟩)
      have back : ∀ z, Below (Γ.flip q.1) B r z → Below Γ B r z := by
        intro z hz
        induction hz with
        | refl => exact Relation.ReflTransGen.refl
        | @tail a b _ hab ih' =>
          exact ih'.tail ⟨(hfree _).1 hab.1, turn_iff_of_rot_eq
            (fun c hc' => ((away a ih').of_sameVertex hc').flip_rot) hab.2⟩
      have hlt : (Finset.univ.filter fun z => Below (Γ.flip q.1) B r z).card < n := by
        rw [← hn]
        refine Finset.card_lt_card ⟨fun z hz => ?_, fun hsub => ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
          exact stp z (back z hz)
        · have := hsub (Finset.mem_filter.2
            ⟨Finset.mem_univ q, (Relation.ReflTransGen.refl : Below Γ B q q)⟩)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
          have := (back q this).height_le hh hr
          omega
      obtain ⟨w, B', hB', hcard⟩ := ih _ hlt hc' hy' ((hfree _).2 hx) ((hfree _).2 hr) g₁.2 rfl
      exact ⟨q.1 :: w, B', hB', hcard⟩
    · have hm' : Γ.left q = otherEnd (Γ.right q) := hM.2.symm.trans hm
      exact exists_more_bands_of_loop hc hy hN (hm' ▸ hM) hx hq hpf
    · exact exists_more_bands_of_band hc hy hN hM hx hq hpf hu hv hb

/-- **The normal chart.** -/
theorem exists_normalChart (Γ : TrivalentRibbonGraph E) (D : Γ.Hole → ℤ) :
    ∃ (w : List E) (B : Finset E),
      IsBandChart (flips Γ w) B ∧ IsNormal (flips Γ w) B (D ∘ (flipsHole Γ w).symm) := by
  classical
  suffices key : ∀ (n : ℕ) (Γ : TrivalentRibbonGraph E) (B : Finset E) (D : Γ.Hole → ℤ),
      (Fintype.card E - B.card) * (Fintype.card (E × Bool) + 1) +
        (Finset.univ.filter (IsBadLoop Γ B D)).card = n → IsBandChart Γ B →
      ∃ (w : List E) (B' : Finset E),
        IsBandChart (flips Γ w) B' ∧ IsNormal (flips Γ w) B' (D ∘ (flipsHole Γ w).symm) by
    obtain ⟨w₀, -, hcut⟩ := exists_cutsToTree Γ
    obtain ⟨B, hB⟩ := hcut.exists_isBandChart
    obtain ⟨w, B', hchart⟩ := key _ _ B (D ∘ (flipsHole Γ w₀).symm) rfl hB
    exact ⟨w₀ ++ w, B', flips_append_transfer
      (fun Δ D' => IsBandChart Δ B' ∧ IsNormal Δ B' D') w₀ w Γ D hchart⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro Γ B D hn hc
    by_cases hnormal : IsNormal Γ B D
    · exact ⟨[], B, hc, hnormal⟩
    obtain ⟨y, hbad⟩ : ∃ y, IsBadLoop Γ B D y := by
      by_contra hcon
      push Not at hcon
      exact hnormal ((isNormal_iff D).2 hcon)
    set x := Γ.rot (otherEnd y) with hx₀
    set q := Γ.rot (otherEnd x) with hq₀
    have hy : IsVertex Γ y (otherEnd y) x := ⟨hbad.1, rfl⟩
    have hyl : Γ.IsLoop y.1 := (Reversal.isLoop_iff_rot Γ y).2 (Or.inl hy.1)
    have hx : IsTreeEdge Γ B x.1 := by
      refine ⟨fun hl => ?_, fun hxB => ?_⟩
      · rcases hy.rotate.rotate.of_sameVertex (sameVertex_otherEnd hl) with e | e | e
        · exact otherEnd_ne x e
        · obtain ⟨n1, n2, n3⟩ := hy.ne
          exact n2 (otherEnd.injective (e.trans (otherEnd_otherEnd_eq y).symm)).symm
        · exact hy.ne.2.2 (otherEnd.injective e)
      · obtain ⟨f, hf, hff⟩ := hc.exists_free hxB
        rcases hy.rotate.rotate.of_sameVertex hf with rfl | rfl | rfl
        · exact hff.2 hxB
        · exact hff.1 hyl
        · exact hff.1 hyl
    -- a step that lowers the measure
    have finish : ∀ (w : List E) (B' : Finset E), IsBandChart (flips Γ w) B' →
        (B.card + 2 ≤ B'.card ∨ (B.card ≤ B'.card ∧
          (Finset.univ.filter (IsBadLoop (flips Γ w) B' (D ∘ (flipsHole Γ w).symm))).card <
            (Finset.univ.filter (IsBadLoop Γ B D)).card)) →
        ∃ (w' : List E) (B'' : Finset E), IsBandChart (flips Γ w') B'' ∧
          IsNormal (flips Γ w') B'' (D ∘ (flipsHole Γ w').symm) := by
      intro w B' hB' hlt
      have hsmall : (Fintype.card E - B'.card) * (Fintype.card (E × Bool) + 1) +
          (Finset.univ.filter (IsBadLoop (flips Γ w) B' (D ∘ (flipsHole Γ w).symm))).card < n := by
        have h1 := Finset.card_le_univ B'
        have h2 := Finset.card_le_univ
          (Finset.univ.filter (IsBadLoop (flips Γ w) B' (D ∘ (flipsHole Γ w).symm)))
        rcases hlt with h | ⟨h, h'⟩
        · have h3 := Nat.mul_le_mul_right (Fintype.card (E × Bool) + 1)
            (show Fintype.card E - B'.card + 1 ≤ Fintype.card E - B.card by omega)
          rw [Nat.add_mul, Nat.one_mul] at h3
          omega
        · have h3 := Nat.mul_le_mul_right (Fintype.card (E × Bool) + 1)
            (show Fintype.card E - B'.card ≤ Fintype.card E - B.card by omega)
          omega
      obtain ⟨u, B'', hu⟩ := ih _ hsmall _ B' _ rfl hB'
      exact ⟨w ++ u, B'', flips_append_transfer
        (fun Δ D' => IsBandChart Δ B'' ∧ IsNormal Δ B'' D') w u Γ D hu⟩
    rcases hc.head_cases hx with ⟨hr, -⟩ | ⟨hl, -⟩ | ⟨hu, hv, hb⟩
    · obtain ⟨w, B', hB', hcard⟩ :=
        exists_more_bands hc hy hx hr (right_apply Γ x).symm
      exact finish w B' hB' (Or.inl hcard)
    · exact absurd (Or.inl (show Γ.IsLoop (Γ.rot (otherEnd x)).1 from hl)) hbad.2
    · have hlt : D (Γ.hole (otherEnd y)) < D (Γ.hole y) := by
        by_contra hle
        exact hbad.2 (Or.inr ⟨hu, not_lt.1 hle⟩)
      have hM : IsVertex Γ (otherEnd x) (Γ.right x) (Γ.left x) := by
        refine ⟨(right_apply Γ x).symm, Γ.rot.injective ?_⟩
        rw [rot_left, right_apply, Γ.rot_rot_rot]
      obtain ⟨w, B', hB', hcard, hsub, hnot⟩ :=
        exists_fewer_bad_loops hc D hy hM hx hu hv hb hlt
      refine finish w B' hB' (Or.inr ⟨hcard, Finset.card_lt_card ⟨fun z hz => ?_, fun hss => ?_⟩⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        exact hsub z hz
      · have := hss (show y ∈ _ by simpa using hbad)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
        exact hnot this

end ConjectureProofs.FGDuality.Cut
