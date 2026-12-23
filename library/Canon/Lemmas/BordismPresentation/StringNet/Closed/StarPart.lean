/-
Stars seen in a smaller piece.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Value.Pieces

/-!
# A star in a smaller piece

A star of a piece is a star of every smaller piece with the vertex inside, the legs ending where
the segments leave the smaller piece.

## Main results

* `BordismPresentation.StringNets.IsStar.part`: the smaller star.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Function
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} {h : ℂ → S} {Q Q' : Set ℂ}

/-- **A star in a smaller piece.** -/
theorem IsStar.part (hinj : InjOn h unitSquare) (hQ : IsPiece Q) (hQ' : IsPiece Q')
    (hsub : Q' ⊆ Q) {G : GraphData C S} {v : Fin G.numVertices} {m : ℂ} {q q' : List ℂ}
    (hs : G.IsStar h Q v m q) (hm : m ∈ interior Q') (hlen : q'.length = q.length)
    (hq : ∀ (i : ℕ) (z z' : ℂ), q[i]? = some z → q'[i]? = some z' →
      z' ∈ frontier Q' ∧ z' ∈ segment ℝ m z) :
    G.IsStar h Q' v m q' := by
  obtain ⟨hmQ, hfr, hl, hv, hlegs, huniq, hedge⟩ := hs
  have hlt : ∀ {i : ℕ}, i < q'.length → i < q.length := fun hi => hlen ▸ hi
  refine ⟨hm, fun z' hz' => ?_, hlen.trans hl, hv, fun i a z' ha hz' => ?_,
    fun w hw => huniq w (image_mono hsub hw), fun e t ht he => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz'
    exact (hq i _ _ (List.getElem?_eq_getElem (hlt hi)) (List.getElem?_eq_getElem hi)).1
  · obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hz'
    obtain ⟨ψ, h0, hmono, hc, hmaps, hψ⟩ :=
      hlegs i a _ ha (List.getElem?_eq_getElem (hlt hi))
    obtain ⟨hfr', hseg⟩ :=
      hq i _ _ (List.getElem?_eq_getElem (hlt hi)) (List.getElem?_eq_getElem hi)
    obtain ⟨r, hr, e⟩ := mem_segment_iff_exists.1 hseg
    have hr0 : 0 < r := hr.1.lt_of_ne fun h0 => hfr'.2 (by
      rw [← e, ← h0]
      simpa using hm)
    have hI : MapsTo (fun t => t * r) (Icc 0 1) (Icc 0 1) := fun t ht =>
      ⟨mul_nonneg ht.1 hr.1, mul_le_one₀ ht.2 hr.1 hr.2⟩
    refine ⟨fun t => ψ (t * r), by simpa using h0,
      fun s hs t ht hst => hmono (hI hs) (hI ht) (mul_lt_mul_of_pos_right hst hr0),
      hc.comp (by fun_prop) hI, hmaps.comp hI, fun t ht => ?_⟩
    rw [hψ _ (hI ht), ← e]
    congr 1
    push_cast
    ring
  · obtain ⟨z, hz, y, hy, hye⟩ := hedge e t ht (image_mono hsub he)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
    have hi' : i < q'.length := hlen.symm ▸ hi
    obtain ⟨hfr', hseg⟩ := hq i _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hi')
    refine ⟨q'[i], List.getElem_mem hi', y, ?_, hye⟩
    obtain ⟨y₀, hy₀, hy₀e⟩ := he
    have hyQ : y ∈ unitSquare :=
      hQ.subset (hQ.segment_subset hmQ (hfr _ (List.getElem_mem hi)) hy)
    obtain rfl : y₀ = y := hinj (hQ'.subset hy₀) hyQ (hy₀e.trans hye.symm)
    obtain ⟨r, hr, er⟩ := mem_segment_iff_exists.1 hseg
    obtain ⟨s, hs, es⟩ := mem_segment_iff_exists.1 hy
    rcases le_or_gt s r with hle | hlt
    · rcases hr.1.eq_or_lt with h0 | h0
      · obtain rfl : s = 0 := le_antisymm (hle.trans h0.symm.le) hs.1
        exact mem_segment_iff_exists.2 ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [← es]; simp⟩
      · refine mem_segment_iff_exists.2 ⟨s / r, ⟨div_nonneg hs.1 h0.le, (div_le_one h0).2 hle⟩, ?_⟩
        rw [← es, ← er]
        push_cast
        field_simp [h0.ne']
        ring
    · refine absurd ?_ hfr'.2
      have hs0 : 0 < s := hr.1.trans_lt hlt
      exact hQ'.convex.openSegment_interior_self_subset_interior hm hy₀
        ⟨1 - r / s, r / s, sub_pos.2 ((div_lt_one hs0).2 hlt),
          div_pos (hr.1.lt_of_ne fun h0 => hfr'.2 (by rw [← er, ← h0]; simpa using hm)) hs0,
          by ring, by
            rw [← es, ← er]
            simp only [Complex.real_smul]
            push_cast
            field_simp [hs0.ne']
            ring⟩

end BordismPresentation.StringNets
