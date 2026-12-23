/-
Chains of planar surfaces in several colours that lie between lines.
-/
import Canon.Lemmas.CircleCore.Geometry.FramedGraphs
import Canon.Lemmas.CircleCore.States.ColouredLines

/-!
# Surfaces in several colours from chains of framed bordisms

A chain of planar surfaces in several colours, whose colours lie in disjoint parts of the plane, is
a planar surface in these colours.

## Main results

* `AdditionalLemmas.CircleCore.Colouring.exists_of_isColour`: colours over disjoint parts of the plane.
* `AdditionalLemmas.CircleCore.Colouring.exists_of_lines`: colours between lines `t₀ = const`.
-/

open CategoryTheory HigherBord HigherFusion Set Simplicial

noncomputable section

namespace AdditionalLemmas.CircleCore

open Discs

variable {b m : ℕ} {N : BordFamily m 1 b 0} {Z : Stack b} (hZ : Z.IsInside plate)
  {H : Fin m → Stack b} (hH : ∀ β, (H β).IsColour N β) {f : Fin (m + 1) → Fin 2}
  (hf : ∀ β : Fin m, f β.succ = 1) (hZN : Z.IsColour (StableStrTuple.gamma f N) 0)

include hZ hH hf hZN

/-- **Colours of a surface from a chain of framed bordisms** over disjoint parts of the plane. -/
theorem Colouring.exists_of_isColour {P : Fin m → Set (ℝ × ℝ)} (hHP : ∀ β, (H β).IsInside (P β))
    (hd : Pairwise fun β β' => Disjoint (P β) (P β')) (hP : ∀ β, IsCompact (P β))
    (hP' : ∀ β, P β ⊆ plate) :
    ∃ Y : Colouring Z m, Y.stack = H ∧ Y.part = P ∧ Y.bordism 0 = N := by
  have hc (β) : (H β).c = Z.c := (hH β).c_eq hZN rfl
  have h (q t) (ht : t ∈ Ioo (Z.c 0) (Z.c (Fin.last b) + 1)) :
      Z.M q = t ↔ ∃ β, (H β).M q = t := by
    by_cases hq : q ∈ plate
    · have hq' : q.2 ∈ Ioo (0 : ℝ) 1 := by
        have h := mem_Ioo_of_mem_plate hq
        exact ⟨by linarith [h.1], by linarith [h.2]⟩
      rw [← hZN.mem_iff hq' ht]
      refine mem_iUnion₂.trans (exists_congr fun β => ?_)
      rw [← (hH β).mem_iff hq' (by rwa [hc])]
      exact exists_prop.trans (and_iff_right (hf β))
    · refine iff_of_false (fun e => hq (interior_subset (hZ q (e.trans_le ht.2.le)))) ?_
      rintro ⟨β, e⟩
      exact hq (hP' β (interior_subset (hHP β q (e.trans_le (hc β ▸ ht.2.le)))))
  refine ⟨Colouring.ofGraph hZ H P hc hHP hd hP hP' h, rfl, rfl, ?_⟩
  refine Subtype.ext (Prod.ext hZN.cuts.symm (funext fun β => ?_))
  exact (toTuple_eq_framedGraph _ β).trans ((congrArg (fun I : ∀ i, IntSimplex (steps 1 b i) 0 =>
    framedGraph I fun _ => (H β).M) hZN.cuts.symm).trans (hH β).graph.symm)

/-- **Colours between lines** `t₀ = const`: the line `j` runs before the colour `β` for `s β j = 0`,
and after it for `s β j = 1`. -/
theorem Colouring.exists_of_lines {a : ℕ} {s : Fin m → (⦋a⦌ ⟶ ⦋1⦌)} (hs : s.Injective)
    {d : Fin (a + 1) → ℝ × ℝ} (hd : ∀ j, (d j).1 < (d j).2) (hd' : Monotone d)
    (hHP : ∀ β q, (H β).M q ≤ (H β).c (Fin.last b) + 1 → q ∈ interior plate ∧
      ∀ j, ((s β).toOrderHom j = 0 → (d j).2 < q.2) ∧ ((s β).toOrderHom j = 1 → q.2 < (d j).1)) :
    ∃ (Y : Colouring Z m) (d : Fin (a + 1) → ℝ × ℝ), Y.stack = H ∧ Y.bordism 0 = N ∧
      ∀ G, (Y.site s G).IsBetween d := by
  let P (β : Fin m) : Set (ℝ × ℝ) := ⋂ j, (⋂ (_ : (s β).toOrderHom j = 0), {q | (d j).2 ≤ q.2}) ∩
    ⋂ (_ : (s β).toOrderHom j = 1), {q | q.2 ≤ (d j).1}
  have hP {β q} (hq : q ∈ P β) (j) : ((s β).toOrderHom j = 0 → (d j).2 ≤ q.2) ∧
      ((s β).toOrderHom j = 1 → q.2 ≤ (d j).1) :=
    ⟨fun h => mem_iInter.1 (mem_iInter.1 hq j).1 h, fun h => mem_iInter.1 (mem_iInter.1 hq j).2 h⟩
  have h₁ (β) : IsClosed (P β) := isClosed_iInter fun j =>
    (isClosed_iInter fun _ => isClosed_Ici.preimage continuous_snd).inter
      (isClosed_iInter fun _ => isClosed_Iic.preimage continuous_snd)
  have h₂ (β q) (hq : (H β).M q ≤ (H β).c (Fin.last b) + 1) : q ∈ interior (plate ∩ P β) := by
    refine interior_inter.superset ⟨(hHP β q hq).1, mem_interior_iff_mem_nhds.2
      (Filter.iInter_mem.2 fun j => Filter.inter_mem (Filter.iInter_mem.2 fun h => ?_)
        (Filter.iInter_mem.2 fun h => ?_))⟩
    · exact continuous_snd.continuousAt.preimage_mem_nhds (Ici_mem_nhds (((hHP β q hq).2 j).1 h))
    · exact continuous_snd.continuousAt.preimage_mem_nhds (Iic_mem_nhds (((hHP β q hq).2 j).2 h))
  have h₃ : Pairwise fun β β' => Disjoint (plate ∩ P β) (plate ∩ P β') := by
    refine fun β β' hβ => disjoint_left.2 fun q hq hq' => hβ (hs ?_)
    ext j : 3
    have h₄ := hP hq.2 j
    have h₅ := hP hq'.2 j
    have := hd j
    generalize (s β).toOrderHom j = i at h₄ ⊢
    generalize (s β').toOrderHom j = i' at h₅ ⊢
    fin_cases i <;> fin_cases i'
    · rfl
    · exact absurd (h₄.1 rfl) (by linarith [h₅.2 rfl])
    · exact absurd (h₄.2 rfl) (by linarith [h₅.1 rfl])
    · rfl
  obtain ⟨Y, h₄, h₅, h₆⟩ := exists_of_isColour hZ hH hf hZN h₂ h₃
    (fun β => isCompact_plate.inter_right (h₁ β)) fun β => inter_subset_left
  have h (j) : (d j).1 < (2 * (d j).1 + (d j).2) / 3 ∧
      (2 * (d j).1 + (d j).2) / 3 < ((d j).1 + 2 * (d j).2) / 3 ∧
        ((d j).1 + 2 * (d j).2) / 3 < (d j).2 := by
    have := hd j
    exact ⟨by linarith, by linarith, by linarith⟩
  refine ⟨Y, fun j => ((2 * (d j).1 + (d j).2) / 3, ((d j).1 + 2 * (d j).2) / 3), h₄, h₆, fun G =>
    ⟨fun j => (h j).2.1, fun j j' hj => ?_, fun j q hq => ?_, fun j q hq => ?_⟩⟩
  · have := hd' hj
    constructor <;> linarith [this.1, this.2]
  · obtain ⟨β, hβ, hq'⟩ := mem_iUnion₂.1 hq
    exact ((hP ((congrFun h₅ β).subset hq').2 j).2 hβ).trans_lt (h j).1
  · obtain ⟨β, hβ, hq'⟩ := mem_iUnion₂.1 hq
    exact ((hP ((congrFun h₅ β).subset hq').2 j).1 hβ).trans_lt' (h j).2.2

end AdditionalLemmas.CircleCore

end
