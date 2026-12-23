import Canon.Lemmas.Braid.BoxWord
import Canon.Lemmas.Braid.MarkedWord.BoxUnfolding
import Canon.Lemmas.Braid.MarkedWord.LowerCentral
import Canon.Lemmas.Knot.OrientedImage

/-!
# Replacing a braid inside a knot by a braid congruent to it modulo the lower central series

Let two knots meet the box of the braids on `n` strands in the geometric braids of two pure braid
words and be at the same points outside the box. If the two braids differ by an element of the
term `γ_{d+1}` of the lower central series of the pure braid group, then every Vassiliev invariant
of order at most `d` takes the same value on the two knots. Nothing is assumed on the knots
outside the box.

The value of the invariant on the knot with the braid of a word in the box is a function of pure
braids (`Braid.BoxFamily.curveVal_wordCurve_eq_of_mk_eq`) whose alternating sums over the marked
words with more than `d` marks vanish (`Braid.MarkedWord.altSum_curveVal_wordCurve_eq_zero`), so
it is constant on the cosets of `γ_{d+1}` (`Braid.MarkedWord.eq_of_altSum_eq_zero`).

## Main results

* `Braid.BoxFamily.isotopic_link_wordCurve`: a knot that meets the box in the geometric braid of
  a word and follows `K` outside the box is isotopic to the knot of the curve of that word.
* `Braid.BoxFamily.eq_of_mem_lowerCentralSeries`: the statement above.
-/

open scoped Manifold ContDiff Topology
open Set Filter

namespace Braid

namespace BoxFamily

open Traversal BoxTraversal Vassiliev

variable {n : ℕ} {w₁ w₂ : List (Fin (n - 1) × Bool)}
  {k₁ k₂ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}

/-- **The knot with a braid in the box is determined by the braid and the outside.** Let the knot
`k₂` meet the box in the geometric braid of `w₂`, and let the knot `k₁` meet it in the geometric
braid of a word `w₁` with the permutation of `w₂` and be at the same point as `k₂` at every
parameter at which one of them is outside the box. Then `k₁` is isotopic to the knot of the curve
that follows `k₂` outside the box and the braid of `w₁` inside. -/
theorem isotopic_link_wordCurve (h₁ : k₁.carrier ∩ braidBox n = geometricBraid w₁)
    (h₂ : k₂.carrier ∩ braidBox n = geometricBraid w₂)
    (hout : ∀ t : ℝ, k₁ 0 t ∉ braidBox n ∨ k₂ 0 t ∉ braidBox n → k₁ 0 t = k₂ 0 t)
    (hperm : strandPerm w₁ = strandPerm w₂) :
    k₁.IsotopicB (isEmbCurve_wordCurve h₂ hperm).link := by
  refine Knot.Link.isotopic_of_range_subset k₁ _ (fun i => ?_) fun i => ?_
  · rintro _ ⟨t, rfl⟩
    obtain rfl : i = 0 := Subsingleton.elim i 0
    show wordCurve k₂ w₂ w₁ t ∈ range (k₁ 0)
    by_cases hb : k₂ 0 t ∈ braidBox n
    · have hmem : wordCurve k₂ w₂ w₁ t ∈ k₁.carrier ∩ braidBox n := by
        rw [h₁]
        exact wordCurve_mem_geometricBraid h₂ w₁ hb
      obtain ⟨i, t', ht'⟩ := mem_iUnion.1 hmem.1
      exact ⟨t', by rw [← ht', Subsingleton.elim i 0]⟩
    · rw [wordCurve_of_notMem hperm hb, ← hout t (Or.inr hb)]
      exact ⟨t, rfl⟩
  · obtain rfl : i = 0 := Subsingleton.elim i 0
    obtain ⟨t₀, ht₀⟩ := exists_notMem_box h₂
    have hopen : IsOpen {s : ℝ | k₂ 0 s ∉ braidBox n} :=
      (isClosed_braidBox n).isOpen_compl.preimage (continuous_knot k₂)
    have hev : wordCurve k₂ w₂ w₁ =ᶠ[𝓝 t₀] k₁ 0 := by
      filter_upwards [hopen.mem_nhds ht₀] with s hs
      rw [wordCurve_of_notMem hperm hs, ← hout s (Or.inr hs)]
    refine ⟨t₀, t₀, hev.eq_of_nhds, 1, one_pos, ?_⟩
    rw [one_smul]
    exact hev.deriv_eq

/-- **Replacing a braid by a braid congruent to it modulo `γ_{d+1}`.** Let the knots `k₁` and
`k₂` meet the box of the braids on `n` strands exactly in the geometric braids of the words `w₁`
and `w₂`, and be at the same point at every parameter at which one of them is outside the box.
If the braid of `w₂` is pure and the braids of `w₁` and `w₂` differ by an element of the term
`γ_{d+1}` of the lower central series of the pure braid group, then every Vassiliev invariant of
order at most `d` takes the same value on `k₁` and `k₂`. -/
theorem eq_of_mem_lowerCentralSeries {A : Type*} [AddCommGroup A] {d : ℕ}
    {v : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A}
    (hv : Knot.Link.IsVassilievOfOrderLE d v)
    (h₁ : k₁.carrier ∩ braidBox n = geometricBraid w₁)
    (h₂ : k₂.carrier ∩ braidBox n = geometricBraid w₂)
    (hout : ∀ t : ℝ, k₁ 0 t ∉ braidBox n ∨ k₂ 0 t ∉ braidBox n → k₁ 0 t = k₂ 0 t)
    (hp₂ : BraidGroup.mk n (FreeGroup.mk w₂) ∈ PureBraidGroup n)
    (hc : BraidGroup.mk n (FreeGroup.mk w₁) * (BraidGroup.mk n (FreeGroup.mk w₂))⁻¹ ∈
      (PureBraidGroup n).lowerCentralSeries d) :
    v k₁ = v k₂ := by
  have hperm₂ : strandPerm w₂ = 1 := by
    rw [strandPerm_eq_toPerm_inv, PureBraidGroup.mem_iff.1 hp₂, inv_one]
  have hcp : BraidGroup.mk n (FreeGroup.mk w₁) * (BraidGroup.mk n (FreeGroup.mk w₂))⁻¹ ∈
      PureBraidGroup n :=
    Subgroup.lowerCentralSeries_antitone (PureBraidGroup n) (Nat.zero_le d) hc
  have hp₁ : BraidGroup.mk n (FreeGroup.mk w₁) ∈ PureBraidGroup n := by
    have := mul_mem hcp hp₂
    rwa [inv_mul_cancel_right] at this
  have hperm₁ : strandPerm w₁ = 1 := by
    rw [strandPerm_eq_toPerm_inv, PureBraidGroup.mem_iff.1 hp₁, inv_one]
  have hsurj : ∀ b : BraidGroup n, ∃ u : List (Fin (n - 1) × Bool),
      BraidGroup.mk n (FreeGroup.mk u) = b := by
    intro b
    obtain ⟨x, rfl⟩ := BraidGroup.mk_surjective n b
    obtain ⟨u, rfl⟩ := Quot.exists_rep x
    exact ⟨u, rfl⟩
  choose word hword using hsurj
  have hfw : ∀ u : List (Fin (n - 1) × Bool), strandPerm u = 1 →
      curveVal v (wordCurve k₂ w₂ (word (BraidGroup.mk n (FreeGroup.mk u)))) =
        curveVal v (wordCurve k₂ w₂ u) := by
    intro u hu
    refine curveVal_wordCurve_eq_of_mk_eq hv.1 h₂ ?_ (hword _)
    rw [strandPerm_eq_toPerm_inv, hword, ← strandPerm_eq_toPerm_inv, hu, hperm₂]
  have hE := MarkedWord.eq_of_altSum_eq_zero (d := d)
    (fun b : BraidGroup n => curveVal v (wordCurve k₂ w₂ (word b))) (fun k w hw hp hdk => by
      have e : w.altSum (fun u => curveVal v
          (wordCurve k₂ w₂ (word (BraidGroup.mk n (FreeGroup.mk u))))) =
          w.altSum (fun u => curveVal v (wordCurve k₂ w₂ u)) := by
        unfold MarkedWord.altSum
        refine Finset.sum_congr rfl fun ε _ => ?_
        exact congrArg _ (hfw _ (by rw [MarkedWord.strandPerm_resolve, hp]))
      rw [e]
      exact MarkedWord.altSum_curveVal_wordCurve_eq_zero hv h₂ hw (by rw [hp, hperm₂]) hdk)
    hc hp₂
  simp only [inv_mul_cancel_right] at hE
  rw [hfw w₁ hperm₁, hfw w₂ hperm₂, wordCurve_self, curveVal_link,
    curveVal_of_isEmbCurve v (isEmbCurve_wordCurve h₂ (hperm₁.trans hperm₂.symm))] at hE
  rw [← hE]
  exact hv.1 _ _ (isotopic_link_wordCurve h₁ h₂ hout (hperm₁.trans hperm₂.symm))

end BoxFamily

end Braid
