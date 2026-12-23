import Canon.DefectTQFT.Bord.DefectData
import Canon.Lemmas.SimplicialComplex.Pachner.Sphere

/-!
# Joins of plain complexes with transverse spheres

The link of a vertex in a stratified manifold is the join of a plain sphere in the stratum with
the transverse sphere. Here the plain sphere is any finite complex with signs on its facets; the
boundary of a simplex gives `DefectTQFT.StratifiedComplex.joinSphere` back.

Everything here serves the proof that the orbifold of a defect theory is a closed theory.

## Main definitions

* `DefectTQFT.StratifiedComplex.joinPlain`: the join.

## Main results

* `DefectTQFT.StratifiedComplex.joinPlain_boundary`: the case of the boundary of a simplex.
-/

noncomputable section

open Finset Pachner

namespace DefectTQFT.StratifiedComplex

universe u

variable {n : ℕ} {L : Fin (n + 1) → Type u}

open Classical in
/-- The simplices of the complex `P` at even numbers joined with those of `S` at odd ones, for the
faces of `P` with at most `i + 1 - c` vertices, `i` the index of `x`. -/
def joinPlainLabel (c : ℕ) (x : Σ i, L i) (P : Set (Finset ℕ))
    (S : StratifiedComplex L (x.1 + 1)) (u : Finset ℕ) : Option (Σ i, L i) :=
  if u = ∅ ∨ evenPart u ∉ P ∨ (x.1 : ℕ) + 1 < (evenPart u).card + c then none
  else if oddPart u = ∅ then some x else S.label (oddPart u)

/-- The join of the plain complex `P`, with the sign `σ` on each facet listed increasingly, in
the stratum of `x` with the transverse complex `S`. -/
def joinPlain (c : ℕ) (x : Σ i, L i) (P : Set (Finset ℕ)) (hP : IsFiniteComplex P)
    (σ : Finset ℕ → ℤˣ) (S : StratifiedComplex L (x.1 + 1)) : StratifiedComplex L c where
  label := joinPlainLabel c x P S
  label_empty := by simp [joinPlainLabel]
  finite_faces := by
    obtain ⟨U, hU⟩ := hP.bounded
    refine (((U.image (2 * ·)) ∪
      S.vertexFinset.image (2 * · + 1)).powerset.finite_toSet).subset fun u hu => ?_
    simp only [Set.mem_ofPred_eq, joinPlainLabel] at hu
    split_ifs at hu with h h'
    · simp at hu
    all_goals simp only [not_or, not_not] at h
    all_goals refine mem_powerset.2 (subset_of_parts (hU _ h.2.1) ?_)
    · simp [h']
    · exact subset_vertexFinset hu
  isSome_of_subset s t hs hts ht := by
    simp only [joinPlainLabel] at hs ⊢
    have hE : evenPart t ⊆ evenPart s := image_subset_image (filter_subset_filter _ hts)
    have hO : oddPart t ⊆ oddPart s := image_subset_image (filter_subset_filter _ hts)
    split_ifs at hs with h h'
    · simp at hs
    all_goals simp only [not_or, not_not, not_lt] at h
    all_goals rw [if_neg (not_or.2 ⟨ht.ne_empty, not_or.2
      ⟨not_not.2 (hP.mem_of_subset h.2.1 hE),
        not_lt.2 ((Nat.add_le_add_right (card_le_card hE) c).trans h.2.2)⟩⟩)]
    · rw [if_pos (subset_empty.1 (h' ▸ hO))]; simp
    · split_ifs with h''
      · simp
      · exact S.isSome_of_subset hs hO (nonempty_iff_ne_empty.2 h'')
  card_le u y hy := by
    simp only [joinPlainLabel] at hy
    have h2 : u.card ≤ (evenPart u).card + (oddPart u).card :=
      (card_le_card (subset_of_parts subset_rfl subset_rfl)).trans
        ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
    split_ifs at hy with h h'
    all_goals simp only [not_or, not_not, not_lt] at h
    all_goals obtain ⟨-, -, hle⟩ := h
    · obtain rfl := Option.some_inj.1 hy
      rw [h', card_empty] at h2
      omega
    · have h3 := S.card_le hy
      omega
  orient := topOrient (joinPlainLabel c x P S) c fun u =>
    σ (evenPart u) * (if oddPart u = ∅ then 1 else -(S.orient (oddPart u))) *
      shuffleSign ((oddPart u).image (2 * · + 1)) ((evenPart u).image (2 * ·))
  orient_eq_one := topOrient_eq_one _ _ _

/-- The plain boundary of a simplex gives the join with a sphere back. -/
theorem joinPlain_boundary (c : ℕ) (x : Σ i, L i) (o : ℤˣ) (S : StratifiedComplex L (x.1 + 1)) :
    joinPlain c x (boundary (range (x.1 + 1 - c + 1)))
        (isFiniteComplex_boundary (nonempty_range_iff.2 (Nat.succ_ne_zero _)))
        (fun s => o * (-1) ^ ((range (x.1 + 1 - c + 1) \ s).sum id)) S = joinSphere c x o S := by
  classical
  have hlab : joinPlainLabel c x (boundary (range (x.1 + 1 - c + 1))) S = joinLabel c x S := by
    funext u
    simp only [joinPlainLabel, joinLabel]
    congr 1
    refine propext (or_congr_right ⟨?_, ?_⟩)
    · rintro (h | h)
      · exact Or.inl h
      · by_cases hs : evenPart u ⊂ range (x.1 + 1 - c + 1)
        · refine Or.inr ?_
          have := card_lt_card hs
          rw [card_range] at this
          omega
        · exact Or.inl hs
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by omega)
  exact StratifiedComplex.ext hlab (by simp only [joinPlain, joinSphere, hlab])

end DefectTQFT.StratifiedComplex

end
