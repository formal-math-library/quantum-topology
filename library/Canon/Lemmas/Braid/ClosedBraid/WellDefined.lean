import Canon.Lemmas.Braid.ClosedBraid.WordMoves
import Canon.Lemmas.Braid.WordInvariant

/-!
# The closure of a braid does not depend on the word

Two words that represent the same braid have closed braids that are equivalent as oriented
links. Hence any two closures of a braid are equivalent, and conjugate braids have the same
closures.

The closed braids of a word are unchanged, up to equivalence, by a cyclic rotation of the word,
by the cancellation of a letter against its inverse at the end of the word, by the exchange of
two far generators at the end and by the braid relation at the end
(`Canon.Lemmas.Braid.ClosedBraid.WordMoves`); a function on words with these four invariances
descends to the braid group (`Braid.BraidGroup.wordInvariant`).

## Main results

* `Braid.IsClosedBraid.equivalent_of_mk_eq`: closed braids of two words of one braid are
  equivalent oriented links.
* `Braid.IsClosedBraid.exists_isotopic_of_mk_eq`: a closed braid of a word is isotopic to a
  closed braid of any other word of the same braid.
* `Braid.IsClosure.equivalent`: any two closures of a braid are equivalent oriented links.
* `Braid.IsClosure.conj`, `Braid.isClosure_conj_iff`: conjugate braids have the same closures.
-/

open scoped Manifold

namespace Braid

open ClosedBraid

variable {n : ℕ}

/-- The oriented link type of the closed braids of a word, as a set: all links, with any number
of components, that are equivalent as oriented links to a closed braid of the word `w`. -/
def closedBraidClass (w : List (Fin (n - 1) × Bool)) :
    Set (Σ m : ℕ, Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m) :=
  {p | ∃ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) p.1,
    IsClosedBraid w L ∧ L.Equivalent p.2}

/-- A closed braid of a word belongs to the link type of the closed braids of the word. -/
theorem IsClosedBraid.mem_closedBraidClass {w : List (Fin (n - 1) × Bool)} {m : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsClosedBraid w L) : (⟨m, L⟩ : Σ m : ℕ, Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) m) ∈ closedBraidClass w :=
  ⟨L, h, Knot.Link.Equivalent.refl L⟩

/-- If every closed braid of the word `v` is equivalent to a closed braid of the word `v'`, the
two words have the same link type of closed braids. -/
theorem closedBraidClass_eq_of_forall {v v' : List (Fin (n - 1) × Bool)}
    (H : ∀ (m : ℕ) (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m),
      IsClosedBraid v L → ∃ L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3)) m, IsClosedBraid v' L' ∧ L.Equivalent L') :
    closedBraidClass v = closedBraidClass v' := by
  ext ⟨m, K⟩
  constructor
  · rintro ⟨L₀, h₀, e₀⟩
    obtain ⟨L₁, h₁, e₁⟩ := H _ L₀ h₀
    exact ⟨L₁, h₁, e₁.symm.trans e₀⟩
  · rintro ⟨L₀, h₀, e₀⟩
    obtain ⟨Lv, hLv⟩ := exists_isClosedBraid v
    obtain ⟨Lv', hLv', e⟩ := H _ Lv hLv
    have hm : m = numCycles (strandPerm v) := by
      have h1 : m = numCycles (strandPerm v') := h₀.eq_numCycles
      rw [h1]
      exact hLv'.eq_numCycles.symm
    subst hm
    exact ⟨Lv, hLv, e.trans ((hLv'.equivalent h₀).trans e₀)⟩

/-- The link type of the closed braids of a word is unchanged when the first letter is moved to
the end. -/
theorem closedBraidClass_rotate (x : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool)) :
    closedBraidClass (x :: w) = closedBraidClass (w ++ [x]) := by
  refine (closedBraidClass_eq_of_forall fun m L hL => ?_).symm
  obtain ⟨L', hL', hiso⟩ := hL.exists_isotopic_rotate x w
  exact ⟨L', hL', hiso.symm.equivalent⟩

/-- The link type of the closed braids of a word is unchanged by a change of the end of the word
between two layered words with the same permutation. -/
theorem closedBraidClass_append (u : List (Fin (n - 1) × Bool))
    {x y : List (Fin (n - 1) × Bool)} {ρ : Fin n → ℤ} (hx : StrictLayered x ρ)
    (hy : StrictLayered y ρ) (hperm : strandPerm x = strandPerm y) :
    closedBraidClass (u ++ x) = closedBraidClass (u ++ y) := by
  refine closedBraidClass_eq_of_forall fun m L hL => ?_
  obtain ⟨L', hL', hiso⟩ := hL.exists_isotopic_append hx hy hperm
  exact ⟨L', hL', hiso.equivalent⟩

/-- **The closed braid depends only on the braid**: two words that represent the same braid have
the same link type of closed braids. -/
theorem closedBraidClass_eq_of_mk_eq {w w' : List (Fin (n - 1) × Bool)}
    (hw : BraidGroup.mk n (FreeGroup.mk w) = BraidGroup.mk n (FreeGroup.mk w')) :
    closedBraidClass w = closedBraidClass w' := by
  refine BraidGroup.wordInvariant closedBraidClass closedBraidClass_rotate
    (fun u i b => ?_) (fun u i j hij => ?_) (fun u i j hij => ?_) hw
  · have h := closedBraidClass_append u (strictLayered_cancel i b) (strictLayered_nil _)
      (strandPerm_cancel i b)
    rwa [List.append_nil] at h
  · exact closedBraidClass_append u (strictLayered_far hij) (strictLayered_far' hij)
      (strandPerm_far hij)
  · exact closedBraidClass_append u (strictLayered_braid hij) (strictLayered_braid' hij)
      (strandPerm_braid hij)

/-- **Closed braids of two words of one braid are equivalent.** If the words `w` and `w'`
represent the same braid, every closed braid of `w` is equivalent, as an oriented link, to every
closed braid of `w'` with the same number of components. -/
theorem IsClosedBraid.equivalent_of_mk_eq {w w' : List (Fin (n - 1) × Bool)}
    (hw : BraidGroup.mk n (FreeGroup.mk w) = BraidGroup.mk n (FreeGroup.mk w')) {m : ℕ}
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsClosedBraid w L) (h' : IsClosedBraid w' L') : L.Equivalent L' := by
  have hmem := h.mem_closedBraidClass
  rw [closedBraidClass_eq_of_mk_eq hw] at hmem
  obtain ⟨L₀, h₀, e₀⟩ := hmem
  exact e₀.symm.trans (h₀.equivalent h')

/-- A closed braid of a word is isotopic to a closed braid of any other word that represents the
same braid. -/
theorem IsClosedBraid.exists_isotopic_of_mk_eq {w w' : List (Fin (n - 1) × Bool)}
    (hw : BraidGroup.mk n (FreeGroup.mk w) = BraidGroup.mk n (FreeGroup.mk w')) {m : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsClosedBraid w L) :
    ∃ L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m,
      IsClosedBraid w' L' ∧ L.IsotopicB L' := by
  have hmem := h.mem_closedBraidClass
  rw [closedBraidClass_eq_of_mk_eq hw] at hmem
  obtain ⟨L₀, h₀, σ, hσ⟩ := hmem
  exact ⟨L₀.reindex σ, h₀.reindex σ, hσ.symm⟩

/-- **The closure of a braid is well defined**: any two closures of a braid, with the same
number of components, are equivalent as oriented links. -/
theorem IsClosure.equivalent {β : BraidGroup n} {m : ℕ}
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsClosure β L) (h' : IsClosure β L') : L.Equivalent L' := by
  obtain ⟨w, L₀, hw, hL₀, hiso⟩ := h
  obtain ⟨w', L₀', hw', hL₀', hiso'⟩ := h'
  exact hiso.symm.equivalent.trans
    ((hL₀.equivalent_of_mk_eq (hw.trans hw'.symm) hL₀').trans hiso'.equivalent)

/-- **Conjugate braids have the same closures**: a closure of a braid `β` is a closure of every
conjugate `γ * β * γ⁻¹`. -/
theorem IsClosure.conj {β : BraidGroup n} {m : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsClosure β L) (γ : BraidGroup n) : IsClosure (γ * β * γ⁻¹) L := by
  obtain ⟨w, L₀, rfl, hL₀, hiso⟩ := h
  obtain ⟨x, rfl⟩ := BraidGroup.mk_surjective n γ
  obtain ⟨g, rfl⟩ : ∃ g, FreeGroup.mk g = x := Quot.exists_rep x
  have hword : BraidGroup.mk n (FreeGroup.mk (g ++ (w ++ FreeGroup.invRev g))) =
      BraidGroup.mk n (FreeGroup.mk g) * BraidGroup.mk n (FreeGroup.mk w) *
        (BraidGroup.mk n (FreeGroup.mk g))⁻¹ := by
    rw [← map_inv, ← map_mul, ← map_mul, FreeGroup.inv_mk, FreeGroup.mul_mk, FreeGroup.mul_mk,
      List.append_assoc]
  have hback : BraidGroup.mk n (FreeGroup.mk ((w ++ FreeGroup.invRev g) ++ g)) =
      BraidGroup.mk n (FreeGroup.mk w) := by
    have h1 : (FreeGroup.mk ((w ++ FreeGroup.invRev g) ++ g) : FreeGroup (Fin (n - 1))) =
        FreeGroup.mk w * (FreeGroup.mk g)⁻¹ * FreeGroup.mk g := by
      rw [FreeGroup.inv_mk, FreeGroup.mul_mk, FreeGroup.mul_mk]
    rw [h1, inv_mul_cancel_right]
  have hclass : closedBraidClass (g ++ (w ++ FreeGroup.invRev g)) = closedBraidClass w :=
    (BraidGroup.wordInvariant_rotate closedBraidClass closedBraidClass_rotate g _).trans
      (closedBraidClass_eq_of_mk_eq hback)
  have hmem := hL₀.mem_closedBraidClass
  rw [← hclass] at hmem
  obtain ⟨L₁, h₁, e₁⟩ := hmem
  rw [← hword]
  exact ((isClosure_of_isClosedBraid h₁).of_equivalent e₁).of_isotopic hiso

/-- A link is a closure of a conjugate of a braid if and only if it is a closure of the braid. -/
theorem isClosure_conj_iff {β : BraidGroup n} (γ : BraidGroup n) {m : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m} :
    IsClosure (γ * β * γ⁻¹) L ↔ IsClosure β L := by
  refine ⟨fun h => ?_, fun h => h.conj γ⟩
  have h' := h.conj γ⁻¹
  have e : γ⁻¹ * (γ * β * γ⁻¹) * γ⁻¹⁻¹ = β := by group
  rwa [e] at h'

end Braid
