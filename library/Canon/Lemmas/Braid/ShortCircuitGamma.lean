/-
Short-circuit closures, their diagrams, and the lower central series.
-/
import Canon.Knot.FiniteType
import Canon.Lemmas.Braid.PassageTable
import Canon.Lemmas.Braid.ShortCircuitLevel
import Canon.Lemmas.Braid.ShortCircuitUnknot
import Canon.Lemmas.Braid.ShortCircuitWord
import Canon.Lemmas.Diagram.ExistsCode
import Canon.Lemmas.Knot.LinearIsotopy

/-!
# Short-circuit closures and the lower central series

Two knots in short-circuit position for braid words with the same letters, on any two numbers of
strands, have a common diagram: the closing arcs do not matter. Hence the two closures of an
element of `P_∞` have a common diagram, and two γ_{d+1}-equivalent knots are not told apart by a
Vassiliev invariant of order at most `d` that is determined by the diagrams of a knot.

## Main results

* `Braid.IsShortCircuitClosure.InPosition.exists_isDiagramOf`: knots in short-circuit position
  for words with the same letters have a common diagram.
* `Braid.IsShortCircuitClosure.exists_isDiagramOf`: two short-circuit closures of one element of
  `P_∞` have a common diagram.
* `Braid.GammaEquivalent.eq_of_isVassilievOfOrderLE`: a Vassiliev invariant of order at most `d`
  that takes the same value on knots with a common diagram takes the same value on
  γ_{d+1}-equivalent knots.
-/

open scoped Manifold
open Set

namespace Braid

open Traversal InfinitePureBraidGroup PureBraidGroup

/-! ### Words on more strands -/

namespace IsShortCircuitClosure

variable {n : ℕ}

/-- A braid word on `n` strands, read as a word on `n + 1` strands. -/
def wordSucc (w : List (Fin (n - 1) × Bool)) : List (Fin (n + 1 - 1) × Bool) :=
  w.map fun a => (⟨a.1.val, by have := a.1.isLt; omega⟩, a.2)

/-- A word read on one more strand has the same letters. -/
theorem natWord_wordSucc (w : List (Fin (n - 1) × Bool)) : natWord (wordSucc w) = natWord w := by
  unfold natWord wordSucc
  rw [List.map_map]
  rfl

/-- The braid of a word read on one more strand is the braid of the word with a straight strand
added. -/
theorem mk_wordSucc (w : List (Fin (n - 1) × Bool)) :
    BraidGroup.mk (n + 1) (FreeGroup.mk (wordSucc w)) =
      BraidGroup.inclSucc n (BraidGroup.mk n (FreeGroup.mk w)) := by
  have h : (BraidGroup.mk (n + 1)).comp (FreeGroup.map
      fun i : Fin (n - 1) => (⟨i.val, by have := i.isLt; omega⟩ : Fin (n + 1 - 1))) =
      (BraidGroup.inclSucc n).comp (BraidGroup.mk n) := by
    ext i
    simp only [MonoidHom.comp_apply, FreeGroup.map.of, BraidGroup.mk_of, BraidGroup.inclSucc_σ]
  have h2 := congrArg (fun φ => φ (FreeGroup.mk w)) h
  simp only [MonoidHom.comp_apply, FreeGroup.map.mk] at h2
  exact h2

/-- A word of the iterated stabilisation of a pure braid, with the letters of a word of the
braid. -/
theorem exists_word_stabiliseLE {i j : ℕ} (hij : i ≤ j) (w : List (Fin (2 * i + 1 - 1) × Bool))
    (hw : BraidGroup.mk (2 * i + 1) (FreeGroup.mk w) ∈ PureBraidGroup (2 * i + 1)) :
    ∃ u : List (Fin (2 * j + 1 - 1) × Bool), natWord u = natWord w ∧
      BraidGroup.mk (2 * j + 1) (FreeGroup.mk u) =
        (stabiliseLE hij ⟨_, hw⟩ : ↥(PureBraidGroup (2 * j + 1))) := by
  induction j, hij using Nat.le_induction with
  | base => exact ⟨w, rfl, by rw [stabiliseLE_self]⟩
  | succ m hm ih =>
    obtain ⟨u, hu, hmk⟩ := ih
    refine ⟨(wordSucc (wordSucc u) : List (Fin (2 * m + 1 + 1 + 1 - 1) × Bool)), ?_, ?_⟩
    · exact (natWord_wordSucc _).trans ((natWord_wordSucc u).trans hu)
    · rw [stabiliseLE_step hm]
      show BraidGroup.mk (2 * m + 1 + 1 + 1) (FreeGroup.mk (wordSucc (wordSucc u))) =
        BraidGroup.inclSucc (2 * m + 1 + 1) (BraidGroup.inclSucc (2 * m + 1)
          (stabiliseLE hm ⟨_, hw⟩ : ↥(PureBraidGroup (2 * m + 1))))
      rw [mk_wordSucc, mk_wordSucc, hmk]

/-- A word of a pure braid does not permute the strands. -/
theorem strandPerm_eq_one {w : List (Fin (n - 1) × Bool)}
    (hw : BraidGroup.mk n (FreeGroup.mk w) ∈ PureBraidGroup n) : strandPerm w = 1 := by
  rw [strandPerm_eq_toPerm_inv, PureBraidGroup.mem_iff.1 hw, inv_one]

/-! ### A common diagram -/

/-- **Knots in short-circuit position for words with the same letters have a common diagram.**
Let `K` and `K'` be in short-circuit position for two words that do not permute the strands, on
`2 * a + 1` and on `2 * b + 1` strands, and let the two words have the same letters. Then some
diagram code with a direction is a diagram of both knots. -/
theorem InPosition.exists_isDiagramOf {a b : ℕ} {w : List (Fin (2 * a + 1 - 1) × Bool)}
    {w' : List (Fin (2 * b + 1 - 1) × Bool)}
    {K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : InPosition w K) (hK' : InPosition w' K') (hw : strandPerm w = 1)
    (hw' : strandPerm w' = 1) (h : natWord w = natWord w') :
    ∃ (P : Diagram.PD) (o : P.Orientation), P.IsDiagramOf o K ∧ P.IsDiagramOf o K' := by
  obtain ⟨hbox, hplane, hT, hB, hback⟩ := hK
  obtain ⟨hbox', hplane', hT', hB', hback'⟩ := hK'
  by_cases hne : natWord w = []
  · -- both knots are trivial
    have e : w = [] := List.map_eq_nil_iff.1 hne
    have e' : w' = [] := List.map_eq_nil_iff.1 (h ▸ hne)
    subst e
    subst e'
    have h1 : K.IsotopicB Knot.unknot := isotopic_unknot_of_mk_eq_one hbox hplane (map_one _)
    have h2 : K'.IsotopicB Knot.unknot := isotopic_unknot_of_mk_eq_one hbox' hplane' (map_one _)
    obtain ⟨P, o, hP⟩ := Diagram.PD.exists_isDiagramOf_link Knot.unknot
    exact ⟨P, o, hP.of_isotopic h1.symm, hP.of_isotopic h2.symm⟩
  · have hletters : ∀ x ∈ natWord w, x.1 + 1 < min (2 * a + 1) (2 * b + 1) := by
      intro x hx
      have h1 : x.1 + 1 < 2 * a + 1 := by
        obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
        have := c.1.isLt
        show c.1.val + 1 < 2 * a + 1
        omega
      have h2 : x.1 + 1 < 2 * b + 1 := by
        rw [h] at hx
        obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
        have := c.1.isLt
        show c.1.val + 1 < 2 * b + 1
        omega
      exact lt_min h1 h2
    obtain ⟨P, o, hP⟩ := exists_isDiagramOf_of_natWord (natWord w) hletters hne
    obtain ⟨s, t, htr⟩ := exists_isTraversal hw hbox hT hB hback
    obtain ⟨s', t', htr'⟩ := exists_isTraversal hw' hbox' hT' hB' hback'
    exact ⟨P, o,
      (hP (2 * a + 1) w K s t (by omega) (min_le_left _ _) rfl hbox hplane htr).of_isotopic
        (K.isotopic_mapEquiv_rotX _).symm,
      (hP (2 * b + 1) w' K' s' t' (by omega) (min_le_right _ _) h.symm hbox' hplane'
        htr').of_isotopic (K'.isotopic_mapEquiv_rotX _).symm⟩

/-- Two knots in short-circuit position for pure braids that give the same element of `P_∞`, the
second on at least as many strands as the first, have a common diagram. -/
theorem InPosition.exists_isDiagramOf_of_le {a b : ℕ} (hab : a ≤ b)
    {w₁ : List (Fin (2 * a + 1 - 1) × Bool)} {w₂ : List (Fin (2 * b + 1 - 1) × Bool)}
    (hw₁ : BraidGroup.mk (2 * a + 1) (FreeGroup.mk w₁) ∈ PureBraidGroup (2 * a + 1))
    (hw₂ : BraidGroup.mk (2 * b + 1) (FreeGroup.mk w₂) ∈ PureBraidGroup (2 * b + 1))
    {k₁ k₂ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h₁ : InPosition w₁ k₁) (h₂ : InPosition w₂ k₂)
    (e : InfinitePureBraidGroup.of a ⟨_, hw₁⟩ = InfinitePureBraidGroup.of b ⟨_, hw₂⟩) :
    ∃ (P : Diagram.PD) (o : P.Orientation), P.IsDiagramOf o k₁ ∧ P.IsDiagramOf o k₂ := by
  have e1 : stabiliseLE hab ⟨_, hw₁⟩ = (⟨_, hw₂⟩ : ↥(PureBraidGroup (2 * b + 1))) := by
    apply DirectLimit.mk_injective (f := fun _ _ h => stabiliseLE h)
      (fun _ _ h => injective_stabiliseLE h) b
    exact (of_apply_stabiliseLE hab _).trans e
  obtain ⟨u, hnat, hu⟩ := exists_word_stabiliseLE hab w₁ hw₁
  rw [e1] at hu
  obtain ⟨K', hiso, hK'⟩ := h₂.exists_isotopic_of_mk_eq hu.symm
  have hup : BraidGroup.mk (2 * b + 1) (FreeGroup.mk u) ∈ PureBraidGroup (2 * b + 1) := by
    rw [hu]
    exact hw₂
  obtain ⟨P, o, hP1, hP2⟩ := hK'.exists_isDiagramOf h₁ (strandPerm_eq_one hup)
    (strandPerm_eq_one hw₁) hnat
  exact ⟨P, o, hP2, hP1.of_isotopic hiso.symm⟩

/-- **Two short-circuit closures of one element of `P_∞` have a common diagram.** The number of
strands, the word and the closing arcs that are chosen for the closure do not change the diagram
of the knot, read off the word. -/
theorem exists_isDiagramOf {x : InfinitePureBraidGroup}
    {K₁ K₂ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h₁ : IsShortCircuitClosure x K₁) (h₂ : IsShortCircuitClosure x K₂) :
    ∃ (P : Diagram.PD) (o : P.Orientation), P.IsDiagramOf o K₁ ∧ P.IsDiagramOf o K₂ := by
  obtain ⟨a, w₁, hw₁, e₁, k₁, hi₁, hp₁⟩ := h₁
  obtain ⟨b, w₂, hw₂, e₂, k₂, hi₂, hp₂⟩ := h₂
  rcases le_total a b with hab | hba
  · obtain ⟨P, o, hP1, hP2⟩ :=
      InPosition.exists_isDiagramOf_of_le hab hw₁ hw₂ hp₁ hp₂ (e₁.trans e₂.symm)
    exact ⟨P, o, hP1.of_isotopic hi₁, hP2.of_isotopic hi₂⟩
  · obtain ⟨P, o, hP2, hP1⟩ :=
      InPosition.exists_isDiagramOf_of_le hba hw₂ hw₁ hp₂ hp₁ (e₂.trans e₁.symm)
    exact ⟨P, o, hP1.of_isotopic hi₁, hP2.of_isotopic hi₂⟩

/-! ### The lower central series -/

/-- Two knots in short-circuit position for pure braids that differ, in `P_∞`, by an element of
the term `γ_{d+1}` of the lower central series, the second on at least as many strands as the
first, have the same value under a Vassiliev invariant of order at most `d` that is determined
by the diagrams of a knot. -/
theorem InPosition.eq_of_mem_lowerCentralSeries {A : Type*} [AddCommGroup A] {d : ℕ}
    {v : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A}
    (hv : Knot.Link.IsVassilievOfOrderLE d v)
    (hdiag : ∀ (K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
      (P : Diagram.PD) (o : P.Orientation), P.IsDiagramOf o K → P.IsDiagramOf o K' → v K = v K')
    {a b : ℕ} (hab : a ≤ b)
    {w₁ : List (Fin (2 * a + 1 - 1) × Bool)} {w₂ : List (Fin (2 * b + 1 - 1) × Bool)}
    (hw₁ : BraidGroup.mk (2 * a + 1) (FreeGroup.mk w₁) ∈ PureBraidGroup (2 * a + 1))
    (hw₂ : BraidGroup.mk (2 * b + 1) (FreeGroup.mk w₂) ∈ PureBraidGroup (2 * b + 1))
    {k₁ k₂ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h₁ : InPosition w₁ k₁) (h₂ : InPosition w₂ k₂)
    (h : InfinitePureBraidGroup.of a ⟨_, hw₁⟩ * (InfinitePureBraidGroup.of b ⟨_, hw₂⟩)⁻¹ ∈
      (⊤ : Subgroup InfinitePureBraidGroup).lowerCentralSeries d) :
    v k₁ = v k₂ := by
  have hmem := stabiliseLE_mul_inv_mem d hab ⟨_, hw₁⟩ ⟨_, hw₂⟩ h
  obtain ⟨u, hnat, hu⟩ := exists_word_stabiliseLE hab w₁ hw₁
  have hup : BraidGroup.mk (2 * b + 1) (FreeGroup.mk u) ∈ PureBraidGroup (2 * b + 1) := by
    rw [hu]
    exact Subtype.property _
  have hc : BraidGroup.mk (2 * b + 1) (FreeGroup.mk u) *
      (BraidGroup.mk (2 * b + 1) (FreeGroup.mk w₂))⁻¹ ∈
        (PureBraidGroup (2 * b + 1)).lowerCentralSeries d := by
    rw [← Subgroup.top_subtype_lowerCentralSeries]
    refine ⟨_, hmem, ?_⟩
    rw [hu]
    rfl
  obtain ⟨K', hK', hout⟩ := h₂.exists_word (strandPerm_eq_one hw₂) (strandPerm_eq_one hup)
  have e1 : v K' = v k₂ := BoxFamily.eq_of_mem_lowerCentralSeries hv hK'.1 h₂.1 hout hw₂ hc
  obtain ⟨P, o, hP1, hP2⟩ := hK'.exists_isDiagramOf h₁ (strandPerm_eq_one hup)
    (strandPerm_eq_one hw₁) hnat
  exact (hdiag _ _ P o hP1 hP2).symm.trans e1

end IsShortCircuitClosure

/-- **γ_{d+1}-equivalent knots and Vassiliev invariants of order at most `d`.** A Vassiliev
invariant of order at most `d` that takes the same value on any two knots with a common diagram
takes the same value on any two γ_{d+1}-equivalent knots. -/
theorem GammaEquivalent.eq_of_isVassilievOfOrderLE {A : Type*} [AddCommGroup A] {d : ℕ}
    {v : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A}
    (hv : Knot.Link.IsVassilievOfOrderLE d v)
    (hdiag : ∀ (K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
      (P : Diagram.PD) (o : P.Orientation), P.IsDiagramOf o K → P.IsDiagramOf o K' → v K = v K')
    {K₁ K₂ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : GammaEquivalent (d + 1) K₁ K₂) : v K₁ = v K₂ := by
  obtain ⟨x₁, x₂, ⟨a, w₁, hw₁, rfl, k₁, hi₁, hp₁⟩, ⟨b, w₂, hw₂, rfl, k₂, hi₂, hp₂⟩, hmem⟩ := h
  change _ ∈ (⊤ : Subgroup InfinitePureBraidGroup).lowerCentralSeries d at hmem
  rw [← hv.1 _ _ hi₁, ← hv.1 _ _ hi₂]
  rcases le_total a b with hab | hba
  · exact IsShortCircuitClosure.InPosition.eq_of_mem_lowerCentralSeries hv hdiag hab hw₁ hw₂
      hp₁ hp₂ hmem
  · have hmem' := inv_mem hmem
    rw [mul_inv_rev, inv_inv] at hmem'
    exact (IsShortCircuitClosure.InPosition.eq_of_mem_lowerCentralSeries hv hdiag hba hw₂ hw₁
      hp₂ hp₁ hmem').symm

end Braid
