/-
The modules of the diagonal diagram of the solid torus.
-/
import Canon.BorderedFloer.Invariants
import Canon.Lemmas.BorderedFloer.DiagonalTorus.Symmetry
import Canon.Lemmas.BorderedFloer.CountModule.EndsParity

/-!
# The type A module and the type D structure of the diagonal diagram

For the complex structure of the torus exactly two counts are one, those of the two triangles.  So
the counts satisfy the A∞ relations without further input: no two curves can follow one another,
and no short chord is a resolved or a joined one.

## Main results

* `BorderedFloer.DiagonalCounts.curveCount_eq`: all counts.
* `BorderedFloer.DiagonalCounts.exists_typeAModule`: the type A module.
* `BorderedFloer.DiagonalCounts.typeDCoefficient_eq`: the type D coefficients.
* `BorderedFloer.DiagonalCounts.exists_typeDStructure`: the type D structure.
-/

noncomputable section

namespace BorderedFloer.DiagonalCounts

open scoped Manifold ContDiff Real Topology
open Set Filter HeegaardFloer BorderedFloer
open BorderedFloer.AnalyticDiagramTest
open BorderedFloer.TriangleCurve (start finish structureFamily)

/-- The generators are finitely many. -/
instance : Fintype diagonalTorus.Generator := by
  classical
  exact ⟨{start, finish}, fun x => by simpa using generator_eq x⟩

open Classical in
/-- **All counts.**  The two short chords in the sectors of the triangles lead from the first
generator to the second, once each. -/
theorem curveCount_eq (x y : diagonalTorus.Generator) (ρs : List (Finset (Fin 4 × Fin 4))) :
    diagonalTorus.curveCount structureFamily x y ρs =
      if x = start ∧ y = finish ∧ (ρs = [{(0, 1)}] ∨ ρs = [{(2, 3)}]) then 1 else 0 := by
  split_ifs with h
  · obtain ⟨rfl, rfl, rfl | rfl⟩ := h
    exacts [TriangleCurve.curveCount_triangle, curveCount_lower]
  · by_contra hne
    exact h (eq_of_curveCount_ne_zero univ_mem (TriangleCurve.structureFamily_mem univ) hne)

/-- Two curves never follow one another. -/
theorem curveCount_mul_eq_zero (x y z : diagonalTorus.Generator)
    (ρs σs : List (Finset (Fin 4 × Fin 4))) :
    diagonalTorus.curveCount structureFamily x y ρs *
      diagonalTorus.curveCount structureFamily y z σs = 0 := by
  classical
  rw [curveCount_eq, curveCount_eq]
  split_ifs with h₁ h₂
  · exact absurd (h₂.1.symm.trans h₁.2.1) start_ne_finish
  all_goals simp

/-- No resolution is one chord, and of two sets of upward chords no collision is one short
chord. -/
theorem no_short_end {c : Fin 4 × Fin 4} (hc : c = (0, 1) ∨ c = (2, 3))
    (ρ σ : Finset (Fin 4 × Fin 4)) :
    ¬ IsResolution ρ {c} ∧
      ((∀ a ∈ ρ, a.1 < a.2) → (∀ a ∈ σ, a.1 < a.2) → ρ.Nonempty → σ.Nonempty →
        ¬ IsCollision ρ σ {c}) := by
  constructor
  · rintro ⟨i, j, m, l, hij, -, -, -, -, h⟩
    have h1 : (i, m) ∈ ({c} : Finset (Fin 4 × Fin 4)) := by rw [h]; simp
    have h2 : (j, l) ∈ ({c} : Finset (Fin 4 × Fin 4)) := by rw [h]; simp
    exact hij.ne (congrArg Prod.fst
      ((Finset.mem_singleton.1 h1).trans (Finset.mem_singleton.1 h2).symm))
  · rintro hρ hσ ⟨a, ha⟩ ⟨b, hb⟩ ⟨hd, h⟩
    have hmem : ∀ e, e ∈ keptLeft ρ σ ∪ keptRight ρ σ ∪ joinedChords ρ σ → e = c := fun e he =>
      Finset.mem_singleton.1 (h ▸ he)
    by_cases hj : ∃ a ∈ ρ, ∃ b ∈ σ, a.2 = b.1
    · obtain ⟨a', ha', b', hb', e⟩ := hj
      have h1 := hmem (a'.1, b'.2) (mem_collision.2 (Or.inr (Or.inr ⟨a', ha', b', hb', e, rfl⟩)))
      have h2 : (a'.1 : ℕ) + 2 ≤ b'.2 := by
        have := hρ a' ha'
        have := hσ b' hb'
        have := congrArg Fin.val e
        omega
      rcases hc with rfl | rfl <;>
        · obtain ⟨e1, e2⟩ := Prod.mk.inj h1
          rw [e1, e2] at h2
          exact absurd h2 (by decide)
    · push Not at hj
      have hl : a ∈ keptLeft ρ σ := by
        simpa [keptLeft, ha] using fun b' c' hb' => hj a ha (b', c') hb'
      have hr : b ∈ keptRight ρ σ := by
        simpa [keptRight, hb] using fun a' c' ha' => hj (a', c') ha' b hb
      have h1 := hmem a (by simp [hl])
      have h2 := hmem b (by simp [hr])
      exact Finset.disjoint_left.1 hd hl (h1.trans h2.symm ▸ hr)

/-- The sets of chords of a chain go upwards. -/
theorem upward_of_chain : ∀ (ρs : List (Finset (Fin 4 × Fin 4))) (s : Finset (Fin 2)),
    IsChordChain torusCircle s ρs → ∀ ρ ∈ ρs, ∀ a ∈ ρ, a.1 < a.2
  | [], _, _, _, h, _, _ => absurd h (List.not_mem_nil)
  | σ :: rest, _, ⟨⟨f, _, hm, _⟩, hrest⟩, ρ, h, a, ha => by
    rcases List.mem_cons.1 h with rfl | h'
    · subst hm
      obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 ha
      exact lt_of_le_of_ne (f.2.1 _ _ h1) h2
    · exact upward_of_chain rest _ hrest ρ h' a ha

/-- The counts satisfy the parity identity. -/
theorem countParity_diagonal : CountParity diagonalTorus structureFamily := by
  classical
  intro x z ρs hne hchain
  have hV := TriangleCurve.structureFamily_mem univ
  have hF : ∀ t, diagonalTorus.curveCount structureFamily x z t ≠ 0 →
      IsChordChain torusCircle (diagonalTorus.occupied x) t := fun t ht =>
    isChordChain_of_curveCount isOpen_univ trivial hV ht
  have hshort : ∀ t, diagonalTorus.curveCount structureFamily x z t ≠ 0 →
      ∃ c : Fin 4 × Fin 4, (c = (0, 1) ∨ c = (2, 3)) ∧ t = [{c}] := fun t ht => by
    rcases (eq_of_curveCount_ne_zero univ_mem hV ht).2.2 with h | h
    exacts [⟨_, Or.inl rfl, h⟩, ⟨_, Or.inr rfl, h⟩]
  have hup := upward_of_chain ρs _ hchain
  rw [Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun j _ => curveCount_mul_eq_zero _ _ _ _ _,
    chordDiffTerms_eq ρs _ _ hchain hF, chordMergeTerms_eq ρs _ _ hne hchain hF]
  rw [Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun τ hτ => ?_,
    Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun τ hτ => ?_]
  · simp
  · by_contra h0
    obtain ⟨c, hc, e⟩ := hshort _ h0
    have hl := congrArg List.length e
    simp at hl
    obtain ⟨hτc, -⟩ := (Finset.mem_filter.1 hτ).2
    have he : τ = {c} := by
      have := congrArg (fun t => t[(l : ℕ)]?) e
      obtain ⟨l, hl'⟩ := l
      obtain rfl : l = 0 := by omega
      simpa using this
    exact (no_short_end hc _ _).2 (hup _ (List.getElem_mem _)) (hup _ (List.getElem_mem _))
      (hne _ (List.getElem_mem _)) (hne _ (List.getElem_mem _)) (he ▸ hτc)
  · by_contra h0
    obtain ⟨c, hc, e⟩ := hshort _ h0
    obtain ⟨hτc, -⟩ := (Finset.mem_filter.1 hτ).2
    have he : τ = {c} := by
      have hmem : τ ∈ ρs.set (l : ℕ) τ := List.mem_set l.2 τ
      rw [e] at hmem
      simpa using hmem
    exact (no_short_end hc _ ∅).1 (he ▸ hτc)

/-- **The type A module of the diagonal diagram.** -/
theorem exists_typeAModule :
    ∃ M : AInfinityModule (borderedDGA torusCircle),
      diagonalTorus.IsTypeAModule structureFamily M :=
  exists_isTypeAModule_of_parity
    ⟨univ, univ_mem, TriangleCurve.structureFamily_mem univ⟩
    (endsOccupied_of_split isOpen_univ trivial (TriangleCurve.structureFamily_mem univ))
    countParity_diagonal

/-! ### Type D -/

open MatchedAlgebra

/-- The differential of a chord between neighbouring points vanishes. -/
theorem differential_short {c : Fin 4 × Fin 4} (hc : c = (0, 1) ∨ c = (2, 3)) :
    differential (chordElement torusCircle.reverse {c}) = 0 := by
  classical
  rw [eq_sum_coeffAt (differential (chordElement torusCircle.reverse {c}))]
  refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun ρ' _ => ?_
  have h : (differential (chordElement torusCircle.reverse {c})).coeffAt s ρ' = 0 := by
    change diffConstant torusCircle.reverse s {c} ρ' = 0
    rw [diffConstant_eq, if_neg]
    rintro ⟨-, -, ⟨i, j, m, l, hij, hjm, hml, hil, -, -⟩, -⟩
    have e := Finset.mem_singleton.1 hil
    rcases hc with rfl | rfl <;>
      · obtain ⟨e1, e2⟩ := Prod.mk.inj e
        have := congrArg Fin.val e1
        have := congrArg Fin.val e2
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at *
        norm_num at *
        omega
  rw [h, zero_smul]

/-- **The coefficients of `δ¹`.**  From the first generator to the second there are the reversed
elements of the two chords, between the idempotents, and all others vanish. -/
theorem typeDCoefficient_eq (x y : diagonalTorus.Generator) [Decidable (x = start ∧ y = finish)] :
    diagonalTorus.typeDCoefficient structureFamily x y =
      if x = start ∧ y = finish then
        idempotent torusCircle.reverse ({1} : Finset (Fin 2)) *
          (chordElement torusCircle.reverse {((2 : Fin 4), (3 : Fin 4))} +
            chordElement torusCircle.reverse {((0 : Fin 4), (1 : Fin 4))}) *
          idempotent torusCircle.reverse ({0} : Finset (Fin 2))
      else 0 := by
  classical
  rw [AnalyticBorderedDiagram.typeDCoefficient]
  have hl : ∀ (l : List (Fin 4 × Fin 4)) (c : Fin 4 × Fin 4),
      (l.map fun c => ({c} : Finset (Fin 4 × Fin 4))) = [{c}] → l = [c] := fun l c e => by
    rcases l with _ | ⟨d, _ | ⟨d', l⟩⟩ <;> simp at e
    rw [e]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    rw [finsum_eq_sum_of_support_subset _
      (s := {[((0 : Fin 4), (1 : Fin 4))], [((2 : Fin 4), (3 : Fin 4))]}) (fun l hl' => ?_),
      Finset.sum_pair (by decide), curveCount_eq, curveCount_eq,
      if_pos ⟨rfl, rfl, Or.inl rfl⟩, if_pos ⟨rfl, rfl, Or.inr rfl⟩, one_smul, one_smul,
      occupied_eq.1, occupied_eq.2,
      show ({(0 : Fin 2)} : Finset (Fin 2))ᶜ = {1} by decide,
      show ({(1 : Fin 2)} : Finset (Fin 2))ᶜ = {0} by decide]
    · simp only [AnalyticBorderedDiagram.reversedChordProduct, List.map_singleton,
        List.prod_singleton]
      rfl
    · rw [Function.mem_support, curveCount_eq] at hl'
      by_contra hne
      refine hl' ?_
      rw [if_neg, zero_smul]
      rintro ⟨-, -, e | e⟩ <;> exact hne (by simp [hl l _ e])
  · rw [finsum_eq_zero_of_forall_eq_zero fun l => ?_, mul_zero, zero_mul]
    rw [curveCount_eq, if_neg fun e => h ⟨e.1, e.2.1⟩, zero_smul]

/-- **The type D structure of the diagonal diagram.** -/
theorem exists_typeDStructure :
    ∃ N : TypeDStructure (borderedDGA torusCircle.reverse),
      diagonalTorus.IsTypeDStructure structureFamily N := by
  classical
  refine exists_isTypeDStructure _ _ ⟨univ, univ_mem, TriangleCurve.structureFamily_mem univ⟩ ?_
  ext x z : 1
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply,
    Matrix.zero_apply]
  rw [Finset.sum_eq_zero fun y _ => ?_, zero_add]
  · rw [typeDCoefficient_eq]
    split_ifs
    · show differential _ = 0
      simp [differential_mul, differential_idempotent, differential_short (Or.inl rfl),
        differential_short (Or.inr rfl)]
    · exact map_zero _
  · rw [typeDCoefficient_eq, typeDCoefficient_eq]
    split_ifs with h₁ h₂
    · exact absurd (h₂.1.symm.trans h₁.2) start_ne_finish
    all_goals simp

end BorderedFloer.DiagonalCounts

end
