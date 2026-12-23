/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Glued
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.StageColourings
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.BookTransfer

/-!
# The state sum of a cut book as an open product of transfer steps

The system of a cut book is glued off its free faces when the book is.  So its state sum with a
functional of the colours of the free faces is, with the labels on the other classes fixed, the
product over the flips of the steps between colourings of two consecutive stages, closed off the
cut and weighted by the functional at the two ends over the cut.

## Main definitions

* `FieldTheoryResults.CutBook.endFace`: the free faces by the triangles of the cut, at the end and the start.
* `FieldTheoryResults.CutBook.cutSide`: the middle of a side of a triangle of a stage in the cut book.
* `FieldTheoryResults.CutBook.EndsAgree`: sides with one middle at the cut have one label.
* `FieldTheoryResults.CutBook.cutColours`: the colours allowed at a triangle.

## Main results

* `FieldTheoryResults.CutBook.systemSumWith_cutSystem`: the sum with a functional of the free colours.
-/

open Function Set
open scoped Classical

universe w'

noncomputable section

namespace FieldTheoryResults.CutBook

open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open FieldTheoryResults.RimSystem StateSum

variable {Y M N : Type} [TopologicalSpace Y] [TopologicalSpace M] [TopologicalSpace N] {U : Set Y}
  {μ : Y → Y} {L : Layering Y U μ} {S : Set (Fin L.size)} {f : C(Y × Icc (0 : ℝ) 1, M)}
  {g : C(Y × Icc (0 : ℝ) 1, N)} [T2Space M] [T2Space N] (hf : IsBookMap U μ f)
  (hg : L.IsCutMap S f g)

variable (L S) in
/-- The free faces of the triangles of the cut, at the end and at the start. -/
def endFace : S ⊕ S → Fin L.flips × Fin 4 :=
  Sum.elim (fun i => lastFace L i) fun i => firstFace L i

/-- The free faces are those at the two ends of the triangles of the cut. -/
theorem mate_eq_none_iff (a : Fin L.flips × Fin 4) :
    (Layering.cutSystem hf hg).mate a = none ↔ ∃ i, endFace L S i = a := by
  refine (Layering.cutMate_eq_none.trans (isCut_iff L S a)).trans ⟨?_, ?_⟩
  · rintro ⟨i, hi, rfl | rfl⟩
    exacts [⟨.inl ⟨i, hi⟩, rfl⟩, ⟨.inr ⟨i, hi⟩, rfl⟩]
  · rintro ⟨i | i, rfl⟩
    exacts [⟨i, i.2, Or.inl rfl⟩, ⟨i, i.2, Or.inr rfl⟩]

/-- The middle of the side opposite the corner `m` of a triangle of a stage, in the cut book. -/
def cutSide (k : ℕ) (i : Fin L.size) : Fin 3 → N :=
  (Layering.cutSystem hf hg).sideCentre (sideFace L k i)

/-- The sides of a face are those of the triangles next to it on its side of the seam. -/
theorem sideCentre_atSide {k : ℕ} (hk : k ≤ L.flips) {i : Fin L.size}
    {a : Fin L.flips × Fin 4} (ha : AtSide L S k i a) :
    (Layering.cutSystem hf hg).sideCentre a = cutSide hf hg k i :=
  eq_of_atSide hf (φ := (Layering.cutSystem hf hg).sideCentre)
    (fun b hb => funext fun m => ((Layering.cutSystem hf hg).sideCentre_mate
      (show L.cutMate S b = some (L.partner b) from if_neg hb) m).symm)
    hk ha (Or.inl (atStage_sideFace L k i))

variable {I I₀ : Type*}

/-- The sides with one middle at the cut have one label in the colours of its two ends. -/
def EndsAgree (x y : S → (Fin 3 → I) × I₀) : Prop :=
  ∀ ⦃i j : S ⊕ S⦄ ⦃m m' : Fin 3⦄, (Layering.cutSystem hf hg).sideCentre (endFace L S i) m =
    (Layering.cutSystem hf hg).sideCentre (endFace L S j) m' →
      (Sum.elim x y i).1 m = (Sum.elim x y j).1 m'

/-- The free sides agree exactly when the two ends do. -/
theorem rimAgree_iff_endsAgree (φ : Fin L.flips × Fin 4 → (Fin 3 → I) × I₀) :
    RimAgree (Layering.cutSystem hf hg) φ ↔
      EndsAgree hf hg (fun i => φ (lastFace L i)) fun i => φ (firstFace L i) := by
  have hval : ∀ i : S ⊕ S, Sum.elim (fun i : S => φ (lastFace L i))
      (fun i : S => φ (firstFace L i)) i = φ (endFace L S i) := fun i => by cases i <;> rfl
  constructor
  · intro h i j m m' e
    rw [hval, hval]
    exact h ((mate_eq_none_iff hf hg _).2 ⟨i, rfl⟩) ((mate_eq_none_iff hf hg _).2 ⟨j, rfl⟩) e
  · intro h a b m m' ha hb e
    obtain ⟨i, rfl⟩ := (mate_eq_none_iff hf hg a).1 ha
    obtain ⟨j, rfl⟩ := (mate_eq_none_iff hf hg b).1 hb
    rw [← hval, ← hval]
    exact h e

variable {G : Type w'} [Group G] (ρ : PathDegree N G) {K : Type*} [Field K]
  (gp gn : TetWeights K I I₀) (col : G → Finset I) (st : I → I → I → Finset I₀) (dim : I → K)
  (c : K) {ζ : Type*}

/-- The colours allowed at a triangle of a stage of the cut book, for labels `β` at the points
`e`. -/
def cutColours (e : ζ → N) (β : ζ → I) (k : ℕ) (i : Fin L.size) : Finset ((Fin 3 → I) × I₀) :=
  faceColours (fixColours e (fun p => col (colourDeg ρ (Layering.cutSystem hf hg) p)) β) st
    (cutSide hf hg k i)

variable [Nonempty I] [Nonempty I₀] [Fintype ζ]

/-- **The state sum of a cut book is an open product of transfer steps**: over the labels `β` on
the classes other than the upper diagonals and the colourings of the stages that the closing
carries off the cut, the products of the steps, weighted by the functional of the ends. -/
theorem systemSumWith_cutSystem (hgl : (L.system hf).IsGlued) {e : ζ → N} (he : Injective e)
    (hE : ∀ p, (∃ z, e z = p) ↔ p ∈ (Layering.cutSystem hf hg).edgeCentres ∧
      ∀ k, (Layering.cutSystem hf hg).edgeCentre k (L.order k 0) (L.order k 2) ≠ p)
    (Ψ : (S → (Fin 3 → I) × I₀) → (S → (Fin 3 → I) × I₀) → K) :
    systemSumWith ρ (Layering.cutSystem hf hg) gp gn col st dim c
        (fun χ s => Ψ (fun i => centreColour (Layering.cutSystem hf hg) χ s (lastFace L i))
          fun i => centreColour (Layering.cutSystem hf hg) χ s (firstFace L i)) =
      c⁻¹ ^ (Layering.cutSystem hf hg).vertexPoints.card *
        ∑ β ∈ Fintype.piFinset
            (fun z => col (colourDeg ρ (Layering.cutSystem hf hg) (e z))),
          (∏ z, dim (β z)) *
            ∑ C ∈ (Fintype.piFinset fun k : Fin (L.flips + 1) =>
                  Fintype.piFinset fun i => cutColours hf hg ρ col st e β k i).filter
                (fun C => (∀ i, i ∉ S → C (Fin.last L.flips) i = C 0 (L.closing i)) ∧
                  EndsAgree hf hg (fun i => C (Fin.last L.flips) i) fun i => C 0 (L.closing i)),
              Ψ (fun i => C (Fin.last L.flips) i) (fun i => C 0 (L.closing i)) *
                ∏ k, L.transfer (L.flipWeight gp gn dim) k (C k.castSucc) (C k.succ) := by
  set T := Layering.cutSystem hf hg with hT
  let diag : Fin L.flips → N := fun k => T.edgeCentre k (L.order k 0) (L.order k 2)
  have hlt : ∀ k, min (L.order k 0) (L.order k 2) < max (L.order k 0) (L.order k 2) := fun k =>
    min_lt_max.2 ((L.order k).injective.ne (by decide))
  have hdiag : ∀ k, diag k =
      T.edgeCentre k (min (L.order k 0) (L.order k 2)) (max (L.order k 0) (L.order k 2)) :=
    fun k => by
      rcases le_total (L.order k 0) (L.order k 2) with h | h
      · rw [min_eq_left h, max_eq_right h]
      · rw [min_eq_right h, max_eq_left h]
        exact congrArg (T.cell k) (edgeMiddle_comm _ _)
  have hall : ∀ p, p ∈ T.edgeCentres ↔ ∃ x, Sum.elim e diag x = p := by
    intro p
    constructor
    · intro hp
      by_cases hd : ∃ k, diag k = p
      · obtain ⟨k, hk⟩ := hd
        exact ⟨.inr k, hk⟩
      · obtain ⟨z, hz⟩ := (hE p).2 ⟨hp, fun k hk => hd ⟨k, hk⟩⟩
        exact ⟨.inl z, hz⟩
    · rintro ⟨z | k, rfl⟩
      · exact ((hE _).1 ⟨z, rfl⟩).1
      · exact T.mem_edgeCentres.2 ⟨_, _, _, hlt k, (hdiag k).symm⟩
  have hinj : Injective (Sum.elim e diag) :=
    he.sumElim (fun k j h => L.diagCentre_injective hf (hg.bookCell_eq hf h))
      fun z k h => ((hE _).1 ⟨z, rfl⟩).2 k h.symm
  refine (systemSumWith_centreColour T ρ gp gn col st dim c
    (fun φ => Ψ (fun i => φ (lastFace L i)) fun i => φ (firstFace L i)) _ hinj hall).trans
    (congrArg _ (Finset.sum_congr rfl fun β _ => congrArg _ ?_))
  let Ψ' : (S → (Fin 3 → I) × I₀) → (S → (Fin 3 → I) × I₀) → K := fun x y =>
    if EndsAgree hf hg x y then Ψ x y else 0
  refine Eq.trans ?_ ((sum_cutColourings hf (S := S)
    (fun k i => cutColours hf hg ρ col st e β k i) (fun k i a ha => ?_)
    (L.flipWeight gp gn dim) Ψ').trans ?_)
  · have hset : ∀ a, cutColours hf hg ρ col st e β (L.faceStage a).1 (L.faceStage a).2 =
        faceColours (fixColours e (fun p => col (colourDeg ρ T p)) β) st (T.sideCentre a) :=
      fun a => congrArg (faceColours _ st)
        (sideCentre_atSide hf hg (L.stageOf_le a) (atSide_stageOf L S a)).symm
    have hmate : ∀ (φ : Fin L.flips × Fin 4 → (Fin 3 → I) × I₀),
        (∀ a b, T.mate a = some b → φ a = φ b) ↔ AgreesOffCut L S φ := by
      refine fun φ => ⟨fun h a ha => (h a _ (if_neg ha)).symm, fun h a b hab => ?_⟩
      obtain ⟨ha, rfl⟩ := Layering.cutMate_eq_some hab
      exact (h a ha).symm
    have hmem : ∀ {α : Type _} {s : Finset α} {p : α → Prop} {d : DecidablePred p} {a : α},
        a ∈ @Finset.filter α p d s ↔ a ∈ s ∧ p a := Finset.mem_filter
    refine Eq.trans ?_ (Finset.sum_filter_of_ne (p := fun φ =>
      (∀ k, SidesAgree fun j => φ (k, j)) ∧ CentresAgree T φ) fun φ hφ hne => ?_)
    · refine Finset.sum_congr ?_ fun φ hφ => ?_
      · ext φ
        constructor
        · intro h
          obtain ⟨h₁, h₂, h₃⟩ := hmem.1 h
          exact hmem.2 ⟨hmem.2
            ⟨Fintype.mem_piFinset.2 fun a => (hset a).symm ▸ Fintype.mem_piFinset.1 h₁ a,
              (hmate φ).1 h₂⟩, h₃⟩
        · intro h
          obtain ⟨h', h₃⟩ := hmem.1 h
          obtain ⟨h₁, h₂⟩ := hmem.1 h'
          exact hmem.2 ⟨Fintype.mem_piFinset.2 fun a =>
            hset a ▸ Fintype.mem_piFinset.1 h₁ a, (hmate φ).2 h₂, h₃⟩
      · obtain ⟨hφ', hφ₂, hφ₃⟩ := hmem.1 hφ
        obtain ⟨-, hφ₁⟩ := hmem.1 hφ'
        have hrim := (centresAgree_iff_rimAgree ((hmate φ).2 hφ₁) hφ₂
          (Layering.isGluedOffRim_cutSystem hf hg hgl)).1 hφ₃
        simp only [Ψ', if_pos ((rimAgree_iff_endsAgree hf hg φ).1 hrim)]
        refine Eq.trans ?_ (congrArg (_ * ·) (Finset.prod_congr rfl fun k _ => ?_))
          (b := _ * ∏ k, colourWeight gp gn (L.positive k) (fun j => φ (k, j)) *
            dim (pairLabel (fun j => φ (k, j)) (L.order k 0) (L.order k 2)))
        · rw [Finset.prod_mul_distrib, mul_left_comm]
          refine congrArg (_ * ·) ((mul_comm _ _).trans (congrArg (_ * ·)
            (Finset.prod_congr rfl fun k _ => congrArg dim ?_)))
          refine (centreLabels_eq hφ₃ (hlt k) _ (hdiag k)).trans ?_
          rcases le_total (L.order k 0) (L.order k 2) with h | h
          · rw [min_eq_left h, max_eq_right h]
          · rw [min_eq_right h, max_eq_left h]
            exact pairLabel_comm _ ((L.order k).injective.ne (by decide))
        · exact (if_pos (hφ₂ k)).symm
    · obtain ⟨-, hφ₁⟩ := hmem.1 hφ
      have hsides : ∀ k, SidesAgree fun j => φ (k, j) := fun k => by
        by_contra hk
        exact hne (mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)))
      refine ⟨hsides, (centresAgree_iff_rimAgree ((hmate φ).2 hφ₁) hsides
        (Layering.isGluedOffRim_cutSystem hf hg hgl)).2 ((rimAgree_iff_endsAgree hf hg φ).2 ?_)⟩
      by_contra hk
      exact hne (mul_eq_zero_of_left (if_neg hk) _)
  · exact congrArg (faceColours _ st) ((sideCentre_atSide hf hg (Nat.le_of_lt_succ k.isLt)
      ha).symm.trans
      (sideCentre_atSide hf hg (L.stageOf_le a) (atSide_stageOf L S a)))
  · rw [← Finset.filter_filter]
    conv_rhs => rw [Finset.sum_filter]
    refine Finset.sum_congr (by congr!) fun C _ => ?_
    simp only [Ψ']
    split_ifs <;> simp

end FieldTheoryResults.CutBook

end
