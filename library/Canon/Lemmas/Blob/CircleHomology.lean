import Canon.Lemmas.Blob.CircleBridge
import Canon.Lemmas.Blob.CutEvaluation
import Canon.Lemmas.Blob.EvaluationMap
import Mathlib.Data.Prod.Lex

/-! # The homology of the blob complex of the circle

Evaluating fields at decreasing tuples of cut points in `[0,1)` identifies the homology of the
blob complex of the circle with that of the linearised loops.

## Main results

* `BlobComplex.exists_homologyEquiv_bar`: the homology of the blob complex of the circle is that of
  the linearised loops.
-/

namespace BlobComplex

open CategoryTheory Set Blob.CyclicBar

universe u v w

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C]
  [CategoryTheory.Linear k C]

/-- The field of a marking avoiding a set avoids it. -/
theorem field_mem_avoidFields {A : Set UnitAddCircle} {X : Marking C}
    (h : ∀ p ∈ X.pts, p ∉ A) : X.field k ∈ avoidFields k C A := by
  classical
  rw [mem_avoidFields, avoidMap_field, if_pos h]

/-- Fields avoiding a set are combinations of markings avoiding it. -/
theorem avoidFields_le_span (A : Set UnitAddCircle) :
    avoidFields k C A ≤
      Submodule.span k {x | ∃ X : Marking C, (∀ p ∈ X.pts, p ∉ A) ∧ X.field k = x} := by
  classical
  intro x hx
  rw [← Submodule.Quotient.mk_eq_zero, ← (mem_avoidFields k).1 hx]
  refine LinearMap.congr_fun (MarkingModule.linearMap_ext
    (φ := (Submodule.mkQ _).comp (avoidMap k C A)) (ψ := 0) fun X ↦ ?_) x
  rw [LinearMap.comp_apply, avoidMap_field, LinearMap.zero_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  split_ifs with h
  exacts [Submodule.subset_span ⟨X, h, rfl⟩, zero_mem _]

section Tuple

variable {n : ℕ}

/-- The numbers of a tuple of cut points, listed in the reverse order. -/
def cutReals (v : Fin (n + 1) → Ico (0 : ℝ) 1) : Fin (n + 1) → ℝ := fun i ↦ (v i.rev).1

variable {v : Fin (n + 1) → Ico (0 : ℝ) 1}

/-- A decreasing tuple gives increasing numbers. -/
theorem strictMono_cutReals (hv : StrictAnti v) : StrictMono (cutReals v) :=
  fun _ _ h ↦ hv (Fin.rev_lt_rev.2 h)

/-- The numbers spread less than a period. -/
theorem cutReals_last_lt : cutReals v (Fin.last n) < cutReals v 0 + 1 := by
  linarith [(v (Fin.last n).rev).2.2, (v (0 : Fin (n + 1)).rev).2.1,
    show cutReals v (Fin.last n) = (v (Fin.last n).rev).1 from rfl,
    show cutReals v 0 = (v (0 : Fin (n + 1)).rev).1 from rfl]

/-- The cut points of the set of a tuple. -/
theorem cutPoint_cutSet :
    {p | ∃ q ∈ cutSet v, cutPoint q = p} = range fun i ↦ (cutReals v i : UnitAddCircle) := by
  ext p
  simp only [cutSet, Finset.mem_image, Finset.mem_univ, true_and, mem_ofPred_eq, mem_range]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i.rev, by simp [cutReals, cutPoint]⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, ⟨i.rev, rfl⟩, rfl⟩

/-- A field without arcs is allowed as soon as it avoids the cut points. -/
theorem mem_cutFields_empty {x : MarkingModule k C}
    (hx : x ∈ avoidFields k C (range fun i ↦ (cutReals v i : UnitAddCircle))) :
    x ∈ cutFields k C ∅ (cutSet v) := by
  rw [cutFields, if_pos (by simp), Submodule.mem_inf, cutPoint_cutSet]
  refine ⟨(mem_arcFields k fun I hI ↦ absurd hI (Finset.notMem_empty I)).2 ⟨?_, fun J hJ ↦
    absurd hJ.1 (Finset.notMem_empty J)⟩, hx⟩
  exact avoidFields_antitone k (by simp) hx

/-- Every loop is the evaluation of a field avoiding the cut points. -/
theorem exists_evalMap_eq (hv : StrictAnti v) (z : Bar k C n) :
    ∃ x ∈ cutFields k C ∅ (cutSet v), evalMap k C (cutReals v) x = z := by
  obtain ⟨σ, hσ, hspan, -⟩ :=
    exists_section_evalMap (k := k) (C := C) (strictMono_cutReals hv) cutReals_last_lt
  refine ⟨σ z, mem_cutFields_empty k (Submodule.span_le.2 ?_ (hspan z)), hσ z⟩
  rintro _ ⟨X, hX, rfl⟩
  refine field_mem_avoidFields k fun p hp ↦ ?_
  rw [hX, mem_midPts] at hp
  obtain ⟨o, rfl⟩ := hp
  rintro ⟨i, hi⟩
  exact isOutside_cut (strictMono_cutReals hv) cutReals_last_lt le_rfl le_rfl i _
    (gapMid_mem (strictMono_cutReals hv) cutReals_last_lt o) hi.symm

/-- Evaluation kills the fields allowed on one arc. -/
theorem evalMap_eq_zero (hv : StrictAnti v) {b : Circle.Arc} {x : MarkingModule k C}
    (hx : x ∈ cutFields k C {b} (cutSet v)) : evalMap k C (cutReals v) x = 0 := by
  by_cases hb : ∀ J ∈ ({b} : Finset Circle.Arc), ∀ q ∈ cutSet v, cutPoint q ∉ J.toSet
  swap
  · rw [cutFields, if_neg hb, Submodule.mem_bot] at hx
    rw [hx, map_zero]
  rw [cutFields, if_pos hb, Submodule.mem_inf] at hx
  have hlam : IsLaminar ({b} : Finset Circle.Arc) := fun I hI J hJ ↦ by
    rw [Finset.mem_singleton] at hI hJ
    exact Or.inr (Or.inl (by rw [hI, hJ]))
  have h0 : mergeArc k b x = 0 := ((mem_arcFields k hlam).1 hx.1).2 b
    ⟨Finset.mem_singleton_self b, fun I hI _ ↦ Finset.mem_singleton.1 hI⟩
  rw [← evalMap_mergeMap (k := k) (strictMono_cutReals hv).monotone cutReals_last_lt.le
    (a := arcStart b) (b := arcStart b + b.length) (fun i y hy he ↦ ?_) x]
  · rw [← mergeArc, h0, map_zero]
  · obtain ⟨q, hq, hqe⟩ : (cutReals v i : UnitAddCircle) ∈ {p | ∃ q ∈ cutSet v, cutPoint q = p} :=
      cutPoint_cutSet.symm.subset (mem_range_self i)
    refine hb b (Finset.mem_singleton_self b) q hq ?_
    rw [hqe, ← he, arc_toSet_eq]
    exact ⟨y, Ioo_subset_Icc_self hy, rfl⟩

/-- Merging one window in each gap kills the fields of evaluation zero. -/
theorem foldl_mergeMap_eq_zero (hv : StrictAnti v) {ε : ℝ} (hε : 0 < ε)
    (hmargin : ∀ i, cutReals v i + ε < nextCut (cutReals v) i - ε) {x : MarkingModule k C}
    (hx : x ∈ avoidFields k C (windowsOutside (cutReals v) ε))
    (h0 : evalMap k C (cutReals v) x = 0) :
    (List.finRange (n + 1)).foldl
      (fun x i ↦ mergeMap k C (cutReals v i + ε) (nextCut (cutReals v) i - ε) x) x = 0 := by
  obtain ⟨σ, -, -, hσ⟩ :=
    exists_section_evalMap (k := k) (C := C) (strictMono_cutReals hv) cutReals_last_lt
  have hnext : ∀ o, nextCut (cutReals v) (slotSource o) = gapEnd (cutReals v) o := fun o ↦ by
    cases o with
    | none => rw [nextCut, dif_neg (by simp [slotSource, Fin.val_last])]; rfl
    | some r =>
      rw [nextCut, dif_pos (by simp [slotSource])]
      exact congrArg (cutReals v) (Fin.ext rfl)
  let a : Option (Fin n) → ℝ := fun o ↦ gapStart (cutReals v) o + ε
  let b : Option (Fin n) → ℝ := fun o ↦ gapEnd (cutReals v) o - ε
  have hab : ∀ o, a o < b o := fun o ↦ by
    have := hmargin (slotSource o)
    rw [hnext] at this
    exact this
  let gap : Fin (n + 1) → Option (Fin n) := Fin.lastCases none some
  have hgap : ∀ i, slotSource (gap i) = i := fun i ↦ by
    induction i using Fin.lastCases <;> simp [gap, slotSource]
  have hmem : x ∈ Submodule.span k {x | ∃ X : Marking C,
      (∀ p ∈ X.pts, ∃ o, ∃ y ∈ Ioo (a o) (b o), (y : UnitAddCircle) = p) ∧ X.field k = x} := by
    refine Submodule.span_mono ?_ (avoidFields_le_span k _ hx)
    rintro _ ⟨X, hX, rfl⟩
    refine ⟨X, fun p hp ↦ ?_, rfl⟩
    obtain ⟨i, hi⟩ := not_forall.1 (hX p hp)
    obtain ⟨y, hy, hyp⟩ := (isOutside_or_exists _ _ p).resolve_left hi
    refine ⟨gap i, y, ?_, hyp⟩
    simpa only [a, b, gapStart, ← hnext, hgap] using hy
  have h := hσ a b (fun o ↦ by simp only [a]; linarith) hab (fun o ↦ by simp only [b]; linarith)
    (fun o ↦ by simp only [a, b]; ring) ((List.finRange (n + 1)).map gap) (fun o ↦
      List.mem_map.2 ⟨slotSource o, List.mem_finRange _, by cases o <;> simp [gap, slotSource]⟩)
    x hmem
  rw [h0, map_zero, List.foldl_map] at h
  simpa only [a, b, gapStart, ← hnext, hgap] using h

end Tuple

variable (C) in
/-- The homology of the blob complex of the circle is that of the linearised loops. -/
theorem exists_homologyEquiv_bar (n : ℕ) :
    Nonempty (((Circle.blobComplex k C).homology n : Type (max u v w)) ≃ₗ[k]
      DegreeHomology (Blob.StrictChains.faceSum (faceData k C)) n) := by
  classical
  let o : LinearOrder Circle.Arc := linearOrderOfSTO WellOrderingRel
  -- longer arcs are later, so that shrinking can proceed from the inside
  let key : Circle.Arc → Lex (ℝ × Circle.Arc) := fun J ↦ toLex (J.length, J)
  let _ : LinearOrder Circle.Arc := @LinearOrder.lift' _ _ (@Prod.Lex.instLinearOrder ℝ _ _ o) key
    fun _ _ h ↦ congrArg (fun p ↦ (ofLex p).2) h
  have : Nonempty (Ico (0 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
  obtain ⟨e₁⟩ := exists_homologyEquiv_blobHomology k C (fun _ _ h ↦ Prod.Lex.left _ _ h) n
  obtain ⟨e₂⟩ := exists_homologyEquiv_faceSum (β := Circle.Arc) (O := Ico (0 : ℝ) 1)
    (F := MarkingModule k C) (X := Bar k C) (fun m v ↦ evalMap k C (cutReals v))
    (C := cutFields k C) (faceData k C)
    (fun S Q b hb ↦ cutFields_le_erase_arc k S Q hb)
    (fun S Q q _ ↦ cutFields_le_erase_cut k S Q q)
    (fun S c hc ↦ exists_cone_point k S c hc)
    (fun m v hv x _ i ↦ d_evalMap_rev (v := fun j ↦ (v j).1) (fun _ _ h ↦ hv.antitone h)
      (by linarith [(v 0).2.2, (v (Fin.last (m + 1))).2.1]) i x)
    (fun m v hv b x hx ↦ evalMap_eq_zero k hv hx)
    (fun m v hv z ↦ exists_evalMap_eq k hv z)
    (fun m v hv c hc hd hη ↦ exists_column_eq k (strictMono_cutReals hv) (fun i ↦ (v i.rev).2)
      (cutSet v) cutPoint_cutSet c hc hd fun ε hε hmargin hO ↦
        foldl_mergeMap_eq_zero k hv hε hmargin hO hη) n
  exact ⟨e₁.trans e₂⟩

end BlobComplex
