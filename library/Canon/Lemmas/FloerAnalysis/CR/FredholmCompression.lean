/-
Fredholm operators between the ranges of idempotents that commute with them up to compact operators.
-/
import Canon.Lemmas.FloerAnalysis.CR.FredholmLocalisation

/-!
# Compressions of Fredholm operators

If the idempotents `P` and `Q` commute with a Fredholm operator `u` up to a compact operator, then
`Q u` is Fredholm from the range of `P` to that of `Q`, so is the same operator between the
complementary ranges, and the two indices add up to that of `u`.  A change of `u` that is compact
on the complementary range changes the index of the compression by as much as that of `u`.  For
`P` the idempotent of an atlas and `u` the direct sum of the operators of the charts this is the
excision of the ends.

## Main results

* `FloerAnalysis.isFredholm_compression`: the compression is Fredholm.
* `FloerAnalysis.index_compression_add`: the indices of the two compressions.
* `FloerAnalysis.index_compression_sub`: the change of the index.
* `FloerAnalysis.isFredholm_of_retraction`, `FloerAnalysis.index_sub_of_retraction`: the same for
  operators on spaces that are retracts of others.
-/

open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FloerAnalysis

variable {𝕜 X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- The compression of `u` to the ranges of `P` and `Q`. -/
def compression (u : X →L[𝕜] Y) (P : X →L[𝕜] X) (Q : Y →L[𝕜] Y) : P.range →L[𝕜] Q.range :=
  Q.rangeRestrict ∘L u ∘L P.range.subtypeL

/-- The value of the compression. -/
@[simp]
theorem coe_compression_apply (u : X →L[𝕜] Y) (P : X →L[𝕜] X) (Q : Y →L[𝕜] Y) (x : P.range) :
    (compression u P Q x : Y) = Q (u x) := rfl

variable {u v : X →L[𝕜] Y} {P : X →L[𝕜] X} {Q : Y →L[𝕜] Y}

/-- An idempotent fixes its range. -/
theorem apply_eq_of_mem_range (hP : IsIdempotentElem P) (x : P.range) : P (x : X) = x := by
  obtain ⟨_, y, rfl⟩ := x
  exact DFunLike.congr_fun hP y

variable [CompleteSpace X] [CompleteSpace Y]

omit [CompleteSpace Y] in
/-- The range of an idempotent is complete. -/
theorem completeSpace_range (hP : IsIdempotentElem P) : CompleteSpace P.range := by
  have h : (P.range : Set X) = {x | P x = x} :=
    Set.ext fun x => ⟨fun hx => apply_eq_of_mem_range hP ⟨x, hx⟩, fun hx => ⟨x, hx⟩⟩
  have hc : IsClosed (P.range : Set X) := h ▸ isClosed_eq P.continuous continuous_id
  exact hc.completeSpace_coe

/-- **Compression.**  The compression of a Fredholm operator to idempotents commuting with it up
to a compact operator is Fredholm. -/
theorem isFredholm_compression (hu : IsFredholm u) (hP : IsIdempotentElem P)
    (hQ : IsIdempotentElem Q) (h : IsCompactOperator (u ∘L P - Q ∘L u)) :
    IsFredholm (compression u P Q) := by
  have := completeSpace_range hP
  have := completeSpace_range hQ
  refine isFredholm_of_localisation (ι := Unit) (fun _ => u) (fun _ => hu)
    (fun _ => P.rangeRestrict) (fun _ => P.range.subtypeL) (fun _ => Q.rangeRestrict)
    (fun _ => Q.range.subtypeL) ?_ ?_ (fun _ => ?_) fun _ => ?_
  · refine Eq.mpr (congrArg IsCompactOperator (funext fun x => ?_))
      (isCompactOperator_zero (M₁ := P.range) (M₂ := P.range))
    exact sub_eq_zero.2 (Subtype.ext (by simpa using! apply_eq_of_mem_range hP x))
  · refine Eq.mpr (congrArg IsCompactOperator (funext fun x => ?_))
      (isCompactOperator_zero (M₁ := Q.range) (M₂ := Q.range))
    exact sub_eq_zero.2 (Subtype.ext (by simpa using! apply_eq_of_mem_range hQ x))
  · refine Eq.mpr (congrArg IsCompactOperator (funext fun x => ?_))
      (h.clm_comp Q.rangeRestrict)
    refine Subtype.ext ?_
    have hq : Q (Q (u x)) = Q (u x) := DFunLike.congr_fun hQ (u x)
    show Q (u (P x)) - Q (u x) = Q (u (P x) - Q (u x))
    rw [map_sub, hq]
  · refine Eq.mpr (congrArg IsCompactOperator (funext fun x => ?_))
      (h.comp_clm P.range.subtypeL)
    simp [apply_eq_of_mem_range hP x]

/-- **Excision.**  The indices of the compressions to the ranges and to the complementary ranges
add up to the index of the operator. -/
theorem index_compression_add (hu : IsFredholm u) (hP : IsIdempotentElem P)
    (hQ : IsIdempotentElem Q) (h : IsCompactOperator (u ∘L P - Q ∘L u)) :
    IsFredholm (compression u (1 - P) (1 - Q)) ∧
      (compression u P Q).toLinearMap.index +
        (compression u (1 - P) (1 - Q)).toLinearMap.index = u.toLinearMap.index := by
  have := completeSpace_range hP
  have := completeSpace_range hQ
  have := completeSpace_range hP.one_sub
  have := completeSpace_range hQ.one_sub
  have h' : IsCompactOperator (u ∘L (1 - P : X →L[𝕜] X) -
      (1 - Q : Y →L[𝕜] Y) ∘L u) := by
    refine Eq.mpr (congrArg IsCompactOperator (funext fun x => ?_))
      (h.neg)
    simp
  have hF := isFredholm_compression hu hP hQ h
  have hF' := isFredholm_compression hu hP.one_sub hQ.one_sub h'
  obtain ⟨-, hs⟩ := isFredholm_prodMap hF hF'
  refine ⟨hF', ?_⟩
  rw [← hs]
  let e : X ≃L[𝕜] P.range × (1 - P).range := .equivOfInverse
    (P.rangeRestrict.prod (1 - P).rangeRestrict)
    (P.range.subtypeL.coprod (1 - P).range.subtypeL)
    (fun x => show P x + (x - P x) = x from add_sub_cancel _ _) fun ⟨a, b⟩ => by
      have ha := apply_eq_of_mem_range hP a
      have hb := apply_eq_of_mem_range hP.one_sub b
      simp only [sub_apply, one_apply_eq_self, sub_eq_self] at hb
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · show P ((a : X) + b) = a
        rw [map_add, ha, hb, add_zero]
      · show (a : X) + b - P (a + b) = b
        rw [map_add, ha, hb, add_zero, add_sub_cancel_left]
  let f : Y ≃L[𝕜] Q.range × (1 - Q).range := .equivOfInverse
    (Q.rangeRestrict.prod (1 - Q).rangeRestrict)
    (Q.range.subtypeL.coprod (1 - Q).range.subtypeL)
    (fun y => show Q y + (y - Q y) = y from add_sub_cancel _ _) fun ⟨a, b⟩ => by
      have ha := apply_eq_of_mem_range hQ a
      have hb := apply_eq_of_mem_range hQ.one_sub b
      simp only [sub_apply, one_apply_eq_self, sub_eq_self] at hb
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · show Q ((a : Y) + b) = a
        rw [map_add, ha, hb, add_zero]
      · show (a : Y) + b - Q (a + b) = b
        rw [map_add, ha, hb, add_zero, add_sub_cancel_left]
  refine (isFredholm_index_eq_of_intertwine hu e f ?_).2
  refine Eq.mpr (congrArg IsCompactOperator (funext fun x => ?_))
    ((h.clm_comp ((ContinuousLinearMap.inl 𝕜 Q.range (1 - Q).range) ∘L Q.rangeRestrict)).add
      (h'.clm_comp ((ContinuousLinearMap.inr 𝕜 Q.range (1 - Q).range) ∘L (1 - Q).rangeRestrict)))
  have hq : Q (Q (u x)) = Q (u x) := DFunLike.congr_fun hQ (u x)
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · show Q (u (P x)) - Q (u x) = Q (u (P x) - Q (u x)) + 0
    rw [map_sub, hq, add_zero]
  · show (1 - Q) (u ((1 - P) x)) - (1 - Q) (u x) =
      0 + (1 - Q) (u ((1 - P) x) - (1 - Q) (u x))
    simp only [sub_apply, one_apply_eq_self, map_sub, hq]
    abel

/-- A change of the operator that is compact on the complementary range changes the index of the
compression by as much as the index of the operator. -/
theorem index_compression_sub (hu : IsFredholm u) (hv : IsFredholm v) (hP : IsIdempotentElem P)
    (hQ : IsIdempotentElem Q) (h : IsCompactOperator (u ∘L P - Q ∘L u))
    (h' : IsCompactOperator (v ∘L P - Q ∘L v))
    (hd : IsCompactOperator ((v - u) ∘L (1 - P))) :
    (compression v P Q).toLinearMap.index - (compression u P Q).toLinearMap.index =
      v.toLinearMap.index - u.toLinearMap.index := by
  have := completeSpace_range hP.one_sub
  have := completeSpace_range hQ.one_sub
  obtain ⟨hF, hu'⟩ := index_compression_add hu hP hQ h
  obtain ⟨-, hv'⟩ := index_compression_add hv hP hQ h'
  have hK : IsCompactOperator (compression v (1 - P) (1 - Q) - compression u (1 - P) (1 - Q)) := by
    refine Eq.mpr (congrArg IsCompactOperator (funext fun x => ?_))
      ((hd.comp_clm (1 - P).range.subtypeL).clm_comp (1 - Q).rangeRestrict)
    have hx := apply_eq_of_mem_range hP.one_sub x
    simp only [sub_apply, one_apply_eq_self] at hx
    refine Subtype.ext ?_
    show (1 - Q) (v x) - (1 - Q) (u x) = (1 - Q) (v ((1 - P) x) - u ((1 - P) x))
    rw [map_sub, sub_apply 1 P, one_apply_eq_self, hx]
  have hi := (isFredholm_add_compact hF hK).2
  rw [add_sub_cancel] at hi
  linarith

section Retraction

variable {X₁ Y₁ : Type*} [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [CompleteSpace X₁]
  [NormedAddCommGroup Y₁] [NormedSpace 𝕜 Y₁] [CompleteSpace Y₁]
  {A : X →L[𝕜] X₁} {B : X₁ →L[𝕜] X} {A' : Y →L[𝕜] Y₁} {B' : Y₁ →L[𝕜] Y}
  {D E : X₁ →L[𝕜] Y₁}

omit [CompleteSpace X] [CompleteSpace Y] in
/-- An operator on retracts that agrees with a Fredholm one up to compact operators, both along
the retractions and along the sections, is Fredholm. -/
theorem isFredholm_of_retraction (hu : IsFredholm u) (hAB : A ∘L B = 1) (hAB' : A' ∘L B' = 1)
    (hA : IsCompactOperator (D ∘L A - A' ∘L u)) (hB : IsCompactOperator (u ∘L B - B' ∘L D)) :
    IsFredholm D := by
  refine isFredholm_of_localisation (ι := Unit) (fun _ => u) (fun _ => hu) (fun _ => A)
    (fun _ => B) (fun _ => A') (fun _ => B') ?_ ?_ (fun _ => hA) fun _ => hB
  · refine Eq.mpr (congrArg IsCompactOperator (funext fun x => ?_))
      (isCompactOperator_zero (M₁ := X₁) (M₂ := X₁))
    exact sub_eq_zero.2 (by simpa using! DFunLike.congr_fun hAB x)
  · refine Eq.mpr (congrArg IsCompactOperator (funext fun x => ?_))
      (isCompactOperator_zero (M₁ := Y₁) (M₂ := Y₁))
    exact sub_eq_zero.2 (by simpa using! DFunLike.congr_fun hAB' x)

omit [CompleteSpace X] [CompleteSpace X₁] [CompleteSpace Y] [CompleteSpace Y₁] in
/-- The composite of a section with its retraction commutes with the operator up to a compact
one. -/
theorem isCompactOperator_sub_of_retraction (hA : IsCompactOperator (D ∘L A - A' ∘L u))
    (hB : IsCompactOperator (u ∘L B - B' ∘L D)) :
    IsCompactOperator (u ∘L (B ∘L A) - (B' ∘L A') ∘L u) := by
  refine Eq.mpr (congrArg IsCompactOperator (funext fun x => ?_))
    ((hB.comp_clm A).add (hA.clm_comp B'))
  simp

/-- **Excision on retracts.**  Two such operators whose models differ by an operator that is
compact on the complement of the retracts have indices that differ as those of the models. -/
theorem index_sub_of_retraction (hu : IsFredholm u) (hv : IsFredholm v) (hAB : A ∘L B = 1)
    (hAB' : A' ∘L B' = 1) (hA : IsCompactOperator (D ∘L A - A' ∘L u))
    (hB : IsCompactOperator (u ∘L B - B' ∘L D)) (hA₂ : IsCompactOperator (E ∘L A - A' ∘L v))
    (hB₂ : IsCompactOperator (v ∘L B - B' ∘L E))
    (hd : IsCompactOperator ((v - u) ∘L (1 - B ∘L A))) :
    E.toLinearMap.index - D.toLinearMap.index = v.toLinearMap.index - u.toLinearMap.index := by
  have hP : IsIdempotentElem (B ∘L A) := ContinuousLinearMap.ext fun x =>
    congrArg B (DFunLike.congr_fun hAB (A x))
  have hQ : IsIdempotentElem (B' ∘L A') := ContinuousLinearMap.ext fun x =>
    congrArg B' (DFunLike.congr_fun hAB' (A' x))
  have hK := isCompactOperator_sub_of_retraction hA hB
  have hK₂ := isCompactOperator_sub_of_retraction hA₂ hB₂
  rw [← index_compression_sub hu hv hP hQ hK hK₂ hd]
  have := completeSpace_range hP
  have := completeSpace_range hQ
  have hr : ∀ x, B x ∈ (B ∘L A).range := fun x =>
    ⟨B x, congrArg B (DFunLike.congr_fun hAB x)⟩
  have hr' : ∀ y, B' y ∈ (B' ∘L A').range := fun y =>
    ⟨B' y, congrArg B' (DFunLike.congr_fun hAB' y)⟩
  let e : X₁ ≃L[𝕜] (B ∘L A).range := .equivOfInverse (B.codRestrict _ hr)
    (A ∘L (B ∘L A).range.subtypeL) (fun x => DFunLike.congr_fun hAB x)
    fun x => Subtype.ext (apply_eq_of_mem_range hP x)
  let f : Y₁ ≃L[𝕜] (B' ∘L A').range := .equivOfInverse (B'.codRestrict _ hr')
    (A' ∘L (B' ∘L A').range.subtypeL) (fun x => DFunLike.congr_fun hAB' x)
    fun x => Subtype.ext (apply_eq_of_mem_range hQ x)
  have step : ∀ {G : X₁ →L[𝕜] Y₁} {w : X →L[𝕜] Y}, IsFredholm G →
      IsCompactOperator (w ∘L B - B' ∘L G) →
      (compression w (B ∘L A) (B' ∘L A')).toLinearMap.index = G.toLinearMap.index := by
    intro G w hG hw
    refine (isFredholm_index_eq_of_intertwine hG e f ?_).2
    refine Eq.mpr (congrArg IsCompactOperator (funext fun x => ?_))
      ((hw.clm_comp A').clm_comp (f : Y₁ →L[𝕜] _))
    refine Subtype.ext ?_
    show B' (A' (w (B x))) - B' (G x) = B' (A' (w (B x) - B' (G x)))
    have h1 : A' (B' (G x)) = G x := DFunLike.congr_fun hAB' (G x)
    rw [map_sub, map_sub, h1]
  rw [step (isFredholm_of_retraction hu hAB hAB' hA hB) hB,
    step (isFredholm_of_retraction hv hAB hAB' hA₂ hB₂) hB₂]

end Retraction

end FloerAnalysis
