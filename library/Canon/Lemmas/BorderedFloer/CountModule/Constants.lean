/-
Coefficients of products and differentials through structure constants.
-/
import Canon.Lemmas.BorderedFloer.CountModule.Coefficients

/-!
# Structure constants of the algebra of a pointed matched circle

Every element is the combination of the `I(s) a(ρ)` with its coefficients, so a coefficient of a
product or of a differential is a combination of those of products and differentials of the
elements `a(ρ)`.

## Main results

* `BorderedFloer.MatchedAlgebra.coeffAt_mul`: the coefficients of a product.
* `BorderedFloer.MatchedAlgebra.coeffAt_differential`: the coefficients of a differential.
-/

namespace BorderedFloer

open Finset Strand PointedMatchedCircle

namespace MatchedAlgebra

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- The pairs occupied after a set of chords. -/
def pairsAfter (Z : PointedMatchedCircle k) (s : Finset (Fin (2 * k)))
    (ρ : Finset (Fin (4 * k) × Fin (4 * k))) : Finset (Fin (2 * k)) :=
  (s \ ρ.image fun c => Z.matching c.1) ∪ ρ.image fun c => Z.matching c.2

/-- Without chords the pairs stay. -/
theorem pairsAfter_empty (s : Finset (Fin (2 * k))) : pairsAfter Z s ∅ = s := by
  simp [pairsAfter]

/-- Evaluation at a diagram, as an additive map. -/
def evalAt (Z : PointedMatchedCircle k) (h : Strand (4 * k)) : MatchedAlgebra Z →+ ZMod 2 where
  toFun a := a.toStrands h
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The coefficient at a set of pairs and a set of chords, as an additive map. -/
noncomputable def coeffHom (s : Finset (Fin (2 * k))) (ρ : Finset (Fin (4 * k) × Fin (4 * k))) :
    MatchedAlgebra Z →+ ZMod 2 :=
  AddMonoidHom.mk' (fun a => a.coeffAt s ρ) fun a b => coeffAt_add a b s ρ

/-- An element multiplied by a scalar. -/
theorem coeffAt_smul (c : ZMod 2) (a : MatchedAlgebra Z) (s : Finset (Fin (2 * k)))
    (ρ : Finset (Fin (4 * k) × Fin (4 * k))) : (c • a).coeffAt s ρ = c * a.coeffAt s ρ := by
  rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) c with rfl | rfl
  · rw [zero_smul, zero_mul]
    exact map_zero (coeffHom s ρ)
  · rw [one_smul, one_mul]

/-- Every element is the combination of the `I(s) a(ρ)` with its coefficients. -/
theorem eq_sum_coeffAt (a : MatchedAlgebra Z) :
    a = ∑ s, ∑ ρ, a.coeffAt s ρ • (idempotent Z s * chordElement Z ρ) := by
  classical
  apply toStrands_injective
  ext h
  change a.toStrands h = evalAt Z h _
  simp only [map_sum]
  change _ = ∑ s, ∑ ρ, a.coeffAt s ρ * (idempotent Z s * chordElement Z ρ).toStrands h
  simp only [idempotent_mul_apply]
  rw [Finset.sum_eq_single (h.source.image Z.matching), Finset.sum_eq_single h.moving]
  · simp only [if_true]
    change _ = _ * (if Z.IsSection h ∧ h.moving = h.moving then 1 else 0)
    by_cases hh : Z.IsSection h
    · simp [hh, coeffAt_eq a hh]
    · simpa [hh] using of_not_not fun e => hh ((isMatched a).1 h e)
  · intro ρ _ hρ
    simp only [if_true]
    change _ * (if Z.IsSection h ∧ h.moving = ρ then (1 : ZMod 2) else 0) = 0
    simp [Ne.symm hρ]
  · simp
  · intro s _ hs
    simp [Ne.symm hs]
  · simp

/-- The element of a set of chords at an idempotent on the left selects the one on the right. -/
theorem idempotent_mul_chordElement_mul_idempotent (s t : Finset (Fin (2 * k)))
    (ρ : Finset (Fin (4 * k) × Fin (4 * k))) :
    idempotent Z s * chordElement Z ρ * idempotent Z t =
      if pairsAfter Z s ρ = t then idempotent Z s * chordElement Z ρ else 0 := by
  classical
  apply toStrands_injective
  ext h
  rw [mul_idempotent_apply]
  by_cases hh : (idempotent Z s * chordElement Z ρ).toStrands h = 0
  · rw [hh, ite_self]
    split_ifs
    · exact hh.symm
    · rfl
  · have hs : h.source.image Z.matching = s := by
      by_contra e
      exact hh (by rw [idempotent_mul_apply, if_neg e])
    have hc : Z.IsSection h ∧ h.moving = ρ := by
      by_contra e
      refine hh ?_
      rw [idempotent_mul_apply, if_pos hs]
      exact if_neg e
    rw [image_target hc.1, hc.2, hs]
    change (if pairsAfter Z s ρ = t then _ else _) = _
    split_ifs <;> rfl

/-- The coefficient of `I(s) a(ρ')` in the product of two elements of sets of chords. -/
noncomputable def mulConstant (Z : PointedMatchedCircle k) (s : Finset (Fin (2 * k)))
    (ρ σ ρ' : Finset (Fin (4 * k) × Fin (4 * k))) : ZMod 2 :=
  (chordElement Z ρ * chordElement Z σ).coeffAt s ρ'

/-- The coefficient of `I(s) a(ρ')` in the differential of the element of a set of chords. -/
noncomputable def diffConstant (Z : PointedMatchedCircle k) (s : Finset (Fin (2 * k)))
    (ρ ρ' : Finset (Fin (4 * k) × Fin (4 * k))) : ZMod 2 :=
  (differential (chordElement Z ρ)).coeffAt s ρ'

/-- **The coefficients of a product.** -/
theorem coeffAt_mul (a b : MatchedAlgebra Z) (s : Finset (Fin (2 * k)))
    (ρ' : Finset (Fin (4 * k) × Fin (4 * k))) :
    (a * b).coeffAt s ρ' =
      ∑ ρ, ∑ σ, a.coeffAt s ρ * b.coeffAt (pairsAfter Z s ρ) σ * mulConstant Z s ρ σ ρ' := by
  classical
  have hterm : ∀ t u ρ σ,
      coeffHom s ρ' (a.coeffAt t ρ • (idempotent Z t * chordElement Z ρ) *
          (b.coeffAt u σ • (idempotent Z u * chordElement Z σ))) =
        if t = s ∧ pairsAfter Z s ρ = u then
          a.coeffAt t ρ * b.coeffAt u σ * mulConstant Z s ρ σ ρ' else 0 := by
    intro t u ρ σ
    rw [smul_mul_assoc, mul_smul_comm]
    change MatchedAlgebra.coeffAt _ _ _ = _
    rw [coeffAt_smul, coeffAt_smul, ← mul_assoc (idempotent Z t * chordElement Z ρ),
      idempotent_mul_chordElement_mul_idempotent, mulConstant, ← mul_assoc]
    by_cases ht : t = s
    · subst ht
      by_cases hu : pairsAfter Z t ρ = u
      · rw [if_pos hu, if_pos ⟨rfl, hu⟩, mul_assoc (idempotent Z t), coeffAt_idempotent_mul,
          if_pos rfl]
      · rw [if_neg hu, if_neg fun e => hu e.2, zero_mul]
        exact mul_eq_zero_of_right _ (map_zero (coeffHom t ρ'))
    · rw [if_neg (fun e : t = s ∧ _ => ht e.1)]
      split_ifs
      · rw [mul_assoc (idempotent Z t), coeffAt_idempotent_mul, if_neg (Ne.symm ht), mul_zero]
      · rw [zero_mul]
        exact mul_eq_zero_of_right _ (map_zero (coeffHom s ρ'))
  change coeffHom s ρ' (a * b) = _
  conv_lhs => rw [eq_sum_coeffAt a, eq_sum_coeffAt b]
  calc coeffHom s ρ' ((∑ t, ∑ ρ, a.coeffAt t ρ • (idempotent Z t * chordElement Z ρ)) *
        ∑ u, ∑ σ, b.coeffAt u σ • (idempotent Z u * chordElement Z σ))
      = ∑ t, ∑ ρ, ∑ u, ∑ σ, if t = s ∧ pairsAfter Z s ρ = u then
          a.coeffAt t ρ * b.coeffAt u σ * mulConstant Z s ρ σ ρ' else 0 := by
        simp only [Finset.sum_mul, map_sum]
        refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun ρ _ => ?_
        simp only [Finset.mul_sum, map_sum, hterm]
    _ = ∑ ρ, ∑ u, ∑ σ, if pairsAfter Z s ρ = u then
          a.coeffAt s ρ * b.coeffAt u σ * mulConstant Z s ρ σ ρ' else 0 := by
        rw [Finset.sum_eq_single s (fun t _ ht => by simp [ht]) (by simp)]
        simp
    _ = _ := by
        refine Finset.sum_congr rfl fun ρ _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun σ _ => by simp

/-- **The coefficients of a differential.** -/
theorem coeffAt_differential (a : MatchedAlgebra Z) (s : Finset (Fin (2 * k)))
    (ρ' : Finset (Fin (4 * k) × Fin (4 * k))) :
    (differential a).coeffAt s ρ' = ∑ ρ, a.coeffAt s ρ * diffConstant Z s ρ ρ' := by
  classical
  have hterm : ∀ t ρ,
      coeffHom s ρ' (differential (a.coeffAt t ρ • (idempotent Z t * chordElement Z ρ))) =
        if t = s then a.coeffAt t ρ * diffConstant Z s ρ ρ' else 0 := by
    intro t ρ
    change MatchedAlgebra.coeffAt _ _ _ = _
    rw [map_smul, coeffAt_smul, differential_mul, differential_idempotent, zero_mul, zero_add,
      coeffAt_idempotent_mul, diffConstant]
    by_cases ht : t = s
    · rw [if_pos ht, if_pos ht.symm]
    · rw [if_neg ht, if_neg (Ne.symm ht), mul_zero]
  change coeffHom s ρ' (differential a) = _
  conv_lhs => rw [eq_sum_coeffAt a]
  simp only [map_sum, hterm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun ρ _ => by simp

/-- A coefficient is only seen where a section carries its chords. -/
theorem coeffAt_mul_chordElement_coeffAt (a : MatchedAlgebra Z) (s : Finset (Fin (2 * k)))
    (ρ ρ' : Finset (Fin (4 * k) × Fin (4 * k))) :
    a.coeffAt s ρ * (chordElement Z ρ).coeffAt s ρ' = if ρ' = ρ then a.coeffAt s ρ else 0 := by
  classical
  unfold coeffAt
  by_cases hρ : ρ' = ρ
  · subst hρ
    by_cases h : ∃ f, Z.IsSection f ∧ f.moving = ρ' ∧ f.source.image Z.matching = s
    · rw [dif_pos h, dif_pos h, if_pos rfl]
      change _ * (if Z.IsSection h.choose ∧ h.choose.moving = ρ' then (1 : ZMod 2) else 0) = _
      rw [if_pos ⟨h.choose_spec.1, h.choose_spec.2.1⟩, mul_one]
    · simp [dif_neg h]
  · rw [if_neg hρ]
    by_cases h : ∃ f, Z.IsSection f ∧ f.moving = ρ' ∧ f.source.image Z.matching = s
    · rw [dif_pos h]
      change _ * (if Z.IsSection h.choose ∧ h.choose.moving = ρ then (1 : ZMod 2) else 0) = 0
      rw [if_neg fun e => hρ (h.choose_spec.2.1.symm.trans e.2), mul_zero]
    · simp [dif_neg h]

/-- No chords first: the product is the second factor. -/
theorem mulConstant_empty_left (s : Finset (Fin (2 * k)))
    (σ ρ' : Finset (Fin (4 * k) × Fin (4 * k))) :
    mulConstant Z s ∅ σ ρ' = (chordElement Z σ).coeffAt s ρ' := by
  change ((1 : MatchedAlgebra Z) * chordElement Z σ).coeffAt s ρ' = _
  rw [one_mul]

/-- No chords second: the product is the first factor. -/
theorem mulConstant_empty_right (s : Finset (Fin (2 * k)))
    (ρ ρ' : Finset (Fin (4 * k) × Fin (4 * k))) :
    mulConstant Z s ρ ∅ ρ' = (chordElement Z ρ).coeffAt s ρ' := by
  change (chordElement Z ρ * (1 : MatchedAlgebra Z)).coeffAt s ρ' = _
  rw [mul_one]

/-- A product of elements with chords has chords. -/
theorem mulConstant_empty_result {s : Finset (Fin (2 * k))}
    {ρ σ : Finset (Fin (4 * k) × Fin (4 * k))} (h : ρ.Nonempty ∨ σ.Nonempty) :
    mulConstant Z s ρ σ ∅ = 0 := by
  classical
  unfold mulConstant coeffAt
  by_cases he : ∃ f, Z.IsSection f ∧ f.moving = ∅ ∧ f.source.image Z.matching = s
  · rw [dif_pos he]
    change ((chordElement Z ρ).toStrands * (chordElement Z σ).toStrands) he.choose = 0
    rw [StrandsAlgebra.mul_apply]
    refine Finset.sum_eq_zero fun f _ => Finset.sum_eq_zero fun g _ => ?_
    split_ifs with hc
    · have hhor := (moving_eq_empty _).1 he.choose_spec.2.1
      have key : ∀ i j, f.1 i = some j → i = j ∧ g.1 j = some j := fun i j hij => by
        obtain ⟨l, hl⟩ := mem_source.1 (hc.1.1 ▸ mem_target.2 ⟨i, hij⟩)
        have hil : (f.comp g).1 i = some l := by rw [comp_apply, hij]; exact hl
        obtain rfl : i = l := hhor i l (hc.2 ▸ hil)
        obtain rfl : i = j := le_antisymm (f.le hij) (g.le hl)
        exact ⟨rfl, hl⟩
      change (if Z.IsSection f ∧ f.moving = ρ then (1 : ZMod 2) else 0) *
        (if Z.IsSection g ∧ g.moving = σ then 1 else 0) = 0
      rcases h with h | h
      · rw [if_neg, zero_mul]
        rintro ⟨-, e⟩
        refine h.ne_empty (e ▸ (moving_eq_empty f).2 fun i j hij => (key i j hij).1)
      · rw [if_neg (c := Z.IsSection g ∧ g.moving = σ), mul_zero]
        rintro ⟨-, e⟩
        refine h.ne_empty (e ▸ (moving_eq_empty g).2 fun i j hij => ?_)
        obtain ⟨m, hm⟩ := mem_target.1 (hc.1.1.symm ▸ mem_source.2 ⟨j, hij⟩)
        exact Option.some.inj ((key m i hm).2.symm.trans hij)
    · rfl
  · rw [dif_neg he]

/-- A differential has chords. -/
theorem diffConstant_empty_result (s : Finset (Fin (2 * k)))
    (ρ : Finset (Fin (4 * k) × Fin (4 * k))) : diffConstant Z s ρ ∅ = 0 := by
  classical
  unfold diffConstant coeffAt
  by_cases he : ∃ f, Z.IsSection f ∧ f.moving = ∅ ∧ f.source.image Z.matching = s
  · rw [dif_pos he]
    change StrandsAlgebra.differential (chordElement Z ρ).toStrands he.choose = 0
    rw [StrandsAlgebra.differential_apply]
    refine Finset.sum_eq_zero fun f _ => Finset.sum_eq_zero fun q hq => ?_
    rw [if_neg]
    rintro ⟨e, -⟩
    have hhor := (moving_eq_empty _).1 he.choose_spec.2.1
    obtain ⟨hlt, hpos, -⟩ := mem_inversions.1 hq
    rcases hj : f.1 q.2 with _ | j
    · simp [value, hj] at hpos
    · have e' : he.choose.1 q.1 = some j := by
        rw [← congrFun e q.1, Equiv.swap_apply_left, hj]
      obtain rfl : q.1 = j := hhor _ _ e'
      exact absurd (f.le hj) (not_le.2 hlt)
  · rw [dif_neg he]

/-- Without chords there is no differential. -/
theorem diffConstant_empty (s : Finset (Fin (2 * k))) (ρ' : Finset (Fin (4 * k) × Fin (4 * k))) :
    diffConstant Z s ∅ ρ' = 0 := by
  have h := coeffAt_differential (1 : MatchedAlgebra Z) s ρ'
  rw [Finset.sum_eq_single ∅ (fun ρ _ hρ => by rw [coeffAt_one, if_neg hρ, zero_mul]) (by simp),
    coeffAt_one, if_pos rfl, one_mul, ← sum_idempotent, map_sum,
    Finset.sum_congr rfl fun t _ => differential_idempotent t, Finset.sum_const_zero] at h
  rw [← h]
  exact map_zero (coeffHom s ρ')

/-- A differential keeps the pairs at the far end. -/
theorem pairsAfter_of_diffConstant {s : Finset (Fin (2 * k))}
    {ρ ρ' : Finset (Fin (4 * k) × Fin (4 * k))} (h : diffConstant Z s ρ ρ' ≠ 0) :
    pairsAfter Z s ρ' = pairsAfter Z s ρ := by
  have e : diffConstant Z s ρ ρ' = (differential (idempotent Z s * chordElement Z ρ *
      idempotent Z (pairsAfter Z s ρ))).coeffAt s ρ' := by
    rw [idempotent_mul_chordElement_mul_idempotent, if_pos rfl, differential_mul,
      differential_idempotent, zero_mul, zero_add, coeffAt_idempotent_mul, if_pos rfl]
    rfl
  rw [differential_mul, differential_idempotent, mul_zero, add_zero,
    coeffAt_mul_idempotent] at e
  by_contra hne
  exact h (e.trans (if_neg hne))

/-- A product ends at the pairs after both. -/
theorem pairsAfter_of_mulConstant {s : Finset (Fin (2 * k))}
    {ρ σ ρ' : Finset (Fin (4 * k) × Fin (4 * k))} (h : mulConstant Z s ρ σ ρ' ≠ 0) :
    pairsAfter Z s ρ' = pairsAfter Z (pairsAfter Z s ρ) σ := by
  have e : mulConstant Z s ρ σ ρ' = ((idempotent Z s * chordElement Z ρ *
      idempotent Z (pairsAfter Z s ρ)) * chordElement Z σ *
        idempotent Z (pairsAfter Z (pairsAfter Z s ρ) σ)).coeffAt s ρ' := by
    have h2 : idempotent Z s * chordElement Z ρ * idempotent Z (pairsAfter Z s ρ) *
        chordElement Z σ * idempotent Z (pairsAfter Z (pairsAfter Z s ρ) σ) =
      idempotent Z s * (chordElement Z ρ * chordElement Z σ) := by
      rw [mul_assoc _ (chordElement Z σ), mul_assoc _ (idempotent Z (pairsAfter Z s ρ)),
        ← mul_assoc (idempotent Z (pairsAfter Z s ρ)) (chordElement Z σ),
        idempotent_mul_chordElement_mul_idempotent, if_pos rfl, ← mul_assoc, ← mul_assoc,
        idempotent_mul_chordElement_mul_idempotent, if_pos rfl, mul_assoc]
    rw [h2, coeffAt_idempotent_mul, if_pos rfl]
    rfl
  rw [coeffAt_mul_idempotent] at e
  by_contra hne
  exact h (e.trans (if_neg hne))

end MatchedAlgebra

end BorderedFloer
