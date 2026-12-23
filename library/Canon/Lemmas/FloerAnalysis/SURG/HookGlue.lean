/-
A map onto a hook glued from a map onto its column and a map onto its row.
-/
import Canon.Lemmas.FloerAnalysis.SURG.HookTriangular

/-!
# Two maps glued along the corner of a hook

The hook of `s` consists of the column `i = 0`, over the generators `g` with `A g ≤ s`, and the
row `j = s`, over those with `s ≤ A g`.  As the differential raises neither level, the coefficient
at a basis element of the column only sees the column and that at one of the row only the row.  So
two maps from a class of a labelled complex, one to the generators with `A g ≤ s` commuting with
the differential of the column and one to those with `s ≤ A g` commuting with that of the row,
which agree at the corner, glue to a chain map onto the hook.

## Main result

* `FloerAnalysis.Surgery.nonempty_classHomology_equiv_hook_of_twoMaps`,
  `FloerAnalysis.Surgery.finrank_classHomology_eq_regionRank_of_twoMaps`.
-/

namespace FloerAnalysis.Surgery

open HeegaardFloer KnotFloer Finsupp Module

variable {G X L : Type*} [Finite G] {D : (G × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (G × ℤ →₀ ZMod 2)}
  {A : G → ℤ} {s : ℤ} {lab : X → L} {l : L} {δ : (X →₀ ZMod 2) →ₗ[ZMod 2] (X →₀ ZMod 2)}

omit [Finite G] in
/-- The coefficient of an image at one basis element depends only on the coefficients at those
basis elements that reach it. -/
theorem apply_eq_of_eq_on_sources (q : G × ℤ) {v w : G × ℤ →₀ ZMod 2}
    (h : ∀ p, D (single p 1) q ≠ 0 → v p = w p) : D v q = D w q := by
  rw [← sub_eq_zero, ← Finsupp.sub_apply, ← map_sub, Counts.apply_eq_sum_support]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [Finsupp.sub_apply]
  by_cases hp : D (single p 1) q = 0
  · rw [hp, mul_zero]
  · rw [h p hp, sub_self, zero_mul]

variable (e : {x : X // lab x ∈ ({l} : Set L)} ≃ G)
  (Pw Pz : ({x : X // lab x ∈ ({l} : Set L)} →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2))
  (fil : ∀ p q, D (single p 1) q ≠ 0 → q.2 ≤ p.2 ∧ q.2 + A q.1 ≤ p.2 + A p.1)
  (hw : ∀ x g, Pw (single x 1) g ≠ 0 → A g ≤ s)
  (hz : ∀ x g, Pz (single x 1) g ≠ 0 → s ≤ A g)
  (agree : ∀ x g, A g = s → Pw (single x 1) g = Pz (single x 1) g)
  (diag : ∀ x, (if A (e x) ≤ s then Pw (single x 1) (e x) else Pz (single x 1) (e x)) = 1)
  {R : {x : X // lab x ∈ ({l} : Set L)} → {x : X // lab x ∈ ({l} : Set L)} → Prop}
  (offDiag : ∀ x y, x ≠ y →
    (if A (e y) ≤ s then Pw (single x 1) (e y) else Pz (single x 1) (e y)) ≠ 0 → R x y)
  (acyclic : ∀ x, ¬ Relation.TransGen R x x)
  (column : ∀ x g, A g ≤ s →
    D (mapDomain (fun y => (y, (0 : ℤ))) (Pw (single x 1))) (g, 0) =
      Pw (levelComponent lab lab {l} δ (single x 1)) g)
  (row : ∀ x g, s < A g →
    D (mapDomain (fun y => (y, s - A y)) (Pz (single x 1))) (g, s - A g) =
      Pz (levelComponent lab lab {l} δ (single x 1)) g)

include fil hw hz agree diag offDiag acyclic column row in
/-- **Two maps glue to an isomorphism with a hook**: the class has the homology of the hook. -/
theorem nonempty_classHomology_equiv_hook_of_twoMaps :
    Nonempty (differentialHomology (levelComponent lab lab {l} δ) ≃ₗ[ZMod 2]
      differentialHomology (projection D {q : G × ℤ | max q.2 (q.2 + A q.1 - s) = 0}
        {q : G × ℤ | max q.2 (q.2 + A q.1 - s) = 0})) := by
  classical
  let pos : G → G × ℤ := fun y => (y, min 0 (s - A y))
  have hpos : Function.Injective pos := fun y y' h => (Prod.ext_iff.1 h).1
  let P : ({x : X // lab x ∈ ({l} : Set L)} →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2) :=
    linearCombination (ZMod 2) fun x =>
      (Pw (single x 1)).filter (fun y => A y ≤ s) + (Pz (single x 1)).filter fun y => ¬ A y ≤ s
  have hP : ∀ v y, P v y = if A y ≤ s then Pw v y else Pz v y := by
    intro v y
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => simp only [map_add, Finsupp.add_apply, hu, hv]; split_ifs <;> rfl
    | single x t =>
      rw [← smul_single_one, map_smul, map_smul, map_smul]
      simp only [P, linearCombination_single, one_smul, Finsupp.smul_apply, Finsupp.add_apply,
        Finsupp.filter_apply]
      split_ifs <;> simp
  let Ψ := lmapDomain (ZMod 2) (ZMod 2) pos ∘ₗ P
  have hval : ∀ v y, Ψ v (pos y) = P v y := fun v y => mapDomain_apply hpos _ _
  have hout : ∀ v (q : G × ℤ), q.2 ≠ min 0 (s - A q.1) → Ψ v q = 0 := fun v q hq =>
    mapDomain_of_notMem_range _ _ fun ⟨y, hy⟩ => hq (by rw [← hy])
  refine nonempty_classHomology_equiv_hook e Ψ (fun x q hne => ?_) (fun x => ?_)
    (fun x y hxy hne => ?_) acyclic fun x q hq => ?_
  · by_contra hq
    refine hne (hout _ q fun h => hq ?_)
    omega
  · exact (hval _ _).trans ((hP _ _).trans (diag x))
  · exact offDiag x y hxy ((hP _ _).symm.trans_ne ((hval _ _).symm.trans_ne hne))
  · obtain ⟨g, i⟩ := q
    simp only at hq
    by_cases hg : A g ≤ s
    · obtain rfl : i = 0 := by omega
      rw [show ((g, 0) : G × ℤ) = pos g from Prod.ext rfl (by simp only [pos]; omega), hval, hP,
        if_pos hg, ← column x g hg,
        show pos g = ((g, 0) : G × ℤ) from Prod.ext rfl (by simp only [pos]; omega)]
      refine apply_eq_of_eq_on_sources _ fun p hp => ?_
      obtain ⟨y, b⟩ := p
      have := (fil _ _ hp).1
      by_cases hb : b = 0
      · subst hb
        rw [mapDomain_apply (fun y y' h => (Prod.ext_iff.1 h).1)]
        by_cases hy : A y ≤ s
        · rw [show ((y, 0) : G × ℤ) = pos y from Prod.ext rfl (by simp only [pos]; omega), hval,
            hP, if_pos hy]
        · rw [hout _ _ (by simp only; omega), eq_comm]
          by_contra hne
          exact hy (hw x y hne)
      · rw [hout _ _ (by simp only at this ⊢; omega),
          mapDomain_of_notMem_range _ _ fun ⟨y', hy'⟩ => hb (Prod.ext_iff.1 hy').2.symm]
    · obtain rfl : i = s - A g := by omega
      rw [show ((g, s - A g) : G × ℤ) = pos g from Prod.ext rfl (by simp only [pos]; omega), hval,
        hP, if_neg hg, ← row x g (not_le.1 hg),
        show pos g = ((g, s - A g) : G × ℤ) from Prod.ext rfl (by simp only [pos]; omega)]
      refine apply_eq_of_eq_on_sources _ fun p hp => ?_
      obtain ⟨y, b⟩ := p
      have := (fil _ _ hp).2
      simp only [sub_add_cancel] at this
      by_cases hb : b = s - A y
      · subst hb
        rw [mapDomain_apply (fun y y' h => (Prod.ext_iff.1 h).1)]
        by_cases hy : s ≤ A y
        · rw [show ((y, s - A y) : G × ℤ) = pos y from Prod.ext rfl (by simp only [pos]; omega),
            hval, hP]
          split_ifs with hy'
          · exact agree x y (le_antisymm hy' hy)
          · rfl
        · rw [hout _ _ (by simp only; omega), eq_comm]
          by_contra hne
          exact hy (hz x y hne)
      · rw [hout _ _ (by simp only; omega),
          mapDomain_of_notMem_range _ _ fun ⟨y', hy'⟩ => hb (by
            obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hy'
            simp only at h1 h2
            rw [← h2, h1])]

include fil hw hz agree diag offDiag acyclic column row in
/-- The class has as many dimensions of homology as the hook. -/
theorem finrank_classHomology_eq_regionRank_of_twoMaps :
    finrank (ZMod 2) (differentialHomology (levelComponent lab lab {l} δ)) =
      regionRank D A {p : ℤ × ℤ | max p.1 (p.2 - s) = 0} :=
  (nonempty_classHomology_equiv_hook_of_twoMaps e Pw Pz fil hw hz agree diag offDiag acyclic column
    row).elim fun f => f.finrank_eq

end FloerAnalysis.Surgery
