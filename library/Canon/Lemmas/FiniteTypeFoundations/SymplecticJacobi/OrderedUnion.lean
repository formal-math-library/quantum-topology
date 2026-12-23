import Canon.Lemmas.FiniteTypeFoundations.SymplecticJacobi.Symmetrisation

/-!
# The product of symplectic Jacobi diagrams is the ordered disjoint union

The symmetrisation `χ` sends a diagram with coloured legs to the average of all orders of its legs,
in the space of the diagrams with ordered legs modulo the STU-like relation.  It carries the product
`⋆` of symplectic Jacobi diagrams to the disjoint union in which the legs of the second diagram come
after those of the first.

## Main results

* `SymplecticJacobi.Space.star_chiInverse`: the product of two values of the formula of `χ⁻¹`.
* `SymplecticJacobi.Space.exists_symmetrisation_star`: `x ⋆ y` is `χ⁻¹` of the ordered disjoint
  union of `χ x` and `χ y`.
-/

noncomputable section

namespace FiniteTypeFoundations

namespace SymplecticJacobi

open Jacobi Jacobi.GaussianParts Function

namespace Space

variable {H : Type} [AddCommGroup H] [Module ℚ H] {ω : H →ₗ[ℚ] H →ₗ[ℚ] ℚ}
variable {L M : Type} [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M]

omit [Fintype L] [Fintype M] in
/-- The part without strut components of a union. -/
theorem strutFree_union_eq (x : Jacobi.Space ℚ L) (y : Jacobi.Space ℚ M) :
    strutFree (Jacobi.Space.union ℚ x y) = Jacobi.Space.union ℚ (strutFree x) (strutFree y) := by
  refine LinearMap.congr_fun₂ (f := (Jacobi.Space.union ℚ).compr₂ strutFree)
    (g := (Jacobi.Space.union ℚ).compl₁₂ strutFree strutFree)
    (Jacobi.Space.hom_ext fun a D => Jacobi.Space.hom_ext fun b E => ?_) x y
  simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, strutFree_of,
    Jacobi.Space.union_of_of]
  by_cases h : D.LegsOnVertices ∧ E.LegsOnVertices
  · rw [if_pos h.1, if_pos h.2, Jacobi.Space.union_of_of]
    exact strutFree_cls _ (h.1.sum h.2)
  · have h0 : ¬ ((D.sum E).relabel (Fintype.equivFin _)).LegsOnVertices := by
      refine fun hs => h ⟨fun l => ?_, fun l => ?_⟩
      · obtain ⟨q, hq⟩ := (legsOnVertices_map_iff _ _ _).1 hs (Sum.inl l)
        have h1 := D.sum_pair_inl E (Sum.inr l)
        rcases hl : D.pair (Sum.inr l) with p | l'
        · exact ⟨p, rfl⟩
        · rw [hl] at h1
          exact absurd (hq.symm.trans h1) Sum.inl_ne_inr
      · obtain ⟨q, hq⟩ := (legsOnVertices_map_iff _ _ _).1 hs (Sum.inr l)
        have h1 := D.sum_pair_inr E (Sum.inr l)
        rcases hl : E.pair (Sum.inr l) with p | l'
        · exact ⟨p, rfl⟩
        · rw [hl] at h1
          exact absurd (hq.symm.trans h1) Sum.inl_ne_inr
    rw [Diagram.cls, strutFree_of, if_neg h0]
    split_ifs with h1 h2
    · exact absurd ⟨h1, h2⟩ h
    all_goals simp

/-- **The product after gluings in both factors.** -/
theorem star_glueWeighted (k : L → L → ℚ) (k' : M → M → ℚ) (c : L → H) (d : M → H)
    (x : Jacobi.Space ℚ L) (z : Jacobi.Space ℚ M) :
    star ω (glueWeighted ω k c (strutFree x)) (glueWeighted ω k' d (strutFree z)) =
      glueWeighted ω (rightCoeff k' + (leftCoeff k + crossHalf)) (Sum.elim c d)
        (Jacobi.Space.union ℚ (strutFree x) (strutFree z)) := by
  classical
  rw [← sum_glueWeighted, glueWeighted_apply ω k' d, map_sum]
  simp only [map_smul]
  refine Fintype.sum_of_injective (fun m => sumPairs (⟨id, fun _ => rfl⟩ : LegPairs L) m)
    (fun p q h => Subtype.ext (funext fun l =>
      Sum.inr_injective (congrFun (congrArg Subtype.val h) (Sum.inr l)))) _ _ (fun u hu => ?_)
    fun m => ?_
  · obtain ⟨a, ha, hne⟩ : ∃ a, u.1 a ≠ a ∧ (a.isLeft ∨ (u.1 a).isLeft) := by
      by_contra hcon
      push Not at hcon
      have hl : ∀ b, u.1 (Sum.inl b) = Sum.inl b := fun b => by
        by_contra h
        simpa using (hcon _ h).1
      have hr : ∀ l, ∃ l', u.1 (Sum.inr l) = Sum.inr l' := fun l => by
        rcases h : u.1 (Sum.inr l) with b | l'
        · have := congrArg u.1 h
          rw [u.2, hl] at this
          exact absurd this Sum.inr_ne_inl
        · exact ⟨l', rfl⟩
      choose f hf using hr
      refine hu ⟨⟨f, fun l => Sum.inr_injective (α := L) (by rw [← hf, ← hf, u.2])⟩,
        Subtype.ext (funext fun a => ?_)⟩
      rcases a with b | l
      · exact (hl b).symm
      · exact (hf l).symm
    rw [GaussianParts.pairWeight, Finset.prod_eq_zero (mk_mem_movedPairs ha) ?_, zero_smul]
    rcases a with l | b <;> rcases h : u.1 _ with l' | b' <;>
      simp [h, pairFormWeight, rightCoeff] at hne ⊢
  · rw [(pairWeight_sumPairs_id ω (fun _ _ => 0) k' c d ⟨id, fun _ => rfl⟩ m).2]
    refine congrArg _ ?_
    have hu := contract_union (R := ℚ) 0 (m := (id : L → L)) (fun _ => rfl) m.2 (strutFree x)
      (strutFree z)
    rw [contract_id, Jacobi.Space.union_relabelLegs_left] at hu
    rw [← strutFree_contract, star_glueWeighted_left, strutFree_contract]
    change _ = glueWeighted ω _ _ (Jacobi.Space.contract ℚ 0 (Sum.map id m.1) _
      (Jacobi.Space.union ℚ (strutFree x) (strutFree z)))
    rw [hu]
    erw [glueWeighted_relabelLegs, glueWeighted_relabelLegs]
    congr 2
    · funext a b
      rcases a with a | a <;> rcases b with b | b <;> rfl
    · funext a
      rcases a with a | a <;> rfl

/-- The order of the points of a union in which those of the first part come first. -/
theorem precedingHalf_finSum {m m' : ℕ} :
    precedingHalf (fun a b : Fin m ⊕ Fin m' => finSumFinEquiv a < finSumFinEquiv b) =
      rightCoeff (precedingHalf (· < ·)) + (leftCoeff (precedingHalf (· < ·)) + crossHalf) := by
  funext a b
  have h (i : Fin m) (j : Fin m') : Fin.castAdd m' i < Fin.natAdd m j := by
    simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
    omega
  rcases a with a | a <;> rcases b with b | b <;>
    simp [precedingHalf, rightCoeff, leftCoeff, crossHalf, leftBeforeRight, h, (h _ _).asymm,
      (Fin.strictMono_castAdd m').lt_iff_lt]

/-- **The product is the ordered disjoint union**, read through the formula of `χ⁻¹`. -/
theorem star_chiInverse {m m' : ℕ} (c : Fin m → H) (d : Fin m' → H)
    (x : Jacobi.Space ℚ (Fin m)) (y : Jacobi.Space ℚ (Fin m')) :
    star ω (chiInverse ω (· < ·) c x) (chiInverse ω (· < ·) d y) =
      chiInverse ω (· < ·) (Fin.append c d)
        (Jacobi.Space.relabelLegs ℚ finSumFinEquiv (Jacobi.Space.union ℚ x y)) := by
  have hcd : Fin.append c d ∘ finSumFinEquiv = Sum.elim c d := by
    funext a
    rcases a with a | a <;> simp
  rw [chiInverse_relabelLegs, hcd, chiInverse_eq_glueWeighted (fun _ _ h => h.asymm),
    chiInverse_eq_glueWeighted (fun _ _ h => h.asymm),
    chiInverse_eq_glueWeighted (fun _ _ h => h.asymm), star_glueWeighted, strutFree_union_eq,
    precedingHalf_finSum]

/-- **The product `⋆` is the ordered disjoint union, pulled back along the symmetrisation `χ`.**
Let `R` be spanned by the relations of the diagrams with ordered and coloured legs
`0 < 1 < ⋯ < m - 1`: there is no strut, a diagram is linear in the colours, and exchanging two
neighbours `a < b` of colours `x` and `y` changes it by `ω x y` times the diagram in which these two
legs are glued (the STU-like relation).  The disjoint union in which the legs of the second diagram
come after those of the first is a product `u` on the quotient by `R`, the symmetrisation `χ`, which
sends a diagram to the average of all orders of its legs, is an isomorphism onto this quotient, and
`x ⋆ y = χ⁻¹ (u (χ x) (χ y))`. -/
theorem exists_symmetrisation_star (hω : ∀ x, ω x x = 0) {R : Submodule ℚ (Coloured H)}
    (hR : R = Submodule.span ℚ (
      {x | ∃ (n m : ℕ) (D : Diagram (Fin n) (Fin m)) (c : Fin m → H),
        ¬ D.LegsOnVertices ∧ x = coloured c (Jacobi.Space.of ℚ n D)} ∪
      {x | ∃ (m : ℕ) (c : Fin m → H) (l : Fin m) (r : ℚ) (a b : H) (y : Jacobi.Space ℚ (Fin m)),
        x = coloured (update c l (r • a + b)) y - r • coloured (update c l a) y -
          coloured (update c l b) y} ∪
      {x | ∃ (n m k : ℕ) (D : Diagram (Fin n) (Fin m)) (c : Fin m → H) (a b : Fin m)
        (e : {l // Equiv.swap a b l = l} ≃o Fin k), D.LegsOnVertices ∧ a ⋖ b ∧
        x = coloured c (Jacobi.Space.of ℚ n D) - coloured (c ∘ Equiv.swap a b)
            (Jacobi.Space.relabelLegs ℚ (Equiv.swap a b) (Jacobi.Space.of ℚ n D)) -
          ω (c a) (c b) • coloured (fun i => c (e.symm i)) (Jacobi.Space.relabelLegs ℚ e.toEquiv
            (Jacobi.Space.contract ℚ 0 (Equiv.swap a b) (Equiv.swap_apply_self a b)
              (Jacobi.Space.of ℚ n D)))})) :
    ∃ (χ : Space H ≃ₗ[ℚ] Coloured H ⧸ R)
      (u : (Coloured H ⧸ R) →ₗ[ℚ] (Coloured H ⧸ R) →ₗ[ℚ] Coloured H ⧸ R),
      (∀ (n m : ℕ) (D : Diagram (Fin n) (Fin m)) (c : Fin m → H), χ (ofFin D c) =
        (m.factorial : ℚ)⁻¹ • ∑ π : Equiv.Perm (Fin m), R.mkQ (coloured (c ∘ π)
          (Jacobi.Space.relabelLegs ℚ π.symm (Jacobi.Space.of ℚ n D)))) ∧
      (∀ (m m' : ℕ) (c : Fin m → H) (d : Fin m' → H) (x : Jacobi.Space ℚ (Fin m))
        (y : Jacobi.Space ℚ (Fin m')), u (R.mkQ (coloured c x)) (R.mkQ (coloured d y)) =
          R.mkQ (coloured (Fin.append c d)
            (Jacobi.Space.relabelLegs ℚ finSumFinEquiv (Jacobi.Space.union ℚ x y)))) ∧
      ∀ x y, star ω x y = χ.symm (u (χ x) (χ y)) := by
  obtain ⟨χ, hχ, hσ⟩ := exists_symmetrisation hω hR
  refine ⟨χ, ((star ω).compl₁₂ χ.symm.toLinearMap χ.symm.toLinearMap).compr₂ χ.toLinearMap, hχ,
    fun m m' c d x y => ?_, fun x y => by simp⟩
  rw [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
    hσ, hσ, star_chiInverse, ← hσ, LinearEquiv.apply_symm_apply]

end Space

end SymplecticJacobi

end FiniteTypeFoundations

end
