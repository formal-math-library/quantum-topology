/-
Stendhal diagrams as a cut setting, and the two sides of a cut as a juxtaposition.
-/
import Canon.FoamCategories.Webster.Proofs.StandardChoice
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Juxtapose
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.ShuffleSpanning

/-!
# The two sides of a cut of Stendhal diagrams

The algebra of Stendhal diagrams is a cut setting, graded by the degree of diagrams, and so is its
opposite. What keeps to the two sides of a cut at the last red strand is a juxtaposition of
diagrams of the two sides.

## Main statements

* `FloerLinks.Webster.stendhalCutSetting_isOfTriples`, `isGraded_stendhalCutSetting`.
* `FloerLinks.Webster.e_mul_blocks_mul_e_mem`: the two sides juxtapose.
-/

noncomputable section

namespace FloerLinks.Webster

open Canon Canon.Stendhal Canon.IsCrossingFamily Canon.StendhalAlgebra
open scoped TensorProduct Classical

universe u v

variable {I : Type u} {D : CartanDatum I} {k : Type v} [CommRing k] (P : KLRParameters D k)

/-- The colour of a position after exchanging two neighbours. -/
lemma getElem?_swap {ν : I →₀ ℕ} {m : ℕ} (w : Triple ν m) {a : ℕ}
    (h : a + 1 < KLR.size ν + m) (i : ℕ) :
    (w.swap a).1[i]? = w.1[Equiv.swap a (a + 1) i]? := by
  show (KLR.swapAt w.1 a)[i]? = _
  have h' := KLR.getElem?_swapAt (l := w.1) (a := a) (by rw [w.length_eq]; exact h)
  by_cases hi : i = a
  · subst hi; rw [Equiv.swap_apply_left, h'.1]
  by_cases hi' : i = a + 1
  · subst hi'; rw [Equiv.swap_apply_right, h'.2]
  rw [Equiv.swap_apply_of_ne_of_ne hi hi', KLR.swapAt_getElem? w.1 hi hi']

/-- The degree of a crossing does not depend on the side it is read from. -/
lemma crossingDegree_swap {ν : I →₀ ℕ} {m : ℕ} (lam : Fin m → I → ℕ) (w : Triple ν m) (a : ℕ) :
    crossingDegree D lam (w.swap a).1 a = crossingDegree D lam w.1 a := by
  rcases lt_or_ge (a + 1) (KLR.size ν + m) with h | h
  swap
  · rw [show (w.swap a).1 = w.1 from KLR.swapAt_of_length_le (by rw [w.length_eq]; exact h)]
  obtain ⟨l₁, l₂, p, q, hw, rfl⟩ := w.exists_split₂ h
  rw [Triple.swap_val_append hw rfl, hw]
  have get (x y : Option I) : (l₁ ++ x :: y :: l₂)[l₁.length]? = some x ∧
      (l₁ ++ x :: y :: l₂)[l₁.length + 1]? = some y ∧
        (l₁ ++ x :: y :: l₂).take l₁.length = l₁ := by
    simp
  simp only [crossingDegree, get]
  rcases p with _ | i <;> rcases q with _ | j <;> simp [D.dot_comm]

section setting

variable {m : ℕ} (lam : Fin m → I → ℕ) (ν : I →₀ ℕ)

/-- Stendhal diagrams as a cut setting. -/
def stendhalCutSetting : CutSetting k (StendhalAlgebra P lam ν) (Triple ν m) where
  size := KLR.size ν + m
  e := e P lam
  x := x P lam ν
  τ := tau P lam ν
  red w i := w.1[i]? = some none
  swap w a := w.swap a
  swap_swap w a := Triple.swap_swap w a
  red_swap w a i h := by rw [getElem?_swap w h]
  e_mul_self := e_mul_self P lam
  e_mul_of_ne _ _ h := e_mul_of_ne P lam h
  x_mul_e := x_mul_e P lam
  x_mul_x := x_mul_x P lam
  tau_mul_e := tau_mul_e P lam
  tau_comm _ _ h := tau_mul_tau P lam h
  tau_mul_x _ _ h h' := tau_mul_x P lam h h'
  sq := tau_sq_mem
  braid := braid_mem
  tau_x_left a := (tau_mul_x_sub_mem a).1
  tau_x_right a := (tau_mul_x_sub_mem a).2
  tau_x_red w a h := by
    have hcomm : ∀ {p}, p ∈ dotAlgebra P lam ν → e P lam w * p = p * e P lam w := fun hp => by
      induction hp using Algebra.adjoin_induction with
      | mem p hp =>
        rcases hp with ⟨b, rfl⟩ | ⟨z, rfl⟩
        · exact (x_mul_e P lam b w).symm
        · by_cases hz : w = z
          · rw [hz]
          · rw [e_mul_of_ne P lam hz, e_mul_of_ne P lam (Ne.symm hz)]
      | algebraMap c => exact (Algebra.commutes c _).symm
      | add p q _ _ hp hq => rw [mul_add, add_mul, hp, hq]
      | mul p q _ _ hp hq => rw [← mul_assoc, hp, mul_assoc, hq, mul_assoc]
    rw [hcomm (tau_mul_x_sub_mem a).1, hcomm (tau_mul_x_sub_mem a).2]
    rcases lt_or_ge (a + 1) (KLR.size ν + m) with ha | ha
    swap
    · simp [tau_out P lam ha]
    obtain ⟨l₁, l₂, p, q, hw, hl⟩ := w.exists_split₂ ha
    have hpq : ¬(p = q ∧ p ≠ none) := by
      rintro ⟨rfl, hp⟩
      rcases h with h | h <;>
        simp [hw, hl] at h <;> exact hp h
    rw [tau_mul_x_left P lam hw hl, x_mul_tau_left P lam hw hl, if_neg hpq]
    exact ⟨rfl, rfl⟩
  tau_red w a ha h h' := by
    obtain ⟨l₁, l₂, p, q, hw, hl⟩ := w.exists_split₂ ha
    simp [hw, hl] at h h'
    subst h h'
    have hsw : (w.swap a).1 = l₁ ++ none :: none :: l₂ := Triple.swap_val_append hw hl
    rw [show e P lam w = e P lam ((w.swap a).swap a) by rw [Triple.swap_swap],
      ← tau_mul_e, tau_red P lam hsw hl]

lemma stendhalCutSetting_isOfTriples : (stendhalCutSetting P lam ν).IsOfTriples where
  size_eq := rfl
  red_iff _ _ := Iff.rfl
  swap_eq _ _ := rfl
  span_eq_top := strandSpan_eq_top fun a ha => ⟨a, ha, rfl⟩

lemma isGraded_stendhalCutSetting :
    (stendhalCutSetting P lam ν).IsGraded D lam (StendhalAlgebra.degreePiece P lam ν) where
  e_mem w := Submodule.subset_span (HasDegree.e w)
  tau_mem a w := Submodule.subset_span (HasDegree.tau a w)
  mul_mem ha hb := SetLike.GradedMul.mul_mem ha hb

/-- The degrees of the opposite algebra. -/
abbrev opDegreePiece (n : ℤ) : Submodule k (StendhalAlgebra P lam ν)ᵐᵒᵖ :=
  (StendhalAlgebra.degreePiece P lam ν n).map
    (MulOpposite.opLinearEquiv k : StendhalAlgebra P lam ν ≃ₗ[k] _).toLinearMap

lemma isGraded_stendhalCutSetting_op :
    (stendhalCutSetting P lam ν).op.IsGraded D lam (opDegreePiece P lam ν) where
  e_mem w := ⟨_, Submodule.subset_span (HasDegree.e w), rfl⟩
  tau_mem a w := by
    refine ⟨tau P lam ν a * e P lam (w.swap a), ?_, ?_⟩
    · rw [← crossingDegree_swap lam w a]
      exact Submodule.subset_span (HasDegree.tau a (w.swap a))
    · show MulOpposite.op (tau P lam ν a * e P lam (w.swap a)) =
        MulOpposite.op (tau P lam ν a) * MulOpposite.op (e P lam w)
      rw [← MulOpposite.op_mul, tau_mul_e, Triple.swap_swap]
  mul_mem := by
    rintro i j _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨b * a, add_comm j i ▸ SetLike.GradedMul.mul_mem hb ha, rfl⟩

end setting

section sides

variable {ℓ : ℕ} (Λ : Fin (ℓ + 1) → I → ℕ) (ν₁ ν₂ : I →₀ ℕ)

/-- A triple of one red strand on the left of a block. -/
def IsLastBlock (c : Triple ν₂ 1) : Prop := c.1.head? = some none

variable {ν₁ ν₂}

/-- Vertical strands of a juxtaposition pass the unit. -/
lemma unit_mul_e_append (u : Triple ν₁ ℓ) (c : Triple ν₂ 1) :
    (Placement.left ν₁ ν₂ Λ).unit P * e P Λ (u.append c) = e P Λ (u.append c) ∧
      (Placement.right ν₁ ν₂ Λ).unit P * e P Λ (u.append c) = e P Λ (u.append c) := by
  constructor
  · rw [← (Placement.idem_left_mul_idem_right ν₁ ν₂ Λ P u c).1, ← mul_assoc,
      Placement.unit_mul_idem]
  · rw [← (Placement.idem_left_mul_idem_right ν₁ ν₂ Λ P u c).2, ← mul_assoc,
      Placement.unit_mul_idem]

/-- The combinations of juxtapositions below rows cut at the last red strand. -/
def sidesSpan (ν₁ ν₂ : I →₀ ℕ) : Submodule k (StendhalAlgebra P Λ (ν₁ + ν₂)) :=
  Submodule.span k {y | ∃ p, ∃ (u : Triple ν₁ ℓ) (c : Triple ν₂ 1), IsLastBlock ν₂ c ∧
    y = juxtapose P Λ ν₁ ν₂ p * e P Λ (u.append c)}

/-- The combinations of juxtapositions below cut rows are stable under what keeps them so. -/
lemma sidesSpan_mul {y q : StendhalAlgebra P Λ (ν₁ + ν₂)}
    (hq : ∀ (u : Triple ν₁ ℓ) (c : Triple ν₂ 1), IsLastBlock ν₂ c →
      e P Λ (u.append c) * q ∈ sidesSpan P Λ ν₁ ν₂)
    (hy : y ∈ sidesSpan P Λ ν₁ ν₂) : y * q ∈ sidesSpan P Λ ν₁ ν₂ := by
  refine (Submodule.span_le.2 ?_ :
    _ ≤ (sidesSpan P Λ ν₁ ν₂).comap (LinearMap.mulRight k q)) hy
  rintro _ ⟨p, u, c, hc, rfl⟩
  simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulRight_apply]
  rw [mul_assoc]
  refine (Submodule.span_le.2 ?_ : _ ≤ (sidesSpan P Λ ν₁ ν₂).comap
    (LinearMap.mulLeft k (juxtapose P Λ ν₁ ν₂ p))) (hq u c hc)
  rintro _ ⟨p', u', c', hc', rfl⟩
  simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply]
  rw [← mul_assoc, ← map_mul]
  exact Submodule.subset_span ⟨_, u', c', hc', rfl⟩


/-- Below a row cut at the last red strand, what keeps to the two sides juxtaposes. -/
theorem e_append_mul_blocks_mem {b : StendhalAlgebra P Λ (ν₁ + ν₂)}
    (hb : b ∈ (stendhalCutSetting P Λ (ν₁ + ν₂)).blocks (KLR.size (ν₁ + ν₂) + (ℓ + 1))
      (KLR.size ν₁ + ℓ)) :
    ∀ (u : Triple ν₁ ℓ) (c : Triple ν₂ 1), IsLastBlock ν₂ c →
      e P Λ (u.append c) * b ∈ sidesSpan P Λ ν₁ ν₂ := by
  have hmem : ∀ p (u : Triple ν₁ ℓ) (c : Triple ν₂ 1), IsLastBlock ν₂ c →
      juxtapose P Λ ν₁ ν₂ p * e P Λ (u.append c) ∈ sidesSpan P Λ ν₁ ν₂ := fun p u c hc =>
    Submodule.subset_span ⟨p, u, c, hc, rfl⟩
  have hadd := (KLR.size_add ν₁ ν₂)
  induction hb using Algebra.adjoin_induction with
  | mem g hg =>
    intro u c hc
    rcases hg with hg | ⟨j, ⟨hj, hj1, hj2⟩, rfl⟩
    · induction hg using Algebra.adjoin_induction generalizing u c with
      | mem g hg =>
        rcases hg with ⟨q, rfl⟩ | ⟨w, rfl⟩
        · show e P Λ (u.append c) * x P Λ _ q ∈ _
          rw [← x_mul_e]
          rcases lt_or_ge q (KLR.size ν₁ + ℓ) with hq | hq
          · have e1 : juxtapose P Λ ν₁ ν₂ (x P _ ν₁ q ⊗ₜ e P _ c) * e P Λ (u.append c) =
                x P Λ _ q * e P Λ (u.append c) := by
              rw [juxtapose_tmul, Placement.hom_x _ _ hq, Placement.hom_e,
                show (Placement.left ν₁ ν₂ Λ).offset = 0 from rfl, Nat.zero_add, mul_assoc,
                ← (Placement.idem_left_mul_idem_right ν₁ ν₂ Λ P u c).2, ← mul_assoc _ _
                  ((Placement.left ν₁ ν₂ Λ).idem P u), Placement.idem_mul_idem, if_pos rfl,
                (Placement.idem_left_mul_idem_right ν₁ ν₂ Λ P u c).2, mul_assoc,
                (unit_mul_e_append P Λ u c).1]
            exact e1 ▸ hmem _ u c hc
          · rcases lt_or_ge q (KLR.size (ν₁ + ν₂) + (ℓ + 1)) with hq' | hq'
            · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hq
              have e1 : juxtapose P Λ ν₁ ν₂ (e P _ u ⊗ₜ x P _ ν₂ q) * e P Λ (u.append c) =
                  x P Λ _ (KLR.size ν₁ + ℓ + q) * e P Λ (u.append c) := by
                rw [juxtapose_tmul, Placement.hom_x _ _ (by omega), Placement.hom_e,
                  show (Placement.right ν₁ ν₂ Λ).offset = KLR.size ν₁ + ℓ from rfl,
                  ← mul_assoc ((Placement.left ν₁ ν₂ Λ).idem P u),
                  ← Placement.x_mul_idem (Placement.left ν₁ ν₂ Λ), mul_assoc, mul_assoc,
                  (unit_mul_e_append P Λ u c).2,
                  ← (Placement.idem_left_mul_idem_right ν₁ ν₂ Λ P u c).1,
                  ← mul_assoc ((Placement.left ν₁ ν₂ Λ).idem P u), Placement.idem_mul_idem,
                  if_pos rfl, (Placement.idem_left_mul_idem_right ν₁ ν₂ Λ P u c).1]
              exact e1 ▸ hmem _ u c hc
            · rw [x_out P Λ hq', zero_mul]
              exact zero_mem _
        · show e P Λ (u.append c) * e P Λ w ∈ _
          by_cases hw : u.append c = w
          · rw [← hw]
            have h := hmem (e P _ u ⊗ₜ e P _ c) u c hc
            rwa [juxtapose_e] at h
          · rw [e_mul_of_ne P Λ hw]
            exact zero_mem _
      | algebraMap r =>
        rw [← Algebra.commutes, ← Algebra.smul_def]
        refine Submodule.smul_mem _ r ?_
        rw [← e_mul_self]
        have h := hmem (e P _ u ⊗ₜ e P _ c) u c hc
        rwa [juxtapose_e] at h
      | add p q _ _ hp hq => rw [mul_add]; exact add_mem (hp u c hc) (hq u c hc)
      | mul p q _ _ hp hq =>
        rw [← mul_assoc]
        exact sidesSpan_mul P Λ hq (hp u c hc)
    · show e P Λ (u.append c) * tau P Λ _ j ∈ _
      rw [show e P Λ (u.append c) = e P Λ (((u.append c).swap j).swap j) by rw [Triple.swap_swap],
        ← tau_mul_e]
      rcases lt_or_ge (j + 1) (KLR.size ν₁ + ℓ) with hj' | hj'
      · have hsw : (u.append c).swap j = (u.swap j).append c := by
          have := (Placement.left ν₁ ν₂ Λ).place_swap c u (a := j) hj'
          simpa [Placement.left] using this
        have e1 : juxtapose P Λ ν₁ ν₂ (tau P _ ν₁ j ⊗ₜ e P _ c) *
            e P Λ ((u.swap j).append c) = tau P Λ _ j * e P Λ ((u.swap j).append c) := by
          rw [juxtapose_tmul, Placement.hom_tau _ _ hj', Placement.hom_e,
            show (Placement.left ν₁ ν₂ Λ).offset = 0 from rfl, Nat.zero_add, mul_assoc,
            ← (Placement.idem_left_mul_idem_right ν₁ ν₂ Λ P (u.swap j) c).2, ← mul_assoc _ _
              ((Placement.left ν₁ ν₂ Λ).idem P (u.swap j)), Placement.idem_mul_idem, if_pos rfl,
            (Placement.idem_left_mul_idem_right ν₁ ν₂ Λ P (u.swap j) c).2, mul_assoc,
            (unit_mul_e_append P Λ (u.swap j) c).1]
        rw [hsw, ← e1]
        exact hmem _ _ c hc
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show KLR.size ν₁ + ℓ ≤ j by omega)
        have hj0 : 1 ≤ j := by omega
        have hj'' : j + 1 < KLR.size ν₂ + 1 := by omega
        have hsw : (u.append c).swap (KLR.size ν₁ + ℓ + j) = u.append (c.swap j) := by
          have := (Placement.right ν₁ ν₂ Λ).place_swap u c (a := j) hj''
          simpa [Placement.right] using this
        have hc' : IsLastBlock ν₂ (c.swap j) := by
          rw [IsLastBlock, List.head?_eq_getElem?, getElem?_swap c hj'',
            Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), ← List.head?_eq_getElem?]
          exact hc
        have e1 : juxtapose P Λ ν₁ ν₂ (e P _ u ⊗ₜ tau P _ ν₂ j) *
            e P Λ (u.append (c.swap j)) =
              tau P Λ _ (KLR.size ν₁ + ℓ + j) * e P Λ (u.append (c.swap j)) := by
          rw [juxtapose_tmul, (commute_left_right P Λ ν₁ ν₂ _ _).eq, Placement.hom_tau _ _ hj'',
            Placement.hom_e, show (Placement.right ν₁ ν₂ Λ).offset = KLR.size ν₁ + ℓ from rfl,
            mul_assoc, ← (Placement.idem_left_mul_idem_right ν₁ ν₂ Λ P u (c.swap j)).1,
            ← mul_assoc ((Placement.left ν₁ ν₂ Λ).idem P u), Placement.idem_mul_idem, if_pos rfl,
            (Placement.idem_left_mul_idem_right ν₁ ν₂ Λ P u (c.swap j)).1, mul_assoc,
            (unit_mul_e_append P Λ u (c.swap j)).2]
        rw [hsw, ← e1]
        exact hmem _ u _ hc'
  | algebraMap r =>
    intro u c hc
    rw [← Algebra.commutes, ← Algebra.smul_def]
    refine Submodule.smul_mem _ r ?_
    rw [← e_mul_self]
    have h := hmem (e P _ u ⊗ₜ e P _ c) u c hc
    rwa [juxtapose_e] at h
  | add p q _ _ hp hq => intro u c hc; rw [mul_add]; exact add_mem (hp u c hc) (hq u c hc)
  | mul p q _ _ hp hq =>
    intro u c hc
    rw [← mul_assoc]
    exact sidesSpan_mul P Λ hq (hp u c hc)

/-- Between two rows, what keeps to the two sides is a juxtaposition of diagrams between the
sides. -/
theorem e_mul_blocks_mul_e_mem {b : StendhalAlgebra P Λ (ν₁ + ν₂)}
    (hb : b ∈ (stendhalCutSetting P Λ (ν₁ + ν₂)).blocks (KLR.size (ν₁ + ν₂) + (ℓ + 1))
      (KLR.size ν₁ + ℓ)) (u : Triple ν₁ ℓ) (c : Triple ν₂ 1) (hc : IsLastBlock ν₂ c) :
    (∀ (u' : Triple ν₁ ℓ) (c' : Triple ν₂ 1),
      e P Λ (u.append c) * b * e P Λ (u'.append c') ∈ Submodule.span k
        {y | ∃ a a', y = juxtapose P Λ ν₁ ν₂
          ((e P _ u * a * e P _ u') ⊗ₜ (e P _ c * a' * e P _ c'))}) ∧
      ∀ t, (∀ (u' : Triple ν₁ ℓ) (c' : Triple ν₂ 1), IsLastBlock ν₂ c' → u'.append c' ≠ t) →
        e P Λ (u.append c) * b * e P Λ t = 0 := by
  have h := e_append_mul_blocks_mem P Λ hb u c hc
  refine ⟨fun u' c' => ?_, fun t ht => ?_⟩
  · rw [show e P Λ (u.append c) * b * e P Λ (u'.append c') =
      e P Λ (u.append c) * (e P Λ (u.append c) * b) * e P Λ (u'.append c') by
        rw [← mul_assoc, e_mul_self]]
    refine (Submodule.mem_comap (f := (LinearMap.mulRight k (e P Λ (u'.append c'))).comp
      (LinearMap.mulLeft k (e P Λ (u.append c)))) (x := e P Λ (u.append c) * b)).1
        ((Submodule.span_le.2 ?_) h)
    rintro _ ⟨p, u'', c'', -, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
    by_cases he : u''.append c'' = u'.append c'
    swap
    · rw [mul_assoc, mul_assoc, e_mul_of_ne P Λ he, mul_zero, mul_zero]
      exact zero_mem _
    rw [he, mul_assoc, mul_assoc, e_mul_self, ← juxtapose_e, ← juxtapose_e, ← map_mul, ← map_mul]
    induction p using TensorProduct.induction_on with
    | zero => simp
    | tmul a a' =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, ← mul_assoc,
        ← mul_assoc]
      exact Submodule.subset_span ⟨a, a', rfl⟩
    | add p q hp hq => rw [add_mul, mul_add, map_add]; exact add_mem hp hq
  · refine (Submodule.span_le.2 ?_ :
      sidesSpan P Λ ν₁ ν₂ ≤ LinearMap.ker (LinearMap.mulRight k (e P Λ t))) h
    rintro _ ⟨p, u'', c'', hc'', rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.mulRight_apply]
    rw [mul_assoc, e_mul_of_ne P Λ (ht u'' c'' hc''), mul_zero]

end sides

end FloerLinks.Webster

end
