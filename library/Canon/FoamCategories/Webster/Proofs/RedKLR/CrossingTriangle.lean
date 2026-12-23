import Canon.FoamCategories.Webster.Proofs.RedKLR.ClassSlides
import Canon.Other.Proofs.DiagramAlgebra.KLR.Concat
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Homogeneous
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Spanning

/-!
# The triangle of two algebras and the bimodule of one crossing

The triples `(a, y, b)` of a diagram of `T̃^λ`, an element of `B̃_w`, a diagram of `T̃^{w·λ}`
multiply as triangular matrices. In this algebra the sum of the crossings in a position, of both
algebras and of the bare crossings, behaves as a family of crossings over the dots: distant ones
commute and squares and defects of the braid relation are made of dots. So the cycle words of the
last strand span, as they do in the algebras themselves.

## Main definitions

* `FloerLinks.Webster.RedKLR.triEnd`: a triple as multiplication by it.
* `FloerLinks.Webster.RedKLR.triTau`, `FloerLinks.Webster.RedKLR.triDots`: the crossings
  and the algebra of dots.

## Main results

* `FloerLinks.Webster.RedKLR.isCrossingFamily_triTau`: they form a family of crossings.
-/

noncomputable section

namespace FloerLinks.Webster.RedKLR

universe u v

open Canon.Stendhal (Triple redCount dotAlgebra)
open Canon.StendhalAlgebra (e x tau)
open KLR
open FoamCat.Webster (crossingPerm)
open scoped Classical

attribute [-simp] Equiv.swap_inv Equiv.Perm.coe_inv

variable {I : Type u} {k : Type v} [Field k] {C : QuantumGroup.CartanDatum I}
  {Q : I → I → MvPolynomial (Fin 2) k} (hQ : IsParameterPolynomials C Q) {l : ℕ}
  (lam : Fin l → I → ℕ) (i : Fin (l - 1)) {ν : Multiset I} {μ : I →₀ ℕ}
  (hν : Finsupp.toMultiset μ = ν)

/-! ### Joined red strands in a position -/

/-- The red strands `i` and `i + 1` stand in the positions `a` and `a + 1`. -/
def JoinedAt (m a : ℕ) (z : Triple μ l) : Prop :=
  ∃ l₁ l₂, z.1 = l₁ ++ none :: none :: l₂ ∧ l₁.length = a ∧ redCount l₁ = m

variable {m a b : ℕ} {z : Triple μ l}

/-- Exchanging two joined red strands changes nothing. -/
theorem JoinedAt.swap_eq (h : JoinedAt m a z) : z.swap a = z := by
  obtain ⟨l₁, l₂, hz, ha, -⟩ := h
  exact Triple.ext ((Triple.swap_val_append hz ha.symm).trans hz.symm)

/-- An exchange away from joined red strands keeps them. -/
theorem JoinedAt.swap (h : JoinedAt m a z) (hb : b + 1 < a ∨ a + 1 < b) :
    JoinedAt m a (z.swap b) := by
  obtain ⟨l₁, l₂, hz, rfl, hm⟩ := h
  have hval : (z.swap b).1 = Canon.KLR.swapAt z.1 b := rfl
  rcases hb with hb | hb
  · exact ⟨Canon.KLR.swapAt l₁ b, l₂,
      by rw [hval, hz, Canon.KLR.swapAt_append_left _ _ hb],
      (Canon.KLR.swapAt_perm _ _).length_eq,
      (Canon.Stendhal.redCount_perm (Canon.KLR.swapAt_perm _ _)).trans hm⟩
  · obtain ⟨c, rfl⟩ : ∃ c, b = (l₁ ++ [none, none]).length + c :=
      ⟨b - (l₁.length + 2), by simp; omega⟩
    exact ⟨l₁, Canon.KLR.swapAt l₂ c, by
      rw [hval, hz, show l₁ ++ none :: none :: l₂ = (l₁ ++ [none, none]) ++ l₂ by simp,
        Canon.KLR.swapAt_append_right]
      simp, rfl, hm⟩

/-- Joined red strands are kept by an exchange away from them, in both directions. -/
theorem joinedAt_swap_iff (hb : b + 1 < a ∨ a + 1 < b) :
    JoinedAt m a (z.swap b) ↔ JoinedAt m a z :=
  ⟨fun h => by simpa using h.swap hb, fun h => h.swap hb⟩

/-- The sum of the bare crossings in a position. -/
def joinSum (a : ℕ) : LocalWQuotient Q lam (crossingPerm i) ν :=
  ∑ z : Triple μ l, if JoinedAt (i : ℕ) a z then posClass Q lam i hν z else 0

variable {lam i}

/-- One bare crossing out of the sum, cut at the top. -/
theorem posTop_e_joinSum (w : Triple μ l) :
    posTop hQ lam i hν (e _ lam w) (joinSum (Q := Q) lam i hν a) =
      if JoinedAt (i : ℕ) a w then posClass Q lam i hν w else 0 := by
  rw [joinSum, map_sum, Finset.sum_eq_single w]
  · split_ifs <;> simp [posTop_e_posClass]
  · intro z _ hz
    split_ifs <;> simp [posTop_e_posClass, Ne.symm hz]
  · simp

/-- One bare crossing out of the sum, cut at the bottom. -/
theorem posBot_e_joinSum (w : Triple μ l) :
    (posBot hQ lam i hν (e _ _ w)).unop (joinSum (Q := Q) lam i hν a) =
      if JoinedAt (i : ℕ) a w then posClass Q lam i hν w else 0 := by
  rw [joinSum, map_sum, Finset.sum_eq_single w]
  · split_ifs
    · exact (posBot_e_posClass hQ hν w w).trans (if_pos rfl)
    · exact map_zero _
  · intro z _ hz
    split_ifs
    · exact (posBot_e_posClass hQ hν z w).trans (if_neg hz.symm)
    · exact map_zero _
  · exact fun h => absurd (Finset.mem_univ w) h

/-- Elements of `B̃_w` are equal when their parts at all triples at the top are. -/
theorem eq_of_posTop_e {y y' : LocalWQuotient Q lam (crossingPerm i) ν}
    (h : ∀ w : Triple μ l, posTop hQ lam i hν (e _ lam w) y =
      posTop hQ lam i hν (e _ lam w) y') :
    y = y' := by
  have one : ∀ y, ∑ w : Triple μ l, posTop hQ lam i hν (e _ lam w) y = y := fun y => by
    rw [← LinearMap.sum_apply, ← map_sum, Canon.StendhalAlgebra.sum_e, map_one]
    rfl
  rw [← one y, ← one y']
  exact Finset.sum_congr rfl fun w _ => h w

/-- Dots pass the sum of the bare crossings in a position. -/
theorem posBot_x_joinSum :
    (posBot hQ lam i hν (x _ _ μ b)).unop (joinSum (Q := Q) lam i hν a) =
      posTop hQ lam i hν (x _ lam μ b) (joinSum (Q := Q) lam i hν a) := by
  simp only [joinSum, map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs
  · exact posBot_x_posClass hQ hν b z
  · simp only [map_zero]

/-- Joined red strands carry no dots. -/
theorem posTop_x_joinSum (h : b = a ∨ b = a + 1) :
    posTop hQ lam i hν (x _ lam μ b) (joinSum (Q := Q) lam i hν a) = 0 := by
  refine eq_of_posTop_e hQ hν fun w => ?_
  rw [map_zero, ← Module.End.mul_apply, ← map_mul, ← Canon.StendhalAlgebra.x_mul_e, map_mul,
    Module.End.mul_apply, posTop_e_joinSum]
  split_ifs with hj
  · obtain ⟨l₁, l₂, hw, rfl, -⟩ := hj
    conv_lhs => rw [← (posTop_e_posClass hQ hν w w).trans (if_pos rfl)]
    rw [← Module.End.mul_apply, ← map_mul]
    rcases h with rfl | rfl
    · rw [Canon.StendhalAlgebra.x_red _ lam hw rfl, map_zero, LinearMap.zero_apply]
    · rw [Canon.StendhalAlgebra.x_red _ lam (l₁ := l₁ ++ [none]) (l₂ := l₂) (by simp [hw])
        (by simp), map_zero, LinearMap.zero_apply]
  · exact map_zero _

/-- The two strands of a bare crossing do not cross above it. -/
theorem posTop_tau_joinSum :
    posTop hQ lam i hν (tau _ lam μ a) (joinSum (Q := Q) lam i hν a) = 0 := by
  refine eq_of_posTop_e hQ hν fun w => ?_
  have hw : e hQ.toOther lam w * tau _ lam μ a = tau _ lam μ a * e _ lam (w.swap a) := by
    rw [Canon.StendhalAlgebra.tau_mul_e, Triple.swap_swap]
  rw [map_zero, ← Module.End.mul_apply, ← map_mul, hw, map_mul, Module.End.mul_apply,
    posTop_e_joinSum]
  split_ifs with hj
  · obtain ⟨l₁, l₂, hw', ha, -⟩ := hj
    conv_lhs => rw [← (posTop_e_posClass hQ hν (w.swap a) (w.swap a)).trans (if_pos rfl)]
    rw [← Module.End.mul_apply, ← map_mul, Canon.StendhalAlgebra.tau_red _ lam hw' ha.symm,
      map_zero, LinearMap.zero_apply]
  · exact map_zero _

/-- The two strands of a bare crossing do not cross below it. -/
theorem posBot_tau_joinSum :
    (posBot hQ lam i hν (tau _ _ μ a)).unop (joinSum (Q := Q) lam i hν a) = 0 := by
  simp only [joinSum, map_sum]
  refine Finset.sum_eq_zero fun z _ => ?_
  split_ifs with hj
  · conv_lhs => rw [← (posBot_e_posClass hQ hν z z).trans (if_pos rfl)]
    obtain ⟨l₁, l₂, hz, ha, -⟩ := hj
    have hsw : z.swap a = z := Triple.ext ((Triple.swap_val_append hz ha.symm).trans hz.symm)
    rw [← Module.End.mul_apply, ← MulOpposite.unop_mul, ← map_mul, ← hsw,
      ← Canon.StendhalAlgebra.tau_mul_e, Canon.StendhalAlgebra.tau_red _ _ hz ha.symm, map_zero,
      MulOpposite.unop_zero, LinearMap.zero_apply]
  · exact map_zero _

/-- Crossings away from the bare crossings in a position pass their sum. -/
theorem posTop_tau_joinSum_of_far (hb : b + 1 < a ∨ a + 1 < b) :
    posTop hQ lam i hν (tau _ lam μ b) (joinSum (Q := Q) lam i hν a) =
      (posBot hQ lam i hν (tau _ _ μ b)).unop (joinSum (Q := Q) lam i hν a) := by
  refine eq_of_posTop_e hQ hν fun w => ?_
  have hw : e hQ.toOther lam w * tau _ lam μ b = tau _ lam μ b * e _ lam (w.swap b) := by
    rw [Canon.StendhalAlgebra.tau_mul_e, Triple.swap_swap]
  rw [posTop_posBot, posTop_e_joinSum, ← Module.End.mul_apply, ← map_mul, hw, map_mul,
    Module.End.mul_apply, posTop_e_joinSum]
  by_cases hj : JoinedAt (i : ℕ) a w
  · rw [if_pos hj, if_pos (hj.swap hb)]
    obtain ⟨l₁, l₂, hz, rfl, hm⟩ := hj.swap hb
    rw [posTop_tau_posClass hQ hν b (w.swap b) hz hm hb, Triple.swap_swap]
  · rw [if_neg hj, if_neg fun e => hj ((joinedAt_swap_iff hb).1 e), map_zero, map_zero]

/-- The form of a triple with a black strand on the right of two joined red strands. -/
def HasBlackRight (m a : ℕ) (z : Triple μ l) : Prop :=
  ∃ l₁ l₂ j, z.1 = l₁ ++ none :: none :: some j :: l₂ ∧ l₁.length = a ∧ redCount l₁ = m

/-- Joined strands with no black strand on their right: the next crossing vanishes there. -/
theorem JoinedAt.right_cases (hj : JoinedAt (i : ℕ) a z) :
    HasBlackRight (i : ℕ) a z ∨
      posTop hQ lam i hν (tau _ lam μ (a + 1)) (posClass Q lam i hν z) = 0 ∧
        (posBot hQ lam i hν (tau _ _ μ (a + 1))).unop (posClass Q lam i hν z) = 0 := by
  obtain ⟨l₁, l₂, hz, ha, hm⟩ := hj
  by_cases hb : HasBlackRight (i : ℕ) a z
  · exact .inl hb
  refine .inr ?_
  suffices h : tau hQ.toOther lam μ (a + 1) * e _ lam z = 0 ∧
      e hQ.toOther (lam ∘ ⇑(crossingPerm i)⁻¹) z * tau _ _ μ (a + 1) = 0 by
    refine ⟨?_, ?_⟩
    · conv_lhs => rw [← (posTop_e_posClass hQ hν z z).trans (if_pos rfl)]
      rw [← Module.End.mul_apply, ← map_mul, h.1, map_zero, LinearMap.zero_apply]
    · conv_lhs => rw [← (posBot_e_posClass hQ hν z z).trans (if_pos rfl)]
      rw [← Module.End.mul_apply, ← MulOpposite.unop_mul, ← map_mul, h.2, map_zero,
        MulOpposite.unop_zero, LinearMap.zero_apply]
  rcases l₂ with - | ⟨(- | j), l₂⟩
  · have hn : Canon.KLR.size μ + l ≤ a + 1 + 1 := by
      rw [← z.length_eq, hz]; simp; omega
    rw [Canon.StendhalAlgebra.tau_out _ _ hn, Canon.StendhalAlgebra.tau_out _ _ hn, zero_mul,
      mul_zero]
    exact ⟨rfl, rfl⟩
  · have hz' : z.1 = (l₁ ++ [none]) ++ none :: none :: l₂ := by simp [hz]
    have ha' : a + 1 = (l₁ ++ [none]).length := by simp; omega
    have hsw : z.swap (a + 1) = z :=
      Triple.ext ((Triple.swap_val_append hz' ha').trans hz'.symm)
    refine ⟨Canon.StendhalAlgebra.tau_red _ _ hz' ha', ?_⟩
    conv_lhs => rw [← hsw]
    rw [← Canon.StendhalAlgebra.tau_mul_e, Canon.StendhalAlgebra.tau_red _ _ hz' ha']
  · exact absurd ⟨l₁, l₂, j, hz, ha, hm⟩ hb

/-- Joined strands with no black strand on their left: the crossing before vanishes there. -/
theorem JoinedAt.left_cases (hj : JoinedAt (i : ℕ) (a + 1) z) :
    HasBlackRight (i : ℕ) a ((z.swap a).swap (a + 1)) ∨
      posTop hQ lam i hν (tau _ lam μ a) (posClass Q lam i hν z) = 0 ∧
        (posBot hQ lam i hν (tau _ _ μ a)).unop (posClass Q lam i hν z) = 0 := by
  obtain ⟨l₁, l₂, hz, ha, hm⟩ := hj
  obtain ⟨l₁, p, rfl⟩ : ∃ l₁' p, l₁ = l₁' ++ [p] := by
    rcases List.eq_nil_or_concat' l₁ with rfl | ⟨l₁', p, rfl⟩
    · simp at ha
    · exact ⟨l₁', p, rfl⟩
  have ha' : l₁.length = a := by simpa using ha
  have hz' : z.1 = l₁ ++ p :: none :: none :: l₂ := by simp [hz]
  rcases p with - | j
  · refine .inr ⟨?_, ?_⟩
    · conv_lhs => rw [← (posTop_e_posClass hQ hν z z).trans (if_pos rfl)]
      rw [← Module.End.mul_apply, ← map_mul, Canon.StendhalAlgebra.tau_red _ _ hz' ha'.symm,
        map_zero, LinearMap.zero_apply]
    · conv_lhs => rw [← (posBot_e_posClass hQ hν z z).trans (if_pos rfl)]
      have hsw : z.swap a = z :=
        Triple.ext ((Triple.swap_val_append hz' ha'.symm).trans hz'.symm)
      rw [← Module.End.mul_apply, ← MulOpposite.unop_mul, ← map_mul, ← hsw,
        ← Canon.StendhalAlgebra.tau_mul_e, Canon.StendhalAlgebra.tau_red _ _ hz' ha'.symm,
        map_zero, MulOpposite.unop_zero, LinearMap.zero_apply]
  · refine .inl ⟨l₁, l₂, j, ?_, ha', by
      simpa [Canon.Stendhal.redCount_append, redCount] using hm⟩
    have h1 : (z.swap a).1 = (l₁ ++ [none]) ++ some j :: none :: l₂ := by
      simpa using Triple.swap_val_append hz' ha'.symm
    simpa using Triple.swap_val_append h1 (show a + 1 = (l₁ ++ [none]).length by simp; omega)

/-- A triple with a black strand on the right of joined red strands, after its slide. -/
theorem HasBlackRight.joined (h : HasBlackRight m a z) :
    JoinedAt m a z ∧ JoinedAt m (a + 1) ((z.swap (a + 1)).swap a) := by
  obtain ⟨l₁, l₂, j, hz, rfl, hm⟩ := h
  refine ⟨⟨l₁, _, hz, rfl, hm⟩, ⟨l₁ ++ [some j], l₂, ?_, by simp, by
    simp [Canon.Stendhal.redCount_append, redCount, hm]⟩⟩
  have h1 : (z.swap (l₁.length + 1)).1 = l₁ ++ none :: some j :: none :: l₂ := by
    have hz' : z.1 = (l₁ ++ [none]) ++ none :: some j :: l₂ := by simp [hz]
    simpa using Triple.swap_val_append hz' (show l₁.length + 1 = (l₁ ++ [none]).length by simp)
  simpa using Triple.swap_val_append h1 rfl

/-- A strand slides over the sums of bare crossings towards the left. -/
theorem joinSum_slide_left :
    posTop hQ lam i hν (tau _ lam μ a * tau _ lam μ (a + 1)) (joinSum (Q := Q) lam i hν a) =
      (posBot hQ lam i hν (tau _ _ μ a * tau _ _ μ (a + 1))).unop
        (joinSum (Q := Q) lam i hν (a + 1)) := by
  refine eq_of_posTop_e hQ hν fun w => ?_
  have he : e hQ.toOther lam w * (tau _ lam μ a * tau _ lam μ (a + 1)) =
      tau _ lam μ a * tau _ lam μ (a + 1) * e _ lam ((w.swap a).swap (a + 1)) := by
    simp only [mul_assoc, Canon.StendhalAlgebra.tau_mul_e, Triple.swap_swap]
    rw [← mul_assoc, ← mul_assoc, Canon.StendhalAlgebra.tau_mul_e, Triple.swap_swap]
  rw [posTop_posBot, posTop_e_joinSum, ← Module.End.mul_apply, ← map_mul, he, map_mul,
    Module.End.mul_apply, posTop_e_joinSum]
  by_cases hP : HasBlackRight (i : ℕ) a ((w.swap a).swap (a + 1))
  · have hJ := hP.joined
    rw [Triple.swap_swap, Triple.swap_swap] at hJ
    rw [if_pos hJ.1, if_pos hJ.2]
    obtain ⟨l₁, l₂, j, hz, rfl, hm⟩ := hP
    simpa using (posClass_slide hQ hν _ _ hz hm rfl).1
  · trans (0 : LocalWQuotient Q lam (crossingPerm i) ν)
    · split_ifs with hj
      · rw [map_mul, Module.End.mul_apply,
          ((hj.right_cases hQ hν).resolve_left hP).1, map_zero]
      · exact map_zero _
    · split_ifs with hj
      · rw [map_mul, MulOpposite.unop_mul, Module.End.mul_apply,
          ((hj.left_cases hQ hν).resolve_left hP).2, map_zero]
      · exact (map_zero _).symm

/-- A strand slides over the sums of bare crossings towards the right. -/
theorem joinSum_slide_right :
    posTop hQ lam i hν (tau _ lam μ (a + 1) * tau _ lam μ a)
        (joinSum (Q := Q) lam i hν (a + 1)) =
      (posBot hQ lam i hν (tau _ _ μ (a + 1) * tau _ _ μ a)).unop
        (joinSum (Q := Q) lam i hν a) := by
  refine eq_of_posTop_e hQ hν fun w => ?_
  have he : e hQ.toOther lam w * (tau _ lam μ (a + 1) * tau _ lam μ a) =
      tau _ lam μ (a + 1) * tau _ lam μ a * e _ lam ((w.swap (a + 1)).swap a) := by
    simp only [mul_assoc, Canon.StendhalAlgebra.tau_mul_e, Triple.swap_swap]
    rw [← mul_assoc, ← mul_assoc, Canon.StendhalAlgebra.tau_mul_e, Triple.swap_swap]
  rw [posTop_posBot, posTop_e_joinSum, ← Module.End.mul_apply, ← map_mul, he, map_mul,
    Module.End.mul_apply, posTop_e_joinSum]
  by_cases hP : HasBlackRight (i : ℕ) a w
  · have hJ := hP.joined
    rw [if_pos hJ.1, if_pos hJ.2]
    obtain ⟨l₁, l₂, j, hz, rfl, hm⟩ := hP
    exact (posClass_slide hQ hν _ _ hz hm rfl).2.1
  · trans (0 : LocalWQuotient Q lam (crossingPerm i) ν)
    · split_ifs with hj
      · rw [map_mul, Module.End.mul_apply, ((hj.left_cases hQ hν).resolve_left fun h => hP
          (by simpa using h)).1, map_zero]
      · exact map_zero _
    · split_ifs with hj
      · rw [map_mul, MulOpposite.unop_mul, Module.End.mul_apply,
          ((hj.right_cases hQ hν).resolve_left hP).2, map_zero]
      · exact (map_zero _).symm

/-- A strand slides from one side of the bare crossings to the other. -/
theorem joinSum_slide_mid :
    posTop hQ lam i hν (tau _ lam μ a)
        ((posBot hQ lam i hν (tau _ _ μ a)).unop (joinSum (Q := Q) lam i hν (a + 1))) =
      posTop hQ lam i hν (tau _ lam μ (a + 1))
        ((posBot hQ lam i hν (tau _ _ μ (a + 1))).unop (joinSum (Q := Q) lam i hν a)) := by
  refine eq_of_posTop_e hQ hν fun w => ?_
  have he : ∀ c, e hQ.toOther lam w * tau _ lam μ c = tau _ lam μ c * e _ lam (w.swap c) :=
    fun c => by rw [Canon.StendhalAlgebra.tau_mul_e, Triple.swap_swap]
  simp only [← Module.End.mul_apply (posTop hQ lam i hν (e _ lam w)), ← map_mul, he]
  simp only [map_mul, Module.End.mul_apply]
  rw [posTop_posBot _ _ (e _ lam _), posTop_posBot _ _ (e _ lam _), posTop_e_joinSum,
    posTop_e_joinSum]
  by_cases hP : HasBlackRight (i : ℕ) a (w.swap (a + 1))
  · have hJ := hP.joined
    rw [Triple.swap_swap] at hJ
    rw [if_pos hJ.1, if_pos hJ.2]
    obtain ⟨l₁, l₂, j, hz, rfl, hm⟩ := hP
    simpa using (posClass_slide hQ hν _ _ hz hm rfl).2.2
  · trans (0 : LocalWQuotient Q lam (crossingPerm i) ν)
    · split_ifs with hj
      · rw [((hj.left_cases hQ hν).resolve_left fun h => hP (by simpa using h)).2, map_zero]
      · simp only [map_zero]
    · split_ifs with hj
      · rw [((hj.right_cases hQ hν).resolve_left hP).2, map_zero]
      · simp only [map_zero]

/-! ### The triangle -/

variable (lam i)

/-- A triple of the two algebras and the bimodule, as multiplication of triangular matrices by
it. -/
def triEnd : (Canon.StendhalAlgebra hQ.toOther lam μ × LocalWQuotient Q lam (crossingPerm i) ν ×
    Canon.StendhalAlgebra hQ.toOther (lam ∘ ⇑(crossingPerm i)⁻¹) μ) →ₗ[k]
    Module.End k (Canon.StendhalAlgebra hQ.toOther lam μ ×
      LocalWQuotient Q lam (crossingPerm i) ν ×
      Canon.StendhalAlgebra hQ.toOther (lam ∘ ⇑(crossingPerm i)⁻¹) μ) :=
  LinearMap.mk₂ k (fun p q => (p.1 * q.1,
      posTop hQ lam i hν p.1 q.2.1 + (posBot hQ lam i hν q.2.2).unop p.2.1, p.2.2 * q.2.2))
    (fun p p' q => by
      refine Prod.ext (add_mul _ _ _) (Prod.ext ?_ (add_mul _ _ _))
      show posTop hQ lam i hν (p.1 + p'.1) q.2.1 + _ = _
      rw [map_add, LinearMap.add_apply]
      exact (congrArg (_ + ·) (map_add _ _ _)).trans (add_add_add_comm _ _ _ _))
    (fun c p q => by
      refine Prod.ext (smul_mul_assoc _ _ _) (Prod.ext ?_ (smul_mul_assoc _ _ _))
      show posTop hQ lam i hν (c • p.1) q.2.1 + _ = _
      rw [map_smul, LinearMap.smul_apply]
      exact (congrArg (_ + ·) (map_smul _ _ _)).trans (smul_add _ _ _).symm)
    (fun p q q' => by
      refine Prod.ext (mul_add _ _ _) (Prod.ext ?_ (mul_add _ _ _))
      show posTop hQ lam i hν p.1 (q.2.1 + q'.2.1) +
        (posBot hQ lam i hν (q.2.2 + q'.2.2)).unop p.2.1 = _
      rw [map_add, map_add, MulOpposite.unop_add, LinearMap.add_apply]
      exact add_add_add_comm _ _ _ _)
    (fun c p q => by
      refine Prod.ext (mul_smul_comm _ _ _) (Prod.ext ?_ (mul_smul_comm _ _ _))
      show posTop hQ lam i hν p.1 (c • q.2.1) +
        (posBot hQ lam i hν (c • q.2.2)).unop p.2.1 = _
      rw [map_smul, map_smul, MulOpposite.unop_smul, LinearMap.smul_apply]
      exact (smul_add _ _ _).symm)

variable {lam i}

/-- The product of two triples. -/
theorem triEnd_apply
    (p q : Canon.StendhalAlgebra hQ.toOther lam μ × LocalWQuotient Q lam (crossingPerm i) ν ×
      Canon.StendhalAlgebra hQ.toOther (lam ∘ ⇑(crossingPerm i)⁻¹) μ) :
    triEnd hQ lam i hν p q = (p.1 * q.1,
      posTop hQ lam i hν p.1 q.2.1 + (posBot hQ lam i hν q.2.2).unop p.2.1, p.2.2 * q.2.2) :=
  rfl

/-- Multiplication by a product is the composite. -/
theorem triEnd_mul
    (p q : Canon.StendhalAlgebra hQ.toOther lam μ × LocalWQuotient Q lam (crossingPerm i) ν ×
      Canon.StendhalAlgebra hQ.toOther (lam ∘ ⇑(crossingPerm i)⁻¹) μ) :
    triEnd hQ lam i hν p * triEnd hQ lam i hν q =
      triEnd hQ lam i hν (triEnd hQ lam i hν p q) := by
  refine LinearMap.ext fun r => ?_
  simp only [Module.End.mul_apply, triEnd_apply, mul_assoc, map_add, map_mul,
    MulOpposite.unop_mul, posTop_posBot, add_assoc]

/-- The unit. -/
theorem triEnd_one : triEnd hQ lam i hν (1, 0, 1) = 1 :=
  LinearMap.ext fun r => by simp [triEnd_apply]

/-- A triple is its product with the unit. -/
theorem triEnd_apply_one
    (p : Canon.StendhalAlgebra hQ.toOther lam μ × LocalWQuotient Q lam (crossingPerm i) ν ×
      Canon.StendhalAlgebra hQ.toOther (lam ∘ ⇑(crossingPerm i)⁻¹) μ) :
    triEnd hQ lam i hν p (1, 0, 1) = p := by
  simp [triEnd_apply]

variable (lam i μ)

/-- A dot in a position, in both algebras. -/
def triX (a : ℕ) : Module.End k (Canon.StendhalAlgebra hQ.toOther lam μ ×
    LocalWQuotient Q lam (crossingPerm i) ν ×
    Canon.StendhalAlgebra hQ.toOther (lam ∘ ⇑(crossingPerm i)⁻¹) μ) :=
  triEnd hQ lam i hν (x _ lam μ a, 0, x _ _ μ a)

/-- The crossing in a position, in both algebras and as a bare crossing. -/
def triTau (a : ℕ) : Module.End k (Canon.StendhalAlgebra hQ.toOther lam μ ×
    LocalWQuotient Q lam (crossingPerm i) ν ×
    Canon.StendhalAlgebra hQ.toOther (lam ∘ ⇑(crossingPerm i)⁻¹) μ) :=
  triEnd hQ lam i hν (tau _ lam μ a, joinSum (Q := Q) lam i hν a, tau _ _ μ a)

/-- The idempotent of a triple at the top. -/
def triTop (w : Triple μ l) : Module.End k (Canon.StendhalAlgebra hQ.toOther lam μ ×
    LocalWQuotient Q lam (crossingPerm i) ν ×
    Canon.StendhalAlgebra hQ.toOther (lam ∘ ⇑(crossingPerm i)⁻¹) μ) :=
  triEnd hQ lam i hν (e _ lam w, 0, 0)

/-- The idempotent of a triple at the bottom. -/
def triBot (w : Triple μ l) : Module.End k (Canon.StendhalAlgebra hQ.toOther lam μ ×
    LocalWQuotient Q lam (crossingPerm i) ν ×
    Canon.StendhalAlgebra hQ.toOther (lam ∘ ⇑(crossingPerm i)⁻¹) μ) :=
  triEnd hQ lam i hν (0, 0, e _ _ w)

/-- The algebra of the dots and idempotents of both sides. -/
def triDots : Subalgebra k (Module.End k (Canon.StendhalAlgebra hQ.toOther lam μ ×
    LocalWQuotient Q lam (crossingPerm i) ν ×
    Canon.StendhalAlgebra hQ.toOther (lam ∘ ⇑(crossingPerm i)⁻¹) μ)) :=
  Algebra.adjoin k (Set.range (triX hQ lam i μ hν) ∪
    (Set.range (triTop hQ lam i μ hν) ∪ Set.range (triBot hQ lam i μ hν)))

variable {lam i μ}

/-- The algebra of dots of the labels lies in that of both sides. -/
theorem triEnd_top_mem {r : Canon.StendhalAlgebra hQ.toOther lam μ}
    (hr : r ∈ dotAlgebra hQ.toOther lam μ) :
    triEnd hQ lam i hν (r, 0, 0) ∈ triDots hQ lam i μ hν := by
  have he : ∀ w, triTop hQ lam i μ hν w ∈ triDots hQ lam i μ hν := fun w =>
    Algebra.subset_adjoin (.inr (.inl ⟨w, rfl⟩))
  induction hr using Algebra.adjoin_induction with
  | mem r hr =>
    rcases hr with ⟨a, rfl⟩ | ⟨w, rfl⟩
    · have hsum : triEnd hQ lam i hν (x _ lam μ a, 0, 0) =
          ∑ w, triX hQ lam i μ hν a * triTop hQ lam i μ hν w := by
        simp only [triX, triTop, triEnd_mul, triEnd_apply, mul_zero, map_zero,
          MulOpposite.unop_zero, add_zero]
        rw [← map_sum]
        refine congrArg (triEnd hQ lam i hν) ?_
        simp [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, ← Finset.mul_sum,
          Canon.StendhalAlgebra.sum_e]
      rw [hsum]
      exact sum_mem fun w _ => mul_mem (Algebra.subset_adjoin (.inl ⟨a, rfl⟩)) (he w)
    · exact he w
  | algebraMap c =>
    have hsum : triEnd hQ lam i hν (algebraMap k _ c, 0, 0) =
        c • ∑ w, triTop hQ lam i μ hν w := by
      simp only [triTop]
      rw [← map_sum, ← map_smul]
      refine congrArg (triEnd hQ lam i hν) ?_
      simp [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, Canon.StendhalAlgebra.sum_e,
        Algebra.algebraMap_eq_smul_one]
    rw [hsum]
    exact Subalgebra.smul_mem _ (sum_mem fun w _ => he w) c
  | add p q _ _ hp hq => simpa [← map_add] using add_mem hp hq
  | mul p q _ _ hp hq => simpa [triEnd_mul, triEnd_apply] using mul_mem hp hq

/-- The algebra of dots of the exchanged labels lies in that of both sides. -/
theorem triEnd_bot_mem {r : Canon.StendhalAlgebra hQ.toOther (lam ∘ ⇑(crossingPerm i)⁻¹) μ}
    (hr : r ∈ dotAlgebra hQ.toOther (lam ∘ ⇑(crossingPerm i)⁻¹) μ) :
    triEnd hQ lam i hν (0, 0, r) ∈ triDots hQ lam i μ hν := by
  have he : ∀ w, triBot hQ lam i μ hν w ∈ triDots hQ lam i μ hν := fun w =>
    Algebra.subset_adjoin (.inr (.inr ⟨w, rfl⟩))
  induction hr using Algebra.adjoin_induction with
  | mem r hr =>
    rcases hr with ⟨a, rfl⟩ | ⟨w, rfl⟩
    · have hsum : triEnd hQ lam i hν (0, 0, x _ _ μ a) =
          ∑ w, triX hQ lam i μ hν a * triBot hQ lam i μ hν w := by
        simp only [triX, triBot, triEnd_mul, triEnd_apply, mul_zero, map_zero, add_zero]
        rw [← map_sum]
        refine congrArg (triEnd hQ lam i hν) ?_
        simp [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, ← Finset.mul_sum,
          Canon.StendhalAlgebra.sum_e]
      rw [hsum]
      exact sum_mem fun w _ => mul_mem (Algebra.subset_adjoin (.inl ⟨a, rfl⟩)) (he w)
    · exact he w
  | algebraMap c =>
    have hsum : triEnd hQ lam i hν (0, 0, algebraMap k _ c) =
        c • ∑ w, triBot hQ lam i μ hν w := by
      simp only [triBot]
      rw [← map_sum, ← map_smul]
      refine congrArg (triEnd hQ lam i hν) ?_
      simp [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, Canon.StendhalAlgebra.sum_e,
        Algebra.algebraMap_eq_smul_one]
    rw [hsum]
    exact Subalgebra.smul_mem _ (sum_mem fun w _ => he w) c
  | add p q _ _ hp hq => simpa [← map_add] using add_mem hp hq
  | mul p q _ _ hp hq => simpa [triEnd_mul, triEnd_apply] using mul_mem hp hq

/-- A diagonal pair of dots. -/
theorem triEnd_diag_mem {r : Canon.StendhalAlgebra hQ.toOther lam μ}
    {r' : Canon.StendhalAlgebra hQ.toOther (lam ∘ ⇑(crossingPerm i)⁻¹) μ}
    (hr : r ∈ dotAlgebra hQ.toOther lam μ)
    (hr' : r' ∈ dotAlgebra hQ.toOther (lam ∘ ⇑(crossingPerm i)⁻¹) μ) :
    triEnd hQ lam i hν (r, 0, r') ∈ triDots hQ lam i μ hν := by
  simpa [← map_add] using add_mem (triEnd_top_mem hQ hν (i := i) hr) (triEnd_bot_mem hQ hν hr')

/-- The crossings are crossings over the dots of both sides. -/
theorem isCrossingFamily_triTau :
    Canon.IsCrossingFamily (triDots hQ lam i μ hν) (triTau hQ lam i μ hν) where
  comm a b hab := by
    simp only [triTau, triEnd_mul, triEnd_apply, Canon.StendhalAlgebra.tau_mul_tau _ _ hab]
    rw [posTop_tau_joinSum_of_far hQ hν (a := b) (b := a) (.inl hab),
      posTop_tau_joinSum_of_far hQ hν (a := a) (b := b) (.inr hab), add_comm]
  sq a := by
    simp only [triTau, triEnd_mul, triEnd_apply, posTop_tau_joinSum, posBot_tau_joinSum, add_zero]
    exact triEnd_diag_mem hQ hν (Canon.Stendhal.tau_sq_mem a) (Canon.Stendhal.tau_sq_mem a)
  braid a := by
    simp only [triTau, triEnd_mul, triEnd_apply, map_add, ← map_sub, Prod.mk_sub_mk]
    rw [joinSum_slide_left, joinSum_slide_right]
    simp only [map_mul, MulOpposite.unop_mul, Module.End.mul_apply, ← posTop_posBot]
    rw [joinSum_slide_mid]
    convert triEnd_diag_mem hQ hν (i := i) (Canon.Stendhal.braid_mem (P := hQ.toOther) (lam := lam)
      (ν := μ) a) (Canon.Stendhal.braid_mem a) using 3
    abel
  pass a p hp := by
    induction hp using Algebra.adjoin_induction with
    | mem p hp =>
      rcases hp with ⟨b, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩
      · have hoff : (triEnd hQ lam i hν
            (tau _ lam μ a, joinSum (Q := Q) lam i hν a, tau _ _ μ a)
            (x _ lam μ b, 0, x _ _ μ b)).2.1 =
            posTop hQ lam i hν (x _ lam μ b) (joinSum (Q := Q) lam i hν a) := by
          simp [triEnd_apply, posBot_x_joinSum]
        by_cases hb : b = a ∨ b = a + 1
        · rw [posTop_x_joinSum hQ hν hb, triEnd_apply] at hoff
          rcases hb with rfl | rfl
          · refine ⟨triX hQ lam i μ hν (b + 1), Algebra.subset_adjoin (.inl ⟨b + 1, rfl⟩),
              triEnd hQ lam i hν
                (tau _ lam μ b * x _ lam μ b - x _ lam μ (b + 1) * tau _ lam μ b, 0,
                  tau _ _ μ b * x _ _ μ b - x _ _ μ (b + 1) * tau _ _ μ b),
              triEnd_diag_mem hQ hν (Canon.Stendhal.tau_mul_x_sub_mem b).1
                (Canon.Stendhal.tau_mul_x_sub_mem b).1, ?_⟩
            simp only [triTau, triX, triEnd_mul, triEnd_apply] at hoff ⊢
            rw [← map_add, hoff, posTop_x_joinSum hQ hν (.inr rfl)]
            simp
          · refine ⟨triX hQ lam i μ hν a, Algebra.subset_adjoin (.inl ⟨a, rfl⟩),
              triEnd hQ lam i hν
                (-(x _ lam μ a * tau _ lam μ a - tau _ lam μ a * x _ lam μ (a + 1)), 0,
                  -(x _ _ μ a * tau _ _ μ a - tau _ _ μ a * x _ _ μ (a + 1))),
              triEnd_diag_mem hQ hν (neg_mem (Canon.Stendhal.tau_mul_x_sub_mem a).2)
                (neg_mem (Canon.Stendhal.tau_mul_x_sub_mem a).2), ?_⟩
            simp only [triTau, triX, triEnd_mul, triEnd_apply] at hoff ⊢
            rw [← map_add, hoff, posTop_x_joinSum hQ hν (.inl rfl)]
            simp
        · simp only [not_or] at hb
          refine ⟨triX hQ lam i μ hν b, Algebra.subset_adjoin (.inl ⟨b, rfl⟩), 0, zero_mem _,
            ?_⟩
          simp [triTau, triX, triEnd_mul, triEnd_apply, posBot_x_joinSum,
            Canon.StendhalAlgebra.tau_mul_x _ _ hb.1 hb.2]
      · by_cases hj : JoinedAt (i : ℕ) a w
        · obtain ⟨l₁, l₂, hw, ha, -⟩ := hj
          refine ⟨0, zero_mem _, 0, zero_mem _, ?_⟩
          simp [triTau, triTop, triEnd_mul, triEnd_apply,
            Canon.StendhalAlgebra.tau_red _ lam hw ha.symm, Prod.mk_zero_zero]
        · refine ⟨triTop hQ lam i μ hν (w.swap a),
            Algebra.subset_adjoin (.inr (.inl ⟨_, rfl⟩)), 0, zero_mem _, ?_⟩
          have hj' : ¬ JoinedAt (i : ℕ) a (w.swap a) := fun h => hj (by
            have e := h.swap_eq
            rw [Triple.swap_swap] at e
            rwa [← e] at h)
          simp [triTau, triTop, triEnd_mul, triEnd_apply, posTop_e_joinSum, hj',
            Canon.StendhalAlgebra.tau_mul_e]
      · by_cases hj : JoinedAt (i : ℕ) a w
        · have hsw := hj.swap_eq
          refine ⟨triTop hQ lam i μ hν w,
            Algebra.subset_adjoin (.inr (.inl ⟨_, rfl⟩)), 0, zero_mem _, ?_⟩
          obtain ⟨l₁, l₂, hw, ha, hm⟩ := hj
          have hz : e hQ.toOther lam w * tau _ lam μ a = 0 := by
            conv_lhs => rw [← hsw]
            rw [← Canon.StendhalAlgebra.tau_mul_e, Canon.StendhalAlgebra.tau_red _ _ hw ha.symm]
          simp [triTau, triTop, triBot, triEnd_mul, triEnd_apply, posTop_e_joinSum,
            posBot_e_joinSum, hz, Canon.StendhalAlgebra.tau_red _ _ hw ha.symm,
            show JoinedAt (i : ℕ) a w from ⟨l₁, l₂, hw, ha, hm⟩]
        · refine ⟨triBot hQ lam i μ hν (w.swap a),
            Algebra.subset_adjoin (.inr (.inr ⟨_, rfl⟩)), 0, zero_mem _, ?_⟩
          simp [triTau, triBot, triEnd_mul, triEnd_apply, posBot_e_joinSum, hj,
            Canon.StendhalAlgebra.tau_mul_e]
    | algebraMap r =>
      exact ⟨algebraMap k _ r, Subalgebra.algebraMap_mem _ r, 0, zero_mem _,
        by rw [← Algebra.commutes, add_zero]⟩
    | add p q _ _ hp hq =>
      obtain ⟨p', h1, p'', h2, hp⟩ := hp
      obtain ⟨q', h3, q'', h4, hq⟩ := hq
      exact ⟨p' + q', add_mem h1 h3, p'' + q'', add_mem h2 h4,
        by rw [mul_add, hp, hq, add_mul]; abel⟩
    | mul p q _ hqm hp hq =>
      obtain ⟨p', h1, p'', h2, hp⟩ := hp
      obtain ⟨q', h3, q'', h4, hq⟩ := hq
      exact ⟨p' * q', mul_mem h1 h3, p' * q'' + p'' * q,
        add_mem (mul_mem h1 h4) (mul_mem h2 hqm),
        by rw [← mul_assoc, hp, add_mul, mul_assoc, hq, mul_add, ← mul_assoc, add_assoc]⟩

end FloerLinks.Webster.RedKLR

end
