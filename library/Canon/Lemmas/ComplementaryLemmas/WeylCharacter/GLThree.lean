import Canon.Lemmas.ComplementaryLemmas.WeylCharacter.Faithful
import Canon.Lemmas.RootSystem.GL3Weyl
import Canon.RepresentationTheory.Hecke.QAnalog

/-!
# The Weyl group of `GL₃`

The six elements of the Weyl group of `GL₃`, their dot action and their inversions, and the Weyl
alternants of `GL₃`.
-/

open AddMonoidAlgebra (single)
open LaurentPolynomial RootPairing RootPairingExamples

noncomputable section

namespace ComplementaryLemmas.GLThree

/-- The permutations of the roots of `GL₃` by the six elements of its Weyl group. -/
def perm : Fin 6 → Equiv.Perm (Fin 6) :=
  ![1, gl3Perm 0, gl3Perm 1, gl3Perm 0 * gl3Perm 1, gl3Perm 1 * gl3Perm 0,
    gl3Perm 0 * gl3Perm 1 * gl3Perm 0]

/-- The six elements of the Weyl group of `GL₃`. -/
def element : Fin 6 → gl3.weylGroup :=
  ![1, weylGroup.ofIdx gl3 0, weylGroup.ofIdx gl3 1, weylGroup.ofIdx gl3 0 * weylGroup.ofIdx gl3 1,
    weylGroup.ofIdx gl3 1 * weylGroup.ofIdx gl3 0,
    weylGroup.ofIdx gl3 0 * weylGroup.ofIdx gl3 1 * weylGroup.ofIdx gl3 0]

theorem toPerm_ofIdx (k : Fin 6) : gl3.weylGroupToPerm (weylGroup.ofIdx gl3 k) = gl3Perm k :=
  Equiv.ext (gl3_weylGroupToPerm_ofIdx k)

theorem toPerm_element (k : Fin 6) : gl3.weylGroupToPerm (element k) = perm k := by
  have h₂ (i j : Fin 6) : gl3.weylGroupToPerm (weylGroup.ofIdx gl3 i * weylGroup.ofIdx gl3 j) =
      gl3Perm i * gl3Perm j := by rw [map_mul, toPerm_ofIdx, toPerm_ofIdx]
  fin_cases k
  · exact map_one _
  · exact toPerm_ofIdx 0
  · exact toPerm_ofIdx 1
  · exact h₂ 0 1
  · exact h₂ 1 0
  · exact (map_mul _ _ _).trans (by rw [h₂, toPerm_ofIdx]; rfl)

theorem perm_injective : Function.Injective perm := by decide

theorem exists_perm_mul (j k : Fin 6) : ∃ l, perm j * perm k = perm l := by
  revert j k
  decide

theorem exists_perm_reflection (k : Fin 6) : ∃ l, gl3Perm k = perm l := by
  revert k
  decide

/-- The Weyl group of `GL₃` has exactly the six elements. -/
theorem element_bijective : Function.Bijective element := by
  refine ⟨fun j k h => perm_injective ?_, fun w => ?_⟩
  · rw [← toPerm_element, ← toPerm_element, h]
  · suffices h : ∃ k, gl3.weylGroupToPerm w = perm k by
      obtain ⟨k, hk⟩ := h
      exact ⟨k, weylGroupToPerm_injective ((toPerm_element k).trans hk.symm)⟩
    obtain ⟨g, hg⟩ := w
    induction hg using weylGroup.induction with
    | mem i =>
      obtain ⟨l, hl⟩ := exists_perm_reflection i
      exact ⟨l, (toPerm_ofIdx i).trans hl⟩
    | one => exact ⟨0, map_one _⟩
    | mul g h hg hh h₁ h₂ =>
      obtain ⟨j, hj⟩ := h₁
      obtain ⟨k, hk⟩ := h₂
      obtain ⟨l, hl⟩ := exists_perm_mul j k
      exact ⟨l, (map_mul gl3.weylGroupToPerm ⟨g, hg⟩ ⟨h, hh⟩).trans (by rw [hj, hk, hl])⟩

/-- A sum over the Weyl group of `GL₃`. -/
theorem finsum_eq {A : Type*} [AddCommMonoid A] (f : gl3.weylGroup → A) :
    ∑ᶠ w, f w = ∑ k, f (element k) := by
  rw [← finsum_eq_of_bijective element element_bijective fun _ => rfl, finsum_eq_sum_of_fintype]

/-- The positive roots of `GL₃`. -/
abbrev positive : Finset (Fin 6) := {0, 1, 2}

/-- The numbers of inversions of the six elements. -/
theorem ncard_inversionSet (k : Fin 6) :
    (gl3Base.inversionSet (element k)).ncard = ![0, 1, 1, 2, 2, 3] k := by
  have h : gl3Base.inversionSet (element k) =
      (Finset.univ.filter fun i => i ∈ positive ∧ (perm k).symm i ∉ positive : Finset (Fin 6)) := by
    ext i
    simp only [Base.inversionSet, map_inv, toPerm_element, Set.mem_ofPred_eq, gl3_isPos_iff,
      Finset.coe_filter, Finset.mem_univ, true_and]
    rfl
  rw [h, Set.ncard_coe_finset]
  clear h
  revert k
  decide

/-- The sum of the positive roots that an element makes negative. -/
theorem sum_root (k : Fin 6) [DecidablePred fun i => gl3Base.IsPos i ∧
      ¬ gl3Base.IsPos ((element k : gl3.Aut) • i)] :
    ∑ i ∈ Finset.univ.filter (fun i => gl3Base.IsPos i ∧
      ¬ gl3Base.IsPos ((element k : gl3.Aut) • i)), gl3.root i =
        ![0, (1, -1, 0), (0, 1, -1), (1, 1, -2), (2, -1, -1), (2, 0, -2)] k := by
  have h : Finset.univ.filter (fun i => gl3Base.IsPos i ∧
      ¬ gl3Base.IsPos ((element k : gl3.Aut) • i)) =
        Finset.univ.filter fun i => i ∈ positive ∧ perm k i ∉ positive := by
    ext i
    have hk : (element k : gl3.Aut) • i = perm k i := Equiv.congr_fun (toPerm_element k) i
    simp only [hk, gl3_isPos_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  have key : ∀ k : Fin 6, ∑ i ∈ Finset.univ.filter (fun i => i ∈ positive ∧ perm k i ∉ positive),
      gl3Root i = ![0, (1, -1, 0), (0, 1, -1), (1, 1, -2), (2, -1, -1), (2, 0, -2)] k := by decide
  exact (Finset.sum_congr h fun _ _ => rfl).trans (key k)

/-- The dot action of the six elements on the weights of `GL₃`. -/
theorem weylDot_element (k : Fin 6) (a b c : ℤ) : gl3Base.weylDot (element k) (a, b, c) =
    ![(a, b, c), (b - 1, a + 1, c), (a, c - 1, b + 1), (c - 2, a + 1, b + 1),
      (b - 1, c - 1, a + 2), (c - 2, b, a + 2)] k := by
  rw [Base.weylDot, sum_root]
  have h₀ (x : ℤ × ℤ × ℤ) : gl3.reflection 0 x = (x.2.1, x.1, x.2.2) := by
    rw [gl3_reflection_apply]
    ext <;> simp [gl3Root]
  have h₁ (x : ℤ × ℤ × ℤ) : gl3.reflection 1 x = (x.1, x.2.2, x.2.1) := by
    rw [gl3_reflection_apply]
    ext <;> simp [gl3Root]
  fin_cases k
  · change (a, b, c) + 0 = (a, b, c)
    exact add_zero _
  · change gl3.reflection 0 ((a, b, c) + (1, -1, 0)) = (b - 1, a + 1, c)
    rw [h₀]
    ext <;> simp [sub_eq_add_neg]
  · change gl3.reflection 1 ((a, b, c) + (0, 1, -1)) = (a, c - 1, b + 1)
    rw [h₁]
    ext <;> simp [sub_eq_add_neg]
  · change gl3.reflection 0 (gl3.reflection 1 ((a, b, c) + (1, 1, -2))) = (c - 2, a + 1, b + 1)
    rw [h₁, h₀]
    ext <;> simp [sub_eq_add_neg]
  · change gl3.reflection 1 (gl3.reflection 0 ((a, b, c) + (2, -1, -1))) = (b - 1, c - 1, a + 2)
    rw [h₀, h₁]
    ext <;> simp [sub_eq_add_neg]
  · change gl3.reflection 0 (gl3.reflection 1 (gl3.reflection 0 ((a, b, c) + (2, 0, -2)))) =
      (c - 2, b, a + 2)
    rw [h₀, h₁, h₀]
    ext <;> simp [sub_eq_add_neg]

/-- The Weyl alternants of `GL₃`. -/
theorem weylAlternant_eq (a b c : ℤ) : gl3Base.weylAlternant (a, b, c) =
    single (a, b, c) 1 - single (b - 1, a + 1, c) 1 - single (a, c - 1, b + 1) 1 +
      single (c - 2, a + 1, b + 1) 1 + single (b - 1, c - 1, a + 2) 1 -
        single (c - 2, b, a + 2) 1 := by
  rw [Base.weylAlternant, finsum_eq]
  simp only [ncard_inversionSet, weylDot_element, Fin.sum_univ_six]
  have h (x : ℤ × ℤ × ℤ) : single x (-1 : ℤ[T;T⁻¹]) = -single x 1 :=
    AddMonoidAlgebra.single_neg ..
  change single _ ((-1) ^ 0) + single _ ((-1) ^ 1) + single _ ((-1) ^ 1) +
    single _ ((-1) ^ 2) + single _ ((-1) ^ 2) + single _ ((-1) ^ 3) = _
  rw [pow_zero, pow_one, neg_one_sq, show (-1 : ℤ[T;T⁻¹]) ^ 3 = -1 by ring, h, h, h]
  simp only [← sub_eq_add_neg]
  rfl

end ComplementaryLemmas.GLThree
