/-
The conditions of a free stabilisation from the levels of the old diagram.
-/
import Canon.Lemmas.FloerAnalysis.LINK.FreeStabilisationAlgebra
import Canon.Lemmas.FloerAnalysis.MINUS.RelativeEquivalence

/-!
# Free stabilisations and the old Alexander levels

Along a disc of a free stabilisation the multiplicities at the old further points are not
negative, so the Alexander grading of the old diagram minus the exponents of the old variables
does not grow.  The conditions of a free stabilisation need then only be known between generators
of one old multi-grading, and no constant term leads there from `x θ'` to `y θ`, as the new point
lowers the new level.

## Main results

* `FloerAnalysis.Link.exists_isFreeStabilised`.
-/

noncomputable section

namespace FloerAnalysis.Link

open HeegaardFloer MvPolynomial
open FloerAnalysis.MinusLaws (mem_alexanderLevel_iff)

variable {G G' : Type} [Fintype G] {l : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The conditions from the old levels.**  Let the sums of the old Alexander gradings differ by
integers and let every term of `δ'` keep or lower the old gradings minus the old exponents.  If
`θ` gives a copy of the old complex and, between generators of one old multi-grading, the constant
part on `θ'` is the old one and the new variable leads from `x θ'` to `x θ` alone, the stabilised
complex is a free stabilisation for some function `r`. -/
theorem exists_isFreeStabilised {e : G × Bool ≃ G'}
    {δ : (G →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)]
      (G →₀ MvPolynomial (Fin l) (ZMod 2))}
    {δ' : (G' →₀ MvPolynomial (Fin (l + 1)) (ZMod 2)) →ₗ[MvPolynomial (Fin (l + 1)) (ZMod 2)]
      (G' →₀ MvPolynomial (Fin (l + 1)) (ZMod 2))}
    {A : G → ι → ℚ} {M' : G' → ℤ} {A' : G' → ι → ℚ} {comp' : Fin (l + 1) → ι}
    (hint : ∀ x y, ∃ z : ℤ, ∑ j, A x j - ∑ j, A y j = z)
    (hold : ∀ x y b b' m, coeff m (δ' (Finsupp.single (e (x, b)) 1) (e (y, b'))) ≠ 0 →
      ∀ j, A y j - ∑ i ∈ Finset.univ.filter (fun i : Fin l => comp' i.castSucc = j),
        (m i.castSucc : ℚ) ≤ A x j)
    (map_true : ∀ x, δ' (Finsupp.single (e (x, true)) 1) =
      freeInclusion e (δ (Finsupp.single x 1)))
    (constant_false : ∀ x y, A x = A y →
      coeff 0 (δ' (Finsupp.single (e (x, false)) 1) (e (y, false))) =
        coeff 0 (δ (Finsupp.single x 1) y))
    (linear_self : ∀ x, coeff (Finsupp.single (Fin.last l) 1)
      (δ' (Finsupp.single (e (x, false)) 1) (e (x, true))) = 1)
    (linear_ne : ∀ x y, x ≠ y → A x = A y → coeff (Finsupp.single (Fin.last l) 1)
      (δ' (Finsupp.single (e (x, false)) 1) (e (y, true))) = 0)
    (hA : ∀ x, A' (e (x, true)) = A x)
    (hA' : ∀ x j, A' (e (x, false)) j ≤
      A' (e (x, true)) j - if comp' (Fin.last l) = j then 1 else 0)
    (hC : Grid.IsFilteredComplex (fun i => Pi.single (comp' i) (1 : ℚ)) (maslovPiece M')
      (alexanderLevel comp' A') δ') :
    ∃ r : G → ℕ, IsFreeStabilised e r δ δ' := by
  classical
  -- the function `r`: minus the sum of the old gradings, moved to the natural numbers
  choose z hz using hint
  let f : G → ℤ := fun x => if h : Nonempty G then z h.some x else 0
  have hf : ∀ x y : G, ((f x : ℤ) : ℚ) - f y = ∑ j, A y j - ∑ j, A x j := fun x y => by
    have hne : Nonempty G := ⟨x⟩
    simp only [f, dif_pos hne, ← hz]
    ring
  let r : G → ℕ := fun x => (f x + ∑ y, |f y|).toNat
  have hr : ∀ x y : G, ((r x : ℤ) : ℚ) - (r y : ℤ) = ∑ j, A y j - ∑ j, A x j := fun x y => by
    have h0 : ∀ x : G, 0 ≤ f x + ∑ y, |f y| := fun x => by
      have h1 := Finset.single_le_sum (f := fun y => |f y|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ x)
      have h2 := neg_abs_le (f x)
      linarith
    simp only [r, Int.toNat_of_nonneg (h0 _), ← hf x y]
    push_cast
    ring
  -- equal values of `r` on a constant term give equal gradings
  have heq : ∀ x y b b' m, coeff m (δ' (Finsupp.single (e (x, b)) 1) (e (y, b'))) ≠ 0 →
      r x = r y → (∀ i : Fin l, m i.castSucc = 0) → A x = A y := by
    intro x y b b' m hm hxy h0
    have h1 : ∀ j, A y j ≤ A x j := fun j => by simpa [h0] using hold x y b b' m hm j
    have h2 : ∑ j, A y j = ∑ j, A x j := by
      have h3 := hr x y
      rw [hxy, sub_self] at h3
      linarith
    exact funext fun j => (((Finset.sum_eq_sum_iff_of_le fun j _ => h1 j).1 h2) j
      (Finset.mem_univ j)).symm
  have hsingle : ∀ (m : Fin (l + 1) →₀ ℕ) x b (y : G) (b' : Bool),
      coeff m (δ' (Finsupp.single (e (x, b)) 1) (e (y, b'))) ≠ 0 → ∀ j,
      A' (e (y, b')) j - ∑ i ∈ Finset.univ.filter (fun i => comp' i = j), (m i : ℚ) ≤
        A' (e (x, b)) j := fun m x b y b' hm =>
    mem_alexanderLevel_iff.1 (hC.d_mem_level _ _ (single_mem_alexanderLevel (e (x, b))))
      (e (y, b')) m (mem_support_iff.2 hm)
  refine ⟨r, map_true, fun x y b b' m hm => ?_, fun x y hxy => ?_, fun x y hxy => ?_,
    linear_self, fun x y hne hxy => ?_⟩
  · have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hold x y b b' m hm j
    rw [Finset.sum_sub_distrib, Finset.sum_fiberwise] at h1
    have h2 := hr x y
    have h3 : ((r x : ℤ) : ℚ) ≤ ((r y + ∑ i : Fin l, m i.castSucc : ℕ) : ℤ) := by
      push_cast at h2 ⊢
      linarith
    exact_mod_cast h3
  · by_cases h : A x = A y
    · exact constant_false x y h
    · have h1 : coeff 0 (δ' (Finsupp.single (e (x, false)) 1) (e (y, false))) = 0 := by
        by_contra h0
        exact h (heq x y false false 0 h0 hxy fun i => rfl)
      have h2 : coeff 0 (δ (Finsupp.single x 1) y) = 0 := by
        by_contra h0
        refine h (heq x y true true 0 ?_ hxy fun i => rfl)
        rwa [map_true, freeInclusion_apply_true,
          ← Finsupp.mapDomain_zero (f := (Fin.castSucc : Fin l → Fin (l + 1))),
          coeff_rename_mapDomain _ (Fin.castSucc_injective l)]
      rw [h1, h2]
  · by_contra h0
    have h1 := heq x y false true 0 h0 hxy fun i => rfl
    have h2 := hsingle 0 x false y true h0 (comp' (Fin.last l))
    have h3 := hA' x (comp' (Fin.last l))
    simp only [hA, if_pos, h1, Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero,
      Finset.sum_const_zero, sub_zero] at h2 h3
    linarith
  · by_contra h0
    exact h0 (linear_ne x y hne (heq x y false true _ h0 hxy fun i => by
      simp [Fin.castSucc_ne_last]))

end FloerAnalysis.Link
