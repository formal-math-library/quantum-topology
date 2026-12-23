/-
Products of forms on blocks of variables.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.WedgeList

/-!
# Products over two blocks of variables

## Main results

* `BVBFV.exists_sign_wedgeValue_perm`: a permutation of the factors multiplies the product by a
  sign which depends only on the degrees.
* `BVBFV.wedgeValue_fst_snd`: the product of forms pulled back from the factors of a product of
  two vector spaces, on vectors of the first followed by vectors of the second.
-/

noncomputable section

namespace BVBFV

open Manifold

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The degree of a list of forms with given degrees. -/
theorem degreeSum_map_mk {ι : Type*} (l : List ι) (d : ι → ℕ)
    (f : ∀ j, V [⋀^Fin (d j)]→L[ℝ] ℝ) :
    degreeSum (l.map fun j => (⟨d j, f j⟩ : HomForm V)) = (l.map d).sum := by
  induction l with
  | nil => rfl
  | cons j l ih => simp [degreeSum, ih]

/-- The degree does not change under pull-back. -/
theorem degreeSum_map_compContinuousLinearMap {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (l : List (HomForm V)) (L : W →L[ℝ] V) :
    degreeSum (l.map fun a => (⟨a.1, a.2.compContinuousLinearMap L⟩ : HomForm W)) =
      degreeSum l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [degreeSum, ih]

/-- **A permutation of the factors** multiplies the product by a sign which depends only on the
degrees. -/
theorem exists_sign_wedgeValue_perm {ι : Type*} {l l' : List ι} (h : l.Perm l') (d : ι → ℕ) :
    ∃ c : ℝ, c * c = 1 ∧ ∀ (f : ∀ j, V [⋀^Fin (d j)]→L[ℝ] ℝ) (N : ℕ) (w : Fin N → V),
      wedgeValue (l.map fun j => (⟨d j, f j⟩ : HomForm V)) w =
        c * wedgeValue (l'.map fun j => (⟨d j, f j⟩ : HomForm V)) w := by
  induction h with
  | nil => exact ⟨1, one_mul 1, fun f N w => (one_mul _).symm⟩
  | @cons x l l' hp ih =>
    obtain ⟨c, hc, hf⟩ := ih
    exact ⟨c, hc, fun f N w =>
      wedgeValue_cons_congr _ (degreeSum_perm (hp.map _)) (hf f) w⟩
  | swap x y l =>
    exact ⟨(-1) ^ (d y * d x), by rw [← pow_add]; exact Even.neg_one_pow ⟨_, rfl⟩,
      fun f N w => wedgeValue_swap ⟨d y, f y⟩ ⟨d x, f x⟩ _ w⟩
  | trans _ _ ih ih' =>
    obtain ⟨c, hc, hf⟩ := ih
    obtain ⟨c', hc', hf'⟩ := ih'
    exact ⟨c * c', by linear_combination c' * c' * hc + hc',
      fun f N w => by rw [hf, hf', mul_assoc]⟩

/-- A product as first factor opens into the list. -/
theorem wedgeValue_wedgeAt_cons (a b : HomForm V) (l : List (HomForm V)) {N : ℕ}
    (w : Fin N → V) :
    wedgeValue (⟨a.1 + b.1, wedgeAt a.2 b.2⟩ :: l) w = wedgeValue (a :: b :: l) w := by
  by_cases hN : a.1 + b.1 + degreeSum l = N
  · rw [wedgeValue_cons_wedgeForm ⟨a.1 + b.1, wedgeAt a.2 b.2⟩ l rfl hN,
      wedgeValue_cons_wedgeForm a (b :: l) (M := b.1 + degreeSum l) rfl (by omega),
      wedgeForm_eq_wedgeList, show wedgeForm (b.1 + degreeSum l) (b :: l) = wedgeList (b :: l) from
        wedgeForm_eq_wedgeList (b :: l), WedgeAlgebra.wedgeAt_assoc]
    rfl
  · rw [wedgeValue_of_degreeSum_ne (show degreeSum (⟨a.1 + b.1, wedgeAt a.2 b.2⟩ :: l) ≠ N from hN),
      wedgeValue_of_degreeSum_ne (show degreeSum (a :: b :: l) ≠ N by
        simp only [degreeSum]; omega)]

/-- Products pulled back from the two factors of a product, on vectors of the first factor
followed by vectors of the second. -/
theorem wedgeValue_fst_snd {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] (l : List (HomForm V₁)) (l' : List (HomForm V₂))
    {N N' : ℕ} (h : degreeSum l = N) (h' : degreeSum l' = N') (v : Fin N → V₁) (w : Fin N' → V₂) :
    wedgeValue
        (l.map (fun a => (⟨a.1, a.2.compContinuousLinearMap (ContinuousLinearMap.fst ℝ V₁ V₂)⟩ :
            HomForm (V₁ × V₂))) ++
          l'.map fun a => (⟨a.1, a.2.compContinuousLinearMap (ContinuousLinearMap.snd ℝ V₁ V₂)⟩ :
            HomForm (V₁ × V₂)))
      (Fin.append (fun i => (v i, (0 : V₂))) fun j => ((0 : V₁), w j)) =
      wedgeValue l v * wedgeValue l' w := by
  rw [← wedgeForm_apply, ← wedgeForm_apply, ← wedgeForm_apply,
    wedgeForm_append _ _ ((degreeSum_map_compContinuousLinearMap _ _).trans h) ((degreeSum_map_compContinuousLinearMap _ _).trans h'),
    show wedgeForm N (l.map fun a => (⟨a.1, a.2.compContinuousLinearMap
        (ContinuousLinearMap.fst ℝ V₁ V₂)⟩ : HomForm (V₁ × V₂))) =
      (wedgeForm N l).compContinuousLinearMap (ContinuousLinearMap.fst ℝ V₁ V₂) from
        ContinuousAlternatingMap.ext fun u => by
          rw [wedgeForm_apply]
          exact (wedgeValue_map_comp l _ u).trans (wedgeForm_apply l _).symm,
    show wedgeForm N' (l'.map fun a => (⟨a.1, a.2.compContinuousLinearMap
        (ContinuousLinearMap.snd ℝ V₁ V₂)⟩ : HomForm (V₁ × V₂))) =
      (wedgeForm N' l').compContinuousLinearMap (ContinuousLinearMap.snd ℝ V₁ V₂) from
        ContinuousAlternatingMap.ext fun u => by
          rw [wedgeForm_apply]
          exact (wedgeValue_map_comp l' _ u).trans (wedgeForm_apply l' _).symm]
  exact WedgeAlgebra.wedgeAt_fst_snd _ _ _ _

end BVBFV
