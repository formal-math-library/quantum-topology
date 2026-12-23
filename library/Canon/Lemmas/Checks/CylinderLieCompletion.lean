/-
The completed Lie algebra of homology cylinders.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Graded
import Mathlib.LinearAlgebra.DirectSum.TensorProduct

/-!
# The completed Lie algebra of homology cylinders

Cheptea, Habiro and Massuyeau write the Lie algebra of homology cylinders as the product of the
spaces `(C[k]/Y_{k+1}) ⊗ ℚ`, `k ≥ 1`, and `FiniteTypeFoundations.CylinderLie.RationalGr` is their
sum.

## Main results

* `Checks.CylinderLieCompletion.exists_completion`: the sum is a dense part of the product, with the
  same classes, and its bracket extends in exactly one continuous way.
-/

noncomputable section

open scoped TensorProduct

namespace Checks.CylinderLieCompletion

open FiniteTypeFoundations.CylinderLie FurtherTheory.HomologyCylinders

variable {g : ℕ} {T : CongruenceFiltration (Cylinder g)}

/-- The product of the spaces `(C[k]/Y_{k+1}) ⊗ ℚ`, `k ≥ 1`. -/
abbrev Completed (T : CongruenceFiltration (Cylinder g)) : Type _ :=
  ∀ k : ℕ+, ℚ ⊗[ℤ] Additive (T.gradedPiece k)

/-- The sum of the spaces `(C[k]/Y_{k+1}) ⊗ ℚ` lies in their product, with the same classes. -/
theorem exists_inclusion (hT : IsYFiltration T) :
    ∃ (ι : RationalGr hT →ₗ[ℚ] Completed T)
      (s : ∀ k : ℕ+, ℚ ⊗[ℤ] Additive (T.gradedPiece k) →ₗ[ℚ] RationalGr hT),
      Function.Injective ι ∧ (∀ k u, ι (s k u) = Pi.single k u) ∧
      ∀ k x hx, ι (rationalClass hT k x hx) =
        Pi.single k (1 ⊗ₜ Additive.ofMul ⟨T.unitsMk k x, x, rfl, (hT.2 k x 1).2 hx⟩) := by
  obtain ⟨e, he, -⟩ := RationalPiece.exists_bracketEquiv hT.2
  let d := TensorProduct.directSumRight ℤ ℚ ℚ fun k : ℕ+ => Additive (T.gradedPiece k)
  refine ⟨DirectSum.coeFnLinearMap ℚ ∘ₗ (e.trans d).toLinearMap, fun k =>
      (e.trans d).symm.toLinearMap ∘ₗ
        DirectSum.lof ℚ ℕ+ (fun k => ℚ ⊗[ℤ] Additive (T.gradedPiece k)) k,
    DFunLike.coe_injective.comp (e.trans d).injective, fun k u => ?_, fun k x hx => ?_⟩
  · refine (congrArg (DirectSum.coeFnLinearMap ℚ) ((e.trans d).apply_symm_apply _)).trans ?_
    exact DFinsupp.single_eq_pi_single
  · refine (congrArg (fun a => DirectSum.coeFnLinearMap ℚ (d a)) (he k x hx)).trans ?_
    refine (congrArg (DirectSum.coeFnLinearMap ℚ)
      (TensorProduct.directSumRight_tmul_lof ℤ ℚ (1 : ℚ) k _)).trans ?_
    exact DFinsupp.single_eq_pi_single

/-- **The completed Lie algebra**: the sum of the spaces `(C[k]/Y_{k+1}) ⊗ ℚ` is a dense part of
their product, in which it has the same classes, and its bracket has exactly one bilinear
extension to the product whose part of degree `n` depends on the parts of degree at most `n`
alone.  This extension is a Lie bracket. -/
theorem exists_completion (hT : IsYFiltration T) :
    ∃ ι : RationalGr hT →ₗ[ℚ] Completed T,
      Function.Injective ι ∧ (∀ (u : Completed T) (n : ℕ+), ∃ a, ∀ k ≤ n, ι a k = u k) ∧
      (∀ k x hx, ι (rationalClass hT k x hx) =
        Pi.single k (1 ⊗ₜ Additive.ofMul ⟨T.unitsMk k x, x, rfl, (hT.2 k x 1).2 hx⟩)) ∧
      ∃ B : Completed T →ₗ[ℚ] Completed T →ₗ[ℚ] Completed T,
        (∀ B' : Completed T →ₗ[ℚ] Completed T →ₗ[ℚ] Completed T, B' = B ↔
          (∀ a b, B' (ι a) (ι b) = ι (rationalBracket hT a b)) ∧
          ∀ (n : ℕ+) (u u' v v' : Completed T), (∀ k ≤ n, u k = u' k) → (∀ k ≤ n, v k = v' k) →
            B' u v n = B' u' v' n) ∧
        (∀ u, B u u = 0) ∧ ∀ u v w, B u (B v w) = B (B u v) w + B v (B u w) := by
  obtain ⟨ι, s, hι, hs, hclass⟩ := exists_inclusion hT
  let t : ℕ+ → Completed T →ₗ[ℚ] RationalGr hT := fun n =>
    ∑ k ∈ Finset.Icc 1 n, s k ∘ₗ LinearMap.proj k
  have ht : ∀ n u k, ι (t n u) k = if k ≤ n then u k else 0 := fun n u k => by
    simp only [t, LinearMap.sum_apply, map_sum, LinearMap.comp_apply, hs, Finset.sum_apply,
      LinearMap.proj_apply]
    rw [Finset.sum_pi_single]
    simp
  have ht' : ∀ n k x hx, t n (ι (rationalClass hT k x hx)) =
      if k ≤ n then rationalClass hT k x hx else 0 := fun n k x hx => hι (funext fun j => by
    rw [ht, hclass]
    split_ifs with h1 h2 h2
    · rw [hclass]
    · rw [map_zero, Pi.zero_apply, Pi.single_eq_of_ne]
      rintro rfl
      exact h2 h1
    · rw [hclass, Pi.single_eq_of_ne]
      rintro rfl
      exact h1 h2
    · rw [map_zero, Pi.zero_apply])
  have hgen : ∀ (n i j : ℕ+) (x y : Cylinder g) (hx : x ∈ yTerm g i) (hy : y ∈ yTerm g j),
      ι (rationalBracket hT (t n (ι (rationalClass hT i x hx)))
        (t n (ι (rationalClass hT j y hy)))) n =
      ι (rationalBracket hT (rationalClass hT i x hx) (rationalClass hT j y hy)) n := by
    intro n i j x y hx hy
    obtain ⟨c, hc, hcomm⟩ := exists_commutator ((hT.2 i x 1).2 hx) ((hT.2 j y 1).2 hy)
    have hc' : c ∈ yTerm g (i + j : ℕ+) := (hT.2 _ c 1).1 hc
    have hb : rationalBracket hT (rationalClass hT i x hx) (rationalClass hT j y hy) =
        rationalClass hT (i + j) c hc' :=
      (RationalPiece.existsUnique_bracket hT.2).choose_spec.1 i j x y c hx hy
        hc' ((hT.2 (i + j + 1) _ _).1 hcomm)
    rw [ht', ht']
    by_cases hi : i ≤ n
    · by_cases hj : j ≤ n
      · rw [if_pos hi, if_pos hj]
      · rw [if_neg hj, map_zero, map_zero, hb, hclass, Pi.single_eq_of_ne, Pi.zero_apply]
        rintro rfl
        exact hj (PNat.lt_add_left j i).le
    · rw [if_neg hi, map_zero, LinearMap.zero_apply, map_zero, hb, hclass, Pi.single_eq_of_ne,
        Pi.zero_apply]
      rintro rfl
      exact hi (PNat.lt_add_right i j).le
  have hdeg : ∀ (n : ℕ+) a b, ι (rationalBracket hT (t n (ι a)) (t n (ι b))) n =
      ι (rationalBracket hT a b) n := fun n a b => by
    have key : (((rationalBracket hT).compl₁₂ (t n ∘ₗ ι) (t n ∘ₗ ι)).compr₂
        (LinearMap.proj n ∘ₗ ι)) = (rationalBracket hT).compr₂ (LinearMap.proj n ∘ₗ ι) :=
      RationalPiece.hom_ext fun i x hx => RationalPiece.hom_ext fun j y hy => hgen n i j x y hx hy
    exact LinearMap.congr_fun₂ key a b
  have htι : ∀ n u u', (∀ k ≤ n, u k = u' k) → t n u = t n u' := fun n u u' h =>
    hι (funext fun k => by
      rw [ht, ht]
      split_ifs with hk
      · exact h k hk
      · rfl)
  let B : Completed T →ₗ[ℚ] Completed T →ₗ[ℚ] Completed T :=
    LinearMap.mk₂ ℚ (fun u v n => ι (rationalBracket hT (t n u) (t n v)) n)
      (fun _ _ _ => funext fun n => by simp) (fun _ _ _ => funext fun n => by simp)
      (fun _ _ _ => funext fun n => by simp) (fun _ _ _ => funext fun n => by simp)
  have hB : ∀ u v n, B u v n = ι (rationalBracket hT (t n u) (t n v)) n := fun _ _ _ => rfl
  have htB : ∀ n u v, t n (B u v) = t n (ι (rationalBracket hT (t n u) (t n v))) := fun n u v =>
    htι n _ _ fun k hk => by
      have htt : ∀ u, t k (ι (t n u)) = t k u := fun u =>
        htι k _ u fun l hl => (ht n u l).trans (if_pos (hl.trans hk))
      rw [hB, ← hdeg k (t n u), htt, htt]
  obtain ⟨e, he⟩ : ∃ e : RationalGr hT ≃ₗ[ℚ] ℚ ⊗[ℤ] T.AssociatedGraded,
      ∀ u v, e (rationalBracket hT u v) = ⁅e u, e v⁆ :=
    (RationalPiece.exists_bracketEquiv hT.2).imp fun _ h => h.2
  refine ⟨ι, hι, fun u n => ⟨t n u, fun k hk => (ht n u k).trans (if_pos hk)⟩, hclass, B,
    fun B' => ⟨?_, fun h => LinearMap.ext₂ fun u v => funext fun n => ?_⟩, fun u => ?_,
    fun u v w => ?_⟩
  · rintro rfl
    exact ⟨fun a b => funext fun n => hdeg n a b, fun n u u' v v' hu hv => by
      rw [hB, hB, htι n u u' hu, htι n v v' hv]⟩
  · rw [hB, ← h.1]
    exact h.2 n _ _ _ _ (fun k hk => ((ht n u k).trans (if_pos hk)).symm)
      fun k hk => ((ht n v k).trans (if_pos hk)).symm
  · refine funext fun n => ?_
    have h0 : rationalBracket hT (t n u) (t n u) = 0 :=
      e.injective (by rw [he, lie_self, map_zero])
    rw [hB, h0, map_zero]
  · refine funext fun n => ?_
    have hJ : ∀ a b c, rationalBracket hT a (rationalBracket hT b c) =
        rationalBracket hT (rationalBracket hT a b) c +
          rationalBracket hT b (rationalBracket hT a c) := fun a b c => e.injective <| by
      rw [map_add, he, he, he, he, he, he, leibniz_lie]
    have htt : ∀ u, t n (ι (t n u)) = t n u := fun u =>
      htι n _ u fun k hk => (ht n u k).trans (if_pos hk)
    have hl : ∀ u a, ι (rationalBracket hT (t n u) (t n (ι a))) n =
        ι (rationalBracket hT (t n u) a) n := fun u a => by
      rw [← hdeg n (t n u) a, htt]
    have hr : ∀ u a, ι (rationalBracket hT (t n (ι a)) (t n u)) n =
        ι (rationalBracket hT a (t n u)) n := fun u a => by
      rw [← hdeg n a (t n u), htt]
    rw [Pi.add_apply, hB, hB, hB, htB, htB, htB, hl, hl, hr, hJ, map_add, Pi.add_apply]

end Checks.CylinderLieCompletion
