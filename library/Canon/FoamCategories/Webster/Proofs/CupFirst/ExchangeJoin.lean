/-
The crossed row of a cap on the second pair.
-/
import Canon.FoamCategories.Webster.Proofs.CupFirst.CapPartEmpty
import Canon.FoamCategories.Webster.Proofs.CupFirst.CapReflection
import Canon.FoamCategories.Webster.Proofs.CupFirst.GeneratorLift
import Canon.FoamCategories.Webster.Proofs.CupFirst.Projective
import Canon.Lemmas.GradedModule.GradedBimoduleIso

/-!
# The row below the crossings of two pairs

Let a row begin with two pairs of dual labels. The cap on the second pair is the reflection of the
cup above the crossings that exchange the pairs, read for the row those crossings leave. The
permutation of these crossings moves each pair as a block and has four inversions.

## Main statements

* `FloerLinks.Webster.CupFirst.exists_capReflection_of_row`: the reflection, for equal rows.
* `FloerLinks.Webster.CupFirst.productsAgree_of_row`: agreement of products, for equal rows.
* `FloerLinks.Webster.CupFirst.labelPerm_of_pairExchange` and
  `FloerLinks.Webster.CupFirst.inversions_of_pairExchange`: the permutation of the exchange.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster.CupFirst

open FoamCat.Webster KLR KLR.CupCap QuantumGroup MulOpposite CategoryTheory
open RightGradedModuleCat RightGradedModuleCat.GradedBimodule
open FloerLinks.Webster.RedKLR
open scoped TensorProduct Classical

attribute [local instance high] instBEqOfDecidableEq

section Perm

variable {m : ℕ} {τ : Equiv.Perm (Fin (m + 2 + 2))}
  (h0 : τ⁻¹ 0 = (pairPlace m).castSucc) (h1 : τ⁻¹ 1 = (pairPlace m).succ)
  (hr : ∀ c, τ⁻¹ (gapSkip (0 : Fin (m + 2 + 1)) c) = gapSkip (pairPlace m) c)

include h0 h1 hr in
/-- The inverse of a permutation that brings the second pair to the front and keeps the order of
the other places exchanges the first two pairs. -/
theorem inv_val_of_pairExchange (x : Fin (m + 2 + 2)) : (τ⁻¹ x : ℕ) =
    if (x : ℕ) < 2 then (x : ℕ) + 2 else if (x : ℕ) < 4 then (x : ℕ) - 2 else x := by
  rcases x with ⟨n, hn⟩
  obtain rfl | rfl | h2 : n = 0 ∨ n = 1 ∨ 2 ≤ n := by omega
  · exact (congrArg Fin.val h0).trans rfl
  · exact (congrArg Fin.val h1).trans rfl
  · obtain ⟨c, hc⟩ : ∃ c : Fin (m + 2), (⟨n, hn⟩ : Fin (m + 2 + 2)) =
        gapSkip (0 : Fin (m + 2 + 1)) c :=
      ⟨⟨n - 2, by omega⟩, Fin.ext (by
        rw [gapSkip_val]
        simp only [Fin.val_zero, Nat.not_lt_zero, if_false]
        omega)⟩
    have hcv : n = (c : ℕ) + 2 := by
      refine (congrArg Fin.val hc).trans ?_
      rw [gapSkip_val]
      simp
    rw [hc, hr, gapSkip_val]
    show (if (c : ℕ) < 2 then (c : ℕ) else (c : ℕ) + 2) = _
    rw [← congrArg Fin.val hc]
    subst hcv
    simp only [Nat.not_lt.2 h2, if_false]
    split_ifs <;> omega

include h0 h1 hr in
/-- The labels of the exchange of the first two pairs. -/
theorem labelPerm_of_pairExchange (c : ℕ) :
    labelPerm τ c = if c < 2 then c + 2 else if c < 4 then c - 2 else c := by
  by_cases hc : c < m + 2 + 2
  · exact (labelPerm_val τ ⟨c, hc⟩).trans (inv_val_of_pairExchange h0 h1 hr ⟨c, hc⟩)
  · rw [labelPerm_of_le τ (not_lt.1 hc), if_neg (by omega), if_neg (by omega)]

include h0 h1 hr in
/-- The exchange of the first two pairs has four inversions. -/
theorem inversions_of_pairExchange : WStendhalDiagram.inversions τ = 4 := by
  have hv : ∀ x : Fin (m + 2 + 2), (τ x : ℕ) =
      if (x : ℕ) < 2 then (x : ℕ) + 2 else if (x : ℕ) < 4 then (x : ℕ) - 2 else x := fun x => by
    have h := inv_val_of_pairExchange h0 h1 hr (τ x)
    rw [show τ⁻¹ (τ x) = x from τ.symm_apply_apply x] at h
    split_ifs at h ⊢ <;> omega
  let f : Fin 4 → Fin (m + 2 + 2) × Fin (m + 2 + 2) := fun a =>
    (⟨(a : ℕ) / 2, by omega⟩, ⟨2 + (a : ℕ) % 2, by omega⟩)
  have hf : Function.Injective f := fun a b h => by
    have h' := Prod.ext_iff.1 h
    simp only [f, Fin.mk.injEq] at h'
    omega
  refine Eq.trans (congrArg Finset.card (Finset.ext fun p => ?_))
    ((Finset.card_image_of_injective Finset.univ hf).trans (Finset.card_fin 4))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.lt_def, hv]
  refine ⟨fun h => ⟨⟨2 * (p.1 : ℕ) + ((p.2 : ℕ) - 2), ?_⟩, ?_⟩, ?_⟩
  · split_ifs at h <;> omega
  · refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> simp only [f] <;> split_ifs at h <;> omega
  · rintro ⟨a, rfl⟩
    simp only [f]
    split_ifs <;> omega

end Perm

variable {I : Type u} [Fintype I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [NeZero D] [Fact (IsParameterPolynomials C Q)]
  {w : List I}

omit [Fintype I] in
/-- **The cap from a bimodule isomorphic to its cup**, below read for an equal row. -/
theorem exists_capReflection_of_row {l : ℕ} {R : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)}
    {ls : Fin l → I → ℕ} {ν μ μ' : Multiset I} (e : R ∘ gapSkip j = ls)
    (h : ν + capContent C w R j = μ) (h' : ν + capContent C w R j = μ') (hN : μ = μ')
    {P : GradedBimodule (grading C Q D ls ν) (grading C Q D R μ') ℤ}
    (i : P ≅ castBimodule e rfl rfl h' (cupBimodule C Q D w R j ν)) :
    ∃ r : P.carrier ≃+ (castBimodule rfl h e rfl (capBimodule C Q D w R j ν)).carrier,
      (∀ (z : TensorProductAlgebra Q R μ) y,
        r (op (hN ▸ z : TensorProductAlgebra Q R μ') • y) =
          TensorProductAlgebra.flip Q R z • r y) ∧
      (∀ (t : TensorProductAlgebra Q ls ν) y,
        r (t • y) = op (TensorProductAlgebra.flip Q _ t) • r y) ∧
      ∀ n y, y ∈ P.deg n ↔
        r y ∈ (castBimodule rfl h e rfl (capBimodule C Q D w R j ν)).deg n := by
  subst e
  exact exists_capReflection rfl h h' hN i

variable {m : ℕ}

omit [Fintype I] [NeZero D] in
/-- Bimodules agree if they do for an equal row below. -/
theorem productsAgree_of_row {R : Fin (m + 2 + 2) → I → ℕ} {ls : Fin (m + 2) → I → ℕ}
    (e₁ : R ∘ gapSkip (pairPlace m) = ls) {α μ : Multiset I}
    (H : ∀ (eν : μ + capContent C w ls (0 : Fin (m + 1)) + capContent C w R (pairPlace m) =
          α + capContent C w R (0 : Fin (m + 2 + 1)))
        (eμ : μ + capContent C w (R ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)) = α)
        (e : ls ∘ gapSkip (0 : Fin (m + 1)) =
          (R ∘ gapSkip (0 : Fin (m + 2 + 1))) ∘ gapSkip (0 : Fin (m + 1))),
        ProductsAgree (cupBimodule C Q D w R (0 : Fin (m + 2 + 1)) α)
          (castBimodule rfl eν e₁ rfl
            (capBimodule C Q D w R (pairPlace m) (μ + capContent C w ls (0 : Fin (m + 1)))))
          (castBimodule rfl eμ rfl rfl
            (capBimodule C Q D w (R ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)) μ))
          (castBimodule e rfl rfl rfl (cupBimodule C Q D w ls (0 : Fin (m + 1)) μ)))
    (ν' : Multiset I)
    (eν : ν' + capContent C w R (pairPlace m) = α + capContent C w R (0 : Fin (m + 2 + 1)))
    (eμ : μ + capContent C w (R ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)) = α)
    (eμ' : μ + capContent C w (R ∘ gapSkip (pairPlace m)) (0 : Fin (m + 1)) = ν')
    (e : (R ∘ gapSkip (pairPlace m)) ∘ gapSkip (0 : Fin (m + 1)) =
      (R ∘ gapSkip (0 : Fin (m + 2 + 1))) ∘ gapSkip (0 : Fin (m + 1))) :
    ProductsAgree (cupBimodule C Q D w R (0 : Fin (m + 2 + 1)) α)
      (castBimodule rfl eν rfl rfl (capBimodule C Q D w R (pairPlace m) ν'))
      (castBimodule rfl eμ rfl rfl
        (capBimodule C Q D w (R ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)) μ))
      (castBimodule e rfl rfl eμ'
        (cupBimodule C Q D w (R ∘ gapSkip (pairPlace m)) (0 : Fin (m + 1)) μ)) := by
  subst e₁ eμ'
  exact H eν eμ e

end FloerLinks.Webster.CupFirst

end
