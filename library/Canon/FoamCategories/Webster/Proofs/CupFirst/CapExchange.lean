/-
A crossing passes a cap at the first place, by reflection of a cup.
-/
import Canon.FoamCategories.Webster.Proofs.CupSlide.SlideCaps
import Canon.Lemmas.FloerLinks.Webster.Moves.ExchangeFunctors

/-!
# A crossing beside a cap from a crossing beside a cup

Turned upside down, a cup is its cap and the bimodule of a crossing is that of the crossing of the
crossed row, and the two products of the exchange of a crossing with a cup at the crossed row
become those of the exchange with a cap.

## Main statements

* `FloerLinks.Webster.ProductsAgree.reflect`: agreeing products turned upside down.
* `FloerLinks.Webster.hasFirstCrossingCap_of_cupExchange`: the base case for caps from the
  statement about cups.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster

open CategoryTheory MulOpposite RightGradedModuleCat.GradedBimodule
open FoamCat.Webster KLR KLR.CupCap QuantumGroup

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ}

section Transport

variable [Fintype I] [DecidableEq I] [NeZero D] [Fact (IsParameterPolynomials C Q)]
  {n m : ℕ}

omit [Fintype I] [DecidableEq I] [NeZero D] in
/-- The labels in the middle, read on the other factor. -/
theorem ProductsAgree.cast_middle {a b : Fin n → I → ℕ}
    {q q' q'' : Fin m → I → ℕ} {α β γ γ' δ : Multiset I} (h : q' = q'') (eγ : γ' = γ)
    {G : RightGradedModuleCat.GradedBimodule (grading C Q D q α) (grading C Q D a β) ℤ}
    {H : RightGradedModuleCat.GradedBimodule (grading C Q D a β) (grading C Q D b γ) ℤ}
    {K : RightGradedModuleCat.GradedBimodule (grading C Q D q α) (grading C Q D q'' δ) ℤ}
    {L : RightGradedModuleCat.GradedBimodule (grading C Q D q' δ) (grading C Q D b γ') ℤ}
    (hA : ProductsAgree G H K (castBimodule h rfl rfl eγ L)) :
    ProductsAgree G H (castBimodule rfl rfl h.symm rfl K) (castBimodule rfl rfl rfl eγ L) := by
  subst h eγ
  exact hA

omit [Fintype I] [DecidableEq I] [NeZero D] in
/-- The rows and blocks of both products, renamed. -/
theorem ProductsAgree.cast_blocks {a b : Fin n → I → ℕ} {p q q' : Fin m → I → ℕ}
    {α N N' : Multiset I} (eN : N = N') (e : q' = q)
    {G : RightGradedModuleCat.GradedBimodule (grading C Q D b N') (grading C Q D p α) ℤ}
    {H : RightGradedModuleCat.GradedBimodule (grading C Q D p α) (grading C Q D q' α) ℤ}
    (K : ∀ P, RightGradedModuleCat.GradedBimodule (grading C Q D b P) (grading C Q D a P) ℤ)
    {L : RightGradedModuleCat.GradedBimodule (grading C Q D a N) (grading C Q D q α) ℤ}
    (hA : ProductsAgree (castBimodule rfl eN.symm rfl rfl G) (castBimodule rfl rfl e rfl H)
      (K N) L) :
    ProductsAgree G H (K N') (castBimodule rfl eN e.symm rfl L) := by
  subst eN e
  exact hA

omit [Fintype I] [DecidableEq I] [NeZero D] in
/-- **Agreeing products turned upside down agree.** -/
theorem ProductsAgree.reflect {l₁ l₂ l₂' l₃ : ℕ} {a : Fin l₁ → I → ℕ} {b : Fin l₂ → I → ℕ}
    {b' : Fin l₂' → I → ℕ} {c : Fin l₃ → I → ℕ} {α β β' γ : Multiset I}
    {G : RightGradedModuleCat.GradedBimodule (grading C Q D a α) (grading C Q D b β) ℤ}
    {H : RightGradedModuleCat.GradedBimodule (grading C Q D b β) (grading C Q D c γ) ℤ}
    {K : RightGradedModuleCat.GradedBimodule (grading C Q D a α) (grading C Q D b' β') ℤ}
    {L : RightGradedModuleCat.GradedBimodule (grading C Q D b' β') (grading C Q D c γ) ℤ}
    {G' : RightGradedModuleCat.GradedBimodule (grading C Q D b β) (grading C Q D a α) ℤ}
    {H' : RightGradedModuleCat.GradedBimodule (grading C Q D c γ) (grading C Q D b β) ℤ}
    {K' : RightGradedModuleCat.GradedBimodule (grading C Q D b' β') (grading C Q D a α) ℤ}
    {L' : RightGradedModuleCat.GradedBimodule (grading C Q D c γ) (grading C Q D b' β') ℤ}
    (hG : IsReflection (TensorProductAlgebra.flip Q a) (TensorProductAlgebra.flip Q b) G G')
    (hH : IsReflection (TensorProductAlgebra.flip Q b) (TensorProductAlgebra.flip Q c) H H')
    (hK : IsReflection (TensorProductAlgebra.flip Q a) (TensorProductAlgebra.flip Q b') K K')
    (hL : IsReflection (TensorProductAlgebra.flip Q b') (TensorProductAlgebra.flip Q c) L L')
    (hA : ProductsAgree G H K L) : ProductsAgree L' K' H' G' := by
  have hinv : ∀ {r : ℕ} (ls : Fin r → I → ℕ) {P : Multiset I}
      (x : TensorProductAlgebra Q ls P),
      TensorProductAlgebra.flip Q ls (TensorProductAlgebra.flip Q ls x) = x :=
    fun ls _ x => TensorProductAlgebra.flip_flip Q ls x
  obtain ⟨hT, hT', hI⟩ := hA
  obtain ⟨i⟩ := hI
  obtain ⟨h₁, -⟩ := slide_of_isReflection hG hH (hG.prod hH (hinv _) (hinv _) (hinv _))
    (hinv _) (hinv _) (hinv _) (fun x y => TensorProductAlgebra.flip_mul Q _ x y)
    (fun x y => map_add _ x y) hT ⟨Iso.refl _⟩
  obtain ⟨h₂, hI'⟩ := slide_of_isReflection hK hL (hG.prod hH (hinv _) (hinv _) (hinv _))
    (hinv _) (hinv _) (hinv _) (fun x y => TensorProductAlgebra.flip_mul Q _ x y)
    (fun x y => map_add _ x y) hT' ⟨i.symm⟩
  exact ⟨h₂, h₁, hI'⟩

/-- **The bimodules of a crossing in its two directions** are reflections of one another. -/
theorem isReflection_crossing {a b : Fin n → I → ℕ} (i : Fin (n - 1))
    (hab : a ∘ ⇑(crossingPerm i)⁻¹ = b) (hba : b ∘ ⇑(crossingPerm i)⁻¹ = a) (N : Multiset I) :
    IsReflection (TensorProductAlgebra.flip Q a) (TensorProductAlgebra.flip Q b)
      (castBimodule rfl rfl hab rfl (crossingBimodule C D Q a i N))
      (castBimodule rfl rfl hba rfl (crossingBimodule C D Q b i N)) := by
  subst hab
  exact isReflection_braiding a (Equiv.swap_inv _ _).symm hba N

end Transport

variable [Fintype I] [DecidableEq I] [NeZero D] [Fact (IsParameterPolynomials C Q)] {w : List I}

/-- A crossing passes a cap, for two rows that the crossing exchanges, from the statement about
the cup at the second row. -/
theorem productsAgree_crossing_cap_of_cup {l : ℕ} {a b : Fin (l + 2) → I → ℕ} (j : Fin (l + 1))
    (i : Fin (l + 2 - 1)) (i' : Fin (l - 1)) (ν : Multiset I)
    (hab : a ∘ ⇑(crossingPerm i)⁻¹ = b) (hba : b ∘ ⇑(crossingPerm i)⁻¹ = a)
    (hqab : (a ∘ gapSkip j) ∘ ⇑(crossingPerm i')⁻¹ = b ∘ gapSkip j)
    (hqba : (b ∘ gapSkip j) ∘ ⇑(crossingPerm i')⁻¹ = a ∘ gapSkip j)
    (eN : ν + capContent C w b j = ν + capContent C w a j)
    (hcup : ∀ (e : (a ∘ ⇑(crossingPerm i)⁻¹) ∘ gapSkip j =
        (a ∘ gapSkip j) ∘ ⇑(crossingPerm i')⁻¹)
      (eν : ν + capContent C w (a ∘ ⇑(crossingPerm i)⁻¹) j = ν + capContent C w a j),
      ProductsAgree (cupBimodule C Q D w a j ν)
        (crossingBimodule C D Q a i (ν + capContent C w a j))
        (crossingBimodule C D Q (a ∘ gapSkip j) i' ν)
        (castBimodule e rfl rfl eν (cupBimodule C Q D w (a ∘ ⇑(crossingPerm i)⁻¹) j ν))) :
    ProductsAgree (castBimodule rfl eN rfl rfl (capBimodule C Q D w b j ν))
      (castBimodule rfl rfl hqba rfl (crossingBimodule C D Q (b ∘ gapSkip j) i' ν))
      (castBimodule rfl rfl hba rfl (crossingBimodule C D Q b i (ν + capContent C w a j)))
      (capBimodule C Q D w a j ν) := by
  subst hab
  exact ProductsAgree.reflect (isReflection_cup_cap w a j ν)
    (isReflection_crossing i rfl hba _)
    (isReflection_crossing i' hqab hqba ν)
    (isReflection_castBimodule rfl rfl rfl eN
      (isReflection_cup_cap w (a ∘ ⇑(crossingPerm i)⁻¹) j ν))
    (ProductsAgree.cast_middle hqab.symm eN (hcup hqab.symm eN))

/-- **A crossing passes a cap on the first two ends**, from the statement about cups there. -/
theorem hasFirstCrossingCap_of_cupExchange (hw : C.IsLongestWord w)
    (hres : ∀ {n : ℕ} (ls : Fin n → I → ℕ) (ν : Multiset I), HasUpperResolutions C Q D ls ν)
    (hcup : ∀ {l : ℕ} (lam : Fin (l + 2) → I → ℕ) (j : Fin (l + 1)) (i : Fin (l + 2 - 1))
      (i' : Fin (l - 1)) (ν : Multiset I), (j : ℕ) = 0 → (i' : ℕ) + 2 = i →
      lam j.succ = dualWeight C w (lam j.castSucc) →
      ∀ (e : (lam ∘ ⇑(crossingPerm i)⁻¹) ∘ gapSkip j = (lam ∘ gapSkip j) ∘ ⇑(crossingPerm i')⁻¹)
        (eν : ν + capContent C w (lam ∘ ⇑(crossingPerm i)⁻¹) j = ν + capContent C w lam j),
        ProductsAgree (cupBimodule C Q D w lam j ν)
          (crossingBimodule C D Q lam i (ν + capContent C w lam j))
          (crossingBimodule C D Q (lam ∘ gapSkip j) i' ν)
          (castBimodule e rfl rfl eν (cupBimodule C Q D w (lam ∘ ⇑(crossingPerm i)⁻¹) j ν))) :
    HasFirstCrossingCap C k Q w D := by
  refine hasFirstCrossingCap_of_exchange hres hw fun {l} lam j i i' ν hj hi hdual e eν => ?_
  have hfix : ∀ z : Fin (l + 2), (z : ℕ) ≤ 1 → (crossingPerm i)⁻¹ z = z := fun z hz => Fin.ext
    (by rw [crossingPerm_inv_val, if_neg (by omega), if_neg (by omega)])
  have hdual' : (lam ∘ ⇑(crossingPerm i)⁻¹) j.succ =
      dualWeight C w ((lam ∘ ⇑(crossingPerm i)⁻¹) j.castSucc) := by
    rw [Function.comp_apply, Function.comp_apply, hfix _ (by simp [hj]), hfix _ (by simp [hj])]
    exact hdual
  have hba : lam ∘ ⇑(crossingPerm i)⁻¹ = lam ∘ ⇑(crossingPerm i)⁻¹ := rfl
  have hab : (lam ∘ ⇑(crossingPerm i)⁻¹) ∘ ⇑(crossingPerm i)⁻¹ = lam := funext fun z => by simp
  have hqab : ((lam ∘ ⇑(crossingPerm i)⁻¹) ∘ gapSkip j) ∘ ⇑(crossingPerm i')⁻¹ =
      lam ∘ gapSkip j := by
    rw [e]
    exact funext fun z => by simp
  refine ProductsAgree.cast_blocks (N := ν + capContent C w (lam ∘ ⇑(crossingPerm i)⁻¹) j) eν
    e.symm (fun P => crossingBimodule C D Q lam i P) ?_
  exact productsAgree_crossing_cap_of_cup j i i' ν hab hba hqab e.symm eν.symm
    (hcup _ j i i' ν hj hi hdual')

end FloerLinks.Webster

end
