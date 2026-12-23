import Canon.FoamCategories.Webster.Proofs.CupSlide.StepAssembly
import Canon.FoamCategories.Webster.Proofs.CupSlide.StepGeneratorsBack
import Canon.FoamCategories.Webster.Proofs.CupSlide.StepMapsBack
import Canon.FoamCategories.Webster.Proofs.CupSlide.StepValuesBack
import Canon.FoamCategories.Webster.Proofs.CupStack.StackedCups

/-!
# The step of a cup to the left

The product of a cup with the two crossings that move its pair one place to the left is the moved
cup: at each arrangement the class at the gap after the red strand times the pass of that strand
is killed by exactly what the moved box kills, spans, and moves as the class at the gap before it.

## Main statements

* `FloerLinks.Webster.CupMiddle.nonempty_slideStep_left`: the step.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster.CupMiddle

open CategoryTheory MulOpposite RightGradedModuleCat.GradedBimodule
open FoamCat.Webster KLR KLR.CupCap QuantumGroup KLR.WStendhalDiagram
open KLR.StendhalTriple
open Canon.Stendhal (redCount redCount_append)
open FloerLinks.Webster.RedKLR FloerLinks.Webster.RedStrip

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {D : ℕ} [NeZero D]
  {w : List I} {l : ℕ}

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] [NeZero D] in
/-- The scalar of a black strand under a cap depends on the content of the cap only. -/
theorem capScalar_congr {n : ℕ} {lamA : Fin (n + 2) → I → ℕ} {a : Fin (n + 1)}
    {lamB : Fin (l + 2) → I → ℕ} {b : Fin (l + 1)}
    (h : capContent C w lamA a = capContent C w lamB b) (i : I) :
    capScalar C Q w lamA a i = capScalar C Q w lamB b i :=
  congrArg (fun c : Multiset I => (c.map fun m =>
    if m = i then -1 else (Q i m).coeff (Finsupp.single 0 (-C.cartan i m).toNat)).prod) h

/-- **A step to the left**: the product of a cup with the two crossings is the moved cup. -/
theorem nonempty_slideStep_left (hD : (D : ℤ) = C.index) (hw : C.IsLongestWord w)
    (lam : Fin (l + 2) → I → ℕ) {j j' : Fin (l + 1)} {i₁ i₂ : Fin (l + 2 - 1)}
    (hi₁ : (i₁ : ℕ) + 1 = j) (hi₂ : (i₂ : ℕ) = j) (hj : (j' : ℕ) + 1 = j)
    (hlab : lam j.succ = dualWeight C w (lam j.castSucc))
    (e : lam ∘ gapSkip j = (lam ∘ ⇑(crossingPerm i₂ * crossingPerm i₁)⁻¹) ∘ gapSkip j')
    (hμ : lam j.castSucc = (lam ∘ ⇑(crossingPerm i₂ * crossingPerm i₁)⁻¹) j'.castSucc)
    (ν : Multiset I) :
    Nonempty (prodBimodule (cupBimodule C Q D w lam j ν)
        (braidingGradedBimodule C D Q lam (crossingPerm i₂ * crossingPerm i₁)
          (ν + capContent C w lam j)) ≅
      castBimodule e.symm rfl rfl (congrArg (fun μ => ν + content C w μ) hμ.symm)
        (cupBimodule C Q D w (lam ∘ ⇑(crossingPerm i₂ * crossingPerm i₁)⁻¹) j' ν)) := by
  obtain ⟨hτr, hτfix⟩ := stepBack_apply hi₁ hi₂ hj
  set τ := crossingPerm i₂ * crossingPerm i₁
  have hτ : MovesGap τ j j' := movesGap_crossingPerm (.inr ⟨hi₁, hi₂, hj⟩)
  have hlab' : (lam ∘ ⇑τ⁻¹) j'.succ = dualWeight C w ((lam ∘ ⇑τ⁻¹) j'.castSucc) := by
    rw [← hμ, Function.comp_apply, ← Equiv.Perm.eq_inv_iff_eq.2 hτ.second]
    exact hlab
  have hcap := hasCapModules_of_isLongestWord C Q D w lam j hw hlab ν
  have hM : ν + capContent C w (lam ∘ ⇑τ⁻¹) j' = ν + capContent C w lam j :=
    congrArg (fun μ => ν + content C w μ) hμ.symm
  set r : Fin l := ⟨j', by have := j.isLt; omega⟩
  have hgap : ∀ t : StendhalTriple (lam ∘ gapSkip j) ν,
      redPos t.kappa r + 1 ≤ t.word.length ∧
        redCount (t.word.take (redPos t.kappa r + 1)) = j := fun t => by
    refine ⟨(List.getElem?_eq_some_iff.1 (getElem?_redPos t r)).1, ?_⟩
    rw [List.take_add_one, getElem?_redPos, redCount_append, redCount_take_redPos, ← hj]
    rfl
  choose θ hθ using fun t : StendhalTriple (lam ∘ gapSkip j) ν =>
    exists_gapPass_back (k := k) (Q := Q) hD hw hi₁ hi₂ hj hlab t (getElem?_redPos t r)
      (redCount_take_redPos t r)
  let G := prodBimodule (cupBimodule C Q D w lam j ν)
    (braidingGradedBimodule C D Q lam τ (ν + capContent C w lam j))
  let m : StendhalTriple (lam ∘ gapSkip j) ν → G.carrier := fun t =>
    prodTmul (cupBimodule C Q D w lam j ν)
      (braidingGradedBimodule C D Q lam τ (ν + capContent C w lam j))
      (gapClass C Q D w lam j t (redPos t.kappa r + 1)) (θ t)
  have hQ : IsParameterPolynomials C Q := Fact.out
  have hN : Finsupp.toMultiset (Multiset.toFinsupp (ν + capContent C w lam j)) =
      ν + capContent C w lam j := Multiset.toFinsupp_toMultiset _
  have h₁ : lam = lam ∘ ⇑(1 : Equiv.Perm (Fin (l + 2)))⁻¹ := by simp
  have h₂ : lam ∘ ⇑τ⁻¹ = lam ∘ ⇑(τ * 1)⁻¹ := by rw [mul_one]
  have hord : (τ * 1) ((1 : Equiv.Perm (Fin (l + 2)))⁻¹ j.castSucc) <
      (τ * 1) ((1 : Equiv.Perm (Fin (l + 2)))⁻¹ j.succ) := by
    rw [inv_one, mul_one, Equiv.Perm.one_apply, Equiv.Perm.one_apply, hτ.first, hτ.second]
    exact Fin.castSucc_lt_succ
  have hval := fun t => (hθ t).2.2.2 hQ lam hN 1 h₁ h₂
  refine nonempty_iso_castBimodule_cup_of_moves_back
    (hasCapModules_of_isLongestWord C Q D w _ j' hw hlab' ν) e.symm hM (G := G) r rfl m
    (fun t => ?_) (fun t => ?_) (fun t x hx hp z z' hz => ?_) (fun t y => ?_)
    (fun t p => ?_) (fun t p hpq hpl => ?_) (fun t i hi => ?_) (fun t p i hp hi => ?_)
  · exact (smul_prodTmul _ _ _ _ _).trans (congrArg (prodTmul _ _ · (θ t)) (idem_smul_gapClass t _))
  · refine AddSubgroup.subset_closure ⟨_, _, _, gapClass_mem_deg (hgap t).1 (hgap t).2,
      θ t, (hθ t).2.2.1, ?_, rfl⟩
    rw [add_zero, ← hμ]
  · exact ((iff_of_eq (congrArg (· = 0) (op_smul_prodTmul _ _ _ _ _))).trans
      ((passBack_kernel_span hj hτ hτr hτfix hcap hM t (getElem?_redPos t r)
        (redCount_take_redPos t r) x hx hp (hθ t).2.2.2).1 z z' hz))
  · obtain ⟨t', ht'⟩ := exists_word_eq (lam := (lam ∘ ⇑τ⁻¹) ∘ gapSkip j') (coe_word t)
    obtain ⟨x, hx, hp⟩ := exists_capPlace (lamPlus := lam ∘ ⇑τ⁻¹) (j := j') t'
      (P := redPos t.kappa r) (by have := (hgap t).1; rw [length_word] at this; omega)
      (by rw [ht']; exact redCount_take_redPos t r)
    obtain ⟨z', hz'⟩ := (passBack_kernel_span hj hτ hτr hτfix hcap hM t (getElem?_redPos t r)
      (redCount_take_redPos t r) x (by rw [hx, ht']) hp (hθ t).2.2.2).2 y
    exact ⟨z', hz'.trans (op_smul_prodTmul _ _ _ _ _).symm⟩
  · rw [show capContent C w (lam ∘ ⇑τ⁻¹) j' = capContent C w lam j from add_left_cancel hM]
    exact dotPos_smul_passBack (g' := capContent C w lam j) (Multiset.toFinsupp_toMultiset _) hN hQ
      h₁ hcap rfl h₂ hord rfl (hgap t).1 (hgap t).2 p (hθ t).1 (hval t)
  · rw [show capContent C w (lam ∘ ⇑τ⁻¹) j' = capContent C w lam j from add_left_cancel hM]
    by_cases hzero : t.word.length ≤ p + 1 ∨
        t.word[p]? = some none ∧ t.word[p + 1]? = some none
    · have hl : crossPos (ν := ν) Q (lam ∘ gapSkip j) p • m t = 0 := by
        rw [show m t = TensorProductAlgebra.idem Q (lam ∘ gapSkip j) t • m t from
          ((smul_prodTmul _ _ _ _ _).trans
            (congrArg (prodTmul _ _ · (θ t)) (idem_smul_gapClass t _))).symm, smul_smul,
          crossPos_mul_idem_eq_zero t hzero, zero_smul]
      have hw : (t.swapPos p).word = t.word := (word_swapPos _ _).trans (swapAt_eq_self hzero)
      refine hl.trans ((op_smul_prodTmul _ _ _ _ _).trans ?_).symm
      have hq : redPos (t.swapPos p).kappa r = redPos t.kappa r :=
        redPos_eq_of_redCount _ (by rw [hw]; exact getElem?_redPos t r)
          (by rw [hw]; exact redCount_take_redPos t r)
      have hP := (Nat.le_succ _).trans (hgap t).1
      conv_lhs => rw [← (hθ (t.swapPos p)).2.1, smul_smul, ← op_mul, hq, hw,
        gapIdem_mul_crossPos_eq_zero hP hpl hzero, op_zero, zero_smul, map_zero]
    · rw [not_or, not_le, not_and] at hzero
      obtain ⟨hlt, hxy⟩ := hzero
      have hq : redPos (t.swapPos p).kappa r = redPos t.kappa r := redPos_eq_of_redCount _
        (by rw [word_swapPos, Canon.KLR.swapAt_getElem? _ (by omega) (by omega)]
            exact getElem?_redPos t r)
        (by rw [word_swapPos, redCount_take_swapAt _ hpl, redCount_take_redPos])
      obtain ⟨y, hy⟩ : ∃ y, t.word[p + 1]? = some y := ⟨_, List.getElem?_eq_getElem hlt⟩
      obtain ⟨x, hx⟩ : ∃ x, t.word[p]? = some x :=
        ⟨_, List.getElem?_eq_getElem ((Nat.lt_succ_self p).trans hlt)⟩
      have hxy' : x ≠ none ∨ y ≠ none := by
        by_contra hc
        simp only [not_or, ne_eq, not_not] at hc
        exact hxy (hc.1 ▸ hx) (hc.2 ▸ hy)
      simp only [m, hq]
      exact crossPos_smul_passBack_far (Multiset.toFinsupp_toMultiset _) hN hQ h₁ hcap rfl
        h₂ hord rfl rfl
        (hgap t).1 (hgap t).2 hpq hpl hx hy hxy' (hθ t).1 (hval t) (hq ▸ hval (t.swapPos p))
  · obtain ⟨hq, -, -⟩ := redPos_swapPos_right t r hi
    rw [show capContent C w (lam ∘ ⇑τ⁻¹) j' = capContent C w lam j from add_left_cancel hM,
      capScalar_congr (add_left_cancel hM) i]
    simp only [m, hq]
    exact crossPos_smul_passBack_right (Multiset.toFinsupp_toMultiset _) hN hQ h₁ hcap rfl h₂ 
      hord rfl rfl (hgap t).2 (getElem?_redPos t r) hi (hθ t).1 (hval t) (hq ▸ hval (t.swapPos _))
  · obtain ⟨hq, -, -⟩ := redPos_swapPos_left t r hp hi
    rw [show capContent C w (lam ∘ ⇑τ⁻¹) j' = capContent C w lam j from add_left_cancel hM,
      capScalar_congr (add_left_cancel hM) i]
    obtain ⟨hθ₁, -, -, -⟩ := hθ t
    obtain ⟨hθ₁', -, -, -⟩ := hθ (t.swapPos p)
    have hv := hval t
    have hv' := hval (t.swapPos p)
    have hc := (hgap t).2
    have hr := getElem?_redPos t r
    simp only [← hp] at hθ₁ hv hc hr
    simp only [hq] at hθ₁' hv'
    simp only [m, hq, ← hp]
    exact crossPos_smul_passBack_left (Multiset.toFinsupp_toMultiset _) hN hQ h₁ hcap rfl h₂
      hord rfl rfl hc hi hr hθ₁ hv hθ₁' hv'

end FloerLinks.Webster.CupMiddle

end
