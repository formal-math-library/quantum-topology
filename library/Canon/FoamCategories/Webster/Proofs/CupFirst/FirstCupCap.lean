/-
A cup at the first place exchanges with a cap beside it.
-/
import Canon.FoamCategories.Webster.Proofs.CupFirst.CupCapMap
import Canon.FoamCategories.Webster.Proofs.CupFirst.ExchangeBijective
import Canon.FoamCategories.Webster.Proofs.CupFirst.ExchangeGeneratorDegree
import Canon.FoamCategories.Webster.Proofs.TargetInputs

/-!
# A cup at the first place and a cap beside it exchange

A cup at the first place followed by a cap on the next pair is the cap there followed by the cup.
The cap is the reflection of the cup above the crossings of the two pairs, so the two products of
bimodules are isomorphic by the map that carries the generators to the class in front and the
units carried past the box (Webster, proof of Theorem 8.6).

## Main statements

* `FloerLinks.Webster.CupFirst.productsAgree_cupBimodule_capBimodule`: the bimodules agree.
* `FloerLinks.Webster.hasFirstCupCap`: the move.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup MulOpposite CategoryTheory
open RightGradedModuleCat RightGradedModuleCat.GradedBimodule
open KLR.StendhalTriple
open FloerLinks.Webster.RedKLR
open scoped TensorProduct Classical

attribute [local instance high] instBEqOfDecidableEq

namespace CupFirst

variable {I : Type u} [Fintype I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [NeZero D] [Fact (IsParameterPolynomials C Q)]
  {w : List I} {m : ℕ}

omit [Fintype I] [NeZero D] [Fact (IsParameterPolynomials C Q)] in
/-- No higher `Tor` is read for an equal row below. -/
theorem isTorAcyclic_castBimodule_below {l₀ l l' : ℕ} {a₀ : Fin l₀ → I → ℕ} {a : Fin l → I → ℕ}
    {b b' : Fin l' → I → ℕ} {α₀ α α' β : Multiset I} (eν : α = α') (e : b = b')
    (G : GradedBimodule (grading C Q D a₀ α₀) (grading C Q D a α') ℤ)
    (P : GradedBimodule (grading C Q D a α) (grading C Q D b β) ℤ)
    (h : IsTorAcyclic (TensorProductAlgebra Q a α') G.carrier
      (castBimodule rfl eν rfl rfl P).carrier) :
    IsTorAcyclic (TensorProductAlgebra Q a α') G.carrier
      (castBimodule rfl eν e rfl P).carrier := by
  subst e
  exact h

/-- A cup on the first pair and a cap on the second have the products of the cap and the cup that
remain, on the row below the crossings of the pairs. -/
theorem productsAgree_crossedRow (hD : (D : ℤ) = C.index) (hw : C.IsLongestWord w)
    (hS : HasSlidingArcs C Q w D) (hP : HasReducedProducts k Q)
    {lam : Fin (m + 2 + 2) → I → ℕ} {τ : Equiv.Perm (Fin (m + 2 + 2))}
    (h₀ : (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).succ =
      dualWeight C w ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).castSucc))
    (h₂ : (lam ∘ ⇑τ⁻¹) (pairPlace m).succ =
      dualWeight C w ((lam ∘ ⇑τ⁻¹) (pairPlace m).castSucc))
    (hl : lam (0 : Fin (m + 2 + 1)).succ = dualWeight C w (lam (0 : Fin (m + 2 + 1)).castSucc))
    (hτb : τ⁻¹ 0 = (pairPlace m).castSucc) (hτb' : τ⁻¹ 1 = (pairPlace m).succ)
    (hτr : ∀ c, τ⁻¹ (gapSkip (0 : Fin (m + 2 + 1)) c) = gapSkip (pairPlace m) c)
    (hbox : τ 0 < τ 1) (hrest : StrictMono fun c => τ (gapSkip (0 : Fin (m + 2 + 1)) c))
    (e₁ : (lam ∘ ⇑τ⁻¹) ∘ gapSkip (pairPlace m) = lam ∘ gapSkip (0 : Fin (m + 2 + 1)))
    (hμ₁ : lam (0 : Fin (m + 2 + 1)).castSucc = (lam ∘ ⇑τ⁻¹) (pairPlace m).castSucc)
    (hiso : ∀ ν : Multiset I, Nonempty (crossedCup C Q D w lam ν τ ≅
      castBimodule e₁ rfl rfl (congrArg (fun μ => ν + content C w μ) hμ₁.symm)
        (cupBimodule C Q D w (lam ∘ ⇑τ⁻¹) (pairPlace m) ν)))
    (μ : Multiset I)
    (eν : μ + capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)) +
        capContent C w (lam ∘ ⇑τ⁻¹) (pairPlace m) =
      μ + capContent C w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)) +
        capContent C w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)))
    (e : (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) ∘ gapSkip (0 : Fin (m + 1)) =
      ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) ∘ gapSkip (0 : Fin (m + 1))) :
    ProductsAgree
      (cupBimodule C Q D w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1))
        (μ + capContent C w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1))))
      (castBimodule rfl eν e₁ rfl (capBimodule C Q D w (lam ∘ ⇑τ⁻¹) (pairPlace m)
        (μ + capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)))))
      (capBimodule C Q D w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)) μ)
      (castBimodule e rfl rfl rfl
        (cupBimodule C Q D w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)) μ)) := by
  have hQ : IsParameterPolynomials C Q := Fact.out
  have hv : ∀ c : Fin (m + 2), (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) c =
      (lam ∘ ⇑τ⁻¹) (gapSkip (pairPlace m) c) := fun c => (congrFun e₁ c).symm
  have hdual₂ : (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)).succ = dualWeight C w
      ((lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)).castSucc) := by
    rw [hv, hv]
    convert h₀ using 4 <;> exact Fin.ext (by rw [gapSkip_val]; rfl)
  have hdual₀ : ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)).succ =
      dualWeight C w
        (((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)).castSucc) := by
    show (lam ∘ ⇑τ⁻¹) (gapSkip (0 : Fin (m + 2 + 1)) (0 : Fin (m + 1)).succ) = dualWeight C w
      ((lam ∘ ⇑τ⁻¹) (gapSkip (0 : Fin (m + 2 + 1)) (0 : Fin (m + 1)).castSucc))
    convert h₂ using 4 <;> exact Fin.ext (by rw [gapSkip_val]; rfl)
  have hmod₂ := hasCapModules_of_isLongestWord C Q D w
    (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) 0 hw hdual₂ μ
  refine ⟨isTorAcyclic_castBimodule_below eν e₁ _ _
    (isTorAcyclic_cupBimodule_capBimodule hw hS hP h₀ h₂ eν), ?_, ?_⟩
  · exact isTorAcyclic_castBimodule_of_projective _ _ _ _
      (projective_cupBimodule_zero rfl hmod₂)
  obtain ⟨i⟩ := hiso (μ + capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)))
  have hν' : μ + capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)) +
      capContent C w (lam ∘ ⇑τ⁻¹) (pairPlace m) =
        μ + capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)) +
          capContent C w lam (0 : Fin (m + 2 + 1)) := by
    unfold capContent
    rw [hμ₁]
  have hN : μ + capContent C w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)) +
      capContent C w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)) =
        μ + capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)) +
          capContent C w lam (0 : Fin (m + 2 + 1)) := eν.symm.trans hν'
  have hX := exists_capReflection_of_row e₁ eν hν' hN i
  have hH := exists_castBimodule_addEquiv e rfl
    (cupBimodule C Q D w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)) μ)
  revert hX hH
  generalize castBimodule rfl eν e₁ rfl (capBimodule C Q D w (lam ∘ ⇑τ⁻¹) (pairPlace m)
    (μ + capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)))) = X
  generalize castBimodule e rfl rfl rfl
    (cupBimodule C Q D w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)) μ) = H
  intro hX hH
  obtain ⟨r, hr⟩ := hX
  obtain ⟨φ, hφ⟩ := hH
  have hg₂ : capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)) =
      capContent C w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)) := by
    unfold capContent
    rw [hv]
    congr 2
  have hν₂ : Finsupp.toMultiset (Multiset.toFinsupp μ +
      Multiset.toFinsupp (capContent C w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)))) =
      μ + capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)) := by
    rw [map_add, Multiset.toFinsupp_toMultiset, Multiset.toFinsupp_toMultiset, hg₂]
  have hdeg := frontPairClass_exchangeTail_boxJoin_mem_deg (μr := Multiset.toFinsupp μ) hQ hν₂
    (Multiset.toFinsupp_toMultiset (capContent C w lam (0 : Fin (m + 2 + 1)))) hτb hτb' hτr hD hw hl
  refine (exists_exchangeHom hQ (Multiset.toFinsupp_toMultiset _) hτb hτb' hτr
    (Multiset.toFinsupp_toMultiset μ) hν₂ (Multiset.toFinsupp_toMultiset _) hN hbox hrest
    (hasCapModules_of_isLongestWord C Q D w lam 0 hw hl _)
    (hasCapModules_of_isLongestWord C Q D w _ 0 hw hdual₀ μ) hmod₂ e φ hφ.1 hφ.2.1 hφ.2.2
    r hr.2.1 hr.1 ((hr.2.2 _ _).1 hdeg)).elim
    fun f hf => ?_
  exact ⟨(isoOfBijective f (bijective_exchangeHom hQ (Multiset.toFinsupp_toMultiset _)
    (Multiset.toFinsupp_toMultiset _) hτb hτb' hτr (Multiset.toFinsupp_toMultiset μ) hν₂ hN hbox
    hrest (hasCapModules_of_isLongestWord C Q D w lam 0 hw hl _)
    (hasCapModules_of_isLongestWord C Q D w (lam ∘ ⇑τ⁻¹) 0 hw h₀ _)
    (hasCapModules_of_isLongestWord C Q D w _ 0 hw hdual₀ μ) hmod₂ e φ hφ.1 hφ.2.1
    r hr.2.1 hr.1 f hf)).symm⟩

/-- **A cup on the first pair and a cap on the second have the products of the cap and the cup
that remain.** -/
theorem productsAgree_cupBimodule_capBimodule (hD : (D : ℤ) = C.index) (hw : C.IsLongestWord w)
    (hS : HasSlidingArcs C Q w D) (hP : HasReducedProducts k Q) {R : Fin (m + 2 + 2) → I → ℕ}
    (h₀ : R (0 : Fin (m + 2 + 1)).succ = dualWeight C w (R (0 : Fin (m + 2 + 1)).castSucc))
    (h₂ : R (pairPlace m).succ = dualWeight C w (R (pairPlace m).castSucc))
    {ν ν' : Multiset I}
    (eν : ν' + capContent C w R (pairPlace m) = ν + capContent C w R (0 : Fin (m + 2 + 1)))
    (e : (R ∘ gapSkip (pairPlace m)) ∘ gapSkip (0 : Fin (m + 1)) =
      (R ∘ gapSkip (0 : Fin (m + 2 + 1))) ∘ gapSkip (0 : Fin (m + 1))) (μ : Multiset I)
    (eμ : μ + capContent C w (R ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)) = ν)
    (eμ' : μ + capContent C w (R ∘ gapSkip (pairPlace m)) (0 : Fin (m + 1)) = ν') :
    ProductsAgree (cupBimodule C Q D w R (0 : Fin (m + 2 + 1)) ν)
      (castBimodule rfl eν rfl rfl (capBimodule C Q D w R (pairPlace m) ν'))
      (castBimodule rfl eμ rfl rfl
        (capBimodule C Q D w (R ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)) μ))
      (castBimodule e rfl rfl eμ'
        (cupBimodule C Q D w (R ∘ gapSkip (pairPlace m)) (0 : Fin (m + 1)) μ)) := by
  obtain ⟨τ, lam, rfl, hτb, hτb', hτr, hbox, hrest, hl, e₁, hμ₁, hiso⟩ :=
    exists_crossedCup_row (C := C) (Q := Q) (D := D) (w := w) hS hP h₂
  subst eμ
  refine productsAgree_of_row e₁ (fun eν eμ e => ?_) ν' eν rfl eμ' e
  exact productsAgree_crossedRow hD hw hS hP h₀ h₂ hl hτb hτb' hτr hbox hrest e₁ hμ₁ hiso μ eν e

end CupFirst

set_option maxHeartbeats 1000000 in
-- the substitution of the places rechecks the actions of the casted bimodules
open CupFirst in
/-- **A cup at the first place exchanges with a cap at the first place beside it**, in finite
type. -/
theorem hasFirstCupCap {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v}
    [Field k] {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)]
    {w : List I} {D : ℕ} [NeZero D] (hC : C.IsFiniteType) (hw : C.IsLongestWord w)
    (hD : (D : ℤ) = C.index) : HasFirstCupCap C k Q w D := by
  obtain rfl : ‹DecidableEq I› = Classical.decEq I := Subsingleton.elim _ _
  have hP : HasReducedProducts k Q :=
    hasReducedProducts (Fact.out (p := IsParameterPolynomials C Q))
  have hS : HasSlidingArcs C Q w D :=
    hasSlidingArcs_of_steps hP (hasSlideSteps hD hw) (hasEndAcyclicity hw)
  intro n r
  refine hasFirstCupCap_of_exchange
    (hasUpperResolutions_of_isFiniteType (C := C) (Q := Q) (D := D) hC) hw
    (fun {l} R i j i₀ j₀ hi hj hi₀ hj₀ => ?_) r
  obtain rfl : i = 0 := Fin.ext hi
  obtain rfl : j = pairPlace l := Fin.ext hj
  obtain rfl : i₀ = 0 := Fin.ext hi₀
  obtain rfl : j₀ = 0 := Fin.ext hj₀
  intro h₀ h₂ e ν ν' eν
  exact ⟨isTorAcyclic_cupBimodule_capBimodule hw hS hP h₀ h₂ eν,
    subsingleton_prodBimodule_cupBimodule_capBimodule hw hS hP h₀ h₂ eν,
    fun μ eμ eμ' => productsAgree_cupBimodule_capBimodule hD hw hS hP h₀ h₂ eν e μ eμ eμ'⟩

end FloerLinks.Webster

end
