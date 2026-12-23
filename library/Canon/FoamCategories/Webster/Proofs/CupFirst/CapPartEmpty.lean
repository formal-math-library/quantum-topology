import Canon.FoamCategories.Webster.Proofs.CupFirst.CapPartProjective

/-!
# A cap on the second pair and a cup on the first whose strands cannot hold both

If the strands behind a cup on the first pair cannot hold the box of the cap on the second pair,
the part of the cap at the box of the first pair is zero, so the cup times the cap is zero.

## Main statements

* `FloerLinks.Webster.CupFirst.subsingleton_prodBimodule_cupBimodule_capBimodule`: the product.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster.CupFirst

open FoamCat.Webster KLR KLR.CupCap QuantumGroup MulOpposite CategoryTheory BalancedTensorProduct
open scoped Classical

/-- A product with a zero module on the right is zero. -/
theorem subsingleton_balancedTensorProduct_right (A : Type u) [Ring A] (M : Type u)
    [AddCommGroup M] [Module Aᵐᵒᵖ M] (N : Type u) [AddCommGroup N] [Module A N] [Subsingleton N] :
    Subsingleton (BalancedTensorProduct A M N) :=
  subsingleton_of_forall_eq 0 fun z => by
    induction z using tmul_induction with
    | zero => rfl
    | add a b ha hb => rw [ha, hb, add_zero]
    | tmul a x => rw [Subsingleton.elim x 0, map_zero]

variable {I : Type u} [Fintype I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [NeZero D] [Fact (IsParameterPolynomials C Q)]
  {w : List I}

omit [Fintype I] [NeZero D] in
/-- What vanishes when fixed above a cup vanishes when fixed below its cap. -/
theorem eq_zero_of_smul_capBimodule {l : ℕ} {R : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)}
    {ls : Fin l → I → ℕ} {ν μ μ' : Multiset I} (e : R ∘ gapSkip j = ls)
    (h : ν + capContent C w R j = μ) (h' : ν + capContent C w R j = μ')
    (a : TensorProductAlgebra Q R μ) (ha : TensorProductAlgebra.flip Q R a = a)
    (P : RightGradedModuleCat.GradedBimodule (grading C Q D ls ν) (grading C Q D R μ') ℤ)
    (i : P ≅ castBimodule e rfl rfl h' (cupBimodule C Q D w R j ν))
    (hP : ∀ x : P.carrier,
      op ((h.symm.trans h') ▸ a : TensorProductAlgebra Q R μ') • x = x → x = 0)
    (x : (castBimodule rfl h rfl rfl (capBimodule C Q D w R j ν)).carrier) (hx : a • x = x) :
    x = 0 := by
  subst e h h'
  revert x
  show ∀ x : (capBimodule C Q D w R j ν).carrier, a • x = x → x = 0
  intro x hx
  obtain ⟨r, -, hr, -⟩ := isReflection_cup_cap (C := C) (Q := Q) (D := D) w R j ν
  let E : P.carrier ≃+ (capBimodule C Q D w R j ν).carrier :=
    (rightLinearEquivOfIso i).toAddEquiv.trans r
  have hE : ∀ y, E (op a • y) = a • E y := fun y => by
    show r (rightLinearEquivOfIso i (op a • y)) = _
    rw [map_smul]
    exact (hr a _).trans (congrArg (· • E y) ha)
  have h0 := hP (E.symm x) (E.injective (by rw [hE, E.apply_symm_apply]; exact hx))
  rw [← E.apply_symm_apply x, h0, map_zero]

variable {m : ℕ} {lam : Fin (m + 2 + 2) → I → ℕ} {τ : Equiv.Perm (Fin (m + 2 + 2))}
  {ν ν' : Multiset I}

attribute [local instance] instModuleCrossedCup

/-- If the strands behind the pair below cannot hold the box of the cup, the part at the box of
this pair is zero. -/
theorem eq_zero_of_op_boxBelow_one_smul (hmod : HasCapModules C Q D w lam 0 ν)
    (hτb : τ⁻¹ 0 = (pairPlace m).castSucc) (hτb' : τ⁻¹ 1 = (pairPlace m).succ)
    (hτr : ∀ c, τ⁻¹ (gapSkip (0 : Fin (m + 2 + 1)) c) = gapSkip (pairPlace m) c)
    (hbox : τ 0 < τ 1) (hrest : StrictMono fun c => τ (gapSkip (0 : Fin (m + 2 + 1)) c))
    (hN : ν' + capContent C w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)) =
      ν + capContent C w lam (0 : Fin (m + 2 + 1)))
    (hlt : ¬capContent C w lam (0 : Fin (m + 2 + 1)) ≤ ν')
    {x : (crossedCup C Q D w lam ν τ).carrier}
    (hx : op (hN ▸ boxBelow C Q w (lam ∘ ⇑τ⁻¹) ν' 1 :
      TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹) (ν + capContent C w lam (0 : Fin (m + 2 + 1)))) • x = x) :
    x = 0 := by
  rw [boxBelow_apply, sum_cast_content, Finset.op_sum, Finset.sum_smul] at hx
  rw [← hx]
  refine Finset.sum_eq_zero fun t _ =>
    eq_zero_of_op_placedBox_one_smul hmod hbox hrest hτb hτb' hτr le_rfl hN hlt t ?_
  rw [← mul_smul, ← op_mul, mul_cast_content hN, ← map_mul, one_mul]

/-- The part of the cap at the box of the first pair is then zero. -/
theorem subsingleton_capPart (hmod : HasCapModules C Q D w lam 0 ν')
    (hτb : τ⁻¹ 0 = (pairPlace m).castSucc) (hτb' : τ⁻¹ 1 = (pairPlace m).succ)
    (hτr : ∀ c, τ⁻¹ (gapSkip (0 : Fin (m + 2 + 1)) c) = gapSkip (pairPlace m) c)
    (hbox : τ 0 < τ 1) (hrest : StrictMono fun c => τ (gapSkip (0 : Fin (m + 2 + 1)) c))
    (e : (lam ∘ ⇑τ⁻¹) ∘ gapSkip (pairPlace m) = lam ∘ gapSkip (0 : Fin (m + 2 + 1)))
    (hμ : lam (0 : Fin (m + 2 + 1)).castSucc = (lam ∘ ⇑τ⁻¹) (pairPlace m).castSucc)
    (eν : ν' + capContent C w (lam ∘ ⇑τ⁻¹) (pairPlace m) =
      ν + capContent C w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)))
    (hlt : ¬capContent C w lam (0 : Fin (m + 2 + 1)) ≤ ν)
    (i : crossedCup C Q D w lam ν' τ ≅ castBimodule e rfl rfl
      (congrArg (fun μ => ν' + content C w μ) hμ.symm)
      (cupBimodule C Q D w (lam ∘ ⇑τ⁻¹) (pairPlace m) ν')) :
    Subsingleton (restrictedPart (↑(boxBelow C Q w (lam ∘ ⇑τ⁻¹) ν) :
      Block C Q w ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).castSucc)
        ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).succ) →ₙ+*
          TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹)
            (ν + capContent C w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1))))
      (castBimodule rfl eν rfl rfl
        (capBimodule C Q D w (lam ∘ ⇑τ⁻¹) (pairPlace m) ν')).carrier) := by
  have hflip : TensorProductAlgebra.flip Q (lam ∘ ⇑τ⁻¹) (boxBelow C Q w (lam ∘ ⇑τ⁻¹) ν 1) =
      boxBelow C Q w (lam ∘ ⇑τ⁻¹) ν 1 :=
    (flip_boxBelow 1).trans (congrArg (boxBelow C Q w (lam ∘ ⇑τ⁻¹) ν)
      (congrArg unop (map_one (flipRingEquiv Q (capPair (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)))))))
  have key := eq_zero_of_smul_capBimodule
    (μ' := ν' + capContent C w lam (0 : Fin (m + 2 + 1))) e eν
    (congrArg (fun μ => ν' + content C w μ) hμ.symm) (boxBelow C Q w (lam ∘ ⇑τ⁻¹) ν 1) hflip
    (crossedCup C Q D w lam ν' τ) i
  have hzero := key fun y hy => eq_zero_of_op_boxBelow_one_smul hmod hτb hτb' hτr hbox hrest
    (eν.symm.trans (congrArg (fun μ => ν' + content C w μ) hμ.symm)) hlt hy
  exact ⟨fun x y => Subtype.ext ((hzero x.1 x.2).trans (hzero y.1 y.2).symm)⟩

variable {R : Fin (m + 2 + 2) → I → ℕ}

/-- **A cup on the first pair times a cap on the second is zero if the strands behind the cup
cannot hold the box of the cap.** -/
theorem subsingleton_prodBimodule_cupBimodule_capBimodule (hw : C.IsLongestWord w)
    (hS : HasSlidingArcs C Q w D) (hP : HasReducedProducts k Q)
    (h₀ : R (0 : Fin (m + 2 + 1)).succ = dualWeight C w (R (0 : Fin (m + 2 + 1)).castSucc))
    (h₂ : R (pairPlace m).succ = dualWeight C w (R (pairPlace m).castSucc))
    (eν : ν' + capContent C w R (pairPlace m) = ν + capContent C w R (0 : Fin (m + 2 + 1)))
    (hlt : ¬capContent C w (R ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)) ≤ ν) :
    Subsingleton (prodBimodule (cupBimodule C Q D w R (0 : Fin (m + 2 + 1)) ν)
      (castBimodule rfl eν rfl rfl (capBimodule C Q D w R (pairPlace m) ν'))).carrier := by
  have hmod := hasCapModules_of_isLongestWord C Q D w R 0 hw h₀ ν
  obtain ⟨τ, lam, rfl, h0, h1, hfix, hbox, hrest, h₂, e, hμ, hiso⟩ :=
    exists_crossedCup_row hS hP h₂
  obtain ⟨i⟩ := hiso ν'
  have hlab : ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)).castSucc =
      lam (0 : Fin (m + 2 + 1)).castSucc :=
    (congrArg lam (hfix _)).trans (congrArg lam (Fin.ext (by rw [gapSkip_val]; rfl)))
  have hlt' : ¬capContent C w lam (0 : Fin (m + 2 + 1)) ≤ ν := by
    simp only [capContent] at hlt ⊢
    rwa [hlab] at hlt
  have := subsingleton_capPart (hasCapModules_of_isLongestWord C Q D w lam 0 hw h₂ ν') h0 h1 hfix
    hbox hrest e hμ eν hlt' i
  exact (cupTensorEquiv _ hmod).toEquiv.subsingleton_congr.2
    (subsingleton_balancedTensorProduct_right _ _ _)

end FloerLinks.Webster.CupFirst

end
