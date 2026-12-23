import Canon.FoamCategories.Webster.Proofs.CupFirst.BoxTor
import Canon.FoamCategories.Webster.Proofs.CupFirst.CrossedPartProjective
import Canon.FoamCategories.Webster.Proofs.CapModules
import Canon.Lemmas.FloerLinks.Webster.Moves.ExchangeReflection
import Canon.Lemmas.FloerLinks.Webster.Moves.PairSlides

/-!
# The part of a cap on the second pair at the box of the first pair is projective

If a cup at the first place slides over two red strands, its product with their crossings is the
cup on the second pair, and the cap on this pair is the reflection of that cup. The reflection
keeps the box of the first pair, so the part of the cap at this box is projective over its
algebra. So a cup on the first pair has no higher `Tor` with a cap on the second.

## Main statements

* `FloerLinks.Webster.CupFirst.projective_capBimodule_pairPlace`: the part of the cap.
* `FloerLinks.Webster.CupFirst.isTorAcyclic_cupBimodule_capBimodule`: no higher `Tor`.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster.CupFirst

open FoamCat.Webster KLR KLR.CupCap QuantumGroup MulOpposite CategoryTheory
open scoped Classical

variable {I : Type u} [Fintype I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [NeZero D] [Fact (IsParameterPolynomials C Q)]
  {w : List I}

omit [Fintype I] [NeZero D] in
/-- Projectivity of a part passes from what is isomorphic to a cup to the cap, at maps that
commute with the reflection. -/
theorem projective_restrictedPart_capBimodule {l : ℕ} {R : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)}
    {ls : Fin l → I → ℕ} {ν μ μ' : Multiset I} (e : R ∘ gapSkip j = ls)
    (h : ν + capContent C w R j = μ) (h' : ν + capContent C w R j = μ')
    {B : Type max u v} [Ring B] (σ : B ≃+* Bᵐᵒᵖ) (φ : B →ₙ+* TensorProductAlgebra Q R μ)
    (hφ : ∀ b, TensorProductAlgebra.flip Q R (φ b) = φ (σ b).unop)
    (χ : B →ₙ+* TensorProductAlgebra Q R μ')
    (hχ : ∀ b, χ b = ((h.symm.trans h') ▸ φ b : TensorProductAlgebra Q R μ'))
    (P : RightGradedModuleCat.GradedBimodule (grading C Q D ls ν) (grading C Q D R μ') ℤ)
    (i : P ≅ castBimodule e rfl rfl h' (cupBimodule C Q D w R j ν))
    [Module.Projective Bᵐᵒᵖ (restrictedPart (NonUnitalRingHom.op χ) P.carrier)] :
    Module.Projective B (restrictedPart φ
      (castBimodule rfl h rfl rfl (capBimodule C Q D w R j ν)).carrier) := by
  subst e h h'
  obtain rfl : χ = φ := NonUnitalRingHom.ext hχ
  obtain ⟨r, -, hr, -⟩ := isReflection_cup_cap (C := C) (Q := Q) (D := D) w R j ν
  refine projective_restrictedPart_of_semilinear (φ := NonUnitalRingHom.op χ) (N := P.carrier)
    (flipRingEquiv Q R).symm σ.symm (fun b => ?_)
    ((rightLinearEquivOfIso i).toAddEquiv.trans r) fun a x => ?_
  · show TensorProductAlgebra.flip Q R (χ b.unop) = χ (σ.symm b)
    conv_lhs => rw [← σ.apply_symm_apply b]
    rw [← hφ, TensorProductAlgebra.flip_flip]
  · show r (rightLinearEquivOfIso i (a • x)) = _
    rw [map_smul]
    exact hr a.unop _

variable {m : ℕ}

/-- The crossings that exchange the first two pairs are a permutation that a cup at the first
place slides along. -/
theorem exists_pairExchange (hS : HasSlidingArcs C Q w D) (hP : HasReducedProducts k Q) :
    ∃ τ : Equiv.Perm (Fin (m + 2 + 2)),
      (∀ x : Fin (m + 2 + 2), (τ x : ℕ) =
        if (x : ℕ) < 2 then (x : ℕ) + 2 else if (x : ℕ) < 4 then (x : ℕ) - 2 else x) ∧
      (∀ x : Fin (m + 2 + 2), (τ⁻¹ x : ℕ) =
        if (x : ℕ) < 2 then (x : ℕ) + 2 else if (x : ℕ) < 4 then (x : ℕ) - 2 else x) ∧
      ∀ lam : Fin (m + 2 + 2) → I → ℕ,
        lam (0 : Fin (m + 2 + 1)).succ = dualWeight C w (lam (0 : Fin (m + 2 + 1)).castSucc) →
        IsSlidingCup C Q w D lam 0 (pairPlace m) τ := by
  obtain ⟨a, ha⟩ : ∃ a : Fin (m + 4 - 1), (a : ℕ) = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin (m + 4 - 1), (b : ℕ) = 1 := ⟨⟨1, by omega⟩, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : Fin (m + 4 - 1), (c : ℕ) = 2 := ⟨⟨2, by omega⟩, rfl⟩
  have hv : ∀ (i : Fin (m + 4 - 1)) (z : Fin (m + 4)), ((crossingPerm i z : Fin (m + 4)) : ℕ) =
      if (z : ℕ) = i then (i : ℕ) + 1 else if (z : ℕ) = i + 1 then (i : ℕ) else z :=
    fun i z => crossingPerm_inv_val i z
  have key : ∀ x : Fin (m + 4),
      ((crossingPerm b * crossingPerm c * (crossingPerm a * crossingPerm b)) x).val =
        (if (x : ℕ) < 2 then (x : ℕ) + 2 else if (x : ℕ) < 4 then (x : ℕ) - 2 else x) ∧
      ((crossingPerm b * crossingPerm c * (crossingPerm a * crossingPerm b))⁻¹ x).val =
        (if (x : ℕ) < 2 then (x : ℕ) + 2 else if (x : ℕ) < 4 then (x : ℕ) - 2 else x) := by
    intro x
    rw [mul_inv_rev, mul_inv_rev, mul_inv_rev]
    simp only [Equiv.Perm.mul_apply]
    rcases (show (x : ℕ) = 0 ∨ (x : ℕ) = 1 ∨ (x : ℕ) = 2 ∨ (x : ℕ) = 3 ∨ 4 ≤ (x : ℕ) by omega)
      with h | h | h | h | h
    iterate 4 simp [hv, ha, hb, hc, h]
    simp [hv, ha, hb, hc, show (x : ℕ) ≠ 0 by omega, show (x : ℕ) ≠ 1 by omega,
      show (x : ℕ) ≠ 2 by omega, show (x : ℕ) ≠ 3 by omega, show ¬(x : ℕ) < 2 by omega,
      show ¬(x : ℕ) < 4 by omega]
  exact ⟨crossingPerm b * crossingPerm c * (crossingPerm a * crossingPerm b),
    fun x => (key x).1, fun x => (key x).2,
    fun lam h => isSlidingCup_pair (l := m) hS hP rfl rfl ha hb hc h⟩

variable {R : Fin (m + 2 + 2) → I → ℕ} {ν ν' : Multiset I}

/-- A row with a dual pair at the third place is the row below the crossings of two pairs above
which a cup at the first place becomes the cup of that pair. -/
theorem exists_crossedCup_row (hS : HasSlidingArcs C Q w D) (hP : HasReducedProducts k Q)
    (h₂ : R (pairPlace m).succ = dualWeight C w (R (pairPlace m).castSucc)) :
    ∃ (τ : Equiv.Perm (Fin (m + 2 + 2))) (lam : Fin (m + 2 + 2) → I → ℕ), R = lam ∘ ⇑τ⁻¹ ∧
      τ⁻¹ 0 = (pairPlace m).castSucc ∧ τ⁻¹ 1 = (pairPlace m).succ ∧
      (∀ c, τ⁻¹ (gapSkip (0 : Fin (m + 2 + 1)) c) = gapSkip (pairPlace m) c) ∧
      τ 0 < τ 1 ∧ StrictMono (fun c => τ (gapSkip (0 : Fin (m + 2 + 1)) c)) ∧
      lam (0 : Fin (m + 2 + 1)).succ = dualWeight C w (lam (0 : Fin (m + 2 + 1)).castSucc) ∧
      ∃ (e : (lam ∘ ⇑τ⁻¹) ∘ gapSkip (pairPlace m) = lam ∘ gapSkip (0 : Fin (m + 2 + 1)))
        (hμ : lam (0 : Fin (m + 2 + 1)).castSucc = (lam ∘ ⇑τ⁻¹) (pairPlace m).castSucc),
        ∀ ν : Multiset I, Nonempty (crossedCup C Q D w lam ν τ ≅
          castBimodule e rfl rfl (congrArg (fun μ => ν + content C w μ) hμ.symm)
            (cupBimodule C Q D w (lam ∘ ⇑τ⁻¹) (pairPlace m) ν)) := by
  obtain ⟨τ, hτ, hτ', hslide⟩ := exists_pairExchange (m := m) hS hP
  have hfix : ∀ c : Fin (m + 2), τ⁻¹ (gapSkip (0 : Fin (m + 2 + 1)) c) =
      gapSkip (pairPlace m) c := fun c => Fin.ext (by
    rw [hτ', gapSkip_val, gapSkip_val]
    simp only [Fin.val_zero, Nat.not_lt_zero, if_false]
    split_ifs <;> omega)
  have hfix' : ∀ c : Fin (m + 2), τ⁻¹ (gapSkip (pairPlace m) c) =
      gapSkip (0 : Fin (m + 2 + 1)) c := fun c => Fin.ext (by
    rw [hτ', gapSkip_val, gapSkip_val]
    simp only [Fin.val_zero, Nat.not_lt_zero, if_false]
    split_ifs <;> omega)
  have h0 : τ⁻¹ (0 : Fin (m + 2 + 2)) = (pairPlace m).castSucc := Fin.ext (by rw [hτ']; rfl)
  have h1 : τ⁻¹ (1 : Fin (m + 2 + 2)) = (pairPlace m).succ := Fin.ext (by rw [hτ']; rfl)
  have h2 : τ⁻¹ (pairPlace m).castSucc = (0 : Fin (m + 2 + 1)).castSucc :=
    Fin.ext (by rw [hτ']; rfl)
  have h3 : τ⁻¹ (pairPlace m).succ = (0 : Fin (m + 2 + 1)).succ := Fin.ext (by rw [hτ']; rfl)
  have hbox : τ 0 < τ 1 := by rw [Fin.lt_def, hτ, hτ]; simp
  have hrest : StrictMono fun c => τ (gapSkip (0 : Fin (m + 2 + 1)) c) := fun c d hcd => by
    rw [Fin.lt_def, hτ, hτ, gapSkip_val, gapSkip_val]
    simp only [Fin.val_zero, Nat.not_lt_zero, if_false]
    rw [Fin.lt_def] at hcd
    split_ifs <;> omega
  obtain ⟨lam, rfl⟩ : ∃ lam : Fin (m + 2 + 2) → I → ℕ, R = lam ∘ ⇑τ⁻¹ :=
    ⟨R ∘ ⇑τ, funext fun x => (congrArg R (τ.apply_symm_apply x)).symm⟩
  simp only [Function.comp_apply, h2, h3] at h₂
  have hμ : lam (0 : Fin (m + 2 + 1)).castSucc = (lam ∘ ⇑τ⁻¹) (pairPlace m).castSucc :=
    (congrArg lam h2).symm
  have e : lam ∘ gapSkip (0 : Fin (m + 2 + 1)) = (lam ∘ ⇑τ⁻¹) ∘ gapSkip (pairPlace m) :=
    funext fun c => (congrArg lam (hfix' c)).symm
  exact ⟨τ, lam, rfl, h0, h1, hfix, hbox, hrest, h₂, e.symm, hμ,
    fun ν => (hslide lam h₂ e hμ ν).2⟩

/-- **The part of the cap on the second pair at the box of the first pair is projective.** -/
theorem projective_capBimodule_pairPlace (hw : C.IsLongestWord w)
    (hS : HasSlidingArcs C Q w D) (hP : HasReducedProducts k Q)
    (h₂ : R (pairPlace m).succ = dualWeight C w (R (pairPlace m).castSucc))
    (eν : ν' + capContent C w R (pairPlace m) = ν + capContent C w R (0 : Fin (m + 2 + 1))) :
    Module.Projective
      (Block C Q w (R (0 : Fin (m + 2 + 1)).castSucc) (R (0 : Fin (m + 2 + 1)).succ))
      (restrictedPart (↑(boxBelow C Q w R ν) :
          Block C Q w (R (0 : Fin (m + 2 + 1)).castSucc) (R (0 : Fin (m + 2 + 1)).succ) →ₙ+*
            TensorProductAlgebra Q R (ν + capContent C w R (0 : Fin (m + 2 + 1))))
        (castBimodule rfl eν rfl rfl (capBimodule C Q D w R (pairPlace m) ν')).carrier) := by
  obtain ⟨τ, lam, rfl, h0, h1, hfix, hbox, hrest, h₂, e, hμ, hiso⟩ :=
    exists_crossedCup_row hS hP h₂
  obtain ⟨i⟩ := hiso ν'
  have hN := eν.symm.trans (congrArg (fun μ => ν' + content C w μ) hμ.symm)
  obtain ⟨χ, hχ⟩ := exists_ringHom_cast (Q := Q) (ls := lam ∘ ⇑τ⁻¹) hN
    (↑(boxBelow C Q w (lam ∘ ⇑τ⁻¹) ν) :
      Block C Q w ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).castSucc)
        ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).succ) →ₙ+*
          TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹)
            (ν + capContent C w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1))))
  have := projective_crossedCup_boxBelow (D := D)
    (hasCapModules_of_isLongestWord C Q D w lam 0 hw h₂ ν') h0 h1 hfix hbox hrest hN χ hχ
  exact projective_restrictedPart_capBimodule e eν _
    (flipRingEquiv Q (capPair (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)))) _ flip_boxBelow χ hχ _ i

/-- **A cup on the first pair has no higher `Tor` with a cap on the second.** -/
theorem isTorAcyclic_cupBimodule_capBimodule (hw : C.IsLongestWord w)
    (hS : HasSlidingArcs C Q w D) (hP : HasReducedProducts k Q)
    (h₀ : R (0 : Fin (m + 2 + 1)).succ = dualWeight C w (R (0 : Fin (m + 2 + 1)).castSucc))
    (h₂ : R (pairPlace m).succ = dualWeight C w (R (pairPlace m).castSucc))
    (eν : ν' + capContent C w R (pairPlace m) = ν + capContent C w R (0 : Fin (m + 2 + 1))) :
    IsTorAcyclic (TensorProductAlgebra Q R (ν + capContent C w R (0 : Fin (m + 2 + 1))))
      (cupBimodule C Q D w R (0 : Fin (m + 2 + 1)) ν).carrier
      (castBimodule rfl eν rfl rfl (capBimodule C Q D w R (pairPlace m) ν')).carrier :=
  isTorAcyclic_cupBimodule_zero (hasCapModules_of_isLongestWord C Q D w R 0 hw h₀ ν)
    (projective_capBimodule_pairPlace hw hS hP h₂ eν)

end FloerLinks.Webster.CupFirst

end
