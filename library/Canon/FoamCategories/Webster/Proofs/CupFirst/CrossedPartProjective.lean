import Canon.FoamCategories.Webster.Proofs.CupFirst.CrossedEmpty
import Canon.FoamCategories.Webster.Proofs.CupFirst.CrossedProjective

/-!
# The part of a cup above two exchanged pairs at the box of the second pair is projective

The arrangements with the box of the second pair in front give orthogonal idempotents below. At
each of them the part of the product of the cup at the first place with the crossings is projective
over the algebra of this box: it is zero if the other strands cannot hold the box of the cup, and
is decomposed along shuffles otherwise. So the whole part at the box is projective.

## Main statements

* `FloerLinks.Webster.CupFirst.projective_crossedCup_boxBelow`: the part is projective.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster.CupFirst

open FoamCat.Webster KLR KLR.CupCap QuantumGroup MulOpposite
open KLR.StendhalTriple
open scoped Classical

attribute [local instance] instModuleCrossedCup

/-- Reading at an equal content keeps sums. -/
theorem sum_cast_content {I : Type u} {k : Type v} [Field k]
    {Q : I → I → MvPolynomial (Fin 2) k} {n : ℕ} {ls : Fin n → I → ℕ} {ν ν' : Multiset I}
    (h : ν = ν') {ι : Type*} (s : Finset ι) (f : ι → TensorProductAlgebra Q ls ν) :
    (h ▸ ∑ i ∈ s, f i : TensorProductAlgebra Q ls ν') =
      ∑ i ∈ s, (h ▸ f i : TensorProductAlgebra Q ls ν') := by
  subst h
  rfl

/-- Reading at an equal content keeps products. -/
theorem mul_cast_content {I : Type u} {k : Type v} [Field k]
    {Q : I → I → MvPolynomial (Fin 2) k} {n : ℕ} {ls : Fin n → I → ℕ} {ν ν' : Multiset I}
    (h : ν = ν') (a b : TensorProductAlgebra Q ls ν) :
    (h ▸ a : TensorProductAlgebra Q ls ν') * (h ▸ b : TensorProductAlgebra Q ls ν') =
      (h ▸ (a * b) : TensorProductAlgebra Q ls ν') := by
  subst h
  rfl

/-- Reading at an equal content keeps zero. -/
theorem zero_cast_content {I : Type u} {k : Type v} [Field k]
    {Q : I → I → MvPolynomial (Fin 2) k} {n : ℕ} {ls : Fin n → I → ℕ} {ν ν' : Multiset I}
    (h : ν = ν') :
    (h ▸ (0 : TensorProductAlgebra Q ls ν) : TensorProductAlgebra Q ls ν') = 0 := by
  subst h
  rfl

variable {I : Type u} [Fintype I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [NeZero D] [Fact (IsParameterPolynomials C Q)]
  {w : List I} {m : ℕ} {lam : Fin (m + 2 + 2) → I → ℕ} {τ : Equiv.Perm (Fin (m + 2 + 2))}
  {ν ν' : Multiset I}

/-- The part at one arrangement, whether or not it can hold the box of the cup. -/
theorem projective_crossedCup_placed (hmod : HasCapModules C Q D w lam 0 ν)
    (hτb : τ⁻¹ 0 = (pairPlace m).castSucc) (hτb' : τ⁻¹ 1 = (pairPlace m).succ)
    (hτr : ∀ c, τ⁻¹ (gapSkip (0 : Fin (m + 2 + 1)) c) = gapSkip (pairPlace m) c)
    (hbox : τ 0 < τ 1) (hrest : StrictMono fun c => τ (gapSkip (0 : Fin (m + 2 + 1)) c))
    (hN : ν' + capContent C w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)) =
      ν + capContent C w lam (0 : Fin (m + 2 + 1)))
    (t : StendhalTriple ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) ν')
    (φ : Block C Q w ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).castSucc)
        ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).succ) →ₙ+*
      TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹) (ν + capContent C w lam (0 : Fin (m + 2 + 1))))
    (hφ : ∀ b, φ b = (hN ▸ placedBox C Q w (lam ∘ ⇑τ⁻¹) t b :
      TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹) (ν + capContent C w lam (0 : Fin (m + 2 + 1))))) :
    Module.Projective (Block C Q w ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).castSucc)
        ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).succ))ᵐᵒᵖ
      (restrictedPart (NonUnitalRingHom.op φ) (crossedCup C Q D w lam ν τ).carrier) := by
  have hQ : IsParameterPolynomials C Q := Fact.out
  by_cases hle : capContent C w lam (0 : Fin (m + 2 + 1)) ≤ ν'
  · obtain ⟨r, rfl⟩ : ∃ r, ν' = r + capContent C w lam (0 : Fin (m + 2 + 1)) :=
      ⟨_, (tsub_add_cancel_of_le hle).symm⟩
    obtain rfl : ν = r + capContent C w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)) := by
      refine (add_right_cancel (b := capContent C w lam (0 : Fin (m + 2 + 1))) ?_).symm
      rw [← hN, add_right_comm]
    have hν' : Finsupp.toMultiset (Multiset.toFinsupp r +
        Multiset.toFinsupp (capContent C w lam (0 : Fin (m + 2 + 1)))) =
        r + capContent C w lam (0 : Fin (m + 2 + 1)) := by
      rw [map_add, Multiset.toFinsupp_toMultiset, Multiset.toFinsupp_toMultiset]
    refine projective_crossedPart hτb hτb' hτr
      ((tripleEquiv (lam := (lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) hν') t) hQ
      (g₂ := Multiset.toFinsupp (capContent C w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1))))
      (by rw [map_add, Multiset.toFinsupp_toMultiset, Multiset.toFinsupp_toMultiset])
      (Multiset.toFinsupp_toMultiset _) φ hν' (Multiset.toFinsupp_toMultiset _) hN
      (fun b => ?_) hbox hrest hmod
    rw [Equiv.symm_apply_apply]
    exact hφ b
  · have : Subsingleton (restrictedPart (NonUnitalRingHom.op φ)
        (crossedCup C Q D w lam ν τ).carrier) := by
      refine subsingleton_of_forall_eq 0 fun x => Subtype.ext ?_
      refine eq_zero_of_op_placedBox_one_smul hmod hbox hrest hτb hτb' hτr le_rfl hN hle t ?_
      have h := hφ 1
      refine Eq.trans (congrArg (fun a => op a • x.1) h.symm) x.2
    exact Module.Projective.of_free

/-- **The part below the crossings at the box of the second pair is projective.** -/
theorem projective_crossedCup_boxBelow (hmod : HasCapModules C Q D w lam 0 ν)
    (hτb : τ⁻¹ 0 = (pairPlace m).castSucc) (hτb' : τ⁻¹ 1 = (pairPlace m).succ)
    (hτr : ∀ c, τ⁻¹ (gapSkip (0 : Fin (m + 2 + 1)) c) = gapSkip (pairPlace m) c)
    (hbox : τ 0 < τ 1) (hrest : StrictMono fun c => τ (gapSkip (0 : Fin (m + 2 + 1)) c))
    (hN : ν' + capContent C w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)) =
      ν + capContent C w lam (0 : Fin (m + 2 + 1)))
    (χ : Block C Q w ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).castSucc)
        ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).succ) →ₙ+*
      TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹) (ν + capContent C w lam (0 : Fin (m + 2 + 1))))
    (hχ : ∀ b, χ b = (hN ▸ boxBelow C Q w (lam ∘ ⇑τ⁻¹) ν' b :
      TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹) (ν + capContent C w lam (0 : Fin (m + 2 + 1))))) :
    Module.Projective (Block C Q w ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).castSucc)
        ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).succ))ᵐᵒᵖ
      (restrictedPart (NonUnitalRingHom.op χ) (crossedCup C Q D w lam ν τ).carrier) := by
  have hQ : IsParameterPolynomials C Q := Fact.out
  choose φ hφ using fun t => exists_ringHom_cast (Q := Q) (ls := lam ∘ ⇑τ⁻¹) hN
    (↑(placedBox C Q w (lam ∘ ⇑τ⁻¹) (ν := ν') t) :
      Block C Q w ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).castSucc)
        ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).succ) →ₙ+*
          TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹)
            (ν' + capContent C w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1))))
  have : ∀ t, Module.Projective (Block C Q w ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).castSucc)
      ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).succ))ᵐᵒᵖ
      (restrictedPart (NonUnitalRingHom.op (φ t)) (crossedCup C Q D w lam ν τ).carrier) :=
    fun t => projective_crossedCup_placed hmod hτb hτb' hτr hbox hrest hN t (φ t) (hφ t)
  refine projective_restrictedPart_sum (fun t => NonUnitalRingHom.op (φ t)) (fun b => ?_)
    fun t t' hne => unop_injective ?_
  · show op (χ b.unop) = ∑ t, op (φ t b.unop)
    rw [hχ, boxBelow_apply, sum_cast_content, Finset.op_sum]
    exact Finset.sum_congr rfl fun t _ => congrArg op (hφ t b.unop).symm
  · show φ t' 1 * φ t 1 = 0
    rw [hφ, hφ]
    refine (mul_cast_content hN _ _).trans ?_
    show (hN ▸ (placedBox C Q w (lam ∘ ⇑τ⁻¹) t' 1 * placedBox C Q w (lam ∘ ⇑τ⁻¹) t 1) :
      TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹) (ν + capContent C w lam (0 : Fin (m + 2 + 1)))) = 0
    rw [placedBox_one_mul_placedBox_one hne.symm, zero_cast_content]

end FloerLinks.Webster.CupFirst

end
