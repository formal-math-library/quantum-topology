/-
The crossing of the ends of a box at the first place as a crossing inside the box.
-/
import Canon.FoamCategories.Webster.Braiding
import Canon.FoamCategories.Webster.Proofs.CupFirst.BoxBelow
import Canon.FoamCategories.Webster.Proofs.CupFirst.CrossedUnits
import Canon.FoamCategories.Webster.Proofs.RedStrip.BraidBase
import Canon.Lemmas.FloerLinks.Webster.Moves.CrossBesideStrips

/-!
# The crossing of the ends of a box at the first place

For a box at the first place the bimodule of the crossing of its two ends in the row is, below
the box, the bimodule of their crossing alone followed by the other strands.

## Main definitions

* `FloerLinks.Webster.CupFirst.crossingPlacement`: both crossings as strips of the blocks.
* `FloerLinks.Webster.CupFirst.crossingBeside`: the crossing inside the box.

## Main statements

* `FloerLinks.Webster.CupFirst.braidingValue_crossingBeside`: its value.
-/

noncomputable section

universe u v

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

namespace FloerLinks.Webster.CupFirst

open FoamCat.Webster KLR KLR.CupCap QuantumGroup
open FloerLinks.Webster.Stendhal (boxLabels)
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq
attribute [local instance] tensorLeftModule tensorRightModule

/-- A bijective product of strips along equalities of the idempotents. -/
theorem pushHom_bijective_of_eq {B S : Type u} [Ring B] [Ring S] {j : B →ₙ+* S} {f f₁ f' f₁' : B}
    {g g₁ : S} {hf : IsIdempotentElem f} {hf' : IsIdempotentElem f'} {hg : IsIdempotentElem g}
    {hf₁ : IsIdempotentElem f₁} {hf₁' : IsIdempotentElem f₁'} {hg₁ : IsIdempotentElem g₁}
    (e : f = f₁) (e' : f' = f₁') (eg : g = g₁)
    (h : Function.Bijective (Strip.pushHom : BalancedTensorProduct hf'.Corner
      (Strip (NonUnitalRingHom.id B) hf (NonUnitalRingHom.id B) hf')
      (Strip j hf' (NonUnitalRingHom.id S) hg) →+ Strip j hf (NonUnitalRingHom.id S) hg)) :
    Function.Bijective (Strip.pushHom : BalancedTensorProduct hf₁'.Corner
      (Strip (NonUnitalRingHom.id B) hf₁ (NonUnitalRingHom.id B) hf₁')
      (Strip j hf₁' (NonUnitalRingHom.id S) hg₁) →+ Strip j hf₁ (NonUnitalRingHom.id S) hg₁) := by
  subst e e' eg
  exact h

/-- The crossing of the first two places is their transposition. -/
theorem crossingPerm_eq_swap {l : ℕ} {i : Fin (l + 2 - 1)} (hi : (i : ℕ) = 0) :
    crossingPerm i = Equiv.swap (0 : Fin (l + 2)) 1 :=
  congrArg₂ Equiv.swap (Fin.ext (by simp [KLRAlgebra.lo, hi]))
    (Fin.ext (by simp [KLRAlgebra.hi, hi]))

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {D : ℕ} [NeZero D]
  {k : Type v} [Field k] {Q : I → I → MvPolynomial (Fin 2) k}
  [Fact (IsParameterPolynomials C Q)] {w : List I} {l : ℕ}

variable (hQ : IsParameterPolynomials C Q) (Lam : Fin (l + 2) → I → ℕ) {μ g : I →₀ ℕ}
  {ν : Multiset I} (hg : Finsupp.toMultiset g = capContent C w Lam (0 : Fin (l + 1)))
  (hμg : Finsupp.toMultiset (μ + g) = ν + capContent C w Lam (0 : Fin (l + 1)))
  {i : Fin (l + 2 - 1)} (hi : (i : ℕ) = 0)
  {ι' : TensorProductAlgebra Q
      (capPair Lam (0 : Fin (l + 1)) ∘ ⇑(crossingPerm (0 : Fin (2 - 1)))⁻¹)
      (capContent C w Lam (0 : Fin (l + 1))) →ₙₐ[k]
    TensorProductAlgebra Q (Lam ∘ ⇑(crossingPerm i)⁻¹)
      (ν + capContent C w Lam (0 : Fin (l + 1)))}
  (htop : ∀ a, (RedStrip.algebraValue hQ Lam hμg 1 rfl (boxBelow C Q w Lam ν a)).val =
    pairBlock hQ.toOther Lam μ g
      (RedStrip.algebraValue hQ (boxLabels Lam (0 : Fin (l + 1))) hg 1 rfl a).val)
  (hbot : ∀ a, (RedStrip.algebraValue hQ Lam hμg (crossingPerm i) rfl (ι' a)).val =
    pairBlock hQ.toOther Lam μ g (RedStrip.algebraValue hQ (boxLabels Lam (0 : Fin (l + 1))) hg
      (crossingPerm (0 : Fin (2 - 1))) rfl a).val)
  (hdeg : ∀ (z : ℤ), ∀ b ∈ (crossingBimodule C D Q (capPair Lam (0 : Fin (l + 1)))
      (0 : Fin (2 - 1)) (capContent C w Lam (0 : Fin (l + 1)))).deg z,
    ∃ y ∈ (crossingBimodule C D Q Lam i (ν + capContent C w Lam (0 : Fin (l + 1)))).deg z,
      RedStrip.braidingValue hQ Lam hμg 1 (crossingPerm i) rfl y =
        pairBlock hQ.toOther Lam μ g (RedStrip.braidingValue hQ
          (boxLabels Lam (0 : Fin (l + 1))) hg 1 (crossingPerm (0 : Fin (2 - 1))) rfl b))

include htop hbot hdeg in
/-- The two crossings as strips of the blocks. -/
def crossingPlacement : StripPlacement (boxBelow C Q w Lam ν) ι'
    (crossingBimodule C D Q (capPair Lam (0 : Fin (l + 1))) (0 : Fin (2 - 1))
      (capContent C w Lam (0 : Fin (l + 1))))
    (crossingBimodule C D Q Lam i (ν + capContent C w Lam (0 : Fin (l + 1))))
    (pairBlock hQ.toOther Lam μ g : RedStrip.CutBlock hQ.toOther
      (boxLabels Lam (0 : Fin (l + 1))) g →ₙ+* RedStrip.CutBlock hQ.toOther Lam (μ + g))
    (RedStrip.isIdempotentElem_blockUnit (P := hQ.toOther)
      (lam := boxLabels Lam (0 : Fin (l + 1))) (μ := g) 1)
    (RedStrip.isIdempotentElem_blockUnit (P := hQ.toOther)
      (lam := boxLabels Lam (0 : Fin (l + 1))) (μ := g) (crossingPerm (0 : Fin (2 - 1))))
    (RedStrip.isIdempotentElem_blockUnit (P := hQ.toOther) (lam := Lam) (μ := μ + g) 1)
    (RedStrip.isIdempotentElem_blockUnit (P := hQ.toOther) (lam := Lam) (μ := μ + g)
      (crossingPerm i)) where
  boxTop := RedStrip.algebraValue hQ (boxLabels Lam (0 : Fin (l + 1))) hg 1 rfl
  boxBottom := RedStrip.algebraValue hQ (boxLabels Lam (0 : Fin (l + 1))) hg _ rfl
  rowTop := RedStrip.algebraValue hQ Lam hμg 1 rfl
  rowBottom := RedStrip.algebraValue hQ Lam hμg _ rfl
  top_val := htop
  bottom_val := hbot
  boxStrip := AddEquiv.ofBijective _ (RedStrip.braidingStrip_bijective_crossing hQ
    (boxLabels Lam (0 : Fin (l + 1))) hg (0 : Fin (2 - 1)) rfl)
  boxStrip_smul a b := RedStrip.braidingValue_smul hQ (boxLabels Lam (0 : Fin (l + 1))) hg 1
    (crossingPerm (0 : Fin (2 - 1))) rfl a b
  boxStrip_op_smul a b :=
    RedStrip.braidingValue_op_smul hQ (boxLabels Lam (0 : Fin (l + 1))) hg 1
      (crossingPerm (0 : Fin (2 - 1))) rfl (mul_one _).symm rfl a b
  rowStrip := AddEquiv.ofBijective _
    (RedStrip.braidingStrip_bijective_crossing hQ Lam hμg i rfl)
  rowStrip_smul a y :=
    RedStrip.braidingValue_smul hQ Lam hμg 1 (crossingPerm i) rfl a y
  rowStrip_op_smul a y :=
    RedStrip.braidingValue_op_smul hQ Lam hμg 1 (crossingPerm i) rfl (mul_one _).symm rfl a y
  mem_deg := hdeg

include htop hbot hdeg hi in
/-- **The crossing of the ends inside the box.** -/
def crossingBeside : CrossBeside (boxBelow C Q w Lam ν) ι'
    (crossingBimodule C D Q (capPair Lam (0 : Fin (l + 1))) (0 : Fin (2 - 1))
      (capContent C w Lam (0 : Fin (l + 1))))
    (crossingBimodule C D Q Lam i (ν + capContent C w Lam (0 : Fin (l + 1)))) :=
  (crossingPlacement hQ Lam hg hμg htop hbot hdeg).crossBeside
    (pushHom_bijective_of_eq boxBlock_endsOrder
      (boxBlock_crossedOrder.trans (congrArg _ (crossingPerm_eq_swap (l := 0) rfl).symm))
      (toBlock_crossedOrder.trans (congrArg _ (crossingPerm_eq_swap hi).symm))
      pushHom_pairBlock_bijective)

/-- **The value of the crossing inside the box.** -/
theorem braidingValue_crossingBeside
    (b : (crossingBimodule C D Q (capPair Lam (0 : Fin (l + 1))) (0 : Fin (2 - 1))
      (capContent C w Lam (0 : Fin (l + 1)))).carrier) :
    RedStrip.braidingValue hQ Lam hμg 1 (crossingPerm i) rfl
        ((crossingBeside hQ Lam hg hμg hi htop hbot hdeg).κ b) =
      pairBlock hQ.toOther Lam μ g
        (RedStrip.braidingValue hQ (boxLabels Lam (0 : Fin (l + 1))) hg 1
        (crossingPerm (0 : Fin (2 - 1))) rfl b) :=
  StripPlacement.val_κ (crossingPlacement hQ Lam hg hμg htop hbot hdeg)
    (pushHom_bijective_of_eq boxBlock_endsOrder
      (boxBlock_crossedOrder.trans (congrArg _ (crossingPerm_eq_swap (l := 0) rfl).symm))
      (toBlock_crossedOrder.trans (congrArg _ (crossingPerm_eq_swap hi).symm))
      pushHom_pairBlock_bijective) b

end FloerLinks.Webster.CupFirst

end
