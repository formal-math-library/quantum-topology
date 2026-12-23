import Canon.FoamCategories.Webster.Proofs.CupFirst.Beside
import Canon.FoamCategories.Webster.Proofs.CupFirst.BehindValue
import Canon.FoamCategories.Webster.Proofs.CupFirst.BoxFlip
import Canon.FoamCategories.Webster.Proofs.CupFirst.SecondPair

/-!
# The box in front of the arrangements that begin with a red strand

When the boxes of the first two pairs of red strands have equal contents, the box in front stands
below the box behind, in front of the arrangements that begin with a red strand.

## Main definitions

* `FloerLinks.Webster.CupFirst.cutBox`: this box.
* `FloerLinks.Webster.CupFirst.cutBeside`: the cap at the second place below it.

## Main results

* `FloerLinks.Webster.CupFirst.cutBox_ofStendhal`, `flip_cutBox`, `cutBox_mem_grading`: its
  values on diagrams, the reflection, degrees.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster.CupFirst

open FoamCat.Webster KLR KLR.CupCap QuantumGroup
open KLR.StendhalTriple
open Canon.Stendhal (Triple)
open FloerLinks.Webster.Stendhal (frame)
open scoped FoamCat.Webster
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} [Fintype I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {D : ℕ} [NeZero D]
  {w : List I}
  {l : ℕ} {lam : Fin (l + 3) → I → ℕ} {ν : Multiset I} {μ g : I →₀ ℕ}
  (hν : Finsupp.toMultiset μ = ν)
  (hg : Finsupp.toMultiset g = capContent C w lam (0 : Fin (l + 1)).succ)
  (hQ : IsParameterPolynomials C Q)
  (hc : capContent C w lam (0 : Fin (l + 2)) = capContent C w lam (0 : Fin (l + 1)).succ)

variable (lam) in
/-- An arrangement above that begins with a red strand. -/
def redFirst (W : Triple μ l) : StendhalTriple (lam ∘ gapSkip (0 : Fin (l + 2))) ν :=
  (tripleEquiv hν).symm (redCons W)

omit [Fintype I] [NeZero D] in
/-- Different tails give different arrangements. -/
theorem redFirst_injective : Function.Injective (redFirst (l := l) lam hν (μ := μ)) := fun W W' h =>
  have e : redCons W = redCons W' := (tripleEquiv hν).symm.injective h
  Canon.Stendhal.Triple.ext (List.tail_eq_of_cons_eq (congrArg (fun t => t.1) e))

omit [Fintype I] [NeZero D] in
/-- The boxes in front of the arrangements that begin with a red strand multiply. -/
theorem sum_placedBox_redFirst_mul
    (a b : Block C Q w (lam (0 : Fin (l + 2)).castSucc) (lam (0 : Fin (l + 2)).succ)) :
    (∑ W : Triple μ l, placedBox C Q w lam (redFirst lam hν W) a) *
        ∑ W : Triple μ l, placedBox C Q w lam (redFirst lam hν W) b =
      ∑ W : Triple μ l, placedBox C Q w lam (redFirst lam hν W) (a * b) := by
  refine (Finset.sum_mul _ _ _).trans (Finset.sum_congr rfl fun W _ => ?_)
  refine (Finset.mul_sum _ _ _).trans ?_
  rw [Finset.sum_eq_single W, map_mul]
  · intro W' _ hne
    rw [← mul_one a, map_mul, ← one_mul b, map_mul, mul_assoc,
      ← mul_assoc (placedBox C Q w lam (redFirst lam hν W) 1),
      placedBox_one_mul_placedBox_one fun e => hne (redFirst_injective hν e).symm,
      zero_mul, mul_zero]
  · simp

variable (C Q w lam) in
/-- **The box in front of the arrangements that begin with a red strand**, below the box
behind. -/
def cutBox : Block C Q w (lam (0 : Fin (l + 2)).castSucc) (lam (0 : Fin (l + 2)).succ) →ₙₐ[k]
    TensorProductAlgebra Q lam (ν + capContent C w lam (0 : Fin (l + 1)).succ) where
  toFun b := toSecond Q w hc (∑ W : Triple μ l, placedBox C Q w lam (redFirst lam hν W) b)
  map_smul' c b := by simp only [map_smul, ← Finset.smul_sum, MonoidHom.id_apply]
  map_zero' := by simp only [map_zero, Finset.sum_const_zero]
  map_add' a b := by simp only [map_add, Finset.sum_add_distrib]
  map_mul' a b := by rw [← map_mul (toSecond Q w hc), sum_placedBox_redFirst_mul hν a b]

omit [Fintype I] [NeZero D] in
/-- It is the sum of the boxes in front of each. -/
theorem cutBox_apply (b) : cutBox C Q w lam hν hc b =
    toSecond Q w hc (∑ W : Triple μ l, placedBox C Q w lam (redFirst lam hν W) b) := rfl

omit [Fintype I] [NeZero D] in
/-- **Its values on diagrams.** -/
theorem cutBox_ofStendhal
    (v : Canon.StendhalAlgebra hQ.toOther (capPair lam (0 : Fin (l + 2))) g) :
    cutBox C Q w lam hν hc ((TensorProductAlgebra.otherEquiv hQ _ (hg.trans hc.symm)).symm
        (Canon.TensorProductAlgebra.ofStendhal _ _ _ v)) =
      frontBoxHom C Q w lam hν hg hQ v := by
  obtain rfl : μ = Multiset.toFinsupp ν := by rw [← hν, Finsupp.toMultiset_toFinsupp]
  obtain rfl : g = Multiset.toFinsupp (capContent C w lam (0 : Fin (l + 2))) := by
    rw [hc, ← hg, Finsupp.toMultiset_toFinsupp]
  rw [otherEquiv_symm_ofStendhal, cutBox_apply, frontBoxHom, LinearMap.comp_apply,
    LinearMap.sum_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun W _ => ?_
  rw [placedBox_toOther]
  refine (congrArg (fun z => toSecond Q w hc (toBelow C Q w lam (0 : Fin (l + 2)) _ _ _
    ((frame lam _ _).hom _ z))) (DFunLike.congr_fun (StendhalAlgebra.toOther_comp_ofOther hQ
      (hg.trans hc.symm) (lam := capPair lam (0 : Fin (l + 2)))) v)).trans ?_
  refine (toSecond_toBelow hν hg hQ hc _).trans ?_
  refine congrArg (toBelow C Q w lam _ hν hg hQ) ?_
  have key : ∀ (W₁ : Triple (Multiset.toFinsupp ν) (l + 1)) {p : ℕ}
      (h₁ : W₁.IsGap (0 : Fin (l + 2)) p), W₁ = redCons W → p = 0 →
      (frame lam _ h₁).hom hQ.toOther v = (frame lam _ (isGap_zero
        (j := (0 : Fin (l + 2))) rfl (redCons W))).hom hQ.toOther v := fun W₁ p h₁ e e' => by
    subst e e'
    rfl
  exact key _ _ ((tripleEquiv hν).apply_symm_apply _) rfl

omit [Fintype I] [NeZero D] in
/-- The reflection commutes with it. -/
theorem flip_cutBox (b) :
    TensorProductAlgebra.flip Q lam (cutBox C Q w lam hν hc b) =
      cutBox C Q w lam hν hc (TensorProductAlgebra.flip Q _ b) := by
  rw [cutBox_apply, cutBox_apply, toSecond, ← relabelEquiv_flip]
  exact congrArg _ ((map_sum (TensorProductAlgebra.flip Q lam) _ _).trans
    (Finset.sum_congr rfl fun W _ => flip_placedBox _ b))

omit [Fintype I] [NeZero D] in
/-- It keeps degrees. -/
theorem cutBox_mem_grading (n : ℤ)
    (a : Block C Q w (lam (0 : Fin (l + 2)).castSucc) (lam (0 : Fin (l + 2)).succ))
    (ha : a ∈ grading C Q D ![lam (0 : Fin (l + 2)).castSucc, lam (0 : Fin (l + 2)).succ]
      (content C w (lam (0 : Fin (l + 2)).castSucc)) n) :
    cutBox C Q w lam hν hc a ∈
      grading C Q D lam (ν + capContent C w lam (0 : Fin (l + 1)).succ) n := by
  obtain ⟨v, hv, rfl⟩ := ha
  rw [cutBox_apply]
  refine (relabelEquiv_mem_grading _ _ _ _ _).2 (sum_mem fun W _ => ?_)
  show placedBox C Q w lam _ (TensorProductAlgebra.mk Q _ v) ∈ _
  rw [placedBox_toOther]
  exact toBelow_hom_mem_grading _ _ _ (frontPlace _) hv

variable (C Q D w lam) in
/-- **The cap at the second place is the box behind below this box**, with strands beside it. -/
def cutBeside (hmod : HasCapModules C Q D w lam (0 : Fin (l + 1)).succ ν) :
    CrossBeside (id (cutBox C Q w lam hν hc) :
        Block C Q w (lam (0 : Fin (l + 2)).castSucc) (lam (0 : Fin (l + 1)).succ.castSucc) →ₙₐ[k] _)
      (unitBox k (TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (l + 1)).succ) ν))
      (pointBimodule (behindBox C Q D w lam hc.symm))
      (capBimodule C Q D w lam (0 : Fin (l + 1)).succ ν) :=
  behindBeside C Q D w lam hν hg hQ hc.symm (cutBox C Q w lam hν hc)
    (cutBox_ofStendhal hν hg hQ hc) (flip_cutBox hν hc) hmod

end FloerLinks.Webster.CupFirst

end
