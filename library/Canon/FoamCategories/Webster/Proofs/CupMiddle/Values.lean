import Canon.FoamCategories.Webster.Proofs.CupMiddle.Placed
import Canon.FoamCategories.Webster.Proofs.RedStrip.BraidValue

/-!
# The values of what is inserted below a cup at a gap

The arrangements between the red ends of the box are a sum of idempotents of the box, and a
diagram inserted below the maximum is, above them, the diagram on coloured strands between
straight ones.

## Main definitions

* `FloerLinks.Webster.CupMiddle.middleUnit`: the arrangements between the red ends.

## Main statements

* `FloerLinks.Webster.CupMiddle.val_capIdem_mul_insertDiagram`: inserted diagrams.
-/

noncomputable section

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

universe u v

namespace FloerLinks.Webster.CupMiddle

open FoamCat.Webster KLR KLR.CupCap QuantumGroup
open KLR.StendhalTriple
open Canon.Stendhal (extParams RedAlgebra redUnit)
open FloerLinks.Webster.Stendhal (boxLabels frame)
open FloerLinks.Webster.RedKLR FloerLinks.Webster.RedStrip

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {w : List I}
  {l : ℕ} {lam lam' : Fin (l + 2) → I → ℕ} {π : Equiv.Perm (Fin (l + 2))}
  {j : Fin (l + 1)} {ν : Multiset I} {μ g N : I →₀ ℕ}
  (hg : Finsupp.toMultiset g = capContent C w lam' j)
  (hN : Finsupp.toMultiset N = ν + capContent C w lam' j)
  (hQ : IsParameterPolynomials C Q) (h : lam' = lam ∘ ⇑π⁻¹)

variable (C Q w lam' j) in
/-- The arrangements of the box between its red ends, on coloured strands. -/
def middleUnit : RedAlgebra hQ.toOther (boxLabels lam' j) g :=
  ∑ᶠ s : {s : StendhalTriple (capPair lam' j) (capContent C w lam' j) //
      (s.kappa 0 : ℕ) = 0 ∧ (s.kappa 1 : ℕ) = Multiset.card (capContent C w lam' j)},
    Canon.KLR.e (extParams hQ.toOther (boxLabels lam' j)) (s.1.toTriple hg).toSeq

omit [DecidableEq I] [Fintype I] in
/-- It is between triples. -/
theorem middleUnit_mul_redUnit :
    middleUnit C Q w lam' j hg hQ * redUnit hQ.toOther (boxLabels lam' j) g =
      middleUnit C Q w lam' j hg hQ := by
  classical
  rw [middleUnit, finsum_eq_sum_of_fintype, Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ => Canon.Stendhal.toSeq_mul_redUnit _

omit [DecidableEq I] [Fintype I] in
/-- It is idempotent. -/
theorem middleUnit_mul_middleUnit :
    middleUnit C Q w lam' j hg hQ * middleUnit C Q w lam' j hg hQ =
      middleUnit C Q w lam' j hg hQ := by
  classical
  rw [middleUnit, finsum_eq_sum_of_fintype, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single s]
  · exact Canon.KLR.e_mul_self _ _
  · exact fun t _ hne => Canon.KLR.e_mul_of_ne _ fun he => hne (Subtype.ext
      ((tripleEquiv hg).injective (Canon.Stendhal.Triple.toSeq_injective he)).symm)
  · simp

omit [DecidableEq I] [Fintype I] in
/-- The value of a diagram of words below the cup. -/
theorem val_algebraValue_toBelow (hν : Finsupp.toMultiset μ = ν)
    (hg : Finsupp.toMultiset g = capContent C w (lam ∘ ⇑π⁻¹) j)
    (hN : Finsupp.toMultiset (μ + g) = ν + capContent C w (lam ∘ ⇑π⁻¹) j)
    (y : Canon.StendhalAlgebra hQ.toOther (lam ∘ ⇑π⁻¹) (μ + g)) :
    (algebraValue hQ lam hN π rfl (toBelow C Q w _ j hν hg hQ y)).val =
      blockMap hQ.toOther lam (μ + g) (orderEmbedding hQ.toOther lam (μ + g) π y) := by
  show (blockCornerEquiv hQ.toOther lam (μ + g) π ((TensorProductAlgebra.otherEquiv hQ _ hN)
    ((TensorProductAlgebra.otherEquiv hQ _ hN).symm
      (Canon.TensorProductAlgebra.ofStendhal _ _ _ y)))).val = _
  rw [AlgEquiv.apply_symm_apply, val_blockCornerEquiv]

omit [DecidableEq I] [Fintype I] in
/-- The value of the arrangements between the red ends. -/
theorem val_algebraValue_capIdem (x : CapPlace lam' j ν) :
    (algebraValue hQ lam hN π h (capIdem C Q w x)).val =
      placedBox hQ.toOther lam π x hg hN
        (pairEquiv π g hQ.toOther h (middleUnit C Q w lam' j hg hQ)) := by
  classical
  obtain ⟨μ, hν⟩ : ∃ μ : I →₀ ℕ, Finsupp.toMultiset μ = ν :=
    ⟨Multiset.toFinsupp ν, Multiset.toFinsupp_toMultiset ν⟩
  obtain rfl : N = μ + g :=
    Function.LeftInverse.injective (g := Multiset.toFinsupp) Finsupp.toMultiset_toFinsupp
      (by rw [hN, map_add, hν, hg])
  subst h
  rw [capIdem, middleUnit, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_sum, map_sum,
    map_sum, IsIdempotentElem.Corner.val_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← toBelow_idem hν hg hQ x, val_algebraValue_toBelow hQ hν hg hN,
    blockMap_orderEmbedding_idem x hν hg hN]

omit [DecidableEq I] [Fintype I] in
/-- Above the middle arrangements, straight strands may be put beside a diagram of the box. -/
theorem val_capIdem_mul_gapMap_inMiddle (x : CapPlace lam' j ν)
    (y : RedAlgebra hQ.toOther (boxLabels lam' j) g) :
    (algebraValue hQ lam hN π h (capIdem C Q w x)).val *
        gapMap lam π hQ.toOther x hg hN (inMiddle (gapLeft π x) (gapRight π x)
          (pairEquiv π g hQ.toOther h y)) =
      placedBox hQ.toOther lam π x hg hN
        (pairEquiv π g hQ.toOther h (middleUnit C Q w lam' j hg hQ * y)) := by
  rw [val_algebraValue_capIdem hg hN hQ h x, placedBox_mul_inMiddle,
    ← map_mul (pairEquiv π g hQ.toOther h)]

omit [DecidableEq I] [Fintype I] in
/-- **A diagram inserted below the maximum is the diagram in the middle of straight strands.** -/
theorem val_capIdem_mul_insertDiagram (x : CapPlace lam' j ν)
    (v : FreeAlgebra k (StendhalAlgebra.Gen (capPair lam' j) (capContent C w lam' j)))
    {r : RedAlgebra hQ.toOther (boxLabels lam' j) g}
    (hr : cornerValue hQ.toOther (boxLabels lam' j) g r =
      StendhalAlgebra.toOther hQ (capPair lam' j) hg (StendhalAlgebra.mk Q _ v)) :
    (algebraValue hQ lam hN π h (capIdem C Q w x * insertDiagram x v)).val =
      (algebraValue hQ lam hN π h (capIdem C Q w x)).val *
        gapMap lam π hQ.toOther x hg hN (inMiddle (gapLeft π x) (gapRight π x)
          (pairEquiv π g hQ.toOther h (redUnit _ _ g * r * redUnit _ _ g))) := by
  classical
  rw [val_capIdem_mul_gapMap_inMiddle, map_mul (pairEquiv π g hQ.toOther h), placedBox_mul,
    ← val_algebraValue_capIdem hg hN hQ h x]
  obtain ⟨μ, hν⟩ : ∃ μ : I →₀ ℕ, Finsupp.toMultiset μ = ν :=
    ⟨Multiset.toFinsupp ν, Multiset.toFinsupp_toMultiset ν⟩
  obtain rfl : N = μ + g :=
    Function.LeftInverse.injective (g := Multiset.toFinsupp) Finsupp.toMultiset_toFinsupp
      (by rw [hN, map_add, hν, hg])
  subst h
  have hins := insertDiagram_mul_toBelow_unit (hν := hν) (hg := hg) (hQ := hQ) x v
  rw [← blockMap_orderEmbedding_hom x hν hg hN r, hr, ← val_algebraValue_toBelow hQ hν hg hN,
    ← hins.1, ← IsIdempotentElem.Corner.val_mul, ← map_mul, hins.2.eq,
    ← mul_assoc (capIdem C Q w x),
    capIdem_mul_toBelow_unit]

end FloerLinks.Webster.CupMiddle

end
