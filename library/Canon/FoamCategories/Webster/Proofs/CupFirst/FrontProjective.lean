import Canon.FoamCategories.Webster.Proofs.CupFirst.CrossedKernel
import Canon.FoamCategories.Webster.Proofs.CupFirst.InducedProjective
import Canon.Lemmas.FloerLinks.Webster.Moves.CupProjectiveSlides

/-!
# The cup at the first place times a moved pair is projective

A permutation that moves only the pair of the cup keeps the order of the two ends and that of the
other strands. So the product of the cup with its bimodule is, at the sequences of the moved order,
what is left by what is killed in the box and beside it, and is projective over the algebra above.

## Main statements

* `FloerLinks.Webster.CupFirst.projective_crossedCup`: the product is projective where the cup
  modules exist.
* `FloerLinks.Webster.CupFirst.hasFrontProjective`: the products at the first place are
  projective.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster.CupFirst

open FoamCat.Webster KLR KLR.CupCap QuantumGroup MulOpposite
open KLR.StendhalTriple
open Canon.Stendhal (RedAlgebra redUnit redQuotientMap Triple extParams)
open FloerLinks.Webster.RedKLR FloerLinks.Webster.RedStrip
open scoped TensorProduct Classical

attribute [local instance high] instBEqOfDecidableEq
attribute [local instance] IsIdempotentElem.Corner.instModule IsIdempotentElem.Corner.instAlgebra

variable {I : Type u} {l : ℕ}

/-- A move of the pair at the first place keeps the order of the pair. -/
theorem apply_zero_lt_apply_one {j : Fin (l + 1)} {π : Equiv.Perm (Fin (l + 2))}
    (hπ : MovesGap π 0 j) : π 0 < π 1 := by
  rw [show (0 : Fin (l + 2)) = Fin.castSucc 0 from rfl,
    show (1 : Fin (l + 2)) = Fin.succ 0 from rfl, hπ.first, hπ.second]
  exact Fin.castSucc_lt_succ

/-- A move of the pair at the first place keeps the order of the other strands. -/
theorem strictMono_apply_gapSkip {j : Fin (l + 1)} {π : Equiv.Perm (Fin (l + 2))}
    (hπ : MovesGap π 0 j) : StrictMono fun c => π (gapSkip (0 : Fin (l + 1)) c) := fun a b h => by
  simp only [hπ.rest, Fin.lt_def, gapSkip_val] at h ⊢
  split_ifs <;> omega

variable [Fintype I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [NeZero D] {w : List I}
  {lam : Fin (l + 2) → I → ℕ} {ν : Multiset I} {μ g : I →₀ ℕ}
  [Fact (IsParameterPolynomials C Q)] (hν : Finsupp.toMultiset μ = ν)
  (hg : Finsupp.toMultiset g = capContent C w lam (0 : Fin (l + 1)))
  (hQ : IsParameterPolynomials C Q) (π : Equiv.Perm (Fin (l + 2)))

attribute [local instance] instModuleCrossedCup

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- The class between the orders at a sequence of the order below. -/
theorem orderedValue_mul_e (z : Triple (μ + g) (l + 2)) (r : RedAlgebra hQ.toOther lam (μ + g)) :
    orderedValue hQ π (r * Canon.KLR.e _ (orderSeq (μ + g) π z)) =
      orderedValue hQ π r *
        colourValue hQ.toOther lam (μ + g) (Canon.KLR.e _ (orderSeq (μ + g) π z)) := by
  rw [orderedValue_apply, orderedValue_apply, map_mul (redQuotientMap _ _ _),
    map_mul (blockMap _ _ _)]
  simp only [mul_assoc]
  refine congrArg _ (congrArg _ ?_)
  refine Eq.trans ?_ (blockUnit_mul_colourValue_e π z).symm
  show colourValue hQ.toOther lam (μ + g) (Canon.KLR.e _ (orderSeq (μ + g) π z)) *
    blockUnit hQ.toOther lam (μ + g) π = _
  rw [blockUnit_eq_sum, Finset.mul_sum, Finset.sum_eq_single z]
  · rw [← map_mul, Canon.KLR.e_mul_self]
  · exact fun z' _ hne => by
      rw [← map_mul, Canon.KLR.e_mul_of_ne _ fun he => hne (orderSeq_injective _ π he).symm,
        map_zero]
  · simp

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- The classes between the orders at the sequences of the order below add up to the class. -/
theorem sum_orderedValue_mul_e (r : RedAlgebra hQ.toOther lam (μ + g)) :
    ∑ z : Triple (μ + g) (l + 2), orderedValue hQ π (r * Canon.KLR.e _ (orderSeq (μ + g) π z)) =
      orderedValue hQ π r := by
  simp only [orderedValue_mul_e]
  rw [← Finset.mul_sum, ← blockUnit_eq_sum, orderedValue_apply, mul_assoc, mul_assoc,
    (isIdempotentElem_blockUnit _).eq]

/-- The classes at the sequences of the order below add up to the class. -/
theorem crossedClass_eq_sum_mul_e (r : RedAlgebra hQ.toOther lam (μ + g)) :
    crossedClass (D := D) hν hg hQ π r = ∑ z : Triple (μ + g) (l + 2),
      crossedClass (D := D) hν hg hQ π (r * Canon.KLR.e _ (orderSeq (μ + g) π z)) := by
  rw [← map_sum]
  refine congrArg (prodTmul _ _ _) (braidingValue_injective hν hg hQ π ?_)
  rw [braidingValue_crossedDiagram, braidingValue_crossedDiagram, map_sum (orderedValue hQ π),
    sum_orderedValue_mul_e]

/-- Below a diagram beside the box the algebra above acts on the classes. -/
theorem crossedClass_restTop_mul
    (b : RedAlgebra hQ.toOther (lam ∘ gapSkip (0 : Fin (l + 1))) μ)
    (r : RedAlgebra hQ.toOther lam (μ + g)) :
    crossedClass (D := D) hν hg hQ π (boxJoin 0 lam hQ.toOther μ g
        (1 ⊗ₜ (redUnit hQ.toOther _ μ * b * redUnit hQ.toOther _ μ)) * r) =
      topValue Q lam hν hQ b • crossedClass (D := D) hν hg hQ π r := by
  set u' := redUnit hQ.toOther (lam ∘ gapSkip (0 : Fin (l + 1))) μ
  set U := redUnit hQ.toOther lam (μ + g)
  have hu : u' * u' = u' := (Canon.Stendhal.isIdempotentElem_redUnit _ _ _).eq
  have hU : U * boxJoin 0 lam hQ.toOther μ g (1 ⊗ₜ (u' * b * u')) * U =
      U * boxJoin 0 lam hQ.toOther μ g (1 ⊗ₜ (u' * b * u')) := by
    rw [redUnit_mul_boxJoin_rest hQ b,
      show redUnit hQ.toOther (Stendhal.boxLabels lam (0 : Fin (l + 1))) g ⊗ₜ[k]
        (u' * b * u') = (redUnit hQ.toOther _ g * redUnit hQ.toOther _ g) ⊗ₜ[k]
          (u' * b * u' * u') by
        rw [(Canon.Stendhal.isIdempotentElem_redUnit _ _ g).eq, mul_assoc (u' * b), hu],
      boxJoin_mul_tmul, mul_assoc, (redUnit_boxJoin_redUnit (j := (0 : Fin (l + 1))) rfl).2]
  have h1 : belowValue C Q w lam hν hg hQ 1 = 1 := by
    rw [belowValue, LinearMap.comp_apply, ← cornerValue_redUnit_mul, mul_one,
      cornerValue_redUnit, AlgHom.toLinearMap_apply, map_one]
  have h := frontClass_restTop_mul (D := D) hν hg hQ b (1 : RedAlgebra hQ.toOther lam (μ + g))
  rw [mul_one, h1] at h
  refine (congrArg (prodTmul (cupBimodule C Q D w lam 0 ν)
    (braidingGradedBimodule C D Q lam π (ν + capContent C w lam 0))
      (frontClass C Q D w lam ν 1)) (crossedDiagram_mul hν hg hQ π hU r)).trans
    ((prodTmul_frontClass_smul _ _).trans ?_)
  rw [h]
  rfl

/-- The scalars of the field on the product act through the algebra above. -/
theorem isScalarTower_crossedCup :
    IsScalarTower k (TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (l + 1))) ν)
      (crossedCup C Q D w lam ν π).carrier :=
  ⟨fun a b x => by
    show (a • b) • x = op (algebraMap k (TensorProductAlgebra Q (lam ∘ ⇑π⁻¹)
      (ν + capContent C w lam 0)) a) • (b • x)
    rw [← (crossedCup C Q D w lam ν π).central, Algebra.smul_def]
    exact (crossedCup C Q D w lam ν π).isLeftModule.mul_smul _ _ _⟩

variable {π}

/-- **The cup at the first place times a permutation that moves its pair only is projective.** -/
theorem projective_crossedCup (hmod : HasCapModules C Q D w lam 0 ν) {j : Fin (l + 1)}
    (hπ : MovesGap π 0 j) :
    Module.Projective (TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (l + 1))) ν)
      (crossedCup C Q D w lam ν π).carrier := by
  have hQ : IsParameterPolynomials C Q := Fact.out
  obtain ⟨μ, hν⟩ : ∃ μ : I →₀ ℕ, Finsupp.toMultiset μ = ν := ⟨_, Multiset.toFinsupp_toMultiset ν⟩
  obtain ⟨g, hg⟩ : ∃ g : I →₀ ℕ, Finsupp.toMultiset g = capContent C w lam (0 : Fin (l + 1)) :=
    ⟨_, Multiset.toFinsupp_toMultiset _⟩
  have := isScalarTower_crossedCup (C := C) (Q := Q) (D := D) (w := w) (lam := lam) (ν := ν) π
  let s : Triple (μ + g) (l + 2) → Canon.KLR.Seq (embedContent (boxColour (0 : Fin (l + 1))) g 2 +
      embedContent (restColour (0 : Fin (l + 1))) μ l) := fun z =>
    ⟨(orderSeq (μ + g) π z).1,
      (orderSeq (μ + g) π z).2.trans (congrArg _ (embedContent_add (0 : Fin (l + 1)) μ g).symm)⟩
  have hs : ∀ z, Canon.KLR.weightCast (extParams hQ.toOther lam)
      (embedContent_add (0 : Fin (l + 1)) μ g) (Canon.KLR.e _ (s z)) =
        Canon.KLR.e _ (orderSeq (μ + g) π z) := fun z => by rw [Canon.KLR.weightCast_e]
  have hbox := apply_zero_lt_apply_one hπ
  have hrest := strictMono_apply_gapSkip hπ
  refine projective_of_juxtaposedKilled (R := boxSubmodule C Q D w lam hg hQ) hν hQ
    (crossedClass (D := D) hν hg hQ π) (crossedClass_surjective hν hg hQ hmod)
    (crossedClass_restTop_mul hν hg hQ π) s (fun z => keepsOrders_orderSeq hbox hrest rfl)
    (fun z r h => ?_) (fun r => ?_) fun z r => ?_
  · rw [crossedClass_eq_zero_iff_mem_cupKilled hν hg hQ hmod] at h ⊢
    rw [hs, orderedValue_mul_e]
    exact mul_mem_cupKilled hν hg hQ h _
  · exact (crossedClass_eq_sum_mul_e hν hg hQ π r).trans
      (Finset.sum_congr rfl fun z _ => by rw [hs])
  · rw [mul_assoc]
    refine crossedClass_eq_zero_iff hν hg hQ hmod hbox hrest _ {z} ?_
    rw [Finset.sum_singleton, ← hs, AlgEquiv.symm_apply_apply, mul_assoc, Canon.KLR.e_mul_self]

variable (C Q D) in
/-- For a reduced word of the longest element the products at the first place are projective. -/
theorem hasFrontProjective [DecidableEq I] (hw : C.IsLongestWord w) :
    HasFrontProjective C Q w D := by
  obtain rfl : ‹DecidableEq I› = Classical.decEq I := Subsingleton.elim _ _
  intro l lam j π hπ hlab ν
  exact projective_crossedCup (hasCapModules_of_isLongestWord C Q D w lam 0 hw hlab ν) hπ

end FloerLinks.Webster.CupFirst

end
