import Canon.FoamCategories.Webster.Proofs.CapPositions
import Canon.FoamCategories.Webster.Proofs.CupFirst.Placed
import Canon.Lemmas.FloerLinks.Webster.CapModule

/-!
# The algebra above a cup at the first place, on coloured strands

For a cup at the first place every arrangement of the other strands has the maximum in front of
all of them. So an element of the algebra above the cup acts on the sum of the caps with these
maxima by the diagram that is the box juxtaposed with it.

## Main definitions

* `FloerLinks.Webster.CupFirst.frontPlace`: the maximum in front.
* `FloerLinks.Webster.CupFirst.frontClass`: the sum of the caps with the maxima in front.
* `FloerLinks.Webster.CupFirst.restBelow`: a diagram beside the box, as an element below.

## Main statements

* `FloerLinks.Webster.CupFirst.tmul_one_smul_frontClass`: the action is juxtaposition.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster.CupFirst

open FoamCat.Webster KLR KLR.CupCap QuantumGroup
open KLR.StendhalTriple
open Canon.Stendhal (RedAlgebra redUnit redIdeal Triple toSeq_mul_redUnit redUnit_mul_toSeq
  cornerMap)
open FloerLinks.Webster.Stendhal (insertBox frame)
open FloerLinks.Webster.RedKLR
open scoped TensorProduct Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} [Fintype I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} {w : List I} {l : ℕ}
  {lamPlus : Fin (l + 2) → I → ℕ} {ν : Multiset I} {μ g : I →₀ ℕ}

/-- The maximum in front of all strands of an arrangement. -/
def frontPlace (t : StendhalTriple (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν) :
    CapPlace lamPlus (0 : Fin (l + 1)) ν :=
  ⟨(t, ⟨0, Nat.succ_pos _⟩),
    fun _ => ⟨fun h => absurd h (Nat.not_lt_zero _), fun _ => Nat.zero_le _⟩⟩

omit [Fintype I] in
/-- A dot keeps the middle arrangements. -/
theorem capIdem_mul_dotPos {j : Fin (l + 1)} (x : CapPlace lamPlus j ν) (p : ℕ) :
    capIdem C Q w x * dotPos Q lamPlus p = dotPos Q lamPlus p * capIdem C Q w x := by
  rw [capIdem, finsum_eq_sum_of_fintype]
  exact (Finset.sum_mul _ _ _).trans
    ((Finset.sum_congr rfl fun _ _ => idem_mul_dotPos _ _).trans (Finset.mul_sum _ _ _).symm)

section Rest

variable {k' : Type v} [Field k'] {J : Type u} {D' : Canon.CartanDatum J}
  {P : Canon.KLRParameters D' k'} {m : ℕ} {Lam : Fin (m + 2) → J → ℕ} {j : Fin (m + 1)}
  {μ' g' : J →₀ ℕ}

/-- A dot beside the box is one in the longer row. -/
theorem boxJoin_mul_x (p : ℕ) (x : RedAlgebra P (Stendhal.boxLabels Lam j) g')
    (y : RedAlgebra P (Lam ∘ gapSkip j) μ') :
    boxJoin j Lam P μ' g' (x ⊗ₜ (Canon.KLR.x _ _ p * y)) =
      Canon.KLR.x _ _ (Canon.KLR.size (embedContent (boxColour j) g' 2) + p) *
        boxJoin j Lam P μ' g' (x ⊗ₜ y) := by
  rw [boxJoin_tmul, boxJoin_tmul, map_mul (embedIso P μ' (redValue_restColour j Lam)), embedIso_x,
    Canon.KLR.juxtapose_mul_x, map_mul, Canon.KLR.weightCast_x]

/-- A crossing beside the box is one in the longer row. -/
theorem boxJoin_mul_tau (p : ℕ) (x : RedAlgebra P (Stendhal.boxLabels Lam j) g')
    (y : RedAlgebra P (Lam ∘ gapSkip j) μ') :
    boxJoin j Lam P μ' g' (x ⊗ₜ (Canon.KLR.tau _ _ p * y)) =
      Canon.KLR.tau _ _ (Canon.KLR.size (embedContent (boxColour j) g' 2) + p) *
        boxJoin j Lam P μ' g' (x ⊗ₜ y) := by
  rw [boxJoin_tmul, boxJoin_tmul, map_mul (embedIso P μ' (redValue_restColour j Lam)), embedIso_tau,
    Canon.KLR.juxtapose_mul_tau, map_mul, Canon.KLR.weightCast_tau]

/-- The units of the two parts stay among triples. -/
theorem redUnit_boxJoin_redUnit (hj : (j : ℕ) = 0) :
    redUnit P Lam (μ' + g') * boxJoin j Lam P μ' g'
          (redUnit P _ g' ⊗ₜ redUnit P (Lam ∘ gapSkip j) μ') =
        boxJoin j Lam P μ' g' (redUnit P _ g' ⊗ₜ redUnit P (Lam ∘ gapSkip j) μ') ∧
      boxJoin j Lam P μ' g' (redUnit P _ g' ⊗ₜ redUnit P (Lam ∘ gapSkip j) μ') *
          redUnit P Lam (μ' + g') =
        boxJoin j Lam P μ' g' (redUnit P _ g' ⊗ₜ redUnit P (Lam ∘ gapSkip j) μ') := by
  rw [show redUnit P (Lam ∘ gapSkip j) μ' =
      ∑ z : Canon.Stendhal.Triple μ' m, Canon.KLR.e _ z.toSeq from rfl,
    TensorProduct.tmul_sum, map_sum, Finset.sum_mul, Finset.mul_sum]
  exact ⟨Finset.sum_congr rfl fun z _ => redUnit_mul_boxJoin_redUnit hj z,
    Finset.sum_congr rfl fun z _ => boxJoin_redUnit_mul_redUnit hj z⟩

/-- Values split above the units of the two parts. -/
theorem cornerValue_mul_of_rest (r : RedAlgebra P Lam (μ' + g')) :
    cornerValue P Lam (μ' + g') (r * boxJoin 0 Lam P μ' g'
        (redUnit P _ g' ⊗ₜ redUnit P (Lam ∘ gapSkip (0 : Fin (m + 1))) μ')) =
      cornerValue P Lam (μ' + g') r * cornerValue P Lam (μ' + g') (boxJoin 0 Lam P μ' g'
        (redUnit P _ g' ⊗ₜ redUnit P (Lam ∘ gapSkip (0 : Fin (m + 1))) μ')) := by
  rw [← cornerValue_mul, mul_assoc, (redUnit_boxJoin_redUnit (j := (0 : Fin (m + 1))) rfl).1]

/-- Values split below the units of the two parts. -/
theorem cornerValue_rest_mul (r : RedAlgebra P Lam (μ' + g')) :
    cornerValue P Lam (μ' + g') (boxJoin 0 Lam P μ' g'
        (redUnit P _ g' ⊗ₜ redUnit P (Lam ∘ gapSkip (0 : Fin (m + 1))) μ') * r) =
      cornerValue P Lam (μ' + g') (boxJoin 0 Lam P μ' g'
        (redUnit P _ g' ⊗ₜ redUnit P (Lam ∘ gapSkip (0 : Fin (m + 1))) μ')) *
        cornerValue P Lam (μ' + g') r := by
  rw [← cornerValue_mul, (redUnit_boxJoin_redUnit (j := (0 : Fin (m + 1))) rfl).2]

/-- Values split below a diagram beside the box. -/
theorem cornerValue_redUnit_boxJoin_mul
    (y : RedAlgebra P (Lam ∘ gapSkip (0 : Fin (m + 1))) μ') (r : RedAlgebra P Lam (μ' + g')) :
    cornerValue P Lam (μ' + g') (boxJoin 0 Lam P μ' g'
        (redUnit P _ g' ⊗ₜ (redUnit P (Lam ∘ gapSkip (0 : Fin (m + 1))) μ' * y *
          redUnit P (Lam ∘ gapSkip (0 : Fin (m + 1))) μ'))) * cornerValue P Lam (μ' + g') r =
      cornerValue P Lam (μ' + g') (boxJoin 0 Lam P μ' g'
        (redUnit P _ g' ⊗ₜ (redUnit P (Lam ∘ gapSkip (0 : Fin (m + 1))) μ' * y *
          redUnit P (Lam ∘ gapSkip (0 : Fin (m + 1))) μ')) * r) := by
  set u := redUnit P (Stendhal.boxLabels Lam (0 : Fin (m + 1))) g' with hu
  set u' := redUnit P (Lam ∘ gapSkip (0 : Fin (m + 1))) μ' with hu'
  have huu : u * u = u := (Canon.Stendhal.isIdempotentElem_redUnit _ _ _).eq
  have huu' : u' * u' = u' := (Canon.Stendhal.isIdempotentElem_redUnit _ _ _).eq
  rw [← cornerValue_mul, show u ⊗ₜ[k'] (u' * y * u') = (u * u) ⊗ₜ[k'] (u' * y * u' * u') by
      rw [huu, mul_assoc (u' * y), huu'], boxJoin_mul_tmul,
    mul_assoc _ (boxJoin 0 Lam P μ' g' (u ⊗ₜ u')) (redUnit P Lam (μ' + g')),
    (redUnit_boxJoin_redUnit (j := (0 : Fin (m + 1))) rfl).2]

end Rest

variable (C Q D w lamPlus ν) [Fact (IsParameterPolynomials C Q)]

/-- The class of the sum of the caps with the maxima in front and `z` below. -/
def frontClass : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0) →ₗ[k]
    (TensorProductAlgebra Q (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν ⊗[k]
      TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0)) ⧸
        capRelations C Q D w lamPlus 0 ν where
  toFun z := Submodule.Quotient.mk (∑ t, capTensor C Q w 1 (frontPlace t) z)
  map_add' z z' := by
    rw [← Submodule.Quotient.mk_add, ← Finset.sum_add_distrib]
    simp only [capTensor, mul_add, map_add, TensorProduct.tmul_add]
  map_smul' c z := by
    rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul, Finset.smul_sum]
    simp only [capTensor_smul]

variable {C Q D w lamPlus ν}
variable (hν : Finsupp.toMultiset μ = ν)
  (hg : Finsupp.toMultiset g = capContent C w lamPlus (0 : Fin (l + 1)))
  (hQ : IsParameterPolynomials C Q)

variable (C Q w lamPlus) in
/-- A diagram of coloured strands as an element below. -/
def belowValue : RedAlgebra hQ.toOther lamPlus (μ + g) →ₗ[k]
    TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0) :=
  (toBelow C Q w lamPlus 0 hν hg hQ).toLinearMap ∘ₗ cornerValue hQ.toOther lamPlus (μ + g)

variable (Q lamPlus) in
/-- A diagram of coloured strands as an element above. -/
def topValue : RedAlgebra hQ.toOther (lamPlus ∘ gapSkip (0 : Fin (l + 1))) μ →ₗ[k]
    TensorProductAlgebra Q (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν :=
  ((TensorProductAlgebra.otherEquiv hQ _ hν).symm.toAlgHom.comp
    (Canon.TensorProductAlgebra.ofStendhal _ _ _)).toLinearMap ∘ₗ
      cornerValue hQ.toOther (lamPlus ∘ gapSkip (0 : Fin (l + 1))) μ

variable (C Q w lamPlus) in
/-- A diagram beside the box, as an element below. -/
def restBelow : RedAlgebra hQ.toOther (lamPlus ∘ gapSkip (0 : Fin (l + 1))) μ →ₗ[k]
    TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0) where
  toFun b := belowValue C Q w lamPlus hν hg hQ (boxJoin 0 lamPlus hQ.toOther μ g
    (redUnit hQ.toOther _ g ⊗ₜ (redUnit hQ.toOther _ μ * b * redUnit hQ.toOther _ μ)))
  map_add' a b := by
    simp only [mul_add, add_mul, TensorProduct.tmul_add, map_add]
  map_smul' c a := by
    simp only [mul_smul_comm, smul_mul_assoc, TensorProduct.tmul_smul, map_smul, RingHom.id_apply]

/-- The arrangements of the box in front of one arrangement. -/
abbrev frontUnit (t : StendhalTriple (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν) :
    TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0) :=
  toBelow C Q w lamPlus 0 hν hg hQ
    ((frame lamPlus g (isGap_pos_add hν (frontPlace t))).unit hQ.toOther)

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- The arrangements in front of two arrangements are apart. -/
theorem capIdem_mul_frontUnit (t t' : StendhalTriple (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν) :
    capIdem C Q w (frontPlace t') * frontUnit hν hg hQ t =
      if t' = t then capIdem C Q w (frontPlace t') else 0 := by
  split_ifs with h
  · subst h
    exact capIdem_mul_toBelow_unit hν hg hQ _
  · rw [frontUnit, ← Canon.Stendhal.Placement.sum_idem, map_sum,
      ← (tripleEquiv (lam := capPair lamPlus 0) hg).sum_comp, capIdem, finsum_eq_sum_of_fintype]
    refine (Finset.mul_sum _ _ _).trans (Finset.sum_eq_zero fun s _ => ?_)
    refine (Finset.sum_mul _ _ _).trans (Finset.sum_eq_zero fun s' _ => ?_)
    rw [tripleEquiv_apply, toBelow_idem, TensorProductAlgebra.idem_mul_idem_of_ne Q]
    intro e
    have e' := congrArg StendhalTriple.word e
    rw [word_insertTriple, word_insertTriple] at e'
    simp only [frontPlace, CapPlace.pos, CapPlace.triple, Fin.val_zero, List.take_zero,
      List.nil_append, List.drop_zero, Nat.add_zero] at e'
    have hlen : s'.1.word.length = s.word.length := by
      rw [StendhalTriple.length_word, StendhalTriple.length_word]
    exact h (word_injective (List.append_inj e' hlen).2)

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- All units in front together fix the middle arrangements in front. -/
theorem capIdem_mul_sum_frontUnit (t : StendhalTriple (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν) :
    capIdem C Q w (frontPlace t) * ∑ t', frontUnit hν hg hQ t' = capIdem C Q w (frontPlace t) := by
  refine (Finset.mul_sum _ _ _).trans ?_
  simp [capIdem_mul_frontUnit]

omit [Fintype I] in
/-- The unit in front of one arrangement selects its cap. -/
theorem frontClass_frontUnit_mul (t : StendhalTriple (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν)
    (z : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0)) :
    frontClass C Q D w lamPlus ν (frontUnit hν hg hQ t * z) =
      Submodule.Quotient.mk (capTensor C Q w 1 (frontPlace t) z) := by
  refine congrArg Submodule.Quotient.mk ?_
  rw [Finset.sum_eq_single t]
  · simp only [capTensor, ← mul_assoc, capIdem_mul_frontUnit, if_true]
  · intro t' _ hne
    simp only [capTensor, ← mul_assoc, capIdem_mul_frontUnit, if_neg hne, zero_mul, map_zero,
      TensorProduct.tmul_zero]
  · simp

omit [Fintype I] in
/-- All units in front together keep every cap. -/
theorem frontClass_sum_frontUnit_mul
    (z : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0)) :
    frontClass C Q D w lamPlus ν ((∑ t, frontUnit hν hg hQ t) * z) =
      frontClass C Q D w lamPlus ν z := by
  refine congrArg Submodule.Quotient.mk (Finset.sum_congr rfl fun t' _ => ?_)
  simp only [capTensor, ← mul_assoc]
  congr 3
  exact capIdem_mul_sum_frontUnit hν hg hQ t'

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- The sum of the units in front, in coloured strands. -/
theorem restBelow_redUnit :
    restBelow C Q w lamPlus hν hg hQ (redUnit hQ.toOther _ μ) =
      ∑ t, frontUnit hν hg hQ t := by
  show belowValue C Q w lamPlus hν hg hQ _ = _
  rw [(Canon.Stendhal.isIdempotentElem_redUnit _ _ μ).eq,
    (Canon.Stendhal.isIdempotentElem_redUnit _ _ μ).eq, redUnit, redUnit, TensorProduct.tmul_sum,
    map_sum, map_sum, ← (tripleEquiv (lam := lamPlus ∘ gapSkip (0 : Fin (l + 1))) hν).sum_comp]
  refine Finset.sum_congr rfl fun t _ => ?_
  exact congrArg (toBelow C Q w lamPlus 0 hν hg hQ)
    (cornerValue_boxJoin_redUnit (j := (0 : Fin (l + 1))) rfl (t.toTriple hν))

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- Diagrams beside the box multiply. -/
theorem restBelow_mul
    (a b : RedAlgebra hQ.toOther (lamPlus ∘ gapSkip (0 : Fin (l + 1))) μ) :
    restBelow C Q w lamPlus hν hg hQ (a * redUnit hQ.toOther _ μ * b) =
      restBelow C Q w lamPlus hν hg hQ a * restBelow C Q w lamPlus hν hg hQ b := by
  set u := redUnit hQ.toOther (Stendhal.boxLabels lamPlus (0 : Fin (l + 1))) g with hu
  set u' := redUnit hQ.toOther (lamPlus ∘ gapSkip (0 : Fin (l + 1))) μ with hu'
  have huu : u * u = u := (Canon.Stendhal.isIdempotentElem_redUnit _ _ _).eq
  have huu' : u' * u' = u' := (Canon.Stendhal.isIdempotentElem_redUnit _ _ _).eq
  have hmid : boxJoin 0 lamPlus hQ.toOther μ g (u ⊗ₜ u') * redUnit hQ.toOther _ (μ + g) =
      boxJoin 0 lamPlus hQ.toOther μ g (u ⊗ₜ u') :=
    (redUnit_boxJoin_redUnit (j := (0 : Fin (l + 1))) rfl).2
  show toBelow C Q w lamPlus 0 hν hg hQ _ = toBelow C Q w lamPlus 0 hν hg hQ _ * _
  show _ = _ * toBelow C Q w lamPlus 0 hν hg hQ _
  rw [← map_mul, ← cornerValue_mul]
  refine congrArg (fun r => toBelow C Q w lamPlus 0 hν hg hQ
    (cornerValue hQ.toOther lamPlus (μ + g) r)) ?_
  rw [show u ⊗ₜ[k] (u' * a * u') = (u * u) ⊗ₜ[k] (u' * a * u' * u') by
      rw [huu, mul_assoc (u' * a), huu'],
    boxJoin_mul_tmul, mul_assoc _ (boxJoin 0 lamPlus hQ.toOther μ g (u ⊗ₜ u')), hmid,
    ← boxJoin_mul_tmul, ← boxJoin_mul_tmul, huu, huu, mul_assoc (u' * a) u' u', huu']
  simp only [← mul_assoc]
  rw [mul_assoc (u' * a) u' u', huu']

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- A diagram beside the box is one below. -/
theorem restBelow_eq (b : RedAlgebra hQ.toOther (lamPlus ∘ gapSkip (0 : Fin (l + 1))) μ) :
    restBelow C Q w lamPlus hν hg hQ b = belowValue C Q w lamPlus hν hg hQ
      (boxJoin 0 lamPlus hQ.toOther μ g (redUnit hQ.toOther _ g ⊗ₜ
        (redUnit hQ.toOther _ μ * b * redUnit hQ.toOther _ μ))) := rfl

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- A diagram without value beside the box has none below. -/
theorem restBelow_eq_zero {b : RedAlgebra hQ.toOther (lamPlus ∘ gapSkip (0 : Fin (l + 1))) μ}
    (h : cornerValue hQ.toOther _ μ b = 0) : restBelow C Q w lamPlus hν hg hQ b = 0 := by
  rw [restBelow_eq, belowValue, LinearMap.comp_apply, cornerValue_eq_zero_of_mem_redIdeal
    (boxJoin_mem_redIdeal (Or.inr (redUnit_mul_mul_mem_redIdeal h))), map_zero]

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
include hg in
/-- The position below of a position beside the box. -/
theorem size_embedContent_add (p : ℕ) :
    Canon.KLR.size (embedContent (boxColour (0 : Fin (l + 1))) g 2) + p =
      boxShiftPos 0 (Multiset.card (capContent C w lamPlus (0 : Fin (l + 1)))) p := by
  have hnum : Canon.KLR.size g = Multiset.card (capContent C w lamPlus (0 : Fin (l + 1))) := by
    rw [Canon.KLR.size, hg]
  rw [← Canon.KLR.size_eq_of_mapDomain_eq (strandColour I (boxColour (0 : Fin (l + 1)))) rfl,
    Canon.Stendhal.size_redContent, boxShiftPos, if_neg (Nat.not_lt_zero p), hnum]
  omega

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- A dot beside the box. -/
theorem restBelow_x (p : ℕ) :
    restBelow C Q w lamPlus hν hg hQ (Canon.KLR.x _ _ p) =
      dotPos Q lamPlus (boxShiftPos 0 (Multiset.card (capContent C w lamPlus (0 : Fin (l + 1))))
        p) *
        ∑ t, frontUnit hν hg hQ t := by
  set u' := redUnit hQ.toOther (lamPlus ∘ gapSkip (0 : Fin (l + 1))) μ with hu'
  have hux : u' * Canon.KLR.x _ _ p * u' = Canon.KLR.x _ _ p * u' := by
    have hcx : u' * Canon.KLR.x _ _ p = Canon.KLR.x _ _ p * u' := by
      rw [hu', redUnit, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => (Canon.KLR.x_mul_e _ p z.toSeq).symm
    rw [hcx, mul_assoc, (Canon.Stendhal.isIdempotentElem_redUnit _ _ _).eq]
  rw [← restBelow_redUnit, restBelow_eq, restBelow_eq, hux,
    (Canon.Stendhal.isIdempotentElem_redUnit _ _ μ).eq,
    (Canon.Stendhal.isIdempotentElem_redUnit _ _ μ).eq, belowValue, LinearMap.comp_apply,
    LinearMap.comp_apply, boxJoin_mul_x, cornerValue_mul_of_rest, cornerValue_x,
    AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, map_mul,
    size_embedContent_add hg, toBelow_apply, StendhalAlgebra.ofOther_x]
  rfl

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- A crossing beside the box moves the unit in front of an arrangement. -/
theorem crossPos_mul_frontUnit (p : ℕ)
    (t : StendhalTriple (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν) :
    crossPos Q lamPlus (boxShiftPos 0 (Multiset.card (capContent C w lamPlus (0 : Fin (l + 1))))
      p) *
        frontUnit hν hg hQ t =
      frontUnit hν hg hQ (t.swapPos p) * crossPos Q lamPlus
        (boxShiftPos 0 (Multiset.card (capContent C w lamPlus (0 : Fin (l + 1)))) p) ∧
    crossPos Q lamPlus (boxShiftPos 0 (Multiset.card (capContent C w lamPlus (0 : Fin (l + 1))))
      p) *
        capIdem C Q w (frontPlace t) =
      capIdem C Q w (frontPlace (t.swapPos p)) * crossPos Q lamPlus
        (boxShiftPos 0 (Multiset.card (capContent C w lamPlus (0 : Fin (l + 1)))) p) := by
  set p' := boxShiftPos 0 (Multiset.card (capContent C w lamPlus (0 : Fin (l + 1)))) p with hp'
  have hnum : Canon.KLR.size g = Multiset.card (capContent C w lamPlus (0 : Fin (l + 1))) := by
    rw [Canon.KLR.size, hg]
  have hcross : toBelow C Q w lamPlus 0 hν hg hQ (Canon.StendhalAlgebra.tau _ _ _ p') =
      crossPos Q lamPlus p' := by rw [toBelow_apply, StendhalAlgebra.ofOther_tau]; rfl
  have key : ∀ z : Triple g 2, crossPos Q lamPlus p' * toBelow C Q w lamPlus 0 hν hg hQ
        ((frame lamPlus g (isGap_pos_add hν (frontPlace t))).idem hQ.toOther z) =
      toBelow C Q w lamPlus 0 hν hg hQ
          ((frame lamPlus g (isGap_pos_add hν (frontPlace (t.swapPos p)))).idem hQ.toOther z) *
        crossPos Q lamPlus p' := fun z => by
    rw [Stendhal.idem_frame, Stendhal.idem_frame, ← hcross, ← map_mul, ← map_mul,
      Canon.StendhalAlgebra.tau_mul_e]
    congr 3
    refine Canon.Stendhal.Triple.ext ?_
    show Canon.KLR.swapAt ([] ++ z.1 ++ t.word) p' = [] ++ z.1 ++ (t.swapPos p).word
    rw [word_swapPos, List.nil_append, ← Canon.KLR.swapAt_append_right, hp', boxShiftPos,
      if_neg (Nat.not_lt_zero p), z.length_eq, hnum]
    congr 1
    omega
  constructor
  · rw [frontUnit, frontUnit, ← Canon.Stendhal.Placement.sum_idem,
      ← Canon.Stendhal.Placement.sum_idem, map_sum, map_sum]
    refine (Finset.mul_sum _ _ _).trans (Eq.trans ?_ (Finset.sum_mul _ _ _).symm)
    exact Finset.sum_congr rfl fun z _ => key z
  · simp only [capIdem, finsum_eq_sum_of_fintype]
    refine (Finset.mul_sum _ _ _).trans (Eq.trans ?_ (Finset.sum_mul _ _ _).symm)
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← toBelow_idem hν hg hQ, ← toBelow_idem hν hg hQ]
    exact key _

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- A crossing beside the box. -/
theorem restBelow_tau (p : ℕ) :
    restBelow C Q w lamPlus hν hg hQ (Canon.KLR.tau _ _ p) =
      crossPos Q lamPlus
          (boxShiftPos 0 (Multiset.card (capContent C w lamPlus (0 : Fin (l + 1)))) p) *
        ∑ t, frontUnit hν hg hQ t := by
  set u := redUnit hQ.toOther (Stendhal.boxLabels lamPlus (0 : Fin (l + 1))) g with hu
  set u' := redUnit hQ.toOther (lamPlus ∘ gapSkip (0 : Fin (l + 1))) μ with hu'
  set p' := boxShiftPos 0 (Multiset.card (capContent C w lamPlus (0 : Fin (l + 1)))) p with hp'
  have huu : u * u = u := (Canon.Stendhal.isIdempotentElem_redUnit _ _ _).eq
  have hU : belowValue C Q w lamPlus hν hg hQ (boxJoin 0 lamPlus hQ.toOther μ g (u ⊗ₜ u')) =
      ∑ t, frontUnit hν hg hQ t := by
    rw [← restBelow_redUnit, restBelow_eq, (Canon.Stendhal.isIdempotentElem_redUnit _ _ μ).eq,
      (Canon.Stendhal.isIdempotentElem_redUnit _ _ μ).eq]
  have hsplit : restBelow C Q w lamPlus hν hg hQ (Canon.KLR.tau _ _ p) =
      (∑ t, frontUnit hν hg hQ t) * (crossPos Q lamPlus p' * ∑ t, frontUnit hν hg hQ t) := by
    rw [restBelow_eq, show u ⊗ₜ[k] (u' * Canon.KLR.tau _ _ p * u') =
        (u * u) ⊗ₜ[k] (u' * (Canon.KLR.tau _ _ p * u')) by rw [huu, mul_assoc],
      boxJoin_mul_tmul, boxJoin_mul_tau, belowValue, LinearMap.comp_apply,
      cornerValue_rest_mul, cornerValue_mul_of_rest, cornerValue_tau, AlgHom.toLinearMap_apply,
      map_mul, map_mul, ← hU,
      size_embedContent_add hg, toBelow_apply _ _ _ (Canon.StendhalAlgebra.tau _ _ _ p'),
      StendhalAlgebra.ofOther_tau]
    rfl
  have hcomm : crossPos Q lamPlus p' * ∑ t, frontUnit hν hg hQ t =
      (∑ t, frontUnit hν hg hQ t) * crossPos Q lamPlus p' := by
    refine (Finset.mul_sum _ _ _).trans (Eq.trans ?_ (Finset.sum_mul _ _ _).symm)
    exact Fintype.sum_bijective
      (fun t : StendhalTriple (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν => t.swapPos p)
      (Function.Involutive.bijective (f := fun t : StendhalTriple
        (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν => t.swapPos p) fun t => t.swapPos_swapPos p)
      _ _ fun t =>
        (crossPos_mul_frontUnit hν hg hQ p t).1
  have hUU : (∑ t, frontUnit hν hg hQ t) * (∑ t, frontUnit hν hg hQ t) =
      ∑ t, frontUnit hν hg hQ t := by
    rw [← restBelow_redUnit, ← restBelow_mul,
      (Canon.Stendhal.isIdempotentElem_redUnit _ _ μ).eq,
      (Canon.Stendhal.isIdempotentElem_redUnit _ _ μ).eq]
  rw [hsplit, hcomm, ← mul_assoc, hUU]

omit [Fintype I] in
/-- An element above acts on the classes in front by a diagram beside the box, for one diagram of
each value. -/
theorem exists_restBelow_smul
    (v : Canon.StendhalAlgebra hQ.toOther (lamPlus ∘ gapSkip (0 : Fin (l + 1))) μ) :
    ∃ b, cornerValue hQ.toOther _ μ b = v ∧ ∀ z,
      frontClass C Q D w lamPlus ν (restBelow C Q w lamPlus hν hg hQ b * z) =
        ((TensorProductAlgebra.otherEquiv hQ _ hν).symm
            (Canon.TensorProductAlgebra.ofStendhal _ _ _ v) ⊗ₜ[k]
          (1 : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0))) •
            frontClass C Q D w lamPlus ν z := by
  have hone : restBelow C Q w lamPlus hν hg hQ (redUnit hQ.toOther _ μ) =
      ∑ t, frontUnit hν hg hQ t := restBelow_redUnit hν hg hQ
  have hval : ∀ y : Canon.StendhalAlgebra hQ.toOther (lamPlus ∘ gapSkip (0 : Fin (l + 1))) μ,
      (TensorProductAlgebra.otherEquiv hQ _ hν).symm
        (Canon.TensorProductAlgebra.ofStendhal _ _ _ y) =
      TensorProductAlgebra.mk Q _ (StendhalAlgebra.ofOther hQ _ hν y) :=
    fun y => TensorProductAlgebra.ofOther_ofStendhal hQ _ y
  induction v using Canon.StendhalAlgebra.induction with
  | algebraMap c =>
    refine ⟨c • redUnit hQ.toOther _ μ, by
      rw [map_smul, cornerValue_redUnit, Algebra.algebraMap_eq_smul_one], fun z => ?_⟩
    rw [map_smul, smul_mul_assoc, map_smul, hone, frontClass_sum_frontUnit_mul,
      Algebra.algebraMap_eq_smul_one, map_smul, map_smul, map_one, map_one,
      ← TensorProduct.smul_tmul', smul_assoc]
    exact congrArg (c • ·) (one_smul _ _).symm
  | add a b ha hb =>
    obtain ⟨⟨x, hx, he⟩, ⟨x', hx', he'⟩⟩ := And.intro ha hb
    refine ⟨x + x', by rw [map_add, hx, hx'], fun z => ?_⟩
    rw [map_add, add_mul, map_add, he, he', map_add, map_add, TensorProduct.add_tmul, add_smul]
  | mul a b ha hb =>
    obtain ⟨⟨x, hx, he⟩, ⟨x', hx', he'⟩⟩ := And.intro ha hb
    refine ⟨x * redUnit hQ.toOther _ μ * x', by rw [cornerValue_mul, hx, hx'], fun z => ?_⟩
    rw [restBelow_mul, mul_assoc, he, he', smul_smul]
    refine congrArg (· • _) ((tmul_mul_tmul_eq _ _ _ _).trans ?_)
    rw [map_mul, map_mul, one_mul]
  | e W =>
    obtain ⟨t, rfl⟩ := (tripleEquiv (lam := lamPlus ∘ gapSkip (0 : Fin (l + 1))) hν).surjective W
    refine ⟨Canon.KLR.e _ (t.toTriple hν).toSeq, cornerValue_e _, fun z => ?_⟩
    have hb : restBelow C Q w lamPlus hν hg hQ (Canon.KLR.e _ (t.toTriple hν).toSeq) =
        frontUnit hν hg hQ t := by
      rw [restBelow_eq, redUnit_mul_toSeq, toSeq_mul_redUnit]
      exact congrArg (toBelow C Q w lamPlus 0 hν hg hQ)
        (cornerValue_boxJoin_redUnit (j := (0 : Fin (l + 1))) rfl (t.toTriple hν))
    rw [hb, frontClass_frontUnit_mul, hval, tripleEquiv_apply, StendhalAlgebra.ofOther_e,
      tripleEquiv_symm_toTriple, TensorProductAlgebra.mk_idem]
    show _ = Submodule.Quotient.mk _
    refine congrArg Submodule.Quotient.mk ?_
    show _ = (_ : TensorProductAlgebra Q (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν ⊗[k]
      TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0)) * _
    rw [Finset.mul_sum, Finset.sum_eq_single t]
    · rw [tmul_one_mul_capTensor, mul_one, capTensor, capTensor, one_mul]
      exact congrArg (· ⊗ₜ _) (TensorProductAlgebra.idem_mul_idem Q _ t).symm
    · intro t' _ hne
      rw [tmul_one_mul_capTensor, mul_one, capTensor]
      show (TensorProductAlgebra.idem Q _ t * TensorProductAlgebra.idem Q _ t') ⊗ₜ _ = _
      rw [TensorProductAlgebra.idem_mul_idem_of_ne Q _ (Ne.symm hne), TensorProduct.zero_tmul]
    · simp
  | x p =>
    refine ⟨Canon.KLR.x _ _ p, cornerValue_x p, fun z => ?_⟩
    rw [restBelow_x, hval, StendhalAlgebra.ofOther_x]
    refine ((Submodule.Quotient.eq _).2 ?_).symm
    show (dotPos Q _ p ⊗ₜ[k] (1 : TensorProductAlgebra Q lamPlus _)) * _ - _ ∈ _
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine sum_mem fun t _ => ?_
    have hd := dotPos_capTensor_mem (C := C) (Q := Q) (D := D) (w := w) (frontPlace t) p
    rw [tmul_one_mul_capTensor, mul_one] at hd
    have h2 := capTensor_congr hd (z' := z)
    rw [tmul_one_mul_capTensor, mul_one]
    convert h2 using 2
    simp only [capTensor, show (frontPlace t).pos + ((0 : Fin (l + 1)) : ℕ) = 0 from rfl]
    congr 2
    simp only [← mul_assoc, capIdem_mul_dotPos]
    simp only [mul_assoc]
    rw [← mul_assoc (capIdem C Q w (frontPlace t)) (∑ _, _), capIdem_mul_sum_frontUnit,
      ← mul_assoc (capIdem C Q w (frontPlace t)) (capIdem C Q w (frontPlace t)), capIdem_mul_self]
  | tau p =>
    refine ⟨Canon.KLR.tau _ _ p, cornerValue_tau p, fun z => ?_⟩
    rw [restBelow_tau, hval, StendhalAlgebra.ofOther_tau]
    refine ((Submodule.Quotient.eq _).2 ?_).symm
    show (crossPos Q _ p ⊗ₜ[k] (1 : TensorProductAlgebra Q lamPlus _)) * _ - _ ∈ _
    rw [Finset.mul_sum, ← (Function.Involutive.bijective (f := fun t : StendhalTriple
      (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν => t.swapPos p)
        fun t => t.swapPos_swapPos p).sum_comp fun t => capTensor C Q w 1 (frontPlace t) _,
      ← Finset.sum_sub_distrib]
    refine sum_mem fun t _ => ?_
    have hd := crossPos_capTensor_mem (C := C) (Q := Q) (D := D) (w := w) (x := frontPlace t)
      (y := frontPlace (t.swapPos p)) (p := p) rfl rfl (Nat.succ_ne_zero p)
    rw [tmul_one_mul_capTensor, mul_one] at hd
    have h2 := capTensor_congr hd (z' := z)
    rw [tmul_one_mul_capTensor, mul_one]
    convert h2 using 2
    simp only [capTensor, show (frontPlace t).pos + ((0 : Fin (l + 1)) : ℕ) = 0 from rfl]
    congr 2
    simp only [← mul_assoc]
    rw [← (crossPos_mul_frontUnit hν hg hQ p t).2]
    simp only [mul_assoc]
    rw [← mul_assoc (capIdem C Q w (frontPlace t)) (∑ _, _), capIdem_mul_sum_frontUnit,
      ← mul_assoc (capIdem C Q w (frontPlace t)) (capIdem C Q w (frontPlace t)), capIdem_mul_self]

omit [Fintype I] in
/-- **The algebra above a cup at the first place acts by juxtaposition.** -/
theorem tmul_one_smul_frontClass
    (b : RedAlgebra hQ.toOther (lamPlus ∘ gapSkip (0 : Fin (l + 1))) μ)
    (z : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0)) :
    (topValue Q lamPlus hν hQ b ⊗ₜ[k]
        (1 : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0))) •
      frontClass C Q D w lamPlus ν z =
        frontClass C Q D w lamPlus ν (restBelow C Q w lamPlus hν hg hQ b * z) := by
  obtain ⟨b', hb', he⟩ := exists_restBelow_smul (D := D) hν hg hQ (cornerValue hQ.toOther _ μ b)
  have h0 : restBelow C Q w lamPlus hν hg hQ (b - b') = 0 :=
    restBelow_eq_zero hν hg hQ (by rw [map_sub, hb', sub_self])
  rw [map_sub, sub_eq_zero] at h0
  rw [h0, he]
  rfl

end FloerLinks.Webster.CupFirst

end
