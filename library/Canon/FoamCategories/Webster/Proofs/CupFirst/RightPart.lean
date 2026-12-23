import Canon.FoamCategories.Webster.Proofs.CupFirst.BoxTor
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.CornerMap

/-!
# The part of the diagrams below that ends in the box at the first place

Below a box in front of one arrangement of the strands beside it the diagrams are the values of
coloured diagrams that end in the box juxtaposed with that arrangement. Such a value is zero
exactly when the diagram is violated or a red dot between triples, and a diagram of the box below
acts through its class in the algebra of the box.

## Main definitions

* `FloerLinks.Webster.CupFirst.boxBlockClass`: the class of a coloured diagram of the box.
* `FloerLinks.Webster.CupFirst.boxColumn`: the box in front of one arrangement, coloured.
* `FloerLinks.Webster.CupFirst.endingValue`: the value of a diagram above it.
* `FloerLinks.Webster.CupFirst.rightPartValue`: that value, in the part at the box.

## Main statements

* `FloerLinks.Webster.CupFirst.endingValue_eq_zero_iff`: the kernel.
* `FloerLinks.Webster.CupFirst.endingValue_mul_boxJoin`: the action of the box.
* `FloerLinks.Webster.CupFirst.rightPartValue_surjective`,
  `FloerLinks.Webster.CupFirst.rightPartValue_eq_zero_iff`,
  `FloerLinks.Webster.CupFirst.rightPartValue_mul_boxJoin`: the same for the part at the box.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster.CupFirst

open FoamCat.Webster KLR KLR.CupCap QuantumGroup MulOpposite
open KLR.StendhalTriple
open Canon.Stendhal (RedAlgebra redUnit redIdeal blackFirst cornerMap_eq_zero_iff)
open FloerLinks.Webster.Stendhal (frame boxLabels violatedPart)
open FloerLinks.Webster.RedKLR
open scoped TensorProduct Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} [Fintype I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {w : List I} {l : ℕ}
  {lamPlus : Fin (l + 2) → I → ℕ} {ν : Multiset I} {μ g : I →₀ ℕ}
  (hν : Finsupp.toMultiset μ = ν)
  (hg : Finsupp.toMultiset g = capContent C w lamPlus (0 : Fin (l + 1)))
  (hQ : IsParameterPolynomials C Q)

variable (C Q w lamPlus) in
/-- The class of a coloured diagram of the box in the algebra of the box. -/
def boxBlockClass : RedAlgebra hQ.toOther (boxLabels lamPlus (0 : Fin (l + 1))) g →ₗ[k]
    Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ) :=
  ((TensorProductAlgebra.otherEquiv hQ (capPair lamPlus (0 : Fin (l + 1))) hg).symm.toAlgHom.comp
    (Canon.TensorProductAlgebra.ofStendhal hQ.toOther
      (boxLabels lamPlus (0 : Fin (l + 1))) g)).toLinearMap ∘ₗ
        cornerValue hQ.toOther (boxLabels lamPlus (0 : Fin (l + 1))) g

variable (lamPlus g) in
/-- The box in front of one arrangement of the other strands, on coloured strands. -/
abbrev boxColumn (t : StendhalTriple (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν) :
    RedAlgebra hQ.toOther lamPlus (μ + g) :=
  boxJoin 0 lamPlus hQ.toOther μ g
    (redUnit hQ.toOther _ g ⊗ₜ Canon.KLR.e _ (t.toTriple hν).toSeq)

variable {hν hQ} in
omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- The column is idempotent. -/
theorem boxColumn_mul_self (t : StendhalTriple (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν) :
    boxColumn lamPlus g hν hQ t * boxColumn lamPlus g hν hQ t = boxColumn lamPlus g hν hQ t := by
  rw [boxColumn, ← boxJoin_mul_tmul, (Canon.Stendhal.isIdempotentElem_redUnit _ _ g).eq,
    Canon.KLR.e_mul_self]

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- Its value is the box placed in front. -/
theorem belowValue_boxColumn (t : StendhalTriple (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν) :
    belowValue C Q w lamPlus hν hg hQ (boxColumn lamPlus g hν hQ t) =
      frontUnit hν hg hQ t :=
  congrArg (toBelow C Q w lamPlus 0 hν hg hQ)
    (cornerValue_boxJoin_redUnit (j := (0 : Fin (l + 1))) rfl (t.toTriple hν))

variable (C Q w lamPlus) in
/-- The value of a diagram above the box in front of one arrangement. -/
def endingValue (t : StendhalTriple (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν) :
    RedAlgebra hQ.toOther lamPlus (μ + g) →ₗ[k]
      TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0) :=
  belowValue C Q w lamPlus hν hg hQ ∘ₗ LinearMap.mulRight k (boxColumn lamPlus g hν hQ t)

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- The value of a diagram above the column. -/
theorem endingValue_apply (t : StendhalTriple (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν)
    (z : RedAlgebra hQ.toOther lamPlus (μ + g)) :
    endingValue C Q w lamPlus hν hg hQ t z =
      belowValue C Q w lamPlus hν hg hQ z * frontUnit hν hg hQ t := by
  rw [← belowValue_boxColumn]
  show toBelow C Q w lamPlus 0 hν hg hQ (cornerValue hQ.toOther lamPlus (μ + g)
    (z * boxColumn lamPlus g hν hQ t)) = _
  rw [boxColumn, cornerValue_mul_of_left (j := (0 : Fin (l + 1))) rfl, map_mul]
  rfl

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- The values fix the box in front. -/
theorem endingValue_mul_frontUnit (t : StendhalTriple (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν)
    (z : RedAlgebra hQ.toOther lamPlus (μ + g)) :
    endingValue C Q w lamPlus hν hg hQ t z * frontUnit hν hg hQ t =
      endingValue C Q w lamPlus hν hg hQ t z := by
  rw [endingValue_apply, mul_assoc, frontUnit, ← map_mul,
    ← Canon.Stendhal.Placement.hom_one, ← map_mul, one_mul]

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- They are all that fix it. -/
theorem exists_endingValue_eq (t : StendhalTriple (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν)
    {y : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0)}
    (hy : y * frontUnit hν hg hQ t = y) :
    ∃ z, endingValue C Q w lamPlus hν hg hQ t z = y := by
  obtain ⟨x, hx⟩ := toBelow_surjective hν hg hQ y
  obtain ⟨z, rfl⟩ := cornerValue_surjective x
  refine ⟨z, ?_⟩
  rw [endingValue_apply]
  exact (congrArg (· * frontUnit hν hg hQ t) hx).trans hy

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- **A value is zero exactly for what is violated or a red dot between triples.** -/
theorem endingValue_eq_zero_iff (t : StendhalTriple (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν)
    (z : RedAlgebra hQ.toOther lamPlus (μ + g)) :
    endingValue C Q w lamPlus hν hg hQ t z = 0 ↔
      redUnit hQ.toOther lamPlus (μ + g) * (z * boxColumn lamPlus g hν hQ t) ∈
        blackFirst hQ.toOther lamPlus (μ + g) ⊔
          (redIdeal hQ.toOther lamPlus (μ + g)).restrictScalars k := by
  rw [← show redUnit hQ.toOther lamPlus (μ + g) * (z * boxColumn lamPlus g hν hQ t) *
      redUnit hQ.toOther lamPlus (μ + g) =
      redUnit hQ.toOther lamPlus (μ + g) * (z * boxColumn lamPlus g hν hQ t) by
    rw [mul_assoc, mul_assoc z, boxColumn, boxJoin_redUnit_mul_redUnit (j := (0 : Fin (l + 1)))
      rfl], ← cornerMap_eq_zero_iff, ← ofStendhal_cornerValue]
  exact toBelow_eq_zero_iff hν hg hQ

omit [Fintype I] in
/-- The box placed in front, on the class of a coloured diagram. -/
theorem placedBox_boxBlockClass (t : StendhalTriple (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν)
    (d : RedAlgebra hQ.toOther (boxLabels lamPlus (0 : Fin (l + 1))) g) :
    placedBox C Q w lamPlus t (boxBlockClass C Q w lamPlus hg hQ d) =
      toBelow C Q w lamPlus 0 hν hg hQ ((frame lamPlus g (isGap_pos_add hν (frontPlace t))).hom
        hQ.toOther (cornerValue hQ.toOther (boxLabels lamPlus (0 : Fin (l + 1))) g d)) := by
  obtain rfl : μ = Multiset.toFinsupp ν := by rw [← hν, Finsupp.toMultiset_toFinsupp]
  obtain rfl : g = Multiset.toFinsupp (capContent C w lamPlus 0) := by
    rw [← hg, Finsupp.toMultiset_toFinsupp]
  show (TensorProductAlgebra.otherEquiv _ lamPlus _).symm
    (Canon.Stendhal.Placement.quotientHom (Fact.out : IsParameterPolynomials C Q).toOther _
      (hπ := isViolated_frame_place C w lamPlus t) (TensorProductAlgebra.otherEquiv
        (Fact.out : IsParameterPolynomials C Q) (capPair lamPlus (0 : Fin (l + 1)))
        (Multiset.toFinsupp_toMultiset _) ((TensorProductAlgebra.otherEquiv hQ
          (capPair lamPlus (0 : Fin (l + 1))) hg).symm
          (Canon.TensorProductAlgebra.ofStendhal _ _ _ (cornerValue hQ.toOther _ _ d))))) = _
  rw [AlgEquiv.apply_symm_apply, Canon.Stendhal.Placement.quotientHom_ofStendhal]
  rfl

omit [Fintype I] in
/-- The unit of the box placed in front, for any names of the contents. -/
theorem placedBox_one_eq (t : StendhalTriple (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν) :
    placedBox C Q w lamPlus t 1 = frontUnit hν hg hQ t := by
  obtain rfl : μ = Multiset.toFinsupp ν := by rw [← hν, Finsupp.toMultiset_toFinsupp]
  obtain rfl : g = Multiset.toFinsupp (capContent C w lamPlus 0) := by
    rw [← hg, Finsupp.toMultiset_toFinsupp]
  exact placedBox_one t

omit [Fintype I] in
/-- **A diagram of the box below acts through its class.** -/
theorem endingValue_mul_boxJoin (t : StendhalTriple (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν)
    (z : RedAlgebra hQ.toOther lamPlus (μ + g))
    {d : RedAlgebra hQ.toOther (boxLabels lamPlus (0 : Fin (l + 1))) g}
    (hd : redUnit hQ.toOther _ g * d * redUnit hQ.toOther _ g = d) :
    endingValue C Q w lamPlus hν hg hQ t (z * boxJoin 0 lamPlus hQ.toOther μ g (d ⊗ₜ 1)) =
      endingValue C Q w lamPlus hν hg hQ t z *
        placedBox C Q w lamPlus t (boxBlockClass C Q w lamPlus hg hQ d) := by
  refine Eq.trans ?_ (congrArg (endingValue C Q w lamPlus hν hg hQ t z * ·)
    ((congrArg (toBelow C Q w lamPlus 0 hν hg hQ)
      (cornerValue_boxJoin (j := (0 : Fin (l + 1))) rfl (t.toTriple hν) d)).trans
        (placedBox_boxBlockClass hν hg hQ t d).symm))
  rw [hd]
  set b := boxColumn lamPlus g hν hQ t with hb
  set bd := boxJoin 0 lamPlus hQ.toOther μ g (d ⊗ₜ Canon.KLR.e _ (t.toTriple hν).toSeq)
  have hu := (Canon.Stendhal.isIdempotentElem_redUnit hQ.toOther
    (boxLabels lamPlus (0 : Fin (l + 1))) g).eq
  have hud : redUnit hQ.toOther _ g * d = d := by
    rw [← hd, ← mul_assoc, ← mul_assoc, hu]
  have hdu : d * redUnit hQ.toOther _ g = d := by
    rw [← hd, mul_assoc, hu]
  have h : boxJoin 0 lamPlus hQ.toOther μ g (d ⊗ₜ 1) * b = b * bd := by
    rw [hb, boxColumn, ← boxJoin_mul_tmul, ← boxJoin_mul_tmul, hdu, hud, one_mul,
      Canon.KLR.e_mul_self]
  show belowValue C Q w lamPlus hν hg hQ (z * _ * b) =
    belowValue C Q w lamPlus hν hg hQ (z * b) * _
  rw [mul_assoc, h, ← mul_assoc]
  have hbU : z * b = z * b * redUnit hQ.toOther lamPlus (μ + g) := by
    rw [mul_assoc, hb, boxColumn, boxJoin_redUnit_mul_redUnit (j := (0 : Fin (l + 1))) rfl]
  conv_lhs => rw [hbU]
  show toBelow C Q w lamPlus 0 hν hg hQ (cornerValue _ _ _ _) = _
  rw [cornerValue_mul, map_mul]
  rfl

omit [Fintype I] in
/-- The scalars pass the action of the box on the part at the box. -/
instance isScalarTower_boxRightPart (t : StendhalTriple (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν) :
    IsScalarTower k
      (Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ))ᵐᵒᵖ
      (BoxRightPart C Q w t) :=
  ⟨fun c b y => Subtype.ext (unop_injective (by
    show y.1.unop * placedBox C Q w lamPlus t (c • b.unop) =
      c • (y.1.unop * placedBox C Q w lamPlus t b.unop)
    rw [map_smul, mul_smul_comm]))⟩

variable (C Q w lamPlus) in
/-- The value of a diagram above the box in front of one arrangement, in the part at the box. -/
def rightPartValue (t : StendhalTriple (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν) :
    RedAlgebra hQ.toOther lamPlus (μ + g) →ₗ[k] BoxRightPart C Q w t where
  toFun z := ⟨op (endingValue C Q w lamPlus hν hg hQ t z), unop_injective (by
    show endingValue C Q w lamPlus hν hg hQ t z * placedBox C Q w lamPlus t 1 = _
    rw [placedBox_one_eq hν hg hQ]
    exact endingValue_mul_frontUnit hν hg hQ t z)⟩
  map_add' a b := Subtype.ext (congrArg op (map_add (endingValue C Q w lamPlus hν hg hQ t) a b))
  map_smul' c a := Subtype.ext (congrArg op (map_smul (endingValue C Q w lamPlus hν hg hQ t) c a))

omit [Fintype I] in
/-- It is onto. -/
theorem rightPartValue_surjective
    (t : StendhalTriple (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν) :
    Function.Surjective (rightPartValue C Q w lamPlus hν hg hQ t) := fun y => by
  have hy : y.1.unop * placedBox C Q w lamPlus t 1 = y.1.unop := congrArg unop y.2
  rw [placedBox_one_eq hν hg hQ] at hy
  obtain ⟨z, hz⟩ := exists_endingValue_eq hν hg hQ t hy
  exact ⟨z, Subtype.ext (unop_injective hz)⟩

omit [Fintype I] in
/-- **Its kernel.** -/
theorem rightPartValue_eq_zero_iff (t : StendhalTriple (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν)
    (z : RedAlgebra hQ.toOther lamPlus (μ + g)) :
    rightPartValue C Q w lamPlus hν hg hQ t z = 0 ↔
      redUnit hQ.toOther lamPlus (μ + g) * (z * boxColumn lamPlus g hν hQ t) ∈
        blackFirst hQ.toOther lamPlus (μ + g) ⊔
          (redIdeal hQ.toOther lamPlus (μ + g)).restrictScalars k := by
  rw [← endingValue_eq_zero_iff hν hg hQ t z]
  exact Subtype.ext_iff.trans ⟨fun h => congrArg unop h, fun h => congrArg op h⟩

omit [Fintype I] in
/-- **A diagram of the box below acts through its class.** -/
theorem rightPartValue_mul_boxJoin (t : StendhalTriple (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν)
    (z : RedAlgebra hQ.toOther lamPlus (μ + g))
    {d : RedAlgebra hQ.toOther (boxLabels lamPlus (0 : Fin (l + 1))) g}
    (hd : redUnit hQ.toOther _ g * d * redUnit hQ.toOther _ g = d) :
    rightPartValue C Q w lamPlus hν hg hQ t (z * boxJoin 0 lamPlus hQ.toOther μ g (d ⊗ₜ 1)) =
      op (boxBlockClass C Q w lamPlus hg hQ d) • rightPartValue C Q w lamPlus hν hg hQ t z :=
  Subtype.ext (congrArg op (endingValue_mul_boxJoin hν hg hQ t z hd))

end FloerLinks.Webster.CupFirst

end
