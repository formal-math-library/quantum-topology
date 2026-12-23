import Canon.FoamCategories.Webster.Proofs.CupFirst.BoxBelow
import Canon.FoamCategories.Webster.Proofs.CupFirst.Projective
import Canon.Lemmas.FloerLinks.Webster.RestrictionBimodule

/-!
# The cup at the first place is induced from the module of its box

Over the algebra below, the bimodule of a cup at the first place is the module of the box induced
along the box in front of the other strands: the class of a diagram of the box with a diagram of
all strands below it goes to the caps with that diagram below their maxima in front (Webster,
Lemma 7.17).

## Main definitions

* `FloerLinks.Webster.CupFirst.boxRightKilled`: what the box kills, as a right ideal.
* `FloerLinks.Webster.CupFirst.cupInducedHom`: the map from the induced module.

## Main statements

* `FloerLinks.Webster.CupFirst.cupInducedEquiv`: it is an equivalence over the algebra below.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster.CupFirst

open FoamCat.Webster KLR KLR.CupCap QuantumGroup MulOpposite BalancedTensorProduct
open scoped TensorProduct Classical

attribute [local instance] tensorRightModule

variable {I : Type u} [Fintype I] (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsParameterPolynomials C Q)] (D : ℕ) (w : List I)

/-- What is killed in the module of the box, reflected: a right ideal, read as a left ideal of
the opposite algebra. -/
def boxRightKilled (lam mu : I → ℕ) : Ideal (Block C Q w lam mu)ᵐᵒᵖ where
  carrier := {b | (TensorProductAlgebra.flip Q ![lam, mu] b.unop : Block C Q w lam mu) ∈
    (Submodule.span (Block C Q w lam mu) (killed C Q D w lam mu : Set (Block C Q w lam mu)) :
      Submodule (Block C Q w lam mu) (Block C Q w lam mu))}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [unop_add, map_add]
    exact add_mem ha hb
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, unop_zero, map_zero]
    exact zero_mem _
  smul_mem' a b hb := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, unop_mul] at hb ⊢
    rw [TensorProductAlgebra.flip_mul]
    exact Submodule.smul_mem _ _ hb

omit [Fintype I] in
/-- The arrangements away from the middle are killed in the box. -/
theorem op_one_sub_middle_mem (lam mu : I → ℕ) :
    op ((1 : Block C Q w lam mu) -
      ∑ᶠ s : {s : StendhalTriple ![lam, mu] (content C w lam) //
          (s.kappa 0 : ℕ) = 0 ∧ (s.kappa 1 : ℕ) = Multiset.card (content C w lam)},
        TensorProductAlgebra.idem Q ![lam, mu] s.1) ∈ boxRightKilled C Q D w lam mu := by
  set S : Submodule (Block C Q w lam mu) (Block C Q w lam mu) :=
    Submodule.span (Block C Q w lam mu) (killed C Q D w lam mu : Set (Block C Q w lam mu)) with hS
  set T := Finset.univ.filter fun s : StendhalTriple ![lam, mu] (content C w lam) =>
    (s.kappa 0 : ℕ) = 0 ∧ (s.kappa 1 : ℕ) = Multiset.card (content C w lam) with hT
  have hmid : (∑ᶠ s : {s : StendhalTriple ![lam, mu] (content C w lam) //
      (s.kappa 0 : ℕ) = 0 ∧ (s.kappa 1 : ℕ) = Multiset.card (content C w lam)},
      TensorProductAlgebra.idem Q ![lam, mu] s.1) = ∑ s ∈ T, TensorProductAlgebra.idem Q _ s := by
    rw [finsum_eq_sum_of_fintype]
    exact (Finset.sum_subtype T (fun s => by simp [hT]) _).symm
  have e : TensorProductAlgebra.flip Q ![lam, mu] ((1 : Block C Q w lam mu) -
      ∑ s ∈ T, TensorProductAlgebra.idem Q _ s) =
      ∑ s ∈ Finset.univ \ T, TensorProductAlgebra.idem Q _ s := by
    rw [map_sub, map_sum, TensorProductAlgebra.flip_apply Q _ 1, map_one, unop_one,
      Finset.sum_congr rfl fun s _ => TensorProductAlgebra.flip_idem Q _ s,
      ← TensorProductAlgebra.sum_idem Q ![lam, mu],
      ← Finset.sum_sdiff (Finset.subset_univ T), add_sub_cancel_right]
  show (TensorProductAlgebra.flip Q ![lam, mu] _ : Block C Q w lam mu) ∈ S
  refine (congrArg (· ∈ S) ((congrArg _ (congrArg (_ - ·) hmid)).trans e)).mpr
    (sum_mem fun s hs => ?_)
  exact (congrArg (· ∈ S) (mul_one (TensorProductAlgebra.idem Q ![lam, mu] s))).mp
    (idem_mul_mem_span_killed_of_not_middle (by simpa [hT] using hs) 1)

variable {C Q D w} {l : ℕ} {lamPlus : Fin (l + 2) → I → ℕ} {ν : Multiset I}

omit [Fintype I] in
/-- Boxes in front of all arrangements times the box in front of one. -/
theorem boxBelow_mul_placedBox
    (t : StendhalTriple (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν)
    (b c : Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ)) :
    boxBelow C Q w lamPlus ν b * placedBox C Q w lamPlus t c =
      placedBox C Q w lamPlus t (b * c) := by
  rw [boxBelow_apply]
  refine (Finset.sum_mul _ _ _).trans ?_
  rw [Finset.sum_eq_single t, map_mul]
  · intro t' _ hne
    rw [← mul_one b, map_mul, ← one_mul c, map_mul, mul_assoc,
      ← mul_assoc (placedBox C Q w lamPlus t' 1), placedBox_one_mul_placedBox_one hne, zero_mul,
      mul_zero]
  · simp

omit [Fintype I] in
/-- An inserted diagram commutes with the unit of its place. -/
theorem insertDiagram_mul_placedBox_one
    (t : StendhalTriple (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν)
    (v : FreeAlgebra k (StendhalAlgebra.Gen (capPair lamPlus (0 : Fin (l + 1)))
      (capContent C w lamPlus 0))) :
    insertDiagram (frontPlace t) v * placedBox C Q w lamPlus t 1 =
      placedBox C Q w lamPlus t 1 * insertDiagram (frontPlace t) v := by
  rw [placedBox_one]
  exact (insertDiagram_mul_toBelow_unit _ _ _ (frontPlace t) v).2

omit [Fintype I] in
/-- What is killed in the box is killed in front of one arrangement. -/
theorem placedBox_mul_mem_boxKilled
    (t : StendhalTriple (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν)
    {b : Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ)}
    (hb : op b ∈ boxRightKilled C Q D w _ _)
    (z : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0)) :
    placedBox C Q w lamPlus t b * z ∈ boxKilled C Q D w (frontPlace t) := by
  obtain ⟨b', rfl⟩ := TensorProductAlgebra.mk_surjective Q _ b
  obtain ⟨v, rfl⟩ := StendhalAlgebra.mk_surjective Q _ b'
  rw [placedBox_mk, mul_assoc]
  exact Submodule.smul_mem _ (op _) (Submodule.subset_span (Or.inr ⟨v, hb, rfl⟩))

omit [Fintype I] in
/-- What is killed in the box is killed below all maxima in front. -/
theorem frontClass_boxBelow_mul_eq_zero
    {b : (Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ))ᵐᵒᵖ}
    (hb : b ∈ boxRightKilled C Q D w _ _)
    (z : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0)) :
    frontClass C Q D w lamPlus ν (boxBelow C Q w lamPlus ν (unop b) * z) = 0 := by
  rw [boxBelow_apply]
  refine ((congrArg _ (Finset.sum_mul _ _ _)).trans (map_sum _ _ _)).trans
    (Finset.sum_eq_zero fun t _ => ?_)
  have h := placedBox_mul_mem_boxKilled t (b := unop b) hb z
  rw [show placedBox C Q w lamPlus t (unop b) =
      placedBox C Q w lamPlus t 1 * placedBox C Q w lamPlus t (unop b) by rw [← map_mul, one_mul],
    mul_assoc, placedBox_one, frontClass_frontUnit_mul]
  exact (Submodule.Quotient.mk_eq_zero _).2 (capTensor_mem_capRelations h)

variable (C Q D w) in
/-- The module of the box, as a right module over its algebra. -/
abbrev BoxModule (lam mu : I → ℕ) : Type max u v :=
  (Block C Q w lam mu)ᵐᵒᵖ ⧸ boxRightKilled C Q D w lam mu

variable (C Q w lamPlus ν) in
/-- The diagrams below that begin with the box. -/
abbrev BoxRestriction : Type max u v :=
  restrictionBimodule (↑(boxBelow C Q w lamPlus ν) :
    Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ) →ₙ+*
      TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0))

variable (C Q D w lamPlus ν) in
/-- The classes below a diagram of the box, as a function of what stands below it. -/
def cupPairingAux
    (b : (Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ))ᵐᵒᵖ) :
    BoxRestriction C Q w lamPlus ν →+
      (cupBimodule C Q D w lamPlus (0 : Fin (l + 1)) ν).carrier :=
  ((frontClass C Q D w lamPlus ν).toAddMonoidHom.comp
    (AddMonoidHom.mulLeft (boxBelow C Q w lamPlus ν (unop b)))).comp
      (restrictionBimodule _).subtype.toAddMonoidHom

variable (C Q D w lamPlus ν) in
/-- The pairing of the box with the diagrams that begin with it, into the bimodule of the cup. -/
def cupPairing :
    BoxModule C Q D w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ) →+
      BoxRestriction C Q w lamPlus ν →+
        (cupBimodule C Q D w lamPlus (0 : Fin (l + 1)) ν).carrier :=
  QuotientAddGroup.lift _
    (AddMonoidHom.mk' (cupPairingAux C Q D w lamPlus ν) fun b b' => AddMonoidHom.ext fun y => by
      show frontClass C Q D w lamPlus ν (boxBelow C Q w lamPlus ν (unop b + unop b') * y.1) = _
      rw [map_add, add_mul, map_add]
      rfl)
    fun b hb => AddMonoidHom.ext fun y => frontClass_boxBelow_mul_eq_zero hb y.1

omit [Fintype I] in
/-- A right action below is right multiplication of what stands below. -/
theorem op_smul_frontClass (a z : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0)) :
    op a • (show (cupBimodule C Q D w lamPlus (0 : Fin (l + 1)) ν).carrier from
        frontClass C Q D w lamPlus ν z) =
      frontClass C Q D w lamPlus ν (z * a) :=
  belowAction_frontClass a z

omit [Fintype I] in
/-- A diagram of the box passes through the pairing. -/
theorem cupPairing_smul
    (q : BoxModule C Q D w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ))
    (a : Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ))
    (y : BoxRestriction C Q w lamPlus ν) :
    cupPairing C Q D w lamPlus ν (op a • q) y = cupPairing C Q D w lamPlus ν q (a • y) := by
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [← Submodule.Quotient.mk_smul]
  show frontClass C Q D w lamPlus ν (boxBelow C Q w lamPlus ν (unop b * a) * y.1) =
    frontClass C Q D w lamPlus ν
      (boxBelow C Q w lamPlus ν (unop b) * (boxBelow C Q w lamPlus ν a * y.1))
  exact congrArg _ ((congrArg (· * y.1) (map_mul _ _ _)).trans (mul_assoc _ _ _))

variable (C Q D w lamPlus ν) in
/-- The pairing on the induced module. -/
def cupInducedAddHom :
    BalancedTensorProduct
        (Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ))
        (BoxModule C Q D w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ))
        (BoxRestriction C Q w lamPlus ν)
      →+ (cupBimodule C Q D w lamPlus (0 : Fin (l + 1)) ν).carrier :=
  BalancedTensorProduct.lift (cupPairing C Q D w lamPlus ν) cupPairing_smul

omit [Fintype I] in
/-- The pairing keeps the right actions below. -/
theorem cupInducedAddHom_comp_rightAction
    (c : (TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0))ᵐᵒᵖ) :
    (cupInducedAddHom C Q D w lamPlus ν).comp (rightAction c) =
      (DistribSMul.toAddMonoidHom (cupBimodule C Q D w lamPlus (0 : Fin (l + 1)) ν).carrier c).comp
        (cupInducedAddHom C Q D w lamPlus ν) := by
  refine addHom_ext fun q y => ?_
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  exact (congrArg (frontClass C Q D w lamPlus ν)
    (mul_assoc (boxBelow C Q w lamPlus ν (unop b)) y.1 c.unop).symm).trans
    (op_smul_frontClass c.unop (boxBelow C Q w lamPlus ν (unop b) * y.1)).symm

variable (C Q D w lamPlus ν) in
/-- The module of the box induced along the box in front, mapped to the bimodule of the cup. -/
def cupInducedHom :
    BalancedTensorProduct
        (Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ))
        (BoxModule C Q D w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ))
        (BoxRestriction C Q w lamPlus ν)
      →ₗ[(TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0))ᵐᵒᵖ]
        (cupBimodule C Q D w lamPlus (0 : Fin (l + 1)) ν).carrier where
  toFun := cupInducedAddHom C Q D w lamPlus ν
  map_add' := map_add _
  map_smul' c z := DFunLike.congr_fun (cupInducedAddHom_comp_rightAction c) z

omit [Fintype I] in
/-- The map on a class of the box and a diagram below it. -/
theorem cupInducedHom_tmul
    (b : Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ))
    (y : BoxRestriction C Q w lamPlus ν) :
    cupInducedHom C Q D w lamPlus ν (tmulHom _ _ _ (Submodule.Quotient.mk (op b)) y) =
      frontClass C Q D w lamPlus ν (boxBelow C Q w lamPlus ν b * y.1) :=
  rfl

variable (C Q D w lamPlus ν) in
/-- A diagram below, beginning with the box at its unit. -/
def unitTensor : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0) →+
    BalancedTensorProduct
      (Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ))
      (BoxModule C Q D w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ))
      (BoxRestriction C Q w lamPlus ν) :=
  (tmulHom _ _ _ (Submodule.Quotient.mk 1)).comp
    (AddMonoidHom.mk' (fun z => (⟨boxBelow C Q w lamPlus ν 1 * z,
        map_mul_mem_restrictionBimodule 1 z⟩ : BoxRestriction C Q w lamPlus ν))
      fun z z' => Subtype.ext (mul_add _ z z'))

omit [Fintype I] in
/-- Every class is a diagram below at the unit of the box. -/
theorem unitTensor_surjective : Function.Surjective (unitTensor C Q D w lamPlus ν) := fun x => by
  induction x using tmul_induction with
  | zero => exact ⟨0, map_zero _⟩
  | add p q hp hq =>
    obtain ⟨z, rfl⟩ := hp
    obtain ⟨z', rfl⟩ := hq
    exact ⟨z + z', map_add _ _ _⟩
  | tmul q y =>
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    refine ⟨boxBelow C Q w lamPlus ν (unop b) * y.1, ?_⟩
    show tmulHom _ _ _ (Submodule.Quotient.mk 1) _ = _
    conv_rhs => rw [show b = op (unop b) • (1 : (Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc)
      (lamPlus (0 : Fin (l + 1)).succ))ᵐᵒᵖ) from (mul_one b).symm, Submodule.Quotient.mk_smul,
      tmulHom_balanced]
    refine congrArg _ (Subtype.ext ?_)
    show boxBelow C Q w lamPlus ν 1 * (boxBelow C Q w lamPlus ν (unop b) * y.1) =
      boxBelow C Q w lamPlus ν (unop b) * y.1
    rw [← mul_assoc, ← map_mul, one_mul]

omit [Fintype I] in
/-- What every box in front kills vanishes at the unit of the box. -/
theorem unitTensor_eq_zero {z : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0)}
    (h : ∀ t, z ∈ boxKilled C Q D w (frontPlace t)) : unitTensor C Q D w lamPlus ν z = 0 := by
  have key : ∀ (t : StendhalTriple (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν) (c : Block C Q w
      (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ)),
      op c ∈ boxRightKilled C Q D w _ _ → ∀ r,
        unitTensor C Q D w lamPlus ν (placedBox C Q w lamPlus t c * r) = 0 := by
    intro t c hc r
    let y : BoxRestriction C Q w lamPlus ν := ⟨placedBox C Q w lamPlus t 1 * r, by
      show boxBelow C Q w lamPlus ν 1 * (placedBox C Q w lamPlus t 1 * r) = _
      rw [← mul_assoc, boxBelow_mul_placedBox, mul_one]⟩
    show tmulHom _ _ _ (Submodule.Quotient.mk 1) _ = 0
    refine Eq.trans (congrArg _ (show _ = c • y from Subtype.ext ?_)) ?_
    · show boxBelow C Q w lamPlus ν 1 * (placedBox C Q w lamPlus t c * r) =
        boxBelow C Q w lamPlus ν c * (placedBox C Q w lamPlus t 1 * r)
      rw [← mul_assoc, boxBelow_mul_placedBox, one_mul, ← mul_assoc, boxBelow_mul_placedBox,
        mul_one]
    · rw [← tmulHom_balanced, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
        (Submodule.Quotient.mk_eq_zero _).2 hc, map_zero, AddMonoidHom.zero_apply]
  have hsplit : unitTensor C Q D w lamPlus ν z =
      unitTensor C Q D w lamPlus ν (∑ t, placedBox C Q w lamPlus t 1 * z) := by
    refine congrArg (tmulHom _ _ _ (Submodule.Quotient.mk 1)) (Subtype.ext ?_)
    show boxBelow C Q w lamPlus ν 1 * z = boxBelow C Q w lamPlus ν 1 * _
    refine Eq.trans ?_ (congrArg (boxBelow C Q w lamPlus ν 1 * ·)
      ((congrArg (· * z) (boxBelow_apply C Q w lamPlus (1 : Block C Q w _ _))).trans
        (Finset.sum_mul _ _ z)))
    exact ((mul_assoc _ _ _).symm.trans
      (congrArg (· * z) ((map_mul _ _ _).symm.trans (congrArg _ (mul_one _))))).symm
  rw [hsplit, map_sum]
  refine Finset.sum_eq_zero fun t _ => ?_
  have hkill : ∀ (g : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0)),
      g ∈ boxKilled C Q D w (frontPlace t) → ∀ r,
        unitTensor C Q D w lamPlus ν (placedBox C Q w lamPlus t 1 * (g * r)) = 0 := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      intro r
      rw [← mul_assoc]
      rcases hg with rfl | ⟨v, hv, rfl⟩
      · rw [capIdem_eq_placedBox, mul_sub, mul_one, ← map_mul, one_mul, ← map_sub]
        exact key t _ (op_one_sub_middle_mem C Q D w _ _) r
      · rw [← (insertDiagram_mul_placedBox_one t v), ← placedBox_mk]
        exact key t _ hv r
    | zero => intro r; rw [zero_mul, mul_zero, map_zero]
    | add g g' _ _ hg hg' =>
      intro r
      exact (congrArg (unitTensor C Q D w lamPlus ν)
        ((congrArg (placedBox C Q w lamPlus t 1 * ·) (add_mul g g' r)).trans (mul_add _ _ _))).trans
        ((map_add _ _ _).trans ((congrArg₂ (· + ·) (hg r) (hg' r)).trans (add_zero _)))
    | smul a g _ hg =>
      intro r
      rw [show (a • g) * r = g * (a.unop * r) from mul_assoc _ _ _]
      exact hg _
  simpa using hkill z (h t) 1

omit [Fintype I] in
/-- **The cup at the first place is induced from the module of its box.** -/
theorem bijective_cupInducedHom (hmod : HasCapModules C Q D w lamPlus 0 ν) :
    Function.Bijective (cupInducedHom C Q D w lamPlus ν) := by
  have hfront : ∀ z, cupInducedHom C Q D w lamPlus ν (unitTensor C Q D w lamPlus ν z) =
      frontClass C Q D w lamPlus ν z := fun z => by
    show frontClass C Q D w lamPlus ν
      (boxBelow C Q w lamPlus ν (1 : Block C Q w _ _) * (boxBelow C Q w lamPlus ν 1 * z)) = _
    rw [← mul_assoc, ← map_mul, mul_one, boxBelow_apply]
    simp only [placedBox_one]
    exact frontClass_sum_frontUnit_mul _ _ _ z
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun m => ?_⟩
  · obtain ⟨z, rfl⟩ := unitTensor_surjective x
    rw [hfront] at hx
    exact unitTensor_eq_zero ((frontClass_eq_zero_iff' hmod z).1 hx)
  · obtain ⟨z, rfl⟩ := frontClass_surjective (Multiset.toFinsupp_toMultiset ν)
      (Multiset.toFinsupp_toMultiset _) (Fact.out : IsParameterPolynomials C Q) hmod m
    exact ⟨_, hfront z⟩

/-- The bimodule of a cup at the first place, as induced from the module of its box. -/
def cupInducedEquiv (hmod : HasCapModules C Q D w lamPlus 0 ν) :
    BalancedTensorProduct
        (Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ))
        (BoxModule C Q D w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ))
        (BoxRestriction C Q w lamPlus ν)
      ≃ₗ[(TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0))ᵐᵒᵖ]
        (cupBimodule C Q D w lamPlus (0 : Fin (l + 1)) ν).carrier :=
  LinearEquiv.ofBijective _ (bijective_cupInducedHom hmod)

end FloerLinks.Webster.CupFirst

end
