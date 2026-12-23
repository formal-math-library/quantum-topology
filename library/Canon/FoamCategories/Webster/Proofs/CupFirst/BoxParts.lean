import Canon.FoamCategories.Webster.Proofs.CupFirst.BoxTor
import Canon.FoamCategories.Webster.Proofs.CupFirst.GeneratorLift

/-!
# The parts of a cup at the first place

Above an arrangement of the strands beside it a cup at the first place is the module of the box
times the diagrams that begin with the box in front of that arrangement. So is its product with
another bimodule, and a map of modules is bijective if it is so on the parts at orthogonal
idempotents with sum one.

## Main statements

* `FloerLinks.Webster.CupFirst.exists_cupPart`: the part of a product.
* `FloerLinks.Webster.CupFirst.exists_endingPairing`: the part of the cup.
* `FloerLinks.Webster.CupFirst.bijective_of_parts`: bijectivity from the parts.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster.CupFirst

open FoamCat.Webster KLR KLR.CupCap QuantumGroup MulOpposite BalancedTensorProduct
open KLR.StendhalTriple
open RightGradedModuleCat RightGradedModuleCat.GradedBimodule
open Canon.Stendhal (redUnit_mul_toSeq toSeq_mul_redUnit)
open FloerLinks.Webster.RedKLR
open scoped TensorProduct Classical

/-- **A map is bijective if it is so on the parts at idempotents with sum one.** -/
theorem bijective_of_parts {A : Type*} [Ring A] {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Module A X] [Module A Y] {f : X →+ Y} (hf : ∀ (a : A) x, f (a • x) = a • f x) {ι : Type*}
    [Fintype ι] (ε : ι → A) (hε : ∑ i, ε i = 1) (he : ∀ i, ε i * ε i = ε i)
    (h : ∀ i, (∀ x, ε i • x = x → f x = 0 → x = 0) ∧ ∀ y, ∃ x, f x = ε i • y) :
    Function.Bijective f := by
  have hεi : ∀ x : X, ∑ i, ε i • x = x := fun x => by rw [← Finset.sum_smul, hε, one_smul]
  refine ⟨(injective_iff_map_eq_zero f).2 fun x hx => ?_, fun y => ?_⟩
  · rw [← hεi x]
    exact Finset.sum_eq_zero fun i _ =>
      (h i).1 _ (by rw [← mul_smul, he i]) (by rw [hf, hx, smul_zero])
  · choose z hz using fun i => (h i).2 y
    exact ⟨∑ i, z i, by rw [map_sum, Finset.sum_congr rfl fun i _ => hz i, ← Finset.sum_smul, hε,
      one_smul]⟩

variable {I : Type u} [Fintype I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {D : ℕ} {w : List I}
  {l : ℕ} {lamPlus : Fin (l + 2) → I → ℕ} {ν : Multiset I}

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- The sequence of an arrangement has the value of its idempotent. -/
theorem cornerValue_toSeq_eq_idem {n : ℕ} (L : Fin n → I → ℕ) {μ : I →₀ ℕ}
    (hν : Finsupp.toMultiset μ = ν) (hQ : IsParameterPolynomials C Q) (t : StendhalTriple L ν) :
    cornerValue hQ.toOther L μ (Canon.KLR.e _ (t.toTriple hν).toSeq) =
      StendhalAlgebra.toOther hQ L hν (StendhalAlgebra.idem Q L t) :=
  (cornerValue_e (t.toTriple hν)).trans (StendhalAlgebra.toOther_idem hQ hν t).symm

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- An arrangement beside the box reads as the units in front of it. -/
theorem restReadHom_idem {μ g : I →₀ ℕ} (hν : Finsupp.toMultiset μ = ν)
    (hg : Finsupp.toMultiset g = capContent C w lamPlus (0 : Fin (l + 1)))
    (hQ : IsParameterPolynomials C Q)
    (t : StendhalTriple (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν) :
    restReadHom C Q w lamPlus hν hg hQ (StendhalAlgebra.idem Q _ t) = frontUnit hν hg hQ t := by
  refine Eq.trans (restRead_eq hν hg hQ (b := Canon.KLR.e _ (t.toTriple hν).toSeq)
    (cornerValue_toSeq_eq_idem _ hν hQ t)) ?_
  rw [restBelow_eq, redUnit_mul_toSeq, toSeq_mul_redUnit]
  exact congrArg (toBelow C Q w lamPlus 0 hν hg hQ)
    (cornerValue_boxJoin_redUnit (j := (0 : Fin (l + 1))) rfl (t.toTriple hν))

omit [Fintype I] in
/-- An arrangement beside the box is the box in front of it. -/
theorem restBelowHom_idem (t : StendhalTriple (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν) :
    restBelowHom C Q w lamPlus ν (StendhalAlgebra.idem Q _ t) = placedBox C Q w lamPlus t 1 :=
  (restReadHom_idem _ _ _ t).trans (placedBox_one t).symm

omit [Fintype I] in
/-- An arrangement above the cup selects the box in front of it. -/
theorem idem_smul_frontClass (t : StendhalTriple (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν)
    (z : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0)) :
    TensorProductAlgebra.idem Q (lamPlus ∘ gapSkip (0 : Fin (l + 1))) t •
        (show (cupBimodule C Q D w lamPlus (0 : Fin (l + 1)) ν).carrier from
          frontClass C Q D w lamPlus ν z) =
      frontClass C Q D w lamPlus ν (placedBox C Q w lamPlus t 1 * z) := by
  rw [← restBelowHom_idem t, ← TensorProductAlgebra.mk_idem]
  exact smul_frontClass _ z

omit [Fintype I] in
/-- The box before one arrangement. -/
theorem placedBox_mul_boxBelow (t : StendhalTriple (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν)
    (b c : Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ)) :
    placedBox C Q w lamPlus t b * boxBelow C Q w lamPlus ν c =
      placedBox C Q w lamPlus t (b * c) := by
  rw [boxBelow_apply]
  refine (Finset.mul_sum _ _ _).trans ?_
  rw [Finset.sum_eq_single t, map_mul]
  · intro t' _ hne
    rw [← mul_one b, map_mul, ← one_mul c, map_mul, mul_assoc,
      ← mul_assoc (placedBox C Q w lamPlus t 1), placedBox_one_mul_placedBox_one hne.symm,
      zero_mul, mul_zero]
  · simp

attribute [local instance] tensorLeftModule tensorRightModule

omit [Fintype I] in
/-- **The part of the cup at an arrangement**: classes of the box above diagrams that end in it,
reflected. -/
theorem exists_endingPairing (hmod : HasCapModules C Q D w lamPlus 0 ν)
    (t : StendhalTriple (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν) :
    ∃ ι : BoxModule C Q D w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ) →+
        BoxRightPart C Q w t →+ (cupBimodule C Q D w lamPlus (0 : Fin (l + 1)) ν).carrier,
      (∀ b m, ι (Submodule.Quotient.mk (op b)) m = frontClass C Q D w lamPlus ν
        (boxBelow C Q w lamPlus ν b * TensorProductAlgebra.flip Q lamPlus m.1.unop)) ∧
      (∀ (c : Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ))
        x m, ι (op c • x) m = ι x (op (TensorProductAlgebra.flip Q _ c) • m)) ∧
      (∀ (r : k) x m, ι x (r • m) = algebraMap k (TensorProductAlgebra Q
        (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν) r • ι x m) ∧
      ∀ y, ∃ x m, ι x m = TensorProductAlgebra.idem Q (lamPlus ∘ gapSkip (0 : Fin (l + 1))) t •
        y := by
  let g : BoxRightPart C Q w t →+ (Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc)
      (lamPlus (0 : Fin (l + 1)).succ))ᵐᵒᵖ →+
        (cupBimodule C Q D w lamPlus (0 : Fin (l + 1)) ν).carrier :=
    AddMonoidHom.mk' (fun m => AddMonoidHom.mk'
      (fun b => frontClass C Q D w lamPlus ν
        (boxBelow C Q w lamPlus ν b.unop * TensorProductAlgebra.flip Q lamPlus m.1.unop))
      fun b b' => (congrArg _ ((congrArg (· * _) (map_add _ b.unop b'.unop)).trans
        (add_mul _ _ _))).trans (map_add _ _ _))
      fun m m' => AddMonoidHom.ext fun b => by
        show frontClass C Q D w lamPlus ν (_ * TensorProductAlgebra.flip Q lamPlus
          (m.1.unop + m'.1.unop)) = _
        rw [map_add, mul_add, map_add]
        rfl
  let ι := QuotientAddGroup.lift
    (boxRightKilled C Q D w (lamPlus (0 : Fin (l + 1)).castSucc)
      (lamPlus (0 : Fin (l + 1)).succ)).toAddSubgroup g.flip
    fun b hb => AddMonoidHom.ext fun m => frontClass_boxBelow_mul_eq_zero hb _
  refine ⟨ι, fun b m => rfl, fun c x m => ?_, fun r x m => ?_, fun y => ?_⟩
  · obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [← Submodule.Quotient.mk_smul]
    show frontClass C Q D w lamPlus ν (boxBelow C Q w lamPlus ν (b.unop * c) * _) =
      frontClass C Q D w lamPlus ν (boxBelow C Q w lamPlus ν b.unop *
        TensorProductAlgebra.flip Q lamPlus (m.1.unop * placedBox C Q w lamPlus t _))
    have hm : m.1.unop * placedBox C Q w lamPlus t 1 = m.1.unop := congrArg unop m.2
    refine congrArg _ ?_
    rw [TensorProductAlgebra.flip_mul, flip_placedBox, unop_op, TensorProductAlgebra.flip_flip,
      show TensorProductAlgebra.flip Q lamPlus m.1.unop = placedBox C Q w lamPlus t 1 *
          TensorProductAlgebra.flip Q lamPlus m.1.unop by
        conv_lhs => rw [← hm, TensorProductAlgebra.flip_mul, flip_placedBox,
          TensorProductAlgebra.flip_apply Q _ 1, map_one, unop_one],
      ← mul_assoc, boxBelow_mul_placedBox, mul_one, ← mul_assoc (boxBelow C Q w lamPlus ν b.unop),
      boxBelow_mul_placedBox, ← mul_assoc, ← map_mul, mul_one]
  · obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    show frontClass C Q D w lamPlus ν (boxBelow C Q w lamPlus ν b.unop *
      TensorProductAlgebra.flip Q lamPlus (r • m.1.unop)) = algebraMap k _ r •
      (show (cupBimodule C Q D w lamPlus (0 : Fin (l + 1)) ν).carrier from
        frontClass C Q D w lamPlus ν (boxBelow C Q w lamPlus ν b.unop *
          TensorProductAlgebra.flip Q lamPlus m.1.unop))
    rw [map_smul, mul_smul_comm, map_smul, ← (TensorProductAlgebra.mk Q _).commutes r]
    refine Eq.trans ?_ (smul_frontClass (D := D) _ _).symm
    rw [Algebra.algebraMap_eq_smul_one, map_smul, smul_mul_assoc, map_smul, restBelowHom_one,
      ← mul_assoc, ← map_mul, one_mul]
  · obtain ⟨z, rfl⟩ := frontClass_surjective (C := C) (D := D) (w := w) (lamPlus := lamPlus)
      (Multiset.toFinsupp_toMultiset ν) (Multiset.toFinsupp_toMultiset _)
      (Fact.out : IsParameterPolynomials C Q) hmod y
    refine ⟨Submodule.Quotient.mk (op 1), ⟨op (TensorProductAlgebra.flip Q lamPlus
      (placedBox C Q w lamPlus t 1 * z)), unop_injective ?_⟩, ?_⟩
    · show TensorProductAlgebra.flip Q lamPlus (placedBox C Q w lamPlus t 1 * z) *
        placedBox C Q w lamPlus t 1 = _
      rw [TensorProductAlgebra.flip_mul, flip_placedBox, TensorProductAlgebra.flip_apply Q _ 1,
        map_one, unop_one, mul_assoc, ← map_mul, one_mul]
      rfl
    · show frontClass C Q D w lamPlus ν (boxBelow C Q w lamPlus ν 1 * _) = _
      rw [idem_smul_frontClass]
      refine congrArg _ ?_
      show boxBelow C Q w lamPlus ν 1 * TensorProductAlgebra.flip Q lamPlus
        (TensorProductAlgebra.flip Q lamPlus _) = _
      rw [TensorProductAlgebra.flip_flip, ← mul_assoc, boxBelow_mul_placedBox, mul_one]

variable {lr : ℕ} {ls : Fin lr → I → ℕ} {νs : Multiset I}
  (H : RightGradedModuleCat.GradedBimodule
    (grading C Q D lamPlus (ν + capContent C w lamPlus 0)) (grading C Q D ls νs) ℤ)

omit [Fintype I] in
/-- **The part of a product with the cup at an arrangement.** -/
theorem exists_cupPart (hmod : HasCapModules C Q D w lamPlus 0 ν)
    (t : StendhalTriple (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν) :
    ∃ (inc : BalancedTensorProduct
        (Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ))
        (BoxModule C Q D w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ))
        (restrictedPart (↑(placedBox C Q w lamPlus t) :
          Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ) →ₙ+*
            TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0)) H.carrier) →+
        (prodBimodule (cupBimodule C Q D w lamPlus (0 : Fin (l + 1)) ν) H).carrier)
      (pr : (prodBimodule (cupBimodule C Q D w lamPlus (0 : Fin (l + 1)) ν) H).carrier →+ _),
      (∀ b y, inc (tmulHom _ _ _ (Submodule.Quotient.mk (op b)) y) =
        prodTmul (cupBimodule C Q D w lamPlus (0 : Fin (l + 1)) ν) H
          (frontClass C Q D w lamPlus ν (boxBelow C Q w lamPlus ν b)) y.1) ∧
      (∀ x, inc (pr x) =
        TensorProductAlgebra.idem Q (lamPlus ∘ gapSkip (0 : Fin (l + 1))) t • x) ∧
      ∀ z, pr (inc z) = z := by
  let φ : Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ) →ₙ+*
      TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0) := ↑(placedBox C Q w lamPlus t)
  let χ : Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ) →ₙ+*
      TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0) := ↑(boxBelow C Q w lamPlus ν)
  let inc' : restrictedPart φ H.carrier →ₗ[Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc)
      (lamPlus (0 : Fin (l + 1)).succ)] restrictedPart χ H.carrier :=
    { toFun := fun y => ⟨y.1, by
        show boxBelow C Q w lamPlus ν 1 • y.1 = y.1
        conv_lhs => rw [← show placedBox C Q w lamPlus t 1 • y.1 = y.1 from y.2]
        rw [← mul_smul, boxBelow_mul_placedBox, mul_one]
        exact y.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun c y => Subtype.ext (by
        show placedBox C Q w lamPlus t c • y.1 = boxBelow C Q w lamPlus ν c • y.1
        conv_rhs => rw [← show placedBox C Q w lamPlus t 1 • y.1 = y.1 from y.2]
        rw [← mul_smul, boxBelow_mul_placedBox, mul_one]) }
  let pr' : restrictedPart χ H.carrier →ₗ[Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc)
      (lamPlus (0 : Fin (l + 1)).succ)] restrictedPart φ H.carrier :=
    { toFun := fun y => ⟨placedBox C Q w lamPlus t 1 • y.1, map_smul_mem_restrictedPart _ _⟩
      map_add' := fun _ _ => Subtype.ext (smul_add _ _ _)
      map_smul' := fun c y => Subtype.ext (by
        show placedBox C Q w lamPlus t 1 • boxBelow C Q w lamPlus ν c • y.1 =
          placedBox C Q w lamPlus t c • placedBox C Q w lamPlus t 1 • y.1
        rw [← mul_smul, ← mul_smul, placedBox_mul_boxBelow, ← map_mul, one_mul, mul_one]) }
  let E := cupTensorEquiv (D := D) H.carrier hmod
  have hE : ∀ b (y : restrictedPart χ H.carrier),
      E.symm (tmulHom _ _ _ (Submodule.Quotient.mk (op b)) y) =
        tmulHom _ (cupBimodule C Q D w lamPlus (0 : Fin (l + 1)) ν).carrier H.carrier
          (frontClass C Q D w lamPlus ν (boxBelow C Q w lamPlus ν b)) y.1 := fun b y => by
    refine E.symm_apply_eq.2 ?_
    let u : BoxRestriction C Q w lamPlus ν := restrictionUnit
    have hb : boxBelow C Q w lamPlus ν b * u.1 = boxBelow C Q w lamPlus ν b :=
      (map_mul (boxBelow C Q w lamPlus ν) b 1).symm.trans (congrArg _ (mul_one b))
    have hy : restrictionTensorEquiv χ H.carrier (tmulHom _ _ H.carrier u y.1) = y :=
      Subtype.ext y.2
    have h := cupTensorEquiv_tmul (D := D) (N := H.carrier) hmod b u y.1
    exact ((congrArg (fun z => E (tmulHom _
      (cupBimodule C Q D w lamPlus (0 : Fin (l + 1)) ν).carrier H.carrier
        (frontClass C Q D w lamPlus ν z) y.1)) hb.symm).trans
      (h.trans (congrArg (fun z => tmulHom _ _ _ (Submodule.Quotient.mk (op b)) z) hy))).symm
  refine ⟨E.symm.toAddMonoidHom.comp (BalancedTensorProduct.map LinearMap.id inc'),
    (BalancedTensorProduct.map LinearMap.id pr').comp E.toAddMonoidHom,
    fun b y => hE b (inc' y), fun x => ?_, fun z => ?_⟩
  · let G := cupBimodule C Q D w lamPlus (0 : Fin (l + 1)) ν
    let scale : (prodBimodule G H).carrier →+ (prodBimodule G H).carrier :=
      DistribSMul.toAddMonoidHom (prodBimodule G H).carrier
        (TensorProductAlgebra.idem Q (lamPlus ∘ gapSkip (0 : Fin (l + 1))) t)
    have key : (E.symm.toAddMonoidHom.comp (BalancedTensorProduct.map LinearMap.id inc')).comp
        (BalancedTensorProduct.map LinearMap.id pr') = scale.comp E.symm.toAddMonoidHom :=
      addHom_ext fun q y => by
        obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        refine (hE b.unop (inc' (pr' y))).trans
          (Eq.trans ?_ (congrArg scale (hE b.unop y)).symm)
        show prodTmul G H _ (placedBox C Q w lamPlus t 1 • y.1) =
          prodTmul G H (TensorProductAlgebra.idem Q _ t •
            (show G.carrier from
              frontClass C Q D w lamPlus ν (boxBelow C Q w lamPlus ν b.unop))) y.1
        rw [idem_smul_frontClass]
        refine (tmulHom_smul _ (placedBox C Q w lamPlus t 1) y.1).symm.trans
          (congrArg (fun g : G.carrier => prodTmul G H g y.1) ?_)
        refine (op_smul_frontClass _ _).trans (congrArg _ ?_)
        rw [boxBelow_mul_placedBox, placedBox_mul_boxBelow, one_mul, mul_one]
    exact (DFunLike.congr_fun key (E x)).trans (congrArg scale (E.symm_apply_apply x))
  · show BalancedTensorProduct.map LinearMap.id pr' (E (E.symm
      (BalancedTensorProduct.map LinearMap.id inc' z))) = z
    rw [E.apply_symm_apply]
    exact DFunLike.congr_fun (show (BalancedTensorProduct.map LinearMap.id pr').comp
      (BalancedTensorProduct.map LinearMap.id inc') = AddMonoidHom.id _ from
        addHom_ext fun q y => congrArg (tmulHom _ _ _ q) (Subtype.ext y.2)) z

end FloerLinks.Webster.CupFirst

end
