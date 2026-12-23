/-
The box of a cup at the first place with the other strands beside it.
-/
import Canon.FoamCategories.Webster.Proofs.CapHomogeneous
import Canon.FoamCategories.Webster.Proofs.CupFirst.CupInduced
import Canon.Lemmas.FloerLinks.Webster.CrossedBox
import Canon.Lemmas.FloerLinks.Webster.Moves.BesideBox
import Canon.Lemmas.FloerLinks.Webster.Moves.DerivedComposite

/-!
# The box of a first cup with the other strands beside it

For a cup at the first place the module of the box, placed in front of all arrangements of the
other strands, is the bimodule of the cup cut at the top: the bimodule is the box with those
strands beside it, and the algebra above acts on it by diagrams that commute with the box.

## Main definitions

* `FloerLinks.Webster.CupFirst.boxClass`: the classes in the module of the box.
* `FloerLinks.Webster.CupFirst.boxBeside`: the cup as the box with strands beside it.

## Main statements

* `FloerLinks.Webster.CupFirst.boxBelow_mem_grading`: the box below keeps degrees.
* `FloerLinks.Webster.CupFirst.restBelow_mul_boxBelow`: diagrams beside the box commute
  with it.
* `FloerLinks.Webster.CupFirst.exists_boxBeside`: both, for a weight and its dual.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster.CupFirst

open FoamCat.Webster KLR KLR.CupCap QuantumGroup MulOpposite
open KLR.StendhalTriple
open Canon.Stendhal (RedAlgebra redUnit Triple)
open FloerLinks.Webster.Stendhal (frame boxLabels)
open FloerLinks.Webster.RedKLR
open scoped TensorProduct Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} [Fintype I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {D : ℕ}
  {w : List I}
  {l : ℕ} {lamPlus : Fin (l + 2) → I → ℕ} {ν : Multiset I} {μ g : I →₀ ℕ}

omit [Fintype I] in
/-- **The box below keeps degrees.** -/
theorem boxBelow_mem_grading (lamPlus : Fin (l + 2) → I → ℕ) (ν : Multiset I) (n : ℤ)
    (a : Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ))
    (ha : a ∈ grading C Q D ![lamPlus (0 : Fin (l + 1)).castSucc, lamPlus (0 : Fin (l + 1)).succ]
      (content C w (lamPlus (0 : Fin (l + 1)).castSucc)) n) :
    boxBelow C Q w lamPlus ν a ∈ grading C Q D lamPlus (ν + capContent C w lamPlus 0) n := by
  obtain ⟨v, hv, rfl⟩ := ha
  rw [boxBelow_apply]
  refine sum_mem fun t _ => ?_
  show placedBox C Q w lamPlus t (TensorProductAlgebra.mk Q _ v) ∈ _
  rw [placedBox_toOther]
  exact toBelow_hom_mem_grading _ _ _ (frontPlace t) hv

variable (C Q D w lamPlus) in
/-- The module of the box, read on the right. -/
abbrev boxRight : RightGradedModuleCat
    (grading C Q D (capPair lamPlus (0 : Fin (l + 1))) (capContent C w lamPlus 0)) ℤ :=
  rightModuleOf (TensorProductAlgebra.flipHom Q (capPair lamPlus (0 : Fin (l + 1))))
    (unop_flipHom_mem C Q D)
    (pairModule C Q D w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ))

variable (C Q D w lamPlus) in
/-- The classes of the diagrams of the box in its module, read on the right. -/
def boxClass :
    Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ) →+
    (boxRight C Q D w lamPlus).carrier :=
  AddMonoidHom.mk' (fun z => Submodule.Quotient.mk z) fun _ _ => rfl

omit [Fintype I] in
/-- Every element of the module is a class. -/
theorem boxClass_surjective : Function.Surjective (boxClass C Q D w lamPlus) := fun m =>
  Quotient.inductionOn' m fun z => ⟨z, rfl⟩

omit [Fintype I] in
/-- The box acts on the classes by reflected multiplication. -/
theorem op_smul_boxClass
    (a z : Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ)) :
    op a • boxClass C Q D w lamPlus z = boxClass C Q D w lamPlus
      (TensorProductAlgebra.flip Q (capPair lamPlus (0 : Fin (l + 1))) a * z) := rfl

variable (C Q D w lamPlus ν) in
/-- The classes in front, as elements of the bimodule of the cup. -/
def cupClass : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0) →+
    (cupBimodule C Q D w lamPlus 0 ν).carrier :=
  (frontClass C Q D w lamPlus ν).toAddMonoidHom

variable (C Q D w lamPlus ν) in
/-- The class of the box juxtaposed, on the module of the box. -/
def boxPr : (boxRight C Q D w lamPlus).carrier →+ (cupBimodule C Q D w lamPlus 0 ν).carrier :=
  QuotientAddGroup.lift
    (Submodule.span (Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc)
        (lamPlus (0 : Fin (l + 1)).succ))
      (killed C Q D w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ) :
        Set (Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc)
          (lamPlus (0 : Fin (l + 1)).succ)))).toAddSubgroup
    ((cupClass C Q D w lamPlus ν).comp
      ((AddMonoidHom.mk' (boxBelow C Q w lamPlus ν) (map_add _)).comp
        (TensorProductAlgebra.flip Q (capPair lamPlus (0 : Fin (l + 1)))).toAddMonoidHom))
    fun z hz => (congrArg (frontClass C Q D w lamPlus ν) (mul_one _).symm).trans
      (frontClass_boxBelow_mul_eq_zero
        (b := op (TensorProductAlgebra.flip Q (capPair lamPlus (0 : Fin (l + 1))) z))
        ((congrArg (· ∈ Submodule.span (Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc)
            (lamPlus (0 : Fin (l + 1)).succ))
          (killed C Q D w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ) :
            Set (Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc)
              (lamPlus (0 : Fin (l + 1)).succ))))
          (TensorProductAlgebra.flip_flip Q _ z)).mpr hz) 1)

omit [Fintype I] in
/-- Its value on a class. -/
theorem boxPr_boxClass
    (z : Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ)) :
    boxPr C Q D w lamPlus ν (boxClass C Q D w lamPlus z) = cupClass C Q D w lamPlus ν
      (boxBelow C Q w lamPlus ν
        (TensorProductAlgebra.flip Q (capPair lamPlus (0 : Fin (l + 1))) z)) := rfl

omit [Fintype I] in
/-- The bottom acts on the classes in front by multiplication. -/
theorem cupClass_mul (z b : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0)) :
    cupClass C Q D w lamPlus ν (z * b) = op b • cupClass C Q D w lamPlus ν z :=
  (op_smul_frontClass b z).symm

omit [Fintype I] in
/-- The classes respect the box. -/
theorem boxPr_smul
    (a : Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ))
    (m : (boxRight C Q D w lamPlus).carrier) :
    boxPr C Q D w lamPlus ν (op a • m) =
      op (boxBelow C Q w lamPlus ν a) • boxPr C Q D w lamPlus ν m := by
  obtain ⟨z, rfl⟩ := boxClass_surjective m
  rw [op_smul_boxClass, boxPr_boxClass, boxPr_boxClass, ← cupClass_mul, ← map_mul,
    TensorProductAlgebra.flip_mul, TensorProductAlgebra.flip_flip]

omit [Fintype I] in
/-- The classes keep degrees. -/
theorem boxPr_mem (n : ℤ) (m : (boxRight C Q D w lamPlus).carrier)
    (hm : m ∈ (boxRight C Q D w lamPlus).deg n) :
    boxPr C Q D w lamPlus ν m ∈ (cupBimodule C Q D w lamPlus 0 ν).deg n := by
  obtain ⟨z, hz, rfl⟩ := hm
  refine ⟨_, ?_, rfl⟩
  exact sum_mem fun t _ => capTensor_mem_grading (frontPlace t)
    (boxBelow_mem_grading lamPlus ν _ _
      (TensorProductAlgebra.flip_mem_grading Q _ _ _ (form_comm C D) hz))

variable (C Q D w lamPlus ν) in
/-- From the induced module to the box with the strands beside it, through the reflection. -/
def inducedToBeside :
    BalancedTensorProduct
        (Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ))
        (BoxModule C Q D w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ))
        (BoxRestriction C Q w lamPlus ν) →+
      BalancedTensorProduct
        (Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ))
        (boxRight C Q D w lamPlus).carrier (BesideStrip (boxBelow C Q w lamPlus ν)) :=
  BalancedTensorProduct.lift
    ((AddMonoidHom.compHom.flip (AddMonoidHom.mk'
        (fun y : BoxRestriction C Q w lamPlus ν =>
          BesideStrip.mk (ι := boxBelow C Q w lamPlus ν) y.1 y.2)
        fun _ _ => rfl)).comp
      ((BalancedTensorProduct.tmulHom _ (boxRight C Q D w lamPlus).carrier
          (BesideStrip (boxBelow C Q w lamPlus ν))).comp
        (QuotientAddGroup.lift _
          ((boxClass C Q D w lamPlus).comp
            (AddMonoidHom.mk' (fun b : (Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc)
                (lamPlus (0 : Fin (l + 1)).succ))ᵐᵒᵖ =>
              TensorProductAlgebra.flip Q (capPair lamPlus (0 : Fin (l + 1))) b.unop)
              fun a b => map_add _ a.unop b.unop))
          fun _ hb => (Submodule.Quotient.mk_eq_zero _).2 hb)))
    fun q a y => by
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      refine Eq.trans ?_ (BalancedTensorProduct.tmulHom_balanced _ a
        (BesideStrip.mk (ι := boxBelow C Q w lamPlus ν) y.1 y.2))
      refine congrArg (fun m => BalancedTensorProduct.tmulHom _ (boxRight C Q D w lamPlus).carrier
        (BesideStrip (boxBelow C Q w lamPlus ν)) m
          (BesideStrip.mk (ι := boxBelow C Q w lamPlus ν) y.1 y.2)) ?_
      refine Eq.trans ?_ (op_smul_boxClass a _).symm
      exact congrArg (boxClass C Q D w lamPlus) (TensorProductAlgebra.flip_mul Q _ b.unop a)

variable (C Q D w lamPlus ν) in
/-- **The cup at the first place is the box with strands beside it.** -/
def boxBeside (hmod : HasCapModules C Q D w lamPlus 0 ν) :
    BoxBeside (boxBelow C Q w lamPlus ν) (boxRight C Q D w lamPlus)
      (cupBimodule C Q D w lamPlus 0 ν) where
  pr := boxPr C Q D w lamPlus ν
  pr_smul := boxPr_smul
  pr_mem := boxPr_mem
  bijective := by
    set T := BalancedTensorProduct.tmulHom
      (Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ))
      (boxRight C Q D w lamPlus).carrier (BesideStrip (boxBelow C Q w lamPlus ν))
    have hflip : TensorProductAlgebra.flip Q (capPair lamPlus (0 : Fin (l + 1)))
        (1 : TensorProductAlgebra Q _ (capContent C w lamPlus 0)) = 1 := by
      rw [TensorProductAlgebra.flip_apply, map_one, unop_one]
    have h1 : ∀ y : BesideStrip (boxBelow C Q w lamPlus ν),
        boxTensor (boxPr C Q D w lamPlus ν) boxPr_smul (T (boxClass C Q D w lamPlus 1) y) =
          cupClass C Q D w lamPlus ν y.val := fun y => by
      rw [boxTensor_tmul, boxPr_boxClass]
      refine (cupClass_mul _ _).symm.trans (congrArg (cupClass C Q D w lamPlus ν) ?_)
      exact (congrArg (fun e => boxBelow C Q w lamPlus ν e * y.val) hflip).trans y.one_mul_val
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun m => ?_⟩
    · obtain ⟨y, rfl⟩ : ∃ y, T (boxClass C Q D w lamPlus 1) y = x := by
        clear hx
        induction x using BalancedTensorProduct.tmul_induction with
        | zero => exact ⟨0, map_zero _⟩
        | add a b ha hb =>
          obtain ⟨⟨y, rfl⟩, ⟨y', rfl⟩⟩ := And.intro ha hb
          exact ⟨y + y', map_add _ _ _⟩
        | tmul m y =>
          obtain ⟨z, rfl⟩ := boxClass_surjective m
          refine ⟨TensorProductAlgebra.flip Q (capPair lamPlus (0 : Fin (l + 1))) z • y, ?_⟩
          rw [← BalancedTensorProduct.tmulHom_balanced, op_smul_boxClass, mul_one,
            TensorProductAlgebra.flip_flip]
      have h0 := unitTensor_eq_zero
        ((frontClass_eq_zero_iff' hmod y.val).1 ((h1 y).symm.trans hx))
      refine Eq.trans ?_ ((congrArg (inducedToBeside C Q D w lamPlus ν) h0).trans (map_zero _))
      exact congrArg₂ (fun m y' => T m y')
        (congrArg (boxClass C Q D w lamPlus) hflip.symm)
        (BesideStrip.ext y.one_mul_val.symm)
    · obtain ⟨z, rfl⟩ := frontClass_surjective (Multiset.toFinsupp_toMultiset ν)
        (Multiset.toFinsupp_toMultiset _) (Fact.out : IsParameterPolynomials C Q) hmod m
      refine ⟨T (boxClass C Q D w lamPlus 1) (BesideStrip.mk (boxBelow C Q w lamPlus ν 1 * z)
        (by rw [← mul_assoc, ← map_mul, one_mul])), (h1 _).trans ?_⟩
      show frontClass C Q D w lamPlus ν (boxBelow C Q w lamPlus ν 1 * z) = _
      rw [boxBelow_apply]
      simp only [placedBox_one]
      exact frontClass_sum_frontUnit_mul _ _ _ z

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- The box in front of all arrangements, in coloured strands. -/
theorem sum_toBelow_hom_cornerValue (hν : Finsupp.toMultiset μ = ν)
    (hg : Finsupp.toMultiset g = capContent C w lamPlus (0 : Fin (l + 1)))
    (hQ : IsParameterPolynomials C Q)
    (x : RedAlgebra hQ.toOther (boxLabels lamPlus (0 : Fin (l + 1))) g) :
    ∑ t : StendhalTriple (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν,
      toBelow C Q w lamPlus 0 hν hg hQ
        ((frame lamPlus g (isGap_pos_add hν (frontPlace t))).hom hQ.toOther
          (cornerValue hQ.toOther _ g x)) =
      belowValue C Q w lamPlus hν hg hQ (boxJoin 0 lamPlus hQ.toOther μ g
        ((redUnit hQ.toOther _ g * x * redUnit hQ.toOther _ g) ⊗ₜ
          redUnit hQ.toOther _ μ)) := by
  rw [show redUnit hQ.toOther (lamPlus ∘ gapSkip (0 : Fin (l + 1))) μ = ∑ z : Triple μ l,
      Canon.KLR.e _ z.toSeq from rfl, TensorProduct.tmul_sum, map_sum, map_sum,
    ← (tripleEquiv (lam := lamPlus ∘ gapSkip (0 : Fin (l + 1))) hν).sum_comp]
  exact Finset.sum_congr rfl fun t _ => congrArg (toBelow C Q w lamPlus 0 hν hg hQ)
    (cornerValue_boxJoin (j := (0 : Fin (l + 1))) rfl (t.toTriple hν) x).symm

omit [Fintype I] in
/-- **Diagrams beside the box commute with it.** -/
theorem restBelow_mul_boxBelow (hν : Finsupp.toMultiset μ = ν)
    (hg : Finsupp.toMultiset g = capContent C w lamPlus (0 : Fin (l + 1)))
    (hQ : IsParameterPolynomials C Q)
    (b : RedAlgebra hQ.toOther (lamPlus ∘ gapSkip (0 : Fin (l + 1))) μ)
    (a : Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ)) :
    restBelow C Q w lamPlus hν hg hQ b * boxBelow C Q w lamPlus ν a =
      boxBelow C Q w lamPlus ν a * restBelow C Q w lamPlus hν hg hQ b := by
  obtain rfl : μ = Multiset.toFinsupp ν := by rw [← hν, Finsupp.toMultiset_toFinsupp]
  obtain rfl : g = Multiset.toFinsupp (capContent C w lamPlus (0 : Fin (l + 1))) := by
    rw [← hg, Finsupp.toMultiset_toFinsupp]
  obtain ⟨v, rfl⟩ := TensorProductAlgebra.mk_surjective Q _ a
  obtain ⟨x, hx⟩ := cornerValue_surjective (StendhalAlgebra.toOther hQ _ hg v)
  set u := redUnit hQ.toOther (boxLabels lamPlus (0 : Fin (l + 1)))
    (Multiset.toFinsupp (capContent C w lamPlus (0 : Fin (l + 1))))
  set u' := redUnit hQ.toOther (lamPlus ∘ gapSkip (0 : Fin (l + 1))) (Multiset.toFinsupp ν)
  -- the box in coloured strands
  have hbox : boxBelow C Q w lamPlus ν (TensorProductAlgebra.mk Q _ v) =
      belowValue C Q w lamPlus hν hg hQ
        (boxJoin 0 lamPlus hQ.toOther _ _ ((u * x * u) ⊗ₜ u')) := by
    rw [boxBelow_apply, ← sum_toBelow_hom_cornerValue hν hg hQ x, hx]
    exact Finset.sum_congr rfl fun t _ => placedBox_toOther t v
  rw [hbox, restBelow_eq]
  have huu : u * u = u := (Canon.Stendhal.isIdempotentElem_redUnit _ _ _).eq
  have huu' : u' * u' = u' := (Canon.Stendhal.isIdempotentElem_redUnit _ _ _).eq
  have hU : ∀ p q, p * u = p → q * u' = q →
      boxJoin 0 lamPlus hQ.toOther _ _ (p ⊗ₜ q) * redUnit hQ.toOther lamPlus _ =
        boxJoin 0 lamPlus hQ.toOther _ _ (p ⊗ₜ q) := fun p q hp hq => by
    conv_lhs => rw [← hp, ← hq, boxJoin_mul_tmul, mul_assoc,
      (redUnit_boxJoin_redUnit (j := (0 : Fin (l + 1))) rfl).2, ← boxJoin_mul_tmul, hp, hq]
  show toBelow C Q w lamPlus 0 hν hg hQ _ * toBelow C Q w lamPlus 0 hν hg hQ _ =
    toBelow C Q w lamPlus 0 hν hg hQ _ * toBelow C Q w lamPlus 0 hν hg hQ _
  refine (map_mul _ _ _).symm.trans (Eq.trans (congrArg _ ?_) (map_mul _ _ _))
  rw [← cornerValue_mul, ← cornerValue_mul, hU _ _ huu (by rw [mul_assoc, huu']),
    hU _ _ (by rw [mul_assoc, huu]) huu', ← boxJoin_mul_tmul, ← boxJoin_mul_tmul]
  simp only [← mul_assoc, huu]
  rw [mul_assoc (u * x) u u, huu, mul_assoc (u' * b) u' u', huu']

omit [Fintype I] in
/-- **The algebra above acts beside the box.** -/
theorem topValue_smul_boxBeside_pr (hν : Finsupp.toMultiset μ = ν)
    (hg : Finsupp.toMultiset g = capContent C w lamPlus (0 : Fin (l + 1)))
    (hQ : IsParameterPolynomials C Q) (hmod : HasCapModules C Q D w lamPlus 0 ν)
    (b : RedAlgebra hQ.toOther (lamPlus ∘ gapSkip (0 : Fin (l + 1))) μ)
    (m : (boxRight C Q D w lamPlus).carrier) :
    topValue Q lamPlus hν hQ b • (boxBeside C Q D w lamPlus ν hmod).pr m =
      op (restBelow C Q w lamPlus hν hg hQ b) • (boxBeside C Q D w lamPlus ν hmod).pr m := by
  obtain ⟨z, rfl⟩ := boxClass_surjective m
  refine (tmul_one_smul_frontClass (D := D) hν hg hQ b _).trans ?_
  exact (congrArg (frontClass C Q D w lamPlus ν) (restBelow_mul_boxBelow hν hg hQ b _)).trans
    (cupClass_mul _ _)

/-- For a weight and its dual the cup is the box with strands beside it, on which the algebra
above acts beside the box. -/
theorem exists_boxBeside [DecidableEq I] [NeZero D] (hw : C.IsLongestWord w)
    (ls : Fin (l + 2) → I → ℕ)
    (hd : ls (0 : Fin (l + 1)).succ = dualWeight C w (ls (0 : Fin (l + 1)).castSucc))
    (ν : Multiset I) :
    ∃ hX : BoxBeside (boxBelow C Q w ls ν)
        (asRightModule (boxModule C Q D w (ls (0 : Fin (l + 1)).castSucc)
          (ls (0 : Fin (l + 1)).succ)))
        (cupBimodule C Q D w ls 0 ν),
      ∀ (hQ : IsParameterPolynomials C Q) (μ g : I →₀ ℕ) (hμ : Finsupp.toMultiset μ = ν)
        (hg : Finsupp.toMultiset g = capContent C w ls 0)
        (b : RedAlgebra hQ.toOther (ls ∘ gapSkip (0 : Fin (l + 1))) μ)
        (y : (asRightModule (boxModule C Q D w (ls (0 : Fin (l + 1)).castSucc)
          (ls (0 : Fin (l + 1)).succ))).carrier),
        topValue Q ls hμ hQ b • hX.pr y = op (restBelow C Q w ls hμ hg hQ b) • hX.pr y := by
  obtain rfl : ‹DecidableEq I› = Classical.decEq I := Subsingleton.elim _ _
  exact ⟨boxBeside C Q D w ls ν (hasCapModules_of_isLongestWord C Q D w ls 0 hw hd ν),
    fun hQ _ _ hμ hg b y => topValue_smul_boxBeside_pr hμ hg hQ _ b y⟩

end FloerLinks.Webster.CupFirst

end
