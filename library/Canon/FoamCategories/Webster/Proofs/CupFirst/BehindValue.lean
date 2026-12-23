import Canon.FoamCategories.Webster.Proofs.CapHomogeneous
import Canon.FoamCategories.Webster.Proofs.CupFirst.BehindLift
import Canon.FoamCategories.Webster.Proofs.CupFirst.SecondInjective
import Canon.Lemmas.FloerLinks.Webster.Moves.ZigzagBox

/-!
# A cap at the second place below a box at the first

Below the box of the first two red strands the cap of the second and third is the module of its
box behind the first strand, with the strands beside it.

## Main definitions

* `FloerLinks.Webster.CupFirst.behindBox`: the box of the second and third strands behind the
  first, over the box of the first two.
* `FloerLinks.Webster.CupFirst.behindKappa`: this module in the cap.

## Main results

* `FloerLinks.Webster.CupFirst.behindKappa_smul`, `behindKappa_op_smul`, `behindKappa_mem`,
  `injective_behindKappa`, `exists_behindKappa_eq`: the cap is it, below the box in front.
* `FloerLinks.Webster.CupFirst.behindBeside`: all of this.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster.CupFirst

open FoamCat.Webster KLR KLR.CupCap QuantumGroup MulOpposite
open KLR.StendhalTriple
open Canon.Stendhal (Triple Placement)
open FloerLinks.Webster.Stendhal (frame boxLabels)
open RightGradedModuleCat.GradedBimodule (tensorDeg)
open scoped TensorProduct Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} [Fintype I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [NeZero D] {w : List I} {l : ℕ}
  {lam : Fin (l + 3) → I → ℕ} {ν : Multiset I} {μ g : I →₀ ℕ}
  [Fact (IsParameterPolynomials C Q)]
  (hν : Finsupp.toMultiset μ = ν)
  (hg : Finsupp.toMultiset g = capContent C w lam (0 : Fin (l + 1)).succ)
  (hQ : IsParameterPolynomials C Q)

section Classes

variable (C Q D w lam) in
/-- The classes in the module of the box behind. -/
def behindClass : Block C Q w (lam (0 : Fin (l + 1)).succ.castSucc)
      (lam (0 : Fin (l + 1)).succ.succ) →+
    (pairModule C Q D w (lam (0 : Fin (l + 1)).succ.castSucc)
        (lam (0 : Fin (l + 1)).succ.succ)).carrier :=
  AddMonoidHom.mk' (fun z => Submodule.Quotient.mk z) fun _ _ => rfl

omit [Fintype I] [NeZero D] in
/-- Every element is a class. -/
theorem behindClass_surjective : Function.Surjective (behindClass C Q D w lam) := fun m =>
  Quotient.inductionOn' m fun z => ⟨z, rfl⟩

omit [Fintype I] [NeZero D] in
/-- The box behind acts by multiplication. -/
theorem smul_behindClass
    (a z : Block C Q w (lam (0 : Fin (l + 1)).succ.castSucc) (lam (0 : Fin (l + 1)).succ.succ)) :
    a • behindClass C Q D w lam z = behindClass C Q D w lam (a * z) := rfl

omit [Fintype I] [NeZero D] in
/-- What is zero. -/
theorem behindClass_eq_zero {z : Block C Q w (lam (0 : Fin (l + 1)).succ.castSucc)
      (lam (0 : Fin (l + 1)).succ.succ)} :
    behindClass C Q D w lam z = 0 ↔ z ∈ Submodule.span
      (Block C Q w (lam (0 : Fin (l + 1)).succ.castSucc)
        (lam (0 : Fin (l + 1)).succ.succ))
      (killed C Q D w (lam (0 : Fin (l + 1)).succ.castSucc) (lam (0 : Fin (l + 1)).succ.succ) :
        Set (Block C Q w (lam (0 : Fin (l + 1)).succ.castSucc)
          (lam (0 : Fin (l + 1)).succ.succ))) :=
  Submodule.Quotient.mk_eq_zero (M := GradedModuleCatB.regular (TensorProductAlgebra.grading
    (form C D) (symmetrizer C D) Q _ _)) _

variable {X : Type (max u v)} [AddCommGroup X]

variable (C Q D w lam) in
/-- A map that kills what the box behind kills, on its module. -/
def behindDescend (f : Block C Q w (lam (0 : Fin (l + 1)).succ.castSucc)
      (lam (0 : Fin (l + 1)).succ.succ) →+ X)
    (hf : ∀ z, behindClass C Q D w lam z = 0 → f z = 0) :
    (pairModule C Q D w (lam (0 : Fin (l + 1)).succ.castSucc)
        (lam (0 : Fin (l + 1)).succ.succ)).carrier →+ X :=
  QuotientAddGroup.lift
    (Submodule.span (Block C Q w (lam (0 : Fin (l + 1)).succ.castSucc)
        (lam (0 : Fin (l + 1)).succ.succ))
      (killed C Q D w (lam (0 : Fin (l + 1)).succ.castSucc) (lam (0 : Fin (l + 1)).succ.succ) :
        Set (Block C Q w (lam (0 : Fin (l + 1)).succ.castSucc)
          (lam (0 : Fin (l + 1)).succ.succ)))).toAddSubgroup
    f fun z hz => hf z (behindClass_eq_zero.2 hz)

omit [Fintype I] [NeZero D] in
/-- Its value on a class. -/
theorem behindDescend_behindClass (f : Block C Q w (lam (0 : Fin (l + 1)).succ.castSucc)
      (lam (0 : Fin (l + 1)).succ.succ) →+ X)
    (hf : ∀ z, behindClass C Q D w lam z = 0 → f z = 0) (z) :
    behindDescend C Q D w lam f hf (behindClass C Q D w lam z) = f z := rfl

end Classes

section Diagrams

variable (C Q w lam) in
/-- A diagram of words of the box behind, read in its block and reflected. -/
def reflectedClass : Canon.StendhalAlgebra hQ.toOther (boxLabels lam (0 : Fin (l + 1)).succ) g →ₗ[k]
    Block C Q w (lam (0 : Fin (l + 1)).succ.castSucc) (lam (0 : Fin (l + 1)).succ.succ) :=
  (TensorProductAlgebra.flip Q (capPair lam (0 : Fin (l + 1)).succ)).comp
    ((TensorProductAlgebra.otherEquiv hQ _ hg).symm.toAlgHom.comp
      (Canon.TensorProductAlgebra.ofStendhal _ _ _)).toLinearMap

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- Its value. -/
theorem reflectedClass_apply
    (r : Canon.StendhalAlgebra hQ.toOther (boxLabels lam (0 : Fin (l + 1)).succ) g) :
    reflectedClass C Q w lam hg hQ r = TensorProductAlgebra.flip Q _
      ((TensorProductAlgebra.otherEquiv hQ _ hg).symm
        (Canon.TensorProductAlgebra.ofStendhal _ _ _ r)) := rfl

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- Every element is one. -/
theorem reflectedClass_surjective :
    Function.Surjective (reflectedClass C Q w lam hg hQ (g := g)) := fun x => by
  obtain ⟨r, hr⟩ := ((TensorProductAlgebra.otherEquiv hQ _ hg).symm.surjective.comp
    (Canon.TensorProductAlgebra.ofStendhal_surjective _ _)) (TensorProductAlgebra.flip Q _ x)
  exact ⟨r, (congrArg (TensorProductAlgebra.flip Q _) hr).trans
    (TensorProductAlgebra.flip_flip Q _ x)⟩

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- It turns products round. -/
theorem reflectedClass_mul
    (r r' : Canon.StendhalAlgebra hQ.toOther (boxLabels lam (0 : Fin (l + 1)).succ) g) :
    reflectedClass C Q w lam hg hQ (r * r') =
      reflectedClass C Q w lam hg hQ r' * reflectedClass C Q w lam hg hQ r := by
  rw [reflectedClass_apply, map_mul, map_mul, TensorProductAlgebra.flip_mul]
  rfl

variable (C Q D w lam) in
/-- A diagram of the box behind, in the cap below the box in front. -/
def secondValue : Canon.StendhalAlgebra hQ.toOther (boxLabels lam (0 : Fin (l + 1)).succ) g →ₗ[k]
    (TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (l + 1)).succ) ν ⊗[k]
      TensorProductAlgebra Q lam (ν + capContent C w lam (0 : Fin (l + 1)).succ)) ⧸
        capRelations C Q D w lam (0 : Fin (l + 1)).succ ν where
  toFun r := secondClass C Q D w succ_zero_val
    (secondHom C Q w lam hν hg hQ r * frontSecond C Q w lam hν hg hQ)
  map_add' r r' := by rw [map_add, add_mul, map_add]
  map_smul' c r := by rw [map_smul, smul_mul_assoc, map_smul, RingHom.id_apply]

omit [Fintype I] [NeZero D] in
/-- What the box behind kills is zero below. -/
theorem secondValue_eq_zero {r} (hr : r ∈ boxSubmodule C Q D w lam hg hQ) :
    secondValue C Q D w lam hν hg hQ r = 0 := by
  show secondClass C Q D w succ_zero_val _ = 0
  rw [secondHom, LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
  refine (congrArg (secondClass C Q D w succ_zero_val) (Finset.sum_mul _ _ _)).trans
    ((map_sum _ _ _).trans (Finset.sum_eq_zero fun W _ => ?_))
  show secondClass C Q D w succ_zero_val (toBelow C Q w lam _ hν hg hQ
    ((frame lam g (isGap_one (j := (0 : Fin (l + 1)).succ) succ_zero_val
      (w := redCons W) rfl)).hom hQ.toOther r) * _) = 0
  have hunit : toBelow C Q w lam _ hν hg hQ
      ((frame lam g (isGap_one (j := (0 : Fin (l + 1)).succ) succ_zero_val
        (w := redCons W) rfl)).hom hQ.toOther r) =
      secondUnit C Q w succ_zero_val hν hg hQ (leadTriple lam hν W) *
        toBelow C Q w lam _ hν hg hQ
          ((frame lam g (isGap_one (j := (0 : Fin (l + 1)).succ) succ_zero_val
            (w := redCons W) rfl)).hom hQ.toOther r) := by
    rw [← tailBelow_unit hν hg hQ W, ← Placement.hom_one, tailBelow_frame_hom,
      ← map_mul (toBelow C Q w lam _ hν hg hQ), ← map_mul, one_mul]
  refine (congrArg (fun z => secondClass C Q D w succ_zero_val (z * _)) hunit).trans ?_
  rw [mul_assoc, secondClass_secondUnit_mul, Submodule.Quotient.mk_eq_zero]
  refine capTensor_mem_capRelations ?_
  refine Submodule.smul_mem _ (op (frontSecond C Q w lam hν hg hQ)) ?_
  rw [toBelow_mem_boxKilled_second_iff succ_zero_val hν hg hQ]
  have key : ∀ (W₁ : Triple μ (l + 1)) (h₁ : W₁.IsGap (0 : Fin (l + 1)).succ 1),
      W₁ = redCons W → (frame lam g (isGap_one (j := (0 : Fin (l + 1)).succ) succ_zero_val
          (w := redCons W) rfl)).hom hQ.toOther r ∈ Stendhal.frameKilled hQ.toOther lam
          (boxRelations C Q D w lam (0 : Fin (l + 1)).succ hg hQ) h₁ := fun W₁ h₁ e => by
      subst e
      exact Submodule.mem_sup_left (Submodule.subset_span
        ⟨1, .inr ⟨r, hr, (mul_one _).symm⟩⟩)
  exact key _ _ (toTriple_leadTriple hν W)

omit [Fintype I] [NeZero D] in
/-- Two readings with the same reflected class have the same value. -/
theorem secondValue_congr {r r'}
    (h : reflectedClass C Q w lam hg hQ r = reflectedClass C Q w lam hg hQ r') :
    secondValue C Q D w lam hν hg hQ r = secondValue C Q D w lam hν hg hQ r' := by
  rw [← sub_eq_zero, ← map_sub]
  refine secondValue_eq_zero hν hg hQ ?_
  refine (behindClass_eq_zero (D := D) (z := reflectedClass C Q w lam hg hQ (r - r'))).1 ?_
  rw [map_sub, h, sub_self, map_zero]

variable (C Q D w lam) in
/-- The value of a class of the box behind. -/
def blockValue : Block C Q w (lam (0 : Fin (l + 1)).succ.castSucc)
      (lam (0 : Fin (l + 1)).succ.succ) →ₗ[k]
    (TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (l + 1)).succ) ν ⊗[k]
      TensorProductAlgebra Q lam (ν + capContent C w lam (0 : Fin (l + 1)).succ)) ⧸
        capRelations C Q D w lam (0 : Fin (l + 1)).succ ν where
  toFun x := secondValue C Q D w lam hν hg hQ
    (Function.surjInv (reflectedClass_surjective hg hQ) x)
  map_add' x y := by
    rw [← map_add]
    refine secondValue_congr hν hg hQ ?_
    simp only [map_add, Function.surjInv_eq (reflectedClass_surjective hg hQ)]
  map_smul' c x := by
    rw [RingHom.id_apply, ← map_smul]
    refine secondValue_congr hν hg hQ ?_
    simp only [map_smul, Function.surjInv_eq (reflectedClass_surjective hg hQ)]

omit [Fintype I] [NeZero D] in
/-- Its value on a reflected class. -/
theorem blockValue_reflectedClass (r) :
    blockValue C Q D w lam hν hg hQ (reflectedClass C Q w lam hg hQ r) =
      secondValue C Q D w lam hν hg hQ r :=
  secondValue_congr hν hg hQ (Function.surjInv_eq (reflectedClass_surjective hg hQ) _)

omit [Fintype I] [NeZero D] in
/-- It kills what the box behind kills. -/
theorem blockValue_eq_zero {x : Block C Q w (lam (0 : Fin (l + 1)).succ.castSucc)
      (lam (0 : Fin (l + 1)).succ.succ)}
    (hx : behindClass C Q D w lam x = 0) :
    blockValue C Q D w lam hν hg hQ x = 0 := by
  obtain ⟨r, rfl⟩ := reflectedClass_surjective hg hQ x
  rw [blockValue_reflectedClass]
  exact secondValue_eq_zero hν hg hQ (behindClass_eq_zero.1 hx)

end Diagrams

variable (hc : content C w (lam (0 : Fin (l + 1)).succ.castSucc) =
  content C w (lam (0 : Fin (l + 2)).castSucc))

variable (C Q D w lam) in
/-- The box of the second and third strands behind the first. -/
abbrev behindBox : GradedModuleCatB (grading C Q D
    ![lam (0 : Fin (l + 2)).castSucc, lam (0 : Fin (l + 1)).succ.castSucc]
    (content C w (lam (0 : Fin (l + 2)).castSucc))) :=
  boxBehind C Q D w (lam (0 : Fin (l + 2)).castSucc) (lam (0 : Fin (l + 1)).succ.castSucc)
    (lam (0 : Fin (l + 1)).succ.succ) hc

variable (C Q D w lam ν) in
/-- An element of the cap among the classes of pairs. -/
def capVal : (capBimodule C Q D w lam (0 : Fin (l + 1)).succ ν).carrier →+
    (TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (l + 1)).succ) ν ⊗[k]
      TensorProductAlgebra Q lam (ν + capContent C w lam (0 : Fin (l + 1)).succ)) ⧸
        capRelations C Q D w lam (0 : Fin (l + 1)).succ ν :=
  AddMonoidHom.mk' (fun y => y.1) fun _ _ => rfl

omit [Fintype I] [NeZero D] in
/-- It is injective. -/
theorem capVal_injective : Function.Injective (capVal C Q D w lam ν) :=
  fun _ _ h => Subtype.ext h

omit [Fintype I] [NeZero D] in
/-- The left action of the cap. -/
theorem capVal_smul (c : TensorProductAlgebra Q lam (ν + capContent C w lam (0 : Fin (l + 1)).succ))
    (y : (capBimodule C Q D w lam (0 : Fin (l + 1)).succ ν).carrier) :
    capVal C Q D w lam ν (c • y) =
      ((1 : TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (l + 1)).succ) ν) ⊗ₜ[k] c) •
        capVal C Q D w lam ν y := rfl

omit [Fintype I] [NeZero D] in
/-- The right action of the cap. -/
theorem capVal_op_smul (a : TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (l + 1)).succ) ν)
    (y : (capBimodule C Q D w lam (0 : Fin (l + 1)).succ ν).carrier) :
    capVal C Q D w lam ν (op a • y) =
      (TensorProductAlgebra.flip Q (lam ∘ gapSkip (0 : Fin (l + 1)).succ) a ⊗ₜ[k]
        (1 : TensorProductAlgebra Q lam (ν + capContent C w lam (0 : Fin (l + 1)).succ))) •
          capVal C Q D w lam ν y := rfl

variable (C Q D w lam ν) in
/-- A class of pairs as an element of the cap. -/
def capOf : (((TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (l + 1)).succ) ν ⊗[k]
      TensorProductAlgebra Q lam (ν + capContent C w lam (0 : Fin (l + 1)).succ)) ⧸
        capRelations C Q D w lam (0 : Fin (l + 1)).succ ν)) →+
    (capBimodule C Q D w lam (0 : Fin (l + 1)).succ ν).carrier :=
  AddMonoidHom.mk' (fun y => ⟨y, by
      refine Eq.trans (congrArg (· • y) ?_) (one_smul _ y)
      exact map_one (Algebra.TensorProduct.comm k
        (TensorProductAlgebra Q lam (ν + capContent C w lam (0 : Fin (l + 1)).succ))
        (TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (l + 1)).succ) ν))⟩)
    fun _ _ => Subtype.ext rfl

omit [Fintype I] [NeZero D] in
/-- It is inverse to the value. -/
theorem capVal_capOf (y) : capVal C Q D w lam ν (capOf C Q D w lam ν y) = y := rfl

variable (C Q D w lam ν) in
/-- The classes below, in the cap. -/
def capClass : TensorProductAlgebra Q lam (ν + capContent C w lam (0 : Fin (l + 1)).succ) →+
    (capBimodule C Q D w lam (0 : Fin (l + 1)).succ ν).carrier :=
  (capOf C Q D w lam ν).comp
    (secondClass C Q D w (lam := lam) (ν := ν) succ_zero_val).toAddMonoidHom

omit [Fintype I] [NeZero D] in
/-- Its value. -/
theorem capVal_capClass (z) : capVal C Q D w lam ν (capClass C Q D w lam ν z) =
    secondClass C Q D w succ_zero_val z := rfl

omit [Fintype I] [NeZero D] in
/-- The left action of the cap multiplies on the right by the reflection. -/
theorem smul_capClass
    (c z : TensorProductAlgebra Q lam (ν + capContent C w lam (0 : Fin (l + 1)).succ)) :
    c • capClass C Q D w lam ν z =
      capClass C Q D w lam ν (z * TensorProductAlgebra.flip Q lam c) := by
  refine capVal_injective ?_
  rw [capVal_smul, capVal_capClass, capVal_capClass, secondClass_mul,
    TensorProductAlgebra.flip_flip]

variable (C Q D w lam) in
/-- An element of the box behind in its module. -/
def behindIncl : (pointBimodule (behindBox C Q D w lam hc)).carrier →+
    (pairModule C Q D w (lam (0 : Fin (l + 1)).succ.castSucc)
        (lam (0 : Fin (l + 1)).succ.succ)).carrier :=
  AddMonoidHom.mk' (fun m => m.1) fun _ _ => rfl

omit [Fintype I] in
/-- It is fixed by forgetting and appending the unit. -/
theorem dropAppend_one_smul_behindIncl (m : (pointBimodule (behindBox C Q D w lam hc)).carrier) :
    dropAppend C Q w (lam (0 : Fin (l + 2)).castSucc) (lam (0 : Fin (l + 1)).succ.castSucc)
          (lam (0 : Fin (l + 1)).succ.succ) hc 1 • behindIncl C Q D w lam hc m =
      behindIncl C Q D w lam hc m :=
  GradedModuleCatB.smul_eq_self_of_mem_restrictCarrier m.2

omit [Fintype I] in
/-- The inclusion is injective. -/
theorem behindIncl_injective : Function.Injective (behindIncl C Q D w lam hc) :=
  fun _ _ h => Subtype.ext h

omit [Fintype I] in
/-- The action through forgetting and appending. -/
theorem behindIncl_smul
    (p : Block C Q w (lam (0 : Fin (l + 2)).castSucc) (lam (0 : Fin (l + 1)).succ.castSucc))
    (m : (pointBimodule (behindBox C Q D w lam hc)).carrier) :
    behindIncl C Q D w lam hc (p • m) =
      dropAppend C Q w (lam (0 : Fin (l + 2)).castSucc) (lam (0 : Fin (l + 1)).succ.castSucc)
          (lam (0 : Fin (l + 1)).succ.succ) hc p • behindIncl C Q D w lam hc m := rfl

variable (C Q D w lam) in
/-- **The box behind in the cap.** -/
def behindKappa : (pointBimodule (behindBox C Q D w lam hc)).carrier →+
    (capBimodule C Q D w lam (0 : Fin (l + 1)).succ ν).carrier :=
  (capOf C Q D w lam ν).comp
    ((behindDescend C Q D w lam (blockValue C Q D w lam hν hg hQ).toAddMonoidHom
      fun _ hx => blockValue_eq_zero hν hg hQ hx).comp (behindIncl C Q D w lam hc))

omit [Fintype I] in
/-- The value of a class. -/
theorem behindKappa_eq (m : (pointBimodule (behindBox C Q D w lam hc)).carrier)
    (x : Block C Q w (lam (0 : Fin (l + 1)).succ.castSucc) (lam (0 : Fin (l + 1)).succ.succ))
    (h : behindIncl C Q D w lam hc m = behindClass C Q D w lam x) :
    capVal C Q D w lam ν (behindKappa C Q D w lam hν hg hQ hc m) =
      blockValue C Q D w lam hν hg hQ x := by
  exact (congrArg (behindDescend C Q D w lam (blockValue C Q D w lam hν hg hQ).toAddMonoidHom
    fun _ hx => blockValue_eq_zero hν hg hQ hx) h).trans rfl

omit [Fintype I] in
/-- Every element of the box behind is a reflected class. -/
theorem exists_reflectedClass (m : (pointBimodule (behindBox C Q D w lam hc)).carrier) :
    ∃ r, behindIncl C Q D w lam hc m = behindClass C Q D w lam
        (reflectedClass C Q w lam hg hQ r) ∧
      behindKappa C Q D w lam hν hg hQ hc m =
        capClass C Q D w lam ν
          (secondHom C Q w lam hν hg hQ r * frontSecond C Q w lam hν hg hQ) := by
  obtain ⟨x, hx⟩ := behindClass_surjective (behindIncl C Q D w lam hc m)
  obtain ⟨r, rfl⟩ := reflectedClass_surjective hg hQ x
  refine ⟨r, hx.symm, capVal_injective ((behindKappa_eq hν hg hQ hc m _ hx.symm).trans ?_)⟩
  exact blockValue_reflectedClass hν hg hQ r

omit [Fintype I] [NeZero D] [Fact (IsParameterPolynomials C Q)] in
/-- The arrangements in front are fixed by the reflection. -/
theorem flip_frontSecond :
    TensorProductAlgebra.flip Q lam (frontSecond C Q w lam hν hg hQ) =
      frontSecond C Q w lam hν hg hQ := by
  rw [frontSecond, map_sum, map_sum]
  refine Finset.sum_congr rfl fun W _ => ?_
  rw [← Placement.sum_idem, map_sum, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Stendhal.idem_frame, toBelow_apply, StendhalAlgebra.ofOther_e,
    TensorProductAlgebra.mk_idem, TensorProductAlgebra.flip_idem]

variable (ι : Block C Q w (lam (0 : Fin (l + 2)).castSucc)
    (lam (0 : Fin (l + 1)).succ.castSucc) →ₙₐ[k]
  TensorProductAlgebra Q lam (ν + capContent C w lam (0 : Fin (l + 1)).succ))
  (hι : ∀ v : Canon.StendhalAlgebra hQ.toOther ![lam (0 : Fin (l + 2)).castSucc,
        lam (0 : Fin (l + 1)).succ.castSucc] g,
    ι ((TensorProductAlgebra.otherEquiv hQ _ (hg.trans hc)).symm
      (Canon.TensorProductAlgebra.ofStendhal _ _ _ v)) = frontBoxHom C Q w lam hν hg hQ v)
  (hflip : ∀ p, TensorProductAlgebra.flip Q lam (ι p) = ι (TensorProductAlgebra.flip Q _ p))

include hι in
omit [Fintype I] [NeZero D] [Fact (IsParameterPolynomials C Q)] in
/-- Its unit is the arrangements in front. -/
theorem map_one_eq_frontSecond : ι 1 = frontSecond C Q w lam hν hg hQ := by
  refine Eq.trans ?_ ((hι 1).trans (frontBoxHom_one hν hg hQ))
  exact congrArg ι (((congrArg (TensorProductAlgebra.otherEquiv hQ _ (hg.trans hc)).symm
    (map_one (Canon.TensorProductAlgebra.ofStendhal hQ.toOther
      ![lam (0 : Fin (l + 2)).castSucc,
        lam (0 : Fin (l + 1)).succ.castSucc] g))).trans (map_one _)).symm)

include hι hflip in
omit [Fintype I] [NeZero D] in
/-- One generator in front passes. -/
theorem blockValue_dropAppend_mul_of_lift
    {v : Canon.StendhalAlgebra hQ.toOther ![lam (0 : Fin (l + 2)).castSucc,
        lam (0 : Fin (l + 1)).succ.castSucc] g}
    (hv : ∃ v', IsBehindLift C Q w lam hν hg hQ hc v v')
    (hfix : TensorProductAlgebra.flip Q _ ((TensorProductAlgebra.otherEquiv hQ _
        (hg.trans hc)).symm (Canon.TensorProductAlgebra.ofStendhal _ _ _ v)) =
      (TensorProductAlgebra.otherEquiv hQ _ (hg.trans hc)).symm
        (Canon.TensorProductAlgebra.ofStendhal _ _ _ v)) (r) :
    blockValue C Q D w lam hν hg hQ (dropAppend C Q w
          (lam (0 : Fin (l + 2)).castSucc) (lam (0 : Fin (l + 1)).succ.castSucc)
          (lam (0 : Fin (l + 1)).succ.succ) hc
        ((TensorProductAlgebra.otherEquiv hQ _ (hg.trans hc)).symm
          (Canon.TensorProductAlgebra.ofStendhal _ _ _ v)) *
        reflectedClass C Q w lam hg hQ r) =
      secondClass C Q D w succ_zero_val
        (secondHom C Q w lam hν hg hQ r * frontSecond C Q w lam hν hg hQ *
          TensorProductAlgebra.flip Q lam (ι ((TensorProductAlgebra.otherEquiv hQ _
            (hg.trans hc)).symm (Canon.TensorProductAlgebra.ofStendhal _ _ _ v)))) := by
  obtain ⟨v', hdrop, hflip', hval⟩ := hv
  rw [hdrop, ← hflip', ← reflectedClass_apply, ← reflectedClass_mul, blockValue_reflectedClass]
  refine congrArg (secondClass C Q D w succ_zero_val) ?_
  rw [← secondHom_mul hν hg hQ, mul_assoc, mul_assoc, hval]
  refine congrArg (_ * ·) (Eq.symm ?_)
  refine (congrArg (_ * ·) ((hflip _).trans (congrArg ι hfix))).trans ?_
  rw [hι, ← map_one_eq_frontSecond hν hg hQ hc ι hι, ← hι v, ← map_mul, one_mul]

include hι hflip in
omit [Fintype I] in
/-- **A diagram in front passes.** -/
theorem blockValue_dropAppend_mul
    (p : Block C Q w (lam (0 : Fin (l + 2)).castSucc) (lam (0 : Fin (l + 1)).succ.castSucc))
    (r) :
    blockValue C Q D w lam hν hg hQ (dropAppend C Q w
          (lam (0 : Fin (l + 2)).castSucc) (lam (0 : Fin (l + 1)).succ.castSucc)
          (lam (0 : Fin (l + 1)).succ.succ) hc p *
        reflectedClass C Q w lam hg hQ r) =
      secondClass C Q D w succ_zero_val
        (secondHom C Q w lam hν hg hQ r * frontSecond C Q w lam hν hg hQ *
          TensorProductAlgebra.flip Q lam (ι p)) := by
  obtain ⟨v, rfl⟩ := ((TensorProductAlgebra.otherEquiv hQ _ (hg.trans hc)).symm.surjective.comp
    (Canon.TensorProductAlgebra.ofStendhal_surjective hQ.toOther
      ![lam (0 : Fin (l + 2)).castSucc,
        lam (0 : Fin (l + 1)).succ.castSucc])) p
  have he : ∀ (W : Triple g 2) (r), _ := fun W r =>
    blockValue_dropAppend_mul_of_lift hν hg hQ hc ι hι hflip (D := D)
      (v := Canon.StendhalAlgebra.e hQ.toOther ![lam (0 : Fin (l + 2)).castSucc,
        lam (0 : Fin (l + 1)).succ.castSucc] W)
      (exists_isBehindLift_e hν hg hQ hc W) (by
        rw [otherEquiv_symm_ofStendhal, StendhalAlgebra.ofOther_e, TensorProductAlgebra.mk_idem,
          TensorProductAlgebra.flip_idem]) r
  induction v using Canon.StendhalAlgebra.induction generalizing r with
  | algebraMap c =>
    rw [Function.comp_apply, Algebra.algebraMap_eq_smul_one,
      ← Canon.StendhalAlgebra.sum_e hQ.toOther ![lam (0 : Fin (l + 2)).castSucc,
        lam (0 : Fin (l + 1)).succ.castSucc], map_smul,
      map_smul, map_smul, map_smul, map_smul, smul_mul_assoc, map_smul, mul_smul_comm, map_smul]
    refine congrArg (c • ·) ?_
    simp only [map_sum]
    refine ((congrArg _ (Finset.sum_mul _ _ _)).trans (map_sum _ _ _)).trans
      ((Finset.sum_congr rfl fun W _ => he W r).trans ?_)
    exact ((congrArg (secondClass C Q D w succ_zero_val) (Finset.mul_sum _ _ _)).trans
      (map_sum _ _ _)).symm
  | add v v' hv hv' =>
    simp only [Function.comp_apply] at hv hv' ⊢
    rw [map_add, map_add, map_add, add_mul, map_add, hv, hv', map_add, map_add, mul_add, map_add]
  | mul v v' hv hv' =>
    simp only [Function.comp_apply] at hv hv' ⊢
    set ψ := dropAppend C Q w (lam (0 : Fin (l + 2)).castSucc)
      (lam (0 : Fin (l + 1)).succ.castSucc) (lam (0 : Fin (l + 1)).succ.succ) hc
    set a := (TensorProductAlgebra.otherEquiv hQ _ (hg.trans hc)).symm
      (Canon.TensorProductAlgebra.ofStendhal _ _ _ v) with ha
    set b := (TensorProductAlgebra.otherEquiv hQ _ (hg.trans hc)).symm
      (Canon.TensorProductAlgebra.ofStendhal _ _ _ v') with hb
    have hvv : (TensorProductAlgebra.otherEquiv hQ _ (hg.trans hc)).symm
        (Canon.TensorProductAlgebra.ofStendhal _ _ _ (v * v')) = a * b := by
      rw [ha, hb, map_mul, map_mul]
    obtain ⟨r', hr'⟩ := reflectedClass_surjective hg hQ (ψ b * reflectedClass C Q w lam hg hQ r)
    have h' := hv' r
    rw [← hr', blockValue_reflectedClass] at h'
    rw [hvv, map_mul ψ, mul_assoc (ψ a), ← hr', hv r', map_mul ι,
      TensorProductAlgebra.flip_mul, secondClass_mul]
    refine (congrArg (_ • ·) (show secondClass C Q D w succ_zero_val _ = _ from h')).trans ?_
    rw [← secondClass_mul, mul_assoc _ (TensorProductAlgebra.flip Q lam _)]
  | e W =>
    exact he W r
  | x q =>
    exact blockValue_dropAppend_mul_of_lift hν hg hQ hc ι hι hflip
      (v := Canon.StendhalAlgebra.x hQ.toOther ![lam (0 : Fin (l + 2)).castSucc,
        lam (0 : Fin (l + 1)).succ.castSucc] g q)
      (exists_isBehindLift_x hν hg hQ hc q) (by
        rw [otherEquiv_symm_ofStendhal, StendhalAlgebra.ofOther_x]
        exact flip_dotPos q) r
  | tau q =>
    exact blockValue_dropAppend_mul_of_lift hν hg hQ hc ι hι hflip
      (v := Canon.StendhalAlgebra.tau hQ.toOther ![lam (0 : Fin (l + 2)).castSucc,
        lam (0 : Fin (l + 1)).succ.castSucc] g q)
      (exists_isBehindLift_tau hν hg hQ hc q) (by
        rw [otherEquiv_symm_ofStendhal, StendhalAlgebra.ofOther_tau]
        exact flip_crossPos q) r

include hι hflip in
omit [Fintype I] in
/-- **It respects the box in front.** -/
theorem behindKappa_smul
    (p : Block C Q w (lam (0 : Fin (l + 2)).castSucc) (lam (0 : Fin (l + 1)).succ.castSucc))
    (m : (pointBimodule (behindBox C Q D w lam hc)).carrier) :
    behindKappa C Q D w lam hν hg hQ hc (p • m) =
      ι p • behindKappa C Q D w lam hν hg hQ hc m := by
  obtain ⟨r, hr, hm⟩ := exists_reflectedClass hν hg hQ hc m
  refine capVal_injective ?_
  rw [hm, smul_capClass, capVal_capClass, behindKappa_eq hν hg hQ hc (p • m)
    (dropAppend C Q w (lam (0 : Fin (l + 2)).castSucc) (lam (0 : Fin (l + 1)).succ.castSucc)
          (lam (0 : Fin (l + 1)).succ.succ) hc p * reflectedClass C Q w lam hg hQ r)
    (by rw [behindIncl_smul, hr, smul_behindClass])]
  exact blockValue_dropAppend_mul hν hg hQ hc ι hι hflip p r

omit [Fintype I] in
/-- The unit of forgetting and appending. -/
theorem dropAppend_one :
    dropAppend C Q w (lam (0 : Fin (l + 2)).castSucc) (lam (0 : Fin (l + 1)).succ.castSucc)
        (lam (0 : Fin (l + 1)).succ.succ) hc 1 =
      (TensorProductAlgebra.otherEquiv hQ _ hg).symm (Canon.TensorProductAlgebra.ofStendhal _ _ _
        ((Placement.lastRed g (boxLabels lam (0 : Fin (l + 1)).succ)).unit hQ.toOther)) := by
  have h := dropAppend_ofStendhal hg hQ hc (1 : Canon.StendhalAlgebra hQ.toOther _ g)
  simp only [map_one] at h
  refine (congrArg _ (((congrArg (TensorProductAlgebra.otherEquiv hQ _ (hg.trans hc)).symm
    (map_one (Canon.TensorProductAlgebra.ofStendhal hQ.toOther
      (boxLabels lam (0 : Fin (l + 2))) g))).trans (map_one _)).symm)).trans
      (h.trans (congrArg _ ?_))
  rw [← map_one (Canon.TensorProductAlgebra.ofStendhal hQ.toOther
      (Fin.init (boxLabels lam (0 : Fin (l + 1)).succ)) g),
    Canon.TensorProductAlgebra.appendRed, Placement.quotientHom_ofStendhal, Placement.hom_one]

omit [Fintype I] in
/-- The unit of forgetting and appending on a reflected class. -/
theorem dropAppend_one_mul_reflectedClass (r) :
    dropAppend C Q w (lam (0 : Fin (l + 2)).castSucc) (lam (0 : Fin (l + 1)).succ.castSucc)
          (lam (0 : Fin (l + 1)).succ.succ) hc 1 * reflectedClass C Q w lam hg hQ r =
      reflectedClass C Q w lam hg hQ
        (r * (Placement.lastRed g (boxLabels lam (0 : Fin (l + 1)).succ)).unit hQ.toOther) := by
  rw [reflectedClass_mul, dropAppend_one hg hQ hc, reflectedClass_apply]
  refine congrArg (· * _) ?_
  rw [← Placement.sum_idem, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Placement.idem, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [reflectedClass_apply, otherEquiv_symm_ofStendhal, StendhalAlgebra.ofOther_e,
    TensorProductAlgebra.mk_idem, TensorProductAlgebra.flip_idem]

omit [Fintype I] in
/-- A scalar acts by multiplying. -/
theorem behindKappa_algebraMap_smul (c : k)
    (m : (pointBimodule (behindBox C Q D w lam hc)).carrier) :
    behindKappa C Q D w lam hν hg hQ hc
        (algebraMap k (Block C Q w (lam (0 : Fin (l + 2)).castSucc)
          (lam (0 : Fin (l + 1)).succ.castSucc)) c • m) =
      capOf C Q D w lam ν
        (c • capVal C Q D w lam ν (behindKappa C Q D w lam hν hg hQ hc m)) := by
  obtain ⟨r, hr, hm⟩ := exists_reflectedClass hν hg hQ hc m
  have hfix : behindClass C Q D w lam (dropAppend C Q w
      (lam (0 : Fin (l + 2)).castSucc) (lam (0 : Fin (l + 1)).succ.castSucc)
          (lam (0 : Fin (l + 1)).succ.succ) hc 1 *
      reflectedClass C Q w lam hg hQ r) =
        behindClass C Q D w lam (reflectedClass C Q w lam hg hQ r) := by
    rw [← smul_behindClass, ← hr, dropAppend_one_smul_behindIncl]
  have h1 := behindKappa_eq hν hg hQ hc m _ (hr.trans hfix.symm)
  refine capVal_injective ?_
  rw [capVal_capOf, Algebra.algebraMap_eq_smul_one,
    behindKappa_eq hν hg hQ hc ((c • (1 : Block C Q w _ _)) • m)
    (dropAppend C Q w (lam (0 : Fin (l + 2)).castSucc) (lam (0 : Fin (l + 1)).succ.castSucc)
          (lam (0 : Fin (l + 1)).succ.succ) hc (c • 1) * reflectedClass C Q w lam hg hQ r)
    (by rw [behindIncl_smul, hr, smul_behindClass]),
    map_smul, smul_mul_assoc, map_smul]
  exact congrArg (c • ·) h1.symm

omit [Fintype I] in
/-- **It respects the strands beside the empty box.** -/
theorem behindKappa_op_smul (c : ULift.{u} k)
    (m : (pointBimodule (behindBox C Q D w lam hc)).carrier) :
    behindKappa C Q D w lam hν hg hQ hc (op c • m) =
      op (unitBox k (TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (l + 1)).succ) ν) c) •
        behindKappa C Q D w lam hν hg hQ hc m := by
  refine (behindKappa_algebraMap_smul hν hg hQ hc c.down m).trans ?_
  refine capVal_injective ?_
  rw [capVal_capOf, capVal_op_smul]
  show c.down • _ = (TensorProductAlgebra.flip Q _ (algebraMap k _ c.down) ⊗ₜ[k] _) • _
  rw [Algebra.algebraMap_eq_smul_one, map_smul, TensorProductAlgebra.flip_apply, map_one,
    unop_one, ← TensorProduct.smul_tmul', smul_assoc]
  exact congrArg (c.down • ·) (one_smul _ _).symm

omit [Fintype I] [NeZero D] [Fact (IsParameterPolynomials C Q)] in
/-- The arrangements in front have degree zero. -/
theorem frontSecond_mem_grading :
    frontSecond C Q w lam hν hg hQ ∈
      grading C Q D lam (ν + capContent C w lam (0 : Fin (l + 1)).succ) (D * 0) := by
  refine toBelow_mem_grading hν hg hQ (sum_mem fun W _ => ?_)
  rw [← Placement.hom_one]
  exact Placement.hom_mem_degreePiece _ _ (SetLike.GradedOne.one_mem
    (A := Canon.StendhalAlgebra.degreePiece hQ.toOther _ g))

omit [Fintype I] [NeZero D] in
/-- The classes below keep degrees, shifted by the box. -/
theorem capClass_mem {n : ℤ}
    {z : TensorProductAlgebra Q lam (ν + capContent C w lam (0 : Fin (l + 1)).succ)}
    (hz : z ∈ grading C Q D lam (ν + capContent C w lam (0 : Fin (l + 1)).succ)
      (n - -(D * boxShift C w (lam (0 : Fin (l + 1)).succ.castSucc) : ℤ))) :
    capClass C Q D w lam ν z ∈ (capBimodule C Q D w lam (0 : Fin (l + 1)).succ ν).deg n := by
  show secondClass C Q D w succ_zero_val z ∈
    (coevaluationBimodule C Q D w lam (0 : Fin (l + 1)).succ ν).deg n
  refine ⟨_, ?_, rfl⟩
  exact sum_mem fun t _ => capTensor_mem_grading (secondPlace succ_zero_val t) hz

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- A homogeneous class of the box behind has a homogeneous reading. -/
theorem exists_reflectedClass_mem {n : ℤ}
    {x : Block C Q w (lam (0 : Fin (l + 1)).succ.castSucc) (lam (0 : Fin (l + 1)).succ.succ)}
    (hx : x ∈ FoamCat.Webster.grading C Q D (capPair lam (0 : Fin (l + 1)).succ)
      (capContent C w lam (0 : Fin (l + 1)).succ) n) :
    ∃ r, reflectedClass C Q w lam hg hQ r = x ∧
      secondHom C Q w lam hν hg hQ r * frontSecond C Q w lam hν hg hQ ∈
        grading C Q D lam (ν + capContent C w lam (0 : Fin (l + 1)).succ) n := by
  by_cases hd : (D : ℤ) ∣ n
  · obtain ⟨d, rfl⟩ := hd
    rw [grading_mul] at hx
    obtain ⟨r, hr, hre⟩ := TensorProductAlgebra.otherEquiv_mem_degreePiece hQ hg
      (TensorProductAlgebra.flip_mem_grading Q _ _ _
        (fun i j => by simp [CartanDatum.pairing, C.symm i j]) hx)
    refine ⟨r, ?_, ?_⟩
    · rw [reflectedClass_apply, show Canon.TensorProductAlgebra.ofStendhal hQ.toOther _ g r = _
        from hre, AlgEquiv.symm_apply_apply, TensorProductAlgebra.flip_flip]
    · have hH : secondHom C Q w lam hν hg hQ r ∈
          grading C Q D lam (ν + capContent C w lam (0 : Fin (l + 1)).succ) (D * d) := by
        rw [secondHom, LinearMap.comp_apply, LinearMap.sum_apply]
        exact toBelow_mem_grading hν hg hQ
          (sum_mem fun W _ => Placement.hom_mem_degreePiece _ _ hr)
      have := SetLike.mul_mem_graded hH (frontSecond_mem_grading (D := D) hν hg hQ)
      rwa [mul_zero, add_zero] at this
  · rw [grading_eq_bot hd] at hx
    obtain rfl := (Submodule.mem_bot k).1 hx
    refine ⟨0, map_zero _, ?_⟩
    rw [map_zero, zero_mul]
    exact zero_mem _

omit [Fintype I] in
/-- **It keeps degrees.** -/
theorem behindKappa_mem (n : ℤ) (m : (pointBimodule (behindBox C Q D w lam hc)).carrier)
    (hm : m ∈ (pointBimodule (behindBox C Q D w lam hc)).deg n) :
    behindKappa C Q D w lam hν hg hQ hc m ∈
      (capBimodule C Q D w lam (0 : Fin (l + 1)).succ ν).deg n := by
  obtain ⟨x, hx, he⟩ := hm
  obtain ⟨r, rfl, hr⟩ := exists_reflectedClass_mem hν hg hQ hx
  have hval : behindKappa C Q D w lam hν hg hQ hc m = capClass C Q D w lam ν
      (secondHom C Q w lam hν hg hQ r * frontSecond C Q w lam hν hg hQ) :=
    capVal_injective ((behindKappa_eq hν hg hQ hc m _ he.symm).trans
      (blockValue_reflectedClass hν hg hQ r))
  rw [hval]
  exact capClass_mem hr

section Beside

variable (C Q D w lam) in
/-- A diagram of words as an element of the box behind. -/
def behindElement : Canon.StendhalAlgebra hQ.toOther (boxLabels lam (0 : Fin (l + 1)).succ) g →+
    (pointBimodule (behindBox C Q D w lam hc)).carrier :=
  AddMonoidHom.mk' (fun r => ⟨behindClass C Q D w lam
      (dropAppend C Q w (lam (0 : Fin (l + 2)).castSucc) (lam (0 : Fin (l + 1)).succ.castSucc)
          (lam (0 : Fin (l + 1)).succ.succ) hc 1 * reflectedClass C Q w lam hg hQ r), by
      show dropAppend C Q w (lam (0 : Fin (l + 2)).castSucc) (lam (0 : Fin (l + 1)).succ.castSucc)
          (lam (0 : Fin (l + 1)).succ.succ) hc 1 • behindClass C Q D w lam _ =
        behindClass C Q D w lam _
      rw [smul_behindClass, ← mul_assoc, ← map_mul, one_mul]⟩)
    fun r r' => Subtype.ext (by
      show behindClass C Q D w lam _ = behindClass C Q D w lam _ + behindClass C Q D w lam _
      rw [← map_add, ← mul_add, map_add])

omit [Fintype I] in
/-- Its value in the module. -/
theorem behindIncl_behindElement (r) :
    behindIncl C Q D w lam hc (behindElement C Q D w lam hg hQ hc r) = behindClass C Q D w lam
      (dropAppend C Q w (lam (0 : Fin (l + 2)).castSucc) (lam (0 : Fin (l + 1)).succ.castSucc)
          (lam (0 : Fin (l + 1)).succ.succ) hc 1 * reflectedClass C Q w lam hg hQ r) := rfl

omit [Fintype I] in
/-- An element of the box behind comes back from its diagram of words. -/
theorem behindElement_of_eq {m : (pointBimodule (behindBox C Q D w lam hc)).carrier} {r}
    (h : behindIncl C Q D w lam hc m =
      behindClass C Q D w lam (reflectedClass C Q w lam hg hQ r)) :
    behindElement C Q D w lam hg hQ hc r = m :=
  behindIncl_injective hc (by
    rw [behindIncl_behindElement, ← smul_behindClass, ← h, dropAppend_one_smul_behindIncl])

variable (C Q D w lam ν) in
/-- An element of the box behind and an element above, beside nothing. -/
def behindPair : (pointBimodule (behindBox C Q D w lam hc)).carrier →+
    TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (l + 1)).succ) ν →+
    BalancedTensorProduct (ULift.{u} k) (pointBimodule (behindBox C Q D w lam hc)).carrier
      (BesideStrip (unitBox k (TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (l + 1)).succ) ν))) :=
  AddMonoidHom.mk' (fun m =>
      (BalancedTensorProduct.tmulHom (ULift.{u} k)
        (pointBimodule (behindBox C Q D w lam hc)).carrier
        (BesideStrip (unitBox k (TensorProductAlgebra Q
          (lam ∘ gapSkip (0 : Fin (l + 1)).succ) ν))) m).comp
        (AddMonoidHom.mk' (fun a => allBeside (TensorProductAlgebra.flip Q _ a))
          fun a a' => BesideStrip.ext (map_add (TensorProductAlgebra.flip Q _) a a')))
    fun m m' => by
      rw [map_add]
      rfl

omit [Fintype I] in
/-- Scalars move between the two. -/
theorem behindPair_smul (c : k) (m : (pointBimodule (behindBox C Q D w lam hc)).carrier)
    (a : TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (l + 1)).succ) ν) :
    behindPair C Q D w lam ν hc (op (ULift.up.{u} c) • m) a =
      behindPair C Q D w lam ν hc m (c • a) := by
  refine (BalancedTensorProduct.tmulHom_balanced m (ULift.up.{u} c) _).trans ?_
  refine congrArg _ (BesideStrip.ext ?_)
  show algebraMap k _ c * TensorProductAlgebra.flip Q _ a = TensorProductAlgebra.flip Q _ (c • a)
  rw [map_smul, Algebra.smul_def]

omit [Fintype I] in
/-- What the box behind kills gives nothing. -/
theorem behindElement_eq_zero {r} (hr : r ∈ boxSubmodule C Q D w lam hg hQ) :
    behindElement C Q D w lam hg hQ hc r = 0 :=
  behindIncl_injective hc (by
    have h0 : behindClass C Q D w lam (reflectedClass C Q w lam hg hQ r) = 0 :=
      behindClass_eq_zero.2 hr
    rw [behindIncl_behindElement, ← smul_behindClass, h0, smul_zero, map_zero])

omit [Fintype I] in
/-- A scalar multiple of a diagram of words. -/
theorem behindElement_smul (c : k) (r) :
    behindElement C Q D w lam hg hQ hc (c • r) =
      op (ULift.up.{u} c) • behindElement C Q D w lam hg hQ hc r := by
  refine behindIncl_injective hc ?_
  refine Eq.trans ?_ (behindIncl_smul hc (algebraMap k _ c) _).symm
  rw [behindIncl_behindElement, behindIncl_behindElement, smul_behindClass, ← mul_assoc,
    ← map_mul, mul_one, Algebra.algebraMap_eq_smul_one, map_smul, map_smul, smul_mul_assoc,
    mul_smul_comm]

variable (C Q D w lam ν) in
/-- Diagrams of words modulo what the box behind kills, and elements above, beside nothing. -/
def wordsToBeside :
    (Canon.StendhalAlgebra hQ.toOther (boxLabels lam (0 : Fin (l + 1)).succ) g ⧸
        boxSubmodule C Q D w lam hg hQ) ⊗[k]
      TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (l + 1)).succ) ν →+
    BalancedTensorProduct (ULift.{u} k) (pointBimodule (behindBox C Q D w lam hc)).carrier
      (BesideStrip (unitBox k (TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (l + 1)).succ) ν))) :=
  TensorProduct.liftAddHom
    (QuotientAddGroup.lift (boxSubmodule C Q D w lam hg hQ).toAddSubgroup
      ((behindPair C Q D w lam ν hc).comp (behindElement C Q D w lam hg hQ hc))
      fun r hr => (congrArg (behindPair C Q D w lam ν hc)
        (behindElement_eq_zero hg hQ hc hr)).trans (map_zero _))
    fun c q a => by
      obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      exact (congrArg (fun m => behindPair C Q D w lam ν hc m a)
        (behindElement_smul hg hQ hc c r)).trans (behindPair_smul hc c _ a)

omit [Fintype I] in
/-- Its value. -/
theorem wordsToBeside_tmul (r)
    (a : TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (l + 1)).succ) ν) :
    wordsToBeside C Q D w lam ν hg hQ hc (TensorProduct.map
        (boxSubmodule C Q D w lam hg hQ).mkQ LinearMap.id (r ⊗ₜ[k] a)) =
      behindPair C Q D w lam ν hc (behindElement C Q D w lam hg hQ hc r) a := rfl

include hν in
omit [Fintype I] in
/-- The box behind with strands beside it comes from diagrams of words. -/
theorem wordsToBeside_surjective (z : BalancedTensorProduct (ULift.{u} k)
      (pointBimodule (behindBox C Q D w lam hc)).carrier
      (BesideStrip (unitBox k (TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (l + 1)).succ) ν)))) :
    ∃ c, wordsToBeside C Q D w lam ν hg hQ hc
        (TensorProduct.map (boxSubmodule C Q D w lam hg hQ).mkQ LinearMap.id c) = z := by
  induction z using BalancedTensorProduct.tmul_induction with
  | zero => exact ⟨0, (congrArg _ (map_zero _)).trans (map_zero _)⟩
  | add a b ha hb =>
    obtain ⟨⟨c, rfl⟩, ⟨c', rfl⟩⟩ := And.intro ha hb
    exact ⟨c + c', (congrArg _ (map_add _ c c')).trans (map_add _ _ _)⟩
  | tmul m y =>
    obtain ⟨r, hr, -⟩ := exists_reflectedClass hν hg hQ hc m
    refine ⟨r ⊗ₜ[k] TensorProductAlgebra.flip Q _ y.val, (wordsToBeside_tmul hg hQ hc r _).trans ?_⟩
    rw [behindElement_of_eq hg hQ hc hr]
    show BalancedTensorProduct.tmulHom (ULift.{u} k) _ _ m (allBeside
      (TensorProductAlgebra.flip Q _ (TensorProductAlgebra.flip Q _ y.val))) = _
    refine congrArg _ (BesideStrip.ext ?_)
    exact TensorProductAlgebra.flip_flip Q _ y.val

omit [Fintype I] in
/-- The value of a diagram of words. -/
theorem capVal_behindKappa_behindElement (r) :
    capVal C Q D w lam ν (behindKappa C Q D w lam hν hg hQ hc
        (behindElement C Q D w lam hg hQ hc r)) =
      secondClass C Q D w succ_zero_val
        (secondHom C Q w lam hν hg hQ r * frontSecond C Q w lam hν hg hQ) := by
  rw [behindKappa_eq hν hg hQ hc _ _ (behindIncl_behindElement hg hQ hc r).symm,
    dropAppend_one_mul_reflectedClass, blockValue_reflectedClass]
  show secondClass C Q D w succ_zero_val _ = _
  rw [← secondHom_mul hν hg hQ, secondHom_lastUnit, mul_assoc, frontSecond_mul_self]

omit [Fintype I] in
/-- The map from diagrams of words is that below the box in front. -/
theorem capVal_boxTensor_wordsToBeside (c) :
    capVal C Q D w lam ν (boxTensor (behindKappa C Q D w lam hν hg hQ hc)
        (behindKappa_op_smul hν hg hQ hc) (wordsToBeside C Q D w lam ν hg hQ hc
          (TensorProduct.map (boxSubmodule C Q D w lam hg hQ).mkQ LinearMap.id c))) =
      secondTensor C Q D w lam hν hg hQ c := by
  induction c using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add c c' h h' => simp only [map_add, h, h']
  | tmul r a =>
    rw [wordsToBeside_tmul, secondTensor_tmul]
    show capVal C Q D w lam ν (op (TensorProductAlgebra.flip Q _ a) •
      behindKappa C Q D w lam hν hg hQ hc (behindElement C Q D w lam hg hQ hc r)) = _
    rw [capVal_op_smul, TensorProductAlgebra.flip_flip, capVal_behindKappa_behindElement]

omit [Fintype I] in
/-- **Strands beside lose nothing.** -/
theorem injective_behindKappa
    (hmod : HasCapModules C Q D w lam (0 : Fin (l + 1)).succ ν) :
    Function.Injective (boxTensor (behindKappa C Q D w lam hν hg hQ hc)
      (behindKappa_op_smul hν hg hQ hc)) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  obtain ⟨c, rfl⟩ := wordsToBeside_surjective hν hg hQ hc z
  rw [map_mkQ_eq_zero_of_secondTensor_eq_zero hν hg hQ hmod
    ((capVal_boxTensor_wordsToBeside hν hg hQ hc c).symm.trans
      ((congrArg (capVal C Q D w lam ν) hz).trans (map_zero _))), map_zero]

omit [Fintype I] [NeZero D] in
/-- What the box behind with strands beside it gives. -/
theorem secondSpan_le_range :
    secondSpan C Q D w lam hν hg hQ ≤
      LinearMap.range (secondTensor C Q D w lam hν hg hQ) :=
  Submodule.span_le.2 fun _ ⟨a, r, h⟩ => ⟨r ⊗ₜ[k] a, h.symm⟩

omit [Fintype I] in
/-- **All below the box in front comes from the box behind.** -/
theorem exists_behindKappa_eq (hmod : HasCapModules C Q D w lam (0 : Fin (l + 1)).succ ν)
    (y : (capBimodule C Q D w lam (0 : Fin (l + 1)).succ ν).carrier)
    (hy : frontSecond C Q w lam hν hg hQ • y = y) :
    ∃ z, boxTensor (behindKappa C Q D w lam hν hg hQ hc)
      (behindKappa_op_smul hν hg hQ hc) z = y := by
  obtain ⟨z₀, hz₀⟩ := secondClass_surjective succ_zero_val hQ hmod (capVal C Q D w lam ν y)
  obtain rfl : capClass C Q D w lam ν z₀ = y := capVal_injective hz₀
  rw [smul_capClass, flip_frontSecond] at hy
  obtain ⟨c, hc'⟩ := secondSpan_le_range hν hg hQ (secondClass_mul_mem (D := D) hν hg hQ z₀)
  refine ⟨wordsToBeside C Q D w lam ν hg hQ hc
    (TensorProduct.map (boxSubmodule C Q D w lam hg hQ).mkQ LinearMap.id c), capVal_injective ?_⟩
  rw [capVal_boxTensor_wordsToBeside hν hg hQ hc c, ← hy, capVal_capClass]
  exact hc'

variable (C Q D w lam) in
/-- **The cap below the box in front is the box behind with strands beside it.** -/
def behindBeside (hmod : HasCapModules C Q D w lam (0 : Fin (l + 1)).succ ν) :
    CrossBeside ι (unitBox k (TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (l + 1)).succ) ν))
      (pointBimodule (behindBox C Q D w lam hc))
      (capBimodule C Q D w lam (0 : Fin (l + 1)).succ ν) where
  κ := behindKappa C Q D w lam hν hg hQ hc
  κ_smul := behindKappa_smul hν hg hQ hc ι hι hflip
  κ_op_smul := behindKappa_op_smul hν hg hQ hc
  κ_mem := behindKappa_mem hν hg hQ hc
  injective := injective_behindKappa hν hg hQ hc hmod
  exists_eq y hy := exists_behindKappa_eq hν hg hQ hc hmod y
    (by rw [← map_one_eq_frontSecond hν hg hQ hc ι hι]; exact hy)

end Beside

end FloerLinks.Webster.CupFirst

end
