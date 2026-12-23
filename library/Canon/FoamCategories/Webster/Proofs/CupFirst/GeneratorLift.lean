import Canon.FoamCategories.Webster.Proofs.CupFirst.BoxFlip
import Canon.FoamCategories.Webster.Proofs.CupFirst.CrossingExchange
import Canon.FoamCategories.Webster.Proofs.CupFirst.RestFlip
import Canon.Lemmas.FloerLinks.Webster.Moves.GeneratorHom
import Canon.Lemmas.FloerLinks.Webster.StandardStrata

/-!
# Maps out of a cap and a cup at the first place

The bimodule of a cup at the first place is generated below by the class of the caps with their
maxima in front, with the relations of the box. So a map out of it is an element fixed by the box
and killed by what is killed in the box, and a map out of the product of a cap and a cup at the
first place is such an element on either side that is balanced for the strands beside the boxes.

## Main statements

* `FloerLinks.Webster.CupFirst.exists_frontClassLift`: maps out of the cup.
* `FloerLinks.Webster.CupFirst.exists_capCupHom`: maps out of the product.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster.CupFirst

open CategoryTheory
open FoamCat.Webster KLR KLR.CupCap QuantumGroup MulOpposite BalancedTensorProduct
open RightGradedModuleCat RightGradedModuleCat.GradedBimodule
open scoped TensorProduct Classical

variable {I : Type u} [Fintype I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {D : ℕ} {w : List I}
  {l : ℕ}

section Lift

variable {lamPlus : Fin (l + 2) → I → ℕ} {ν : Multiset I} {P : Type max u v} [AddCommGroup P]
  [Module (TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0))ᵐᵒᵖ P]

omit [Fintype I] in
/-- An element that the box fixes and whose box kills it is killed by what the classes in front
kill. -/
theorem op_smul_eq_zero_of_frontClass_eq_zero (hmod : HasCapModules C Q D w lamPlus 0 ν) {p : P}
    (hfix : op (boxBelow C Q w lamPlus ν 1) • p = p)
    (hkill : ∀ b ∈ boxRightKilled C Q D w (lamPlus (0 : Fin (l + 1)).castSucc)
      (lamPlus (0 : Fin (l + 1)).succ), op (boxBelow C Q w lamPlus ν (unop b)) • p = 0)
    {z : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0)}
    (hz : frontClass C Q D w lamPlus ν z = 0) : op z • p = 0 := by
  let φ : BoxModule C Q D w (lamPlus (0 : Fin (l + 1)).castSucc)
        (lamPlus (0 : Fin (l + 1)).succ) →+ BoxRestriction C Q w lamPlus ν →+ P :=
    QuotientAddGroup.lift _
      (AddMonoidHom.mk' (fun b => AddMonoidHom.mk'
          (fun y => op y.1 • op (boxBelow C Q w lamPlus ν (unop b)) • p)
          fun y y' => (congrArg (· • _) (MulOpposite.op_add _ _)).trans (add_smul _ _ _))
        fun b b' => AddMonoidHom.ext fun y => by
          show op y.1 • op (boxBelow C Q w lamPlus ν (unop b + unop b')) • p = _
          rw [map_add, MulOpposite.op_add, add_smul, smul_add]
          rfl)
      fun b hb => AddMonoidHom.ext fun y => (congrArg (op y.1 • ·) (hkill b hb)).trans (smul_zero _)
  let F : BalancedTensorProduct
      (Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ))
      (BoxModule C Q D w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ))
      (BoxRestriction C Q w lamPlus ν) →+ P :=
    BalancedTensorProduct.lift φ fun q a y => by
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      rw [← Submodule.Quotient.mk_smul]
      show op y.1 • op (boxBelow C Q w lamPlus ν (unop b * a)) • p =
        op (boxBelow C Q w lamPlus ν a * y.1) • op (boxBelow C Q w lamPlus ν (unop b)) • p
      rw [MulOpposite.op_mul (boxBelow C Q w lamPlus ν a), mul_smul, ← mul_smul
        (op (boxBelow C Q w lamPlus ν a)), ← MulOpposite.op_mul, ← map_mul]
  have hF : F (unitTensor C Q D w lamPlus ν z) = op z • p := by
    show op (boxBelow C Q w lamPlus ν 1 * z) • op (boxBelow C Q w lamPlus ν 1) • p = _
    rw [hfix, MulOpposite.op_mul, mul_smul, hfix]
  rw [← hF, unitTensor_eq_zero ((frontClass_eq_zero_iff' hmod z).1 hz), map_zero]

omit [Fintype I] in
/-- **A map out of the cup at the first place, from the value at its generator.** -/
theorem exists_frontClassLift (hmod : HasCapModules C Q D w lamPlus 0 ν) {p : P}
    (hfix : op (boxBelow C Q w lamPlus ν 1) • p = p)
    (hkill : ∀ b ∈ boxRightKilled C Q D w (lamPlus (0 : Fin (l + 1)).castSucc)
      (lamPlus (0 : Fin (l + 1)).succ), op (boxBelow C Q w lamPlus ν (unop b)) • p = 0) :
    ∃ f : (cupBimodule C Q D w lamPlus (0 : Fin (l + 1)) ν).carrier →ₗ[(TensorProductAlgebra Q
        lamPlus (ν + capContent C w lamPlus 0))ᵐᵒᵖ] P,
      ∀ z, f (frontClass C Q D w lamPlus ν z) = op z • p := by
  choose σ hσ using frontClass_surjective (C := C) (D := D) (w := w) (lamPlus := lamPlus)
    (Multiset.toFinsupp_toMultiset ν) (Multiset.toFinsupp_toMultiset _)
    (Fact.out : IsParameterPolynomials C Q) hmod
  have key : ∀ {z m}, frontClass C Q D w lamPlus ν z = m → op (σ m) • p = op z • p :=
    fun {z m} e => sub_eq_zero.1 <| by
      rw [← sub_smul, ← MulOpposite.op_sub]
      exact op_smul_eq_zero_of_frontClass_eq_zero hmod hfix hkill
        (by rw [map_sub, hσ, e, sub_self])
  refine ⟨{ toFun := fun m => op (σ m) • p
            map_add' := fun m m' => ?_
            map_smul' := fun c m => ?_ }, fun z => key rfl⟩
  · refine (key (z := σ m + σ m')
      ((map_add _ _ _).trans (congrArg₂ (· + ·) (hσ m) (hσ m')))).trans ?_
    rw [MulOpposite.op_add, add_smul]
  · refine (key (z := σ m * c.unop) ((belowAction_frontClass c.unop (σ m)).symm.trans
      (congrArg (belowAction C Q D w lamPlus ν c.unop) (hσ m)))).trans ?_
    rw [MulOpposite.op_mul, MulOpposite.op_unop, mul_smul, RingHom.id_apply]

end Lift

variable {lamPlus : Fin (l + 2) → I → ℕ} {ν : Multiset I}

variable (C Q D w lamPlus ν) in
/-- The classes in front, in the bimodule of the cap. -/
def capFrontClass : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0) →+
    (capBimodule C Q D w lamPlus (0 : Fin (l + 1)) ν).carrier :=
  AddMonoidHom.mk' (fun z => ⟨frontClass C Q D w lamPlus ν z, by
      show (Algebra.TensorProduct.comm k (TensorProductAlgebra Q lamPlus
          (ν + capContent C w lamPlus 0))
        (TensorProductAlgebra Q (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν)).toAlgHom 1 •
          (frontClass C Q D w lamPlus ν z : (coevaluationBimodule C Q D w lamPlus 0 ν).carrier) = _
      rw [map_one, one_smul]⟩)
    fun _ _ => Subtype.ext (map_add _ _ _)

omit [Fintype I] in
/-- The algebra below a cap acts on the classes in front through the reflection. -/
theorem smul_capFrontClass
    (a z : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0)) :
    a • capFrontClass C Q D w lamPlus ν z =
      capFrontClass C Q D w lamPlus ν (z * TensorProductAlgebra.flip Q lamPlus a) := by
  refine Subtype.ext ?_
  refine Eq.trans ?_ (belowAction_frontClass (TensorProductAlgebra.flip Q lamPlus a) z)
  exact congrArg (fun t => ((1 : TensorProductAlgebra Q (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν)
      ⊗ₜ[k] t) • (frontClass C Q D w lamPlus ν z))
    (TensorProductAlgebra.flip_flip Q lamPlus a).symm

omit [Fintype I] in
/-- The algebra above a cap acts on the classes in front through the rest, reflected. -/
theorem op_smul_capFrontClass (a : StendhalAlgebra Q (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν)
    (z : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0)) :
    op (TensorProductAlgebra.mk Q (lamPlus ∘ gapSkip (0 : Fin (l + 1))) a) •
        capFrontClass C Q D w lamPlus ν z =
      capFrontClass C Q D w lamPlus ν
        (TensorProductAlgebra.flip Q lamPlus (restBelowHom C Q w lamPlus ν a) * z) := by
  refine Subtype.ext ?_
  show _ = frontClass C Q D w lamPlus ν
    (TensorProductAlgebra.flip Q lamPlus (restBelowHom C Q w lamPlus ν a) * z)
  rw [flip_restReadHom, ← smul_frontClass, ← TensorProductAlgebra.flip_mk]
  rfl

omit [Fintype I] in
variable (C Q D w lamPlus ν) in
/-- The class in front is homogeneous. -/
theorem frontClass_one_mem :
    frontClass C Q D w lamPlus ν 1 ∈ (cupBimodule C Q D w lamPlus (0 : Fin (l + 1)) ν).deg
      (-(D * boxShift C w (lamPlus 0) : ℤ)) :=
  frontClass_one_mem_deg (C := C) (Q := Q) (D := D) (w₀ := w) (ν := ν) lamPlus
    (w := (1 : Equiv.Perm (Fin (l + 2)))) rfl

omit [Fintype I] in
/-- The classes in front are the generator above diagrams of the cap. -/
theorem exists_smul_capFrontClass_one (hmod : HasCapModules C Q D w lamPlus 0 ν)
    (x : (capBimodule C Q D w lamPlus (0 : Fin (l + 1)) ν).carrier) :
    ∃ a : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0),
      a • capFrontClass C Q D w lamPlus ν 1 = x := by
  obtain ⟨z, hz⟩ := frontClass_surjective (C := C) (D := D) (w := w) (lamPlus := lamPlus)
    (Multiset.toFinsupp_toMultiset ν) (Multiset.toFinsupp_toMultiset _)
    (Fact.out : IsParameterPolynomials C Q) hmod x.1
  refine ⟨TensorProductAlgebra.flip Q lamPlus z, (smul_capFrontClass _ _).trans ?_⟩
  rw [one_mul, TensorProductAlgebra.flip_flip]
  exact Subtype.ext hz

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- Relabelling back and forth. -/
theorem relabelEquiv_relabelEquiv_symm {n : ℕ} {a b : Fin n → I → ℕ} (e : a = b) {μ : Multiset I}
    (t : TensorProductAlgebra Q b μ) :
    relabelEquiv Q e rfl (relabelEquiv Q e.symm (rfl : μ = μ) t) = t := by
  subst e
  rfl

omit [Fintype I] in
/-- **A map out of the product of a cap and a cup at the first place, from the value at the tensor
of their generators.** The cup is read through any identification with a bimodule over the algebra
above the cap. -/
theorem exists_capCupHom {L₀ L₂ : Fin (l + 2) → I → ℕ} {μ : Multiset I}
    (hmod₀ : HasCapModules C Q D w L₀ 0 μ) (hmod₂ : HasCapModules C Q D w L₂ 0 μ)
    (e : L₂ ∘ gapSkip (0 : Fin (l + 1)) = L₀ ∘ gapSkip (0 : Fin (l + 1)))
    {H : GradedBimodule (grading C Q D (L₀ ∘ gapSkip (0 : Fin (l + 1))) μ)
      (grading C Q D L₂ (μ + capContent C w L₂ 0)) ℤ}
    (φ : H.carrier ≃+ (cupBimodule C Q D w L₂ (0 : Fin (l + 1)) μ).carrier)
    (hφl : ∀ (t : TensorProductAlgebra Q (L₀ ∘ gapSkip (0 : Fin (l + 1))) μ) x,
      φ (t • x) = relabelEquiv Q e.symm rfl t • φ x)
    (hφr : ∀ (c : TensorProductAlgebra Q L₂ (μ + capContent C w L₂ 0)) x,
      φ (op c • x) = op c • φ x)
    (hφdeg : ∀ (z : ℤ) x,
      x ∈ H.deg z ↔ φ x ∈ (cupBimodule C Q D w L₂ (0 : Fin (l + 1)) μ).deg z)
    {P : GradedBimodule (grading C Q D L₀ (μ + capContent C w L₀ 0))
      (grading C Q D L₂ (μ + capContent C w L₂ 0)) ℤ} {p : P.carrier}
    (hp : p ∈ P.deg (-(D * boxShift C w (L₀ 0) : ℤ) + -(D * boxShift C w (L₂ 0) : ℤ)))
    (hfix₀ : boxBelow C Q w L₀ μ 1 • p = p)
    (hkill₀ : ∀ b ∈ boxRightKilled C Q D w (L₀ (0 : Fin (l + 1)).castSucc)
      (L₀ (0 : Fin (l + 1)).succ),
      TensorProductAlgebra.flip Q L₀ (boxBelow C Q w L₀ μ (unop b)) • p = 0)
    (hfix₂ : op (boxBelow C Q w L₂ μ 1) • p = p)
    (hkill₂ : ∀ b ∈ boxRightKilled C Q D w (L₂ (0 : Fin (l + 1)).castSucc)
      (L₂ (0 : Fin (l + 1)).succ), op (boxBelow C Q w L₂ μ (unop b)) • p = 0)
    (hbal : ∀ b b₂,
      topValue Q L₀ (Multiset.toFinsupp_toMultiset μ) (Fact.out : IsParameterPolynomials C Q) b =
          relabelEquiv Q e rfl (topValue Q L₂ (Multiset.toFinsupp_toMultiset μ)
            (Fact.out : IsParameterPolynomials C Q) b₂) →
        restBelow C Q w L₀ (Multiset.toFinsupp_toMultiset μ) (Multiset.toFinsupp_toMultiset _)
            (Fact.out : IsParameterPolynomials C Q) b • p =
          op (restBelow C Q w L₂ (Multiset.toFinsupp_toMultiset μ)
            (Multiset.toFinsupp_toMultiset _) (Fact.out : IsParameterPolynomials C Q) b₂) • p) :
    ∃ f : prodBimodule (capBimodule C Q D w L₀ (0 : Fin (l + 1)) μ) H ⟶ P,
      ∀ (a : TensorProductAlgebra Q L₀ (μ + capContent C w L₀ 0))
        (c : TensorProductAlgebra Q L₂ (μ + capContent C w L₂ 0)),
        f.1 (prodTmul (capBimodule C Q D w L₀ (0 : Fin (l + 1)) μ) H
            (a • capFrontClass C Q D w L₀ μ 1)
            (op c • φ.symm (frontClass C Q D w L₂ μ 1))) = a • op c • p := by
  have hg : capFrontClass C Q D w L₀ μ 1 ∈ (capBimodule C Q D w L₀ (0 : Fin (l + 1)) μ).deg
      (-(D * boxShift C w (L₀ 0) : ℤ)) := frontClass_one_mem C Q D w L₀ μ
  have hfront : ∀ c : TensorProductAlgebra Q L₂ (μ + capContent C w L₂ 0),
      φ (op c • φ.symm (frontClass C Q D w L₂ μ 1)) = frontClass C Q D w L₂ μ c := fun c => by
    refine (hφr _ _).trans ((congrArg (op c • ·) (φ.apply_symm_apply _)).trans ?_)
    exact (belowAction_frontClass c 1).trans (congrArg _ (one_mul c))
  refine (exists_prodBimoduleHom_of_generators (H := H) (P := P) hg
    (exists_smul_capFrontClass_one hmod₀)
    ((hφdeg _ (φ.symm (frontClass C Q D w L₂ μ 1))).2
      ((congrArg (· ∈ _) (φ.apply_symm_apply _)).mpr (frontClass_one_mem C Q D w L₂ μ)))
    (fun y => by
      obtain ⟨z, hz⟩ := frontClass_surjective (C := C) (D := D) (w := w) (lamPlus := L₂)
        (Multiset.toFinsupp_toMultiset μ) (Multiset.toFinsupp_toMultiset _)
        (Fact.out : IsParameterPolynomials C Q) hmod₂ (φ y)
      exact ⟨z, φ.injective ((hfront z).trans hz)⟩)
    hp ?_ ?_ ?_).imp fun _ hf => hf.2
  · intro a ha
    have hz : frontClass C Q D w L₀ μ (TensorProductAlgebra.flip Q L₀ a) = 0 :=
      (congrArg _ (one_mul _)).symm.trans
        (congrArg Subtype.val ((smul_capFrontClass a 1).symm.trans ha))
    let : Module (TensorProductAlgebra Q L₀ (μ + capContent C w L₀ 0))ᵐᵒᵖ P.carrier :=
      Module.compHom P.carrier (flipRingEquiv Q L₀).symm.toRingHom
    have h0 := op_smul_eq_zero_of_frontClass_eq_zero (P := P.carrier) hmod₀ (p := p)
      ((congrArg (· • p) ((flip_boxBelow 1).trans (congrArg _ (by
        rw [TensorProductAlgebra.flip_apply, map_one, unop_one])))).trans hfix₀)
      hkill₀ hz
    exact (congrArg (· • p) (TensorProductAlgebra.flip_flip Q L₀ a)).symm.trans h0
  · intro c hc
    exact op_smul_eq_zero_of_frontClass_eq_zero hmod₂ hfix₂ hkill₂
      ((hfront c).symm.trans ((congrArg φ hc).trans (map_zero φ)))
  · intro t
    obtain ⟨a₀, ha₀⟩ := TensorProductAlgebra.mk_surjective Q _ t
    obtain ⟨a₂, ha₂⟩ := TensorProductAlgebra.mk_surjective Q _ (relabelEquiv Q e.symm rfl t)
    obtain ⟨b, hb, hb'⟩ := exists_restReadHom_eq (C := C) (w := w)
      (Multiset.toFinsupp_toMultiset μ) (Multiset.toFinsupp_toMultiset (capContent C w L₀ 0))
      (Fact.out : IsParameterPolynomials C Q) a₀
    obtain ⟨b₂, hb₂, hb₂'⟩ := exists_restReadHom_eq (C := C) (w := w)
      (Multiset.toFinsupp_toMultiset μ) (Multiset.toFinsupp_toMultiset (capContent C w L₂ 0))
      (Fact.out : IsParameterPolynomials C Q) a₂
    refine ⟨restBelowHom C Q w L₀ μ a₀, restBelowHom C Q w L₂ μ a₂, ?_, ?_, ?_⟩
    · rw [← ha₀]
      refine (op_smul_capFrontClass a₀ 1).trans (Eq.trans ?_ (smul_capFrontClass _ 1).symm)
      rw [one_mul, mul_one]
    · refine φ.injective ?_
      rw [hfront, hφl, ← ha₂]
      refine (congrArg (TensorProductAlgebra.mk Q _ a₂ • ·) (φ.apply_symm_apply _)).trans ?_
      exact (smul_frontClass a₂ 1).trans (congrArg _ (mul_one _))
    · rw [hb, hb₂]
      exact hbal b b₂ (by rw [hb', hb₂', ha₂, ha₀, relabelEquiv_relabelEquiv_symm])

end FloerLinks.Webster.CupFirst

end
