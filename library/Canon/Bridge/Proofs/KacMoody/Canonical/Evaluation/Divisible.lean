/-
Bubbles of positive degree at modules without endomorphisms of nonzero degree.
-/
import Canon.Bridge.Proofs.KacMoody.Canonical.Evaluation.DownFaithful
import Canon.Lemmas.KacMoody.Canonical.Span.Basic

/-!
# Bubbles at modules without endomorphisms of nonzero degree

The left ideal of an idempotent of degree zero is a graded module of the weight of its content.
At a graded module without endomorphisms of a degree other than zero all 2-morphisms divisible by
endomorphisms of positive degree of the identity act by zero.

* `Canon.Stendhal.Components.idealModule`: the left ideal as a module over all contents.
* `Canon.Stendhal.Components.isWeightGraded_idealModule`: it is graded.
* `Canon.Stendhal.Components.evalHom_eq_zero_of_mem_divisible`: the vanishing.
-/

noncomputable section

open CategoryTheory PresentedBicategory
open scoped ModuleCat.Algebra

namespace Canon.Stendhal.Components

open TensorProductAlgebra (degreePiece)
open KacMoody (act Letter Gen leftReg leftDom leftCod leftDeg coreRel extendedRel)
open KacMoody.ActionBridge (model Kills evalHom)

universe u v w

open scoped Classical

variable {I : Type u} {C : QuantumGroup.CartanDatum I} {k : Type v} [Field k] {ℓ : ℕ}
  {P : KLRParameters C.toOther k} {lam : Fin ℓ → I → ℕ} {X : Type w} [AddCommGroup X]
  {α : I → X} {h : I → X →+ ℤ} {Λ : X} {ν : I →₀ ℕ}

/-- The left ideal of an element of the component of a content, as a module over all contents. -/
def idealModule (ε : TensorProductAlgebra P lam ν) : ModuleCat.{max u v} (Components P lam) :=
  (ModuleCat.restrictScalars (Pi.evalRingHom (fun μ => TensorProductAlgebra P lam μ) ν)).obj
    (ModuleCat.of _ (Submodule.span (TensorProductAlgebra P lam ν) {ε}))

/-- The inclusion of the left ideal in the component. -/
def idealIncl (ε : TensorProductAlgebra P lam ν) :
    idealModule ε →+ TensorProductAlgebra P lam ν where
  toFun m := (show Submodule.span (TensorProductAlgebra P lam ν) {ε} from m).1
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The inclusion reads the component. -/
theorem idealIncl_smul (ε : TensorProductAlgebra P lam ν) (b : Components P lam)
    (m : idealModule ε) : idealIncl ε (b • m) = b ν * idealIncl ε m :=
  rfl

/-- The inclusion respects scalars. -/
theorem idealIncl_smul_scalar (ε : TensorProductAlgebra P lam ν) (r : k) (m : idealModule ε) :
    idealIncl ε (r • m) = r • idealIncl ε m := by
  rw [← algebraMap_smul (Components P lam) r m, idealIncl_smul, Pi.algebraMap_apply,
    Algebra.algebraMap_eq_smul_one, smul_one_mul]

/-- The idempotent as an element of its left ideal. -/
def idealGen (ε : TensorProductAlgebra P lam ν) : idealModule ε :=
  (⟨ε, Submodule.mem_span_singleton_self ε⟩ :
    Submodule.span (TensorProductAlgebra P lam ν) {ε})

variable (ε : TensorProductAlgebra P lam ν)

/-- The pieces of the left ideal. -/
def idealPiece (n : ℤ) : Submodule k (idealModule ε) :=
  (degreePiece P lam ν n).comap
    ({ toFun := idealIncl ε
       map_add' := map_add (idealIncl ε)
       map_smul' := idealIncl_smul_scalar ε } :
      idealModule ε →ₗ[k] TensorProductAlgebra P lam ν)

/-- The inclusion is injective. -/
theorem idealIncl_injective : Function.Injective (idealIncl ε) :=
  Subtype.val_injective

variable {ε}

/-- The left ideal of an idempotent consists of the elements that it fixes. -/
theorem idealIncl_mul_self (hε : IsIdempotentElem ε) (m : idealModule ε) :
    idealIncl ε m * ε = idealIncl ε m := by
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1
    (show Submodule.span (TensorProductAlgebra P lam ν) {ε} from m).2
  show idealIncl ε m * ε = idealIncl ε m
  rw [show idealIncl ε m = a * ε from ha.symm, mul_assoc, hε.eq]

/-- The left ideal lies at the weight of its content. -/
theorem inWeight_idealModule {x : X} (hx : generalWeight α Λ (contentBlock ν) = x) :
    InWeight P lam α Λ (idealModule ε) x :=
  Or.inr ⟨contentBlock ν, hx, fun m => idealIncl_injective ε (by
    rw [idealIncl_smul]
    show (if contentBlock ν = contentBlock ν then (1 : TensorProductAlgebra P lam ν) else 0) * _ = _
    rw [if_pos rfl, one_mul])⟩

/-- The left ideal of an idempotent of degree zero is a graded module of its weight. -/
theorem isWeightGraded_idealModule (hε : IsIdempotentElem ε) (hd : ε ∈ degreePiece P lam ν 0)
    {x : X} (hx : generalWeight α Λ (contentBlock ν) = x) :
    IsWeightGraded P lam α Λ x (idealModule ε) (idealPiece ε) where
  inWeight := inWeight_idealModule hx
  finite := by
    have : Module.Finite k (TensorProductAlgebra P lam ν) :=
      TensorProductAlgebra.instModuleFinite ..
    exact Module.Finite.of_injective
      ({ toFun := idealIncl ε
         map_add' := map_add (idealIncl ε)
         map_smul' := idealIncl_smul_scalar ε } :
        idealModule ε →ₗ[k] TensorProductAlgebra P lam ν) (idealIncl_injective ε)
  iSup_eq_top := by
    refine eq_top_iff.2 fun m _ => ?_
    have key : ∀ z : TensorProductAlgebra P lam ν, ∀ m : idealModule ε, idealIncl ε m = z * ε →
        m ∈ iSup (idealPiece ε) := by
      intro z
      refine Submodule.iSup_induction _ (motive := fun z => ∀ m : idealModule ε,
          idealIncl ε m = z * ε → m ∈ iSup (idealPiece ε))
        ((Stendhal.isInternal_quotient_degreePiece P lam ν).submodule_iSup_eq_top.symm ▸
          Submodule.mem_top : z ∈ _) (fun n z hz m hm => ?_) (fun m hm => ?_)
        fun z z' ih ih' m hm => ?_
      · refine Submodule.mem_iSup_of_mem n ?_
        show idealIncl ε m ∈ degreePiece P lam ν n
        rw [hm]
        simpa using SetLike.GradedMul.mul_mem hz hd
      · rw [idealIncl_injective ε (show idealIncl ε m = idealIncl ε 0 by simp [hm])]
        exact zero_mem _
      · obtain ⟨m', hm'⟩ : ∃ m', idealIncl ε m' = z * ε :=
          ⟨(⟨z * ε, Submodule.mem_span_singleton.2 ⟨z, rfl⟩⟩ :
            Submodule.span (TensorProductAlgebra P lam ν) {ε}), rfl⟩
        rw [← sub_add_cancel m m']
        exact add_mem (ih' _ (by rw [map_sub, hm, hm', add_mul, add_sub_cancel_left]))
          (ih _ hm')
    exact key _ m (idealIncl_mul_self hε m).symm
  indep := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).2 fun s v hv h0 i hi =>
    idealIncl_injective ε (((iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).1
      (Stendhal.isInternal_quotient_degreePiece P lam ν).submodule_iSupIndep s
      (fun j => idealIncl ε (v j)) hv (by rw [← map_sum, h0, map_zero]) i hi).trans
        (map_zero _).symm)
  smul_mem {a p b m} hb hm := by
    show idealIncl ε (b • m) ∈ degreePiece P lam ν (a + p)
    rw [idealIncl_smul]
    exact SetLike.GradedMul.mul_mem (mem_degree.1 hb ν) hm

variable {hw : IsHighestWeight C lam α h Λ} {c : X → I → kˣ}
  (hkill : Kills (gradedLift (P := P) hw) P.Q c)

open CategoryTheory.Bicategory in
open Canon.TwoKacMoody.Tower.Grading (IsHomogeneous) in
include hkill in
/-- **Bubbles of positive degree die.** At a graded module without endomorphisms of a degree
other than zero the 2-morphisms divisible by endomorphisms of positive degree of the identity
have value zero. -/
theorem evalHom_eq_zero_of_mem_divisible [Fact (KacMoody.IsBubbleCompatible α h P.Q c)]
    (hQ0 : ∀ i, P.Q i i = 0)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (P.Q i j) (-(2 * C.pairing i j)))
    {p q : KacMoody.U k α h P.Q c} (M : (gradedLift (P := P) hw).Modules p.as)
    (hend : ∀ n : ℤ, n ≠ 0 → ∀ φ : M.module ⟶ M.module,
      IsHomogeneous M.grade M.grade n φ → φ = 0)
    (f g : p ⟶ q) {n : ℤ} {z : f ⟶ g}
    (hz : letI := KacMoody.U.grading k α h P.Q c C hw.coroot_root hQ0 hQ
      z ∈ Grading.divisible f g 1 n) :
    evalHom hkill M f.1 g.1 z = 0 := by
  let _ := KacMoody.U.grading k α h P.Q c C hw.coroot_root hQ0 hQ
  induction hz using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨m, π, η, hm, hπ, -, rfl⟩ := hz
    have h0 : evalHom hkill M [] [] π = 0 :=
      hend m (by omega) _ (KacMoody.ActionBridge.isHomogeneous_evalHom hkill M hπ)
    refine (congrArg (evalHom hkill M f.1 g.1) (idEndAct_eq_whisker π η rfl)).trans ?_
    refine (KacMoody.ActionBridge.evalHom_comp hkill _ _ _).trans ?_
    obtain ⟨mπ, hmπ, rfl⟩ := exists_cell π
    have key := KacMoody.ActionBridge.eval_whisk_heq (A := action P lam) M.module f.1 []
      (x := []) (y := []) (x' := f.1) (y' := f.1) (by simp) (by simp) (a := p.as)
      (KacMoody.ActionBridge.subst_mem (h := h) (c := c) hmπ)
    have hz0 : (model (action P lam) h).eval M.module [] []
        (subst (KacMoody.imgUA k α h c) mπ) = 0 := h0
    have hzero : evalHom hkill M f.1 f.1
        (Hom₂.whisker f.1 [] (wordAct_nil p.as) (x' := f.1) (y' := f.1)
          (by rw [show (𝟙 p : p ⟶ p).1 = [] from rfl]; simp)
          (by rw [show (𝟙 p : p ⟶ p).1 = [] from rfl]; simp) (Hom₂.mk _ mπ hmπ)) = 0 := by
      show (model (action P lam) h).eval M.module f.1 f.1
        (subst (KacMoody.imgUA k α h c) (whisk k f.1 [] mπ)) = 0
      rw [subst_whisk, (conj_eqToHom_iff_heq _ _ rfl rfl).2 key]
      simp only [eqToHom_refl, Category.id_comp]
      rw [show (model (action P lam) h).eval (wordObj (model (action P lam) h).map [] M.module)
          [] [] (subst (KacMoody.imgUA k α h c) mπ) = 0 from hz0,
        FunctorModel.wordMap_zero]
      exact Limits.zero_comp
    exact (congrArg (· ≫ _) hzero).trans Limits.zero_comp
  | zero => exact map_zero _
  | add z z' _ _ ih ih' =>
    refine (map_add _ _ _).trans ?_
    rw [ih, ih', add_zero]
  | neg z _ ih =>
    refine (map_neg _ _).trans ?_
    rw [ih, neg_zero]

end Canon.Stendhal.Components

end
