import Canon.Lemmas.AffineGroup.TorusTorsor.Lines
import Canon.Lemmas.CategoryTheory.Monoidal.LatticeFunctor.Operations
import Mathlib.Algebra.DirectSum.Algebra

/-!
# The torsor of a family of lines

A commutative multiplicative family of modules indexed by a group is the family of parts of a
strongly graded algebra over its part of degree zero: the direct sum of the family. With
`GradedAlgebra.lineFamily` this is the equivalence between torsors under a split torus and
braided functors from its characters to lines.

* `CategoryTheory.MulFamily.gCommRing`, `gAlgebra`: the graded ring of a commutative family.
* `CategoryTheory.MulFamily.exists_stronglyGraded`: the torsor, with its identification of parts.
-/

open TensorProduct DirectSum CategoryTheory MonoidalCategory

universe u w

namespace CategoryTheory.MulFamily

variable {Λ : Type w} {R : Type u} [AddCommGroup Λ] [CommRing R]
  (F : MulFamily Λ (ModuleCat.{u} R))

/-- An equation between sections of equal degrees. -/
theorem mk_eq_mk_of_eqToHom {i j : Λ} (h : i = j) (x : F.obj i) (y : F.obj j)
    (hxy : (eqToHom (congrArg F.obj h)).hom x = y) :
    GradedMonoid.mk (A := fun l => (F.obj l : Type u)) i x = GradedMonoid.mk j y := by
  subst h; subst hxy; rfl

/-- The multiplication of two sections. -/
noncomputable def sectionMul {i j : Λ} (x : F.obj i) (y : F.obj j) : F.obj (i + j) :=
  (F.mulIso i j).hom (x ⊗ₜ[R] y)

variable {F}

/-- The graded commutative ring of a commutative family. -/
@[implicit_reducible]
noncomputable def gCommRing (hF : F.IsComm) : DirectSum.GCommRing fun l => (F.obj l : Type u) :=
  letI : GradedMonoid.GOne fun l => (F.obj l : Type u) := ⟨F.unitIso.hom.hom (1 : R)⟩
  letI : GradedMonoid.GMul fun l => (F.obj l : Type u) := ⟨fun x y => F.sectionMul x y⟩
  {
  one := F.unitIso.hom.hom (1 : R)
  mul x y := F.sectionMul x y
  mul_zero a := by simp [sectionMul]
  zero_mul b := by simp [sectionMul]
  mul_add a b c := by simp [sectionMul, tmul_add]
  add_mul a b c := by simp [sectionMul, add_tmul]
  one_mul := fun ⟨i, x⟩ => mk_eq_mk_of_eqToHom F (zero_add i) _ _ (by
    exact (LinearMap.congr_fun (ModuleCat.hom_ext_iff.1 (F.left_unit i))
      ((1 : R) ⊗ₜ[R] x)).symm.trans (one_smul R x))
  mul_one := fun ⟨i, x⟩ => mk_eq_mk_of_eqToHom F (add_zero i) _ _ (by
    exact (LinearMap.congr_fun (ModuleCat.hom_ext_iff.1 (F.right_unit i))
      (x ⊗ₜ[R] (1 : R))).symm.trans (one_smul R x))
  mul_assoc := fun ⟨a, x⟩ ⟨b, y⟩ ⟨c, z⟩ => mk_eq_mk_of_eqToHom F (add_assoc a b c) _ _ (by
    exact LinearMap.congr_fun (ModuleCat.hom_ext_iff.1 (F.assoc a b c)) ((x ⊗ₜ[R] y) ⊗ₜ[R] z))
  mul_comm := fun ⟨a, x⟩ ⟨b, y⟩ => (mk_eq_mk_of_eqToHom F (add_comm b a) _ _ (by
    exact LinearMap.congr_fun (ModuleCat.hom_ext_iff.1 (hF a b)) (x ⊗ₜ[R] y))).symm
  natCast n := F.unitIso.hom.hom (n : R)
  natCast_zero := by simp
  natCast_succ n := by simp
  intCast n := F.unitIso.hom.hom (n : R)
  intCast_ofNat n := by simp
  intCast_negSucc_ofNat n := by simp [Int.negSucc_eq] }

/-- The base ring maps into the part of degree zero. -/
@[implicit_reducible]
noncomputable def gAlgebra (hF : F.IsComm) :
    letI := gCommRing hF
    DirectSum.GAlgebra R fun l => (F.obj l : Type u) :=
  letI := gCommRing hF
  { toFun := F.unitIso.hom.hom.toAddMonoidHom.comp (AddMonoidHom.id R)
    map_one := rfl
    map_mul := fun r s => (mk_eq_mk_of_eqToHom F (zero_add 0) _ _ (by
      refine (LinearMap.congr_fun (ModuleCat.hom_ext_iff.1 (F.left_unit 0))
        ((r : R) ⊗ₜ[R] (F.unitIso.hom.hom s : F.obj 0))).symm.trans ?_
      exact ((F.unitIso.hom.hom.map_smul r s).symm.trans rfl))).symm
    commutes := fun r x => mul_comm _ _
    smul_def := fun r => fun ⟨i, x⟩ => (mk_eq_mk_of_eqToHom F (zero_add i) _ _
      (LinearMap.congr_fun (ModuleCat.hom_ext_iff.1 (F.left_unit i))
        ((r : R) ⊗ₜ[R] x)).symm).symm }

/-- A commutative family of modules over a group consists of the parts of a strongly graded
algebra over its part of degree zero, with multiplication given by the family. -/
theorem exists_stronglyGraded [DecidableEq Λ] (hF : F.IsComm) :
    ∃ (A : Type (max w u)) (_ : CommRing A) (_ : Algebra R A) (𝒜 : Λ → Submodule R A)
      (_ : GradedAlgebra 𝒜), GradedAlgebra.IsStronglyGraded 𝒜 ∧ 𝒜 0 ≤ 1 ∧
        Function.Injective (algebraMap R A) ∧
        ∃ e : ∀ l, F.obj l ≃ₗ[R] 𝒜 l, ∀ (i j : Λ) (x : F.obj i) (y : F.obj j),
          (e (i + j) (F.sectionMul x y) : A) = e i x * e j y := by
  let _ := gCommRing hF
  let _ := gAlgebra hF
  let M : Λ → Type u := fun l => F.obj l
  let A := ⨁ l, M l
  let 𝒜 : Λ → Submodule R A := fun l => LinearMap.range (lof R Λ M l)
  have hmul : ∀ {i j : Λ} (x : M i) (y : M j),
      lof R Λ M i x * lof R Λ M j y = lof R Λ M (i + j) (F.sectionMul x y) := fun x y => by
    simp only [lof_eq_of]
    exact of_mul_of x y
  have : SetLike.GradedMonoid 𝒜 :=
    { one_mem := ⟨GradedMonoid.GOne.one, by rw [lof_eq_of]; rfl⟩
      mul_mem := by
        rintro i j _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
        exact ⟨F.sectionMul x y, (hmul x y).symm⟩ }
  let incl : ∀ l, M l →ₗ[R] 𝒜 l := fun l => (lof R Λ M l).rangeRestrict
  let dec : A →ₐ[R] ⨁ l, 𝒜 l :=
    DirectSum.toAlgebra R M (fun l => (lof R Λ (fun l => 𝒜 l) l).comp (incl l))
      (by
        rw [LinearMap.comp_apply, lof_eq_of]
        exact congrArg (DirectSum.of (fun l => 𝒜 l) 0) (Subtype.ext (lof_eq_of R Λ M _ _)))
      (fun {i j} x y => by
        simp only [LinearMap.comp_apply, lof_eq_of, of_mul_of]
        exact congrArg (DirectSum.of (fun l => 𝒜 l) (i + j)) (Subtype.ext (hmul x y).symm))
  have hdec : ∀ l (x : M l), dec (lof R Λ M l x) = DirectSum.of (fun l => 𝒜 l) l (incl l x) :=
    fun l x => by
      change DirectSum.toModule R Λ _ (fun l => (lof R Λ (fun l => 𝒜 l) l).comp (incl l))
        (lof R Λ M l x) = _
      rw [toModule_lof, LinearMap.comp_apply, lof_eq_of]
  let : GradedAlgebra 𝒜 := GradedAlgebra.ofAlgHom 𝒜 dec
    (DirectSum.algHom_ext R M fun l x => by
      rw [AlgHom.comp_apply, AlgHom.id_apply, ← lof_eq_of R, hdec, coeAlgHom_of]
      rfl)
    (fun l x => by
      obtain ⟨_, x, rfl⟩ := x
      exact hdec l x)
  let e : ∀ l, M l ≃ₗ[R] 𝒜 l := fun l => LinearEquiv.ofInjective (lof R Λ M l)
    (by intro x y h; simp only [lof_eq_of] at h; exact of_injective l h)
  refine ⟨A, inferInstance, inferInstance, 𝒜, this, ?_, ?_, ?_, e, fun i j x y => (hmul x y).symm⟩
  · intro l
    obtain ⟨t, ht⟩ := (F.mulTo l (-l) (add_neg_cancel l)).toLinearEquiv.surjective
      (F.unitIso.hom.hom (1 : R))
    have key : ∀ t : M l ⊗[R] M (-l),
        lof R Λ M 0 ((F.mulTo l (-l) (add_neg_cancel l)).hom.hom t) ∈ 𝒜 l * 𝒜 (-l) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul x y =>
        have : lof R Λ M 0 ((F.mulTo l (-l) (add_neg_cancel l)).hom.hom (x ⊗ₜ y)) =
            lof R Λ M l x * lof R Λ M (-l) y := by
          rw [hmul]
          simp only [lof_eq_of]
          exact of_eq_of_gradedMonoid_eq
            (mk_eq_mk_of_eqToHom F (add_neg_cancel l) _ _ rfl).symm
        rw [this]
        exact Submodule.mul_mem_mul ⟨x, rfl⟩ ⟨y, rfl⟩
      | add t u ht hu =>
        rw [map_add, map_add]
        exact add_mem ht hu
    have h := key t
    rw [show (F.mulTo l (-l) (add_neg_cancel l)).hom.hom t = F.unitIso.hom.hom (1 : R) from ht,
      lof_eq_of] at h
    exact h
  · rintro _ ⟨x, rfl⟩
    refine Submodule.mem_one.2 ⟨F.unitIso.toLinearEquiv.symm x, ?_⟩
    rw [lof_eq_of]
    exact congrArg (DirectSum.of M 0) (F.unitIso.toLinearEquiv.apply_symm_apply x)
  · intro r s h
    exact F.unitIso.toLinearEquiv.injective (of_injective (β := M) 0 h)

end CategoryTheory.MulFamily
