import Canon.KLR.StandardProjective
import Canon.Lemmas.GradedModule.Examples
import Canon.Lemmas.KLR.Examples
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for the standard projective modules

The elements of `P_i` are the elements `y` of `R(ν)` with `y 1_i = y`, and those of `ⱼP` the
elements with `1_j y = y`; the ring acts on `P_i` on the left and on `ⱼP` on the right,
compatibly with the degrees of `R(ν)`; `R(ν)` is the direct sum of the `P_i` and also of the
`ⱼP`; the elements common to `P_i` and `ⱼP` are those of `1_j R(ν) 1_i`, `P_i` is the direct
sum of these over `j` and `ⱼP` is the direct sum of these over `i`; both modules are finitely
generated projective; the idempotent `1_i` generates `P_i` and the idempotent `1_j` generates
`ⱼP`; the linear maps from `P_i` to a module `M` are given by the elements of `1_i M`, and
those from `ⱼP` to a right module `M` by the elements of `M 1_j`. For two strands of
different colours the idempotent of one sequence is not an element of the module of the other,
and it kills a generator of that module.
-/

namespace KLRAlgebra.StdProjectiveSanity

universe u v

open MulOpposite GradedModuleCatB

section General

variable {I : Type u} {k : Type v} [CommRing k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)] {ν : Multiset I}

/-- The elements of `P_i` are the elements `y` of `R(ν)` with `y 1_i = y`. -/
theorem exists_val_eq_iff (i : Seq ν) (y : KLRAlgebra Q ν) :
    (∃ x : stdProjective c Q i, x.1 = y) ↔ y * idem Q i = y :=
  ⟨by rintro ⟨x, rfl⟩; exact x.2, fun h => ⟨⟨y, h⟩, rfl⟩⟩

/-- The elements of `ⱼP` are the elements `y` of `R(ν)` with `1_j y = y`. -/
theorem exists_val_eq_iff_right (j : Seq ν) (y : KLRAlgebra Q ν) :
    (∃ x : stdProjectiveRight c Q j, x.1 = y) ↔ idem Q j * y = y :=
  ⟨by rintro ⟨x, rfl⟩; exact x.2, fun h => ⟨⟨y, h⟩, rfl⟩⟩

/-- The ring acts on `P_i` by multiplication on the left. -/
theorem smul_val (i : Seq ν) (a : KLRAlgebra Q ν) (x : stdProjective c Q i) :
    (a • x).1 = a * x.1 :=
  rfl

/-- The ring acts on `ⱼP` by multiplication on the right. -/
theorem op_smul_val (j : Seq ν) (a : KLRAlgebra Q ν) (x : stdProjectiveRight c Q j) :
    (op a • x).1 = x.1 * a :=
  rfl

/-- An element of `P_i` has degree `n` exactly when it has degree `n` in `R(ν)`. -/
theorem mem_deg_iff (i : Seq ν) (n : ℤ) (x : stdProjective c Q i) :
    x ∈ (stdProjective c Q i).deg n ↔ x.1 ∈ grading c Q ν n :=
  Iff.rfl

/-- An element of `ⱼP` has degree `n` exactly when it has degree `n` in `R(ν)`. -/
theorem mem_deg_iff_right (j : Seq ν) (n : ℤ) (x : stdProjectiveRight c Q j) :
    x ∈ (stdProjectiveRight c Q j).deg n ↔ x.1 ∈ grading c Q ν n :=
  Iff.rfl

/-- The right action on `ⱼP` adds the degrees: an element of degree `m` of `R(ν)` sends the
component of degree `n` into the component of degree `m + n`. -/
theorem op_smul_mem_deg (j : Seq ν) {m n : ℤ} {a : KLRAlgebra Q ν} (ha : a ∈ grading c Q ν m)
    {x : stdProjectiveRight c Q j} (hx : x ∈ (stdProjectiveRight c Q j).deg n) :
    op a • x ∈ (stdProjectiveRight c Q j).deg (m + n) :=
  (stdProjectiveRight c Q j).smul_mem (a := op a) (mem_opGrading.2 ha) hx

/-- The idempotent `1_i` is an element of degree `0` of `P_i`, and it generates `P_i`: every
element `x` is `x 1_i`. -/
theorem exists_val_eq_idem (i : Seq ν) :
    ∃ e : stdProjective c Q i, e.1 = idem Q i ∧ e ∈ (stdProjective c Q i).deg 0 ∧
      ∀ x : stdProjective c Q i, x = x.1 • e :=
  ⟨⟨idem Q i, idem_mul_idem Q i⟩, rfl, idem_mem_grading c Q ν i,
    fun x => Subtype.ext x.2.symm⟩

/-- The idempotent `1_j` is an element of degree `0` of `ⱼP`, and it generates `ⱼP`: every
element `x` is `1_j x`. -/
theorem exists_val_eq_idem_right (j : Seq ν) :
    ∃ e : stdProjectiveRight c Q j, e.1 = idem Q j ∧ e ∈ (stdProjectiveRight c Q j).deg 0 ∧
      ∀ x : stdProjectiveRight c Q j, x = op x.1 • e :=
  ⟨⟨idem Q j, idem_mul_idem Q j⟩, rfl, idem_mem_grading c Q ν j,
    fun x => Subtype.ext x.2.symm⟩

/-- The ring `R(ν)` is the direct sum of the modules `P_i`: every element is in exactly one
way a sum of elements of the `P_i`, one for each sequence `i`. -/
theorem existsUnique_sum_val_eq (y : KLRAlgebra Q ν) :
    ∃! z : ∀ i : Seq ν, stdProjective c Q i, ∑ i, (z i).1 = y := by
  classical
  refine ⟨fun i => ⟨y * idem Q i, by
    show y * idem Q i * idem Q i = y * idem Q i
    rw [mul_assoc, idem_mul_idem]⟩, ?_, fun z hz => funext fun j => Subtype.ext ?_⟩
  · show ∑ i, y * idem Q i = y
    rw [← Finset.mul_sum, sum_idem, mul_one]
  · show (z j).1 = y * idem Q j
    rw [← hz, Finset.sum_mul, Finset.sum_eq_single j
      (fun i _ hij => by rw [← (z i).2, mul_assoc, idem_mul_idem_of_ne Q hij, mul_zero])
      (fun h => absurd (Finset.mem_univ j) h)]
    exact (z j).2.symm

/-- The ring `R(ν)` is the direct sum of the modules `ⱼP`: every element is in exactly one
way a sum of elements of the `ⱼP`, one for each sequence `j`. -/
theorem existsUnique_sum_val_eq_right (y : KLRAlgebra Q ν) :
    ∃! z : ∀ j : Seq ν, stdProjectiveRight c Q j, ∑ j, (z j).1 = y := by
  classical
  refine ⟨fun j => ⟨idem Q j * y, by
    show idem Q j * (idem Q j * y) = idem Q j * y
    rw [← mul_assoc, idem_mul_idem]⟩, ?_, fun z hz => funext fun j => Subtype.ext ?_⟩
  · show ∑ j, idem Q j * y = y
    rw [← Finset.sum_mul, sum_idem, one_mul]
  · show (z j).1 = idem Q j * y
    rw [← hz, Finset.mul_sum, Finset.sum_eq_single j
      (fun i _ hij => by
        rw [← (z i).2, ← mul_assoc, idem_mul_idem_of_ne Q (Ne.symm hij), zero_mul])
      (fun h => absurd (Finset.mem_univ j) h)]
    exact (z j).2.symm

/-- The elements common to `P_i` and `ⱼP` are those of `ⱼR(ν)ᵢ = 1_j R(ν) 1_i`. -/
theorem exists_val_eq_and_iff (i j : Seq ν) (y : KLRAlgebra Q ν) :
    ((∃ x : stdProjective c Q i, x.1 = y) ∧ ∃ x : stdProjectiveRight c Q j, x.1 = y) ↔
      idem Q j * y * idem Q i = y := by
  rw [exists_val_eq_iff, exists_val_eq_iff_right]
  refine ⟨fun h => by rw [h.2, h.1], fun h => ⟨?_, ?_⟩⟩
  · rw [← h, mul_assoc, idem_mul_idem]
  · rw [← h, ← mul_assoc, ← mul_assoc, idem_mul_idem]

/-- The module `P_i` is the direct sum of the subgroups `ⱼR(ν)ᵢ`: every element of `P_i` is
in exactly one way a sum of elements of `P_i` with top sequence `j`, one for each `j`. -/
theorem existsUnique_top_sum_val_eq (i : Seq ν) (x : stdProjective c Q i) :
    ∃! z : Seq ν → stdProjective c Q i,
      (∀ j, idem Q j * (z j).1 = (z j).1) ∧ ∑ j, (z j).1 = x.1 := by
  classical
  refine ⟨fun j => ⟨idem Q j * x.1, by
    show idem Q j * x.1 * idem Q i = idem Q j * x.1
    rw [mul_assoc, x.2]⟩, ⟨fun j => ?_, ?_⟩, fun z hz => funext fun j => Subtype.ext ?_⟩
  · show idem Q j * (idem Q j * x.1) = idem Q j * x.1
    rw [← mul_assoc, idem_mul_idem]
  · show ∑ j, idem Q j * x.1 = x.1
    rw [← Finset.sum_mul, sum_idem, one_mul]
  · show (z j).1 = idem Q j * x.1
    rw [← hz.2, Finset.mul_sum, Finset.sum_eq_single j
      (fun l _ hl => by
        rw [← hz.1 l, ← mul_assoc, idem_mul_idem_of_ne Q (Ne.symm hl), zero_mul])
      (fun h => absurd (Finset.mem_univ j) h)]
    exact (hz.1 j).symm

/-- The right module `ⱼP` is the direct sum of the subgroups `ⱼR(ν)ᵢ`: every element of `ⱼP`
is in exactly one way a sum of elements of `ⱼP` with bottom sequence `i`, one for each `i`. -/
theorem existsUnique_bottom_sum_val_eq (j : Seq ν) (x : stdProjectiveRight c Q j) :
    ∃! z : Seq ν → stdProjectiveRight c Q j,
      (∀ i, (z i).1 * idem Q i = (z i).1) ∧ ∑ i, (z i).1 = x.1 := by
  classical
  refine ⟨fun i => ⟨x.1 * idem Q i, by
    show idem Q j * (x.1 * idem Q i) = x.1 * idem Q i
    rw [← mul_assoc, x.2]⟩, ⟨fun i => ?_, ?_⟩, fun z hz => funext fun i => Subtype.ext ?_⟩
  · show x.1 * idem Q i * idem Q i = x.1 * idem Q i
    rw [mul_assoc, idem_mul_idem]
  · show ∑ i, x.1 * idem Q i = x.1
    rw [← Finset.mul_sum, sum_idem, mul_one]
  · show (z i).1 = x.1 * idem Q i
    rw [← hz.2, Finset.sum_mul, Finset.sum_eq_single i
      (fun l _ hl => by rw [← hz.1 l, mul_assoc, idem_mul_idem_of_ne Q hl, mul_zero])
      (fun h => absurd (Finset.mem_univ i) h)]
    exact (hz.1 i).symm

/-- The module `P_i` is finitely generated and projective. -/
theorem isFGProjective_stdProjective (i : Seq ν) :
    isFGProjective (grading c Q ν) (stdProjective c Q i) := by
  let incl : stdProjective c Q i →ₗ[KLRAlgebra Q ν] KLRAlgebra Q ν :=
    { toFun := fun x => x.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let proj : KLRAlgebra Q ν →ₗ[KLRAlgebra Q ν] stdProjective c Q i :=
    { toFun := fun y => ⟨y * idem Q i, by
        show y * idem Q i * idem Q i = y * idem Q i
        rw [mul_assoc, idem_mul_idem]⟩
      map_add' := fun y y' => Subtype.ext (add_mul y y' (idem Q i))
      map_smul' := fun a y => Subtype.ext (mul_assoc a y (idem Q i)) }
  have h : ∀ x : stdProjective c Q i, proj (incl x) = x := fun x => Subtype.ext x.2
  exact ⟨Module.Finite.of_surjective proj fun x => ⟨incl x, h x⟩,
    Module.Projective.of_split incl proj (LinearMap.ext h)⟩

/-- The right module `ⱼP` is finitely generated and projective. -/
theorem isFGProjective_stdProjectiveRight (j : Seq ν) :
    isFGProjective (opGrading (grading c Q ν)) (stdProjectiveRight c Q j) := by
  let incl : stdProjectiveRight c Q j →ₗ[(KLRAlgebra Q ν)ᵐᵒᵖ] (KLRAlgebra Q ν)ᵐᵒᵖ :=
    { toFun := fun x => op x.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let proj : (KLRAlgebra Q ν)ᵐᵒᵖ →ₗ[(KLRAlgebra Q ν)ᵐᵒᵖ] stdProjectiveRight c Q j :=
    { toFun := fun b => ⟨idem Q j * unop b, by
        show idem Q j * (idem Q j * unop b) = idem Q j * unop b
        rw [← mul_assoc, idem_mul_idem]⟩
      map_add' := fun b b' => Subtype.ext (mul_add (idem Q j) (unop b) (unop b'))
      map_smul' := fun a b => Subtype.ext (mul_assoc (idem Q j) (unop b) (unop a)).symm }
  have h : ∀ x : stdProjectiveRight c Q j, proj (incl x) = x := fun x => Subtype.ext x.2
  exact ⟨Module.Finite.of_surjective proj fun x => ⟨incl x, h x⟩,
    Module.Projective.of_split incl proj (LinearMap.ext h)⟩

/-- The linear maps from `P_i` to a module `M` are given by the elements of `1_i M`: for `m`
with `1_i m = m` there is exactly one linear map sending `1_i` to `m`. -/
theorem existsUnique_linearMap (i : Seq ν) (M : Type*) [AddCommGroup M]
    [Module (KLRAlgebra Q ν) M] (m : M) (hm : idem Q i • m = m) :
    ∃! f : stdProjective c Q i →ₗ[KLRAlgebra Q ν] M,
      ∀ e : stdProjective c Q i, e.1 = idem Q i → f e = m := by
  refine ⟨{ toFun := fun x => x.1 • m
            map_add' := fun x y => add_smul x.1 y.1 m
            map_smul' := fun a x => mul_smul a x.1 m }, fun e he => ?_, fun g hg => ?_⟩
  · show e.1 • m = m
    rw [he, hm]
  · obtain ⟨e, he, -, hgen⟩ := exists_val_eq_idem c Q i
    refine LinearMap.ext fun x => ?_
    have h := congrArg g (hgen x)
    rw [map_smul, hg e he] at h
    exact h

/-- The linear maps from `ⱼP` to a right module `M` are given by the elements of `M 1_j`: for
`m` with `m 1_j = m` there is exactly one linear map sending `1_j` to `m`. -/
theorem existsUnique_linearMap_right (j : Seq ν) (M : Type*) [AddCommGroup M]
    [Module (KLRAlgebra Q ν)ᵐᵒᵖ M] (m : M) (hm : op (idem Q j) • m = m) :
    ∃! f : stdProjectiveRight c Q j →ₗ[(KLRAlgebra Q ν)ᵐᵒᵖ] M,
      ∀ e : stdProjectiveRight c Q j, e.1 = idem Q j → f e = m := by
  refine ⟨{ toFun := fun x => op x.1 • m
            map_add' := fun x y => add_smul (op x.1) (op y.1) m
            map_smul' := fun a x => mul_smul a (op x.1) m }, fun e he => ?_, fun g hg => ?_⟩
  · show op e.1 • m = m
    rw [he, hm]
  · obtain ⟨e, he, -, hgen⟩ := exists_val_eq_idem_right c Q j
    refine LinearMap.ext fun x => ?_
    have h := congrArg g (hgen x)
    rw [map_smul, hg e he] at h
    exact h

end General

section Examples

/-- On one strand the idempotent of the sequence is an element of degree `0` of its module
`P_i`. -/
theorem idem_mem_deg_zero_example (s : Seq ({0} : Multiset (Fin 2))) :
    ∃ x : stdProjective (graphForm (⊥ : SimpleGraph (Fin 2)))
        (graphDatum (k := ℚ) (⊥ : SimpleGraph (Fin 2))) s,
      x.1 = idem (graphDatum (k := ℚ) (⊥ : SimpleGraph (Fin 2))) s ∧
        x ∈ (stdProjective (graphForm (⊥ : SimpleGraph (Fin 2)))
          (graphDatum (k := ℚ) (⊥ : SimpleGraph (Fin 2))) s).deg 0 := by
  obtain ⟨e, he, he0, -⟩ := exists_val_eq_idem (graphForm (⊥ : SimpleGraph (Fin 2)))
    (graphDatum (k := ℚ) (⊥ : SimpleGraph (Fin 2))) s
  exact ⟨e, he, he0⟩

/-- On one strand the idempotent of the sequence is an element of degree `0` of its right
module `ⱼP`. -/
theorem idem_mem_deg_zero_right_example (s : Seq ({0} : Multiset (Fin 2))) :
    ∃ x : stdProjectiveRight (graphForm (⊥ : SimpleGraph (Fin 2)))
        (graphDatum (k := ℚ) (⊥ : SimpleGraph (Fin 2))) s,
      x.1 = idem (graphDatum (k := ℚ) (⊥ : SimpleGraph (Fin 2))) s ∧
        x ∈ (stdProjectiveRight (graphForm (⊥ : SimpleGraph (Fin 2)))
          (graphDatum (k := ℚ) (⊥ : SimpleGraph (Fin 2))) s).deg 0 :=
  ⟨⟨idem _ s, idem_mul_idem _ s⟩, rfl, idem_mem_grading _ _ _ s⟩

/-- For two strands of different colours, the idempotent of a sequence is not an element of
the module `P_i` of the other sequence. -/
theorem idem_notMem_example (i j : Seq (({0} : Multiset (Fin 2)) + {1})) (h : i ≠ j) :
    ¬ ∃ x : stdProjective (graphForm (⊥ : SimpleGraph (Fin 2)))
        (graphDatum (k := ℚ) (⊥ : SimpleGraph (Fin 2))) i,
      x.1 = idem (graphDatum (k := ℚ) (⊥ : SimpleGraph (Fin 2))) j := by
  rintro ⟨x, hx⟩
  have h1 : x.1 * idem (graphDatum (k := ℚ) (⊥ : SimpleGraph (Fin 2))) i = x.1 := x.2
  rw [hx, idem_mul_idem_of_ne _ (Ne.symm h)] at h1
  exact idem_ne_zero_of_nodup (graphDatum (k := ℚ) (⊥ : SimpleGraph (Fin 2)))
    (by decide : (({0} : Multiset (Fin 2)) + {1}).Nodup)
    (fun a b hab => by simp [graphDatum, hab]) j h1.symm

/-- For two strands of different colours, the idempotent of a sequence is not an element of
the right module `ⱼP` of the other sequence. -/
theorem idem_notMem_right_example (i j : Seq (({0} : Multiset (Fin 2)) + {1})) (h : i ≠ j) :
    ¬ ∃ x : stdProjectiveRight (graphForm (⊥ : SimpleGraph (Fin 2)))
        (graphDatum (k := ℚ) (⊥ : SimpleGraph (Fin 2))) i,
      x.1 = idem (graphDatum (k := ℚ) (⊥ : SimpleGraph (Fin 2))) j := by
  rintro ⟨x, hx⟩
  have h1 : idem (graphDatum (k := ℚ) (⊥ : SimpleGraph (Fin 2))) i * x.1 = x.1 := x.2
  rw [hx, idem_mul_idem_of_ne _ h] at h1
  exact idem_ne_zero_of_nodup (graphDatum (k := ℚ) (⊥ : SimpleGraph (Fin 2)))
    (by decide : (({0} : Multiset (Fin 2)) + {1}).Nodup)
    (fun a b hab => by simp [graphDatum, hab]) j h1.symm

/-- For two strands of different colours, the module `P_i` is generated by one element that
the idempotent of the other sequence kills, the idempotent `1_i`; no generator of the whole
ring is killed by an idempotent. -/
theorem exists_generator_example (i j : Seq (({0} : Multiset (Fin 2)) + {1})) (h : i ≠ j) :
    ∃ x : stdProjective (graphForm (⊥ : SimpleGraph (Fin 2)))
        (graphDatum (k := ℚ) (⊥ : SimpleGraph (Fin 2))) i,
      idem (graphDatum (k := ℚ) (⊥ : SimpleGraph (Fin 2))) j • x = 0 ∧
        ∀ y : stdProjective (graphForm (⊥ : SimpleGraph (Fin 2)))
            (graphDatum (k := ℚ) (⊥ : SimpleGraph (Fin 2))) i,
          ∃ a : KLRAlgebra (graphDatum (k := ℚ) (⊥ : SimpleGraph (Fin 2)))
              (({0} : Multiset (Fin 2)) + {1}), a • x = y :=
  ⟨⟨idem _ i, idem_mul_idem _ i⟩, Subtype.ext (idem_mul_idem_of_ne _ (Ne.symm h)),
    fun y => ⟨y.1, Subtype.ext y.2⟩⟩

/-- For two strands of different colours, the right module `ⱼP` is generated by one element
that the idempotent of the other sequence kills, the idempotent `1_j`. -/
theorem exists_generator_right_example (i j : Seq (({0} : Multiset (Fin 2)) + {1}))
    (h : i ≠ j) :
    ∃ x : stdProjectiveRight (graphForm (⊥ : SimpleGraph (Fin 2)))
        (graphDatum (k := ℚ) (⊥ : SimpleGraph (Fin 2))) i,
      op (idem (graphDatum (k := ℚ) (⊥ : SimpleGraph (Fin 2))) j) • x = 0 ∧
        ∀ y : stdProjectiveRight (graphForm (⊥ : SimpleGraph (Fin 2)))
            (graphDatum (k := ℚ) (⊥ : SimpleGraph (Fin 2))) i,
          ∃ a : (KLRAlgebra (graphDatum (k := ℚ) (⊥ : SimpleGraph (Fin 2)))
              (({0} : Multiset (Fin 2)) + {1}))ᵐᵒᵖ, a • x = y :=
  ⟨⟨idem _ i, idem_mul_idem _ i⟩, Subtype.ext (idem_mul_idem_of_ne _ h),
    fun y => ⟨op y.1, Subtype.ext y.2⟩⟩

end Examples

end KLRAlgebra.StdProjectiveSanity
