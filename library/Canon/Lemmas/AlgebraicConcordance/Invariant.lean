/-
The signature invariant of rational forms up to Witt equivalence.
-/
import Canon.Lemmas.AlgebraicConcordance.Atoms
import Canon.Lemmas.AlgebraicConcordance.FourFold
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Data.Finsupp.Basic
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# The signature invariant

An atom `(p, c)` contributes at each purely imaginary root `z` of `p` the sign of `c` at `z`.
The sums over the atoms of a decomposition do not depend on the decomposition and give an
invariant of admissible rational forms with values in a free abelian group.  It is additive, and
if it vanishes then four copies of the form are metabolic, provided that totally positive elements
of number fields are sums of four squares.

## Main definitions

* `AlgConc.formInvariant B`: the invariant.

## Main results

* `AlgConc.formInvariant_eq_of_witt`, `AlgConc.formInvariant_prod`, `AlgConc.formInvariant_neg`.
* `AlgConc.hasMetaboliser_four_of_formInvariant_eq_zero`.

This file contains lemmas and auxiliary definitions only.
-/

open Module Polynomial ComplexConjugate

-- one `ℚ`-algebra structure on the fields of atoms
attribute [local instance 10000] AdjoinRoot.instAlgebra

namespace AlgConc

namespace Atom

variable (a : Atom)

/-- The evaluation at a root. -/
noncomputable def eval (z : ℂ) (hz : aeval z a.p = 0) : AdjoinRoot a.p →ₐ[ℚ] ℂ :=
  AdjoinRoot.liftAlgHom a.p (Algebra.ofId ℚ ℂ) z hz

/-- The evaluation on the class of a polynomial. -/
theorem eval_mk (z : ℂ) (hz : aeval z a.p = 0) (f : ℚ[X]) :
    a.eval z hz (AdjoinRoot.mk a.p f) = aeval z f := rfl

/-- The evaluation of the root. -/
theorem eval_root (z : ℂ) (hz : aeval z a.p = 0) : a.eval z hz (AdjoinRoot.root a.p) = z := by
  rw [← AdjoinRoot.mk_X, eval_mk, aeval_X]

/-- The contribution of an atom at a complex number. -/
noncomputable def weight (z : ℂ) : ℤ :=
  open scoped Classical in
  if h : aeval z a.p = 0 ∧ z.re = 0 then (if 0 < (a.eval z h.1 a.c).re then 1 else -1) else 0

/-- The contributions of an atom, as a finitely supported function. -/
noncomputable def weightFinsupp : ℂ →₀ ℤ :=
  Finsupp.onFinset (a.p.map (algebraMap ℚ ℂ)).roots.toFinset a.weight fun z hz => by
    by_contra h
    refine hz (dif_neg fun h' => h ?_)
    rw [Multiset.mem_toFinset, mem_roots (map_ne_zero a.monic.ne_zero), IsRoot, eval_map,
      ← aeval_def, h'.1]

@[simp] theorem weightFinsupp_apply (z : ℂ) : a.weightFinsupp z = a.weight z := rfl

/-- The atom of the negative form. -/
noncomputable def neg : Atom :=
  { a with c := -a.c, c_ne := neg_ne_zero.2 a.c_ne, c_fix := by rw [map_neg, a.c_fix] }

/-- The form of the negative atom. -/
theorem form_neg : a.neg.form = -a.form := LinearMap.ext fun (y : AdjoinRoot a.p) =>
  LinearMap.ext fun (z : AdjoinRoot a.p) => by
    show Algebra.trace ℚ (AdjoinRoot a.p)
        (-a.c * (1 + (AdjoinRoot.root a.p)⁻¹) * y * negRoot a.dvd_comp z) =
      -(Algebra.trace ℚ (AdjoinRoot a.p)
        (a.c * (1 + (AdjoinRoot.root a.p)⁻¹) * y * negRoot a.dvd_comp z))
    rw [← map_neg]
    congr 1
    ring

/-- The negation of the root as a ring automorphism. -/
noncomputable def sigma : AdjoinRoot a.p ≃+* AdjoinRoot a.p :=
  (negRootEquiv a.dvd_comp).toRingEquiv

/-- An embedding is imaginary when it takes the root to a purely imaginary number. -/
theorem isImaginary_eval {z : ℂ} (hz : aeval z a.p = 0) (hre : z.re = 0) :
    IsImaginary a.sigma (a.eval z hz : AdjoinRoot a.p →+* ℂ) := by
  intro b
  induction b using AdjoinRoot.induction_on with
  | ih f =>
    show a.eval z hz (negRoot a.dvd_comp (AdjoinRoot.mk a.p f)) =
      conj (a.eval z hz (AdjoinRoot.mk a.p f))
    rw [negRoot_mk, eval_mk, eval_mk,
      show conj (aeval z f) = aeval (conj z) f from
        (aeval_algHom_apply (Complex.conjAe.toAlgHom.restrictScalars ℚ) z f).symm,
      show conj z = -z from Complex.ext (by simp [hre]) (by simp), aeval_comp, map_neg, aeval_X]

/-- The negative atom has the negative weights. -/
theorem weight_neg (z : ℂ) : a.neg.weight z = -a.weight z := by
  unfold weight
  by_cases h : aeval z a.p = 0 ∧ z.re = 0
  · have h' : aeval z a.neg.p = 0 ∧ z.re = 0 := h
    rw [dif_pos h', dif_pos h]
    have hne := re_ne_zero (a.isImaginary_eval h.1 h.2) a.c_fix a.c_ne
    have he : a.neg.eval z h'.1 a.neg.c = -a.eval z h.1 a.c := map_neg (a.eval z h.1) a.c
    rw [he, Complex.neg_re]
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · rw [if_pos (show (0 : ℝ) < -(a.eval z h.1 a.c).re from neg_pos.2 hlt),
        if_neg (show ¬ (0 : ℝ) < (a.eval z h.1 a.c).re from not_lt.2 hlt.le)]
      norm_num
    · rw [if_neg (show ¬ (0 : ℝ) < -(a.eval z h.1 a.c).re by
          rw [neg_pos]; exact not_lt.2 hlt.le),
        if_pos (show (0 : ℝ) < (a.eval z h.1 a.c).re from hlt)]
  · rw [dif_neg h, dif_neg (show ¬(aeval z a.neg.p = 0 ∧ z.re = 0) from h), neg_zero]

end Atom

/-- The form of a family of atoms. -/
noncomputable def atomForm {ι : Type*} [Fintype ι] (A : ι → Atom) :
    LinearMap.BilinForm ℚ (∀ i, AdjoinRoot (A i).p) :=
  piForm fun i => (A i).form

/-- The invariant of a family of atoms. -/
noncomputable def atomInvariant {ι : Type*} [Fintype ι] (A : ι → Atom) : ℂ →₀ ℤ :=
  ∑ i, (A i).weightFinsupp

/-- The value of the invariant. -/
theorem atomInvariant_apply {ι : Type*} [Fintype ι] (A : ι → Atom) (z : ℂ) :
    atomInvariant A z = ∑ i, (A i).weight z := by
  simp [atomInvariant, Finsupp.finsetSum_apply]

/-- The form of a family of atoms is admissible. -/
theorem isAdmissible_atomForm {ι : Type*} [Fintype ι] (A : ι → Atom) :
    IsAdmissible (atomForm A) :=
  IsAdmissible.pi fun i => (A i).isAdmissible_form

section Isotropic

variable {E : Type*} [Field E] {σ : E ≃+* E}

/-- A diagonal form with an isotropic subspace of half the dimension is balanced. -/
theorem two_mul_posCount_of_isotropic {ι : Type*} [Fintype ι] (c : ι → E)
    (hc : ∀ i, σ (c i) = c i) (hc0 : ∀ i, c i ≠ 0) (L : Submodule E (ι → E))
    (hL : ∀ x ∈ L, ∀ y ∈ L, diagValue σ c x y = 0) (hd : 2 * finrank E L = Fintype.card ι)
    {φ : E →+* ℂ} (hφ : IsImaginary σ φ) : 2 * posCount φ c = Fintype.card ι := by
  classical
  let b := finBasis E L
  set m := finrank E L
  let T : (Fin m → E) →ₗ[E] (ι → E) := L.subtype.comp b.equivFun.symm.toLinearMap
  obtain ⟨G, hG⟩ := T.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (L.subtype_injective.comp b.equivFun.symm.injective))
  let A : Matrix ι (Fin m) ℂ := (LinearMap.toMatrix' T).map φ
  have hA : Function.Injective A.mulVecLin := by
    have h1 : LinearMap.toMatrix' G * LinearMap.toMatrix' T = 1 := by
      rw [← LinearMap.toMatrix'_comp, hG, LinearMap.toMatrix'_id]
    have h2 : (LinearMap.toMatrix' G).map φ * A = 1 := by
      rw [← Matrix.map_mul, h1, Matrix.map_one φ φ.map_zero φ.map_one]
    intro u v huv
    have := congrArg ((LinearMap.toMatrix' G).map φ).mulVec huv
    simpa [Matrix.mulVec_mulVec, h2] using this
  have hiso : ∀ k l, ∑ i, φ (c i) * A i k * conj (A i l) = 0 := by
    intro k l
    have h := congrArg φ (hL (T (Pi.single k 1)) (b.equivFun.symm _).2 (T (Pi.single l 1))
      (b.equivFun.symm _).2)
    rw [map_zero] at h
    simp only [diagValue, map_sum, map_mul, hφ _] at h
    simpa [A, LinearMap.toMatrix'_apply, Pi.single_apply] using h
  have hz : ∀ u, ∑ i, (φ (c i)).re * Complex.normSq (A.mulVec u i) = 0 := by
    intro u
    have h : ∑ i, φ (c i) * (A.mulVec u i * conj (A.mulVec u i)) = 0 := by
      calc ∑ i, φ (c i) * (A.mulVec u i * conj (A.mulVec u i))
          = ∑ k, ∑ l, u k * conj (u l) * ∑ i, φ (c i) * A i k * conj (A i l) := by
            simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.mul_sum,
              Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Eq.trans (Finset.sum_congr rfl fun l _ => Finset.sum_comm) ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
              Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := by simp [hiso]
    simp only [Complex.mul_conj] at h
    rw [Finset.sum_congr rfl fun i _ => by rw [map_eq_re hφ (hc i)]] at h
    exact_mod_cast h
  have h1 := finrank_le_card_nonpos (fun i => (φ (c i)).re) A.mulVecLin hA fun u => (hz u).le
  have h2 := finrank_le_card_nonpos (fun i => -(φ (c i)).re) A.mulVecLin hA fun u => by
    simp only [Matrix.mulVecLin_apply, neg_mul, Finset.sum_neg_distrib, hz, neg_zero, le_refl]
  rw [Fintype.card_fin] at h1 h2
  have h3 : Fintype.card {i // (φ (c i)).re ≤ 0} + posCount φ c = Fintype.card ι := by
    rw [Fintype.card_subtype, Finset.card_filter, posCount, ← Finset.sum_add_distrib,
      Fintype.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases lt_or_gt_of_ne (re_ne_zero hφ (hc i) (hc0 i)) with h | h
    · rw [if_pos h.le, if_neg (not_lt.2 h.le)]
    · rw [if_neg (not_le.2 h), if_pos h]
  have h4 : Fintype.card {i // -(φ (c i)).re ≤ 0} = posCount φ c := by
    rw [Fintype.card_subtype, Finset.card_filter, posCount]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [neg_nonpos]
    rcases lt_or_gt_of_ne (re_ne_zero hφ (hc i) (hc0 i)) with h | h
    · rw [if_neg (not_le.2 h), if_neg (not_lt.2 h.le)]
    · rw [if_pos h.le, if_pos h]
  omega

end Isotropic

section Component

variable {ι : Type*} (A : ι → Atom) (P : Atom)

/-- The indices of the atoms with the polynomial of `P`. -/
abbrev Same : Type _ := {i // (A i).p = P.p}

/-- The indices of the atoms with another polynomial. -/
abbrev Other : Type _ := {i // ¬ (A i).p = P.p}

/-- The identification of the fields of atoms with one polynomial. -/
noncomputable def cast (j : Same A P) : AdjoinRoot P.p ≃ₐ[ℚ] AdjoinRoot (A j).p :=
  AdjoinRoot.algEquivOfEq ℚ P.p (A j).p j.2.symm

/-- The identification commutes with negating the root. -/
theorem negRoot_cast (j : Same A P) (b : AdjoinRoot P.p) :
    negRoot (A j).dvd_comp (cast A P j b) = cast A P j (negRoot P.dvd_comp b) := by
  have : (negRoot (A j).dvd_comp).comp (cast A P j).toAlgHom =
      (cast A P j).toAlgHom.comp (negRoot P.dvd_comp) := by
    apply AdjoinRoot.algHom_ext
    show negRoot (A j).dvd_comp (cast A P j (AdjoinRoot.root P.p)) =
      cast A P j (negRoot P.dvd_comp (AdjoinRoot.root P.p))
    rw [negRoot_root, map_neg, cast, AdjoinRoot.algEquivOfEq_root, negRoot_root]
  exact DFunLike.congr_fun this b

/-- The values of the atoms with the polynomial of `P`, in one field. -/
noncomputable def values (j : Same A P) : AdjoinRoot P.p := (cast A P j).symm (A j).c

/-- The values are fixed. -/
theorem values_fix (j : Same A P) : P.sigma (values A P j) = values A P j := by
  refine (cast A P j).injective ?_
  show cast A P j (negRoot P.dvd_comp _) = _
  rw [← negRoot_cast, values, AlgEquiv.apply_symm_apply, (A j).c_fix]

/-- The values are not zero. -/
theorem values_ne (j : Same A P) : values A P j ≠ 0 :=
  (map_ne_zero (cast A P j).symm).2 (A j).c_ne

/-- The factor `1 + x⁻¹` is not zero. -/
theorem one_add_inv_root_ne_zero : 1 + (AdjoinRoot.root P.p)⁻¹ ≠ 0 := by
  intro h
  have h' := congrArg (negRoot P.dvd_comp) h
  rw [map_add, map_one, map_inv₀, negRoot_root, map_zero] at h'
  refine (two_ne_zero : (2 : AdjoinRoot P.p) ≠ 0) ?_
  have h'' : (-AdjoinRoot.root P.p)⁻¹ = -(AdjoinRoot.root P.p)⁻¹ := inv_neg
  linear_combination h + h' - h''

variable [Fintype ι]

omit [Fintype ι] in
/-- The form of the atoms with one polynomial is the trace of a diagonal hermitian form. -/
theorem atomForm_same [Fintype (Same A P)] (x y : Same A P → AdjoinRoot P.p) :
    atomForm (fun j : Same A P => A j) (fun j => cast A P j (x j)) (fun j => cast A P j (y j)) =
      Algebra.trace ℚ (AdjoinRoot P.p)
        ((1 + (AdjoinRoot.root P.p)⁻¹) * diagValue P.sigma (values A P) x y) := by
  rw [atomForm, piForm_apply, diagValue, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Algebra.trace_eq_of_algEquiv (cast A P j), Atom.form_apply]
  congr 1
  show (A j).c * _ * cast A P j (x j) * negRoot _ (cast A P j (y j)) =
    cast A P j (_ * (values A P j * x j * negRoot P.dvd_comp (y j)))
  rw [negRoot_cast, map_mul, map_mul, map_mul, map_add, map_one, map_inv₀, values,
    AlgEquiv.apply_symm_apply, show cast A P j (AdjoinRoot.root P.p) = AdjoinRoot.root (A j).p from
      AdjoinRoot.algEquivOfEq_root _ _ _]
  ring

variable {z : ℂ}

omit [Fintype ι] in
/-- Atoms with a common root have the same polynomial. -/
theorem p_eq_of_root {i : ι} (hP : aeval z P.p = 0) (h : aeval z (A i).p = 0) : (A i).p = P.p :=
  (minpoly.eq_of_irreducible_of_monic (A i).irreducible h (A i).monic).trans
    (minpoly.eq_of_irreducible_of_monic P.irreducible hP P.monic).symm

omit [Fintype ι] in
/-- The weights of the atoms with the polynomial of `P`, at one of its imaginary roots. -/
theorem sum_weight_same [Fintype (Same A P)] (hP : aeval z P.p = 0) (hre : z.re = 0) :
    (∑ j : Same A P, (A j).weight z) =
      2 * (posCount (P.eval z hP : AdjoinRoot P.p →+* ℂ) (values A P) : ℤ) -
        Fintype.card (Same A P) := by
  classical
  rw [posCount, Nat.cast_sum, Finset.mul_sum, Fintype.card_eq_sum_ones, Nat.cast_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : aeval z (A j).p = 0 := by rw [j.2, hP]
  have he : (A j).eval z hj (A j).c = P.eval z hP (values A P j) := by
    have : ((A j).eval z hj).comp (cast A P j).toAlgHom = P.eval z hP := by
      apply AdjoinRoot.algHom_ext
      show (A j).eval z hj (cast A P j (AdjoinRoot.root P.p)) = _
      rw [cast, AdjoinRoot.algEquivOfEq_root, Atom.eval_root, Atom.eval_root]
    rw [← this]
    exact congrArg _ ((cast A P j).apply_symm_apply _).symm
  rw [Atom.weight, dif_pos ⟨hj, hre⟩, he]
  by_cases h : 0 < (P.eval z hP (values A P j)).re
  · rw [if_pos h, if_pos (show 0 < ((P.eval z hP : AdjoinRoot P.p →+* ℂ) (values A P j)).re from h)]
    norm_num
  · rw [if_neg h,
      if_neg (show ¬ 0 < ((P.eval z hP : AdjoinRoot P.p →+* ℂ) (values A P j)).re from h)]
    norm_num

/-- At an imaginary root of `P` only the atoms with its polynomial contribute. -/
theorem atomInvariant_eq_sum_same [Fintype (Same A P)] (hP : aeval z P.p = 0) :
    atomInvariant A z = ∑ j : Same A P, (A j).weight z := by
  classical
  rw [atomInvariant_apply,
    ← Finset.sum_subtype (Finset.univ.filter fun i => (A i).p = P.p) (fun i => by simp)
      (fun i => (A i).weight z)]
  refine (Finset.sum_filter_of_ne fun i _ hi => ?_).symm
  by_contra h
  exact hi (dif_neg fun h' => h (p_eq_of_root A P hP h'.1))

end Component

section Metabolic

variable {ι : Type} [Fintype ι] (A : ι → Atom) (P : Atom)

/-- The root multiplies a metaboliser into itself. -/
theorem root_mul_mem {L : Submodule ℚ (∀ i, AdjoinRoot (A i).p)}
    (hL : ∀ x ∈ L, ∀ y ∈ L, atomForm A x y = 0)
    (hd : 2 * finrank ℚ L = finrank ℚ (∀ i, AdjoinRoot (A i).p)) {x : ∀ i, AdjoinRoot (A i).p}
    (hx : x ∈ L) : (fun i => AdjoinRoot.root (A i).p * x i) ∈ L := by
  have hkey : ∀ y, atomForm A (fun i => AdjoinRoot.root (A i).p * x i) y -
      atomForm A y (fun i => AdjoinRoot.root (A i).p * x i) = atomForm A x y + atomForm A y x := by
    intro y
    simp only [atomForm, piForm_apply, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Atom.form_apply, (A i).form_swap (AdjoinRoot.root (A i).p * x i) (y i), Atom.form_apply,
      (A i).form_swap (x i) (y i), ← map_sub, ← map_add]
    congr 1
    field_simp [(A i).root_ne_zero]
    ring
  rw [← orthogonal_eq_of_metaboliser (isAdmissible_atomForm A).skew hL hd]
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  intro y hy
  have := hkey y
  rw [hL x hx y hy, hL y hy x hx, add_zero] at this
  simp only [LinearMap.sub_apply, LinearMap.BilinForm.flip_apply]
  linear_combination -this

/-- Polynomials in the root multiply a metaboliser into itself. -/
theorem poly_mul_mem {L : Submodule ℚ (∀ i, AdjoinRoot (A i).p)}
    (hL : ∀ x ∈ L, ∀ y ∈ L, atomForm A x y = 0)
    (hd : 2 * finrank ℚ L = finrank ℚ (∀ i, AdjoinRoot (A i).p)) (f : ℚ[X])
    {x : ∀ i, AdjoinRoot (A i).p} (hx : x ∈ L) :
    (fun i => AdjoinRoot.mk (A i).p f * x i) ∈ L := by
  induction f using Polynomial.induction_on generalizing x with
  | C r =>
    convert L.smul_mem r hx using 1
    funext i
    rw [Pi.smul_apply, Algebra.smul_def, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq]
  | add f g hf hg =>
    convert L.add_mem (hf hx) (hg hx) using 1
    funext i
    rw [Pi.add_apply, map_add, add_mul]
  | monomial n r h =>
    convert h (root_mul_mem A hL hd hx) using 1
    funext i
    rw [pow_succ, ← mul_assoc (C r), map_mul _ _ X, AdjoinRoot.mk_X, mul_assoc]

/-- The atoms with the polynomial of `P` and the others. -/
noncomputable def splitEquiv [DecidablePred fun i => (A i).p = P.p] :
    ((∀ j : Same A P, AdjoinRoot (A j).p) × ∀ k : Other A P, AdjoinRoot (A k).p) ≃ₗ[ℚ]
      ∀ i, AdjoinRoot (A i).p where
  toFun x i := if h : (A i).p = P.p then x.1 ⟨i, h⟩ else x.2 ⟨i, h⟩
  map_add' x y := funext fun i => by by_cases h : (A i).p = P.p <;> simp [h]
  map_smul' r x := funext fun i => by by_cases h : (A i).p = P.p <;> simp [h]
  invFun x := (fun j => x j, fun k => x k)
  left_inv x := Prod.ext (funext fun j => dif_pos j.2) (funext fun k => dif_neg k.2)
  right_inv x := funext fun i => by by_cases h : (A i).p = P.p <;> simp [h]

/-- The splitting is an isometry. -/
theorem atomForm_splitEquiv [DecidablePred fun i => (A i).p = P.p]
    (x y : (∀ j : Same A P, AdjoinRoot (A j).p) × ∀ k : Other A P, AdjoinRoot (A k).p) :
    atomForm A (splitEquiv A P x) (splitEquiv A P y) =
      prodForm (atomForm fun j : Same A P => A j) (atomForm fun k : Other A P => A k) x y := by
  simp only [atomForm, prodForm_apply, piForm_apply]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => (A i).p = P.p)]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_
  · simp [splitEquiv, i.2]
  · simp [splitEquiv, i.2]

/-- A metabolic sum of atoms has vanishing invariant. -/
theorem atomInvariant_eq_zero_of_metaboliser (h : HasMetaboliser (atomForm A)) :
    atomInvariant A = 0 := by
  classical
  obtain ⟨L, hL, hd⟩ := h
  ext z
  rw [Finsupp.zero_apply]
  by_cases hz : ∃ i, aeval z (A i).p = 0 ∧ z.re = 0
  swap
  · rw [atomInvariant_apply]
    exact Finset.sum_eq_zero fun i _ => dif_neg fun h => hz ⟨i, h⟩
  obtain ⟨i₀, hP, hre⟩ := hz
  set P := A i₀ with hPdef
  rw [atomInvariant_eq_sum_same A P hP, sum_weight_same A P hP hre, sub_eq_zero]
  -- a polynomial that is `1` modulo `P` and `0` modulo the others
  let q := ∏ i ∈ Finset.univ.filter (fun i => ¬ (A i).p = P.p), (A i).p
  have hq : AdjoinRoot.mk P.p q ≠ 0 := by
    rw [Ne, AdjoinRoot.mk_eq_zero]
    intro h
    obtain ⟨i, hi, hdvd⟩ := P.irreducible.prime.exists_mem_finset_dvd h
    exact (Finset.mem_filter.1 hi).2 (eq_of_monic_of_associated (A i).monic P.monic
      (P.irreducible.associated_of_dvd (A i).irreducible hdvd).symm)
  obtain ⟨g, hg⟩ := AdjoinRoot.mk_surjective ((AdjoinRoot.mk P.p q)⁻¹)
  have he1 : ∀ j : Same A P, AdjoinRoot.mk (A j).p (g * q) = 1 := by
    rintro ⟨j, hj⟩
    have : AdjoinRoot.mk P.p (g * q) = AdjoinRoot.mk P.p 1 := by
      rw [map_mul, hg, inv_mul_cancel₀ hq, map_one]
    rw [← map_one (AdjoinRoot.mk (A j).p), AdjoinRoot.mk_eq_mk, hj]
    exact AdjoinRoot.mk_eq_mk.1 this
  have he0 : ∀ k : Other A P, AdjoinRoot.mk (A k).p (g * q) = 0 := fun k =>
    AdjoinRoot.mk_eq_zero.2 (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun i => (A i).p)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, k.2⟩)) g)
  -- the two projections are isotropic
  let π₁ : (∀ i, AdjoinRoot (A i).p) →ₗ[ℚ] ∀ j : Same A P, AdjoinRoot (A j).p :=
    LinearMap.pi fun j => LinearMap.proj j.1
  let π₂ : (∀ i, AdjoinRoot (A i).p) →ₗ[ℚ] ∀ k : Other A P, AdjoinRoot (A k).p :=
    LinearMap.pi fun k => LinearMap.proj k.1
  have hsplit : ∀ x, splitEquiv A P (π₁ x, π₂ x) = x := (splitEquiv A P).apply_symm_apply
  have hM₁ : ∀ x ∈ L.map π₁, ∀ y ∈ L.map π₁, atomForm (fun j : Same A P => A j) x y = 0 := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have hval : ∀ x, splitEquiv A P (π₁ x, 0) = fun i => AdjoinRoot.mk (A i).p (g * q) * x i := by
      intro x
      funext i
      by_cases h : (A i).p = P.p
      · simp [splitEquiv, π₁, h, he1 ⟨i, h⟩]
      · simp [splitEquiv, h, he0 ⟨i, h⟩]
    have := atomForm_splitEquiv A P (π₁ x, 0) (π₁ y, 0)
    rw [hval, hval, hL _ (poly_mul_mem A hL hd _ hx) _ (poly_mul_mem A hL hd _ hy)] at this
    simpa using this.symm
  have hM₂ : ∀ x ∈ L.map π₂, ∀ y ∈ L.map π₂, atomForm (fun k : Other A P => A k) x y = 0 := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have hval : ∀ x, splitEquiv A P (0, π₂ x) =
        fun i => AdjoinRoot.mk (A i).p (1 - g * q) * x i := by
      intro x
      funext i
      by_cases h : (A i).p = P.p
      · simp [splitEquiv, h, map_sub, he1 ⟨i, h⟩]
      · simp [splitEquiv, π₂, h, map_sub, he0 ⟨i, h⟩]
    have := atomForm_splitEquiv A P (0, π₂ x) (0, π₂ y)
    rw [hval, hval, hL _ (poly_mul_mem A hL hd _ hx) _ (poly_mul_mem A hL hd _ hy)] at this
    simpa using this.symm
  have hb₁ := two_mul_finrank_le_of_isotropic (isAdmissible_atomForm _).skew hM₁
  have hb₂ := two_mul_finrank_le_of_isotropic (isAdmissible_atomForm _).skew hM₂
  have hinj : finrank ℚ L ≤ finrank ℚ (L.map π₁) + finrank ℚ (L.map π₂) := by
    rw [← Module.finrank_prod]
    refine LinearMap.finrank_le_finrank_of_injective
      (f := ((π₁.comp L.subtype).codRestrict (L.map π₁) fun x => ⟨x, x.2, rfl⟩).prod
        ((π₂.comp L.subtype).codRestrict (L.map π₂) fun x => ⟨x, x.2, rfl⟩)) ?_
    intro x y hxy
    have h1 : π₁ x.1 = π₁ y.1 := congrArg (fun p => (Prod.fst p).1) hxy
    have h2 : π₂ x.1 = π₂ y.1 := congrArg (fun p => (Prod.snd p).1) hxy
    exact Subtype.ext (by rw [← hsplit x.1, ← hsplit y.1, h1, h2])
  have hdim := (splitEquiv A P).finrank_eq
  rw [Module.finrank_prod] at hdim
  have hhalf : 2 * finrank ℚ (L.map π₁) =
      finrank ℚ (∀ j : Same A P, AdjoinRoot (A j).p) := by omega
  -- the metaboliser of the component, in one field
  let e : (Same A P → AdjoinRoot P.p) ≃ₗ[ℚ] ∀ j : Same A P, AdjoinRoot (A j).p :=
    LinearEquiv.piCongrRight fun j => (cast A P j).toLinearEquiv
  let M := (L.map π₁).comap (e : (Same A P → AdjoinRoot P.p) →ₗ[ℚ] _)
  have hcl : ∀ (a : AdjoinRoot P.p), ∀ x ∈ M, a • x ∈ M := by
    intro a x hx
    obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective a
    obtain ⟨y, hy, hxy⟩ := hx
    refine ⟨_, poly_mul_mem A hL hd f hy, funext fun j => ?_⟩
    show AdjoinRoot.mk (A j).p f * y j = cast A P j (AdjoinRoot.mk P.p f * x j)
    rw [map_mul, show cast A P j (x j) = y j from (congrFun hxy j).symm,
      ← AdjoinRoot.aeval_eq (f := P.p) f, ← aeval_algHom_apply, cast,
      AdjoinRoot.algEquivOfEq_root, AdjoinRoot.aeval_eq]
  let M' : Submodule (AdjoinRoot P.p) (Same A P → AdjoinRoot P.p) :=
    { M with smul_mem' := fun a x hx => hcl a x hx }
  have hiso : ∀ x ∈ M', ∀ y ∈ M', diagValue P.sigma (values A P) x y = 0 := by
    intro x hx y hy
    have h0 : (1 + (AdjoinRoot.root P.p)⁻¹) * diagValue P.sigma (values A P) x y = 0 := by
      refine (traceForm_nondegenerate ℚ (AdjoinRoot P.p)).1 _ fun a => ?_
      have hax : a • x ∈ M := hcl a x hx
      have h := hM₁ (e (a • x)) hax (e y) hy
      rw [show atomForm (fun j : Same A P => A j) (e (a • x)) (e y) = _ from
        atomForm_same A P (a • x) y] at h
      rw [Algebra.traceForm_apply, ← h]
      congr 1
      simp only [diagValue, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    exact (mul_eq_zero.1 h0).resolve_left (one_add_inv_root_ne_zero P)
  have hM' : 2 * finrank (AdjoinRoot P.p) M' = Fintype.card (Same A P) := by
    have h1 : finrank ℚ M = finrank ℚ (L.map π₁) :=
      (e.ofSubmodule' (L.map π₁)).finrank_eq
    have h2 : finrank ℚ M' = finrank ℚ M := rfl
    have h3 := Module.finrank_mul_finrank ℚ (AdjoinRoot P.p) M'
    have h4 := e.finrank_eq
    rw [finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h4
    refine Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R := ℚ) (M := AdjoinRoot P.p)) ?_
    rw [mul_comm (finrank ℚ _) (Fintype.card _), h4]
    nlinarith
  have := two_mul_posCount_of_isotropic (values A P) (values_fix A P) (values_ne A P) M' hiso hM'
    (P.isImaginary_eval hP hre)
  exact_mod_cast this

/-- **Four copies.**  Atoms with vanishing invariant have metabolic fourfold sum. -/
theorem hasMetaboliser_four_of_atomInvariant_eq_zero
    (hFS : ∀ (K : Type) [Field K] [NumberField K] (x : K), (∀ v : K →+* ℝ, 0 < v x) →
      ∃ a b c d, x = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) (hA : atomInvariant A = 0) :
    HasMetaboliser (piForm fun _ : Fin 4 => atomForm A) := by
  classical
  induction hn : Fintype.card ι using Nat.strong_induction_on generalizing ι with
  | _ n ih =>
  subst hn
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · refine ⟨⊥, fun x hx y hy => ?_, ?_⟩
    · rw [(Submodule.mem_bot ℚ).1 hx]
      simp
    · rw [finrank_bot, finrank_zero_of_subsingleton]
  set P := A i₀ with hPdef
  have hAz : ∀ z, atomInvariant A z = 0 := fun z => by rw [hA, Finsupp.zero_apply]
  have hOther : atomInvariant (fun k : Other A P => A k) = 0 := by
    ext z
    rw [Finsupp.zero_apply, atomInvariant_apply]
    by_cases hz : aeval z P.p = 0
    · exact Finset.sum_eq_zero fun k _ => dif_neg fun h => k.2 (p_eq_of_root A P hz h.1)
    · have h := hAz z
      rw [atomInvariant_apply,
        ← Fintype.sum_subtype_add_sum_subtype (fun i => (A i).p = P.p)] at h
      rwa [Finset.sum_eq_zero (fun (j : Same A P) _ => dif_neg fun hj => hz (by rw [← j.2, hj.1])),
        zero_add] at h
  have hK := ih _ (Fintype.card_subtype_lt (x := i₀) (not_not.2 rfl)) (fun k : Other A P => A k)
    hOther rfl
  -- the component of `P`
  have : NumberField (AdjoinRoot P.p) := NumberField.of_module_finite ℚ _
  let E := AdjoinRoot P.p
  let n := Fintype.card (Same A P)
  let ε : Same A P ≃ Fin n := Fintype.equivFin _
  have hbal : ∀ φ, IsImaginary P.sigma φ →
      2 * posCount φ (fun j => values A P (ε.symm j)) = n := by
    intro φ hφ
    let z := φ (AdjoinRoot.root P.p)
    have hz : aeval z P.p = 0 := AdjoinRoot.aeval_algHom_eq_zero P.p φ.toRatAlgHom
    have hre : z.re = 0 := by
      have h := hφ (AdjoinRoot.root P.p)
      rw [show P.sigma (AdjoinRoot.root P.p) = _ from negRoot_root P.dvd_comp, map_neg] at h
      have := congrArg Complex.re h
      rw [Complex.neg_re, Complex.conj_re] at this
      show (φ (AdjoinRoot.root P.p)).re = 0
      linarith
    have hφ' : φ = (P.eval z hz : E →+* ℂ) := by
      have : φ.toRatAlgHom = P.eval z hz :=
        AdjoinRoot.algHom_ext ((P.eval_root z hz).symm)
      exact congrArg AlgHom.toRingHom this
    have h := hAz z
    rw [atomInvariant_eq_sum_same A P hz, sum_weight_same A P hz hre, ← hφ', sub_eq_zero] at h
    have h' : 2 * posCount φ (values A P) = n := by exact_mod_cast h
    refine Eq.trans ?_ h'
    rw [posCount, posCount,
      ε.symm.sum_comp (fun j => if 0 < (φ (values A P j)).re then 1 else 0)]
  obtain ⟨T, hT, hT0⟩ := isFourSplit_of_balanced (σ := P.sigma) (s := AdjoinRoot.root P.p)
    (negRoot_negRoot P.dvd_comp) (negRoot_root P.dvd_comp) P.root_ne_zero
    (fun x hx => by
      have := numberField_fixedSubfield P.sigma
      exact hFS (fixedSubfield P.sigma) x hx)
    (fun j => values A P (ε.symm j)) (fun j => values_fix A P _) (fun j => values_ne A P _) hbal
  have hJ : HasMetaboliser (piForm fun _ : Fin 4 => atomForm fun j : Same A P => A j) := by
    let F : (Fin n × Fin 4 → E) ≃ₗ[ℚ] (Fin 4 → ∀ j : Same A P, AdjoinRoot (A j).p) :=
      { toFun := fun x k j => cast A P j (x (ε j, k))
        map_add' := fun x y => by funext k j; simp
        map_smul' := fun r x =>
          funext fun k => funext fun j => (cast A P j).toLinearEquiv.map_smul r _
        invFun := fun x p => (cast A P (ε.symm p.1)).symm (x p.2 (ε.symm p.1))
        left_inv := fun x => funext fun p => by
          show (cast A P (ε.symm p.1)).symm (cast A P (ε.symm p.1) (x (ε (ε.symm p.1), p.2))) = _
          rw [AlgEquiv.symm_apply_apply, ε.apply_symm_apply]
        right_inv := fun x => funext fun k => funext fun j => by
          show cast A P j ((cast A P (ε.symm (ε j))).symm (x k (ε.symm (ε j)))) = x k j
          rw [ε.symm_apply_apply, AlgEquiv.apply_symm_apply] }
    let R : (Fin n × Fin 2 → E) →ₗ[ℚ] (Fin 4 → ∀ j : Same A P, AdjoinRoot (A j).p) :=
      F.toLinearMap.comp (T.restrictScalars ℚ)
    refine ⟨LinearMap.range R, ?_, ?_⟩
    · rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
      rw [piForm_apply]
      refine (Finset.sum_congr rfl fun k _ =>
        atomForm_same A P (fun j => T u (ε j, k)) (fun j => T v (ε j, k))).trans ?_
      rw [← map_sum, ← Finset.mul_sum]
      have h := (diagValue_fst (fun j => values A P (ε.symm j)) (T u) (T v)).symm.trans (hT0 u v)
      have h' : ∀ k, diagValue P.sigma (values A P) (fun j => T u (ε j, k))
          (fun j => T v (ε j, k)) = diagValue P.sigma (fun j => values A P (ε.symm j))
            (fun i => T u (i, k)) (fun i => T v (i, k)) := fun k => by
        rw [diagValue, diagValue, ← ε.symm.sum_comp]
        simp only [ε.apply_symm_apply]
      simp only [h', h, mul_zero, map_zero]
    · rw [LinearMap.finrank_range_of_inj (show Function.Injective R from fun a b hab =>
          hT (F.injective hab)), ← F.finrank_eq,
        finrank_pi_fintype, finrank_pi_fintype]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        smul_eq_mul]
      ring
  let G : ((Fin 4 → ∀ j : Same A P, AdjoinRoot (A j).p) ×
      (Fin 4 → ∀ k : Other A P, AdjoinRoot (A k).p)) ≃ₗ[ℚ] (Fin 4 → ∀ i, AdjoinRoot (A i).p) :=
    { toFun := fun x k => splitEquiv A P (x.1 k, x.2 k)
      map_add' := fun x y => funext fun k => map_add (splitEquiv A P) (x.1 k, x.2 k) (y.1 k, y.2 k)
      map_smul' := fun r x => funext fun k => map_smul (splitEquiv A P) r (x.1 k, x.2 k)
      invFun := fun x => (fun k => ((splitEquiv A P).symm (x k)).1,
        fun k => ((splitEquiv A P).symm (x k)).2)
      left_inv := fun x => by simp
      right_inv := fun x => by simp }
  refine (hJ.prod hK).of_equiv G fun x y => ?_
  simp only [prodForm_apply, piForm_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => atomForm_splitEquiv A P _ _

end Metabolic

/-- The form of two families together. -/
theorem witt_atomForm_sum {ι κ : Type} [Fintype ι] [Fintype κ] (A : ι → Atom) (A' : κ → Atom) :
    Witt (prodForm (atomForm A) (atomForm A')) (atomForm (Sum.elim A A')) := by
  let e : ((∀ i, AdjoinRoot (A i).p) × ∀ k, AdjoinRoot (A' k).p) ≃ₗ[ℚ]
      ∀ p, AdjoinRoot (Sum.elim A A' p).p :=
    { toFun := fun x p => match p with
        | Sum.inl i => x.1 i
        | Sum.inr k => x.2 k
      map_add' := fun x y => funext fun p => by cases p <;> rfl
      map_smul' := fun r x => funext fun p => by cases p <;> rfl
      invFun := fun x => (fun i => x (Sum.inl i), fun k => x (Sum.inr k))
      left_inv := fun x => rfl
      right_inv := fun x => funext fun p => by cases p <;> rfl }
  refine Witt.of_equiv e fun x y => ?_
  rw [atomForm, piForm_apply, prodForm_apply, atomForm, atomForm, piForm_apply, piForm_apply,
    Fintype.sum_sum_type]
  rfl

/-- The invariant of two families together. -/
theorem atomInvariant_sum {ι κ : Type} [Fintype ι] [Fintype κ] (A : ι → Atom) (A' : κ → Atom) :
    atomInvariant (Sum.elim A A') = atomInvariant A + atomInvariant A' := by
  simp [atomInvariant, Fintype.sum_sum_type]

/-- The negative family. -/
theorem atomForm_neg {ι : Type} [Fintype ι] (A : ι → Atom) :
    atomForm (fun i => (A i).neg) = -atomForm A :=
  LinearMap.ext fun x => LinearMap.ext fun y => by
    refine (piForm_apply _ x y).trans
      (Eq.trans ?_ (congrArg Neg.neg (piForm_apply (fun i => (A i).form) x y)).symm)
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [Atom.form_neg]; rfl

/-- The invariant of the negative family. -/
theorem atomInvariant_neg {ι : Type} [Fintype ι] (A : ι → Atom) :
    atomInvariant (fun i => (A i).neg) = -atomInvariant A := by
  ext z
  simp [atomInvariant_apply, Atom.weight_neg]

/-- Witt equivalent families have the same invariant. -/
theorem atomInvariant_eq_of_witt {ι κ : Type} [Fintype ι] [Fintype κ] {A : ι → Atom}
    {A' : κ → Atom} (h : Witt (atomForm A) (atomForm A')) :
    atomInvariant A = atomInvariant A' := by
  have h' : HasMetaboliser (atomForm (Sum.elim A fun k => (A' k).neg)) := by
    refine HasMetaboliser.of_witt (isAdmissible_atomForm _).skew
      ((isAdmissible_atomForm A).prod (isAdmissible_atomForm _)).skew
      (witt_atomForm_sum A _).symm ?_
    rw [Witt, ← atomForm_neg] at h
    exact h
  have := atomInvariant_eq_zero_of_metaboliser _ h'
  rwa [atomInvariant_sum, atomInvariant_neg, ← sub_eq_add_neg, sub_eq_zero] at this

section Form

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]

/-- The invariant of an admissible form: the invariant of one of its decompositions. -/
noncomputable def formInvariant (B : LinearMap.BilinForm ℚ V) : ℂ →₀ ℤ :=
  open scoped Classical in
  if h : IsAdmissible B then
    @atomInvariant _ (exists_atom_decomposition B h).choose_spec.choose
      (exists_atom_decomposition B h).choose_spec.choose_spec.choose
  else 0

/-- The invariant can be computed from any decomposition. -/
theorem formInvariant_eq {B : LinearMap.BilinForm ℚ V} (hB : IsAdmissible B) {ι : Type}
    [Fintype ι] {A : ι → Atom} (h : Witt B (atomForm A)) :
    formInvariant B = atomInvariant A := by
  rw [formInvariant, dif_pos hB]
  generalize (exists_atom_decomposition B hB).choose_spec = hx
  obtain ⟨A₀, hA₀⟩ := hx.choose_spec
  let := hx.choose
  exact atomInvariant_eq_of_witt (Witt.trans (isAdmissible_atomForm _).skew hB.skew
    (isAdmissible_atomForm A).skew hx.choose_spec.choose_spec.symm h)

/-- Every admissible form has a decomposition computing its invariant. -/
theorem exists_decomposition_invariant {B : LinearMap.BilinForm ℚ V} (hB : IsAdmissible B) :
    ∃ (ι : Type) (_ : Fintype ι) (A : ι → Atom),
      Witt B (atomForm A) ∧ formInvariant B = atomInvariant A := by
  obtain ⟨ι, hι, A, hA⟩ := exists_atom_decomposition B hB
  exact ⟨ι, hι, A, hA, formInvariant_eq hB hA⟩

/-- **Witt invariance.** -/
theorem formInvariant_eq_of_witt {B : LinearMap.BilinForm ℚ V} {C : LinearMap.BilinForm ℚ W}
    (hB : IsAdmissible B) (hC : IsAdmissible C) (h : Witt B C) :
    formInvariant B = formInvariant C := by
  obtain ⟨ι, _, A, hA, he⟩ := exists_decomposition_invariant hC
  rw [he]
  exact formInvariant_eq hB
    (Witt.trans hB.skew hC.skew (isAdmissible_atomForm A).skew h hA)

/-- **Additivity.** -/
theorem formInvariant_prod {B : LinearMap.BilinForm ℚ V} {C : LinearMap.BilinForm ℚ W}
    (hB : IsAdmissible B) (hC : IsAdmissible C) :
    formInvariant (prodForm B C) = formInvariant B + formInvariant C := by
  obtain ⟨ι, _, A, hA, he⟩ := exists_decomposition_invariant hB
  obtain ⟨κ, _, A', hA', he'⟩ := exists_decomposition_invariant hC
  rw [he, he', ← atomInvariant_sum]
  exact formInvariant_eq (hB.prod hC) (Witt.trans (hB.prod hC).skew
    ((isAdmissible_atomForm A).prod (isAdmissible_atomForm A')).skew
    (isAdmissible_atomForm _).skew (hA.prod hA') (witt_atomForm_sum A A'))

/-- The invariant of the negative form. -/
theorem formInvariant_neg {B : LinearMap.BilinForm ℚ V} (hB : IsAdmissible B) :
    formInvariant (-B) = -formInvariant B := by
  obtain ⟨ι, _, A, hA, he⟩ := exists_decomposition_invariant hB
  rw [he, ← atomInvariant_neg]
  refine formInvariant_eq hB.neg ?_
  rw [atomForm_neg]
  refine HasMetaboliser.of_equiv (LinearEquiv.refl ℚ _) (fun x y => ?_) hA.neg
  show -(B x.1 y.1) + -(-(atomForm A x.2 y.2)) = -(B x.1 y.1 + -(atomForm A x.2 y.2))
  ring

/-- **Vanishing invariant.**  Four copies of the form are then metabolic. -/
theorem hasMetaboliser_four_of_formInvariant_eq_zero
    (hFS : ∀ (K : Type) [Field K] [NumberField K] (x : K), (∀ v : K →+* ℝ, 0 < v x) →
      ∃ a b c d, x = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)
    {B : LinearMap.BilinForm ℚ V} (hB : IsAdmissible B) (h : formInvariant B = 0) :
    HasMetaboliser (piForm fun _ : Fin 4 => B) := by
  obtain ⟨ι, _, A, hA, he⟩ := exists_decomposition_invariant hB
  exact HasMetaboliser.of_witt (IsAdmissible.pi fun _ => hB).skew
    (IsAdmissible.pi fun _ => isAdmissible_atomForm A).skew (Witt.pi fun _ => hA)
    (hasMetaboliser_four_of_atomInvariant_eq_zero A hFS (he ▸ h))

end Form

end AlgConc
