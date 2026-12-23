/-
The lift of a lattice of invariant figure-eight sequences is free and carries the DAHA operator.
-/
import Canon.Lemmas.DAHA.NonsymmetricLift.FigureEightIntegral
import Canon.Lemmas.DAHA.NonsymmetricLift.Saturation
import Canon.Lemmas.Tame.Laurent
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.CharP.Algebra

/-!
# The lattice of the figure-eight knot

Let `L` be a space of invariant sequences over `ℂ[t, t⁻¹]` which is stable under the
symmetrised monomials, contains the coloured Jones function and is spanned by three elements
over the polynomials in `X + X⁻¹`.  Then its lift is a free module of rank three over the
Laurent polynomials in `X`, and `1 - s Y` maps it into its multiples by `1 - t² X²`.

* `DAHA.RankOne.FigureEight.IsLattice.exists_basis_lift`
-/

open scoped LaurentPolynomial
open LaurentPolynomial (C T)

namespace DAHA.RankOne.FigureEight

/-- The value at `t = ζ` of the coefficients of a Laurent polynomial in `X`. -/
noncomputable def specialiseParam (ζ : ℂˣ) : ℂ[T;T⁻¹][T;T⁻¹] →+* ℂ[T;T⁻¹] :=
  LaurentPolynomial.eval₂ (LaurentPolynomial.C.comp (LaurentPolynomial.eval₂ (RingHom.id ℂ) ζ))
    (LaurentPolynomial.isUnit_T (R := ℂ) 1).unit

/-- The constant coefficients. -/
noncomputable def paramSection : ℂ[T;T⁻¹] →+* ℂ[T;T⁻¹][T;T⁻¹] :=
  LaurentPolynomial.eval₂ (LaurentPolynomial.C.comp LaurentPolynomial.C)
    (LaurentPolynomial.isUnit_T (R := ℂ[T;T⁻¹]) 1).unit

/-- Specialisation at `ζ` evaluates the coefficients of the monomials at `ζ`. -/
theorem specialiseParam_C_mul_T (ζ : ℂˣ) (r : ℂ[T;T⁻¹]) (i : ℤ) :
    specialiseParam ζ (C r * T i) =
      C (LaurentPolynomial.eval₂ (RingHom.id ℂ) ζ r) * T i := by
  rw [specialiseParam, map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T,
    val_unit_T_zpow]
  rfl

/-- The section turns scalar coefficients into constant ones. -/
theorem paramSection_C_mul_T (x : ℂ) (i : ℤ) : paramSection (C x * T i) = C (C x) * T i := by
  rw [paramSection, map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, val_unit_T_zpow]
  rfl

/-- The section is a right inverse of specialisation. -/
theorem specialiseParam_paramSection (ζ : ℂˣ) (x : ℂ[T;T⁻¹]) :
    specialiseParam ζ (paramSection x) = x := by
  induction x using LaurentPolynomial.induction_on' with
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | C_mul_T i r =>
    rw [paramSection_C_mul_T, specialiseParam_C_mul_T, LaurentPolynomial.eval₂_C]
    rfl

/-- Every Laurent polynomial is its value at `t = ζ` up to multiples of `t - ζ`. -/
theorem exists_eq_section_add (ζ : ℂˣ) (x : ℂ[T;T⁻¹][T;T⁻¹]) :
    ∃ y, x = paramSection (specialiseParam ζ x) + C (T 1 - C (ζ : ℂ)) * y := by
  induction x using LaurentPolynomial.induction_on' with
  | add a b ha hb =>
    obtain ⟨y, hy⟩ := ha
    obtain ⟨y', hy'⟩ := hb
    exact ⟨y + y', by rw [map_add, map_add]; linear_combination hy + hy'⟩
  | C_mul_T i r =>
    obtain ⟨w, hw⟩ : ∃ w, r - C (LaurentPolynomial.eval₂ (RingHom.id ℂ) ζ r) =
        (T 1 - C (ζ : ℂ)) * w := by
      induction r using LaurentPolynomial.induction_on' with
      | add a b ha hb =>
        obtain ⟨y, hy⟩ := ha
        obtain ⟨y', hy'⟩ := hb
        exact ⟨y + y', by rw [map_add, map_add]; linear_combination hy + hy'⟩
      | C_mul_T j a =>
        let u : (ℂ[T;T⁻¹])ˣ := (Units.map (C : ℂ →+* ℂ[T;T⁻¹]).toMonoidHom ζ)⁻¹ *
          (LaurentPolynomial.isUnit_T (R := ℂ) 1).unit
        obtain ⟨w, hw⟩ := dvd_one_sub_zpow u j
        have hu : (u : ℂ[T;T⁻¹]) = C ((ζ⁻¹ : ℂˣ) : ℂ) * T 1 := by
          simp [u, ← map_inv]
        have huj : ((u ^ j : (ℂ[T;T⁻¹])ˣ) : ℂ[T;T⁻¹]) = C ((ζ ^ (-j) : ℂˣ) : ℂ) * T j := by
          rw [mul_zpow, Units.val_mul, val_unit_T_zpow, ← map_inv, ← map_zpow, inv_zpow']
          rfl
        have h1 : (C ((ζ ^ j : ℂˣ) : ℂ) : ℂ[T;T⁻¹]) * C ((ζ ^ (-j) : ℂˣ) : ℂ) = 1 := by
          rw [← map_mul, ← Units.val_mul, ← zpow_add]
          simp
        have h2 : (C (ζ : ℂ) : ℂ[T;T⁻¹]) * C ((ζ⁻¹ : ℂˣ) : ℂ) = 1 := by
          rw [← map_mul, ← Units.val_mul]
          simp
        refine ⟨C a * C ((ζ ^ j : ℂˣ) : ℂ) * C ((ζ⁻¹ : ℂˣ) : ℂ) * w, ?_⟩
        rw [map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, RingHom.id_apply,
          map_mul]
        rw [huj, hu] at hw
        linear_combination (-(C a * C ((ζ ^ j : ℂˣ) : ℂ))) * hw - C a * T j * h1 +
          C a * C ((ζ ^ j : ℂˣ) : ℂ) * w * h2
    refine ⟨C w * T i, ?_⟩
    rw [specialiseParam_C_mul_T, paramSection_C_mul_T]
    have e := congrArg (C : ℂ[T;T⁻¹] →+* ℂ[T;T⁻¹][T;T⁻¹]) hw
    rw [map_sub, map_mul] at e
    linear_combination T i * e

/-- Specialisation commutes with inverting `X`. -/
theorem specialiseParam_invert (ζ : ℂˣ) (f : ℂ[T;T⁻¹][T;T⁻¹]) :
    specialiseParam ζ (LaurentPolynomial.invert f) =
      LaurentPolynomial.invert (specialiseParam ζ f) := by
  induction f using LaurentPolynomial.induction_on' with
  | add a b ha hb => simp only [map_add, ha, hb]
  | C_mul_T i r => simp [specialiseParam_C_mul_T]

/-- Specialisation commutes with scaling `X`, the scalar being specialised. -/
theorem specialiseParam_seqScaleVar (ζ : ℂˣ) (t : ℂ[T;T⁻¹]ˣ) (f : ℂ[T;T⁻¹][T;T⁻¹]) :
    specialiseParam ζ (seqScaleVar t f) =
      seqScaleVar (Units.map (LaurentPolynomial.eval₂ (RingHom.id ℂ) ζ :
        ℂ[T;T⁻¹] →+* ℂ).toMonoidHom t) (specialiseParam ζ f) := by
  induction f using LaurentPolynomial.induction_on' with
  | add a b ha hb => simp only [map_add, ha, hb]
  | C_mul_T i r =>
    rw [seqScaleVar_C_mul_T, specialiseParam_C_mul_T, specialiseParam_C_mul_T, seqScaleVar_C_mul_T,
      map_mul, ← map_zpow]
    rfl

/-- Scaling `X` keeps a Laurent polynomial nonzero. -/
theorem seqScaleVar_ne_zero {K : Type*} [CommRing K] (u : Kˣ) {f : K[T;T⁻¹]} (hf : f ≠ 0) :
    seqScaleVar u f ≠ 0 := fun h => hf <| by
  have hinv : ∀ a : K[T;T⁻¹], seqScaleVar u⁻¹ (seqScaleVar u a) = a := fun a => by
    induction a using LaurentPolynomial.induction_on' with
    | add a b ha hb => simp only [map_add, ha, hb]
    | C_mul_T i r =>
      rw [seqScaleVar_C_mul_T, seqScaleVar_C_mul_T, mul_assoc r, ← Units.val_mul, ← mul_zpow,
        mul_inv_cancel, one_zpow, Units.val_one, mul_one]
  rw [← hinv f, h, map_zero]

/-- A polynomial in `T + T⁻¹` over `ℂ` vanishes only if it is zero. -/
theorem eq_zero_of_aeval_T_add {p : Polynomial ℂ}
    (h : Polynomial.aeval (T 1 + T (-1) : ℂ[T;T⁻¹]) p = 0) : p = 0 := by
  refine Polynomial.eq_zero_of_infinite_isRoot p (Set.infinite_univ.mono fun w _ => ?_)
  obtain ⟨ξ, hξ⟩ := IsAlgClosed.exists_eq_mul_self (w ^ 2 / 4 - 1 : ℂ)
  have h0 : w / 2 + ξ ≠ 0 := fun h0 => by
    have h1 : ξ = -(w / 2) := by linear_combination h0
    rw [h1] at hξ
    have : (1 : ℂ) = 0 := by linear_combination -hξ
    norm_num at this
  have hw : (w / 2 + ξ) + (w / 2 + ξ)⁻¹ = w := by
    have : (w / 2 + ξ)⁻¹ = w / 2 - ξ := inv_eq_of_mul_eq_one_right (by linear_combination hξ)
    rw [this]
    ring
  have h1 := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℂ) (Units.mk0 _ h0)) h
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂, map_zero] at h1
  rw [Set.mem_ofPred_eq, Polynomial.IsRoot, ← hw, ← h1]
  rw [show (LaurentPolynomial.eval₂ (RingHom.id ℂ) (Units.mk0 _ h0)).comp (algebraMap ℂ ℂ[T;T⁻¹]) =
      RingHom.id ℂ from RingHom.ext fun a => by
    rw [RingHom.comp_apply, ← LaurentPolynomial.C_eq_algebraMap, LaurentPolynomial.eval₂_C],
    map_add, LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_T, Polynomial.eval₂_id]
  simp

/-- A non-zero element of `ℂ[t, t⁻¹]` divides a product of factors `t - ζ`. -/
theorem exists_list_prod_eq {h : ℂ[T;T⁻¹]} (hh : h ≠ 0) :
    ∃ l : List ℂˣ, h ∣ (l.map fun ζ : ℂˣ => (T 1 - C (ζ : ℂ) : ℂ[T;T⁻¹])).prod := by
  obtain ⟨N, P, hP⟩ := h.exists_T_pow
  have hP0 : P ≠ 0 := fun h0 => hh <| by
    rw [h0, map_zero] at hP
    exact (LaurentPolynomial.isUnit_T _).mul_left_eq_zero.1 hP.symm
  have hdvd : ∀ m : Multiset ℂ, ∃ l : List ℂˣ,
      Polynomial.toLaurent (m.map fun a => Polynomial.X - Polynomial.C a).prod ∣
        (l.map fun ζ : ℂˣ => (T 1 - C (ζ : ℂ) : ℂ[T;T⁻¹])).prod := fun m => by
    induction m using Multiset.induction_on with
    | empty => exact ⟨[], by simp⟩
    | cons a m ih =>
      obtain ⟨l, hl⟩ := ih
      by_cases ha : a = 0
      · refine ⟨l, ?_⟩
        rw [Multiset.map_cons, Multiset.prod_cons, map_mul, ha, map_zero, sub_zero,
          Polynomial.toLaurent_X]
        exact (LaurentPolynomial.isUnit_T _).mul_left_dvd.2 hl
      · refine ⟨Units.mk0 a ha :: l, ?_⟩
        rw [Multiset.map_cons, Multiset.prod_cons, map_mul, List.map_cons, List.prod_cons, map_sub,
          Polynomial.toLaurent_X, Polynomial.toLaurent_C, Units.val_mk0]
        exact mul_dvd_mul_left _ hl
  obtain ⟨l, hl⟩ := hdvd P.roots
  refine ⟨l, Dvd.dvd.trans ?_ hl⟩
  have hlc : IsUnit (Polynomial.toLaurent (Polynomial.C P.leadingCoeff)) := by
    rw [Polynomial.toLaurent_C]
    exact (isUnit_iff_ne_zero.2 (Polynomial.leadingCoeff_ne_zero.2 hP0)).map C
  rw [← (IsAlgClosed.splits P).eq_prod_roots.symm.trans (Eq.refl P)] at hP
  rw [map_mul] at hP
  exact (hlc.dvd_mul_left).1 ⟨T N, hP⟩

variable {F : Type*} [Field F] [Algebra ℂ[T;T⁻¹] F] [IsFractionRing ℂ[T;T⁻¹] F]
  (t : ℂ[T;T⁻¹]ˣ) (ht : (t : ℂ[T;T⁻¹]) = T 1)

/-- The invariant Laurent polynomial of a polynomial in `T + T⁻¹`. -/
noncomputable abbrev inX (c : Polynomial ℂ[T;T⁻¹]) : ℂ[T;T⁻¹][T;T⁻¹] :=
  Polynomial.aeval (T 1 + T (-1)) c

/-- The data of a lattice: invariant sequences stable under the symmetrised monomials, containing
the coloured Jones function, spanned by three elements over the polynomials in `X + X⁻¹`. -/
structure IsLattice (L : Submodule ℂ[T;T⁻¹] (ℤ → F)) (l : Fin 3 → ℤ → F) : Prop where
  fixed : ∀ v ∈ L, (seqRep F t).s v = v
  symm_mem : ∀ i k, ∀ v ∈ L, (seqRep F t).symm i k v ∈ L
  empty_mem : empty (param F t) ∈ L
  gen_mem : ∀ j, l j ∈ L
  span : ∀ v ∈ L, ∃ c : Fin 3 → Polynomial ℂ[T;T⁻¹],
    v = ∑ j, seqEval F t (inX (c j)) * l j

omit [IsFractionRing ℂ[T;T⁻¹] F] in
/-- A constant multiplies sequences as a scalar. -/
theorem seqEval_C_mul (x : ℂ[T;T⁻¹]) (w : ℤ → F) : seqEval F t (C x) * w = x • w :=
  funext fun n => by simp [seqEval_C, Algebra.smul_def]

omit [IsFractionRing ℂ[T;T⁻¹] F] in
/-- A power of `X` acts as the monomial. -/
theorem seqEval_T_mul (i : ℤ) (w : ℤ → F) :
    seqEval F t (T i) * w = (seqRep F t).mono i 0 w :=
  funext fun n => by simp [seqRep_mono_apply, seqEval_T]

omit [IsFractionRing ℂ[T;T⁻¹] F] in
/-- The lift is closed under multiplication by Laurent polynomials in `X`. -/
theorem mul_mem_lift (L : Submodule ℂ[T;T⁻¹] (ℤ → F)) (f : ℂ[T;T⁻¹][T;T⁻¹]) {w : ℤ → F}
    (hw : w ∈ (seqRep F t).lift L) : seqEval F t f * w ∈ (seqRep F t).lift L := by
  induction f using LaurentPolynomial.induction_on' with
  | add f f' hf hf' => rw [map_add, add_mul]; exact Submodule.add_mem _ hf hf'
  | C_mul_T i r =>
    rw [map_mul, mul_assoc, seqEval_T_mul, seqEval_C_mul]
    exact Submodule.smul_mem _ r ((seqRep F t).mono_mem_lift hw i 0)

/-- Sequences have no torsion over the Laurent polynomials in the parameter. -/
theorem eq_zero_of_smul_eq_zero {x : ℂ[T;T⁻¹]} (hx : x ≠ 0) {v : ℤ → F} (hv : x • v = 0) :
    v = 0 := funext fun n => by
  have h5 : algebraMap ℂ[T;T⁻¹] F x * v n = 0 := by
    simpa [Algebra.smul_def] using congrFun hv n
  exact (mul_eq_zero.1 h5).resolve_left
    ((map_ne_zero_iff _ (IsFractionRing.injective ℂ[T;T⁻¹] F)).2 hx)

/-- The Laurent polynomial `T - ζ` is nonzero. -/
theorem T_one_sub_C_ne_zero (ζ : ℂˣ) : (T 1 - C (ζ : ℂ) : ℂ[T;T⁻¹]) ≠ 0 := fun h => by
  have h5 := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℂ) (Units.mk0 ((ζ : ℂ) * 2)
    (mul_ne_zero ζ.ne_zero two_ne_zero))) h
  rw [map_sub, LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_C, map_zero] at h5
  simp at h5
  exact ζ.ne_zero (by linear_combination h5)

variable {t} {L : Submodule ℂ[T;T⁻¹] (ℤ → F)} {l : Fin 3 → ℤ → F}

omit [IsFractionRing ℂ[T;T⁻¹] F] in
/-- A lattice is stable under the polynomials in `X + X⁻¹`. -/
theorem IsLattice.inX_mul_mem (h : IsLattice t L l) (c : Polynomial ℂ[T;T⁻¹]) {v : ℤ → F}
    (hv : v ∈ L) : seqEval F t (inX c) * v ∈ L := by
  induction c using Polynomial.induction_on generalizing v with
  | C a =>
    rw [inX, Polynomial.aeval_C, ← LaurentPolynomial.C_eq_algebraMap, seqEval_C_mul]
    exact L.smul_mem a hv
  | add P P' hP hP' =>
    rw [inX, map_add, map_add, add_mul]
    exact L.add_mem (hP hv) (hP' hv)
  | monomial n a hn =>
    rw [pow_succ, ← mul_assoc, inX, map_mul (Polynomial.aeval _), Polynomial.aeval_X, map_mul,
      mul_assoc, show seqEval F t (T 1 + T (-1)) * v = (seqRep F t).symm 1 0 v by
        rw [map_add, add_mul, seqEval_T_mul, seqEval_T_mul]; rfl]
    exact hn (h.symm_mem 1 0 v hv)

include ht

/-- The generators are moved into the combinations of the three sequences by a non-zero Laurent
polynomial, and are independent over the Laurent polynomials in `X`. -/
theorem IsLattice.exists_det (h : IsLattice t L l) :
    (∃ D : ℂ[T;T⁻¹][T;T⁻¹], D ≠ 0 ∧
      ∀ j, seqEval F t D * l j ∈ LinearMap.range (combination F t)) ∧
    ∀ z : Fin 3 → ℂ[T;T⁻¹][T;T⁻¹], ∑ j, seqEval F t (z j) * l j = 0 → z = 0 := by
  have hQ := param_zpow_ne_one (F := F) t ht
  let e3 : Fin 3 → ℤ → F := ![empty (param F t), (seqRep F t).symm 0 1 (empty (param F t)),
    (seqRep F t).symm 1 1 (empty (param F t))]
  have he3 : ∀ i, e3 i ∈ L := fun i => by
    fin_cases i
    exacts [h.empty_mem, h.symm_mem 0 1 _ h.empty_mem, h.symm_mem 1 1 _ h.empty_mem]
  have hAe3 : ∀ i, e3 i ∈ LinearMap.range (combination F t) := fun i => by
    fin_cases i
    · exact basisSeq_mem t 1
    · exact Submodule.add_mem _ (mono_mem_range hQ 0 1 (basisSeq_mem t 1))
        (mono_mem_range hQ (-0) (-1) (basisSeq_mem t 1))
    · exact Submodule.add_mem _ (mono_mem_range hQ 1 1 (basisSeq_mem t 1))
        (mono_mem_range hQ (-1) (-1) (basisSeq_mem t 1))
  choose c hc using fun i => h.span _ (he3 i)
  let Cm : Matrix (Fin 3) (Fin 3) ℂ[T;T⁻¹][T;T⁻¹] := fun i j => inX (c i j)
  have hC : ∀ i j, inX (c i j) = Cm i j := fun i j => rfl
  simp only [hC] at hc
  clear_value Cm
  clear hC
  have he : ∀ z : Fin 3 → ℂ[T;T⁻¹][T;T⁻¹], ∑ i, seqEval F t (z i) * e3 i = 0 → z = 0 :=
    fun z hz => eq_zero_of_symm_relation t ht (F := F)
      (by simpa [Fin.sum_univ_three, e3] using hz)
  clear_value e3
  have hdet : Cm.det ≠ 0 := fun h0 => by
    obtain ⟨z, hz, hzC⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    refine hz (he z ?_)
    simp only [hc, Finset.mul_sum, ← mul_assoc, ← map_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.sum_mul, ← map_sum, show ∑ i, z i * Cm i j = 0 from congrFun hzC j, map_zero,
      zero_mul]
  have hadj : ∀ j, seqEval F t Cm.det * l j = ∑ i, seqEval F t (Cm.adjugate j i) * e3 i := by
    intro j
    simp only [hc, Finset.mul_sum, ← mul_assoc, ← map_mul]
    rw [Finset.sum_comm, Finset.sum_eq_single j]
    · rw [← Finset.sum_mul, ← map_sum, show ∑ i, Cm.adjugate j i * Cm i j = Cm.det from
        (congrFun (congrFun Cm.adjugate_mul j) j).trans (by simp)]
    · intro k _ hk
      rw [← Finset.sum_mul, ← map_sum, show ∑ i, Cm.adjugate j i * Cm i k = 0 from
        (congrFun (congrFun Cm.adjugate_mul j) k).trans (by simp [Matrix.one_apply_ne hk.symm]),
        map_zero, zero_mul]
    · simp
  refine ⟨⟨Cm.det, hdet, fun j => hadj j ▸ Submodule.sum_mem _ fun i _ =>
    mul_mem_range t _ (hAe3 i)⟩, fun z hz => ?_⟩
  have h5 : ∑ i, seqEval F t (∑ j, z j * Cm.adjugate j i) * e3 i = 0 := by
    simp only [map_sum, map_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum, ← hadj]
    simp only [mul_left_comm (seqEval F t (z _)), ← Finset.mul_sum, hz, mul_zero]
  have h7 : Matrix.vecMul (Matrix.vecMul z Cm.adjugate) Cm = 0 := by
    rw [show Matrix.vecMul z Cm.adjugate = 0 from he _ h5, Matrix.zero_vecMul]
  rw [Matrix.vecMul_vecMul, Cm.adjugate_mul, Matrix.vecMul_smul, Matrix.vecMul_one] at h7
  funext j
  exact (mul_eq_zero.1 (congrFun h7 j)).resolve_left hdet

/-- A constant moves the lift into the integral combinations. -/
theorem IsLattice.exists_smul_mem_combination (h : IsLattice t L l) :
    ∃ r : ℂ[T;T⁻¹], r ≠ 0 ∧
      ∀ w ∈ (seqRep F t).lift L, r • w ∈ LinearMap.range (combination F t) := by
  have hQ := param_zpow_ne_one (F := F) t ht
  obtain ⟨⟨D, hD0, hD⟩, -⟩ := h.exists_det ht
  let lmap : ℂ[T;T⁻¹][T;T⁻¹] →+* F[T;T⁻¹] := LaurentPolynomial.eval₂
    (LaurentPolynomial.C.comp (algebraMap ℂ[T;T⁻¹] F))
    (LaurentPolynomial.isUnit_T (R := F) 1).unit
  have hlmap : ∀ f, seqEval F (param F t) (lmap f) = seqEval F t f := fun f => by
    induction f using LaurentPolynomial.induction_on' with
    | add a b ha hb => simp only [map_add, ha, hb]
    | C_mul_T i r =>
      funext n
      simp [lmap, seqEval_C, seqEval_T, seqPoint_param, val_unit_T_zpow]
  have hlA : ∀ j, l j ∈ LinearMap.range (combination F (param F t)) := by
    refine mem_range_of_killed hQ l (fun j => ?_) fun j => ⟨lmap D, fun h0 => hD0 ?_, ?_⟩
    · obtain ⟨d, hd⟩ := h.span _ (h.symm_mem 0 1 _ (h.gen_mem j))
      refine ⟨fun i => lmap (inX (d i)), ?_⟩
      simp only [hlmap]
      rw [← hd]
      funext n
      simp [seqRep_symm_apply, seqPoint_param]
    · have h1 : combination F t (fun i => D * (Pi.single 1 1 : Fin 3 → ℂ[T;T⁻¹][T;T⁻¹]) i) = 0 := by
        rw [← seqEval_mul_combination, ← hlmap D, h0, map_zero, zero_mul]
      simpa using congrFun ((injective_iff_map_eq_zero _).1 (combination_injective t ht) _ h1) 1
    · obtain ⟨g, hg⟩ := hD j
      refine ⟨fun i => lmap (g i), ?_⟩
      rw [hlmap, ← hg, combination_apply, combination_apply, param_self, hlmap, hlmap, hlmap]
  choose r hr0 hr using fun j => exists_smul_eq_combination t (hlA j)
  let ρ0 : ℂ[T;T⁻¹] := r 0 * r 1 * r 2
  have hLA : ∀ v ∈ L, ρ0 • v ∈ LinearMap.range (combination F t) := fun v hv => by
    obtain ⟨d, rfl⟩ := h.span v hv
    rw [Finset.smul_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [← mul_smul_comm]
    refine mul_mem_range t _ ?_
    have hdvd : r j ∣ ρ0 := by
      fin_cases j
      · exact ⟨r 1 * r 2, by simp [ρ0]; ring⟩
      · exact ⟨r 0 * r 2, by simp [ρ0]; ring⟩
      · exact ⟨r 0 * r 1, by simp [ρ0]; ring⟩
    obtain ⟨k, hk⟩ := hdvd
    rw [hk, mul_comm, mul_smul]
    exact Submodule.smul_mem _ k (hr j)
  refine ⟨ρ0 * ((t : ℂ[T;T⁻¹]) ^ 4 - 1),
    mul_ne_zero (mul_ne_zero (mul_ne_zero (hr0 0) (hr0 1)) (hr0 2)) fun h0 =>
      pow_four_sub_one_ne_zero hQ (by
        have := congrArg (algebraMap ℂ[T;T⁻¹] F) h0
        simpa [param] using this), fun w hw => ?_⟩
  rw [mul_smul, (seqRep F t).pow_four_sub_one_smul w, smul_add, smul_sub, smul_sub,
    smul_comm ρ0 ((t : ℂ[T;T⁻¹]) ^ 2)]
  have hmem : ∀ i k i' k', ρ0 • (seqRep F t).mono i' k' ((seqRep F t).e ((seqRep F t).mono i k w)) ∈
      LinearMap.range (combination F t) := fun i k i' k' => by
    rw [← map_smul]
    exact mono_mem_range hQ i' k' (hLA _ ((seqRep F t).mem_lift.1 hw i k))
  have h00 := hmem 0 0 2 0
  rw [TorusRep.mono_zero_zero_apply] at h00
  exact Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ h00 (hmem _ _ 1 0))
    (hmem _ _ 2 1)) (Submodule.smul_mem _ _ (hmem _ _ 1 1))

/-- A constant moves the three sequences into the lift. -/
theorem IsLattice.exists_smul_basisSeq_mem (h : IsLattice t L l) :
    ∃ r : ℂ[T;T⁻¹], r ≠ 0 ∧ ∀ j, r • basisSeq F t j ∈ (seqRep F t).lift L := by
  have hQ := param_zpow_ne_one (F := F) t ht
  have : CharZero F := charZero_of_injective_ringHom
    ((algebraMap ℂ[T;T⁻¹] F).comp LaurentPolynomial.C).injective
  let ρ := seqRep F t
  let WF : Submodule F (ℤ → F) :=
    Submodule.span F {w | ∃ i k, ∃ v ∈ L, ρ.mono i k v = w}
  have hWmono : ∀ i k, ∀ w ∈ WF, (seqRep F (param F t)).mono i k w ∈ WF := fun i k w hw => by
    have hle : WF ≤ WF.comap ((seqRep F (param F t)).mono i k) := by
      rw [Submodule.span_le]
      rintro _ ⟨i', k', v, hv, rfl⟩
      show (seqRep F (param F t)).mono i k (ρ.mono i' k' v) ∈ WF
      rw [show (seqRep F (param F t)).mono i k (ρ.mono i' k' v) = ρ.mono i k (ρ.mono i' k' v) from
        funext fun n => by simp [ρ, seqRep_mono_apply, seqPoint_param], ρ.mono_mono_apply,
        ← algebraMap_smul F]
      exact WF.smul_mem _ (Submodule.subset_span ⟨_, _, v, hv, rfl⟩)
    exact hle hw
  have hWs : ∀ w ∈ WF, (seqRep F (param F t)).s w ∈ WF := fun w hw => by
    have hle : WF ≤ WF.comap (seqRep F (param F t)).s := by
      rw [Submodule.span_le]
      rintro _ ⟨i', k', v, hv, rfl⟩
      show ρ.s (ρ.mono i' k' v) ∈ WF
      rw [ρ.s_mono_apply, h.fixed v hv]
      exact Submodule.subset_span ⟨_, _, v, hv, rfl⟩
    exact hle hw
  have hpu : empty (param F t) ∈ WF :=
    Submodule.subset_span ⟨0, 0, _, h.empty_mem, ρ.mono_zero_zero_apply _⟩
  have hclear : ∀ w ∈ WF, ∃ a : ℂ[T;T⁻¹], a ≠ 0 ∧ a • w ∈ ρ.lift L := fun w hw => by
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨i, k, v, hv, rfl⟩ := hw
      exact ⟨1, one_ne_zero, by
        rw [one_smul]; exact ρ.mono_mem_lift (ρ.le_lift h.fixed h.symm_mem hv) i k⟩
    | zero => exact ⟨1, one_ne_zero, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, hax⟩ := hx
      obtain ⟨b, hb, hby⟩ := hy
      refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
      rw [smul_add]
      refine Submodule.add_mem _ ?_ ?_
      · rw [mul_comm, mul_smul]
        exact Submodule.smul_mem _ b hax
      · rw [mul_smul]
        exact Submodule.smul_mem _ a hby
    | smul x w _ hx =>
      obtain ⟨a, ha, hax⟩ := hx
      obtain ⟨n, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := ℂ[T;T⁻¹]) x
      refine ⟨d * a, mul_ne_zero (nonZeroDivisors.ne_zero hd) ha, ?_⟩
      have e : (d * a) • ((algebraMap ℂ[T;T⁻¹] F n / algebraMap ℂ[T;T⁻¹] F d) • w) =
          n • (a • w) := by
        have hd1 : algebraMap ℂ[T;T⁻¹] F d ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective ℂ[T;T⁻¹] F)).2 (nonZeroDivisors.ne_zero hd)
        funext m
        simp only [Pi.smul_apply, smul_eq_mul]
        simp only [Algebra.smul_def, map_mul]
        field_simp
      rw [e]
      exact Submodule.smul_mem _ n hax
  have hbF : ∀ j, basisSeq F t j ∈ LinearMap.range (combination F (param F t)) := fun j => by
    rw [show basisSeq F t j = basisSeq F (param F t) j by simp only [basisSeq, param_self]]
    exact basisSeq_mem (param F t) j
  choose a ha0 ha using fun j => hclear _ (range_le_of_empty_mem hQ hWmono hWs hpu (hbF j))
  refine ⟨a 0 * a 1 * a 2, mul_ne_zero (mul_ne_zero (ha0 0) (ha0 1)) (ha0 2), fun j => ?_⟩
  have hdvd : a j ∣ a 0 * a 1 * a 2 := by
    fin_cases j
    · exact ⟨a 1 * a 2, by simp; ring⟩
    · exact ⟨a 0 * a 2, by simp; ring⟩
    · exact ⟨a 0 * a 1, by simp; ring⟩
  obtain ⟨k, hk⟩ := hdvd
  rw [hk, mul_comm, mul_smul]
  exact Submodule.smul_mem _ k (ha j)

/-- The lift is saturated at `t - ζ`. -/
theorem IsLattice.saturated (h : IsLattice t L l) (ζ : ℂˣ) {f : ℂ[T;T⁻¹][T;T⁻¹]}
    (hf : specialiseParam ζ f ≠ 0) {m m' : ℤ → F} (hm : m ∈ (seqRep F t).lift L)
    (hm' : m' ∈ (seqRep F t).lift L)
    (hfm : seqEval F t f * m = (T 1 - C (ζ : ℂ) : ℂ[T;T⁻¹]) • m') :
    ∃ m₀ ∈ (seqRep F t).lift L, m = (T 1 - C (ζ : ℂ) : ℂ[T;T⁻¹]) • m₀ := by
  let ρ := seqRep F t
  let P : ℂ[T;T⁻¹] := T 1 - C (ζ : ℂ)
  have hP : P ≠ 0 := T_one_sub_C_ne_zero ζ
  have hτ : algebraMap ℂ[T;T⁻¹] F P ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ℂ[T;T⁻¹] F)).2 hP
  let m'' : ℤ → F := fun n => (algebraMap ℂ[T;T⁻¹] F P)⁻¹ * m n
  have hm'' : P • m'' = m := funext fun n => by
    simp [m'', Algebra.smul_def, mul_inv_cancel_left₀ hτ]
  clear_value m''
  have hfm'' : seqEval F t f * m'' = m' := by
    refine sub_eq_zero.1 (eq_zero_of_smul_eq_zero hP ?_)
    rw [smul_sub, ← mul_smul_comm, hm'', hfm, sub_self]
  refine ⟨m'', ρ.mem_lift.2 fun i k => ?_, hm''.symm⟩
  let f' := seqScaleVar (t ^ (-2 * k)) f
  let N : ℂ[T;T⁻¹][T;T⁻¹] := LaurentPolynomial.invert f' * f'
  have hN : specialiseParam ζ N ≠ 0 := by
    simp only [N, f', map_mul, specialiseParam_invert, specialiseParam_seqScaleVar]
    exact mul_ne_zero (fun h => seqScaleVar_ne_zero _ hf
      (LaurentPolynomial.invert.injective (h.trans (map_zero _).symm))) (seqScaleVar_ne_zero _ hf)
  let w0 := ρ.e (ρ.mono i k m'')
  have hPw : P • w0 ∈ L := by
    rw [← map_smul, ← map_smul, hm'']
    exact ρ.mem_lift.1 hm i k
  have hNw : seqEval F t N * w0 ∈ L := by
    have h8 : seqEval F t N * w0 = ρ.e (seqEval F t (LaurentPolynomial.invert f') *
        ρ.mono i k m') := by
      rw [← hfm'']
      simp only [ρ, w0, seqRep_mono_mul, TorusRep.e_apply, seqRep_s_mul, N, f', map_mul,
        mul_add, mul_assoc, mul_left_comm (seqEval F t (seqScaleVar _ _)),
        show LaurentPolynomial.invert (LaurentPolynomial.invert (seqScaleVar (t ^ (-2 * k)) f)) =
          seqScaleVar (t ^ (-2 * k)) f from LaurentPolynomial.involutive_invert _]
    rw [h8]
    exact ρ.e_mem_of_mem_lift (mul_mem_lift t L _ (ρ.mono_mem_lift hm' i k))
  obtain ⟨cc, hcc⟩ := h.span _ hPw
  obtain ⟨dd, hdd⟩ := h.span _ hNw
  have hND : (fun j => N * inX (cc j) - C P * inX (dd j)) = 0 := (h.exists_det ht).2 _ <| by
    simp only [map_sub, map_mul, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum,
      ← hcc, seqEval_C_mul, mul_smul_comm]
    simp only [hdd, Finset.smul_sum, smul_mul_assoc, sub_self]
  have hP0 : specialiseParam ζ (C P) = 0 := by
    have := specialiseParam_C_mul_T ζ P 0
    simp only [LaurentPolynomial.T_zero, mul_one] at this
    rw [this]
    simp [P]
  have hdvd : ∀ j, ∃ c' : Polynomial ℂ[T;T⁻¹], cc j = Polynomial.C P * c' := fun j => by
    have h9 := congrArg (specialiseParam ζ) (congrFun hND j)
    simp only [map_sub, map_mul, hP0, zero_mul, sub_zero, Pi.zero_apply, map_zero, mul_eq_zero,
      hN, false_or] at h9
    have h10 : (cc j).map (LaurentPolynomial.eval₂ (RingHom.id ℂ) ζ) = 0 := by
      refine eq_zero_of_aeval_T_add (Eq.trans ?_ h9)
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, inX, Polynomial.aeval_def,
        Polynomial.hom_eval₂]
      congr 1
      · refine RingHom.ext fun a => ?_
        have := specialiseParam_C_mul_T ζ a 0
        simp only [LaurentPolynomial.T_zero, mul_one] at this
        simpa [← LaurentPolynomial.C_eq_algebraMap] using this.symm
      · have e1 := specialiseParam_C_mul_T ζ 1 1
        have e2 := specialiseParam_C_mul_T ζ 1 (-1)
        simp only [map_one, one_mul] at e1 e2
        rw [map_add, e1, e2]
    refine ((Polynomial.C_dvd_iff_dvd_coeff _ _).2 fun k => ?_)
    have h11 := congrArg (fun Q => Polynomial.coeff Q k) h10
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at h11
    obtain ⟨y, hy⟩ := exists_eq_section_add ζ (C ((cc j).coeff k))
    have e0 : specialiseParam ζ (C ((cc j).coeff k)) = 0 := by
      have := specialiseParam_C_mul_T ζ ((cc j).coeff k) 0
      simp only [LaurentPolynomial.T_zero, mul_one, h11, map_zero] at this
      exact this
    rw [e0, map_zero, zero_add] at hy
    have h12 := congrArg (fun x : ℂ[T;T⁻¹][T;T⁻¹] => x.coeff 0) hy
    refine ⟨y.coeff 0, ?_⟩
    rw [← LaurentPolynomial.single_eq_C, ← LaurentPolynomial.single_eq_C,
      AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff 0 (fun _ _ => by omega)] at h12
    simpa using h12
  choose c' hc' using hdvd
  have hw0 : w0 = ∑ j, seqEval F t (inX (c' j)) * l j := by
    refine sub_eq_zero.1 (eq_zero_of_smul_eq_zero hP ?_)
    rw [smul_sub, hcc, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hc', inX, map_mul, Polynomial.aeval_C, ← LaurentPolynomial.C_eq_algebraMap, map_mul,
      mul_assoc, seqEval_C_mul, sub_self]
  show w0 ∈ L
  rw [hw0]
  exact L.sum_mem fun j _ => h.inX_mul_mem _ (h.gen_mem j)

/-- **The lattice theorem.** -/
theorem IsLattice.exists_basis_lift (h : IsLattice t L l) :
    ∃ b : Fin 3 → ℤ → F,
      (∀ g : Fin 3 → ℂ[T;T⁻¹][T;T⁻¹], ∑ j, seqEval F t (g j) * b j = 0 → g = 0) ∧
      (∀ w, w ∈ (seqRep F t).lift L ↔
        ∃ g : Fin 3 → ℂ[T;T⁻¹][T;T⁻¹], ∑ j, seqEval F t (g j) * b j = w) ∧
      ∀ w ∈ (seqRep F t).lift L, ∃ d ∈ (seqRep F t).lift L,
        seqEval F t (1 - C ((t : ℂ[T;T⁻¹]) ^ 2) * T 2) * d =
          w - (seqRep F t).s ((seqRep F t).mono 0 1 w) := by
  have hQ := param_zpow_ne_one (F := F) t ht
  obtain ⟨h1, hh1, hMA⟩ := h.exists_smul_mem_combination ht
  obtain ⟨r2, hr2, hb0⟩ := h.exists_smul_basisSeq_mem ht
  let _ : Module ℂ[T;T⁻¹][T;T⁻¹] (ℤ → F) := Module.compHom _ (seqEval F t)
  have hsm : ∀ (f : ℂ[T;T⁻¹][T;T⁻¹]) (w : ℤ → F), f • w = seqEval F t f * w := fun _ _ => rfl
  let MS : Submodule ℂ[T;T⁻¹][T;T⁻¹] (ℤ → F) :=
    { carrier := (seqRep F t).lift L
      add_mem' := fun ha hb => Submodule.add_mem _ ha hb
      zero_mem' := Submodule.zero_mem _
      smul_mem' := fun f w hw => mul_mem_lift t L f hw }
  have : IsPrincipalIdealRing ℂ[T;T⁻¹] := Skein.isPrincipalIdealRing_laurentPolynomial ℂ
  let p : ℂˣ → ℂ[T;T⁻¹][T;T⁻¹] := fun ζ => C (T 1 - C (ζ : ℂ))
  have hps : ∀ ζ (v : ℤ → F), p ζ • v = (T 1 - C (ζ : ℂ) : ℂ[T;T⁻¹]) • v :=
    fun ζ v => seqEval_C_mul t _ v
  have hh : r2 * h1 ≠ 0 := mul_ne_zero hr2 hh1
  obtain ⟨ls, hls⟩ := exists_list_prod_eq hh
  have hindb : LinearIndependent ℂ[T;T⁻¹][T;T⁻¹] fun j => r2 • basisSeq F t j := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have h5 : r2 • combination F t g = 0 := by
      rw [← hg]
      show r2 • (∑ j, seqEval F t (g j) * basisSeq F t j) =
        ∑ j, seqEval F t (g j) * (r2 • basisSeq F t j)
      simp only [Finset.smul_sum, mul_smul_comm]
    exact congrFun ((injective_iff_map_eq_zero _).1 (combination_injective t ht) _
      (eq_zero_of_smul_eq_zero hr2 h5)) j
  have hspanA : ∀ w ∈ LinearMap.range (combination F t),
      r2 • w ∈ Submodule.span ℂ[T;T⁻¹][T;T⁻¹] (Set.range fun j => r2 • basisSeq F t j) := by
    rintro _ ⟨g, rfl⟩
    show r2 • (∑ j, seqEval F t (g j) * basisSeq F t j) ∈ _
    rw [Finset.smul_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [← mul_smul_comm, ← hsm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨b, hb, hbM⟩ := exists_basis_of_saturated MS p specialiseParam paramSection
    specialiseParam_paramSection exists_eq_section_add
    (fun ζ v hv => eq_zero_of_smul_eq_zero (T_one_sub_C_ne_zero ζ) ((hps ζ v).symm.trans hv))
    (fun ζ f hf m hm ⟨m', hm', e⟩ => by
      obtain ⟨m₀, hm₀, e₀⟩ := h.saturated ht ζ hf hm hm' (e.trans (hps ζ m'))
      exact ⟨m₀, hm₀, e₀.trans (hps ζ m₀).symm⟩)
    ls (fun j => r2 • basisSeq F t j) hindb hb0 fun m hm => by
      obtain ⟨k, hk⟩ := hls
      have hprod : (ls.map p).prod = C (r2 * h1) * C k := by
        rw [← map_mul, ← hk, map_list_prod, List.map_map]
        rfl
      rw [hprod, mul_comm, mul_smul, hsm (C (r2 * h1)), seqEval_C_mul, mul_smul]
      exact Submodule.smul_mem _ _ (hspanA _ (hMA m hm))
  refine ⟨b, fun g hg => funext (Fintype.linearIndependent_iff.1 hb g hg), fun w => ?_,
    fun w hw => ?_⟩
  · have h5 : w ∈ MS ↔ w ∈ Submodule.span ℂ[T;T⁻¹][T;T⁻¹] (Set.range b) := by rw [hbM]
    exact h5.trans (Submodule.mem_span_range_iff_exists_fun _)
  obtain ⟨g, hg⟩ := hMA w hw
  obtain ⟨d, hd⟩ := exists_one_sub_sY hQ g
  rw [hg] at hd
  have hm1 : w - (seqRep F t).s ((seqRep F t).mono 0 1 w) ∈ MS :=
    Submodule.sub_mem _ hw (TorusRep.s_mem_lift _ (TorusRep.mono_mem_lift _ hw 0 1))
  have hd1 : r2 • combination F t d ∈ MS :=
    (Submodule.span_le.2 (Set.range_subset_iff.2 hb0) : _ ≤ MS) (hspanA _ ⟨d, rfl⟩)
  rw [← hbM, Submodule.mem_span_range_iff_exists_fun] at hm1 hd1
  obtain ⟨c, hc⟩ := hm1
  obtain ⟨s, hsd⟩ := hd1
  let m : ℂ[T;T⁻¹][T;T⁻¹] := 1 - C ((t : ℂ[T;T⁻¹]) ^ 2) * T 2
  have hcd : ∀ j, m * s j = C (r2 * h1) * c j := fun j => by
    refine sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hb
      (fun j => m * s j - C (r2 * h1) * c j) ?_ j)
    simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hc, hsd]
    rw [hsm m, hsm (C (r2 * h1)), seqEval_C_mul, mul_smul, mul_smul_comm, hd, smul_sub h1,
      map_smul, map_smul, sub_self]
  choose x hx using fun j => C_dvd_of_C_dvd_one_sub_mul ⟨c j, hcd j⟩
  refine ⟨∑ j, x j • b j, ?_, ?_⟩
  · have h5 : ∑ j, x j • b j ∈ MS := by
      rw [← hbM]
      exact (Submodule.mem_span_range_iff_exists_fun _).2 ⟨x, rfl⟩
    exact h5
  show seqEval F t m * (∑ j, x j • b j) = w - (seqRep F t).s ((seqRep F t).mono 0 1 w)
  rw [← hsm, ← hc, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul]
  congr 1
  refine mul_left_cancel₀ (a := (C (r2 * h1) : ℂ[T;T⁻¹][T;T⁻¹])) (fun h => hh ?_) ?_
  · have := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℂ[T;T⁻¹]) 1) h
    rwa [LaurentPolynomial.eval₂_C, map_zero] at this
  · rw [← hcd, hx j]
    ring

omit ht [IsFractionRing ℂ[T;T⁻¹] F] in
/-- The invariant vectors of the lift lie in the lattice. -/
theorem mem_of_mem_lift_of_fixed {w : ℤ → F} (hw : w ∈ (seqRep F t).lift L)
    (hfix : (seqRep F t).s w = w) : w ∈ L := by
  have h2 : (2 : ℂ[T;T⁻¹]) * C (2⁻¹ : ℂ) = 1 := by
    rw [show (2 : ℂ[T;T⁻¹]) = C 2 from (map_ofNat C 2).symm, ← map_mul]
    norm_num
  have h5 : C (2⁻¹ : ℂ) • (seqRep F t).e w ∈ L :=
    L.smul_mem _ ((seqRep F t).e_mem_of_mem_lift hw)
  rwa [TorusRep.e_apply, hfix, ← two_smul ℂ[T;T⁻¹] w, smul_smul, mul_comm, h2, one_smul] at h5

end DAHA.RankOne.FigureEight
