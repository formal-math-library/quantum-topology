/-
The h-adic quantum group in the normalisation of Habiro and Lê.
-/
import Canon.Lemmas.QuantumGroup.HadicPBW.CartanDiagonal
import Canon.Lemmas.QuantumGroup.HadicPBW.TorsionFree
import Canon.Lemmas.QuantumGroup.UhCartanFactor
import Canon.Lemmas.QuantumGroup.UhComp.FormParameter
import Canon.Lemmas.QuantumGroup.UhComp.Relations
import Canon.Lemmas.QuantumGroup.UhExp

/-!
# The h-adic quantum group of Habiro and Lê

Habiro and Lê present the quantum group of a simple Lie algebra by elements `E_α`, `F_α` and
`H_α` with `[H_α, E_β] = (α, β) E_β`. The library's generators `H i` are coroots, and its relation
between `E i` and `F i` avoids a division. This file proves that both presentations agree, and
the properties of the elements `K_λ = exp(h H_λ / 2)` for real combinations `λ` of simple roots,
in the library's form with coefficients in any ring.

## Main definitions

* `Checks.HabiroLe.Relations`: the relations of Habiro and Lê between elements of an algebra.
* `Checks.HabiroLe.form C γ j`: the value `(γ, α_j)` of the invariant form.

## Main results

* `Checks.HabiroLe.relations_gen`, `Checks.HabiroLe.existsUnique_algHom`: the algebra
  `QuantumGroup.UhComp` satisfies these relations and is universal with them among complete
  algebras without `h`-torsion.
* `Checks.HabiroLe.eq_zero_of_X_smul_eq_zero`: it has no `h`-torsion itself.
* `Checks.HabiroLe.rootK_mul_E`: `K_γ E_j = e^{t h (γ, α_j)} E_j K_γ` for every `γ`.
* `Checks.HabiroLe.comul_rootK`: the elements `K_γ` are group-like.
* `Checks.HabiroLe.exists_fundamental`: in finite type there are `ω_i` with rational coefficients
  and `α_j = ∑ i, a_ij ω_i`, whose elements `K̆_i = K_(ω_i)` commute with `E_j` and `F_j` for
  `j ≠ i` and satisfy `K̆_i E_i = q_i E_i K̆_i` and `K̆_i F_i = q_i⁻¹ F_i K̆_i`.
-/

open PowerSeries QuantumGroup

noncomputable section

namespace Checks.HabiroLe

section Presentation

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] {C : CartanDatum I}
  {A : Type*} [Ring A] [Algebra k⟦X⟧ A] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]

/-- The parameter `v_i = exp(h (α_i, α_i) / 4)`. -/
abbrev v (B : C.InvariantForm k) (i : I) : (k⟦X⟧)ˣ :=
  UhB.q k (PowerSeries.C (algebraMap ℚ k 4⁻¹ * B.1 i i))

/-- The relations (49)-(53) of Habiro and Lê between elements `E i`, `F i` and `H i` of a complete
algebra, with `K_i = exp(h H_i / 2)` and without division by `v_i - v_i⁻¹`. -/
structure Relations (B : C.InvariantForm k) (E F H : I → A) : Prop where
  /-- The Cartan generators commute. -/
  H_H (i j : I) : H i * H j = H j * H i
  /-- The weight of `E j`. -/
  H_E (i j : I) : H i * E j - E j * H i = PowerSeries.C (B.1 i j) • E j
  /-- The weight of `F j`. -/
  H_F (i j : I) : H i * F j - F j * H i = -(PowerSeries.C (B.1 i j) • F j)
  /-- The commutator of `E i` and `F i`. -/
  E_F_self (i : I) : ((v B i : k⟦X⟧) - ((v B i)⁻¹ : (k⟦X⟧)ˣ)) • (E i * F i - F i * E i) =
    Hadic.exp k ((X * PowerSeries.C (algebraMap ℚ k 2⁻¹) : k⟦X⟧) • H i) -
      Hadic.exp k (-((X * PowerSeries.C (algebraMap ℚ k 2⁻¹) : k⟦X⟧) • H i))
  /-- Generators of different simple roots commute. -/
  E_F (i j : I) (hij : i ≠ j) : E i * F j = F j * E i
  /-- The quantum Serre relations between the `E i`. -/
  serre_E (i j : I) (hij : i ≠ j) : qSerre k⟦X⟧ (v B i) (C.serreExp i j) (E i) (E j) = 0
  /-- The quantum Serre relations between the `F i`. -/
  serre_F (i j : I) (hij : i ≠ j) : qSerre k⟦X⟧ (v B i) (C.serreExp i j) (F i) (F j) = 0

variable (k) in
/-- In an algebra over the rational numbers the image of one half, times two, is `1`. -/
theorem half_mul_two : algebraMap ℚ k 2⁻¹ * 2 = 1 := by
  rw [← map_ofNat (algebraMap ℚ k) 2, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]

variable (k) in
/-- In an algebra over the rational numbers the image of one quarter is the square of the image of
one half. -/
theorem quarter_eq : algebraMap ℚ k 4⁻¹ = algebraMap ℚ k 2⁻¹ * algebraMap ℚ k 2⁻¹ := by
  rw [← map_mul]
  norm_num

/-- An invariant form has the values `(α_i, α_j) = (α_i, α_i) a_ij / 2`. -/
theorem form_eq (B : C.InvariantForm k) (i j : I) :
    B.1 i j = algebraMap ℚ k 2⁻¹ * B.1 i i * (C.cartan i j : k) := by
  rw [mul_assoc, ← B.2.2.1, ← mul_assoc, half_mul_two, one_mul]

omit [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] in
/-- In an algebra without `h`-torsion `v_i - v_i⁻¹` can be cancelled. -/
theorem eq_of_smul_eq (hA : ∀ x : A, (X : k⟦X⟧) • x = 0 → x = 0) (B : C.InvariantForm k) (i : I)
    {x y : A} (h : ((v B i : k⟦X⟧) - ((v B i)⁻¹ : (k⟦X⟧)ˣ)) • x =
      ((v B i : k⟦X⟧) - ((v B i)⁻¹ : (k⟦X⟧)ˣ)) • y) : x = y := by
  set d : k⟦X⟧ := (v B i : k⟦X⟧) - ((v B i)⁻¹ : (k⟦X⟧)ˣ) with hd
  have h0 : coeff 0 d = 0 := by
    rw [hd, ← UhB.q_neg_eq, map_sub, UhB.q_coeff_zero, UhB.q_coeff_zero, sub_self]
  have h1 : coeff 1 d = algebraMap ℚ k 2⁻¹ * B.1 i i := by
    rw [hd, ← UhB.q_neg_eq, map_sub, UhB.q_coeff_one, UhB.q_coeff_one, map_neg, sub_neg_eq_add,
      constantCoeff_C, ← add_mul, ← map_add]
    norm_num
  obtain ⟨e, he⟩ : (X : k⟦X⟧) ∣ d := by
    rwa [X_dvd_iff, ← coeff_zero_eq_constantCoeff_apply]
  have hu : IsUnit e := by
    rw [he, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply] at h1
    rw [PowerSeries.isUnit_iff_constantCoeff, h1]
    exact ((IsUnit.mk0 _ (inv_ne_zero two_ne_zero)).map _).mul (B.2.2.2 i)
  rw [he, mul_smul, mul_smul, ← sub_eq_zero, ← smul_sub, ← smul_sub] at h
  exact sub_eq_zero.1 ((hu.smul_eq_zero).1 (hA _ h))

/-- The universal property of the presentation of Habiro and Lê among the complete algebras
without `h`-torsion. -/
theorem existsUnique_algHom (hA : ∀ x : A, (X : k⟦X⟧) • x = 0 → x = 0) (B : C.InvariantForm k)
    (E F H : I → A) (h : Relations B E F H) : ∃! φ : UhComp k C B →ₐ[k⟦X⟧] A,
      (∀ i, φ (UhComp.genE k C B i) = E i) ∧ (∀ i, φ (UhComp.genF k C B i) = F i) ∧
        ∀ i, φ (PowerSeries.C (algebraMap ℚ k 2⁻¹ * B.1 i i) • UhComp.genH k C B i) = H i := by
  obtain ⟨u, hu⟩ : ∃ u : I → k, ∀ i, u i * (algebraMap ℚ k 2⁻¹ * B.1 i i) = 1 :=
    ⟨fun i => 2 * ((B.2.2.2 i).unit⁻¹ : kˣ), fun i => by
      rw [mul_comm, mul_mul_mul_comm, half_mul_two, one_mul, IsUnit.mul_val_inv]⟩
  have hB (i j : I) : u i * B.1 i j = C.cartan i j := by
    rw [form_eq B i j, ← mul_assoc, hu, one_mul]
  let h' : I → A := fun i => PowerSeries.C (u i) • H i
  have hh' (i : I) : PowerSeries.C (algebraMap ℚ k 2⁻¹ * B.1 i i) • h' i = H i := by
    rw [smul_smul, ← map_mul, mul_comm, hu, map_one, one_smul]
  have hs (i : I) : (X * PowerSeries.C (algebraMap ℚ k 4⁻¹ * B.1 i i) : k⟦X⟧) • h' i =
      (X * PowerSeries.C (algebraMap ℚ k 2⁻¹) : k⟦X⟧) • H i := by
    rw [smul_smul, mul_assoc, ← map_mul, quarter_eq, mul_assoc (algebraMap ℚ k 2⁻¹), mul_assoc,
      mul_comm _ (u i), hu, mul_one]
  have hrel := UhComp.ofSeries.preEval_eq_zero_of_relations (t := C.formConstant k B) E F h'
    (fun i j => by rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm, h.H_H])
    (fun i j => by
      rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, h.H_E, smul_smul, ← map_mul, hB, map_intCast,
        Int.cast_smul_eq_zsmul])
    (fun i j => by
      rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, h.H_F, smul_neg, smul_smul, ← map_mul, hB,
        map_intCast, Int.cast_smul_eq_zsmul])
    (fun i => eq_of_smul_eq hA B i <| by
      rw [h.E_F_self, CartanDatum.nsmul_family_of_form k C _ B fun _ => rfl, UhB.q_val,
        UhB.q_inv_val, UhB.smul_cartanEval_cartanSeries, ← hs, ← smul_neg, ← UhB.cartanEval_neg_exp,
        UhB.cartanEval_exp_eq_exp, UhB.cartanEval_exp_eq_exp])
    h.E_F (fun i j hij => by
      rw [CartanDatum.q_family_pow k C _ B fun _ => rfl]
      exact h.serre_E i j hij) fun i j hij => by
      rw [CartanDatum.q_family_pow k C _ B fun _ => rfl]
      exact h.serre_F i j hij
  refine ⟨UhComp.ofSeries.lift k C (C.formConstant k B) E F h' hrel,
    ⟨UhComp.ofSeries.lift_E E F h' hrel, UhComp.ofSeries.lift_F E F h' hrel, fun i => ?_⟩,
    fun ψ hψ => UhComp.ofSeries.hom_ext (fun i => ?_) (fun i => ?_) fun i => ?_⟩
  · exact (map_smul _ _ _).trans ((congrArg _ (UhComp.ofSeries.lift_H E F h' hrel i)).trans (hh' i))
  · exact (hψ.1 i).trans (UhComp.ofSeries.lift_E E F h' hrel i).symm
  · exact (hψ.2.1 i).trans (UhComp.ofSeries.lift_F E F h' hrel i).symm
  · refine Eq.trans ?_ (UhComp.ofSeries.lift_H E F h' hrel i).symm
    have := congrArg (PowerSeries.C (u i) • ·) (hψ.2.2 i)
    simp only [map_smul, smul_smul, ← map_mul, hu, map_one, one_smul] at this
    exact this

/-- The generators of the library's algebra satisfy these relations. -/
theorem relations_gen (B : C.InvariantForm k) : Relations B (UhComp.genE k C B)
    (UhComp.genF k C B)
    fun i => PowerSeries.C (algebraMap ℚ k 2⁻¹ * B.1 i i) • UhComp.genH k C B i where
  H_H i j := by
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm]
    exact congrArg _ (UhComp.ofSeries.H_mul_H k C _ i j)
  H_E i j := by
    have h := UhComp.ofSeries.H_mul_E_sub k C (C.formConstant k B) i j
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, form_eq B i j, map_mul _ _ (C.cartan i j : k),
      mul_smul, map_intCast, Int.cast_smul_eq_zsmul]
    exact congrArg _ h
  H_F i j := by
    have h := UhComp.ofSeries.H_mul_F_sub k C (C.formConstant k B) i j
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, form_eq B i j, map_mul _ _ (C.cartan i j : k),
      mul_smul, map_intCast, Int.cast_smul_eq_zsmul, ← smul_neg]
    exact congrArg _ h
  E_F_self i := by
    have h := UhComp.ofSeries.smul_E_mul_F_sub k C (C.formConstant k B) i
    rw [CartanDatum.q_family_pow k C _ B fun _ => rfl, UhComp.ofSeries.K_eq_cartanEval,
      UhComp.ofSeries.K_inv_eq_cartanEval, CartanDatum.nsmul_family_of_form k C _ B fun _ => rfl,
      ← UhB.cartanEval_neg_exp, UhB.cartanEval_exp_eq_exp, UhB.cartanEval_exp_eq_exp,
      smul_neg] at h
    rw [smul_smul, mul_assoc, ← map_mul, ← mul_assoc, ← quarter_eq]
    exact h
  E_F i j hij := UhComp.ofSeries.E_mul_F_of_ne k C _ hij
  serre_E i j hij := by
    have h := UhComp.ofSeries.qSerre_E k C (C.formConstant k B) hij
    rwa [CartanDatum.q_family_pow k C _ B fun _ => rfl] at h
  serre_F i j hij := by
    have h := UhComp.ofSeries.qSerre_F k C (C.formConstant k B) hij
    rwa [CartanDatum.q_family_pow k C _ B fun _ => rfl] at h

/-- Over a field the algebra of a simple Lie algebra has no `h`-torsion. -/
theorem eq_zero_of_X_smul_eq_zero {K : Type*} [Field K] [Algebra ℚ K] [Fintype I]
    (hC : C.IsFiniteType) (B : C.InvariantForm K)
    (hB : ∀ i j, B.1 i j = (C.d i : K) * (C.cartan i j : K)) {x : UhComp K C B}
    (hx : (X : K⟦X⟧) • x = 0) : x = 0 := by
  classical
  have ht : C.formConstant K B = fun _ => PowerSeries.C (algebraMap ℚ K 2⁻¹) :=
    funext (CartanDatum.family_eq_C_of_form_eq K C _ B (fun _ => rfl) _ fun i j => by
      rw [hB, mul_comm 2, half_mul_two, one_mul])
  obtain ⟨w, hw⟩ := hC.exists_isLongestWord
  have key (t : C.Component → K⟦X⟧) (ht : t = fun _ => PowerSeries.C (algebraMap ℚ K 2⁻¹))
      (y : UhComp.ofSeries K C t) (hy : (X : K⟦X⟧) • y = 0) : y = 0 := by
    subst ht
    exact UhB.eq_zero_of_X_smul_eq_zero K C _ hC
      (by rw [constantCoeff_C]; exact (map_ne_zero _).2 (inv_ne_zero two_ne_zero)) w hw hy
  exact key _ ht x hx

end Presentation

section Cartan

open UhB

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] (C : CartanDatum I) (t : k⟦X⟧)

section Combination

variable {R : Type*} [CommRing R] [Algebra R k]

/-- The value `(γ, α_j)` of the invariant form at a combination `γ` of simple roots. -/
def form (γ : I →₀ R) (j : I) : R :=
  γ.sum fun i c => c * C.pairing i j

/-- The element `H_γ` of a combination `γ` of simple roots is the same combination of the elements
`d_i H i`. -/
theorem rootH_eq_sum (γ : I →₀ R) : rootH k C t γ = γ.sum fun i c =>
    (PowerSeries.C (algebraMap R k c) : k⟦X⟧) • C.d i • H k C t i := by
  rw [rootH, preRootH, Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_mul, mk_C_algebraMap_eq, ← Algebra.smul_def, map_mul,
    map_natCast, mul_smul, Nat.cast_smul_eq_nsmul]
  rfl

/-- `[H_γ, E_j] = (γ, α_j) E_j`. -/
theorem rootH_mul_E_sub (γ : I →₀ R) (j : I) :
    rootH k C t γ * E k C t j - E k C t j * rootH k C t γ =
      (PowerSeries.C (algebraMap R k (form C γ j)) : k⟦X⟧) • E k C t j := by
  rw [rootH_eq_sum, form, Finsupp.sum, Finsupp.sum, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib, map_sum, map_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_mul_assoc, mul_smul_comm, ← smul_sub,
    H_mul_E_sub, map_mul, map_mul, mul_smul, map_intCast, map_intCast, Int.cast_smul_eq_zsmul,
    CartanDatum.pairing, mul_smul, natCast_zsmul]

/-- `[H_γ, F_j] = -(γ, α_j) F_j`. -/
theorem rootH_mul_F_sub (γ : I →₀ R) (j : I) :
    rootH k C t γ * F k C t j - F k C t j * rootH k C t γ =
      (PowerSeries.C (-algebraMap R k (form C γ j)) : k⟦X⟧) • F k C t j := by
  rw [rootH_eq_sum, form, Finsupp.sum, Finsupp.sum, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib, map_neg, neg_smul, map_sum, map_sum, Finset.sum_smul,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_mul_assoc, mul_smul_comm, ← smul_sub,
    H_mul_F_sub, map_mul, map_mul, mul_smul, map_intCast, map_intCast, Int.cast_smul_eq_zsmul,
    CartanDatum.pairing, mul_smul, natCast_zsmul, smul_neg, smul_neg]

omit C in
/-- If `[b, x] = a x` for a number `a`, then `e^{t h b} x = e^{t h a} x e^{t h b}`. -/
theorem cartanEval_exp_mul {B : Type*} [Ring B] [Algebra k⟦X⟧ B]
    [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B] {b x : B} {a : k}
    (h : b * x - x * b = (PowerSeries.C a : k⟦X⟧) • x) :
    cartanEval k b ((exp (Polynomial k)).subst (cartanArg k t)) * x =
      (exp k).subst (PowerSeries.C a * (X * t)) •
        (x * cartanEval k b ((exp (Polynomial k)).subst (cartanArg k t))) := by
  have h' : b * x = x * (b + algebraMap k⟦X⟧ B (PowerSeries.C a)) := by
    rw [mul_add, ← Algebra.commutes, ← Algebra.smul_def, ← h, add_sub_cancel]
  rw [cartanEval_mul_of_shift h',
    cartanEval_add_exp t (Algebra.commutes' (PowerSeries.C a) b).symm, cartanEval_algebraMap_exp,
    Algebra.smul_def, ← mul_assoc, ← mul_assoc, Algebra.commutes _ (x * _)]

/-- `K_γ E_j = e^{t h (γ, α_j)} E_j K_γ` for every combination `γ` of simple roots. -/
theorem rootK_mul_E (γ : I →₀ R) (j : I) : (rootK k C t γ : UhB k C t) * E k C t j =
    (exp k).subst (PowerSeries.C (algebraMap R k (form C γ j)) * (X * t)) •
      (E k C t j * rootK k C t γ) := by
  rw [rootK_eq_cartanEval, cartanEval_exp_mul t (rootH_mul_E_sub C t γ j)]

/-- `K_γ F_j = e^{-t h (γ, α_j)} F_j K_γ` for every combination `γ` of simple roots. -/
theorem rootK_mul_F (γ : I →₀ R) (j : I) : (rootK k C t γ : UhB k C t) * F k C t j =
    (exp k).subst (PowerSeries.C (-algebraMap R k (form C γ j)) * (X * t)) •
      (F k C t j * rootK k C t γ) := by
  rw [rootK_eq_cartanEval, cartanEval_exp_mul t (rootH_mul_F_sub C t γ j)]

/-- The elements `K_γ` are group-like: `Δ(K_γ) = K_γ ⊗̂ K_γ`. -/
theorem comul_rootK (γ : I →₀ R) : comul k C t (rootK k C t γ : UhB k C t) =
    Hadic.tmul k (rootK k C t γ : UhB k C t) (rootK k C t γ : UhB k C t) := by
  have h : comul k C t (rootH k C t γ) =
      Hadic.inl k (UhB k C t) (UhB k C t) (rootH k C t γ) +
        Hadic.inr k (UhB k C t) (UhB k C t) (rootH k C t γ) := by
    rw [rootH_eq_sum]
    simp only [Finsupp.sum, map_sum, map_smul, map_nsmul, comul_H, ← Hadic.inl_apply,
      ← Hadic.inr_apply, smul_add, Finset.sum_add_distrib]
  have hc : Commute (Hadic.inl k (UhB k C t) (UhB k C t) (rootH k C t γ))
      (Hadic.inr k (UhB k C t) (UhB k C t) (rootH k C t γ)) := by
    rw [commute_iff_eq, Hadic.inl_mul_inr, Hadic.inr_mul_inl]
  rw [rootK_eq_cartanEval, map_cartanEval, h, cartanEval_add_exp t hc,
    ← map_cartanEval, ← map_cartanEval, Hadic.inl_mul_inr]

end Combination

/-- The fundamental weights `ω_i` of a datum of finite type are combinations of simple roots with
rational coefficients; `K̆_i = K_(ω_i)` commutes with `E_j` and `F_j` for `j ≠ i`, and
`K̆_i E_i = q_i E_i K̆_i`, `K̆_i F_i = q_i⁻¹ F_i K̆_i`. -/
theorem exists_fundamental [Fintype I] (hC : C.IsFiniteType) : ∃ ω : I → I →₀ ℚ,
    (∀ j, ∑ i, C.cartan i j • ω i = Finsupp.single j 1) ∧
    ∀ i, (rootK k C t (ω i) : UhB k C t) * E k C t i =
        ((q k t ^ C.d i : (k⟦X⟧)ˣ) : k⟦X⟧) • (E k C t i * rootK k C t (ω i)) ∧
      (rootK k C t (ω i) : UhB k C t) * F k C t i =
        (((q k t ^ C.d i)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧) • (F k C t i * rootK k C t (ω i)) ∧
      ∀ j ≠ i, Commute (rootK k C t (ω i) : UhB k C t) (E k C t j) ∧
        Commute (rootK k C t (ω i) : UhB k C t) (F k C t j) := by
  classical
  have hdet := hC.isUnit_det_pairing
  let ω : I → I →₀ ℚ := fun i =>
    Finsupp.equivFunOnFinite.symm fun j => C.d i * rMatrix.invPairing C i j
  have hω (i j : I) : form C (ω i) j = if i = j then (C.d i : ℚ) else 0 := by
    rw [form, Finsupp.sum_fintype _ _ fun _ => zero_mul _, ← mul_one (C.d i : ℚ), ← mul_zero,
      ← mul_ite, ← rMatrix.sum_invPairing_mul_cartan hdet i j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finsupp.equivFunOnFinite_symm_apply_apply, rMatrix.invPairing_symm C i l,
      CartanDatum.pairing]
    push_cast
    ring
  refine ⟨ω, fun j => Finsupp.ext fun l => ?_, fun i => ⟨?_, ?_, fun j hj => ⟨?_, ?_⟩⟩⟩
  · rw [Finsupp.finsetSum_apply, Finsupp.single_apply, eq_comm (a := j),
      ← rMatrix.sum_invPairing_mul_cartan hdet l j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.smul_apply, Finsupp.equivFunOnFinite_symm_apply_apply, zsmul_eq_mul, mul_comm]
  · rw [rootK_mul_E, hω, if_pos rfl, q_pow_val, map_natCast, map_natCast, ← nsmul_eq_mul,
      mul_smul_comm]
  · rw [rootK_mul_F, hω, if_pos rfl, q_pow_inv_val, map_natCast, map_neg, map_natCast, neg_mul,
      ← nsmul_eq_mul, mul_smul_comm]
  · rw [commute_iff_eq, rootK_mul_E, hω, if_neg hj.symm, map_zero, map_zero, zero_mul,
      exp_subst_zero, one_smul]
  · rw [commute_iff_eq, rootK_mul_F, hω, if_neg hj.symm, map_zero, neg_zero, map_zero, zero_mul,
      exp_subst_zero, one_smul]

end Cartan

end Checks.HabiroLe
