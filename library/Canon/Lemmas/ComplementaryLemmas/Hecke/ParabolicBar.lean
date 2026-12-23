import Canon.Lemmas.Links3.Coxeter.Parabolic
import Canon.RepresentationTheory.Hecke.IwahoriStandardBasis
import Canon.RepresentationTheory.Hecke.KazhdanLusztig.Parabolic

/-!
# The bar involution on the Hecke algebra of a parabolic subgroup

Lusztig, *Hecke algebras with unequal parameters*, Lemma 9.10 (b) for `z = 1`: the coefficients of
`T̄_y` for `y ∈ W_I` are the same in the Hecke algebras of `(W_I, I)` and of `(W, S)`.

* `ComplementaryLemmas.Hecke.heckeBarStandard_wordProd`: `T̄_w δ_1` does not depend on the reduced word.
* `ComplementaryLemmas.Hecke.length_coe`: the length functions of `W_I` and `W` agree.
* `ComplementaryLemmas.Hecke.heckeBarCoeff_coe`: the coefficients agree.
-/

noncomputable section

namespace ComplementaryLemmas.Hecke

open CoxeterSystem Published3.Coxeter LaurentPolynomial

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
  (L : B → ℤ) (hL : ∀ i j, Odd (M i j) → L i = L j)

/-- `T_s T_s = (v_s - v_s⁻¹) T_s + 1`. -/
theorem iwahoriHeckeOperator_lusztig_mul_self (i : B) :
    cs.iwahoriHeckeOperator (.lusztig L hL) i * cs.iwahoriHeckeOperator (.lusztig L hL) i =
      (T (L i) - T (-L i) : ℤ[T;T⁻¹]) • cs.iwahoriHeckeOperator (.lusztig L hL) i + 1 := by
  rw [iwahoriHeckeOperator_mul_self]
  exact congrArg _ (one_smul ℤ[T;T⁻¹] _)

/-- The operator `T_s`, whose inverse is `T_s - (v_s - v_s⁻¹)`. -/
def operatorUnit (i : B) : (Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹]))ˣ where
  val := cs.iwahoriHeckeOperator (.lusztig L hL) i
  inv := cs.iwahoriHeckeOperator (.lusztig L hL) i - (T (L i) - T (-L i) : ℤ[T;T⁻¹]) • 1
  val_inv := by
    refine (mul_sub (α := Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹])) _ _ _).trans ?_
    rw [iwahoriHeckeOperator_lusztig_mul_self, mul_smul_comm, mul_one]
    exact add_sub_cancel_left (G := Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹])) _ _
  inv_val := by
    refine (sub_mul (α := Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹])) _ _ _).trans ?_
    rw [iwahoriHeckeOperator_lusztig_mul_self, smul_mul_assoc, one_mul]
    exact add_sub_cancel_left (G := Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹])) _ _

/-- The product of the operators `T_s` over a reduced word depends on its product alone. -/
theorem prod_operatorUnit_eq {ω ω' : List B} (hω : cs.IsReduced ω) (hω' : cs.IsReduced ω')
    (h : cs.wordProd ω = cs.wordProd ω') :
    (ω.map (operatorUnit cs L hL)).prod = (ω'.map (operatorUnit cs L hL)).prod := by
  have key (ω : List B) : ((ω.map (operatorUnit cs L hL)).prod).val =
      cs.iwahoriHeckeWord (.lusztig L hL) ω := by
    induction ω with
    | nil => rfl
    | cons i ω ih =>
      rw [List.map_cons, List.prod_cons, Units.val_mul, ih]
      rfl
  apply Units.ext
  rw [key, key, cs.iwahoriHeckeWord_eq_standard _ ω hω, cs.iwahoriHeckeWord_eq_standard _ ω' hω', h]

/-- `T̄_w δ_1 = T_{w⁻¹}⁻¹ δ_1` for every reduced word of `w`. -/
theorem heckeBarStandard_wordProd {ω : List B} (hω : cs.IsReduced ω) :
    cs.heckeBarStandard L hL (cs.wordProd ω) =
      (ω.map fun i ↦ (operatorUnit cs L hL i).inv).prod (Finsupp.single 1 1) := by
  obtain ⟨h1, h2⟩ := Classical.choose_spec (cs.exists_isReduced (cs.wordProd ω))
  unfold heckeBarStandard
  generalize Classical.choose (cs.exists_isReduced (cs.wordProd ω)) = ω' at h1 h2 ⊢
  have key (ω : List B) : (ω.map fun i ↦ (operatorUnit cs L hL i).inv).prod =
      ((ω.reverse.map (operatorUnit cs L hL)).prod)⁻¹.val := by
    rw [List.prod_inv_reverse, List.map_reverse, List.map_reverse, List.reverse_reverse,
      ← Units.coeHom_apply, map_list_prod, List.map_map, List.map_map]
    rfl
  have h3 := prod_operatorUnit_eq cs L hL (ω := ω.reverse) (ω' := ω'.reverse)
    ((cs.isReduced_reverse_iff ω).2 hω) ((cs.isReduced_reverse_iff ω').2 h1)
    (by rw [wordProd_reverse, wordProd_reverse, h2])
  rw [key, h3, ← key]
  rfl

variable {cs} {I : Set B} (P : cs.ParabolicCoxeterSystem I)

/-- A word in `I` has the same product in `W_I` and in `W`. -/
theorem coe_wordProd (ω : List I) :
    (P.system.wordProd ω : W) = cs.wordProd (ω.map Subtype.val) := by
  induction ω with
  | nil => rw [wordProd_nil, List.map_nil, wordProd_nil, OneMemClass.coe_one]
  | cons i ω ih => rw [wordProd_cons, List.map_cons, wordProd_cons, Subgroup.coe_mul, ih,
      P.simple_apply]

/-- The length functions of `W_I` and `W` agree. -/
theorem length_coe (w : cs.parabolicSubgroup I) : cs.length w = P.system.length w := by
  apply le_antisymm
  · obtain ⟨ω, hω, rfl⟩ := P.system.exists_isReduced w
    rw [coe_wordProd, hω.eq, ← List.length_map (f := Subtype.val)]
    exact cs.length_wordProd_le _
  · obtain ⟨ω, hI, hω, he⟩ := exists_isReduced_of_mem_parabolicSubgroup cs w.2
    lift ω to List I using hI
    have h : w = P.system.wordProd ω := Subtype.ext (by rw [coe_wordProd, he])
    rw [← he, hω.eq, List.length_map, h]
    exact P.system.length_wordProd_le ω

/-- The left descents in `I` of an element of `W_I` are the same in `W_I` and in `W`. -/
theorem isLeftDescent_coe (w : cs.parabolicSubgroup I) (i : I) :
    cs.IsLeftDescent w i ↔ P.system.IsLeftDescent w i := by
  rw [CoxeterSystem.IsLeftDescent, CoxeterSystem.IsLeftDescent, ← length_coe P, ← length_coe P,
    Subgroup.coe_mul, P.simple_apply]

/-- The inclusion of the free module on `W_I` into that on `W`. -/
def inclusion (cs : CoxeterSystem M W) (I : Set B) :
    (cs.parabolicSubgroup I →₀ ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]] (W →₀ ℤ[T;T⁻¹]) :=
  Finsupp.lmapDomain _ _ Subtype.val

include hL in
/-- Conjugate simple reflections of `(W_I, I)` have equal weights. -/
theorem weight_eq (i j : I) (h : Odd (P.matrix i j)) : L i = L j :=
  hL i j (P.matrix_apply i j ▸ h)

/-- The inclusion commutes with the operators `T_i`, `i ∈ I`. -/
theorem inclusion_operator (i : I) (f : cs.parabolicSubgroup I →₀ ℤ[T;T⁻¹]) :
    inclusion cs I (P.system.iwahoriHeckeOperator (.lusztig (fun i ↦ L i) (weight_eq L hL P)) i f) =
      cs.iwahoriHeckeOperator (.lusztig L hL) i (inclusion cs I f) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single w a =>
    have h1 (x : cs.parabolicSubgroup I) (a : ℤ[T;T⁻¹]) :
        inclusion cs I (Finsupp.single x a) = Finsupp.single (x : W) a := Finsupp.mapDomain_single
    rw [h1, iwahoriHeckeOperator, iwahoriHeckeOperator, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, map_smul]
    congr 1
    by_cases hd : P.system.IsLeftDescent w i
    · rw [if_pos hd, if_pos ((isLeftDescent_coe P w i).2 hd), map_add, map_smul, map_smul, h1, h1,
        Subgroup.coe_mul, P.simple_apply]
      rfl
    · rw [if_neg hd, if_neg (mt (isLeftDescent_coe P w i).1 hd), h1, Subgroup.coe_mul,
        P.simple_apply]

/-- Lusztig's Lemma 9.10 (b) for `z = 1`, before the bar: the coefficient of `T_x` in `T̄_y` is the
same in the Hecke algebras of `(W_I, I)` and `(W, S)`. -/
theorem heckeBarCoeff_coe (x y : cs.parabolicSubgroup I) :
    P.system.heckeBarCoeff (fun i ↦ L i) (weight_eq L hL P) x y = cs.heckeBarCoeff L hL x y := by
  obtain ⟨ω, hω, rfl⟩ := P.system.exists_isReduced y
  have hω' : cs.IsReduced (ω.map Subtype.val) := by
    rw [CoxeterSystem.IsReduced, ← coe_wordProd P, length_coe P, hω.eq, List.length_map]
  have key (ω : List I) (f : cs.parabolicSubgroup I →₀ ℤ[T;T⁻¹]) :
      inclusion cs I ((ω.map fun i ↦
        (operatorUnit P.system (fun i ↦ L i) (weight_eq L hL P) i).inv).prod f) =
      ((ω.map Subtype.val).map fun i ↦ (operatorUnit cs L hL i).inv).prod (inclusion cs I f) := by
    induction ω with
    | nil => rfl
    | cons i ω ih =>
      rw [List.map_cons, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
        Module.End.mul_apply, Module.End.mul_apply, ← ih]
      change inclusion cs I (_ - _) = _ - _
      rw [map_sub, inclusion_operator L hL P]
      congr 1
      exact (inclusion cs I).map_smul _ _
  have h1 := key ω (Finsupp.single 1 1)
  rw [← heckeBarStandard_wordProd _ _ _ hω] at h1
  have h2 : inclusion cs I (Finsupp.single 1 1) = Finsupp.single 1 1 := Finsupp.mapDomain_single
  rw [h2, ← heckeBarStandard_wordProd _ _ _ hω', ← coe_wordProd P] at h1
  rw [heckeBarCoeff, heckeBarCoeff, ← h1]
  exact (Finsupp.mapDomain_apply Subtype.val_injective _ _).symm

end ComplementaryLemmas.Hecke
