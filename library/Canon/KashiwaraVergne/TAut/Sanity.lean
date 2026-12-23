import Canon.KashiwaraVergne.TAut
import Canon.Lemmas.GoldmanTuraev.Solutions.Conjugator
import Canon.Lemmas.KashiwaraVergne.TanConj
import Canon.Lemmas.KashiwaraVergne.Bch
import Canon.Lemmas.KashiwaraVergne.LieGenerators
import Canon.Lemmas.KashiwaraVergne.TanExpFiltration
import Canon.Lemmas.KashiwaraVergne.TderExamples
import Canon.Lemmas.KashiwaraVergne.PentagonTuple
import Canon.Lemmas.ComplementaryLemmas.TangentialAutomorphisms

/-!
# Tests for the group of tangential automorphisms

`KV.TAut K n` is the set of the automorphisms `exp D` of `lie_n`, `D` in `tder_n`, each for
exactly one `D`: the composite of two of them is the exponential of the Campbell–Hausdorff
series of their tuples. Its product is the composition in the order of right actions. The
elements are exactly the automorphisms of the Lie algebra `lie_n` that send each generator `x_i`
to a conjugate `e^{-v} x_i e^{v}`, `v` in `lie_n`. They fix `x_i` up to terms of
degree at least two, so that the exchange of `x` and `y`, the map `x ↦ x + y` and the
multiplication by `2` are automorphisms of `lie_2` outside the group. Examples: `R = exp r`,
`r = (y, 0)`, with `R(x) = e^{-y} x e^{y}` and `R(y) = y`, and the conjugations `e^{ct}`,
`t = (y, x)`. For `n = 0` the group is trivial.
-/

namespace KV.TAutSanity

open KV Ass

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

/-! ### The automorphisms `exp D` -/

/-- The automorphism `exp D` of the Lie series, for a tuple `D` in `tder_n`: the restriction of
`KV.tanExp D`, with inverse the restriction of `KV.tanExp (-D)`. -/
noncomputable def expAut {D : Fin n → Ass K (Fin n)} (hD : D ∈ tder K n) :
    lie K (Fin n) ≃ₗ[K] lie K (Fin n) where
  toFun f := ⟨tanExp D f, tanExp_mem_lie (fun k => (mem_tder_iff.mp hD k).1) f.2⟩
  invFun f := ⟨tanExp (-D) f,
    tanExp_mem_lie (fun k => (mem_tder_iff.mp ((tder K n).neg_mem hD) k).1) f.2⟩
  map_add' f g := Subtype.ext (map_add (tanExp D) (f : Ass K (Fin n)) g)
  map_smul' c f := Subtype.ext (map_smul (tanExp D) c (f : Ass K (Fin n)))
  left_inv f := Subtype.ext (by
    have h := LinearMap.congr_fun (tanExp_neg_mul_tanExp D) (f : Ass K (Fin n))
    simpa using h)
  right_inv f := Subtype.ext (by
    have h := LinearMap.congr_fun (tanExp_mul_tanExp_neg D) (f : Ass K (Fin n))
    simpa using h)

/-- The automorphism `exp D` of `lie_n` belongs to `TAut_n`. -/
theorem op_expAut_mem_TAut {D : Fin n → Ass K (Fin n)} (hD : D ∈ tder K n) :
    MulOpposite.op (expAut hD) ∈ TAut K n :=
  Subgroup.subset_closure ⟨D, hD, fun _ => rfl⟩

/-- **`TAut_n = exp (tder_n)`**: the elements of the group are exactly the automorphisms
`exp D` of `lie_n` with `D` in `tder_n`; no products of several of them are needed. The
composite `exp D₂ ∘ exp D₁` is the exponential of the Campbell–Hausdorff series of the two
tuples, and the inverse of `exp D` is `exp (-D)`. -/
theorem mem_TAut_iff (g : (lie K (Fin n) ≃ₗ[K] lie K (Fin n))ᵐᵒᵖ) :
    g ∈ TAut K n ↔ ∃ D ∈ tder K n, ∀ f : lie K (Fin n),
      (g.unop f : Ass K (Fin n)) = tanExp D f := by
  constructor
  · intro hg
    induction hg using Subgroup.closure_induction with
    | mem x hx => exact hx
    | one => exact ⟨0, (tder K n).zero_mem, fun f => by rw [tanExp_zero]; rfl⟩
    | mul x y _ _ hx hy =>
      obtain ⟨D₁, hD₁, h₁⟩ := hx
      obtain ⟨D₂, hD₂, h₂⟩ := hy
      refine ⟨bch D₂ D₁, bch_mem_tder hD₂ hD₁, fun f => ?_⟩
      rw [tanExp_bch (tder_le_tupleDegGE_one n hD₂) (tder_le_tupleDegGE_one n hD₁),
        Module.End.mul_apply, ← h₁ f, ← h₂ (x.unop f)]
      rfl
    | inv x _ hx =>
      obtain ⟨D, hD, h⟩ := hx
      refine ⟨-D, (tder K n).neg_mem hD, fun f => ?_⟩
      have h1 : x⁻¹.unop f = x.unop.symm f := rfl
      have h2 : x.unop.symm f = (expAut hD).symm f := by
        apply x.unop.injective
        rw [LinearEquiv.apply_symm_apply]
        apply Subtype.ext
        rw [h]
        exact congrArg Subtype.val ((expAut hD).apply_symm_apply f).symm
      rw [h1, h2]
      rfl
  · rintro ⟨D, hD, h⟩
    have e : g = MulOpposite.op (expAut hD) := by
      apply MulOpposite.unop_injective
      exact LinearEquiv.ext fun f => Subtype.ext (h f)
    rw [e]
    exact op_expAut_mem_TAut hD

/-- The tuple `D` may as well be any tuple of series: if the exponential of a tuple restricts to an
automorphism of `lie_n`, this automorphism belongs to `TAut_n`. -/
theorem mem_TAut_iff_exists_tanExp (g : (lie K (Fin n) ≃ₗ[K] lie K (Fin n))ᵐᵒᵖ) :
    g ∈ TAut K n ↔ ∃ D : Fin n → Ass K (Fin n), ∀ f : lie K (Fin n),
      (g.unop f : Ass K (Fin n)) = tanExp D f := by
  refine ⟨fun hg => ((mem_TAut_iff g).mp hg).imp fun D hD => hD.2, fun ⟨D, hD⟩ => ?_⟩
  obtain ⟨b, hb, hbD⟩ := ComplementaryLemmas.TangentialAutomorphisms.exists_mem_tder_tanExp_eq
    (a := D) fun f hf => by rw [← hD ⟨f, hf⟩]; exact (g.unop ⟨f, hf⟩).2
  exact (mem_TAut_iff g).mpr ⟨b, hb, fun f => by rw [hbD, hD f]⟩

/-- The tuple of an element of `TAut_n` is unique: `exp` is a bijection from `tder_n` onto
`TAut_n`. -/
theorem existsUnique_tder_of_mem_TAut {g : (lie K (Fin n) ≃ₗ[K] lie K (Fin n))ᵐᵒᵖ}
    (hg : g ∈ TAut K n) :
    ∃! D : Fin n → Ass K (Fin n), D ∈ tder K n ∧ ∀ f : lie K (Fin n),
      (g.unop f : Ass K (Fin n)) = tanExp D f := by
  obtain ⟨D, hD, h⟩ := (mem_TAut_iff g).mp hg
  refine ⟨D, ⟨hD, h⟩, fun D' hD' => ?_⟩
  refine tanExp_injOn_tder hD'.1 hD ?_
  refine IsFilteredAlgHom.ext_gen (isFilteredAlgHom_tanExp D') (isFilteredAlgHom_tanExp D)
    fun x => ?_
  rw [← hD'.2 ⟨gen x, gen_mem_lie x⟩, ← h ⟨gen x, gen_mem_lie x⟩]

/-- The product of `TAut_n` is the composition in the order of right actions: in `f * g` the
left factor `f` acts first. -/
theorem mul_unop_apply (f g : TAut K n) (x : lie K (Fin n)) :
    ((f * g : TAut K n) : (lie K (Fin n) ≃ₗ[K] lie K (Fin n))ᵐᵒᵖ).unop x =
      (g : (lie K (Fin n) ≃ₗ[K] lie K (Fin n))ᵐᵒᵖ).unop
        ((f : (lie K (Fin n) ≃ₗ[K] lie K (Fin n))ᵐᵒᵖ).unop x) :=
  rfl

/-- The exponential law on a line: `exp (sD) * exp (tD) = exp ((s + t) D)` in `TAut_n`. -/
theorem op_expAut_smul_mul {D : Fin n → Ass K (Fin n)} (hD : D ∈ tder K n) (s t : K) :
    (⟨MulOpposite.op (expAut ((tder K n).smul_mem s hD)),
        op_expAut_mem_TAut ((tder K n).smul_mem s hD)⟩ : TAut K n) *
      ⟨MulOpposite.op (expAut ((tder K n).smul_mem t hD)),
        op_expAut_mem_TAut ((tder K n).smul_mem t hD)⟩ =
      ⟨MulOpposite.op (expAut ((tder K n).smul_mem (s + t) hD)),
        op_expAut_mem_TAut ((tder K n).smul_mem (s + t) hD)⟩ := by
  apply Subtype.ext
  apply MulOpposite.unop_injective
  refine LinearEquiv.ext fun f => Subtype.ext ?_
  have hc : Commute (tupleDer (t • D)) (tupleDer (s • D)) := by
    rw [tupleDer_smul, tupleDer_smul]
    exact ((Commute.refl (tupleDer D)).smul_left t).smul_right s
  have h := LinearMap.congr_fun (tanExp_add_of_commute (t • D) (s • D) hc) (f : Ass K (Fin n))
  rw [← add_smul, add_comm t s] at h
  exact h.symm

/-! ### Conjugation of the generators -/

/-- Every element of `TAut_n` sends each generator `x_i` to a conjugate `G⁻¹ x_i G` of itself
by an invertible series `G`. -/
theorem exists_conj_of_mem_TAut {g : (lie K (Fin n) ≃ₗ[K] lie K (Fin n))ᵐᵒᵖ}
    (hg : g ∈ TAut K n) (i : Fin n) :
    ∃ G G' : Ass K (Fin n), G' * G = 1 ∧ G * G' = 1 ∧
      (g.unop ⟨gen i, gen_mem_lie i⟩ : Ass K (Fin n)) = G' * gen i * G := by
  obtain ⟨D, hD, h⟩ := (mem_TAut_iff g).mp hg
  rw [h]
  exact exists_tanExp_gen_eq_conj D (coeff_nil_of_mem_lie (mem_tder_iff.mp hD i).1)

/-- Every element of `TAut_n` sends each generator `x_i` to a conjugate `e^{-v} x_i e^{v}` of
itself by the exponential of a Lie series `v`. -/
theorem exists_exp_conj_of_mem_TAut {g : (lie K (Fin n) ≃ₗ[K] lie K (Fin n))ᵐᵒᵖ}
    (hg : g ∈ TAut K n) (i : Fin n) :
    ∃ v ∈ lie K (Fin n), (g.unop ⟨gen i, gen_mem_lie i⟩ : Ass K (Fin n)) =
      GradedCompletion.exp (-v) * gen i * GradedCompletion.exp v := by
  obtain ⟨D, hD, h⟩ := (mem_TAut_iff g).mp hg
  have hl : ∀ k, D k ∈ lie K (Fin n) := fun k => (mem_tder_iff.mp hD k).1
  obtain ⟨v, hv, hve⟩ := exists_conjExp_one_eq_exp hl i
  have h0 := coeff_nil_of_mem_lie (hl i)
  have h1 := conjExp_mul D h0 1 (gen i)
  have h2 := conjExp_gen_mul D h0 1
  rw [one_mul] at h1
  rw [mul_one] at h2
  rw [h1, hve] at h2
  refine ⟨v, hv, ?_⟩
  rw [h, mul_assoc, ← h2, ← mul_assoc, exp_neg_mul_exp (coeff_nil_of_mem_lie hv), one_mul]

attribute [local instance] LieRing.ofAssociativeRing in
/-- **The elements of `TAut_n` are exactly the automorphisms of the Lie algebra `lie_n` that send
every generator to a conjugate of itself**, `x_i` to `e^{-v} x_i e^{v}` for a Lie series `v`. -/
theorem mem_TAut_iff_exp_conj (g : (lie K (Fin n) ≃ₗ[K] lie K (Fin n))ᵐᵒᵖ) :
    g ∈ TAut K n ↔ (∀ f h : lie K (Fin n), g.unop ⁅f, h⁆ = ⁅g.unop f, g.unop h⁆) ∧
      ∀ i, ∃ v ∈ lie K (Fin n), (g.unop ⟨gen i, gen_mem_lie i⟩ : Ass K (Fin n)) =
        GradedCompletion.exp (-v) * gen i * GradedCompletion.exp v := by
  have hbr : ∀ (D : Fin n → Ass K (Fin n)) (f h : lie K (Fin n)),
      tanExp D ((⁅f, h⁆ : lie K (Fin n)) : Ass K (Fin n)) =
        tanExp D f * tanExp D h - tanExp D h * tanExp D f := fun D f h => by
    rw [LieSubalgebra.coe_bracket, Ring.lie_def, map_sub, (isFilteredAlgHom_tanExp D).2.1,
      (isFilteredAlgHom_tanExp D).2.1]
  refine ⟨fun hg => ⟨fun f h => ?_, exists_exp_conj_of_mem_TAut hg⟩, fun ⟨hb, hc⟩ => ?_⟩
  · obtain ⟨D, hD, e⟩ := (mem_TAut_iff g).mp hg
    refine Subtype.ext ?_
    rw [e, hbr, LieSubalgebra.coe_bracket, Ring.lie_def, e, e]
  · choose v hv hvg using hc
    obtain ⟨a, ha, hag⟩ := exists_tanExp_gen_eq_exp_conj (fun i => -v i)
      fun i => (lie K (Fin n)).neg_mem (hv i)
    obtain ⟨D, hD, hDa⟩ := exists_mem_tder_tupleDer_eq ha
    have hT : tanExp D = tanExp a := by rw [tanExp, hDa, ← tanExp]
    refine (mem_TAut_iff g).mpr ⟨D, hD, fun f => ?_⟩
    have hgen : ∀ i, (g.unop ⟨gen i, gen_mem_lie i⟩ : Ass K (Fin n)) = tanExp D (gen i) :=
      fun i => by rw [hvg, hT, hag, neg_neg]
    refine LinearMap.congr_fun (lie_linearMap_ext_gen
      (φ := (lie K (Fin n)).toSubmodule.subtype ∘ₗ g.unop.toLinearMap)
      (ψ := tanExp D ∘ₗ (lie K (Fin n)).toSubmodule.subtype) (fun f h => ?_) (hbr D) hgen
      fun i => ?_) f
    · exact (congrArg Subtype.val (hb f h)).trans (by
        rw [LieSubalgebra.coe_bracket, Ring.lie_def]; rfl)
    · exact (isFilteredAlgHom_tanExp D).coeff_nil (coeff_nil_of_mem_lie (gen_mem_lie i))

/-- Every element of `TAut_n` fixes each generator up to terms of degree at least two. -/
theorem sub_gen_mem_degreeGE_of_mem_TAut {g : (lie K (Fin n) ≃ₗ[K] lie K (Fin n))ᵐᵒᵖ}
    (hg : g ∈ TAut K n) (i : Fin n) :
    (g.unop ⟨gen i, gen_mem_lie i⟩ : Ass K (Fin n)) - gen i ∈
      GradedCompletion.degreeGE (FreeAlgebra.gradedPart K (Fin n)) 2 := by
  obtain ⟨D, hD, h⟩ := (mem_TAut_iff g).mp hg
  rw [h]
  have h1 := tanExp_sub_sum_mem_degreeGE D (gen i) 2
  have h2 : tupleDer D (gen i) ∈
      GradedCompletion.degreeGE (FreeAlgebra.gradedPart K (Fin n)) 2 := by
    rw [tupleDer_gen]
    exact gen_mul_sub_mul_gen_mem_two i (D i)
  have h3 := Submodule.add_mem _ h1 h2
  have e : tanExp D (gen i) -
        ∑ k ∈ Finset.range 2, (k.factorial : K)⁻¹ • (tupleDer D ^ k) (gen i) +
      tupleDer D (gen i) = tanExp D (gen i) - gen i := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
      inv_one, one_smul, pow_zero, pow_one, Module.End.one_apply, zero_add, mul_one]
    abel
  rwa [e] at h3

/-- The coefficient of the one-letter word `x_j` in the image of `x_i` under an element of
`TAut_n` is `1` for `j = i` and `0` otherwise. -/
theorem coeff_letter_of_mem_TAut {g : (lie K (Fin n) ≃ₗ[K] lie K (Fin n))ᵐᵒᵖ}
    (hg : g ∈ TAut K n) (i j : Fin n) :
    coeff [j] (g.unop ⟨gen i, gen_mem_lie i⟩ : Ass K (Fin n)) = if j = i then 1 else 0 := by
  have h := mem_degreeGE_iff_coeff.mp (sub_gen_mem_degreeGE_of_mem_TAut hg i) [j] (by simp)
  rw [map_sub, sub_eq_zero] at h
  rw [h, coeff_gen]
  simp

/-! ### Examples -/

/-- The automorphism `R = exp r`, `r = (y, 0)`, is an element of `TAut_2` that sends `x` to
`e^{-y} x e^{y}` and fixes `y`. -/
theorem exists_mem_TAut_r :
    ∃ g ∈ TAut K 2, (g.unop ⟨gen 0, gen_mem_lie 0⟩ : Ass K (Fin 2)) =
        GradedCompletion.exp (-gen 1) * gen 0 * GradedCompletion.exp (gen 1) ∧
      (g.unop ⟨gen 1, gen_mem_lie 1⟩ : Ass K (Fin 2)) = gen 1 :=
  ⟨MulOpposite.op (expAut gen_one_zero_mem_tder), op_expAut_mem_TAut _, tanExp_r_gen_zero,
    tanExp_apply_of_tupleDer_eq_zero _ (by simp [tupleDer_gen])⟩

/-- The element `R = exp r` of `TAut_2` is not the identity: the word `x y` has the
coefficient `1` in `R(x) = e^{-y} x e^{y}`. -/
theorem exists_mem_TAut_coeff :
    ∃ g ∈ TAut K 2, coeff [0, 1] (g.unop ⟨gen 0, gen_mem_lie 0⟩ : Ass K (Fin 2)) = 1 := by
  refine ⟨MulOpposite.op (expAut gen_one_zero_mem_tder), op_expAut_mem_TAut _, ?_⟩
  change coeff [0, 1] (tanExp ![gen 1, 0] (gen 0 : Ass K (Fin 2))) = 1
  rw [coeff_tanExp]
  simp [Finset.sum_range_succ, pow_succ, tupleDer_gen, tupleDer_mul, coeff_mul, coeff_gen]

/-- The automorphisms `e^{ct}`, `t = (y, x)`, are elements of `TAut_2`: the conjugations of
both generators by `e^{c(x + y)}`. -/
theorem exists_mem_TAut_t (c : K) :
    ∃ g ∈ TAut K 2, ∀ k : Fin 2, (g.unop ⟨gen k, gen_mem_lie k⟩ : Ass K (Fin 2)) =
      GradedCompletion.exp (-(c • (gen 0 + gen 1))) * gen k *
        GradedCompletion.exp (c • (gen 0 + gen 1)) :=
  ⟨MulOpposite.op (expAut ((tder K 2).smul_mem c tTuple_mem_tder)), op_expAut_mem_TAut _,
    fun k => tanExp_smul_t_gen c k⟩

omit [CharZero K] in
/-- The tuple `(y, 0, 0)` belongs to `tder_3`. -/
theorem gen_one_zero_zero_mem_tder : (![gen 1, 0, 0] : Fin 3 → Ass K (Fin 3)) ∈ tder K 3 := by
  rw [mem_tder_iff]
  intro k
  fin_cases k
  · exact ⟨gen_mem_lie 1, by simp [coeff_gen]⟩
  · exact ⟨zero_mem _, map_zero _⟩
  · exact ⟨zero_mem _, map_zero _⟩

/-- **The group contains more than the inner automorphisms**: the element `exp D` of `TAut_3`,
`D = (y, 0, 0)`, which conjugates `x` by `e^{y}` and fixes `y` and `z`, is not the conjugation of
all three generators by one invertible series. -/
theorem exists_mem_TAut_not_inner :
    ∃ g ∈ TAut K 3, ¬ ∃ G G' : Ass K (Fin 3), G' * G = 1 ∧ G * G' = 1 ∧
      ∀ i : Fin 3, (g.unop ⟨gen i, gen_mem_lie i⟩ : Ass K (Fin 3)) = G' * gen i * G := by
  refine ⟨MulOpposite.op (expAut gen_one_zero_zero_mem_tder), op_expAut_mem_TAut _, ?_⟩
  rintro ⟨G, G', h1, h2, h⟩
  have hc : ∀ i : Fin 3, G * tanExp ![gen 1, 0, 0] (gen i : Ass K (Fin 3)) = gen i * G :=
    fun i => by
      rw [show tanExp ![gen 1, 0, 0] (gen i : Ass K (Fin 3)) = G' * gen i * G from h i,
        ← mul_assoc, ← mul_assoc, h2, one_mul]
  have e0 : coeff [] G = coeff [1] G := by
    simpa [coeff_mul, coeff_tanExp, Finset.sum_range_succ, pow_succ, tupleDer_gen, tupleDer_mul,
      coeff_gen] using congrArg (coeff [0, 1]) (hc 0)
  have e1 : coeff [1] G = 0 := by
    have e := hc 2
    rw [tanExp_apply_of_tupleDer_eq_zero _ (by simp [tupleDer_gen])] at e
    simpa [coeff_mul, Finset.sum_range_succ, coeff_gen, eq_comm] using congrArg (coeff [2, 1]) e
  have e2 : coeff [] G' * coeff [] G = 1 := by
    simpa [coeff_mul, coeff_one] using congrArg (coeff []) h1
  rw [e0, e1, mul_zero] at e2
  exact zero_ne_one e2

/-! ### Automorphisms outside the group -/

/-- The exchange of the two variables, as an automorphism of `lie_2`. -/
noncomputable def swapAut : lie K (Fin 2) ≃ₗ[K] lie K (Fin 2) where
  toFun f := ⟨subst (![gen 1, gen 0] : Fin 2 → Ass K (Fin 2)) (f : Ass K (Fin 2)),
    Ass.subst_mem_lie (fun x => by fin_cases x <;> exact gen_mem_lie _) f.2⟩
  invFun f := ⟨subst (![gen 1, gen 0] : Fin 2 → Ass K (Fin 2)) (f : Ass K (Fin 2)),
    Ass.subst_mem_lie (fun x => by fin_cases x <;> exact gen_mem_lie _) f.2⟩
  map_add' f g := Subtype.ext (map_add _ (f : Ass K (Fin 2)) g)
  map_smul' c f := Subtype.ext (map_smul _ c (f : Ass K (Fin 2)))
  left_inv f := Subtype.ext (by
    change subst (![gen 1, gen 0] : Fin 2 → Ass K (Fin 2))
      (subst (![gen 1, gen 0] : Fin 2 → Ass K (Fin 2)) (f : Ass K (Fin 2))) = f
    rw [Ass.subst_subst _ _ (fun x => by fin_cases x <;> simp [coeff_gen])]
    have e : (fun x => subst (![gen 1, gen 0] : Fin 2 → Ass K (Fin 2))
        ((![gen 1, gen 0] : Fin 2 → Ass K (Fin 2)) x)) = gen := by
      funext x
      fin_cases x <;> simp [subst_gen, coeff_gen]
    rw [e, Ass.subst_gen_self])
  right_inv f := Subtype.ext (by
    change subst (![gen 1, gen 0] : Fin 2 → Ass K (Fin 2))
      (subst (![gen 1, gen 0] : Fin 2 → Ass K (Fin 2)) (f : Ass K (Fin 2))) = f
    rw [Ass.subst_subst _ _ (fun x => by fin_cases x <;> simp [coeff_gen])]
    have e : (fun x => subst (![gen 1, gen 0] : Fin 2 → Ass K (Fin 2))
        ((![gen 1, gen 0] : Fin 2 → Ass K (Fin 2)) x)) = gen := by
      funext x
      fin_cases x <;> simp [subst_gen, coeff_gen]
    rw [e, Ass.subst_gen_self])

/-- The exchange of `x` and `y` is an automorphism of `lie_2` that is not tangential: it does
not send `x` to a series with linear term `x`. -/
theorem op_swapAut_not_mem_TAut : MulOpposite.op (swapAut (K := K)) ∉ TAut K 2 := by
  intro h
  have h1 := coeff_letter_of_mem_TAut h 0 0
  have h2 : ((MulOpposite.op (swapAut (K := K))).unop ⟨gen 0, gen_mem_lie 0⟩ : Ass K (Fin 2)) =
      gen 1 := by
    change subst (![gen 1, gen 0] : Fin 2 → Ass K (Fin 2)) (gen 0 : Ass K (Fin 2)) = gen 1
    simp [subst_gen, coeff_gen]
  rw [h2, coeff_gen] at h1
  simp at h1

/-- The multiplication by `2` is an automorphism of `lie_2` outside `TAut_2`. -/
theorem op_smul_two_not_mem_TAut :
    MulOpposite.op (LinearEquiv.smulOfNeZero K (lie K (Fin 2)) (2 : K) two_ne_zero) ∉
      TAut K 2 := by
  intro h
  have h1 := coeff_letter_of_mem_TAut h 0 0
  have h2 : ((MulOpposite.op (LinearEquiv.smulOfNeZero K (lie K (Fin 2)) (2 : K)
      two_ne_zero)).unop ⟨gen 0, gen_mem_lie 0⟩ : Ass K (Fin 2)) = (2 : K) • gen 0 := rfl
  rw [h2, map_smul, coeff_gen] at h1
  simp at h1

/-- No element of `TAut_2` sends `x` to `x + y`. -/
theorem unop_gen_ne_add_of_mem_TAut {g : (lie K (Fin 2) ≃ₗ[K] lie K (Fin 2))ᵐᵒᵖ}
    (hg : g ∈ TAut K 2) :
    (g.unop ⟨gen 0, gen_mem_lie 0⟩ : Ass K (Fin 2)) ≠ gen 0 + gen 1 := by
  intro h
  have h1 := coeff_letter_of_mem_TAut hg 0 1
  rw [h, map_add, coeff_gen, coeff_gen] at h1
  simp at h1

/-! ### No variables -/

omit [CharZero K] in
/-- Without variables there are no Lie series but zero. -/
theorem eq_zero_of_mem_lie_zero {f : Ass K (Fin 0)} (hf : f ∈ lie K (Fin 0)) : f = 0 := by
  refine Ass.ext fun w => ?_
  match w with
  | [] => rw [coeff_nil_of_mem_lie hf, map_zero]
  | x :: _ => exact x.elim0

/-- `TAut_0` is the trivial group. -/
theorem TAut_zero : TAut K 0 = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).mpr fun g _ => ?_
  apply MulOpposite.unop_injective
  refine LinearEquiv.ext fun f => Subtype.ext ?_
  rw [eq_zero_of_mem_lie_zero (g.unop f).2, eq_zero_of_mem_lie_zero ((1 : (lie K (Fin 0) ≃ₗ[K]
    lie K (Fin 0))ᵐᵒᵖ).unop f).2]

end KV.TAutSanity
