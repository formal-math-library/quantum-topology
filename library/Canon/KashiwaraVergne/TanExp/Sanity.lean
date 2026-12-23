import Canon.KashiwaraVergne.TanExp
import Canon.Lemmas.KashiwaraVergne.Commutation
import Canon.Lemmas.KashiwaraVergne.TanExp
import Canon.Lemmas.KashiwaraVergne.TderCohomology

/-!
# Tests for tangential automorphisms

Values and properties of `KV.tanExp`, `KV.Ass.opEval`, `KV.ins` and `KV.infBraid`, following
the examples of Alekseev and Torossian: the automorphism `R = exp r` for `r = (y, 0)`, with
`R(x) = e^{-y} x e^{y}`, and the automorphisms `e^{ct}`, the conjugations by `e^{c(x + y)}`;
the tuples `r^{1,2}`, `r^{12,3}`, `t^{1,23}`; the compatibility of the coproduct and simplicial
maps with substitution, `u^{12,3}(f(x + y, z)) = (u f)(x + y, z)`; the tuple `(x, 0)` outside
`tder₂`, of zero derivation, whose image `(x, 0)^{12,3}` has the derivation of `t^{1,2}`; and
the infinitesimal braids `t^{i,j}`. For every number of strands the maps of tuples send `tder`
to `tder` and give there maps of derivations, which are homomorphisms of Lie algebras, compose
as the maps of strands do, keep special derivations, and satisfy `[u^{1,2}, v^{12,3}] = 0` for
special `u` and `d² = 0`; with infinitely many letters, a series may be evaluated at an
operator that keeps degrees and is nilpotent on each series separately.
-/

namespace KV.TanExpSanity

open KV Ass

variable {K : Type*} [Field K]

/-! ### The tangential automorphism `exp u` -/

/-- The tangential automorphism of the zero tuple is the identity. -/
theorem tanExp_zero_tuple (n : ℕ) : tanExp (0 : Fin n → Ass K (Fin n)) = 1 :=
  tanExp_zero

/-- `exp u` is multiplicative. -/
theorem tanExp_map_mul [CharZero K] {n : ℕ} (a : Fin n → Ass K (Fin n)) (f g : Ass K (Fin n)) :
    tanExp a (f * g) = tanExp a f * tanExp a g :=
  tanExp_mul a f g

/-- `exp u` fixes `1`. -/
theorem tanExp_map_one {n : ℕ} (a : Fin n → Ass K (Fin n)) : tanExp a (1 : Ass K (Fin n)) = 1 :=
  tanExp_apply_one a

/-- `exp (-u)` is a left inverse of `exp u`. -/
theorem tanExp_neg_comp [CharZero K] {n : ℕ} (a : Fin n → Ass K (Fin n)) :
    tanExp (-a) * tanExp a = 1 :=
  tanExp_neg_mul_tanExp a

/-- `exp (-u)` is a right inverse of `exp u`. -/
theorem tanExp_comp_neg [CharZero K] {n : ℕ} (a : Fin n → Ass K (Fin n)) :
    tanExp a * tanExp (-a) = 1 :=
  tanExp_mul_tanExp_neg a

/-- The exponential law for tuples whose tangential derivations commute. -/
theorem tanExp_add [CharZero K] {n : ℕ} (a b : Fin n → Ass K (Fin n))
    (h : Commute (tupleDer a) (tupleDer b)) : tanExp (a + b) = tanExp a * tanExp b :=
  tanExp_add_of_commute a b h

/-- For `r = (y, 0)`, the automorphism `R = exp r` fixes `y`. -/
theorem tanExp_r_gen_one : tanExp ![gen 1, 0] (gen 1 : Ass K (Fin 2)) = gen 1 :=
  tanExp_apply_of_tupleDer_eq_zero _ (by simp [tupleDer_gen])

/-- For `r = (y, 0)`, the term of degree two of `R(x) = e^{-y} x e^{y}` is `x y - y x`:
coefficient of `x y`. -/
theorem coeff_tanExp_r_xy : coeff [0, 1] (tanExp ![gen 1, 0] (gen 0 : Ass K (Fin 2))) = 1 := by
  rw [coeff_tanExp]
  simp [Finset.sum_range_succ, pow_succ, tupleDer_gen, tupleDer_mul, coeff_mul, coeff_gen]

/-- The same coefficient with rational coefficients: `R = exp r` sends `x` to `e^{-y} x e^{y}`,
not to `e^{y} x e^{-y}`, the image of `x` under the inverse `exp(-r)`, in which `x y` has
coefficient `-1`. -/
theorem coeff_tanExp_r_xy_rat :
    coeff [0, 1] (tanExp ![gen 1, 0] (gen 0 : Ass ℚ (Fin 2))) = 1 :=
  coeff_tanExp_r_xy

/-- Coefficient of `y x` in `R(x) = e^{-y} x e^{y}`. -/
theorem coeff_tanExp_r_yx : coeff [1, 0] (tanExp ![gen 1, 0] (gen 0 : Ass K (Fin 2))) = -1 := by
  rw [coeff_tanExp]
  simp [Finset.sum_range_succ, pow_succ, tupleDer_gen, tupleDer_mul, coeff_mul, coeff_gen]

/-- Coefficient of `x y y` in `R(x) = e^{-y} x e^{y}`: the term of degree three is
`x y y / 2 - y x y + y y x / 2`. -/
theorem coeff_tanExp_r_xyy :
    coeff [0, 1, 1] (tanExp ![gen 1, 0] (gen 0 : Ass ℚ (Fin 2))) = 1 / 2 := by
  rw [coeff_tanExp]
  simp [Finset.sum_range_succ, pow_succ, tupleDer_gen, tupleDer_mul, coeff_mul, coeff_gen]

/-- Coefficient of `y x y` in `R(x) = e^{-y} x e^{y}`. -/
theorem coeff_tanExp_r_yxy [CharZero K] :
    coeff [1, 0, 1] (tanExp ![gen 1, 0] (gen 0 : Ass K (Fin 2))) = -1 := by
  rw [coeff_tanExp]
  simp [Finset.sum_range_succ, pow_succ, tupleDer_gen, tupleDer_mul, coeff_mul, coeff_gen]
  norm_num

/-- In characteristic two the term `u ^ 2 / 2!` of `exp u` is dropped: the coefficient of
`x y y` in `R(x)`, equal to `1 / 2` in characteristic zero, is zero. -/
theorem coeff_tanExp_r_xyy_char_two (h2 : (2 : K) = 0) :
    coeff [0, 1, 1] (tanExp ![gen 1, 0] (gen 0 : Ass K (Fin 2))) = 0 := by
  rw [coeff_tanExp]
  simp [Finset.sum_range_succ, pow_succ, tupleDer_gen, tupleDer_mul, coeff_mul, coeff_gen,
    Nat.factorial, h2]

/-- The automorphism `e^{ct}` for `t = (y, x)` fixes `x + y`. -/
theorem tanExp_smul_infBraid_add (c : K) :
    tanExp (c • infBraid K 2 0 1) (gen 0 + gen 1) = gen 0 + gen 1 := by
  apply tanExp_apply_of_tupleDer_eq_zero
  rw [tupleDer_smul, LinearMap.smul_apply, map_add]
  simp [tupleDer_gen, infBraid]

/-- The automorphism `R = exp r`, `r = (y, 0)`, sends `x` to `e^{-y} x e^{y}`: an element of
`TAut_2` acts on each generator by a conjugation. -/
theorem tanExp_r_gen_zero [CharZero K] :
    tanExp ![gen 1, 0] (gen 0 : Ass K (Fin 2)) =
      GradedCompletion.exp (-gen 1) * gen 0 * GradedCompletion.exp (gen 1) :=
  KV.tanExp_r_gen_zero

/-- The automorphism `e^{ct}`, `t = (y, x)`, is the conjugation by `e^{c(x + y)}`:
`e^{ct}(x_k) = e^{-c(x + y)} x_k e^{c(x + y)}`. -/
theorem tanExp_smul_t_gen [CharZero K] (c : K) (k : Fin 2) :
    tanExp (c • ![gen 1, gen 0]) (gen k : Ass K (Fin 2)) =
      GradedCompletion.exp (-(c • (gen 0 + gen 1))) * gen k *
        GradedCompletion.exp (c • (gen 0 + gen 1)) :=
  KV.tanExp_smul_t_gen c k

/-- The value of `R` on `ch(y, x)`: `R (ch(y, x)) = ch(y, e^{-y} x e^{y}) = ch(x, y)`. -/
theorem tanExp_r_ch [CharZero K] :
    tanExp ![gen 1, 0] (ch (gen 1) (gen 0) : Ass K (Fin 2)) = ch (gen 0) (gen 1) :=
  KV.tanExp_r_ch

/-- Proposition 8.1 of the source, `R R^{2,1} = exp θ` for the inner derivation `θ` with
generator `ch(x, y)`: the composite of `R` and of `R` with `x` and `y` interchanged is the
conjugation by `e^x e^y = e^{ch(x, y)}`. -/
theorem tanExp_r_mul_swap [CharZero K] :
    (tanExp ![gen 1, 0] * subst ![gen 1, gen 0] * tanExp ![gen 1, 0] *
      subst ![gen 1, gen 0] : Module.End K (Ass K (Fin 2))) =
      LinearMap.mulLeft K (GradedCompletion.exp (-gen 1) * GradedCompletion.exp (-gen 0)) ∘ₗ
        LinearMap.mulRight K (GradedCompletion.exp (gen 0) * GradedCompletion.exp (gen 1)) :=
  KV.tanExp_r_mul_swap

/-- The derivation of `t = (y, x)` is the inner derivation with generator `x + y`:
`t(a) = [a, x + y]`. -/
theorem tupleDer_t_apply (a : Ass K (Fin 2)) :
    tupleDer ![gen 1, gen 0] a = a * (gen 0 + gen 1) - (gen 0 + gen 1) * a :=
  KV.tupleDer_t_apply a

/-- The first Kashiwara–Vergne equation conjugates the inner derivation `t` to the inner
derivation `θ` with generator `ch(x, y)`: if `F = exp u` satisfies `F (x + y) = ch(x, y)`, then
`F t F⁻¹ (a) = [a, ch(x, y)]`. -/
theorem tanExp_tupleDer_t_tanExp_neg [CharZero K] (u : Fin 2 → Ass K (Fin 2))
    (hF : tanExp u (gen 0 + gen 1) = ch (gen 0) (gen 1)) (a : Ass K (Fin 2)) :
    tanExp u (tupleDer ![gen 1, gen 0] (tanExp (-u) a)) =
      a * ch (gen 0) (gen 1) - ch (gen 0) (gen 1) * a := by
  have h1 : tanExp u (tanExp (-u) a) = a := by
    rw [← Module.End.mul_apply, tanExp_mul_tanExp_neg, Module.End.one_apply]
  rw [tupleDer_t_apply, map_sub, tanExp_mul, tanExp_mul, hF, h1]

/-- `exp u` commutes with the exponential of series without constant term. -/
theorem tanExp_map_exp [CharZero K] {n : ℕ} (a : Fin n → Ass K (Fin n)) {f : Ass K (Fin n)}
    (hf : coeff [] f = 0) :
    tanExp a (GradedCompletion.exp f) = GradedCompletion.exp (tanExp a f) :=
  (isFilteredAlgHom_tanExp a).map_exp hf

/-- `exp u` commutes with the Campbell–Hausdorff series: it is an automorphism of the group of
exponentials of Lie series. -/
theorem tanExp_map_ch [CharZero K] {n : ℕ} (a : Fin n → Ass K (Fin n)) {f g : Ass K (Fin n)}
    (hf : coeff [] f = 0) (hg : coeff [] g = 0) :
    tanExp a (ch f g) = ch (tanExp a f) (tanExp a g) :=
  (isFilteredAlgHom_tanExp a).map_ch hf hg

/-! ### The value `Φ(N)` of a series at operators -/

/-- The value of the series `1` is the identity. -/
theorem opEval_one_series {X Y : Type*} (N : Y → Module.End K (Ass K X)) :
    Ass.opEval (1 : Ass K Y) N = 1 :=
  opEval_one N

/-- The value of a letter at a family of tangential derivations is the derivation of that
letter. -/
theorem opEval_gen_series {n : ℕ} {Y : Type*} (a : Y → Fin n → Ass K (Fin n)) (y : Y) :
    Ass.opEval (gen y : Ass K Y) (fun y => tupleDer (a y)) = tupleDer (a y) :=
  opEval_gen _ y

/-- The value at tangential derivations is multiplicative in the series: products of series
go to composites of operators. -/
theorem opEval_mul_series {n : ℕ} {Y : Type*} (a : Y → Fin n → Ass K (Fin n)) (Φ Ψ : Ass K Y) :
    Ass.opEval (Φ * Ψ) (fun y => tupleDer (a y)) =
      Ass.opEval Φ (fun y => tupleDer (a y)) * Ass.opEval Ψ (fun y => tupleDer (a y)) :=
  opEval_mul (fun y => raisesDegree_tupleDer (a y)) Φ Ψ

/-- The value at operators that raise degrees is additive in the series. -/
theorem opEval_add_series {X Y : Type*} {N : Y → Module.End K (Ass K X)}
    (hN : ∀ y, RaisesDegree (N y)) (Φ Ψ : Ass K Y) :
    Ass.opEval (Φ + Ψ) N = Ass.opEval Φ N + Ass.opEval Ψ N :=
  opEval_add hN Φ Ψ

/-- The value of a polynomial at any operators, raising degrees or not, is its usual value in
the algebra of operators. -/
theorem opEval_polynomial {X Y : Type*} (N : Y → Module.End K (Ass K X)) (P : FreeAlgebra K Y) :
    Ass.opEval (FreeAlgebra.lift K (gen : Y → Ass K Y) P) N = FreeAlgebra.lift K N P :=
  opEval_lift_gen N P

/-- The value of a letter at the identity operator, which keeps degrees, is the identity. -/
theorem opEval_gen_id {X : Type*} :
    Ass.opEval (gen () : Ass K Unit) (fun _ => (1 : Module.End K (Ass K X))) = 1 :=
  opEval_gen _ ()

/-- The constant series `1` is kept in its degree: at the identity operator the letter `A`
sends it to `1`, whose constant term is `1`. -/
theorem coeff_opEval_gen_id :
    coeff [] (Ass.opEval (gen () : Ass ℚ Unit) (fun _ => (1 : Module.End ℚ (Ass ℚ (Fin 1)))) 1) =
      1 := by
  rw [opEval_gen_id, Module.End.one_apply, coeff_one, if_pos rfl]

/-- The regular representation: multiplying on the left by the letters raises degrees, and the
value of any series at these operators is left multiplication by that series. -/
theorem opEval_mulLeft {X : Type*} (Φ : Ass K X) :
    Ass.opEval Φ (fun x => LinearMap.mulLeft K (gen x : Ass K X)) = LinearMap.mulLeft K Φ := by
  have hN : ∀ x : X, RaisesDegree (LinearMap.mulLeft K (gen x : Ass K X)) := fun x m f hf => by
    have h := mul_mem_degreeGE (gen_mem_degreeGE_one (K := K) x) hf
    rwa [add_comm] at h
  refine LinearMap.ext fun f => ?_
  have hP : ∀ (P : FreeAlgebra K X) (g : Ass K X),
      FreeAlgebra.lift K (fun x => LinearMap.mulLeft K (gen x : Ass K X)) P g =
        FreeAlgebra.lift K (gen : X → Ass K X) P * g := by
    intro P
    induction P using FreeAlgebra.induction with
    | grade0 r => intro g; simp [Algebra.smul_def]
    | grade1 x =>
      intro g
      rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, LinearMap.mulLeft_apply]
    | mul a b ha hb =>
      intro g
      rw [map_mul, map_mul, Module.End.mul_apply, hb, ha, mul_assoc]
    | add a b ha hb =>
      intro g
      rw [map_add, map_add, LinearMap.add_apply, ha, hb, add_mul]
  have key : opEvalApply hN f =
      LinearMap.mulRight K f := by
    refine linearMap_ext_of_lift_gen (fun n Ψ hΨ => ?_) (fun n Ψ hΨ => ?_) (fun P => ?_)
    · rw [opEvalApply_apply]
      exact opEval_apply_mem_degreeGE_left hΨ hN f
    · rw [LinearMap.mulRight_apply]
      exact Ass.mul_mem_degreeGE_left hΨ f
    · rw [opEvalApply_apply, opEval_lift_gen, LinearMap.mulRight_apply, hP]
  have h := LinearMap.congr_fun key Φ
  rwa [opEvalApply_apply, LinearMap.mulRight_apply] at h

/-- Order of composition: in the value of the word `B A` at `(t^{1,2}, t^{2,3})` the derivation
of `t^{1,2}` acts first. It sends `x` to `[x, y]`, and `t^{2,3}` sends this to `[x, [y, z]]`, in
which `x y z` has coefficient `1`. -/
theorem coeff_opEval_word :
    coeff [0, 1, 2] (Ass.opEval (gen 1 * gen 0 : Ass ℚ (Fin 2))
      ![tupleDer (infBraid ℚ 3 0 1), tupleDer (infBraid ℚ 3 1 2)] (gen 0)) = 1 := by
  have hN : ∀ y : Fin 2,
      RaisesDegree (![tupleDer (infBraid ℚ 3 0 1), tupleDer (infBraid ℚ 3 1 2)] y) := by
    intro y; fin_cases y <;> exact raisesDegree_tupleDer _
  rw [opEval_mul hN, opEval_gen, opEval_gen]
  simp [tupleDer_gen, tupleDer_mul, infBraid, mul_sub, sub_mul, mul_assoc, coeff_gen_mul,
    coeff_mul_gen, coeff_gen]

/-- In the value of the word `A B` at `(t^{1,2}, t^{2,3})` the derivation of `t^{2,3}` acts
first, and it kills `x`. -/
theorem opEval_word_apply :
    Ass.opEval (gen 0 * gen 1 : Ass K (Fin 2))
      ![tupleDer (infBraid K 3 0 1), tupleDer (infBraid K 3 1 2)] (gen 0) = 0 := by
  have hN : ∀ y : Fin 2,
      RaisesDegree (![tupleDer (infBraid K 3 0 1), tupleDer (infBraid K 3 1 2)] y) := by
    intro y; fin_cases y <;> exact raisesDegree_tupleDer _
  rw [opEval_mul hN, opEval_gen, opEval_gen]
  simp [tupleDer_gen, infBraid]

/-- The constant term of the series counts: the value of `1 + A` at `(t^{1,2}, t^{2,3})` sends
`x` to `x + [x, y]`, in which the word `x` has coefficient `1`. -/
theorem coeff_opEval_one_add_gen :
    coeff [0] (Ass.opEval (1 + gen 0 : Ass ℚ (Fin 2))
      ![tupleDer (infBraid ℚ 3 0 1), tupleDer (infBraid ℚ 3 1 2)] (gen 0)) = 1 := by
  have hN : ∀ y : Fin 2,
      RaisesDegree (![tupleDer (infBraid ℚ 3 0 1), tupleDer (infBraid ℚ 3 1 2)] y) := by
    intro y; fin_cases y <;> exact raisesDegree_tupleDer _
  rw [opEval_add hN, opEval_one, opEval_gen]
  simp [tupleDer_gen, infBraid, coeff_gen, coeff_mul_gen]

/-- The value of the exponential series `e^A` at a tangential derivation `u` is the tangential
automorphism `exp u`: an infinite sum of operators. -/
theorem opEval_exp [CharZero K] {n : ℕ} (a : Fin n → Ass K (Fin n)) :
    Ass.opEval (GradedCompletion.exp (gen () : Ass K Unit)) (fun _ => tupleDer a) = tanExp a :=
  opEval_exp_gen (fun _ => a) ()

/-! ### Convergence series by series -/

/-- The geometric series `1 + A + A² + ⋯` in the letter `A`. -/
noncomputable def geometric (K : Type*) [Field K] : Ass K Unit := Ass.sum fun d => gen () ^ d

/-- The operator on series in the letters `x_0, x_1, ⋯` that keeps the linear part alone and
sends `x_(k + 1)` to `x_k` and `x_0` to `0`: it keeps degrees and is nilpotent on each series,
but none of its powers is zero. -/
noncomputable def lowering (K : Type*) [Field K] : Module.End K (Ass K ℕ) :=
  (FreeAlgebra.lift K fun k => if k = 0 then 0 else (gen (k - 1) : Ass K ℕ)).toLinearMap ∘ₗ
    GradedCompletion.component (FreeAlgebra.gradedPart K ℕ) 1

/-- The lowering operator sends `x_(k + 1)` to `x_k` and `x_0` to zero. -/
theorem lowering_gen (k : ℕ) :
    lowering K (gen k) = if k = 0 then 0 else gen (k - 1) := by
  have hι : FreeAlgebra.ι K k ∈ FreeAlgebra.gradedPart K ℕ 1 := by
    simpa [FreeAlgebra.gradedPart] using Submodule.subset_span (Set.mem_range_self k)
  have h : GradedCompletion.component (FreeAlgebra.gradedPart K ℕ) 1 (gen k : Ass K ℕ) =
      FreeAlgebra.ι K k := by
    rw [← FreeAlgebra.lift_ι_apply (R := K) (gen : ℕ → Ass K ℕ) k, component_lift_gen_of_mem hι,
      if_pos rfl]
  rw [lowering, LinearMap.comp_apply, h, AlgHom.toLinearMap_apply, FreeAlgebra.lift_ι_apply]

/-- The `d`-th power of the lowering operator sends `x_k` to `x_(k - d)`, or to zero. -/
theorem lowering_pow_gen (d k : ℕ) :
    (lowering K ^ d) (gen k) = if k < d then 0 else gen (k - d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    split_ifs with h1 h2 h2
    · rw [map_zero]
    · omega
    · rw [lowering_gen, if_pos (by omega)]
    · rw [lowering_gen, if_neg (by omega), show k - (d + 1) = k - d - 1 by omega]

/-- On each series a power of the lowering operator vanishes. -/
theorem exists_lowering_pow_eq_zero (f : Ass K ℕ) :
    ∃ M, ∀ d ≥ M, (lowering K ^ d) f = 0 := by
  let p := GradedCompletion.component (FreeAlgebra.gradedPart K ℕ) 1 f
  have hp : p ∈ FreeAlgebra.gradedPart K ℕ 1 := component_mem 1 f
  have h : ∃ M, ∀ d ≥ M,
      (lowering K ^ d) (FreeAlgebra.lift K (gen : ℕ → Ass K ℕ) p) = 0 := by
    have hp' : p ∈ Submodule.span K (Set.range (FreeAlgebra.ι K (X := ℕ))) := by
      simpa [FreeAlgebra.gradedPart] using hp
    clear_value p
    clear hp
    induction hp' using Submodule.span_induction with
    | mem q hq =>
      obtain ⟨k, rfl⟩ := hq
      exact ⟨k + 1, fun d hd => by
        rw [FreeAlgebra.lift_ι_apply, lowering_pow_gen, if_pos (by omega)]⟩
    | zero => exact ⟨0, fun d _ => by rw [map_zero, map_zero]⟩
    | add q r _ _ hq hr =>
      obtain ⟨M, hM⟩ := hq
      obtain ⟨M', hM'⟩ := hr
      exact ⟨max M M', fun d hd => by
        rw [map_add, map_add, hM d (le_of_max_le_left hd), hM' d (le_of_max_le_right hd),
          add_zero]⟩
    | smul c q _ hq =>
      obtain ⟨M, hM⟩ := hq
      exact ⟨M, fun d hd => by rw [map_smul, map_smul, hM d hd, smul_zero]⟩
  obtain ⟨M, hM⟩ := h
  refine ⟨M + 1, fun d hd => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ d by omega)
  have e : lowering K f = lowering K (FreeAlgebra.lift K (gen : ℕ → Ass K ℕ) p) := by
    rw [lowering, LinearMap.comp_apply, LinearMap.comp_apply, component_lift_gen_of_mem hp,
      if_pos rfl]
  rw [pow_succ, Module.End.mul_apply, e, ← Module.End.mul_apply, ← pow_succ]
  exact hM _ (by omega)

/-- The geometric series has the parts `A^d`. -/
theorem component_geometric (d : ℕ) :
    GradedCompletion.component (FreeAlgebra.gradedPart K Unit) d (geometric K) =
      FreeAlgebra.ι K () ^ d := by
  have hι : FreeAlgebra.ι K () ∈ FreeAlgebra.gradedPart K Unit 1 := by
    simpa [FreeAlgebra.gradedPart] using Submodule.subset_span (Set.mem_range_self ())
  have h : ∀ j, GradedCompletion.component (FreeAlgebra.gradedPart K Unit) d
      ((gen () : Ass K Unit) ^ j) = if d = j then FreeAlgebra.ι K () ^ j else 0 := fun j => by
    have hm : FreeAlgebra.ι K () ^ j ∈ FreeAlgebra.gradedPart K Unit j := by
      simpa using SetLike.pow_mem_graded j hι
    rw [← FreeAlgebra.lift_ι_apply (R := K) (gen : Unit → Ass K Unit) (), ← map_pow,
      component_lift_gen_of_mem hm]
  rw [geometric, component_sum]
  simp only [h]
  rw [Finset.sum_ite_eq, if_pos (by simp)]

/-- At each series only finitely many parts of the geometric series contribute at the lowering
operator, though none of its powers is zero. -/
theorem finite_support_geometric_lowering (f : Ass K ℕ) :
    (Function.support fun d => (GradedCompletion.component (FreeAlgebra.gradedPart K ℕ) 1 ∘ₗ
      FreeAlgebra.lift K (fun _ => lowering K)
        (GradedCompletion.component (FreeAlgebra.gradedPart K Unit) d (geometric K))) f).Finite := by
  obtain ⟨M, hM⟩ := exists_lowering_pow_eq_zero f
  refine (Finset.range M).finite_toSet.subset fun d hd => ?_
  by_contra h
  refine hd ?_
  simp only [LinearMap.comp_apply, component_geometric, map_pow, FreeAlgebra.lift_ι_apply,
    hM d (by simpa using h), map_zero]

/-- The value of the geometric series at the lowering operator exists and sends `x_2` to
`x_2 + x_1 + x_0`, although infinitely many powers of the operator are not zero: the
coefficient of `x_0` is `1`, not the default `0`. -/
theorem coeff_opEval_geometric_lowering :
    coeff [0] (Ass.opEval (geometric ℚ) (fun _ => lowering ℚ) (gen 2)) = 1 := by
  have h := LinearMap.congr_fun
    (component_opEval (geometric ℚ) (fun _ => lowering ℚ) 1) (gen 2)
  rw [pointwiseSum_apply finite_support_geometric_lowering,
    finsum_eq_sum_of_support_subset (s := Finset.range 3)] at h
  · rw [coeff_eq_repr_component]
    simp only [List.length_singleton]
    rw [← LinearMap.comp_apply, h]
    simp only [LinearMap.comp_apply, component_geometric, map_pow, FreeAlgebra.lift_ι_apply,
      map_sum, Finsupp.finsetSum_apply]
    change ∑ d ∈ Finset.range 3, coeff [0] ((lowering ℚ ^ d) (gen 2)) = 1
    simp [Finset.sum_range_succ, lowering_pow_gen, coeff_gen]
  · intro d hd
    by_contra h'
    refine hd ?_
    simp only [Finset.coe_range, Set.mem_Iio, not_lt] at h'
    simp only [LinearMap.comp_apply, component_geometric, map_pow, FreeAlgebra.lift_ι_apply,
      lowering_pow_gen, if_pos (show 2 < d by omega), map_zero]

/-- Where the sum diverges the part is zero: the geometric series at the identity. -/
theorem coeff_opEval_geometric_id :
    coeff [0] (Ass.opEval (geometric K) (fun _ => (1 : Module.End K (Ass K ℕ))) (gen 0)) = 0 := by
  have h := LinearMap.congr_fun
    (component_opEval (geometric K) (fun _ => (1 : Module.End K (Ass K ℕ))) 1) (gen 0)
  rw [pointwiseSum_of_not_forall, LinearMap.zero_apply, LinearMap.comp_apply] at h
  · rw [coeff_eq_repr_component, List.length_singleton, h]
    simp
  · intro hf
    have h0 := hf (gen 0)
    refine Set.infinite_univ (h0.subset fun d _ => ?_)
    simp only [Function.mem_support, LinearMap.comp_apply, component_geometric, map_pow,
      FreeAlgebra.lift_ι_apply, one_pow, Module.End.one_apply]
    intro h1
    have h2 := congrArg
      (fun q => (FreeAlgebra.basisFreeMonoid K ℕ).repr q (FreeMonoid.ofList [0])) h1
    simp only [map_zero, Finsupp.zero_apply] at h2
    have h3 : coeff [0] (gen 0 : Ass K ℕ) = 0 := h2
    simp [coeff_gen] at h3

/-! ### The simplicial, coproduct and permutation maps -/

/-- `u^{2,1} = (b(y, x), a(y, x))` for `u = (a, b)`. -/
theorem ins_swap (a b : Ass K (Fin 2)) :
    ins ![some 1, some 0] ![a, b] =
      ![subst ![gen 1, gen 0] b, subst ![gen 1, gen 0] a] := by
  have h : (fun l : Fin 2 => ∑ i' ∈ Finset.univ.filter fun i' =>
      ![some (1 : Fin 2), some 0] i' = some l, (gen i' : Ass K (Fin 2))) = ![gen 1, gen 0] := by
    funext l; fin_cases l <;> simp [Finset.sum_filter, Fin.sum_univ_succ]
  funext i; fin_cases i <;> simp [ins, h]

/-- `u^{3,1,2} = (b(z, x, y), c(z, x, y), a(z, x, y))` for `u = (a, b, c)`. -/
theorem ins_cycle (a b c : Ass K (Fin 3)) :
    ins ![some 1, some 2, some 0] ![a, b, c] =
      ![subst ![gen 2, gen 0, gen 1] b, subst ![gen 2, gen 0, gen 1] c,
        subst ![gen 2, gen 0, gen 1] a] := by
  have h : (fun l : Fin 3 => ∑ i' ∈ Finset.univ.filter fun i' =>
      ![some (1 : Fin 3), some 2, some 0] i' = some l, (gen i' : Ass K (Fin 3))) =
      ![gen 2, gen 0, gen 1] := by
    funext l; fin_cases l <;> simp [Finset.sum_filter, Fin.sum_univ_succ]
  funext i; fin_cases i <;> simp [ins, h]

/-- `u^{1,2} = (a(x, y), b(x, y), 0)` for `u = (a, b)`. -/
theorem ins_one_two (a b : Ass K (Fin 2)) :
    ins ![some 0, some 1, none] ![a, b] =
      ![subst ![gen 0, gen 1] a, subst ![gen 0, gen 1] b, 0] := by
  have h : (fun l : Fin 2 => ∑ i' ∈ Finset.univ.filter fun i' : Fin 3 =>
      ![some (0 : Fin 2), some 1, none] i' = some l, (gen i' : Ass K (Fin 3))) =
      ![gen 0, gen 1] := by
    funext l; fin_cases l <;> simp [Finset.sum_filter, Fin.sum_univ_succ]
  funext i; fin_cases i <;> simp [ins, h]

/-- `u^{2,3} = (0, a(y, z), b(y, z))` for `u = (a, b)`. -/
theorem ins_two_three (a b : Ass K (Fin 2)) :
    ins ![none, some 0, some 1] ![a, b] =
      ![0, subst ![gen 1, gen 2] a, subst ![gen 1, gen 2] b] := by
  have h : (fun l : Fin 2 => ∑ i' ∈ Finset.univ.filter fun i' : Fin 3 =>
      ![none, some (0 : Fin 2), some 1] i' = some l, (gen i' : Ass K (Fin 3))) =
      ![gen 1, gen 2] := by
    funext l; fin_cases l <;> simp [Finset.sum_filter, Fin.sum_univ_succ]
  funext i; fin_cases i <;> simp [ins, h]

/-- `u^{12,3} = (a(x + y, z), a(x + y, z), b(x + y, z))` for `u = (a, b)`. -/
theorem ins_coproduct_left (a b : Ass K (Fin 2)) :
    ins ![some 0, some 0, some 1] ![a, b] =
      ![subst ![gen 0 + gen 1, gen 2] a, subst ![gen 0 + gen 1, gen 2] a,
        subst ![gen 0 + gen 1, gen 2] b] := by
  have h : (fun l : Fin 2 => ∑ i' ∈ Finset.univ.filter fun i' : Fin 3 =>
      ![some (0 : Fin 2), some 0, some 1] i' = some l, (gen i' : Ass K (Fin 3))) =
      ![gen 0 + gen 1, gen 2] := by
    funext l; fin_cases l <;> simp [Finset.sum_filter, Fin.sum_univ_succ]
  funext i; fin_cases i <;> simp [ins, h]

/-- `u^{1,23} = (a(x, y + z), b(x, y + z), b(x, y + z))` for `u = (a, b)`. -/
theorem ins_coproduct_right (a b : Ass K (Fin 2)) :
    ins ![some 0, some 1, some 1] ![a, b] =
      ![subst ![gen 0, gen 1 + gen 2] a, subst ![gen 0, gen 1 + gen 2] b,
        subst ![gen 0, gen 1 + gen 2] b] := by
  have h : (fun l : Fin 2 => ∑ i' ∈ Finset.univ.filter fun i' : Fin 3 =>
      ![some (0 : Fin 2), some 1, some 1] i' = some l, (gen i' : Ass K (Fin 3))) =
      ![gen 0, gen 1 + gen 2] := by
    funext l; fin_cases l <;> simp [Finset.sum_filter, Fin.sum_univ_succ]
  funext i; fin_cases i <;> simp [ins, h]

/-- `r^{1,2} = (y, 0, 0)` for `r = (y, 0)`. -/
theorem ins_r_one_two :
    ins ![some 0, some 1, none] ![(gen 1 : Ass ℚ (Fin 2)), 0] = ![gen 1, 0, 0] := by
  funext i; fin_cases i <;>
    simp [ins, Finset.sum_filter, Fin.sum_univ_succ, subst_gen_of_coeff_nil, coeff_gen]

/-- `r^{2,3} = (0, z, 0)` for `r = (y, 0)`. -/
theorem ins_r_two_three :
    ins ![none, some 0, some 1] ![(gen 1 : Ass K (Fin 2)), 0] = ![0, gen 2, 0] := by
  funext i; fin_cases i <;>
    simp [ins, Finset.sum_filter, Fin.sum_univ_succ, subst_gen_of_coeff_nil, coeff_gen]

/-- `r^{1,3} = (z, 0, 0)` for `r = (y, 0)`. -/
theorem ins_r_one_three :
    ins ![some 0, none, some 1] ![(gen 1 : Ass K (Fin 2)), 0] = ![gen 2, 0, 0] := by
  funext i; fin_cases i <;>
    simp [ins, Finset.sum_filter, Fin.sum_univ_succ, subst_gen_of_coeff_nil, coeff_gen]

/-- `r^{12,3} = (z, z, 0)` for `r = (y, 0)`. -/
theorem ins_r_coproduct_left :
    ins ![some 0, some 0, some 1] ![(gen 1 : Ass K (Fin 2)), 0] = ![gen 2, gen 2, 0] := by
  funext i; fin_cases i <;>
    simp [ins, Finset.sum_filter, Fin.sum_univ_succ, subst_gen_of_coeff_nil, coeff_gen]

/-- `r^{1,23} = (y + z, 0, 0)` for `r = (y, 0)`. -/
theorem ins_r_coproduct_right :
    ins ![some 0, some 1, some 1] ![(gen 1 : Ass K (Fin 2)), 0] = ![gen 1 + gen 2, 0, 0] := by
  funext i; fin_cases i <;>
    simp [ins, Finset.sum_filter, Fin.sum_univ_succ, subst_gen_of_coeff_nil, coeff_gen]

/-- `r^{1,23} = (y + z, 0, 0)` with rational coefficients: the old variable `y` is replaced
by the sum of the two new strands over it, not by one of them. -/
theorem ins_r_coproduct_right_rat :
    ins ![some 0, some 1, some 1] ![(gen 1 : Ass ℚ (Fin 2)), 0] = ![gen 1 + gen 2, 0, 0] :=
  ins_r_coproduct_right

/-- `r^{12,3} = r^{1,3} + r^{2,3}` for `r = (y, 0)`. -/
theorem ins_r_coproduct_left_eq_add :
    ins ![some 0, some 0, some 1] ![(gen 1 : Ass K (Fin 2)), 0] =
      ins ![some 0, none, some 1] ![(gen 1 : Ass K (Fin 2)), 0] +
        ins ![none, some 0, some 1] ![(gen 1 : Ass K (Fin 2)), 0] := by
  funext i; fin_cases i <;>
    simp [ins, Finset.sum_filter, Fin.sum_univ_succ, subst_gen_of_coeff_nil, coeff_gen]

/-- The maps of tuples are additive. -/
theorem ins_add {m n : ℕ} (s : Fin n → Option (Fin m)) (a b : Fin m → Ass K (Fin m)) :
    ins s (a + b) = ins s a + ins s b := by
  funext i
  simp only [ins, Pi.add_apply]
  cases s i <;> simp

/-- Outside `tder` the maps of tuples are maps of tuples and not of derivations. The tuple
`(x, 0)`, which the normalisation of `tder₂` leaves out, has the zero derivation, while its
image `(x, 0)^{12,3} = (x + y, x + y, 0)` has the derivation of `t^{1,2}`, which is not
zero. -/
theorem tupleDer_ins_coproduct_left_gen_zero :
    tupleDer ![(gen 0 : Ass K (Fin 2)), 0] = 0 ∧
      ins ![some 0, some 0, some 1] ![(gen 0 : Ass K (Fin 2)), 0] =
        ![gen 0 + gen 1, gen 0 + gen 1, 0] ∧
      tupleDer (ins ![some 0, some 0, some 1] ![(gen 0 : Ass K (Fin 2)), 0]) =
        tupleDer (infBraid K 3 0 1) ∧
      tupleDer (infBraid K 3 0 1) ≠ 0 := by
  have hins : ins ![some 0, some 0, some 1] ![(gen 0 : Ass K (Fin 2)), 0] =
      ![gen 0 + gen 1, gen 0 + gen 1, 0] := by
    funext i; fin_cases i <;>
      simp [ins, Finset.sum_filter, Fin.sum_univ_succ, subst_gen_of_coeff_nil, coeff_gen]
  refine ⟨?_, hins, ?_, ?_⟩
  · rw [← tupleDer_zero]
    apply tupleDer_congr
    intro k
    fin_cases k <;> simp
  · rw [hins]
    apply tupleDer_congr
    intro k
    fin_cases k <;> simp [infBraid, mul_add, add_mul]
  · intro h
    have h1 := congrArg (fun T : Module.End K (Ass K (Fin 3)) => coeff [0, 1] (T (gen 0))) h
    simp [tupleDer_gen, infBraid, coeff_mul_gen, coeff_gen] at h1

/-- The formula of the source for the permutation maps, in any number of strands:
`u^σ = (a_{σ⁻¹(1)}(x_{σ(1)}, …, x_{σ(n)}), …, a_{σ⁻¹(n)}(x_{σ(1)}, …, x_{σ(n)}))`. -/
theorem ins_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (a : Fin n → Ass K (Fin n)) (k : Fin n) :
    ins (fun i => some (σ.symm i)) a k = subst (fun l => gen (σ l)) (a (σ.symm k)) := by
  have h : strandSum K (fun i => some (σ.symm i)) = fun l => gen (σ l) := by
    funext l
    simp [strandSum, Finset.sum_filter, Equiv.symm_apply_eq]
  rw [ins_apply_of_eq_some (s := fun i => some (σ.symm i)) a (l := σ.symm k) rfl, h]

/-- The formula of the source for the simplicial map into any number of strands:
`u^{1,2,…,n-1} = (a_1, …, a_{n-1}, 0)`. -/
theorem ins_simplicial {n : ℕ} (a : Fin n → Ass K (Fin n)) :
    ins (Fin.snoc (fun i => some i) none : Fin (n + 1) → Option (Fin n)) a =
      Fin.snoc (fun i => subst (fun l => gen l.castSucc) (a i)) 0 := by
  have h : strandSum K (Fin.snoc (fun i => some i) none : Fin (n + 1) → Option (Fin n)) =
      fun l => gen l.castSucc := by
    funext l
    simp [strandSum, Finset.sum_filter, Fin.sum_univ_castSucc]
  funext i
  induction i using Fin.lastCases with
  | last => rw [ins_apply_of_eq_none a (by simp)]; simp
  | cast i => rw [ins_apply_of_eq_some a (l := i) (by simp), h]; simp

/-- The formula of the source for the coproduct map into any number of strands:
`u^{12,3,…,n} = (a_1(x_1 + x_2, x_3, …), a_1(x_1 + x_2, x_3, …), a_2(x_1 + x_2, x_3, …), …)`. -/
theorem ins_coproduct {n : ℕ} (a : Fin (n + 1) → Ass K (Fin (n + 1))) :
    ins (Fin.cons (some 0) fun i => some i : Fin (n + 2) → Option (Fin (n + 1))) a =
      Fin.cons (subst (Fin.cons (gen 0 + gen 1) fun l => gen l.succ.succ) (a 0))
        fun i => subst (Fin.cons (gen 0 + gen 1) fun l => gen l.succ.succ) (a i) := by
  have h : strandSum K (Fin.cons (some 0) fun i => some i : Fin (n + 2) → Option (Fin (n + 1))) =
      Fin.cons (gen 0 + gen 1) fun l => gen l.succ.succ := by
    funext l
    induction l using Fin.cases with
    | zero => simp [strandSum, Finset.sum_filter, Fin.sum_univ_succ]
    | succ l => simp [strandSum, Finset.sum_filter, Fin.sum_univ_succ, (Fin.succ_ne_zero l).symm]
  funext i
  induction i using Fin.cases with
  | zero => rw [ins_apply_of_eq_some a (l := 0) (by simp), h]; simp
  | succ i => rw [ins_apply_of_eq_some a (l := i) (by simp), h]; simp

/-- The maps send the tuples of tangential derivations to such tuples: they are maps
`tder_m → tder_n`. -/
theorem ins_mem_tder_of_mem {m n : ℕ} (s : Fin n → Option (Fin m)) {a : Fin m → Ass K (Fin m)}
    (ha : a ∈ tder K m) : ins s a ∈ tder K n :=
  ins_mem_tder s ha

/-- They are maps of derivations: every tangential derivation, given by any Lie series `a_k`
with `u(x_k) = [x_k, a_k]`, has exactly one image, the derivation of the image of a tuple in
`tder` that represents it. For `(x, 0)`, of zero derivation, that tuple is zero, and so is the
image. -/
theorem existsUnique_ins_derivation {m n : ℕ} (s : Fin n → Option (Fin m))
    {a : Fin m → Ass K (Fin m)} (ha : ∀ k, a k ∈ lie K (Fin m)) :
    ∃! D : Module.End K (Ass K (Fin n)),
      ∃ b ∈ tder K m, tupleDer b = tupleDer a ∧ tupleDer (ins s b) = D := by
  obtain ⟨b, hb, hba⟩ := exists_mem_tder_tupleDer_eq ha
  refine ⟨_, ⟨b, hb, hba, rfl⟩, ?_⟩
  rintro D ⟨c, hc, hca, rfl⟩
  rw [tupleDer_injOn_tder hc hb (hca.trans hba.symm)]

/-- The image of the zero derivation is zero, whichever tuple in `tder` represents it: in
`tder` the tuple `(x, 0)^{12,3}` does not occur. -/
theorem ins_eq_zero_of_tupleDer_eq_zero {m n : ℕ} (s : Fin n → Option (Fin m))
    {a : Fin m → Ass K (Fin m)} (ha : a ∈ tder K m) (h : tupleDer a = 0) : ins s a = 0 := by
  rw [eq_zero_of_tupleDer_eq_zero ha h, KV.ins_zero]

/-- They are homomorphisms of Lie algebras, `[u, v]^s = [u^s, v^s]`: if the tuple `c` of `tder`
has the derivation `[u, v]`, then its image has the derivation `[u^s, v^s]`. -/
theorem ins_bracket {m n : ℕ} (s : Fin n → Option (Fin m)) {a b c : Fin m → Ass K (Fin m)}
    (ha : a ∈ tder K m) (hb : b ∈ tder K m) (hc : c ∈ tder K m)
    (h : tupleDer c = tupleDer a * tupleDer b - tupleDer b * tupleDer a) :
    tupleDer (ins s c) = tupleDer (ins s a) * tupleDer (ins s b) -
      tupleDer (ins s b) * tupleDer (ins s a) := by
  have e : c = tbr a b :=
    tupleDer_injOn_tder hc (tbr_mem_tder ha hb) (h.trans (tupleDer_tbr a b).symm)
  rw [e, ins_tbr, tupleDer_tbr]

/-- The image of the tuple `u(b_k) - v(a_k) + [a_k, b_k]` of `[u, v]` is the tuple of the
same form of the images, for all tuples of series. -/
theorem ins_bracket_tuple {m n : ℕ} (s : Fin n → Option (Fin m)) (a b : Fin m → Ass K (Fin m)) :
    ins s (fun k => tupleDer a (b k) - tupleDer b (a k) + (a k * b k - b k * a k)) =
      fun i => tupleDer (ins s a) (ins s b i) - tupleDer (ins s b) (ins s a i) +
        (ins s a i * ins s b i - ins s b i * ins s a i) :=
  ins_tbr s a b

/-- The maps compose as the maps of strands do: with the formula for permutations this gives
the action of `S_n` and the further simplicial and coproduct maps. -/
theorem ins_comp {m n p : ℕ} (t : Fin p → Option (Fin n)) (s : Fin n → Option (Fin m))
    (a : Fin m → Ass K (Fin m)) : ins t (ins s a) = ins (fun i => (t i).bind s) a :=
  ins_ins t s a

/-- The identity of the strands gives the identity map of tuples. -/
theorem ins_id {n : ℕ} (a : Fin n → Ass K (Fin n)) : ins some a = a := by
  funext i
  have h : strandSum K (some : Fin n → Option (Fin n)) = gen := by
    funext l
    simp [strandSum, Finset.sum_filter]
  rw [ins_apply_of_eq_some a (l := i) rfl, h, subst_gen_self]

/-- The simplicial, coproduct and permutation maps keep special derivations: if `u` kills the
sum of all the variables, so does `u^s`. -/
theorem tupleDer_ins_sum_gen {m n : ℕ} (s : Fin n → Option (Fin m)) {a : Fin m → Ass K (Fin m)}
    (ha : tupleDer a (∑ l, gen l) = 0) : tupleDer (ins s a) (∑ i, gen i) = 0 := by
  have h1 : tupleDer (ins s a) (∑ l, strandSum K s l) = 0 := by
    have h2 : ∑ l, strandSum K s l = subst (strandSum K s) (∑ l, gen l) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun l _ =>
        (subst_gen_of_coeff_nil (coeff_nil_strandSum s l)).symm
    rw [h2, tupleDer_ins_subst, ha, map_zero]
  rw [map_sum] at h1 ⊢
  rw [← h1]
  simp only [strandSum, map_sum, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases h : s i with _ | l
  · simp [tupleDer_gen, ins_apply_of_eq_none a h]
  · rw [Finset.sum_eq_single l (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
    simp

/-- The computation after Example 3.5: `[u^{1,2}, v^{12,3}] = 0` for `u` special. -/
theorem commute_ins_one_two_coproduct (u v : Fin 2 → Ass K (Fin 2))
    (hu : tupleDer u (gen 0 + gen 1) = 0) :
    Commute (tupleDer (ins ![some 0, some 1, none] u))
      (tupleDer (ins ![some 0, some 0, some 1] v)) :=
  commute_tupleDer_ins_of_special ![some 0, some 0, some 1] ![some 0, some 1, none] 0
    (by decide) (by rwa [Fin.sum_univ_two]) v

/-- The general form `[u^{1,2,…,n}, v^{12…n,n+1,…,n+m}] = 0` of that computation, for `u`
special in `n` variables and `v` in `m + 1` variables. -/
theorem commute_ins_simplicial_coproduct {n m : ℕ} (u : Fin n → Ass K (Fin n))
    (hu : tupleDer u (∑ l, gen l) = 0) (v : Fin (m + 1) → Ass K (Fin (m + 1))) :
    Commute (tupleDer (ins (Fin.append (fun i : Fin n => some i) fun _ : Fin m => none) u))
      (tupleDer (ins (Fin.append (fun _ : Fin n => some 0) fun l : Fin m => some l.succ) v)) :=
  commute_tupleDer_ins_of_special _ _ 0
    (fun i => by induction i using Fin.addCases <;> simp [Fin.succ_ne_zero]) hu v

/-- The alternating sum `du = u^{2,3} - u^{12,3} + u^{1,23} - u^{1,2}` squares to zero with the
one of the next degree. -/
theorem ins_differential_squared (u : Fin 2 → Ass K (Fin 2)) :
    let w : Fin 3 → Ass K (Fin 3) := ins ![none, some 0, some 1] u -
      ins ![some 0, some 0, some 1] u + ins ![some 0, some 1, some 1] u -
      ins ![some 0, some 1, none] u
    ins ![none, some 0, some 1, some 2] w - ins ![some 0, some 0, some 1, some 2] w +
      ins ![some 0, some 1, some 1, some 2] w - ins ![some 0, some 1, some 2, some 2] w +
      ins ![some 0, some 1, some 2, none] w = 0 :=
  dThree_dTwo u

/-- Theorem 3.1: `r` and `t` are cocycles, `dr = 0` and `dt = 0`. -/
theorem ins_differential_r_t :
    (ins ![none, some 0, some 1] ![(gen 1 : Ass K (Fin 2)), 0] -
        ins ![some 0, some 0, some 1] ![(gen 1 : Ass K (Fin 2)), 0] +
        ins ![some 0, some 1, some 1] ![(gen 1 : Ass K (Fin 2)), 0] -
        ins ![some 0, some 1, none] ![(gen 1 : Ass K (Fin 2)), 0] = 0) ∧
      ins ![none, some 0, some 1] (infBraid K 2 0 1) -
        ins ![some 0, some 0, some 1] (infBraid K 2 0 1) +
        ins ![some 0, some 1, some 1] (infBraid K 2 0 1) -
        ins ![some 0, some 1, none] (infBraid K 2 0 1) = 0 := by
  constructor <;>
    (funext i; fin_cases i <;>
      simp [ins, infBraid, Finset.sum_filter, Fin.sum_univ_succ, subst_gen_of_coeff_nil,
        coeff_gen])

/-- Proposition 3.2, the classical Yang–Baxter equation for `r = (y, 0)`:
`[r^{1,2}, r^{1,3}] + [r^{1,2}, r^{2,3}] + [r^{1,3}, r^{2,3}] = 0`. -/
theorem ins_r_classical_yangBaxter :
    let a := tupleDer (ins ![some 0, some 1, none] ![(gen 1 : Ass K (Fin 2)), 0])
    let b := tupleDer (ins ![some 0, none, some 1] ![(gen 1 : Ass K (Fin 2)), 0])
    let c := tupleDer (ins ![none, some 0, some 1] ![(gen 1 : Ass K (Fin 2)), 0])
    (a * b - b * a) + (a * c - c * a) + (b * c - c * b) = 0 := by
  intro a b c
  simp only [a, b, c, ← tupleDer_tbr, ← tupleDer_add]
  rw [← tupleDer_zero]
  apply tupleDer_congr
  intro k
  fin_cases k <;>
    simp [tbr, ins, Finset.sum_filter, Fin.sum_univ_succ, subst_gen_of_coeff_nil, coeff_gen,
      tupleDer_gen]

/-- The coproduct map `u ↦ u^{12,3}` and the substitution `f ↦ f(x + y, z)`:
`u^{12,3}(f(x + y, z)) = (u f)(x + y, z)`. -/
theorem tupleDer_ins_coproduct_left_subst (u : Fin 2 → Ass K (Fin 2)) (f : Ass K (Fin 2)) :
    tupleDer (ins ![some 0, some 0, some 1] u) (subst ![gen 0 + gen 1, gen 2] f) =
      subst ![gen 0 + gen 1, gen 2] (tupleDer u f) := by
  have b : strandSum K (![some 0, some 0, some 1] : Fin 3 → Option (Fin 2)) =
      ![gen 0 + gen 1, gen 2] := by
    funext l; fin_cases l <;> simp [strandSum, Finset.sum_filter, Fin.sum_univ_succ]
  have h := tupleDer_ins_subst ![some 0, some 0, some 1] u f
  rwa [b] at h

/-- The same for the tangential automorphisms: `F^{12,3}(f(x + y, z)) = (F f)(x + y, z)` for
`F = exp u`. -/
theorem tanExp_ins_coproduct_left_subst (u : Fin 2 → Ass K (Fin 2)) (f : Ass K (Fin 2)) :
    tanExp (ins ![some 0, some 0, some 1] u) (subst ![gen 0 + gen 1, gen 2] f) =
      subst ![gen 0 + gen 1, gen 2] (tanExp u f) := by
  have b : strandSum K (![some 0, some 0, some 1] : Fin 3 → Option (Fin 2)) =
      ![gen 0 + gen 1, gen 2] := by
    funext l; fin_cases l <;> simp [strandSum, Finset.sum_filter, Fin.sum_univ_succ]
  have h := tanExp_ins_subst ![some 0, some 0, some 1] u f
  rwa [b] at h

/-- The simplicial map `u ↦ u^{2,3}` and the substitution `f ↦ f(y, z)`:
`F^{2,3}(f(y, z)) = (F f)(y, z)` for `F = exp u`. -/
theorem tanExp_ins_two_three_subst (u : Fin 2 → Ass K (Fin 2)) (f : Ass K (Fin 2)) :
    tanExp (ins ![none, some 0, some 1] u) (subst ![gen 1, gen 2] f) =
      subst ![gen 1, gen 2] (tanExp u f) := by
  have b : strandSum K (![none, some 0, some 1] : Fin 3 → Option (Fin 2)) =
      ![gen 1, gen 2] := by
    funext l; fin_cases l <;> simp [strandSum, Finset.sum_filter, Fin.sum_univ_succ]
  have h := tanExp_ins_subst ![none, some 0, some 1] u f
  rwa [b] at h

/-- `t^{2,1} = t` for the tangential automorphisms: exchanging the two variables in `e^{ct}`,
`t = (y, x)`, gives `e^{ct}`. -/
theorem subst_swap_mul_tanExp_smul_t [CharZero K] (c : K) :
    (subst ![gen 1, gen 0] : Module.End K (Ass K (Fin 2))) * tanExp (c • ![gen 1, gen 0]) *
      subst ![gen 1, gen 0] = tanExp (c • ![gen 1, gen 0]) :=
  KV.subst_swap_mul_tanExp_smul_t c

/-! ### The infinitesimal braids `t^{i,j}` -/

/-- `t^{i,j} = t^{j,i}`. -/
theorem infBraid_comm (n : ℕ) (i j : Fin n) : infBraid K n i j = infBraid K n j i :=
  KV.infBraid_comm n i j

/-- The tuple `t = (y, x)` in two variables. -/
theorem infBraid_two : infBraid ℚ 2 0 1 = ![gen 1, gen 0] := by
  funext k; fin_cases k <;> simp [infBraid]

/-- `t^{1,2} = (y, x, 0)`. -/
theorem infBraid_three_one_two : infBraid K 3 0 1 = ![gen 1, gen 0, 0] := by
  funext k; fin_cases k <;> simp [infBraid]

/-- `t^{1,3} = (z, 0, x)`. -/
theorem infBraid_three_one_three : infBraid K 3 0 2 = ![gen 2, 0, gen 0] := by
  funext k; fin_cases k <;> simp [infBraid]

/-- `t^{2,3} = (0, z, y)`. -/
theorem infBraid_three_two_three : infBraid K 3 1 2 = ![0, gen 2, gen 1] := by
  funext k; fin_cases k <;> simp [infBraid]

/-- `t^{1,2}` is the image of `t` under the simplicial map `u ↦ u^{1,2}`. -/
theorem ins_infBraid_one_two :
    ins ![some 0, some 1, none] (infBraid K 2 0 1) = infBraid K 3 0 1 := by
  funext i; fin_cases i <;>
    simp [ins, infBraid, Finset.sum_filter, Fin.sum_univ_succ, subst_gen_of_coeff_nil, coeff_gen]

/-- `t^{2,3}` is the image of `t` under the simplicial map `u ↦ u^{2,3}`. -/
theorem ins_infBraid_two_three :
    ins ![none, some 0, some 1] (infBraid K 2 0 1) = infBraid K 3 1 2 := by
  funext i; fin_cases i <;>
    simp [ins, infBraid, Finset.sum_filter, Fin.sum_univ_succ, subst_gen_of_coeff_nil, coeff_gen]

/-- `t^{12,3} = (z, z, x + y) = t^{1,3} + t^{2,3}`. -/
theorem ins_infBraid_coproduct_left :
    ins ![some 0, some 0, some 1] (infBraid K 2 0 1) = infBraid K 3 0 2 + infBraid K 3 1 2 := by
  funext i; fin_cases i <;>
    simp [ins, infBraid, Finset.sum_filter, Fin.sum_univ_succ, subst_gen_of_coeff_nil, coeff_gen]

/-- `t^{1,23} = (y + z, x, x) = t^{1,2} + t^{1,3}`. -/
theorem ins_infBraid_coproduct_right :
    ins ![some 0, some 1, some 1] (infBraid K 2 0 1) = infBraid K 3 0 1 + infBraid K 3 0 2 := by
  funext i; fin_cases i <;>
    simp [ins, infBraid, Finset.sum_filter, Fin.sum_univ_succ, subst_gen_of_coeff_nil, coeff_gen]

/-- The derivation of `t^{i,j}` sends `x_i` to `[x_i, x_j]`. -/
theorem tupleDer_infBraid_gen_left {n : ℕ} (i j : Fin n) :
    tupleDer (infBraid K n i j) (gen i) = gen i * gen j - gen j * gen i := by
  simp [tupleDer_gen, infBraid]

/-- The derivation of `t^{i,j}` sends `x_j` to `[x_j, x_i]`. -/
theorem tupleDer_infBraid_gen_right {n : ℕ} (i j : Fin n) :
    tupleDer (infBraid K n i j) (gen j) = gen j * gen i - gen i * gen j := by
  rw [infBraid_comm, tupleDer_infBraid_gen_left]

/-- The derivation of `t^{i,j}` kills the other variables. -/
theorem tupleDer_infBraid_gen_of_ne {n : ℕ} {i j k : Fin n} (hi : k ≠ i) (hj : k ≠ j) :
    tupleDer (infBraid K n i j) (gen k) = 0 := by
  simp [tupleDer_gen, infBraid, hi, hj]

/-- The derivation of `t^{i,j}` kills `x_i + x_j`. -/
theorem tupleDer_infBraid_add {n : ℕ} (i j : Fin n) :
    tupleDer (infBraid K n i j) (gen i + gen j) = 0 := by
  rw [map_add, tupleDer_infBraid_gen_left, tupleDer_infBraid_gen_right]
  abel

/-- For `i = j` the tangential derivation of the tuple `t^{i,i}` is zero. -/
theorem tupleDer_infBraid_self (n : ℕ) (i : Fin n) : tupleDer (infBraid K n i i) = 0 := by
  rw [← tupleDer_zero]
  apply tupleDer_congr
  intro k
  by_cases hk : k = i <;> simp [infBraid, hk]

/-- Relation (11) of the source, `[t^{i,j}, t^{k,l}] = 0` for `k, l ≠ i, j`: the derivations
of the infinitesimal braids of two disjoint pairs of strands commute. -/
theorem commute_tupleDer_infBraid_disjoint {n : ℕ} {i j k l : Fin n} (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) :
    Commute (tupleDer (infBraid K n i j)) (tupleDer (infBraid K n k l)) :=
  commute_tupleDer_infBraid_of_disjoint hik hil hjk hjl

/-- Relation (12) of the source, `[t^{i,j} + t^{i,k}, t^{j,k}] = 0` for three distinct strands
`i`, `j`, `k`. -/
theorem commute_tupleDer_infBraid_add_left {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) :
    Commute (tupleDer (infBraid K n i j + infBraid K n i k)) (tupleDer (infBraid K n j k)) := by
  have h := commute_tupleDer_infBraid_add (K := K) hjk hij.symm hik.symm
  rw [infBraid_comm n j i, infBraid_comm n k i] at h
  exact h.symm

/-- The derivations of `t^{1,2}` and `t^{2,3}` do not commute. -/
theorem not_commute_tupleDer_infBraid :
    ¬ Commute (tupleDer (infBraid K 3 0 1)) (tupleDer (infBraid K 3 1 2)) := by
  intro h
  have h1 := congrArg (fun T : Module.End K (Ass K (Fin 3)) => coeff [0, 1, 2] (T (gen 0))) h.eq
  simp [tupleDer_gen, tupleDer_mul, infBraid, mul_sub, sub_mul, mul_assoc, coeff_gen_mul,
    coeff_mul_gen, coeff_gen] at h1

end KV.TanExpSanity
