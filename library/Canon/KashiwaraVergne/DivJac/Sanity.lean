import Canon.KashiwaraVergne.DivJac
import Canon.KashiwaraVergne.Tder.Sanity
import Canon.Lemmas.KashiwaraVergne.TderExamples

/-!
# Tests for the divergence and the map `j` on tangential derivations

Values and properties of the pair `KV.divJac K n`:

* its members are the divergence `KV.div` and the cocycle `KV.jac` of the library on the
  tuples of `tder_n`;
* the formulas: `div D = ∑ k, tr ((∂_k a_k) x_k)`; a tangential derivation acts on classes in
  `tr_n`; `j(e^D)` is the class of `∑ m, D^m f / (m + 1)!` for every representative `f` of
  `div D`, and it starts as `div D + (D · div D) / 2`;
* values: both members vanish at `r = (y, 0)` and `t = (y, x)`, and at every tangential
  derivation in one variable; at `D = ([x, y], 0)` the divergence is `-tr (x y)`, not zero,
  while `j(e^D)` also contains the cyclic word `x y x y`, with coefficient `1`; at
  `s D` the coefficients in `j` are `-s` and `s ^ 2`, so the second member is not linear;
* properties: the divergence is a cocycle of Lie algebras, `div [D, E] = D · div E - E · div D`;
  the second member is a cocycle of groups, `j(g h) = j(g) + g · j(h)`, depends only on the
  automorphism `e^D`, satisfies `j(g⁻¹) = -g⁻¹ · j(g)`, and vanishes exactly when the
  divergence does.
-/

namespace KV.DivJacSanity

open KV Ass

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

/-! ### The two members and the notions of the library -/

/-- The first member is the divergence of the library on the tuples of `tder_n`. -/
theorem divJac_fst_apply (u : tder K n) :
    (divJac K n).1 u = div (u : Fin n → Ass K (Fin n)) :=
  rfl

/-- The second member is the cocycle `j` of the library on the tuples of `tder_n`. -/
theorem divJac_snd_apply (u : tder K n) :
    (divJac K n).2 u = jac (u : Fin n → Ass K (Fin n)) :=
  rfl

/-! ### The formulas -/

/-- The divergence with the generators on the right: `div D = ∑ k, tr ((∂_k a_k) x_k)` for the
tangential derivation `D` with tuple `(a_1, …, a_n)`. -/
theorem divJac_fst_eq_sum (u : tder K n) :
    (divJac K n).1 u =
      ∑ k, tr.mk (partialDeriv k ((u : Fin n → Ass K (Fin n)) k) * gen k) :=
  div_eq_sum_mk_mul_gen _

/-- The divergence with the generators on the left: `div D = ∑ k, tr (x_k (∂_k a_k))`. -/
theorem divJac_fst_eq_sum_gen_mul (u : tder K n) :
    (divJac K n).1 u =
      ∑ k, tr.mk (gen k * partialDeriv k ((u : Fin n → Ass K (Fin n)) k)) := by
  rw [divJac_fst_apply, div_apply, map_sum]

omit [CharZero K] in
/-- A tangential derivation acts on `tr_n`: series with the same class have images with the
same class. -/
theorem mk_tupleDer_eq_of_mk_eq (u : tder K n) {f g : Ass K (Fin n)}
    (h : tr.mk f = tr.mk g) :
    tr.mk (tupleDer (u : Fin n → Ass K (Fin n)) f) =
      tr.mk (tupleDer (u : Fin n → Ass K (Fin n)) g) :=
  tr.mk_tupleDer_eq_of_mk_eq _ h

/-- The series of `j`: for every series `f` whose class is `div D`, the value `j(e^D)` is the
class of `∑ m, D^m f / (m + 1)!`. -/
theorem divJac_snd_eq_mk_sum (u : tder K n) {f : Ass K (Fin n)}
    (hf : tr.mk f = (divJac K n).1 u) :
    (divJac K n).2 u = tr.mk (Ass.sum fun m => ((m + 1).factorial : K)⁻¹ •
      (tupleDer (u : Fin n → Ass K (Fin n)) ^ m) f) :=
  jac_eq_mk_sum _ hf

/-- If `D` kills a representative of its divergence, then `j(e^D) = div D`: only the first
term of the series is left. -/
theorem divJac_snd_eq_fst_of_tupleDer_eq_zero (u : tder K n)
    (h : tupleDer (u : Fin n → Ass K (Fin n))
      (∑ k, gen k * partialDeriv k ((u : Fin n → Ass K (Fin n)) k)) = 0) :
    (divJac K n).2 u = (divJac K n).1 u :=
  jac_eq_div_of_tupleDer_eq_zero h

/-- The first terms `j(e^D) = div D + (D · div D) / 2 + ⋯`: if the members of the tuple of `D`
start in degree `e ≥ 1` and `s = ∑ k, x_k (∂_k a_k)` starts in degree `d`, the rest is the class
of a series that starts in degree `d + 2 e`. -/
theorem divJac_snd_first_terms (u : tder K n) (e d : ℕ) (he : 1 ≤ e)
    (hu : ∀ k, (u : Fin n → Ass K (Fin n)) k ∈
      GradedCompletion.degreeGE (FreeAlgebra.gradedPart K (Fin n)) e)
    (hd : ∑ k, gen k * partialDeriv k ((u : Fin n → Ass K (Fin n)) k) ∈
      GradedCompletion.degreeGE (FreeAlgebra.gradedPart K (Fin n)) d) :
    ∃ R ∈ GradedCompletion.degreeGE (FreeAlgebra.gradedPart K (Fin n)) (d + 2 * e),
      (divJac K n).2 u = (divJac K n).1 u +
        (2 : K)⁻¹ • tr.mk (tupleDer (u : Fin n → Ass K (Fin n))
          (∑ k, gen k * partialDeriv k ((u : Fin n → Ass K (Fin n)) k))) + tr.mk R :=
  exists_jac_eq he hu hd

/-! ### Values -/

/-- Both members vanish at `r = (y, 0)`. -/
theorem divJac_r :
    (divJac ℚ 2).1 ⟨![gen 1, 0], gen_one_zero_mem_tder⟩ = 0 ∧
      (divJac ℚ 2).2 ⟨![gen 1, 0], gen_one_zero_mem_tder⟩ = 0 :=
  ⟨KV.Tder.Sanity.div_r_t.1, KV.Tder.Sanity.jac_r_t.1⟩

/-- Both members vanish at `t = (y, x)`, whose derivation is inner. -/
theorem divJac_t :
    (divJac ℚ 2).1 ⟨![gen 1, gen 0], gen_one_gen_zero_mem_tder⟩ = 0 ∧
      (divJac ℚ 2).2 ⟨![gen 1, gen 0], gen_one_gen_zero_mem_tder⟩ = 0 :=
  ⟨KV.Tder.Sanity.div_r_t.2, KV.Tder.Sanity.jac_r_t.2⟩

/-- The second member vanishes at `D = 0`: `j` of the identity is zero. -/
theorem divJac_snd_zero : (divJac K n).2 0 = 0 :=
  jac_zero

/-- In one variable there is no tangential derivation but zero, and both members vanish. -/
theorem divJac_one (u : tder ℚ 1) : (divJac ℚ 1).1 u = 0 ∧ (divJac ℚ 1).2 u = 0 := by
  have hu : u = 0 :=
    Subtype.ext ((Submodule.mem_bot ℚ).mp (tder_one_eq_bot (K := ℚ) ▸ u.2))
  subst hu
  exact ⟨map_zero _, jac_zero⟩

/-- The divergence of `([x, y], 0)` is `-tr (x y)`. -/
theorem divJac_fst_commutator :
    (divJac ℚ 2).1 ⟨![gen 0 * gen 1 - gen 1 * gen 0, 0], lie_gen_zero_mem_tder⟩ =
      -tr.mk (gen 0 * gen 1) :=
  div_lie_gen_zero

/-- The divergence of `([x, y], 0)` is not zero: the cyclic word `x y` has coefficient `-1`
in it. -/
theorem divJac_fst_commutator_xy (φ : tr ℚ (Fin 2) →ₗ[ℚ] ℚ)
    (hφ : ∀ f, φ (tr.mk f) = coeff [0, 1] f + coeff [1, 0] f) :
    φ ((divJac ℚ 2).1 ⟨![gen 0 * gen 1 - gen 1 * gen 0, 0], lie_gen_zero_mem_tder⟩) = -1 := by
  rw [divJac_fst_commutator, map_neg, hφ]
  simp [coeff_gen_mul, coeff_gen]

/-- The divergence of `([x, y], 0)` has no term of degree four: the cyclic word `x y x y` has
coefficient `0` in it. -/
theorem divJac_fst_commutator_xyxy (ψ : tr ℚ (Fin 2) →ₗ[ℚ] ℚ)
    (hψ : ∀ f, ψ (tr.mk f) = coeff [0, 1, 0, 1] f + coeff [1, 0, 1, 0] f) :
    ψ ((divJac ℚ 2).1 ⟨![gen 0 * gen 1 - gen 1 * gen 0, 0], lie_gen_zero_mem_tder⟩) = 0 := by
  rw [divJac_fst_commutator, map_neg, hψ]
  simp [coeff_gen_mul, coeff_gen]

/-- For `D = ([x, y], 0)` the cyclic word `x y` has coefficient `-1` in `j(e^D)`: the term of
degree two of `j(e^D)` is `div D`. -/
theorem divJac_snd_commutator_xy (φ : tr ℚ (Fin 2) →ₗ[ℚ] ℚ)
    (hφ : ∀ f, φ (tr.mk f) = coeff [0, 1] f + coeff [1, 0] f) :
    φ ((divJac ℚ 2).2 ⟨![gen 0 * gen 1 - gen 1 * gen 0, 0], lie_gen_zero_mem_tder⟩) = -1 := by
  have h := coeff_xy_jac_smul_lie_gen_zero (1 : ℚ) φ hφ
  rwa [one_smul] at h

/-- For `D = ([x, y], 0)` the cyclic word `x y x y` has coefficient `1` in `j(e^D)`, which
therefore is not `div D`: the term `(D · div D) / 2` is `tr (x y x y) - tr (x x y y)`. -/
theorem divJac_snd_commutator_xyxy (ψ : tr ℚ (Fin 2) →ₗ[ℚ] ℚ)
    (hψ : ∀ f, ψ (tr.mk f) = coeff [0, 1, 0, 1] f + coeff [1, 0, 1, 0] f) :
    ψ ((divJac ℚ 2).2 ⟨![gen 0 * gen 1 - gen 1 * gen 0, 0], lie_gen_zero_mem_tder⟩) = 1 := by
  have h := coeff_xyxy_jac_smul_lie_gen_zero (1 : ℚ) ψ hψ
  rwa [one_smul, one_pow] at h

/-- The second member is not linear: at `2 D`, `D = ([x, y], 0)`, the cyclic word `x y x y`
has coefficient `4` in `j(e^{2 D})`, not `2`, while the divergence is linear. -/
theorem divJac_snd_two_smul_commutator_xyxy (ψ : tr ℚ (Fin 2) →ₗ[ℚ] ℚ)
    (hψ : ∀ f, ψ (tr.mk f) = coeff [0, 1, 0, 1] f + coeff [1, 0, 1, 0] f) :
    ψ ((divJac ℚ 2).2 ((2 : ℚ) •
      ⟨![gen 0 * gen 1 - gen 1 * gen 0, 0], lie_gen_zero_mem_tder⟩)) = 4 := by
  have h := coeff_xyxy_jac_smul_lie_gen_zero (2 : ℚ) ψ hψ
  rw [divJac_snd_apply]
  refine h.trans ?_
  norm_num

/-- The functionals used above exist: the sums of the coefficients of the rotations of `x y`
and of `x y x y` are functions of cyclic words. -/
theorem exists_cyclic_functionals :
    (∃ φ : tr ℚ (Fin 2) →ₗ[ℚ] ℚ, ∀ f, φ (tr.mk f) = coeff [0, 1] f + coeff [1, 0] f) ∧
      ∃ ψ : tr ℚ (Fin 2) →ₗ[ℚ] ℚ,
        ∀ f, ψ (tr.mk f) = coeff [0, 1, 0, 1] f + coeff [1, 0, 1, 0] f :=
  ⟨tr.exists_coeff_xy, tr.exists_coeff_xyxy⟩

/-! ### Cocycle properties -/

/-- The divergence is a cocycle of Lie algebras. For tangential derivations `D`, `E` with
tuples `a`, `b`, the commutator `[D, E]` is the tangential derivation with tuple
`D(b_k) - E(a_k) + [a_k, b_k]`, and `div [D, E] = D · div E - E · div D`, where `U`, `V` are the
actions of `D`, `E` on `tr_n`. -/
theorem divJac_fst_bracket (a b : tder ℚ n) :
    ∃ (c : tder ℚ n) (U V : tr ℚ (Fin n) →ₗ[ℚ] tr ℚ (Fin n)),
      tupleDer (c : Fin n → Ass ℚ (Fin n)) =
          tupleDer (a : Fin n → Ass ℚ (Fin n)) * tupleDer (b : Fin n → Ass ℚ (Fin n)) -
            tupleDer (b : Fin n → Ass ℚ (Fin n)) * tupleDer (a : Fin n → Ass ℚ (Fin n)) ∧
        (∀ f, U (tr.mk f) = tr.mk (tupleDer (a : Fin n → Ass ℚ (Fin n)) f)) ∧
        (∀ f, V (tr.mk f) = tr.mk (tupleDer (b : Fin n → Ass ℚ (Fin n)) f)) ∧
        (divJac ℚ n).1 c = U ((divJac ℚ n).1 b) - V ((divJac ℚ n).1 a) := by
  obtain ⟨hc, hd⟩ := KV.Tder.Sanity.bracket_mem_tder n a b a.2 b.2
  obtain ⟨U, V, hU, hV, h⟩ := KV.Tder.Sanity.div_cocycle n a b a.2 b.2
  exact ⟨⟨_, hc⟩, U, V, hd, hU, hV, h⟩

/-- The second member is a cocycle of groups, `j(g h) = j(g) + g · j(h)`. For `g = e^D` and
`h = e^E` the composite `g h` is `e^F` for a tangential derivation `F`, and for every such
`F`, `j(e^F) = j(e^D) + e^D · j(e^E)`, where `G` is the action of `e^D` on `tr_n`. -/
theorem divJac_snd_cocycle (a b : tder ℚ n) :
    (∃ c : tder ℚ n, tanExp (c : Fin n → Ass ℚ (Fin n)) =
        tanExp (a : Fin n → Ass ℚ (Fin n)) * tanExp (b : Fin n → Ass ℚ (Fin n))) ∧
      ∀ c : tder ℚ n, tanExp (c : Fin n → Ass ℚ (Fin n)) =
          tanExp (a : Fin n → Ass ℚ (Fin n)) * tanExp (b : Fin n → Ass ℚ (Fin n)) →
        ∃ G : tr ℚ (Fin n) →ₗ[ℚ] tr ℚ (Fin n),
          (∀ f, G (tr.mk f) = tr.mk (tanExp (a : Fin n → Ass ℚ (Fin n)) f)) ∧
            (divJac ℚ n).2 c = (divJac ℚ n).2 a + G ((divJac ℚ n).2 b) := by
  obtain ⟨⟨c, hc, hcab⟩, h⟩ := KV.Tder.Sanity.jac_cocycle n a b a.2 b.2
  exact ⟨⟨⟨c, hc⟩, hcab⟩, fun c' hc' => h c' c'.2 hc'⟩

/-- The second member is a function of the tangential automorphism `e^D`: tangential
derivations with the same exponential have the same value. So it defines a map on the group
of the automorphisms `e^D`. -/
theorem divJac_snd_eq_of_tanExp_eq (a b : tder ℚ n)
    (h : tanExp (a : Fin n → Ass ℚ (Fin n)) = tanExp (b : Fin n → Ass ℚ (Fin n))) :
    (divJac ℚ n).2 a = (divJac ℚ n).2 b :=
  KV.Tder.Sanity.jac_eq_of_tanExp_eq n a b a.2 b.2 h

/-- `j(g⁻¹) = -g⁻¹ · j(g)` for `g = e^D`, whose inverse is `e^{-D}`; `G` is the action of
`e^{-D}` on `tr_n`. -/
theorem divJac_snd_neg (a : tder ℚ n) :
    ∃ G : tr ℚ (Fin n) →ₗ[ℚ] tr ℚ (Fin n),
      (∀ f, G (tr.mk f) = tr.mk (tanExp (-(a : Fin n → Ass ℚ (Fin n))) f)) ∧
        (divJac ℚ n).2 (-a) = -G ((divJac ℚ n).2 a) :=
  KV.Tder.Sanity.jac_neg n a

/-- `j(e^D)` vanishes exactly when the divergence of `D` does. -/
theorem divJac_snd_eq_zero_iff (u : tder ℚ n) :
    (divJac ℚ n).2 u = 0 ↔ (divJac ℚ n).1 u = 0 :=
  KV.Tder.Sanity.jac_eq_zero_iff_div n u u.2

end KV.DivJacSanity
