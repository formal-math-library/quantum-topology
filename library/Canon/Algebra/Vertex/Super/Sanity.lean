import Canon.Algebra.Vertex.Super
import Canon.LieSuper.Enveloping
import Canon.Lemmas.LieSuper.Enveloping
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.CliffordAlgebra.Grading
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.Algebra.DualNumber

noncomputable section

open DirectSum Superalgebra LieSuperalgebra LieSuperalgebra.UniversalEnvelopingAlgebra

namespace SuperSanity

section Helpers

variable (R A : Type*) [CommRing R] [Ring A] [Algebra R A]

/-- The purely even grading `A₀ = A`, `A₁ = 0` of an ordinary algebra. -/
def evenGrading (i : ZMod 2) : Submodule R A := if i = 0 then ⊤ else ⊥

/-- The purely odd grading `A₀ = 0`, `A₁ = A`. -/
def oddGrading (i : ZMod 2) : Submodule R A := if i = 0 then ⊥ else ⊤

/-- The parity of a row/column index of `k^{m|n}`. -/
abbrev par (m n : ℕ) : Fin m ⊕ Fin n → ZMod 2 := Sum.elim (fun _ => 0) (fun _ => 1)

/-- The parity involution `κ = diag(1, …, 1, -1, …, -1)` of `k^{m|n}`. -/
abbrev kappa (k : Type*) [Field k] (m n : ℕ) : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) k :=
  Matrix.diagonal (Sum.elim (fun _ => 1) (fun _ => -1))

/-- The abelian Lie superalgebra (zero bracket) on a super vector space. -/
def abelian {k L : Type*} [Field k] [AddCommGroup L] [Module k L] (𝓛 : ZMod 2 → Submodule k L)
    [Decomposition 𝓛] : LieSuperalgebra 𝓛 where
  bracket := 0
  bracket_mem _ _ _ _ _ _ := by simp
  skew _ _ _ _ _ _ := by simp
  jacobi _ _ _ _ _ _ _ _ _ := by simp

end Helpers

theorem zmod_two_univ : (Set.univ : Set (ZMod 2)) = {0, 1} := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  exact Set.ext fun x => by simpa using h x

/-- `End(k^{m|n})` with the even/odd block grading is a superalgebra, and the parity involution
`κ` commutes with even matrices and anticommutes with odd ones.
Catalogue: qt-def-superalgebra. -/
theorem matrix_superalgebra (k : Type*) [Field k] (m n : ℕ) :
    Nonempty (Superalgebra (Matrix.superGrading k m n)) ∧
      (∀ X ∈ Matrix.superGrading k m n 0, kappa k m n * X = X * kappa k m n) ∧
      ∀ X ∈ Matrix.superGrading k m n 1, kappa k m n * X = -(X * kappa k m n) := by
  have hmem : ∀ (i : ZMod 2) (X : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) k),
      X ∈ Matrix.superGrading k m n i ↔ ∀ a b, par m n a + par m n b ≠ i → X a b = 0 :=
    fun _ _ => Iff.rfl
  have key : ∀ a b c i j : ZMod 2, a + c = i → c + b = j → a + b = i + j := by decide
  have key2 : ∀ s : ZMod 2, s ≠ 1 → s = 0 := by decide
  have hmul : SetLike.GradedMul (Matrix.superGrading k m n) := ⟨by
    intro i j X Y hX hY
    rw [hmem] at hX hY ⊢
    intro a b hab
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases h1 : par m n a + par m n c = i
    · by_cases h2 : par m n c + par m n b = j
      · exact absurd (key _ _ _ _ _ h1 h2) hab
      · rw [hY c b h2, mul_zero]
    · rw [hX a c h1, zero_mul]⟩
  have hcompl : IsCompl (Matrix.superGrading k m n 0) (Matrix.superGrading k m n 1) := by
    refine ⟨Submodule.disjoint_def.mpr fun X h0 h1 => ?_, codisjoint_iff.mpr ?_⟩
    · ext a b
      rw [Matrix.zero_apply]
      by_cases h : par m n a + par m n b = 0
      · exact (hmem 1 X).mp h1 a b fun h' => absurd (h.symm.trans h') (by decide)
      · exact (hmem 0 X).mp h0 a b h
    · refine Submodule.eq_top_iff'.mpr fun X => Submodule.mem_sup.mpr ?_
      let E : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) k :=
        Matrix.of fun a b => if par m n a + par m n b = 0 then X a b else 0
      refine ⟨E, (hmem 0 E).mpr fun a b h => by simp [E, h], X - E,
        (hmem 1 _).mpr fun a b h => by simp [E, key2 _ h], by abel⟩
  have hint := (DirectSum.isInternal_submodule_iff_isCompl _ (by decide) zmod_two_univ).mpr hcompl
  refine ⟨⟨{
    toGradedMul := hmul,
    toDecomposition := DirectSum.IsInternal.chooseDecomposition _ hint,
    smul_mul := smul_mul_assoc, mul_smul := mul_smul_comm }⟩,
    fun X hX => ?_, fun X hX => ?_⟩
  · ext a b
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    rcases a with a | a <;> rcases b with b | b
    · simp
    · rw [(hmem 0 X).mp hX (Sum.inl a) (Sum.inr b) (show (0 : ZMod 2) + 1 ≠ 0 by decide)]; simp
    · rw [(hmem 0 X).mp hX (Sum.inr a) (Sum.inl b) (show (1 : ZMod 2) + 0 ≠ 0 by decide)]; simp
    · simp
  · ext a b
    rw [Matrix.neg_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    rcases a with a | a <;> rcases b with b | b
    · rw [(hmem 1 X).mp hX (Sum.inl a) (Sum.inl b) (show (0 : ZMod 2) + 0 ≠ 1 by decide)]; simp
    · simp
    · simp
    · rw [(hmem 1 X).mp hX (Sum.inr a) (Sum.inr b) (show (1 : ZMod 2) + 1 ≠ 1 by decide)]; simp

/-- The superalgebra `End(ℚ^{1|1})` of `2 × 2` rational matrices, graded into even
(block-diagonal) and odd (block-off-diagonal) matrices: the standard example End(V) with the
even/odd grading, at `V = ℚ^{1|1}`.
Catalogue: qt-def-superalgebra. -/
@[reducible] def superalgebra_matrix_one_one : Superalgebra (Matrix.superGrading ℚ 1 1) :=
  (matrix_superalgebra ℚ 1 1).1.some

/-- Matrices on ℂ^{1|1} as a superalgebra.
Over ℂ biadditive does not imply bilinear (isEmpty_superalgebra_conj_left); over ℚ it does.
Catalogue: qt-def-superalgebra. -/
@[reducible] def superalgebra_matrix_one_one_complex : Superalgebra (Matrix.superGrading ℂ 1 1) :=
  (matrix_superalgebra ℂ 1 1).1.some

/-- Any ordinary algebra, with `A₁ = 0`, is a superalgebra.
Catalogue: qt-def-superalgebra. -/
theorem nonempty_superalgebra_evenGrading (R A : Type*) [CommRing R] [Ring A] [Algebra R A] :
    Nonempty (Superalgebra (evenGrading R A)) := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hcompl : IsCompl (evenGrading R A 0) (evenGrading R A 1) := by
    simp only [evenGrading, h10, if_true, if_false]
    exact isCompl_top_bot
  have hint := (DirectSum.isInternal_submodule_iff_isCompl _ h10.symm zmod_two_univ).mpr hcompl
  have hmul : SetLike.GradedMul (evenGrading R A) := ⟨by
    intro i j x y hx hy
    by_cases hi : i = 0
    · by_cases hj : j = 0
      · subst hi hj; simp [evenGrading]
      · simp only [evenGrading, hj, if_false, Submodule.mem_bot] at hy
        simp [hy]
    · simp only [evenGrading, hi, if_false, Submodule.mem_bot] at hx
      simp [hx]⟩
  exact ⟨{
    toGradedMul := hmul,
    toDecomposition := DirectSum.IsInternal.chooseDecomposition _ hint,
    smul_mul := smul_mul_assoc, mul_smul := mul_smul_comm }⟩

/-- Non-instance: `ℚ` with every element odd (`ℚ₀ = 0`, `ℚ₁ = ℚ`) is a super vector space but not
a superalgebra, since `1 · 1 = 1` is not even.
Catalogue: qt-def-superalgebra. -/
theorem isEmpty_superalgebra_oddGrading : IsEmpty (Superalgebra (oddGrading ℚ ℚ)) := by
  refine ⟨fun h => ?_⟩
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hm : (1 : ℚ) ∈ oddGrading ℚ ℚ 1 := by simp [oddGrading, h10]
  have := h.toGradedMul.mul_mem hm hm
  rw [h11] at this
  simp [oddGrading] at this

section Supercommutator

variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A] (𝒜 : ZMod 2 → Submodule R A) [Superalgebra 𝒜]

/-- With `x` even the supercommutator is the ordinary commutator: `[x, y] = xy - yx` for every
`y` (in particular for both `x, y` even).
Catalogue: qt-def-supercommutator. -/
theorem supercommutator_of_even {x : A} (hx : x ∈ 𝒜 0) (y : A) :
    supercommutator 𝒜 x y = x * y - y * x := by
  simp only [supercommutator, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.flip_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply', LinearMap.coe_comp,
    Function.comp_apply, LinearEquiv.coe_coe, DirectSum.decomposeLinearEquiv_apply,
    ← DirectSum.apply_eq_component, Submodule.coe_subtype]
  rw [DirectSum.decompose_of_mem_ne 𝒜 hx (by decide), mul_zero, smul_zero, add_zero]

/-- On odd elements the supercommutator is the anticommutator: `[x, y] = xy + yx`.
Catalogue: qt-def-supercommutator. -/
theorem supercommutator_of_odd {x y : A} (hx : x ∈ 𝒜 1) (hy : y ∈ 𝒜 1) :
    supercommutator 𝒜 x y = x * y + y * x := by
  simp only [supercommutator, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.flip_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply', LinearMap.coe_comp,
    Function.comp_apply, LinearEquiv.coe_coe, DirectSum.decomposeLinearEquiv_apply,
    ← DirectSum.apply_eq_component, Submodule.coe_subtype]
  rw [DirectSum.decompose_of_mem_same 𝒜 hx, DirectSum.decompose_of_mem_same 𝒜 hy, two_smul]
  abel

/-- With `y` even the supercommutator is the ordinary commutator, `[x, y] = xy - yx`. -/
theorem supercommutator_of_even_right (x : A) {y : A} (hy : y ∈ 𝒜 0) :
    supercommutator 𝒜 x y = x * y - y * x := by
  simp only [supercommutator, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.flip_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply', LinearMap.coe_comp,
    Function.comp_apply, LinearEquiv.coe_coe, DirectSum.decomposeLinearEquiv_apply,
    ← DirectSum.apply_eq_component, Submodule.coe_subtype]
  rw [DirectSum.decompose_of_mem_ne 𝒜 hy (by decide), zero_mul, smul_zero, add_zero]

end Supercommutator

/-- In a Clifford algebra the supercommutator of two generators is the polar form:
`[ι a, ι b] = ι a ι b + ι b ι a = Q(a + b) - Q(a) - Q(b)`.
Catalogue: qt-def-supercommutator. -/
theorem supercommutator_clifford_ι {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (Q : QuadraticForm R M) (a b : M) :
    supercommutator (CliffordAlgebra.evenOdd Q) (CliffordAlgebra.ι Q a) (CliffordAlgebra.ι Q b) =
      algebraMap R _ (QuadraticMap.polar Q a b) := by
  simp only [supercommutator, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.flip_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply', LinearMap.coe_comp,
    Function.comp_apply, LinearEquiv.coe_coe, DirectSum.decomposeLinearEquiv_apply,
    ← DirectSum.apply_eq_component, Submodule.coe_subtype]
  rw [DirectSum.decompose_of_mem_same _ (CliffordAlgebra.ι_mem_evenOdd_one Q a),
    DirectSum.decompose_of_mem_same _ (CliffordAlgebra.ι_mem_evenOdd_one Q b), two_smul,
    ← CliffordAlgebra.ι_mul_ι_add_swap]
  abel

/-- With the purely even grading the super centre is the ordinary centre.
Catalogue: qt-def-super-center-of-a-superalgebra. -/
theorem mem_superCenter_evenGrading_iff {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Superalgebra (evenGrading R A)] (z : A) :
    z ∈ superCenter (evenGrading R A) ↔ z ∈ Subalgebra.center R A := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hodd : ∀ w : A, (decompose (evenGrading R A) w 1 : A) = 0 := fun w => by
    have := (decompose (evenGrading R A) w 1).2
    simpa [evenGrading, h10] using this
  rw [superCenter, LinearMap.mem_ker, Subalgebra.mem_center_iff, LinearMap.ext_iff]
  simp only [supercommutator, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.flip_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply', LinearMap.coe_comp,
    Function.comp_apply, LinearEquiv.coe_coe, DirectSum.decomposeLinearEquiv_apply,
    ← DirectSum.apply_eq_component, Submodule.coe_subtype, hodd, mul_zero, smul_zero, add_zero,
    LinearMap.zero_apply, sub_eq_zero]
  exact ⟨fun h b => (h b).symm, fun h b => (h b).symm⟩

/-- Non-member: in the Clifford algebra of `x ↦ x²` on `ℚ` (a commutative algebra, so its
ordinary centre is everything) the odd generator `v = ι 1` is not super-central: `[v, v] = 2`.
Catalogue: qt-def-super-center-of-a-superalgebra. -/
theorem ι_one_not_mem_superCenter_clifford :
    CliffordAlgebra.ι (QuadraticMap.sq (R := ℚ)) (1 : ℚ) ∉
      superCenter (CliffordAlgebra.evenOdd (QuadraticMap.sq (R := ℚ) (A := ℚ))) := by
  have : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  intro h
  rw [superCenter, LinearMap.mem_ker] at h
  have hx := CliffordAlgebra.ι_mem_evenOdd_one (QuadraticMap.sq (R := ℚ) (A := ℚ)) (1 : ℚ)
  have h2 := LinearMap.congr_fun h (CliffordAlgebra.ι (QuadraticMap.sq (R := ℚ)) (1 : ℚ))
  simp only [supercommutator, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.flip_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply', LinearMap.coe_comp,
    Function.comp_apply, LinearEquiv.coe_coe, DirectSum.decomposeLinearEquiv_apply,
    ← DirectSum.apply_eq_component, Submodule.coe_subtype, LinearMap.zero_apply] at h2
  rw [DirectSum.decompose_of_mem_same _ hx, two_smul, sub_self, zero_add,
    CliffordAlgebra.ι_mul_ι_add_swap, QuadraticMap.polar_self, QuadraticMap.sq_apply,
    mul_one] at h2
  have h3 : (2 • (1 : ℚ)) = 0 :=
    (algebraMap ℚ (CliffordAlgebra (QuadraticMap.sq (R := ℚ) (A := ℚ)))).injective
      (by rw [h2, map_zero])
  norm_num at h3

section Enveloping

variable {k L : Type*} [Field k] [AddCommGroup L] [Module k L] {𝓛 : ZMod 2 → Submodule k L}
  [Decomposition 𝓛]

/-- For `g` abelian, even elements commute in `U(g)` (as in `S(g)`): `ι x ι y = ι y ι x`.
Catalogue: qt-con-universal-enveloping-algebra-of-a-lie-superalgebra. -/
theorem ι_mul_comm_of_even_abelian {x y : L} (hx : x ∈ 𝓛 0) (hy : y ∈ 𝓛 0) :
    ι (abelian 𝓛) x * ι (abelian 𝓛) y = ι (abelian 𝓛) y * ι (abelian 𝓛) x := by
  simp only [ι, LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply]
  rw [← map_mul (RingQuot.mkAlgHom k (abelian 𝓛).EnvelopingRel),
    ← map_mul (RingQuot.mkAlgHom k (abelian 𝓛).EnvelopingRel),
    RingQuot.mkAlgHom_rel k (EnvelopingRel.lie_compat (g := abelian 𝓛) 0 0 x y hx hy)]
  simp [abelian]

/-- For odd `x`, `2 ι(x)² = ι[x, x]` in `U(g)` (from `x ⊗ x = -x ⊗ x + [x, x]`).
Catalogue: qt-con-universal-enveloping-algebra-of-a-lie-superalgebra. -/
theorem two_smul_ι_mul_self_of_odd (g : LieSuperalgebra 𝓛) {x : L} (hx : x ∈ 𝓛 1) :
    (2 : k) • (ι g x * ι g x) = ι g (g.bracket x x) := by
  simp only [ι, LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply]
  have h := RingQuot.mkAlgHom_rel k (EnvelopingRel.lie_compat (g := g) 1 1 x x hx hx)
  have hs : (-1 : k) ^ ((1 : ZMod 2).val * (1 : ZMod 2).val) = -1 := by
    rw [show (1 : ZMod 2).val = 1 from rfl]; norm_num
  rw [map_mul, map_add, map_smul, map_mul, hs] at h
  rw [two_smul]
  nth_rewrite 1 [h]
  module

/-- A homogeneous generator has its own parity in `U(g)`: `x ∈ gᵢ → ι x ∈ U(g)ᵢ`.
Catalogue: qt-con-universal-enveloping-algebra-of-a-lie-superalgebra. -/
theorem ι_mem_grading (g : LieSuperalgebra 𝓛) {i : ZMod 2} {x : L} (hx : x ∈ 𝓛 i) :
    ι g x ∈ grading g i :=
  Submodule.subset_span ⟨1, fun _ => i, fun _ => x, fun _ => hx, by simp, by simp⟩

/-- The supercommutator in `U(g)` induces the bracket of `g`: for homogeneous `x, y`,
`[ι x, ι y] = ι [x, y]` for the superalgebra structure of `U(g)` (the source's claim). The
even-odd case checks the sign of the relation: there `ι x ι y - ι y ι x = ι [x, y]`.
Catalogue: qt-con-universal-enveloping-algebra-of-a-lie-superalgebra. -/
theorem supercommutator_ι (g : LieSuperalgebra 𝓛) {i j : ZMod 2} {x y : L} (hx : x ∈ 𝓛 i)
    (hy : y ∈ 𝓛 j) : supercommutator (grading g) (ι g x) (ι g y) = ι g (g.bracket x y) := by
  have hrel := RingQuot.mkAlgHom_rel k (EnvelopingRel.lie_compat (g := g) i j x y hx hy)
  simp only [map_mul, map_add, map_smul] at hrel
  change ι g x * ι g y = (-1 : k) ^ (i.val * j.val) • (ι g y * ι g x) + ι g (g.bracket x y) at hrel
  have h2 : ∀ s : ZMod 2, s = 0 ∨ s = 1 := by decide
  rcases h2 i with rfl | rfl
  · rw [supercommutator_of_even _ (ι_mem_grading g hx), hrel, ZMod.val_zero, zero_mul, pow_zero,
      one_smul, add_sub_cancel_left]
  rcases h2 j with rfl | rfl
  · rw [supercommutator_of_even_right _ _ (ι_mem_grading g hy), hrel, ZMod.val_zero, mul_zero,
      pow_zero, one_smul, add_sub_cancel_left]
  · rw [supercommutator_of_odd _ (ι_mem_grading g hx) (ι_mem_grading g hy), hrel,
      show (1 : ZMod 2).val = 1 from rfl]
    module

/-- Degenerate case: for `g` purely even (`g₁ = 0`), `U(g)` has no odd part, `U(g)₁ = 0` (every
word of odd total parity has a factor `ι 0 = 0`). A grading coarser than the parity one fails it.
Catalogue: qt-con-universal-enveloping-algebra-of-a-lie-superalgebra. -/
theorem grading_one_eq_bot (g : LieSuperalgebra 𝓛) (h : 𝓛 1 = ⊥) : grading g 1 = ⊥ := by
  refine Submodule.span_eq_bot.mpr ?_
  rintro _ ⟨n, p, x, hx, hsum, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, p t ≠ 0 := by
    by_contra! hp
    simp only [hp, Finset.sum_const_zero] at hsum
    exact absurd hsum (by decide)
  have hp1 : p t = 1 := (show ∀ s : ZMod 2, s ≠ 0 → s = 1 by decide) _ ht
  have hx0 : x t = 0 := by simpa only [hp1, h, Submodule.mem_bot] using hx t
  exact List.prod_eq_zero (List.mem_ofFn.mpr ⟨t, by rw [hx0, map_zero]⟩)

/-- For `g` purely even (`g₁ = 0`) with zero bracket, `U(g)` is the symmetric
algebra, `U(g) ≃ₐ[k] S(g)` (both are `T(g)` modulo `x ⊗ y - y ⊗ x`).
Catalogue: qt-con-universal-enveloping-algebra-of-a-lie-superalgebra. -/
theorem nonempty_algEquiv_symmetricAlgebra (g : LieSuperalgebra 𝓛) (h : 𝓛 1 = ⊥)
    (hb : g.bracket = 0) : Nonempty (g.UniversalEnvelopingAlgebra ≃ₐ[k] SymmetricAlgebra k L) := by
  have h2 : ∀ s : ZMod 2, s = 0 ∨ s = 1 := by decide
  have heven : ∀ x : L, x ∈ 𝓛 0 := fun x => by
    induction x using DirectSum.Decomposition.inductionOn 𝓛 with
    | zero => exact zero_mem _
    | add x y hx hy => exact add_mem hx hy
    | homogeneous x =>
      rename_i i
      rcases h2 i with rfl | rfl
      · exact x.2
      · obtain ⟨x, hx⟩ := x
        rw [h, Submodule.mem_bot] at hx
        subst hx
        exact zero_mem _
  have hcomm : ∀ x y : L, ι g x * ι g y = ι g y * ι g x := fun x y => by
    have hrel := RingQuot.mkAlgHom_rel k
      (EnvelopingRel.lie_compat (g := g) 0 0 x y (heven x) (heven y))
    simp only [map_mul, hb, LinearMap.zero_apply, map_zero, add_zero, ZMod.val_zero, mul_zero,
      pow_zero, one_smul] at hrel
    exact hrel
  let F : g.UniversalEnvelopingAlgebra →ₐ[k] SymmetricAlgebra k L :=
    RingQuot.liftAlgHom k ⟨TensorAlgebra.lift k (SymmetricAlgebra.ι k L), by
      rintro _ _ ⟨i, j, x, y, hx, hy⟩
      rw [map_add, map_smul, map_mul, map_mul]
      simp only [TensorAlgebra.lift_ι_apply, hb, LinearMap.zero_apply, map_zero, add_zero]
      rcases h2 i with rfl | rfl
      · rw [ZMod.val_zero, zero_mul, pow_zero, one_smul, mul_comm]
      · rw [h, Submodule.mem_bot] at hx
        rw [hx, map_zero, zero_mul, mul_zero, smul_zero]⟩
  let G : SymmetricAlgebra k L →ₐ[k] g.UniversalEnvelopingAlgebra :=
    RingCon.liftₐ (TensorAlgebra.symRingCon k L) (RingQuot.mkAlgHom k g.EnvelopingRel) <| by
      refine RingCon.ringConGen_le.2 fun a b hab => ?_
      induction hab with
      | mul_comm x y =>
        rw [RingCon.ker_apply, map_mul, map_mul]
        exact hcomm x y
  refine ⟨AlgEquiv.ofAlgHom F G ?_ ?_⟩
  · refine SymmetricAlgebra.algHom_ext (LinearMap.ext fun x => ?_)
    change F (RingQuot.mkAlgHom k _ (TensorAlgebra.ι k x)) = SymmetricAlgebra.ι k L x
    rw [RingQuot.liftAlgHom_mkAlgHom_apply, TensorAlgebra.lift_ι_apply]
  · refine RingQuot.ringQuot_ext' k _ _ (TensorAlgebra.hom_ext (LinearMap.ext fun x => ?_))
    change G (F (RingQuot.mkAlgHom k _ (TensorAlgebra.ι k x))) = RingQuot.mkAlgHom k _ _
    rw [RingQuot.liftAlgHom_mkAlgHom_apply, TensorAlgebra.lift_ι_apply]
    rfl

end Enveloping

/-- The purely odd line `ℚ₀ = 0`, `ℚ₁ = ℚ` is a super vector space: `ℚ = 0 ⊕ ℚ`.
Catalogue: qt-con-universal-enveloping-algebra-of-a-lie-superalgebra. -/
instance decompositionOddGrading : Decomposition (oddGrading ℚ ℚ) :=
  DirectSum.IsInternal.chooseDecomposition _
    ((DirectSum.isInternal_submodule_iff_isCompl _ zero_ne_one zmod_two_univ).mpr
      (by
        rw [show oddGrading ℚ ℚ 0 = ⊥ from if_pos rfl,
          show oddGrading ℚ ℚ 1 = ⊤ from if_neg one_ne_zero]
        exact isCompl_bot_top))

/-- The abelian Lie superalgebra on the purely odd line `ℚ₁ = ℚ`; its `U(g)` is the exterior
algebra `Λ(ℚ) = ℚ[ε]/(ε²)`.
Catalogue: qt-con-universal-enveloping-algebra-of-a-lie-superalgebra. -/
def oddLine : LieSuperalgebra (oddGrading ℚ ℚ) := abelian (oddGrading ℚ ℚ)

/-- The algebra map `U(oddLine) → ℚ[ε]`, `ι a ↦ a ε` (the relations `x ⊗ y = -y ⊗ x` hold as
`ε² = 0`); it shows that `ι 1 ≠ 0` in `U(oddLine)`.
Catalogue: qt-con-universal-enveloping-algebra-of-a-lie-superalgebra. -/
def oddLineToDualNumber : oddLine.UniversalEnvelopingAlgebra →ₐ[ℚ] DualNumber ℚ :=
  RingQuot.liftAlgHom ℚ ⟨TensorAlgebra.lift ℚ (LinearMap.toSpanSingleton ℚ _ DualNumber.eps), by
    rintro _ _ ⟨i, j, x, y, hx, hy⟩
    simp only [map_mul, map_add, map_smul, TensorAlgebra.lift_ι_apply,
      LinearMap.toSpanSingleton_apply, smul_mul_smul_comm, DualNumber.eps_mul_eps, smul_zero,
      oddLine, abelian, LinearMap.zero_apply, zero_smul, add_zero]⟩

/-- For `decomposeAlgHom`: on the purely odd line the generator `ι 1 ≠ 0` of
`U(g) = Λ(ℚ)` goes wholly to the odd summand, `(ι 1)₁ = ι 1` and `(ι 1)₀ = 0`; this rules out the
trivial algebra map through the augmentation (`ι 1 ↦ 0`) and any map into the even summand.
Catalogue: qt-con-universal-enveloping-algebra-of-a-lie-superalgebra. -/
theorem decomposeAlgHom_ι_oddLine :
    ((decomposeAlgHom oddLine (ι oddLine 1) 1 : oddLine.UniversalEnvelopingAlgebra) =
        ι oddLine 1) ∧ decomposeAlgHom oddLine (ι oddLine 1) 0 = 0 ∧ ι oddLine (1 : ℚ) ≠ 0 := by
  have hx : (1 : ℚ) ∈ oddGrading ℚ ℚ 1 := by
    rw [show oddGrading ℚ ℚ 1 = ⊤ from if_neg one_ne_zero]
    exact Submodule.mem_top
  have hd : ∀ u, decomposeAlgHom oddLine u = decompose (grading oddLine) u := fun _ => rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hd, decompose_of_mem_same _ (ι_mem_grading oddLine hx)]
  · rw [hd]
    exact Subtype.ext (by
      rw [decompose_of_mem_ne _ (ι_mem_grading oddLine hx) one_ne_zero, ZeroMemClass.coe_zero])
  · intro h
    have h1 : oddLineToDualNumber (ι oddLine 1) = DualNumber.eps := by
      change RingQuot.liftAlgHom ℚ _ (RingQuot.mkAlgHom ℚ _ (TensorAlgebra.ι ℚ (1 : ℚ))) = _
      rw [RingQuot.liftAlgHom_mkAlgHom_apply, TensorAlgebra.lift_ι_apply,
        LinearMap.toSpanSingleton_apply, one_smul]
    have h2 := congrArg (fun u => TrivSqZeroExt.snd (oddLineToDualNumber u)) h
    simp [h1, DualNumber.snd_eps] at h2

/-- Non-instance, with the grading written out: `ℚ` with `ℚ₀ = 0`, `ℚ₁ = ℚ` carries no
superalgebra structure, since `1 · 1 = 1` is not even. A superalgebra that keeps only the
decomposition `A = A₀ ⊕ A₁` and forgets `|xy| = |x| + |y|` fails it.
Catalogue: qt-def-superalgebra. -/
theorem isEmpty_superalgebra_odd_rat :
    IsEmpty (Superalgebra (fun i : ZMod 2 => if i = 0 then (⊥ : Submodule ℚ ℚ) else ⊤)) := by
  refine ⟨fun h => ?_⟩
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hm : (1 : ℚ) ∈ (if (1 : ZMod 2) = 0 then (⊥ : Submodule ℚ ℚ) else ⊤) := by simp [h10]
  have := h.toGradedMul.mul_mem hm hm
  simp only [h11, if_true, mul_one, Submodule.mem_bot] at this
  exact one_ne_zero this

/-- Non-instance, the product not linear in its first argument: `ℂ` with its usual `ℂ`-module
structure, the biadditive product `a ⋆ b = conj a * b` and the grading `ℂ₀ = ℂ`, `ℂ₁ = 0` carries
no superalgebra structure, since `(I • 1) ⋆ 1 = -I` while `I • (1 ⋆ 1) = I`. The degree condition
and the decomposition hold; only bilinearity fails.
Catalogue: qt-def-superalgebra. -/
theorem isEmpty_superalgebra_conj_left :
    IsEmpty (@Superalgebra ℂ ℂ _
      { (inferInstance : NonUnitalNonAssocRing ℂ) with
        mul := fun a b => starRingEnd ℂ a * b
        left_distrib := fun a b c => mul_add (starRingEnd ℂ a) b c
        right_distrib := fun a b c => by
          change starRingEnd ℂ (a + b) * c = starRingEnd ℂ a * c + starRingEnd ℂ b * c
          rw [map_add, add_mul]
        zero_mul := fun a => by
          change starRingEnd ℂ 0 * a = 0
          rw [map_zero, zero_mul]
        mul_zero := fun a => mul_zero (starRingEnd ℂ a) }
      (inferInstance : Module ℂ ℂ)
      (fun i : ZMod 2 => if i = 0 then ⊤ else ⊥)) := by
  refine ⟨fun h => ?_⟩
  have h1 := h.smul_mul Complex.I 1 1
  change starRingEnd ℂ (Complex.I * 1) * 1 = Complex.I * (starRingEnd ℂ 1 * 1) at h1
  simp only [mul_one, map_one, Complex.conj_I] at h1
  exact Complex.I_ne_zero (neg_eq_self.mp h1)

/-- Non-instance, the product not linear in its second argument: `ℂ` with its usual `ℂ`-module
structure, the biadditive product `a ⋆ b = a * conj b` and the grading `ℂ₀ = ℂ`, `ℂ₁ = 0` carries
no superalgebra structure, since `1 ⋆ (I • 1) = -I` while `I • (1 ⋆ 1) = I`. The degree condition
and the decomposition hold; only bilinearity fails.
Catalogue: qt-def-superalgebra. -/
theorem isEmpty_superalgebra_conj_right :
    IsEmpty (@Superalgebra ℂ ℂ _
      { (inferInstance : NonUnitalNonAssocRing ℂ) with
        mul := fun a b => a * starRingEnd ℂ b
        left_distrib := fun a b c => by
          change a * starRingEnd ℂ (b + c) = a * starRingEnd ℂ b + a * starRingEnd ℂ c
          rw [map_add, mul_add]
        right_distrib := fun a b c => add_mul a b (starRingEnd ℂ c)
        zero_mul := fun a => zero_mul (starRingEnd ℂ a)
        mul_zero := fun a => by
          change a * starRingEnd ℂ 0 = 0
          rw [map_zero, mul_zero] }
      (inferInstance : Module ℂ ℂ)
      (fun i : ZMod 2 => if i = 0 then ⊤ else ⊥)) := by
  refine ⟨fun h => ?_⟩
  have h1 := h.mul_smul Complex.I 1 1
  change 1 * starRingEnd ℂ (Complex.I * 1) = Complex.I * (1 * starRingEnd ℂ 1) at h1
  simp only [mul_one, one_mul, map_one, Complex.conj_I] at h1
  exact Complex.I_ne_zero (neg_eq_self.mp h1)

/-- The product of a superalgebra is `R`-bilinear in Mathlib's sense: the scalars form a tower
`IsScalarTower R A A` and commute with left multiplication, `SMulCommClass R A A`.
Catalogue: qt-def-superalgebra. -/
theorem isScalarTower_smulCommClass {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] (𝒜 : ZMod 2 → Submodule R A) [h : Superalgebra 𝒜] :
    IsScalarTower R A A ∧ SMulCommClass R A A :=
  ⟨⟨fun r x y => by rw [smul_eq_mul, smul_eq_mul, h.smul_mul]⟩,
    ⟨fun r x y => by rw [smul_eq_mul, smul_eq_mul, h.mul_smul]⟩⟩

/-- Written out on the odd generator `v = ι 1` of the Clifford algebra of `x ↦ x²` on `ℚ`: in
`U(g)`, `2 ι(v)² = ι[v, v]` for every Lie superalgebra `g` on it. A relation without the Koszul
sign, or with the sign `(-1)^{|x|+|y|}`, gives `ι[v, v] = 0` while `ι(v)² ≠ 0`.
Catalogue: qt-con-universal-enveloping-algebra-of-a-lie-superalgebra. -/
theorem two_smul_ι_mul_self_clifford
    (g : LieSuperalgebra (CliffordAlgebra.evenOdd (QuadraticMap.sq (R := ℚ) (A := ℚ)))) :
    (2 : ℚ) • (ι g (CliffordAlgebra.ι (QuadraticMap.sq (R := ℚ) (A := ℚ)) 1) *
        ι g (CliffordAlgebra.ι (QuadraticMap.sq (R := ℚ) (A := ℚ)) 1)) =
      ι g (g.bracket (CliffordAlgebra.ι (QuadraticMap.sq (R := ℚ) (A := ℚ)) 1)
        (CliffordAlgebra.ι (QuadraticMap.sq (R := ℚ) (A := ℚ)) 1)) :=
  two_smul_ι_mul_self_of_odd g (CliffordAlgebra.ι_mem_evenOdd_one _ 1)

/-- `ι_one_not_mem_superCenter_clifford` once more, with the super centre of `Cl(ℚ, x²)` named
so that the statement also reads when `superCenter` does not take the grading (a centre that
ignores the parity, like the ordinary centre, has no use for it): the odd generator `v = ι 1` of
this commutative algebra is not super-central, `[v, v] = 2`.
Catalogue: qt-def-super-center-of-a-superalgebra. -/
theorem clifford_ι_one_not_mem_superCenter :
    CliffordAlgebra.ι (QuadraticMap.sq (R := ℚ)) (1 : ℚ) ∉
      (by first
        | exact superCenter (CliffordAlgebra.evenOdd (QuadraticMap.sq (R := ℚ) (A := ℚ)))
        | exact superCenter :
        Submodule ℚ (CliffordAlgebra (QuadraticMap.sq (R := ℚ) (A := ℚ)))) :=
  ι_one_not_mem_superCenter_clifford

/-- The superalgebra `Cl(ℚ, x²) = ℚ[v]/(v² - 1)`: the Clifford algebra over the ring `ℚ` of the
square form `x ↦ x²` on the space `ℚ`, graded by `A₀ = ℚ · 1` and `A₁ = ℚ · v` with `v = ι 1`.
Both parts are nonzero. The term is built directly, as the bridge from Mathlib's graded algebra
structure on `CliffordAlgebra.evenOdd`, with no choice of data.
Catalogue: qt-def-superalgebra. -/
@[reducible] def superalgebra_clifford_sq :
    Superalgebra (CliffordAlgebra.evenOdd (QuadraticMap.sq (R := ℚ) (A := ℚ))) :=
  GradedAlgebra.toSuperalgebra _

/-- In the superalgebra `superalgebra_clifford_sq` (ring `ℚ`, space `ℚ`, form `x ↦ x²`) the odd
generator `v = ι 1` is a nonzero odd element with `v · v = 1 ≠ 0` even, and `[v, v] = 2`: on
odd elements the supercommutator is the anticommutator, where the ordinary commutator, or a
supercommutator with the sign `(-1)^{|x|+|y|}`, gives `0`.
Catalogue: qt-def-superalgebra. -/
theorem superalgebra_clifford_sq_odd_generator :
    letI := superalgebra_clifford_sq
    CliffordAlgebra.ι (QuadraticMap.sq (R := ℚ) (A := ℚ)) 1 ∈
        CliffordAlgebra.evenOdd (QuadraticMap.sq (R := ℚ) (A := ℚ)) 1 ∧
      CliffordAlgebra.ι (QuadraticMap.sq (R := ℚ) (A := ℚ)) 1 ≠ 0 ∧
      CliffordAlgebra.ι (QuadraticMap.sq (R := ℚ) (A := ℚ)) 1 *
          CliffordAlgebra.ι (QuadraticMap.sq (R := ℚ) (A := ℚ)) 1 = 1 ∧
      (1 : CliffordAlgebra (QuadraticMap.sq (R := ℚ) (A := ℚ))) ≠ 0 ∧
      supercommutator (CliffordAlgebra.evenOdd (QuadraticMap.sq (R := ℚ) (A := ℚ)))
          (CliffordAlgebra.ι (QuadraticMap.sq (R := ℚ) (A := ℚ)) 1)
          (CliffordAlgebra.ι (QuadraticMap.sq (R := ℚ) (A := ℚ)) 1) = 2 := by
  let e : CliffordAlgebra (QuadraticMap.sq (R := ℚ) (A := ℚ)) →ₐ[ℚ] ℚ :=
    CliffordAlgebra.lift _ ⟨LinearMap.id, fun m => by simp⟩
  have hv : e (CliffordAlgebra.ι (QuadraticMap.sq (R := ℚ) (A := ℚ)) 1) = 1 := by simp [e]
  refine ⟨CliffordAlgebra.ι_mem_evenOdd_one _ 1, fun h => ?_, ?_, fun h => ?_, ?_⟩
  · rw [h, map_zero] at hv
    exact zero_ne_one hv
  · rw [CliffordAlgebra.ι_sq_scalar, QuadraticMap.sq_apply, mul_one, map_one]
  · have h1 := congrArg e h
    rw [map_one, map_zero] at h1
    exact one_ne_zero h1
  · rw [supercommutator_clifford_ι, QuadraticMap.polar_self, QuadraticMap.sq_apply, mul_one]
    rw [two_smul, map_add, map_one]
    exact one_add_one_eq_two

/-- Non-instance on the same model: `Cl(ℚ, x²)` with its parity grading swapped, `A₀ = ℚ · v`
and `A₁ = ℚ · 1`, is still a direct sum `A = A₀ ⊕ A₁` but carries no superalgebra structure,
since `1 · 1 = 1` would be odd. A definition that forgets `|xy| = |x| + |y|` admits it.
Catalogue: qt-def-superalgebra. -/
theorem isEmpty_superalgebra_clifford_sq_swapped :
    IsEmpty (Superalgebra fun i : ZMod 2 =>
      CliffordAlgebra.evenOdd (QuadraticMap.sq (R := ℚ) (A := ℚ)) (i + 1)) := by
  refine ⟨fun h => ?_⟩
  let e : CliffordAlgebra (QuadraticMap.sq (R := ℚ) (A := ℚ)) →ₐ[ℚ] ℚ :=
    CliffordAlgebra.lift _ ⟨LinearMap.id, fun m => by simp⟩
  have h0 : (1 : CliffordAlgebra (QuadraticMap.sq (R := ℚ) (A := ℚ))) ∈
      CliffordAlgebra.evenOdd (QuadraticMap.sq (R := ℚ) (A := ℚ)) 0 :=
    SetLike.GradedOne.one_mem
  have h1 : (1 : CliffordAlgebra (QuadraticMap.sq (R := ℚ) (A := ℚ))) ∈
      CliffordAlgebra.evenOdd (QuadraticMap.sq (R := ℚ) (A := ℚ)) ((1 : ZMod 2) + 1) := by
    rw [show (1 : ZMod 2) + 1 = 0 by decide]
    exact h0
  have h11 : (1 : CliffordAlgebra (QuadraticMap.sq (R := ℚ) (A := ℚ))) * 1 ∈
      CliffordAlgebra.evenOdd (QuadraticMap.sq (R := ℚ) (A := ℚ)) (((1 : ZMod 2) + 1) + 1) :=
    h.toGradedMul.mul_mem h1 h1
  rw [mul_one, show ((1 : ZMod 2) + 1) + 1 = 1 by decide] at h11
  have hz := DirectSum.decompose_of_mem_ne
    (CliffordAlgebra.evenOdd (QuadraticMap.sq (R := ℚ) (A := ℚ))) h11 (i := 1) (j := 0)
    (by decide)
  rw [DirectSum.decompose_of_mem_same _ h0] at hz
  have he := congrArg e hz
  rw [map_one, map_zero] at he
  exact one_ne_zero he

section Subspace

variable {k L : Type*} [Field k] [AddCommGroup L] [Module k L] {𝓛 : ZMod 2 → Submodule k L}
  [Decomposition 𝓛]

/-- `decomposeAlgHom` splits an element of `U(g)` into its even and its odd part: a homogeneous
generator `ι x` with `x ∈ gᵢ` has a single component, itself, in degree `i`. A map that sends the
generators to `0`, such as the algebra map through the augmentation, fails this. -/
theorem decomposeAlgHom_ι (g : LieSuperalgebra 𝓛) {i : ZMod 2} {x : L} (hx : x ∈ 𝓛 i) :
    (decomposeAlgHom g (ι g x) i : g.UniversalEnvelopingAlgebra) = ι g x :=
  decompose_of_mem_same _ (ι_mem_grading g hx)

/-- The even and the odd component that `decomposeAlgHom` gives add up to the element: the sum
map `⨁ᵢ U(g)ᵢ → U(g)` undoes `decomposeAlgHom`. -/
theorem coeAlgHom_decomposeAlgHom (g : LieSuperalgebra 𝓛) (u : g.UniversalEnvelopingAlgebra) :
    DirectSum.coeAlgHom (grading g) (decomposeAlgHom g u) = u :=
  DirectSum.Decomposition.left_inv (ℳ := grading g) u

/-- For a zero bracket the canonical map `ι : g → U(g)` is injective, so that `g` is a subspace
of `U(g)` as the source says (the Poincaré-Birkhoff-Witt theorem in its easiest case). A linear
functional `φ` on `g` gives the algebra map `U(g) → k[ε]`, `ι x ↦ φ(x₀) + φ(x₁) ε`, and these
maps tell the elements of `g` apart. A map that forgets the odd part of `g` fails this. -/
theorem ι_injective_of_bracket_eq_zero (g : LieSuperalgebra 𝓛) (hb : g.bracket = 0) :
    Function.Injective (ι g) := by
  have h2 : ∀ s : ZMod 2, s = 0 ∨ s = 1 := by decide
  rw [injective_iff_map_eq_zero]
  intro x hx
  suffices hφ : ∀ φ : Module.Dual k L, ∀ i, φ (decompose 𝓛 x i) = 0 by
    have hx0 : ∀ i, (decompose 𝓛 x i : L) = 0 := fun i =>
      (Module.forall_dual_apply_eq_zero_iff k _).1 fun φ => hφ φ i
    have hd : decompose 𝓛 x = 0 := DFinsupp.ext fun i => Subtype.ext (hx0 i)
    exact (decompose 𝓛).injective (by rw [hd, decompose_zero])
  intro φ
  let π : ZMod 2 → L →ₗ[k] L := fun i => (𝓛 i).subtype ∘ₗ
    DirectSum.component k (ZMod 2) (fun i => 𝓛 i) i ∘ₗ (decomposeLinearEquiv 𝓛).toLinearMap
  let ψ : L →ₗ[k] DualNumber k := Algebra.linearMap k (DualNumber k) ∘ₗ φ ∘ₗ π 0 +
    (TrivSqZeroExt.inrHom k k) ∘ₗ φ ∘ₗ π 1
  have hψ : ∀ y, ψ y = TrivSqZeroExt.inl (φ (decompose 𝓛 y 0)) +
      TrivSqZeroExt.inr (φ (decompose 𝓛 y 1)) := fun y => rfl
  have hodd : ∀ y ∈ 𝓛 1, ψ y = TrivSqZeroExt.inr (φ y) := fun y hy => by
    rw [hψ, decompose_of_mem_same _ hy, decompose_of_mem_ne _ hy one_ne_zero, map_zero,
      TrivSqZeroExt.inl_zero, zero_add]
  let F : g.UniversalEnvelopingAlgebra →ₐ[k] DualNumber k :=
    RingQuot.liftAlgHom k ⟨TensorAlgebra.lift k ψ, by
      rintro _ _ ⟨i, j, y, z, hy, hz⟩
      simp only [map_mul, map_smul, TensorAlgebra.lift_ι_apply, hb, LinearMap.zero_apply,
        map_zero, add_zero]
      rcases h2 i with rfl | rfl
      · rw [ZMod.val_zero, zero_mul, pow_zero, one_smul, mul_comm]
      rcases h2 j with rfl | rfl
      · rw [ZMod.val_zero, mul_zero, pow_zero, one_smul, mul_comm]
      · rw [hodd y hy, hodd z hz, TrivSqZeroExt.inr_mul_inr, TrivSqZeroExt.inr_mul_inr,
          smul_zero]⟩
  have hF : F (ι g x) = ψ x := by
    change RingQuot.liftAlgHom k _ (RingQuot.mkAlgHom k _ (TensorAlgebra.ι k x)) = _
    rw [RingQuot.liftAlgHom_mkAlgHom_apply, TensorAlgebra.lift_ι_apply]
  rw [hx, map_zero, hψ] at hF
  have h0 := congrArg TrivSqZeroExt.fst hF
  have h1 := congrArg TrivSqZeroExt.snd hF
  simp only [TrivSqZeroExt.fst_zero, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
    TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.snd_zero, TrivSqZeroExt.snd_add,
    TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add] at h0 h1
  intro i
  rcases h2 i with rfl | rfl
  · exact h0.symm
  · exact h1.symm

end Subspace

section Twin

variable {k L : Type*} [Field k] [AddCommGroup L] [Module k L] {𝓛 : ZMod 2 → Submodule k L}
  [Decomposition 𝓛]

/-- The two universal enveloping superalgebras of the library are the same algebra. Let `h` be a
`LieSuperalgebraB` with the parts and the bracket of `g`. Then there is an isomorphism of algebras
from `U(g)` of this file onto `LieSuper.UniversalEnveloping h` that carries the canonical map
`ι g` to `LieSuper.UniversalEnveloping.ι h`, and the even and odd parts `grading g` onto the parts
`LieSuper.UniversalEnveloping.part h`. -/
theorem exists_algEquiv_universalEnveloping (g : LieSuperalgebra 𝓛) (h : LieSuperalgebraB k L)
    (hp : h.part = 𝓛) (hb : h.bracket = g.bracket) :
    ∃ e : g.UniversalEnvelopingAlgebra ≃ₐ[k] LieSuper.UniversalEnveloping h,
      (∀ x, e (ι g x) = LieSuper.UniversalEnveloping.ι h x) ∧
        ∀ i, (grading g i).map e.toLinearMap = LieSuper.UniversalEnveloping.part h i := by
  subst hp
  have hrel : ∀ (i j : ZMod 2) (x y : L), x ∈ h.part i → y ∈ h.part j →
      ι g x * ι g y = (-1 : k) ^ (i.val * j.val) • (ι g y * ι g x) + ι g (h.bracket x y) := by
    intro i j x y hx hy
    have hxy := RingQuot.mkAlgHom_rel k (EnvelopingRel.lie_compat (g := g) i j x y hx hy)
    simp only [map_mul, map_add, map_smul] at hxy
    rw [hb]
    exact hxy
  let F : g.UniversalEnvelopingAlgebra →ₐ[k] LieSuper.UniversalEnveloping h :=
    RingQuot.liftAlgHom k ⟨TensorAlgebra.lift k (LieSuper.UniversalEnveloping.ι h), by
      rintro _ _ ⟨i, j, x, y, hx, hy⟩
      simp only [map_mul, map_add, map_smul, TensorAlgebra.lift_ι_apply]
      rw [← hb]
      exact LieSuper.UniversalEnveloping.ι_mul_ι hx hy⟩
  let G : LieSuper.UniversalEnveloping h →ₐ[k] g.UniversalEnvelopingAlgebra :=
    LieSuper.UniversalEnveloping.lift (ι g) hrel
  have hF : ∀ x, F (ι g x) = LieSuper.UniversalEnveloping.ι h x := fun x => by
    change RingQuot.liftAlgHom k _ (RingQuot.mkAlgHom k _ (TensorAlgebra.ι k x)) = _
    rw [RingQuot.liftAlgHom_mkAlgHom_apply, TensorAlgebra.lift_ι_apply]
  have hG : ∀ x, G (LieSuper.UniversalEnveloping.ι h x) = ι g x := fun x =>
    LieSuper.UniversalEnveloping.lift_ι _ _ x
  let e : g.UniversalEnvelopingAlgebra ≃ₐ[k] LieSuper.UniversalEnveloping h :=
    AlgEquiv.ofAlgHom F G
      (LieSuper.UniversalEnveloping.hom_ext (LinearMap.ext fun x => by
        simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
          AlgHom.comp_apply, AlgHom.id_apply]
        rw [hG, hF]))
      (RingQuot.ringQuot_ext' k _ _ (TensorAlgebra.hom_ext (LinearMap.ext fun x => by
        change G (F (ι g x)) = ι g x
        rw [hF, hG])))
  refine ⟨e, hF, fun i => ?_⟩
  rw [grading, LieSuper.UniversalEnveloping.part, Submodule.map_span]
  congr 1
  ext u
  constructor
  · rintro ⟨_, ⟨n, p, x, hx, rfl, rfl⟩, rfl⟩
    refine ⟨List.ofFn fun t => (p t, x t), ?_, ?_, ?_⟩
    · intro q hq
      obtain ⟨t, rfl⟩ := List.mem_ofFn.1 hq
      exact hx t
    · rw [List.map_ofFn, List.sum_ofFn]
      rfl
    · change F _ = _
      rw [map_list_prod, List.map_ofFn, List.map_ofFn]
      congr 2
      funext t
      exact hF (x t)
  · rintro ⟨l, hl, rfl, rfl⟩
    refine ⟨(List.ofFn fun t : Fin l.length => ι g (l.get t).2).prod,
      ⟨l.length, fun t => (l.get t).1, fun t => (l.get t).2, fun t => hl _ (List.get_mem l t),
        ?_, rfl⟩, ?_⟩
    · rw [← List.sum_ofFn]
      congr 1
      conv_rhs => rw [← List.ofFn_get l, List.map_ofFn]
      rfl
    · change F _ = _
      rw [map_list_prod, List.map_ofFn]
      congr 1
      conv_rhs => rw [← List.ofFn_get l, List.map_ofFn]
      congr 1
      funext t
      exact hF _

end Twin

end SuperSanity
