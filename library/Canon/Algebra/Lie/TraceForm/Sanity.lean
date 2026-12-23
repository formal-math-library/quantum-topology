import Canon.Algebra.Lie.TraceForm
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.Killing
import Mathlib.Algebra.Lie.SkewAdjoint
import Mathlib.Algebra.Lie.TraceForm
import Mathlib.LinearAlgebra.Matrix.Notation

import Canon.Aliases.AlgebraE


section

universe u v w

open LieAlgebra Matrix

section LieTraceFormTests

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The test Lie algebra `gl₂(ℚ)`. -/
abbrev gl2 : Type := Matrix (Fin 2) (Fin 2) ℚ

/-- The zero map `L → End(V)` is a representation, the trivial one: Mathlib's trivial Lie
module has `π = 0`. -/
theorem toEnd_trivialLieModule_eq_zero (R : Type u) (L : Type v) (V : Type w) [CommRing R]
    [LieRing L] [LieAlgebra R L] [AddCommGroup V] [Module R V] :
    LieModule.toEnd R L (TrivialLieModule R L V) = 0 := by
  refine LieHom.ext fun x => LinearMap.ext fun v => ?_
  simp [trivial_lie_zero]

/-- Characterisation: a Lie algebra morphism `π : L → End(V)` makes `V` a Lie module
(`LieRingModule.compLieHom`) whose representation map `LieModule.toEnd` is `π` again. -/
theorem toEnd_compLieHom (R : Type u) (L : Type v) (V : Type w) [CommRing R]
    [LieRing L] [LieAlgebra R L] [AddCommGroup V] [Module R V]
    (π : L →ₗ⁅R⁆ Module.End R V) :
    letI := LieRingModule.compLieHom V π
    haveI := LieModule.compLieHom (R := R) V π
    LieModule.toEnd R L V = π := by
  let := LieRingModule.compLieHom V π
  have := LieModule.compLieHom (R := R) V π
  refine LieHom.ext fun x => LinearMap.ext fun v => ?_
  rw [LieModule.toEnd_apply_apply, LieRingModule.compLieHom_apply, Module.End.lie_apply]

/-- Value: on the standard representation `ℚ²` of `gl₂(ℚ)`, `κ(E₁₂, E₂₁) = Tr(E₁₂ E₂₁) = 1`,
while `Tr(E₁₂) Tr(E₂₁) = 0`; so the trace form is the trace of the product, not the product of the
traces. -/
theorem traceForm_gl2_single :
    LieModule.traceForm ℚ gl2 (Fin 2 → ℚ) (Matrix.single 0 1 1) (Matrix.single 1 0 1) = 1 ∧
      LinearMap.trace ℚ _ (LieModule.toEnd ℚ gl2 (Fin 2 → ℚ) (Matrix.single 0 1 1)) *
        LinearMap.trace ℚ _ (LieModule.toEnd ℚ gl2 (Fin 2 → ℚ) (Matrix.single 1 0 1)) = 0 := by
  have h (A : gl2) : LieModule.toEnd ℚ gl2 (Fin 2 → ℚ) A = Matrix.toLin' A := by
    rw [LieModule.toEnd_matrix]; rfl
  rw [LieModule.traceForm_apply_apply, h, h, ← Matrix.toLin'_mul, Matrix.trace_toLin'_eq,
    Matrix.trace_toLin'_eq, Matrix.trace_toLin'_eq]
  simp [Matrix.trace, Matrix.single, Matrix.mul_apply, Fin.sum_univ_two]

/-- Degenerate case: the trace form of a trivial representation is zero. -/
theorem traceForm_trivialLieModule_eq_zero (R : Type u) (L : Type v) (V : Type w) [CommRing R]
    [LieRing L] [LieAlgebra R L] [AddCommGroup V] [Module R V] :
    LieModule.traceForm R L (TrivialLieModule R L V) = 0 :=
  LieModule.traceForm_eq_zero_of_isTrivial R L _

/-- The Killing form of a finite-dimensional semisimple Lie algebra in characteristic zero
is a nondegenerate invariant inner product. -/
theorem killingForm_isSymm_lieInvariant_and_nondegenerate (K : Type u) (L : Type v) [Field K]
    [CharZero K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [IsSemisimple K L] :
    ((killingForm K L).IsSymm ∧ (killingForm K L).lieInvariant L) ∧
      (killingForm K L).Nondegenerate :=
  ⟨⟨⟨fun x y => LieModule.traceForm_comm K L L x y⟩, LieModule.traceForm_lieInvariant K L L⟩,
    IsKilling.killingForm_nondegenerate K L⟩

/-- Characterisation: the trace form `Tr_V(π(x)π(y))` of any representation is an invariant inner
product. -/
theorem traceForm_isSymm_and_lieInvariant (R : Type u) (L : Type v) (M : Type w) [CommRing R]
    [LieRing L] [LieAlgebra R L] [AddCommGroup M] [Module R M] [LieRingModule L M]
    [LieModule R L M] :
    (LieModule.traceForm R L M).IsSymm ∧ (LieModule.traceForm R L M).lieInvariant L :=
  ⟨⟨fun x y => LieModule.traceForm_comm R L M x y⟩, LieModule.traceForm_lieInvariant R L M⟩

/-- The symmetric form `(X, Y) ↦ X₀₀ Y₀₀` on `gl₂(ℚ)`. -/
def entryForm : LinearMap.BilinForm ℚ gl2 :=
  LinearMap.mk₂ ℚ (fun X Y => X 0 0 * Y 0 0)
    (by intros; simp only [Matrix.add_apply]; ring)
    (by intros; simp only [Matrix.smul_apply, smul_eq_mul]; ring)
    (by intros; simp only [Matrix.add_apply]; ring)
    (by intros; simp only [Matrix.smul_apply, smul_eq_mul]; ring)

/-- Non-instance: the form `X₀₀ Y₀₀` on `gl₂(ℚ)` is symmetric but not an invariant inner
product. -/
theorem entryForm_isSymm_and_not_lieInvariant :
    entryForm.IsSymm ∧ ¬ entryForm.lieInvariant gl2 := by
  refine ⟨⟨fun X Y => by simp [entryForm, mul_comm]⟩, fun h => ?_⟩
  have := h (Matrix.single 0 1 1) (Matrix.single 1 0 1) (Matrix.single 0 0 1)
  simp [entryForm, LieRing.of_associative_ring_bracket, Matrix.mul_apply, Matrix.single] at this

namespace TraceFormSanity

open LieAlgebra.SpecialLinear

/-- Membership in `sl₂(ℚ)` is vanishing of the trace. -/
theorem sl2_mem_iff (A : Matrix (Fin 2) (Fin 2) ℚ) : A ∈ sl (Fin 2) ℚ ↔ A.trace = 0 := Iff.rfl

/-- The lower right entry of an element of `sl₂(ℚ)` is minus the upper left one. -/
theorem sl2_val_one_one (x : sl (Fin 2) ℚ) : x.val 1 1 = - x.val 0 0 := by
  have h : x.val.trace = 0 := x.2
  rw [Matrix.trace_fin_two] at h
  linarith

/-- The matrix `!![a, b; c, -a]` is traceless. -/
theorem sl2_mk_mem (a b c : ℚ) : !![a, b; c, -a] ∈ sl (Fin 2) ℚ := by
  rw [sl2_mem_iff, Matrix.trace_fin_two]
  simp

/-- Coordinates on `sl₂(ℚ)`: the matrix `!![a, b; c, -a]` has coordinates `(a, b, c)`. A choice of
this library. -/
noncomputable def sl2Coord : sl (Fin 2) ℚ ≃ₗ[ℚ] (Fin 3 → ℚ) where
  toFun x := ![x.val 0 0, x.val 0 1, x.val 1 0]
  invFun v := ⟨!![v 0, v 1; v 2, -v 0], sl2_mk_mem _ _ _⟩
  map_add' x y := by
    ext i
    fin_cases i <;> simp
  map_smul' r x := by
    ext i
    fin_cases i <;> simp
  left_inv x := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sl2_val_one_one]
  right_inv v := by
    ext i
    fin_cases i <;> simp

theorem sl2Coord_apply (x : sl (Fin 2) ℚ) :
    sl2Coord x = ![x.val 0 0, x.val 0 1, x.val 1 0] := rfl

theorem sl2Coord_symm_apply_val (v : Fin 3 → ℚ) :
    (sl2Coord.symm v).val = !![v 0, v 1; v 2, -v 0] := rfl

/-- The basis `h, e, f` of `sl₂(ℚ)` given by the coordinates `sl2Coord`. -/
noncomputable def sl2Basis : Module.Basis (Fin 3) ℚ (sl (Fin 2) ℚ) :=
  Module.Basis.ofEquivFun sl2Coord

/-- Value: the Killing form of `sl₂(ℚ)` in coordinates,
`κ(x, y) = 8 x₀₀ y₀₀ + 4 x₀₁ y₁₀ + 4 x₁₀ y₀₁`; with `x₁₁ = -x₀₀` this is `4 tr(x y)`. Computed as the
trace of `ad x ∘ ad y` in the basis `h, e, f`. -/
theorem killingForm_sl2_apply (x y : sl (Fin 2) ℚ) :
    killingForm ℚ (sl (Fin 2) ℚ) x y =
      8 * x.val 0 0 * y.val 0 0 + 4 * x.val 0 1 * y.val 1 0 + 4 * x.val 1 0 * y.val 0 1 := by
  rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace ℚ sl2Basis, Matrix.trace_fin_three]
  simp only [LinearMap.toMatrix_apply, sl2Basis, Module.Basis.ofEquivFun_repr_apply,
    Module.Basis.coe_ofEquivFun]
  simp only [LinearMap.comp_apply, LieAlgebra.ad_apply, sl2Coord_apply, sl_bracket,
    sl2Coord_symm_apply_val]
  simp [Matrix.mul_apply, Fin.sum_univ_two, sl2_val_one_one, Matrix.vecMul, dotProduct]
  ring

/-- The Killing form of `sl₂(ℚ)` is left-separating: test against `h`, `e`, `f`. -/
theorem killingForm_sl2_eq_zero_of_left (x : sl (Fin 2) ℚ)
    (hx : ∀ y, killingForm ℚ (sl (Fin 2) ℚ) x y = 0) : x = 0 := by
  have h1 := hx ⟨!![1, 0; 0, -1], sl2_mk_mem 1 0 0⟩
  have h2 := hx ⟨!![0, 1; 0, -0], sl2_mk_mem 0 1 0⟩
  have h3 := hx ⟨!![0, 0; 1, -0], sl2_mk_mem 0 0 1⟩
  rw [killingForm_sl2_apply] at h1 h2 h3
  simp at h1 h2 h3
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl2_val_one_one, h1, h2, h3]

/-- The Killing form of `sl₂(ℚ)` is symmetric and invariant (cf. Frenkel, §1.3.5, p. 28, where
it serves as an invariant inner product). Symmetry and invariance hold for the trace form of
every representation; that this form is nonzero and nondegenerate is proved separately below. -/
theorem killingForm_sl2_isSymm_and_lieInvariant :
    (killingForm ℚ (sl (Fin 2) ℚ)).IsSymm ∧
      (killingForm ℚ (sl (Fin 2) ℚ)).lieInvariant (sl (Fin 2) ℚ) :=
  ⟨⟨LieModule.traceForm_comm ℚ _ _⟩, LieModule.traceForm_lieInvariant ℚ _ _⟩

/-- The Killing form of `sl₂(ℚ)` is nondegenerate. It is not part of being symmetric and invariant. -/
theorem killingForm_sl2_nondegenerate : (killingForm ℚ (sl (Fin 2) ℚ)).Nondegenerate := by
  refine ⟨?_, ?_⟩
  · exact killingForm_sl2_eq_zero_of_left
  · intro y hy
    refine killingForm_sl2_eq_zero_of_left y fun x => ?_
    rw [LieModule.traceForm_comm]
    exact hy x

/-- Value: `κ(h, h) = 8` for `h = diag(1, -1)`; so the form is not zero. -/
theorem killingForm_sl2_apply_h_h :
    ∃ h : sl (Fin 2) ℚ, (h : Matrix (Fin 2) (Fin 2) ℚ) = !![1, 0; 0, -1] ∧
      killingForm ℚ (sl (Fin 2) ℚ) h h = 8 := by
  refine ⟨⟨!![1, 0; 0, -1], sl2_mk_mem 1 0 0⟩, rfl, ?_⟩
  rw [killingForm_sl2_apply]
  simp


end TraceFormSanity

/-- Agreement: under the `U(𝔤)`-module structure by which a Lie module `M` enters `𝔤-mod`
(`LieModuleCat.of`), `ι x ∈ U(𝔤)` acts as `⁅x, ·⁆`. -/
theorem LieModuleCat.ι_smul_of (R : Type u) (L : Type v) (M : Type w) [CommRing R] [LieRing L]
    [LieAlgebra R L] [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
    (x : L) (m : M) :
    letI := LieModule.universalEnvelopingModule R L M
    UniversalEnvelopingAlgebra.ι R x • m = ⁅x, m⁆ := by
  show UniversalEnvelopingAlgebra.lift R (LieModule.toEnd R L M)
      (UniversalEnvelopingAlgebra.ι R x) m = ⁅x, m⁆
  rw [UniversalEnvelopingAlgebra.lift_ι_apply, LieModule.toEnd_apply_apply]

/-- Characterisation: every object of `𝔤-mod` is a `𝔤`-module, `ι x` acting with
`ι⁅x, y⁆ = ι x ι y - ι y ι x`. -/
theorem LieModuleCat.ι_lie_smul (R : Type u) (L : Type v) [CommRing R] [LieRing L]
    [LieAlgebra R L] (N : LieModuleCat.{u, v, w} R L) (x y : L) (n : N) :
    UniversalEnvelopingAlgebra.ι R ⁅x, y⁆ • n =
      UniversalEnvelopingAlgebra.ι R x • UniversalEnvelopingAlgebra.ι R y • n -
        UniversalEnvelopingAlgebra.ι R y • UniversalEnvelopingAlgebra.ι R x • n := by
  rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, sub_smul, mul_smul, mul_smul]

/-- The diagonal subalgebra of `gl₂(ℚ)`. -/
def diagSubalgebra : LieSubalgebra ℚ gl2 where
  carrier := {X | X 0 1 = 0 ∧ X 1 0 = 0}
  add_mem' := by
    rintro X Y ⟨h1, h2⟩ ⟨h3, h4⟩
    simp [h1, h2, h3, h4]
  zero_mem' := by simp
  smul_mem' := by
    rintro c X ⟨h1, h2⟩
    simp [h1, h2]
  lie_mem' := by
    rintro X Y ⟨h1, h2⟩ ⟨h3, h4⟩
    simp [LieRing.of_associative_ring_bracket, Matrix.mul_apply, Fin.sum_univ_two, h1, h2, h3, h4]

/-- The automorphism `X ↦ -Xᵀ` of `gl₂(ℚ)`. -/
def negTranspose : gl2 ≃ₗ⁅ℚ⁆ gl2 where
  toFun X := -Xᵀ
  invFun X := -Xᵀ
  map_add' X Y := by simp [add_comm]
  map_smul' c X := by simp
  map_lie' := by
    intro X Y
    show -(⁅X, Y⁆ᵀ) = ⁅-Xᵀ, -Yᵀ⁆
    rw [Matrix.lie_transpose, neg_lie, lie_neg, neg_neg, lie_skew]
  left_inv X := by simp
  right_inv X := by simp

/-- Instance: `X ↦ -Xᵀ` is a Chevalley involution of `gl₂(ℚ)` relative to the diagonal. -/
theorem isChevalleyInvolution_negTranspose :
    IsChevalleyInvolution diagSubalgebra negTranspose := by
  refine ⟨fun X => ?_, fun h hh => ?_⟩
  · show -(-Xᵀ)ᵀ = X
    simp
  · obtain ⟨h1, h2⟩ : h 0 1 = 0 ∧ h 1 0 = 0 := hh
    show -hᵀ = -h
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h1, h2]

/-- Characterisation: a Chevalley involution relative to `H` carries an eigenvector of `ad h`
(`h ∈ H`) with eigenvalue `c` to one with eigenvalue `-c`, so `ι(𝔤_α) ⊆ 𝔤_{-α}`. -/
theorem IsChevalleyInvolution.lie_apply_eq_neg_smul {R : Type u} {L : Type v} [CommRing R]
    [LieRing L] [LieAlgebra R L] {H : LieSubalgebra R L} {ι : L ≃ₗ⁅R⁆ L}
    (hι : IsChevalleyInvolution H ι) {h : L} (hh : h ∈ H) {x : L} {c : R}
    (hx : ⁅h, x⁆ = c • x) : ⁅h, ι x⁆ = -(c • ι x) := by
  have key : ι ⁅h, x⁆ = ⁅ι h, ι x⁆ := LieHom.map_lie ι.toLieHom h x
  rw [hx, map_smul, hι.apply_eq_neg h hh, neg_lie] at key
  rw [key, neg_neg]

/-- Non-instance: the identity is not a Chevalley involution of `gl₂(ℚ)` relative to the
diagonal. -/
theorem not_isChevalleyInvolution_refl :
    ¬ IsChevalleyInvolution diagSubalgebra (LieEquiv.refl : gl2 ≃ₗ⁅ℚ⁆ gl2) := by
  intro h
  have hmem : (Matrix.single 0 0 1 : gl2) ∈ diagSubalgebra :=
    ⟨by simp [Matrix.single], by simp [Matrix.single]⟩
  have := congrArg (fun X : gl2 => X 0 0) (h.apply_eq_neg _ hmem)
  norm_num [Matrix.single] at this

/-- The automorphism `x ↦ 2 x` of the abelian Lie algebra `ℚ`. -/
def doubleEquiv : ℚ ≃ₗ⁅ℚ⁆ ℚ where
  toFun x := 2 * x
  invFun x := x / 2
  map_add' x y := by ring
  map_smul' c x := by simp only [smul_eq_mul, RingHom.id_apply]; ring
  map_lie' := by
    intro x y
    simp only [LieRing.of_associative_ring_bracket]
    ring
  left_inv x := by ring
  right_inv x := by ring

/-- Non-instance: doubling on the abelian Lie algebra `ℚ` is an automorphism that acts as `-1` on
the zero subalgebra and is not an involution, so it is no Chevalley involution: the involution
clause does not follow from the other one for an arbitrary subalgebra. -/
theorem not_isChevalleyInvolution_bot_doubleEquiv :
    ¬ IsChevalleyInvolution (⊥ : LieSubalgebra ℚ ℚ) doubleEquiv := by
  intro h
  have h1 : (2 : ℚ) * (2 * 1) = 1 := h.involutive 1
  norm_num at h1

/-- A Chevalley involution is an involution: it is its own inverse. -/
theorem IsChevalleyInvolution.symm_eq {R : Type u} {L : Type v} [CommRing R] [LieRing L]
    [LieAlgebra R L] {H : LieSubalgebra R L} {ι : L ≃ₗ⁅R⁆ L} (hι : IsChevalleyInvolution H ι) :
    ι.symm = ι := by
  ext x
  rw [LieEquiv.symm_apply_eq]
  exact (hι.involutive x).symm

end LieTraceFormTests

namespace AliasAgreement.AlgebraE

/-- Agreement with Mathlib, restated from `Canon/Aliases`.
Node: rt-def-representation-lie-algebra. -/
theorem lieModule_iff_source {k g V : Type*} [CommRing k] [LieRing g] [LieAlgebra k g]
    [AddCommGroup V] [Module k V] (π : g →ₗ[k] Module.End k V) :
    (∃ (_ : LieRingModule g V) (_ : LieModule k g V),
        (LieModule.toEnd k g V : g →ₗ[k] Module.End k V) = π) ↔
      ∀ x y, π ⁅x, y⁆ = π x * π y - π y * π x := by
  first
  | exact Aliases.AlgebraE.lieModule_iff_source
      (π := π)
  | exact Aliases.AlgebraE.lieModule_iff_source
      (π := π) ..
  | (apply Aliases.AlgebraE.lieModule_iff_source <;> assumption)

end AliasAgreement.AlgebraE

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieTraceFormRouteModels

open Matrix LieAlgebra.SpecialLinear

/-- The simple Lie algebra `sl₂(ℚ)` of trace-zero `2 × 2` rational matrices. -/
abbrev sl2 : Type := sl (Fin 2) ℚ

/-- The coordinates `X ↦ (X₀₀, X₀₁, X₁₀)` of `sl₂(ℚ)`. -/
def slCoords : sl2 ≃ₗ[ℚ] (Fin 3 → ℚ) where
  toFun X := ![X.1 0 0, X.1 0 1, X.1 1 0]
  invFun v := ⟨!![v 0, v 1; v 2, -v 0], by
    show Matrix.trace (!![v 0, v 1; v 2, -v 0] : Matrix (Fin 2) (Fin 2) ℚ) = 0
    simp [Matrix.trace, Fin.sum_univ_two]⟩
  map_add' X Y := by ext i; fin_cases i <;> rfl
  map_smul' c X := by ext i; fin_cases i <;> rfl
  left_inv X := by
    have h : X.1 0 0 + X.1 1 1 = 0 := by
      have := X.2; change Matrix.trace X.1 = 0 at this
      simpa [Matrix.trace, Fin.sum_univ_two] using this
    apply Subtype.ext
    ext i j; fin_cases i <;> fin_cases j <;> simp; linarith
  right_inv v := by ext i; fin_cases i <;> rfl

/-- An element of `sl₂(ℚ)` has `X₁₁ = -X₀₀`. -/
theorem sl2_apply_one_one (X : sl2) : X.1 1 1 = -X.1 0 0 := by
  have := X.2; change Matrix.trace X.1 = 0 at this
  simp [Matrix.trace, Fin.sum_univ_two] at this; linarith

/-- On the standard representation `ℚ²`, an element of `sl₂(ℚ)` acts by its matrix. -/
theorem toEnd_sl2_std (X : sl2) : LieModule.toEnd ℚ sl2 (Fin 2 → ℚ) X = Matrix.toLin' X.1 := by
  change LieModule.toEnd ℚ gl2 (Fin 2 → ℚ) X.1 = _
  rw [LieModule.toEnd_matrix]; rfl

/-- On the standard representation of `sl₂(ℚ)`, the trace form is `(X, Y) ↦ Tr(XY)`. -/
theorem traceForm_sl2_std_apply (X Y : sl2) :
    LieModule.traceForm ℚ sl2 (Fin 2 → ℚ) X Y = (X.1 * Y.1).trace := by
  rw [LieModule.traceForm_apply_apply, toEnd_sl2_std, toEnd_sl2_std, ← Matrix.toLin'_mul,
    Matrix.trace_toLin'_eq]

/-- In coordinates, the trace form of the standard representation of `sl₂(ℚ)` is
`2 X₀₀ Y₀₀ + X₀₁ Y₁₀ + X₁₀ Y₀₁`. -/
theorem traceForm_sl2_std_coords (X Y : sl2) :
    LieModule.traceForm ℚ sl2 (Fin 2 → ℚ) X Y =
      2 * X.1 0 0 * Y.1 0 0 + X.1 0 1 * Y.1 1 0 + X.1 1 0 * Y.1 0 1 := by
  rw [traceForm_sl2_std_apply]
  simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, sl2_apply_one_one]
  ring

/-- In coordinates, the Killing form of `sl₂(ℚ)` is `4 (2 X₀₀ Y₀₀ + X₀₁ Y₁₀ + X₁₀ Y₀₁)`. -/
theorem killingForm_sl2_coords (x y : sl2) :
    killingForm ℚ sl2 x y =
      4 * (2 * x.1 0 0 * y.1 0 0 + x.1 0 1 * y.1 1 0 + x.1 1 0 * y.1 0 1) := by
  rw [killingForm, LieModule.traceForm_apply_apply, ← LinearMap.trace_conj' _ slCoords,
    LinearMap.trace_eq_matrix_trace ℚ (Pi.basisFun ℚ (Fin 3))]
  simp only [Matrix.trace, Fin.sum_univ_three, LinearMap.toMatrix_apply, Pi.basisFun_apply,
    Pi.basisFun_repr, LinearEquiv.conj_apply_apply, LinearMap.comp_apply,
    LieModule.toEnd_apply_apply, Matrix.diag_apply]
  have hx := sl2_apply_one_one x
  have hy := sl2_apply_one_one y
  simp [slCoords, LieRing.of_associative_ring_bracket, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.sub_apply, hx, hy]
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, hy]
  ring

/-- The trace form `κ_V(x, y) = Tr_V(ρ_V(x) ρ_V(y))` of the standard representation `V = ℚ²` of
the simple Lie algebra `sl₂(ℚ)`, an invariant inner product. The trace form is symmetric and
invariant under the adjoint action of `sl₂(ℚ)`.

See more: Frenkel, *Langlands correspondence for loop groups*, §1.3.5, unnumbered, p. 28. -/
theorem traceFormSl2 : (LieModule.traceForm ℚ sl2 (Fin 2 → ℚ)).IsSymm ∧
    (LieModule.traceForm ℚ sl2 (Fin 2 → ℚ)).lieInvariant sl2 :=
  traceForm_isSymm_and_lieInvariant ℚ sl2 (Fin 2 → ℚ)

/-- The source's sentence at the witness: the Killing form (the adjoint choice) and the trace
form of the standard representation of `sl₂(ℚ)` lie on one line, `κ_𝔤 = 4 κ_V`. -/
theorem traceFormSl2_first :
    killingForm ℚ sl2 = 4 • LieModule.traceForm ℚ sl2 (Fin 2 → ℚ) := by
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  rw [killingForm_sl2_coords, LinearMap.smul_apply, LinearMap.smul_apply,
    traceForm_sl2_std_coords]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]

/-- The standard basis `h = E₀₀ - E₁₁`, `e = E₀₁`, `f = E₁₀` of `sl₂(ℚ)`. -/
def slH : sl2 := singleSubSingle 0 1 1

/-- The raising element `e = E₀₁` of `sl₂(ℚ)`. -/
def slE : sl2 := single 0 1 (by decide) 1

/-- The lowering element `f = E₁₀` of `sl₂(ℚ)`. -/
def slF : sl2 := single 1 0 (by decide) 1

/-- Values at the witness: `κ_V(h, h) = 2`, `κ_V(e, f) = 1`, while the Killing form has
`κ(h, h) = 8`, `κ(e, f) = 4`. -/
theorem traceFormSl2_first_values :
    LieModule.traceForm ℚ sl2 (Fin 2 → ℚ) slH slH = 2 ∧
      LieModule.traceForm ℚ sl2 (Fin 2 → ℚ) slE slF = 1 ∧
      killingForm ℚ sl2 slH slH = 8 ∧ killingForm ℚ sl2 slE slF = 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [traceForm_sl2_std_coords, killingForm_sl2_coords, slH, slE, slF, Matrix.single]
  all_goals norm_num

/-- Separation: the trace form of the standard representation of `sl₂(ℚ)` is nondegenerate,
so it is neither the zero form of a trivial representation nor any degenerate invariant form. -/
theorem traceFormSl2_sep_nondegenerate :
    (LieModule.traceForm ℚ sl2 (Fin 2 → ℚ)).Nondegenerate := by
  have key : ∀ X : sl2, (∀ Y : sl2, LieModule.traceForm ℚ sl2 (Fin 2 → ℚ) X Y = 0) → X = 0 := by
    intro X hX
    have h1 := hX slH
    have h2 := hX slE
    have h3 := hX slF
    simp [traceForm_sl2_std_coords, slH, slE, slF, Matrix.single] at h1 h2 h3
    apply slCoords.injective
    ext i; fin_cases i <;> simp [slCoords, h1, h2, h3]
  refine ⟨key, fun Y hY => key Y fun X => ?_⟩
  rw [← hY X, traceForm_sl2_std_coords, traceForm_sl2_std_coords]
  ring

/-- Separation: the trace form at the witness is not the zero form, the trace form of a trivial
representation. -/
theorem traceFormSl2_sep_ne_zero : LieModule.traceForm ℚ sl2 (Fin 2 → ℚ) ≠ 0 := by
  intro h
  have := traceFormSl2_first_values.1
  rw [h] at this
  simp at this

/-- The coordinates `X ↦ (X₀₀, X₀₁, X₁₀, X₁₁)` of `gl₂(ℚ)`. -/
def glCoords : gl2 ≃ₗ[ℚ] (Fin 4 → ℚ) where
  toFun X := ![X 0 0, X 0 1, X 1 0, X 1 1]
  invFun v := !![v 0, v 1; v 2, v 3]
  map_add' X Y := by ext i; fin_cases i <;> rfl
  map_smul' c X := by ext i; fin_cases i <;> rfl
  left_inv X := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  right_inv v := by ext i; fin_cases i <;> rfl

/-- In coordinates, the Killing form of `gl₂(ℚ)` is
`2 (X₀₀ - X₁₁)(Y₀₀ - Y₁₁) + 4 X₀₁ Y₁₀ + 4 X₁₀ Y₀₁`, that is `4 Tr(XY) - 2 Tr X Tr Y`. -/
theorem killingForm_gl2_coords (x y : gl2) :
    killingForm ℚ gl2 x y =
      2 * (x 0 0 - x 1 1) * (y 0 0 - y 1 1) + 4 * x 0 1 * y 1 0 + 4 * x 1 0 * y 0 1 := by
  rw [killingForm, LieModule.traceForm_apply_apply, ← LinearMap.trace_conj' _ glCoords,
    LinearMap.trace_eq_matrix_trace ℚ (Pi.basisFun ℚ (Fin 4))]
  simp only [Matrix.trace, Fin.sum_univ_four, LinearMap.toMatrix_apply, Pi.basisFun_apply,
    Pi.basisFun_repr, LinearEquiv.conj_apply_apply, LinearMap.comp_apply,
    LieModule.toEnd_apply_apply, Matrix.diag_apply]
  simp [glCoords, LieRing.of_associative_ring_bracket, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.sub_apply]
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  ring

/-- Separation, the nearest degenerate model: the Killing form of the non-simple `gl₂(ℚ)` is an
invariant inner product, non-zero (`κ(E₀₁, E₁₀) = 4`), yet degenerate, with radical the centre
(the scalar matrices); the trace form of the standard representation of `gl₂(ℚ)` is not. -/
theorem traceFormSl2_sep_killing_gl2 :
    ((killingForm ℚ gl2).IsSymm ∧ (killingForm ℚ gl2).lieInvariant gl2) ∧
      killingForm ℚ gl2 (Matrix.single 0 1 1) (Matrix.single 1 0 1) = 4 ∧
      (∀ X : gl2, (∀ Y : gl2, killingForm ℚ gl2 X Y = 0) ↔ ∃ c : ℚ, X = c • 1) ∧
      ¬ (killingForm ℚ gl2).Nondegenerate := by
  have rad : ∀ X : gl2, (∀ Y : gl2, killingForm ℚ gl2 X Y = 0) ↔ ∃ c : ℚ, X = c • 1 := by
    intro X
    constructor
    · intro hX
      have h1 := hX (Matrix.single 0 0 1)
      have h2 := hX (Matrix.single 0 1 1)
      have h3 := hX (Matrix.single 1 0 1)
      simp [killingForm_gl2_coords, Matrix.single] at h1 h2 h3
      refine ⟨X 0 0, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [h2, h3]; linarith
    · rintro ⟨c, rfl⟩ Y
      simp [killingForm_gl2_coords]
  refine ⟨traceForm_isSymm_and_lieInvariant ℚ gl2 gl2, ?_, rad, fun h => ?_⟩
  · simp [killingForm_gl2_coords, Matrix.single]
  · have h1 : (1 : gl2) = 0 := h.1 1 fun Y => (rad 1).2 ⟨1, by simp⟩ Y
    have := congrFun (congrFun h1 0) 0
    simp at this

end LieTraceFormRouteModels

end
