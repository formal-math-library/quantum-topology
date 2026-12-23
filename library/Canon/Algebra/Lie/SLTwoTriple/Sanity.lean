import Canon.Algebra.Lie.SLTwoTriple
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.Matrix
import Mathlib.Algebra.Lie.Sl2

open LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

namespace SLTwoTripleSanity

/-- `𝔤𝔩₂(ℚ)`. -/
abbrev Gl2 : Type := Matrix (Fin 2) (Fin 2) ℚ

/-- `H = diag(1, -1)`. -/
def matH : Gl2 := !![1, 0; 0, -1]

/-- `E = [[0,1],[0,0]]`. -/
def matE : Gl2 := !![0, 1; 0, 0]

/-- `F = [[0,0],[1,0]]`. -/
def matF : Gl2 := !![0, 0; 1, 0]

/-- The Borel `𝔟 ⊂ 𝔤𝔩₂(ℚ)` of upper-triangular matrices. -/
def borel : LieSubalgebra ℚ Gl2 where
  carrier := {X | X 1 0 = 0}
  add_mem' {X Y} hX hY := by simp_all
  zero_mem' := by simp
  smul_mem' c X hX := by simp_all
  lie_mem' {X Y} hX hY := by
    simp_all [LieRing.of_associative_ring_bracket, Matrix.mul_apply, Fin.sum_univ_two]

/-- `⁅H, E⁆ = 2E` in `𝔤𝔩₂(ℚ)`. -/
lemma lie_H_E : ⁅matH, matE⁆ = 2 • matE := by
  rw [LieRing.of_associative_ring_bracket]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [matH, matE, Matrix.mul_apply, Fin.sum_univ_two]

/-- `⁅H, F⁆ = -2F` in `𝔤𝔩₂(ℚ)`. -/
lemma lie_H_F : ⁅matH, matF⁆ = -(2 • matF) := by
  rw [LieRing.of_associative_ring_bracket]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [matH, matF, Matrix.mul_apply, Fin.sum_univ_two]

/-- `⁅E, F⁆ = H` in `𝔤𝔩₂(ℚ)`. -/
lemma lie_E_F : ⁅matE, matF⁆ = matH := by
  rw [LieRing.of_associative_ring_bracket]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [matH, matE, matF, Matrix.mul_apply,
    Fin.sum_univ_two]

/-- `⁅H, E⁆ ≠ -2E`: `E` has `H`-weight `2`, not `-2`. -/
lemma lie_H_E_ne : ⁅matH, matE⁆ ≠ -(2 • matE) := by
  rw [lie_H_E]; intro h
  have := congrFun (congrFun h 0) 1
  norm_num [matE] at this

section Sl2Pair

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Characterisation: whether `(h, f)` is an sl2-pair can be tested with any invariant identification.
Catches a definition that compares `𝔤` and `𝔤*` through a merely linear map.
Catalogue: rt-def-sl2-pair. -/
theorem isSl2Pair_iff (ι : L ≃ₗ⁅R, L⁆ Module.Dual R L) (h : L) (f : Module.Dual R L) :
    IsSl2Pair h f ↔ ∃ e : L, ⁅h, e⁆ = 2 • e ∧ ⁅h, ι.symm f⁆ = -(2 • ι.symm f) ∧ ⁅e, ι.symm f⁆ = h := by
  refine ⟨fun ⟨κ, e, h1, h2, h3⟩ => ?_, fun ⟨e, he⟩ => ⟨ι, e, he⟩⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : L ≃ₗ⁅R, L⁆ L, ι.symm f = φ (κ.symm f) := ⟨κ.trans ι.symm, by simp⟩
  have h_lie (x y : L) : ⁅x, φ y⁆ = φ ⁅x, y⁆ := (φ.toLieModuleHom.map_lie x y).symm
  have h_symm (x y : L) : ⁅x, φ.symm y⁆ = φ.symm ⁅x, y⁆ := (φ.symm.toLieModuleHom.map_lie x y).symm
  refine ⟨φ.symm e, ?_, ?_, ?_⟩
  · rw [h_symm, h1, two_nsmul, two_nsmul, map_add]
  · rw [hφ, h_lie, h2, two_nsmul, two_nsmul, map_neg, map_add]
  · rw [hφ, h_lie, ← lie_skew, h_symm, map_neg, LieModuleEquiv.apply_symm_apply, lie_skew, h3]

/-- The trivial `sl₂` gives the sl2-pair `(0, 0)` (the degenerate case, in which Whittaker
induction is Hamiltonian induction).
Catalogue: rt-def-sl2-pair. -/
theorem isSl2Pair_zero (ι : L ≃ₗ⁅R, L⁆ Module.Dual R L) : IsSl2Pair (0 : L) (0 : Module.Dual R L) :=
  ⟨ι, 0, by simp⟩

/-- Agreement with Mathlib: for `h ≠ 0`, `(h, f)` is an sl2-pair exactly when some `e` makes
`(h, e, ι⁻¹ f)` an `IsSl2Triple`.
Catalogue: rt-def-sl2-pair. -/
theorem isSl2Pair_iff_isSl2Triple (ι : L ≃ₗ⁅R, L⁆ Module.Dual R L) {h : L} (f : Module.Dual R L)
    (hh : h ≠ 0) : IsSl2Pair h f ↔ ∃ e, IsSl2Triple h e (ι.symm f) :=
  (isSl2Pair_iff ι h f).trans ⟨fun ⟨e, h1, h2, h3⟩ => ⟨e, ⟨hh, h3, h1, h2⟩⟩, fun ⟨e, t⟩ =>
    ⟨e, t.lie_h_e_nsmul, t.lie_h_f_nsmul, t.lie_e_f⟩⟩

end Sl2Pair

/-- The invariant identification of `𝔤𝔩₂(ℚ)` with its dual by the trace form. -/
noncomputable def traceEquiv : Gl2 ≃ₗ⁅ℚ, Gl2⁆ Module.Dual ℚ Gl2 where
  __ := LinearMap.linearEquivOfInjective
    (LinearMap.mk₂ ℚ (fun X Y : Gl2 => (X * Y).trace) (by simp [add_mul]) (by simp)
      (by simp [mul_add]) (by simp))
    (fun X Y h => Matrix.ext_iff_trace_mul_right.2 fun Z => LinearMap.congr_fun h Z)
    Subspace.dual_finrank_eq.symm
  map_lie' {X Y} := LinearMap.ext fun Z => by
    change ((X * Y - Y * X) * Z).trace = -(Y * (X * Z - Z * X)).trace
    rw [sub_mul, mul_sub, Matrix.trace_sub, Matrix.trace_sub, mul_assoc, Matrix.trace_mul_comm X,
      mul_assoc, mul_assoc, neg_sub]

/-- `(H, f)` with `f(X) = tr(F X)` is an sl2-pair in `𝔤𝔩₂(ℚ)`, with `e = E`.
Catalogue: rt-def-sl2-pair. -/
theorem isSl2Pair_H_F : IsSl2Pair matH (traceEquiv matF) :=
  ⟨traceEquiv, matE, lie_H_E, by rw [LieModuleEquiv.symm_apply_apply]; exact lie_H_F,
    by rw [LieModuleEquiv.symm_apply_apply]; exact lie_E_F⟩

/-- `(H, f)` with `f(X) = tr(E X)` is not an sl2-pair: `f` must have `h`-weight `-2`.
Catalogue: rt-def-sl2-pair. -/
theorem not_isSl2Pair_H_E : ¬ IsSl2Pair matH (traceEquiv matE) := by
  rw [isSl2Pair_iff traceEquiv]
  rintro ⟨e, -, h, -⟩
  rw [LieModuleEquiv.symm_apply_apply] at h
  exact lie_H_E_ne h

/-- For `𝔤𝔩₂` and `h = H` (the triple of `E`), `𝔤_0` is the upper-triangular Borel.
Catalogue: rt-con-jacobson-morozov-sl2-triple-associated-parabolic. -/
theorem jacobsonMorozovParabolic_H :
    (jacobsonMorozovParabolic ℚ matH : Set Gl2) = {X | X 1 0 = 0} := by
  ext X
  change X ∈ jacobsonMorozovFiltration ℚ matH 0 ↔ _
  constructor
  · intro hX
    refine Submodule.iSup_induction _ (motive := fun X : Gl2 => X 1 0 = 0) hX ?_ (by simp)
      fun _ _ h₁ h₂ => by simp [h₁, h₂]
    rintro ⟨j, hj⟩ X hX
    rw [Module.End.mem_eigenspace_iff, ad_apply, LieRing.of_associative_ring_bracket] at hX
    have h := congrFun (congrFun hX 1) 0
    have hj' : (0 : ℚ) ≤ j := by exact_mod_cast hj
    simp [matH, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] at h
    exact (mul_eq_zero.1 (show X 1 0 * ((j : ℚ) + 2) = 0 by linarith)).resolve_right
      (ne_of_gt (by linarith))
  · intro (hX : X 1 0 = 0)
    have hX' : X = !![X 0 0, 0; 0, X 1 1] + X 0 1 • matE := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [matE, hX]
    rw [hX']
    refine add_mem (Submodule.mem_iSup_of_mem ⟨0, le_rfl⟩ ?_)
      (Submodule.mem_iSup_of_mem ⟨2, by norm_num⟩ (Submodule.smul_mem _ _ ?_))
    all_goals rw [Module.End.mem_eigenspace_iff, ad_apply, LieRing.of_associative_ring_bracket]
    all_goals ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [matH, matE, Matrix.mul_apply, Fin.sum_univ_two]

/-- `ad h` acts on `E` by `2`, so `E ∈ 𝔤_2` (weights are eigenvalues, not half-eigenvalues).
Catalogue: rt-con-jacobson-morozov-sl2-triple-associated-parabolic. -/
theorem matE_mem_jacobsonMorozovFiltration_two :
    matE ∈ jacobsonMorozovFiltration ℚ matH 2 := by
  refine Submodule.mem_iSup_of_mem ⟨2, le_rfl⟩ ?_
  rw [Module.End.mem_eigenspace_iff, ad_apply, lie_H_E]
  norm_num [two_smul]

/-- The filtration of `𝔤𝔩₂` ends at `2`: `𝔤_3 = 0`.
Catalogue: rt-con-jacobson-morozov-sl2-triple-associated-parabolic. -/
theorem jacobsonMorozovFiltration_three : jacobsonMorozovFiltration ℚ matH 3 = ⊥ := by
  refine eq_bot_iff.2 fun X hX => ?_
  refine Submodule.iSup_induction _ (motive := fun X : Gl2 => X ∈ (⊥ : Submodule ℚ Gl2)) hX ?_
    (by simp) fun _ _ h₁ h₂ => by simp_all
  rintro ⟨j, hj⟩ X hX
  rw [Module.End.mem_eigenspace_iff, ad_apply, LieRing.of_associative_ring_bracket] at hX
  have hj' : (3 : ℚ) ≤ j := by exact_mod_cast hj
  rw [Submodule.mem_bot]
  ext a b
  have h := congrFun (congrFun hX a) b
  fin_cases a <;> fin_cases b <;>
    simp [matH, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] at h ⊢
  · exact h.resolve_left (by omega)
  · exact (mul_eq_zero.1 (show X 0 1 * ((j : ℚ) - 2) = 0 by linarith)).resolve_right
      (ne_of_gt (by linarith))
  · exact (mul_eq_zero.1 (show X 1 0 * ((j : ℚ) + 2) = 0 by linarith)).resolve_right
      (ne_of_gt (by linarith))
  · exact h.resolve_left (by omega)

/-- `𝔰𝔩₂(ℚ)`. -/
abbrev Sl2 : Type := SpecialLinear.sl (Fin 2) ℚ

/-- For `𝔤 = 𝔰𝔩₂(ℚ)` and `h = diag(1, -1)` (the triple of the standard nilpotent), `𝔭 = 𝔤_0`
is the Borel of upper-triangular matrices.
Catalogue: rt-con-jacobson-morozov-sl2-triple-associated-parabolic. -/
theorem jacobsonMorozovParabolic_sl2 :
    (jacobsonMorozovParabolic ℚ (SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : ℚ)) :
      Set Sl2) = {X | X.1 1 0 = 0} := by
  have tr : ∀ X : Sl2, X.1 1 1 = -X.1 0 0 := fun X => by
    have := X.2
    change Matrix.trace X.1 = 0 at this
    rw [Matrix.trace_fin_two] at this
    linear_combination this
  ext X
  change X ∈ jacobsonMorozovFiltration ℚ _ 0 ↔ _
  constructor
  · intro hX
    refine Submodule.iSup_induction _ (motive := fun X : Sl2 => X.1 1 0 = 0) hX ?_ (by simp)
      fun _ _ h₁ h₂ => by simp [h₁, h₂]
    rintro ⟨j, hj⟩ X hX
    rw [Module.End.mem_eigenspace_iff, ad_apply] at hX
    have h := congrFun (congrFun (congrArg Subtype.val hX) 1) 0
    rw [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket] at h
    have hj' : (0 : ℚ) ≤ j := by exact_mod_cast hj
    simp [SpecialLinear.val_singleSubSingle, Matrix.mul_apply, Matrix.single_apply] at h
    exact (mul_eq_zero.1 (show X.1 1 0 * ((j : ℚ) + 2) = 0 by linarith)).resolve_right
      (ne_of_gt (by linarith))
  · intro (hX : X.1 1 0 = 0)
    have hX' : X = SpecialLinear.singleSubSingle 0 1 (X.1 0 0) +
        SpecialLinear.single 0 1 (by decide) (X.1 0 1) := by
      apply Subtype.ext
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [SpecialLinear.val_singleSubSingle, SpecialLinear.val_single, hX, tr]
    rw [hX']
    refine add_mem (Submodule.mem_iSup_of_mem ⟨0, le_rfl⟩ ?_)
      (Submodule.mem_iSup_of_mem ⟨2, by norm_num⟩ ?_)
    all_goals rw [Module.End.mem_eigenspace_iff, ad_apply]; apply Subtype.ext
    all_goals rw [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket]
    all_goals ext i j; fin_cases i <;> fin_cases j <;>
      simp [SpecialLinear.val_singleSubSingle, SpecialLinear.val_single, Matrix.single_apply,
        Matrix.mul_apply] <;> ring

/-- Degenerate: for `h = 0` every weight is `0`, so the parabolic is all of `L`.
Catalogue: rt-con-jacobson-morozov-sl2-triple-associated-parabolic. -/
theorem jacobsonMorozovParabolic_zero {K L : Type*} [Field K] [CharZero K] [LieRing L]
    [LieAlgebra K L] : jacobsonMorozovParabolic K (0 : L) = ⊤ := by
  refine eq_top_iff.2 fun x _ => Submodule.mem_iSup_of_mem (⟨0, le_rfl⟩ : {j : ℤ // 0 ≤ j}) ?_
  simp

/-- Degenerate: for `h = 0` in characteristic zero, `𝔤_1 = 0` (no positive weights).
Catalogue: rt-con-jacobson-morozov-sl2-triple-associated-parabolic. -/
theorem jacobsonMorozovFiltration_zero_one {K L : Type*} [Field K] [CharZero K] [LieRing L]
    [LieAlgebra K L] : jacobsonMorozovFiltration K (0 : L) 1 = ⊥ := by
  refine le_bot_iff.1 (iSup_le fun j x hx => ?_)
  rw [Module.End.mem_eigenspace_iff, map_zero, LinearMap.zero_apply] at hx
  have hj : ((j.1 : ℤ) : K) ≠ 0 := Int.cast_ne_zero.2 (by have := j.2; omega)
  exact (Submodule.mem_bot K).2 ((smul_eq_zero.1 hx.symm).resolve_left hj)

/-- Elements of `[𝔤𝔩₂, 𝔤𝔩₂]` have trace zero. -/
lemma trace_eq_zero_of_mem {x : Gl2} (hx : x ∈ ⁅(⊤ : LieIdeal ℚ Gl2), (⊤ : LieIdeal ℚ Gl2)⁆) :
    Matrix.trace x = 0 := by
  have hx' : x ∈ (⁅(⊤ : LieIdeal ℚ Gl2), (⊤ : LieIdeal ℚ Gl2)⁆ : LieIdeal ℚ Gl2).toSubmodule :=
    hx
  clear hx
  rw [LieSubmodule.lieIdeal_oper_eq_linear_span] at hx'
  induction hx' using Submodule.span_induction with
  | mem y hy => obtain ⟨a, b, rfl⟩ := hy; simp
  | zero => simp
  | add _ _ _ _ h₁ h₂ => simp [Matrix.trace_add, h₁, h₂]
  | smul _ _ _ h => simp [Matrix.trace_smul, h]

/-- `F ∈ O_{{α}}` in `𝔤𝔩₂` (`c = 1`, `q = 0`).
Catalogue: rt-def-locus-o-j-nilpotent-elements-support-j. -/
theorem matF_mem_nilpotentLocus :
    matF ∈ nilpotentLocusWithSupport borel (fun _ : Unit => matF) {()} := by
  refine ⟨⟨1, by simp, by simp [borel]⟩, ad_nilpotent_of_nilpotent ⟨2, ?_⟩, ?_⟩
  · rw [sq]; ext i j; fin_cases i <;> fin_cases j <;> simp [matF, Matrix.mul_apply,
      Fin.sum_univ_two]
  · have : ⁅matF, !![(1 : ℚ), 0; 0, 0]⁆ = matF := by
      rw [LieRing.of_associative_ring_bracket]
      ext i j; fin_cases i <;> fin_cases j <;> simp [matF]
    rw [← this]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)

/-- `1 + F ∉ O_{{α}}`: `ad(1 + F) = ad F` is nilpotent and `1 ∈ 𝔟`, but `1 + F` has trace `2`, so it
is not a nilpotent element (central part nonzero).
Catalogue: rt-def-locus-o-j-nilpotent-elements-support-j. -/
theorem one_add_matF_not_mem_nilpotentLocus :
    1 + matF ∉ nilpotentLocusWithSupport borel (fun _ : Unit => matF) {()} := by
  rintro ⟨-, -, h⟩
  have := trace_eq_zero_of_mem h
  norm_num [Matrix.trace_fin_two, matF] at this

/-- `E ∉ O_{{α}}`: `E` is nilpotent and lies in `𝔟`, but its `F`-coefficient is `0`, not nonzero.
Catalogue: rt-def-locus-o-j-nilpotent-elements-support-j. -/
theorem matE_not_mem_nilpotentLocus :
    matE ∉ nilpotentLocusWithSupport borel (fun _ : Unit => matF) {()} := by
  rintro ⟨⟨c, hc, hb⟩, -, -⟩
  have h0 : (matE - ∑ i ∈ {()}, c i • matF) 1 0 = 0 := hb
  simp [matE, matF] at h0
  exact hc () (Finset.mem_singleton_self _) h0

/-- Degenerate: for `J = ∅` the locus `O_∅` is the set of nilpotent elements of `b` (`ad x`
nilpotent and `x ∈ [L, L]`).
Catalogue: rt-def-locus-o-j-nilpotent-elements-support-j. -/
theorem mem_nilpotentLocusWithSupport_empty {R L ι : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] (b : LieSubalgebra R L) (f : ι → L) (x : L) :
    x ∈ nilpotentLocusWithSupport b f ∅ ↔
      x ∈ b ∧ IsNilpotent (ad R L x) ∧ x ∈ ⁅(⊤ : LieIdeal R L), (⊤ : LieIdeal R L)⁆ := by
  simp [nilpotentLocusWithSupport]

/-- `𝔾ₐ(ℚ)`, written multiplicatively. -/
abbrev Ga : Type := Multiplicative ℚ

/-- The identity character `P = 𝔾ₐ → 𝔾ₐ`. -/
def chiId : (⊤ : Subgroup Ga) →* Multiplicative ℚ := (⊤ : Subgroup Ga).subtype

/-- Translating by `t = 1` along the fibre equals moving by `p ∈ P` with `χ(p) = -1`:
`1 + [*, 0, 1] = [*, 0, -1]` in `Ψ` for `χ = id`.
Catalogue: rt-con-ga-bundle-x-built-nilpotent-element-sl2-triple. -/
theorem gaBundle_translate_eq :
    Subgroup.GaBundle.translate (1 : ℚ)
        (Quotient.mk ((⊤ : Subgroup Ga).gaBundleSetoid PUnit chiId) ((), 0, 1)) =
      Quotient.mk ((⊤ : Subgroup Ga).gaBundleSetoid PUnit chiId)
        ((), 0, Multiplicative.ofAdd (-1)) := by
  refine Quotient.sound ⟨⟨Multiplicative.ofAdd 1, trivial⟩, ?_⟩
  simp [chiId]

/-- For `f = 0` (`χ = 1`) the bundle is trivial: `[*, 0, g] ≠ [*, 1, g]`.
Catalogue: rt-con-ga-bundle-x-built-nilpotent-element-sl2-triple. -/
theorem gaBundle_trivial_ne :
    Quotient.mk ((⊤ : Subgroup Ga).gaBundleSetoid PUnit (1 : _ →* Multiplicative ℚ)) ((), 0, 1) ≠
      Quotient.mk ((⊤ : Subgroup Ga).gaBundleSetoid PUnit (1 : _ →* Multiplicative ℚ))
        ((), 1, 1) := by
  intro h
  obtain ⟨p, hp⟩ := Quotient.exact h
  simp at hp

/-- The projection `Ψ → X` is `G`-equivariant: `proj ([s, a, g] · g') = [s, g] · g'`.
Catalogue: rt-con-ga-bundle-x-built-nilpotent-element-sl2-triple. -/
theorem gaBundle_proj_smul {G : Type*} [Group G] {P : Subgroup G} {S : Type*} [MulAction P S]
    {k : Type*} [AddCommGroup k] {χ : P →* Multiplicative k} (g : Gᵐᵒᵖ) (x : P.GaBundle S χ) :
    Subgroup.GaBundle.proj (g • x) = g • Subgroup.GaBundle.proj x :=
  Quotient.inductionOn' x fun _ => rfl

end SLTwoTripleSanity
