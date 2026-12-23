import Canon.Algebra.Lie.ManinPair
import Canon.CategoryTheory.Monoidal.Braided.Coboundary
import Canon.Lie.InvariantTensor
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Prod
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring


section

open scoped TensorProduct

/-- `finrank` of a Lie subalgebra is that of its underlying submodule. -/
theorem finrank_lieSubalgebra {L : Type*} [LieRing L] [LieAlgebra ℚ L] (a : LieSubalgebra ℚ L) :
    Module.finrank ℚ a = Module.finrank ℚ a.toSubmodule :=
  LinearEquiv.finrank_eq
    { toFun := fun x => ⟨x.1, x.2⟩, invFun := fun x => ⟨x.1, x.2⟩, map_add' := fun _ _ => rfl,
      map_smul' := fun _ _ => rfl, left_inv := fun _ => rfl, right_inv := fun _ => rfl }

/-- The functional `f ⊗ h : V ⊗ V → ℚ`. -/
def ev2 {V : Type*} [AddCommGroup V] [Module ℚ V] (f h : Module.Dual ℚ V) : V ⊗[ℚ] V →ₗ[ℚ] ℚ :=
  TensorProduct.lift ((LinearMap.mul ℚ ℚ).compl₁₂ f h)

@[simp] theorem ev2_tmul {V : Type*} [AddCommGroup V] [Module ℚ V] (f h : Module.Dual ℚ V)
    (a b : V) : ev2 f h (a ⊗ₜ b) = f a * h b := by
  simp [ev2]

/-- The quadratic form `ξ ↦ ξ(v)²` on `V*`. -/
def sqEval {V : Type*} [AddCommGroup V] [Module ℚ V] (v : V) :
    QuadraticForm ℚ (Module.Dual ℚ V) :=
  QuadraticMap.linMulLin (Module.Dual.eval ℚ V v) (Module.Dual.eval ℚ V v)

@[simp] theorem sqEval_apply {V : Type*} [AddCommGroup V] [Module ℚ V] (v : V)
    (ξ : Module.Dual ℚ V) : sqEval v ξ = ξ v * ξ v := rfl

section Associative

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- The test Lie algebra `gl₂(ℚ)`. -/
abbrev maninPairGl2 : Type := Matrix (Fin 2) (Fin 2) ℚ

/-- The matrix unit `E₁₁`. -/
abbrev e11 : maninPairGl2 := !![1, 0; 0, 0]

/-- The matrix unit `E₁₂`. -/
abbrev e12 : maninPairGl2 := !![0, 1; 0, 0]

/-- The coordinate functional `m ↦ m i j` on `gl₂(ℚ)`. -/
abbrev ent (i j : Fin 2) : Module.Dual ℚ maninPairGl2 := Matrix.entryLinearMap ℚ ℚ i j

/-- The bracket of the abelian plane `ℚ × ℚ` vanishes. -/
theorem lie_prod_eq_zero (x y : ℚ × ℚ) : ⁅x, y⁆ = 0 := by
  ext <;> simp [Ring.lie_def, mul_comm]

/-- Instance: `1 ⊗ 1` is a Casimir tensor on `gl₂(ℚ)` (the identity matrix is central).

Catalogue: qt-def-casimir-lie-algebra-sanity-1. -/
theorem casimir_one_tmul_one : ∃ C : CasimirLieAlgebra ℚ maninPairGl2, C.tensor = (1 : maninPairGl2) ⊗ₜ (1 : maninPairGl2) :=
  ⟨⟨1 ⊗ₜ 1, by simp, fun x => by
    simp [TensorProduct.LieModule.lie_tmul_right, Ring.lie_def]⟩, rfl⟩

/-- Non-instance: on the abelian plane `(1,0) ⊗ (0,1)` is invariant but not symmetric, so it is
not a Casimir tensor.

Catalogue: qt-def-casimir-lie-algebra-sanity-2. -/
theorem not_casimir_tmul_asymm :
    (∀ x : ℚ × ℚ, ⁅x, ((1, 0) : ℚ × ℚ) ⊗ₜ[ℚ] ((0, 1) : ℚ × ℚ)⁆ = 0) ∧
      ¬ ∃ C : CasimirLieAlgebra ℚ (ℚ × ℚ), C.tensor = ((1, 0) : ℚ × ℚ) ⊗ₜ ((0, 1) : ℚ × ℚ) := by
  refine ⟨fun x => by simp [TensorProduct.LieModule.lie_tmul_right, Ring.lie_def, mul_comm], ?_⟩
  rintro ⟨C, hC⟩
  have h := congrArg (ev2 (LinearMap.fst ℚ ℚ ℚ) (LinearMap.snd ℚ ℚ ℚ)) C.symm
  rw [hC, TensorProduct.comm_tmul] at h
  simp at h

/-- Non-instance: `E₁₁ ⊗ E₁₁` is symmetric but not `gl₂`-invariant: `⁅E₁₂, E₁₁ ⊗ E₁₁⁆ ≠ 0`.

Catalogue: qt-def-casimir-lie-algebra-sanity-3. -/
theorem not_casimir_e11_tmul_e11 : ¬ ∃ C : CasimirLieAlgebra ℚ maninPairGl2, C.tensor = e11 ⊗ₜ e11 := by
  rintro ⟨C, hC⟩
  have h := congrArg (ev2 (ent 0 1) (ent 0 0)) (C.lie_tensor e12)
  rw [hC, TensorProduct.LieModule.lie_tmul_right] at h
  norm_num [Ring.lie_def, Matrix.mul_fin_two, e11, e12] at h

/-- Characterisation (agreement): a Casimir Lie algebra structure on `g` is exactly a
quasitriangular Lie quasi-bialgebra structure on `g` (`QuasitriangularLieQuasiBialgebra` of
`Canon.CategoryTheory.Monoidal.Braided.Coboundary`, over a field and with `g`
finite-dimensional): the same symmetric tensor, with invariance read through
`LieModule.mem_maxTrivSubmodule`. Both round trips are `rfl`.

Catalogue: qt-def-casimir-lie-algebra-sanity-4. -/
def CasimirLieAlgebra.equivQuasitriangularLieQuasiBialgebra (K : Type*) [Field K] (g : Type*)
    [LieRing g] [LieAlgebra K g] [FiniteDimensional K g] :
    CasimirLieAlgebra K g ≃ QuasitriangularLieQuasiBialgebra K g where
  toFun C := ⟨C.tensor, C.symm, (LieModule.mem_maxTrivSubmodule K g _ _).mpr C.lie_tensor⟩
  invFun T := ⟨T.t, T.comm_t, (LieModule.mem_maxTrivSubmodule K g _ _).mp T.t_mem⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Instance: `ξ ↦ ξ(1)²` on `gl₂(ℚ)*` is coadjoint-invariant (the identity is central), although
it is degenerate.

Catalogue: qt-def-pre-metric-lie-coalgebra-sanity-1. -/
theorem preMetric_sqEval_one : ∃ P : PreMetricLieCoalgebra ℚ maninPairGl2, P.form = sqEval (1 : maninPairGl2) :=
  ⟨⟨sqEval 1, fun x ξ => by simp [QuadraticMap.polar, Ring.lie_def]⟩, rfl⟩

/-- Non-instance: `ξ ↦ ξ(E₁₁)²` on `gl₂(ℚ)*` is not coadjoint-invariant.

Catalogue: qt-def-pre-metric-lie-coalgebra-sanity-2. -/
theorem not_preMetric_sqEval_e11 : ¬ ∃ P : PreMetricLieCoalgebra ℚ maninPairGl2, P.form = sqEval e11 := by
  rintro ⟨P, hP⟩
  have h := P.polar_lie_self e12 (ent 0 0 + ent 0 1)
  rw [hP] at h
  norm_num [QuadraticMap.polar, Ring.lie_def, Matrix.mul_fin_two, e11, e12] at h

/-- Instance: on the dual of the abelian line `ℚ`, `ξ ↦ ξ(1)²` is a metric Lie coalgebra.

Catalogue: qt-def-metric-lie-coalgebra-sanity-1. -/
theorem metric_line : ∃ M : MetricLieCoalgebra ℚ ℚ, M.form = sqEval (1 : ℚ) := by
  refine ⟨⟨⟨sqEval 1, fun x ξ => by simp [QuadraticMap.polar, Ring.lie_def, mul_comm]⟩, ?_⟩, rfl⟩
  refine ⟨?_, ?_⟩ <;> intro ξ h <;>
  · have h1 := h ξ
    simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, sqEval_apply,
      LinearMap.add_apply] at h1
    have h2 : ξ 1 * ξ 1 = 0 := by linear_combination h1 / 2
    exact LinearMap.ext_ring (by simpa using mul_self_eq_zero.mp h2)

/-- Non-instance: `ξ ↦ ξ(1)²` on `gl₂(ℚ)*` is pre-metric (`preMetric_sqEval_one`) but not
metric: `E₁₂*` is in its radical.

Catalogue: qt-def-metric-lie-coalgebra-sanity-2. -/
theorem not_metric_sqEval_one : ¬ ∃ M : MetricLieCoalgebra ℚ maninPairGl2, M.form = sqEval (1 : maninPairGl2) := by
  rintro ⟨M, hM⟩
  have h := M.nondegenerate.1 (ent 0 1) (fun η => by
    rw [hM]; simp [QuadraticMap.polar])
  have := LinearMap.congr_fun h e12
  simp [e12] at this

/-- The hyperbolic form `ξ ↦ ξ(1,0) ξ(0,1)` on the dual of the abelian plane. -/
def hypDual : QuadraticForm ℚ (Module.Dual ℚ (ℚ × ℚ)) :=
  QuadraticMap.linMulLin (Module.Dual.eval ℚ _ (1, 0)) (Module.Dual.eval ℚ _ (0, 1))

/-- Instance: the hyperbolic form on the dual of the abelian plane is metric, although it is
isotropic (`hypDual (fst) = 0`): non-degenerate is not anisotropic.

Catalogue: qt-def-metric-lie-coalgebra-sanity-3. -/
theorem metric_hypDual : (∃ M : MetricLieCoalgebra ℚ (ℚ × ℚ), M.form = hypDual) ∧
    hypDual (LinearMap.fst ℚ ℚ ℚ) = 0 ∧ LinearMap.fst ℚ ℚ ℚ ≠ 0 := by
  refine ⟨⟨⟨⟨hypDual, fun x ξ => by
    simp [QuadraticMap.polar, hypDual, Ring.lie_def, mul_comm]⟩, ?_⟩, rfl⟩,
    by simp [hypDual], fun h => by simpa using LinearMap.congr_fun h (1, 0)⟩
  refine ⟨?_, ?_⟩ <;> intro ξ h <;>
  · have h1 := h (LinearMap.fst ℚ ℚ ℚ)
    have h2 := h (LinearMap.snd ℚ ℚ ℚ)
    simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, hypDual,
      QuadraticMap.linMulLin_apply, Module.Dual.eval_apply, LinearMap.add_apply,
      LinearMap.fst_apply, LinearMap.snd_apply] at h1 h2
    have e1 : ξ (1, 0) = 0 := by linear_combination h2
    have e2 : ξ (0, 1) = 0 := by linear_combination h1
    ext <;> simp [e1, e2]

/-- Instance: `ℚ · tr ⊆ gl₂(ℚ)*` is a Lie subcoalgebra: its annihilator `sl₂` is an ideal.

Catalogue: qt-def-lie-subcoalgebra-sanity-1. -/
theorem lieSubcoalgebra_span_trace : ∃ V : LieSubcoalgebra ℚ maninPairGl2,
    V.toSubmodule = Submodule.span ℚ {Matrix.traceLinearMap (Fin 2) ℚ ℚ} := by
  refine ⟨⟨Submodule.span ℚ {Matrix.traceLinearMap (Fin 2) ℚ ℚ}, fun x y _ => ?_⟩, rfl⟩
  rw [Submodule.mem_dualCoannihilator]
  intro φ hφ
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hφ
  simp [Ring.lie_def, Matrix.trace_sub, Matrix.trace_mul_comm x y]

/-- Non-instance: `ℚ · E₁₂* ⊆ gl₂(ℚ)*` is not a Lie subcoalgebra: its annihilator (the lower
triangular matrices) is a subalgebra but not an ideal, `⁅E₁₂, E₁₁⁆ = -E₁₂`.

Catalogue: qt-def-lie-subcoalgebra-sanity-2. -/
theorem not_lieSubcoalgebra_span_ent01 :
    ¬ ∃ V : LieSubcoalgebra ℚ maninPairGl2, V.toSubmodule = Submodule.span ℚ {ent 0 1} := by
  rintro ⟨V, hV⟩
  have h := V.lie_mem_dualCoannihilator e12 e11 (by
    rw [hV, Submodule.mem_dualCoannihilator]
    intro φ hφ
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hφ
    simp [e11])
  rw [hV, Submodule.mem_dualCoannihilator] at h
  have := h (ent 0 1) (Submodule.mem_span_singleton_self _)
  norm_num [Ring.lie_def, Matrix.mul_fin_two, e11, e12] at this

/-- Degenerate case: the trivial subspaces `0` and `gl₂(ℚ)*` are Lie subcoalgebras (their
annihilators `gl₂` and `0` are ideals).

Catalogue: qt-def-lie-subcoalgebra-sanity-3. -/
theorem lieSubcoalgebra_bot_top : (∃ V : LieSubcoalgebra ℚ maninPairGl2, V.toSubmodule = ⊥) ∧
    ∃ V : LieSubcoalgebra ℚ maninPairGl2, V.toSubmodule = ⊤ := by
  refine ⟨⟨⟨⊥, fun x y _ => ?_⟩, rfl⟩, ⟨⟨⊤, fun x y hy => ?_⟩, rfl⟩⟩
  · simp [Submodule.dualCoannihilator_bot]
  · rw [Submodule.dualCoannihilator_top, Submodule.mem_bot] at hy ⊢
    rw [hy, lie_zero]

end Associative


section Abelian

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- The hyperbolic form `B(v, w) = v₁ w₂ + v₂ w₁` on the abelian plane. -/
def hyp : LinearMap.BilinForm ℚ (ℚ × ℚ) :=
  (LinearMap.mul ℚ ℚ).compl₁₂ (LinearMap.fst ℚ ℚ ℚ) (LinearMap.snd ℚ ℚ ℚ) +
    (LinearMap.mul ℚ ℚ).compl₁₂ (LinearMap.snd ℚ ℚ ℚ) (LinearMap.fst ℚ ℚ ℚ)

@[simp] theorem hyp_apply (v w : ℚ × ℚ) : hyp v w = v.1 * w.2 + v.2 * w.1 := by simp [hyp]

/-- The symplectic form `B(v, w) = v₁ w₂ - v₂ w₁` on the abelian plane. -/
def symp : LinearMap.BilinForm ℚ (ℚ × ℚ) :=
  (LinearMap.mul ℚ ℚ).compl₁₂ (LinearMap.fst ℚ ℚ ℚ) (LinearMap.snd ℚ ℚ ℚ) -
    (LinearMap.mul ℚ ℚ).compl₁₂ (LinearMap.snd ℚ ℚ ℚ) (LinearMap.fst ℚ ℚ ℚ)

@[simp] theorem symp_apply (v w : ℚ × ℚ) : symp v w = v.1 * w.2 - v.2 * w.1 := by simp [symp]

/-- A subspace of the abelian plane, as a Lie subalgebra. -/
def abelSub (p : Submodule ℚ (ℚ × ℚ)) : LieSubalgebra ℚ (ℚ × ℚ) :=
  { p with lie_mem' := fun {x y} _ _ => by rw [lie_prod_eq_zero x y]; exact p.zero_mem }

/-- The line `ℚ × 0`. -/
def lineL : LieSubalgebra ℚ (ℚ × ℚ) := abelSub (LinearMap.range (LinearMap.inl ℚ ℚ ℚ))

/-- The diagonal `{(t, t)}`. -/
def diagL : LieSubalgebra ℚ (ℚ × ℚ) :=
  abelSub (LinearMap.range (LinearMap.prod LinearMap.id LinearMap.id))

theorem finrank_plane : Module.finrank ℚ (ℚ × ℚ) = 2 := by
  rw [Module.finrank_prod, Module.finrank_self]

/-- Instance: `ℚ × 0` is Lagrangian in the hyperbolic plane.

Catalogue: qt-def-lagrangian-subalgebra-sanity-1. -/
theorem isLagrangian_lineL : lineL.IsLagrangian hyp := by
  refine ⟨fun x hx y hy => ?_, ?_⟩
  · obtain ⟨s, rfl⟩ := LinearMap.mem_range.mp hx
    obtain ⟨t, rfl⟩ := LinearMap.mem_range.mp hy
    simp
  · have h1 : Module.finrank ℚ lineL = 1 := (finrank_lieSubalgebra _).trans
      ((LinearMap.finrank_range_of_inj LinearMap.inl_injective).trans (Module.finrank_self ℚ))
    rw [h1, finrank_plane]

/-- Non-instance: `0` is isotropic but not Lagrangian in the hyperbolic plane.

Catalogue: qt-def-lagrangian-subalgebra-sanity-2. -/
theorem not_isLagrangian_bot : ¬ (⊥ : LieSubalgebra ℚ (ℚ × ℚ)).IsLagrangian hyp := by
  intro h
  have := h.two_mul_finrank
  rw [finrank_lieSubalgebra, LieSubalgebra.bot_toSubmodule, finrank_bot, finrank_plane] at this
  omega

/-- Non-instance: the diagonal has half the dimension but is not isotropic: `B((1,1),(1,1)) = 2`.

Catalogue: qt-def-lagrangian-subalgebra-sanity-3. -/
theorem not_isLagrangian_diagL : ¬ diagL.IsLagrangian hyp := by
  intro h
  have hm : ((1, 1) : ℚ × ℚ) ∈ diagL := LinearMap.mem_range.mpr ⟨1, rfl⟩
  have := h.isotropic _ hm _ hm
  norm_num at this

theorem hyp_nondegenerate : hyp.Nondegenerate := by
  refine ⟨?_, ?_⟩
  · intro v h
    have h1 := h (1, 0)
    have h2 := h (0, 1)
    simp at h1 h2
    exact Prod.ext h2 h1
  · intro w h
    have h1 := h (1, 0)
    have h2 := h (0, 1)
    simp at h1 h2
    exact Prod.ext h2 h1

/-- Instance: the hyperbolic plane with `ℚ × 0` is a Manin pair.

Catalogue: qt-def-manin-pair-sanity-1. -/
theorem maninPair_hyp : ∃ P : ManinPair ℚ (ℚ × ℚ), P.form = hyp ∧ P.lagrangian = lineL :=
  ⟨⟨hyp, ⟨fun v w => by simp only [hyp_apply]; ring⟩, by
    intro x y z; simp only [lie_prod_eq_zero, map_zero, LinearMap.zero_apply, neg_zero],
    hyp_nondegenerate, lineL, isLagrangian_lineL⟩, rfl, rfl⟩

/-- Non-instance: an odd-dimensional metric Lie algebra (the line `ℚ`) has no Manin pair.

Catalogue: qt-def-manin-pair-sanity-2. -/
theorem isEmpty_maninPair_line : IsEmpty (ManinPair ℚ ℚ) :=
  ⟨fun P => by have := P.isLagrangian.two_mul_finrank; rw [Module.finrank_self] at this; omega⟩

/-- Non-instance: the zero form (for which `ℚ × 0` is Lagrangian) gives no Manin pair.

Catalogue: qt-def-manin-pair-sanity-3. -/
theorem not_maninPair_zero : ¬ ∃ P : ManinPair ℚ (ℚ × ℚ), P.form = 0 := by
  rintro ⟨P, hP⟩
  have := P.nondegenerate
  rw [hP] at this
  exact LinearMap.BilinForm.not_nondegenerate_zero ℚ (ℚ × ℚ) this

/-- Non-instance: the symplectic form (non-degenerate, `ℚ × 0` Lagrangian) is not symmetric, so
gives no Manin pair.

Catalogue: qt-def-manin-pair-sanity-4. -/
theorem not_maninPair_symp : ¬ ∃ P : ManinPair ℚ (ℚ × ℚ), P.form = symp := by
  rintro ⟨P, hP⟩
  have := P.isSymm.eq (1, 0) (0, 1)
  rw [hP] at this
  norm_num at this

/-- Degenerate case: on the abelian plane `ℚ × ℚ` every Lagrangian subalgebra is an ideal, so
every Manin pair there (for instance `maninPair_hyp`) is pointed.

Catalogue: qt-def-pointed-manin-pair-sanity-3. -/
theorem maninPair_plane_isPointed (P : ManinPair ℚ (ℚ × ℚ)) : P.IsPointed :=
  fun x y _ => by rw [lie_prod_eq_zero]; exact P.lagrangian.zero_mem

end Abelian

/-- The cotangent double `T*b = b ⋉ b*`, coordinates `(a, b, c, d) ↦ a e + b f + c e* + d f*`. -/
abbrev TStarB : Type := Fin 4 → ℚ

namespace TStarB

/-- The bracket: `[e, f] = f`, `b` acting on `b*` coadjointly, `b*` abelian. -/
instance : LieRing TStarB where
  bracket v w := (![0, v 0 * w 1 - w 0 * v 1, w 3 * v 1 - v 3 * w 1, v 3 * w 0 - w 3 * v 0] :
    Fin 4 → ℚ)
  add_lie u v w := funext fun i => by fin_cases i <;> simp <;> ring
  lie_add u v w := funext fun i => by fin_cases i <;> simp <;> ring
  lie_self v := funext fun i => by fin_cases i <;> simp
  leibniz_lie u v w := funext fun i => by fin_cases i <;> simp <;> ring

@[simp] theorem lie_apply (v w : TStarB) (i : Fin 4) : ⁅v, w⁆ i =
    (![0, v 0 * w 1 - w 0 * v 1, w 3 * v 1 - v 3 * w 1, v 3 * w 0 - w 3 * v 0] : Fin 4 → ℚ) i :=
  rfl

instance : LieAlgebra ℚ TStarB where
  lie_smul c v w := funext fun i => by fin_cases i <;> simp <;> ring

end TStarB

/-- The pairing form `B(x + ξ, y + η) = ξ(y) + η(x)`. -/
def tB : LinearMap.BilinForm ℚ TStarB :=
  LinearMap.mk₂ ℚ (fun v w => v 0 * w 2 + v 1 * w 3 + v 2 * w 0 + v 3 * w 1)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

@[simp] theorem tB_apply (v w : TStarB) : tB v w = v 0 * w 2 + v 1 * w 3 + v 2 * w 0 + v 3 * w 1 :=
  rfl

/-- The inclusion `b → T*b`. -/
@[simps] def inclB : ℚ × ℚ →ₗ[ℚ] TStarB where
  toFun p := (![p.1, p.2, 0, 0] : Fin 4 → ℚ)
  map_add' p q := funext fun i => by fin_cases i <;> simp
  map_smul' c p := funext fun i => by fin_cases i <;> simp

/-- The inclusion `b* → T*b`. -/
@[simps] def inclD : ℚ × ℚ →ₗ[ℚ] TStarB where
  toFun p := (![0, 0, p.1, p.2] : Fin 4 → ℚ)
  map_add' p q := funext fun i => by fin_cases i <;> simp
  map_smul' c p := funext fun i => by fin_cases i <;> simp

theorem inclB_injective : Function.Injective inclB := fun p q h => by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp at h0 h1
  exact Prod.ext h0 h1

theorem inclD_injective : Function.Injective inclD := fun p q h => by
  have h0 := congrFun h 2
  have h1 := congrFun h 3
  simp at h0 h1
  exact Prod.ext h0 h1

/-- The subalgebra `b ⊆ T*b`. -/
def bSub : LieSubalgebra ℚ TStarB :=
  { LinearMap.range inclB with
    lie_mem' := by
      intro x y hx hy
      obtain ⟨p, rfl⟩ := LinearMap.mem_range.mp hx
      obtain ⟨q, rfl⟩ := LinearMap.mem_range.mp hy
      exact LinearMap.mem_range.mpr ⟨(0, p.1 * q.2 - q.1 * p.2),
        funext fun i => by fin_cases i <;> simp⟩ }

/-- The ideal `b* ⊆ T*b`, as a subalgebra. -/
def dSub : LieSubalgebra ℚ TStarB :=
  { LinearMap.range inclD with
    lie_mem' := by
      intro x y hx hy
      obtain ⟨p, rfl⟩ := LinearMap.mem_range.mp hx
      obtain ⟨q, rfl⟩ := LinearMap.mem_range.mp hy
      exact LinearMap.mem_range.mpr ⟨0, funext fun i => by fin_cases i <;> simp⟩ }

theorem tB_isSymm_and_lieInvariant : tB.IsSymm ∧ tB.lieInvariant TStarB :=
  ⟨⟨fun v w => by simp only [tB_apply]; ring⟩, by intro x y z; simp; ring⟩

theorem tB_nondegenerate : tB.Nondegenerate := by
  refine ⟨?_, ?_⟩ <;> intro v h <;>
  · have h0 := h (inclB (1, 0))
    have h1 := h (inclB (0, 1))
    have h2 := h (inclD (1, 0))
    have h3 := h (inclD (0, 1))
    simp at h0 h1 h2 h3
    exact funext fun i => by fin_cases i <;> simp [h0, h1, h2, h3]

theorem finrank_tStarB : Module.finrank ℚ TStarB = 4 := by simp

/-- Instance: `(T*b, b)` is a Manin pair that is not pointed: `⁅f*, e⁆ = f* ∉ b`.

Catalogue: qt-def-pointed-manin-pair-sanity-1. -/
theorem maninPair_tStarB_not_pointed :
    ∃ P : ManinPair ℚ TStarB, P.lagrangian = bSub ∧ ¬ P.IsPointed := by
  refine ⟨⟨tB, tB_isSymm_and_lieInvariant.1, tB_isSymm_and_lieInvariant.2, tB_nondegenerate, bSub, ⟨fun x hx y hy => ?_, ?_⟩⟩,
    rfl, fun hP => ?_⟩
  · obtain ⟨p, rfl⟩ := LinearMap.mem_range.mp hx
    obtain ⟨q, rfl⟩ := LinearMap.mem_range.mp hy
    simp
  · rw [finrank_lieSubalgebra, finrank_tStarB]
    change 2 * Module.finrank ℚ (LinearMap.range inclB) = 4
    rw [LinearMap.finrank_range_of_inj inclB_injective, Module.finrank_prod, Module.finrank_self]
  · have hm := hP (inclD (0, 1)) (inclB (1, 0)) (LinearMap.mem_range.mpr ⟨(1, 0), rfl⟩)
    obtain ⟨p, hp⟩ := LinearMap.mem_range.mp hm
    have := congrFun hp 3
    simp at this

/-- Instance: `(T*b, b*)` is a pointed Manin pair (`b*` is an ideal).

Catalogue: qt-def-pointed-manin-pair-sanity-2. -/
theorem maninPair_tStarB_pointed :
    ∃ P : ManinPair ℚ TStarB, P.lagrangian = dSub ∧ P.IsPointed := by
  refine ⟨⟨tB, tB_isSymm_and_lieInvariant.1, tB_isSymm_and_lieInvariant.2, tB_nondegenerate, dSub, ⟨fun x hx y hy => ?_, ?_⟩⟩,
    rfl, fun x y hy => ?_⟩
  · obtain ⟨p, rfl⟩ := LinearMap.mem_range.mp hx
    obtain ⟨q, rfl⟩ := LinearMap.mem_range.mp hy
    simp
  · rw [finrank_lieSubalgebra, finrank_tStarB]
    change 2 * Module.finrank ℚ (LinearMap.range inclD) = 4
    rw [LinearMap.finrank_range_of_inj inclD_injective, Module.finrank_prod, Module.finrank_self]
  · obtain ⟨q, rfl⟩ := LinearMap.mem_range.mp hy
    exact LinearMap.mem_range.mpr ⟨(q.2 * x 1, -(q.2 * x 0)),
      funext fun i => by fin_cases i <;> simp⟩

/-- The Lagrangian subalgebra `b ⊆ T*b` of the cotangent double of the two-dimensional
non-abelian Lie algebra `b`. Standard model. -/
theorem isLagrangian_bSub : bSub.IsLagrangian tB := by
  refine ⟨fun x hx y hy => ?_, ?_⟩
  · obtain ⟨p, rfl⟩ := LinearMap.mem_range.mp hx
    obtain ⟨q, rfl⟩ := LinearMap.mem_range.mp hy
    simp
  · rw [finrank_lieSubalgebra, finrank_tStarB]
    change 2 * Module.finrank ℚ (LinearMap.range inclB) = 4
    rw [LinearMap.finrank_range_of_inj inclB_injective, Module.finrank_prod, Module.finrank_self]

/-- The Manin pair `(T*b, b)`: the classical double of the two-dimensional non-abelian Lie
algebra `b` with its pairing form and the Lagrangian subalgebra `b`. Standard model. -/
def maninPair_tStarB : ManinPair ℚ TStarB :=
  ⟨tB, tB_isSymm_and_lieInvariant.1, tB_isSymm_and_lieInvariant.2, tB_nondegenerate, bSub, isLagrangian_bSub⟩

section Models

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- The matrix unit `E_ij` of `gl₂(ℚ)`. -/
abbrev eu (i j : Fin 2) : maninPairGl2 := Matrix.single i j 1

/-- The Casimir tensor of the trace form of `gl₂(ℚ)`, `t = ∑ E_ij ⊗ E_ji`. -/
def casimirTensor : maninPairGl2 ⊗[ℚ] maninPairGl2 :=
  eu 0 0 ⊗ₜ eu 0 0 + eu 0 1 ⊗ₜ eu 1 0 + eu 1 0 ⊗ₜ eu 0 1 + eu 1 1 ⊗ₜ eu 1 1

/-- `gl₂(ℚ)` with the Casimir tensor `∑ E_ij ⊗ E_ji` of its trace form (a non-degenerate
symmetric invariant tensor). Standard model. -/
def casimirLieAlgebra_gl2 : CasimirLieAlgebra ℚ maninPairGl2 where
  tensor := casimirTensor
  symm := by simp [casimirTensor]; abel
  lie_tensor x := by
    apply (Matrix.stdBasis ℚ (Fin 2) (Fin 2)).tensorProduct
      (Matrix.stdBasis ℚ (Fin 2) (Fin 2)) |>.repr.injective
    ext ⟨⟨i, j⟩, ⟨k, l⟩⟩
    simp [casimirTensor, TensorProduct.LieModule.lie_tmul_right, Ring.lie_def, Matrix.stdBasis,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp

/-- The quadratic form `q(ξ) = ∑ ξ(E_ij) ξ(E_ji)` on `gl₂(ℚ)*`, dual to the trace form. -/
def traceDualForm : QuadraticForm ℚ (Module.Dual ℚ maninPairGl2) :=
  sqEval (eu 0 0) + sqEval (eu 1 1) +
    QuadraticMap.linMulLin (Module.Dual.eval ℚ maninPairGl2 (eu 0 1)) (Module.Dual.eval ℚ maninPairGl2 (eu 1 0)) +
    QuadraticMap.linMulLin (Module.Dual.eval ℚ maninPairGl2 (eu 1 0)) (Module.Dual.eval ℚ maninPairGl2 (eu 0 1))

/-- A functional on `gl₂(ℚ)` in the coordinate basis. -/
theorem dual_gl2_eq (ξ : Module.Dual ℚ maninPairGl2) : ∃ a b c d : ℚ,
    ξ = a • ent 0 0 + b • ent 0 1 + c • ent 1 0 + d • ent 1 1 := by
  refine ⟨ξ (eu 0 0), ξ (eu 0 1), ξ (eu 1 0), ξ (eu 1 1), LinearMap.ext fun m => ?_⟩
  have key (i j : Fin 2) (r : ℚ) : ξ (Matrix.single i j r) = r * ξ (eu i j) := by
    rw [← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  conv_lhs => rw [Matrix.matrix_eq_sum_single m]
  simp only [Fin.sum_univ_two, map_add]
  rw [key 0 0 (m 0 0), key 0 1 (m 0 1), key 1 0 (m 1 0), key 1 1 (m 1 1)]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, Matrix.entryLinearMap_apply]
  ring

theorem traceDualForm_polar_lie_self (x : maninPairGl2) (ξ : Module.Dual ℚ maninPairGl2) :
    QuadraticMap.polar traceDualForm ⁅x, ξ⁆ ξ = 0 := by
  obtain ⟨a, b, c, d, rfl⟩ := dual_gl2_eq ξ
  simp [traceDualForm, QuadraticMap.polar, Ring.lie_def, Matrix.mul_apply, Matrix.single_apply]
  ring

/-- `gl₂(ℚ)*` with the form dual to the trace form: the pre-metric Lie coalgebra dual to the
Casimir Lie algebra `casimirLieAlgebra_gl2`. Standard model. -/
def preMetricLieCoalgebra_gl2 : PreMetricLieCoalgebra ℚ maninPairGl2 :=
  ⟨traceDualForm, traceDualForm_polar_lie_self⟩

/-- `gl₂(ℚ)*` with the form dual to the trace form is metric (the trace form of `gl₂` is
non-degenerate). Standard model. -/
def metricLieCoalgebra_gl2 : MetricLieCoalgebra ℚ maninPairGl2 where
  toPreMetricLieCoalgebra := preMetricLieCoalgebra_gl2
  nondegenerate := by
    refine ⟨?_, ?_⟩ <;> intro ξ h <;>
    · obtain ⟨a, b, c, d, rfl⟩ := dual_gl2_eq ξ
      have h1 := h (ent 0 0)
      have h2 := h (ent 0 1)
      have h3 := h (ent 1 0)
      have h4 := h (ent 1 1)
      simp [preMetricLieCoalgebra_gl2, traceDualForm, QuadraticMap.polar] at h1 h2 h3 h4
      norm_num at h1 h2 h3 h4
      obtain rfl : a = 0 := by linarith
      obtain rfl : b = 0 := by linarith
      obtain rfl : c = 0 := by linarith
      obtain rfl : d = 0 := by linarith
      simp

/-- `ℚ · tr ⊆ gl₂(ℚ)*`: its annihilator `sl₂` is an ideal, so it is the Lie subcoalgebra dual to
the quotient `gl₂ → gl₂ / sl₂`. Standard model. -/
def lieSubcoalgebra_trace : LieSubcoalgebra ℚ maninPairGl2 where
  toSubmodule := Submodule.span ℚ {Matrix.traceLinearMap (Fin 2) ℚ ℚ}
  lie_mem_dualCoannihilator x y _ := by
    rw [Submodule.mem_dualCoannihilator]
    intro φ hφ
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hφ
    simp [Ring.lie_def, Matrix.trace_sub, Matrix.trace_mul_comm x y]

end Models


namespace PreMetricLieCoalgebraSanity

open QuadraticMap

section General

variable {K : Type*} [Field K] {g : Type*} [LieRing g] [LieAlgebra K g] [FiniteDimensional K g]

omit [FiniteDimensional K g] in
/-- The action of `g` on `g*` used in the definition is the coadjoint one:
`(x · ξ)(y) = -ξ([x, y])`. -/
theorem lie_dual_apply (x y : g) (ξ : Module.Dual K g) : ⁅x, ξ⁆ y = -ξ ⁅x, y⁆ :=
  rfl

/-- Property: the polar form of a pre-metric Lie coalgebra is invariant under the coadjoint
action, `b(x · ξ, η) + b(ξ, x · η) = 0`. -/
theorem polar_lie_add_polar_lie (P : PreMetricLieCoalgebra K g) (x : g)
    (ξ η : Module.Dual K g) : polar P.form ⁅x, ξ⁆ η + polar P.form ξ ⁅x, η⁆ = 0 := by
  have h := P.polar_lie_self x (ξ + η)
  rw [lie_add, polar_add_left, polar_add_right, polar_add_right, P.polar_lie_self,
    P.polar_lie_self, zero_add, add_zero] at h
  rw [polar_comm P.form ξ]
  exact h

/-- The source's notion, under its standing hypothesis `char K ≠ 2`: a quadratic form on `g*`
is a pre-metric Lie coalgebra structure exactly when its polar form is invariant under the
coadjoint action of `g`. -/
theorem exists_form_eq_iff_polar_invariant (h2 : (2 : K) ≠ 0)
    (q : QuadraticForm K (Module.Dual K g)) :
    (∃ P : PreMetricLieCoalgebra K g, P.form = q) ↔
      ∀ (x : g) (ξ η : Module.Dual K g), polar q ⁅x, ξ⁆ η + polar q ξ ⁅x, η⁆ = 0 := by
  constructor
  · rintro ⟨P, rfl⟩ x ξ η
    exact polar_lie_add_polar_lie P x ξ η
  · intro h
    refine ⟨⟨q, fun x ξ => ?_⟩, rfl⟩
    have h1 := h x ξ ξ
    rw [polar_comm q ξ, ← two_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left h2

/-- On the dual of an abelian Lie algebra the coadjoint action is trivial, so every quadratic
form is a pre-metric Lie coalgebra structure. -/
theorem exists_form_eq_of_isLieAbelian [IsLieAbelian g] (q : QuadraticForm K (Module.Dual K g)) :
    ∃ P : PreMetricLieCoalgebra K g, P.form = q := by
  refine ⟨⟨q, fun x ξ => ?_⟩, rfl⟩
  have h : ⁅x, ξ⁆ = 0 := LinearMap.ext fun y => by
    rw [lie_dual_apply, trivial_lie_zero, map_zero, neg_zero, LinearMap.zero_apply]
  rw [h, polar_zero_left]

end General

section Gl2

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- Example: the form dual to the trace form of `gl₂(ℚ)` is a pre-metric Lie coalgebra structure
on `gl₂(ℚ)*`, and the coadjoint action does not land in its radical:
`b(E₁₂ · ξ, η) = -2` for the coordinates `ξ = x₁₁` and `η = x₁₂`. -/
theorem exists_form_eq_traceDualForm :
    (∃ P : PreMetricLieCoalgebra ℚ maninPairGl2, P.form = traceDualForm) ∧
      polar traceDualForm ⁅eu 0 1, ent 0 0⁆ (ent 0 1) = -2 := by
  refine ⟨⟨preMetricLieCoalgebra_gl2, rfl⟩, ?_⟩
  simp [traceDualForm, QuadraticMap.polar, Ring.lie_def]
  norm_num

end Gl2

end PreMetricLieCoalgebraSanity

namespace MetricLieCoalgebraSanity

open QuadraticMap

section General

variable {K : Type*} [Field K] {g : Type*} [LieRing g] [LieAlgebra K g] [FiniteDimensional K g]

/-- Property: the polar form of a metric Lie coalgebra is invariant under the coadjoint action,
`b(x · ξ, η) + b(ξ, x · η) = 0`. -/
theorem polar_lie_add_polar_lie (M : MetricLieCoalgebra K g) (x : g) (ξ η : Module.Dual K g) :
    polar M.form ⁅x, ξ⁆ η + polar M.form ξ ⁅x, η⁆ = 0 :=
  PreMetricLieCoalgebraSanity.polar_lie_add_polar_lie M.toPreMetricLieCoalgebra x ξ η

/-- The source's notion, under its standing hypothesis `char K ≠ 2`: a quadratic form on `g*`
is a metric Lie coalgebra structure exactly when its polar form is non-degenerate and invariant
under the coadjoint action of `g`. -/
theorem exists_form_eq_iff (h2 : (2 : K) ≠ 0) (q : QuadraticForm K (Module.Dual K g)) :
    (∃ M : MetricLieCoalgebra K g, M.form = q) ↔
      (∀ ξ : Module.Dual K g, (∀ η, polar q ξ η = 0) → ξ = 0) ∧
        ∀ (x : g) (ξ η : Module.Dual K g), polar q ⁅x, ξ⁆ η + polar q ξ ⁅x, η⁆ = 0 := by
  constructor
  · rintro ⟨M, rfl⟩
    exact ⟨fun ξ h => M.nondegenerate.1 ξ h, polar_lie_add_polar_lie M⟩
  · rintro ⟨hnd, hinv⟩
    obtain ⟨P, rfl⟩ :=
      (PreMetricLieCoalgebraSanity.exists_form_eq_iff_polar_invariant h2 q).2 hinv
    exact ⟨⟨P, ⟨fun ξ h => hnd ξ h, fun η h => hnd η fun ξ => by
      rw [polar_comm]; exact h ξ⟩⟩, rfl⟩

/-- On the dual of an abelian Lie algebra the metric Lie coalgebra structures are the quadratic
forms with non-degenerate polar form. -/
theorem exists_form_eq_iff_of_isLieAbelian [IsLieAbelian g]
    (q : QuadraticForm K (Module.Dual K g)) :
    (∃ M : MetricLieCoalgebra K g, M.form = q) ↔ (polarBilin q).Nondegenerate := by
  constructor
  · rintro ⟨M, rfl⟩
    exact M.nondegenerate
  · intro h
    obtain ⟨P, rfl⟩ := PreMetricLieCoalgebraSanity.exists_form_eq_of_isLieAbelian q
    exact ⟨⟨P, h⟩, rfl⟩

/-- Property: a metric Lie coalgebra structure on `g*` makes `g` a metric Lie algebra. The
polar form `b` identifies `g*` with its dual `g`; the inverse identification `x ↦ B(x, ·)`,
characterised by `b(B(x, ·), η) = η(x)`, is a non-degenerate invariant symmetric bilinear form
`B` on `g`. -/
theorem exists_isSymm_lieInvariant (M : MetricLieCoalgebra K g) :
    ∃ B : LinearMap.BilinForm K g, (B.IsSymm ∧ B.lieInvariant g) ∧ B.Nondegenerate ∧
      ∀ (x : g) (η : Module.Dual K g), polar M.form (B x) η = η x := by
  let b : LinearMap.BilinForm K (Module.Dual K g) := polarBilin M.form
  have hnd : b.Nondegenerate := M.nondegenerate
  let ψ : g ≃ₗ[K] Module.Dual K g := (Module.evalEquiv K g).trans (b.toDual hnd).symm
  have hψ : ∀ (x : g) (η : Module.Dual K g), b (ψ x) η = η x := fun x η => by
    show b ((b.toDual hnd).symm (Module.evalEquiv K g x)) η = η x
    rw [LinearMap.BilinForm.apply_toDual_symm_apply]
    rfl
  have hbsymm : ∀ ξ η : Module.Dual K g, b ξ η = b η ξ := fun ξ η => polar_comm _ _ _
  have hbinv : ∀ (x : g) (ξ η : Module.Dual K g), b ⁅x, ξ⁆ η = -b ξ ⁅x, η⁆ := fun x ξ η =>
    eq_neg_of_add_eq_zero_left (polar_lie_add_polar_lie M x ξ η)
  have hsep : ∀ ξ ξ' : Module.Dual K g, (∀ η, b ξ η = b ξ' η) → ξ = ξ' := fun ξ ξ' h =>
    sub_eq_zero.1 (hnd.1 _ fun η => by rw [map_sub, LinearMap.sub_apply, h η, sub_self])
  have hequiv : ∀ x y : g, ψ ⁅x, y⁆ = ⁅x, ψ y⁆ := fun x y => hsep _ _ fun η => by
    rw [hψ, hbinv, hψ]
    show η ⁅x, y⁆ = -(-η ⁅x, y⁆)
    rw [neg_neg]
  have hBsymm : ∀ x y : g, ψ x y = ψ y x := fun x y => by
    rw [← hψ y (ψ x), ← hψ x (ψ y), hbsymm]
  refine ⟨ψ.toLinearMap, ⟨⟨fun x y => hBsymm x y⟩, fun x y z => ?_⟩, ⟨fun x h => ?_, fun y h => ?_⟩,
    fun x η => hψ x η⟩
  · show ψ ⁅x, y⁆ z = -ψ y ⁅x, z⁆
    rw [hequiv]
    rfl
  · exact ψ.map_eq_zero_iff.1 (LinearMap.ext h)
  · exact ψ.map_eq_zero_iff.1 (LinearMap.ext fun x => (hBsymm y x).trans (h x))

/-- Characterisation, under the source's standing hypothesis `char K ≠ 2`: every non-degenerate
invariant symmetric bilinear form `B` on `g` comes from a metric Lie coalgebra structure on `g*`
as in `exists_isSymm_lieInvariant`; its quadratic form is `q(ξ) = B(x, x) / 2` at
`ξ = B(x, ·)`. -/
theorem exists_polar_apply_eq (h2 : (2 : K) ≠ 0) (B : LinearMap.BilinForm K g)
    (hB : B.IsSymm ∧ B.lieInvariant g) (hnd : B.Nondegenerate) :
    ∃ M : MetricLieCoalgebra K g,
      (∀ (x : g) (η : Module.Dual K g), polar M.form (B x) η = η x) ∧
        ∀ x : g, M.form (B x) = B x x / 2 := by
  let φ : g ≃ₗ[K] Module.Dual K g := B.toDual hnd
  have hφ : ∀ (ξ : Module.Dual K g) (y : g), B (φ.symm ξ) y = ξ y := fun ξ y =>
    LinearMap.BilinForm.apply_toDual_symm_apply ξ y
  have hφB : ∀ x : g, φ.symm (B x) = x := fun x => φ.symm_apply_apply x
  have hsymm : ∀ ξ η : Module.Dual K g, η (φ.symm ξ) = ξ (φ.symm η) := fun ξ η => by
    rw [← hφ η (φ.symm ξ), ← hφ ξ (φ.symm η), hB.1.eq]
  let B' : LinearMap.BilinForm K (Module.Dual K g) :=
    LinearMap.mk₂ K (fun ξ η => (2 : K)⁻¹ * η (φ.symm ξ))
      (fun ξ ξ' η => by simp only [map_add, mul_add])
      (fun c ξ η => by simp only [map_smul, smul_eq_mul]; ring)
      (fun ξ η η' => by simp only [LinearMap.add_apply, mul_add])
      (fun c ξ η => by simp only [LinearMap.smul_apply, smul_eq_mul]; ring)
  have hpolar : ∀ ξ η : Module.Dual K g, polar B'.toQuadraticMap ξ η = η (φ.symm ξ) :=
    fun ξ η => by
      rw [LinearMap.BilinMap.polar_toQuadraticMap]
      show (2 : K)⁻¹ * η (φ.symm ξ) + (2 : K)⁻¹ * ξ (φ.symm η) = η (φ.symm ξ)
      rw [← hsymm ξ η, ← two_mul, mul_inv_cancel_left₀ h2]
  have hlie : ∀ (x : g) (ξ : Module.Dual K g), φ.symm ⁅x, ξ⁆ = ⁅x, φ.symm ξ⁆ := fun x ξ => by
    apply φ.injective
    rw [φ.apply_symm_apply]
    refine LinearMap.ext fun y => ?_
    show -ξ ⁅x, y⁆ = B ⁅x, φ.symm ξ⁆ y
    rw [hB.2 x (φ.symm ξ) y, hφ]
  have hsep : ∀ ξ : Module.Dual K g, (∀ η, polar B'.toQuadraticMap ξ η = 0) → ξ = 0 :=
    fun ξ h => by
      have h0 : φ.symm ξ = 0 :=
        (Module.forall_dual_apply_eq_zero_iff K _).1 fun η => (hpolar ξ η).symm.trans (h η)
      exact φ.symm.map_eq_zero_iff.1 h0
  refine ⟨⟨⟨B'.toQuadraticMap, fun x ξ => ?_⟩, ⟨fun ξ h => hsep ξ h, fun η h => hsep η fun ξ => by
    rw [polar_comm]; exact h ξ⟩⟩, fun x η => by rw [hpolar, hφB], fun x => ?_⟩
  · rw [hpolar, hlie]
    have h1 : ξ ⁅x, φ.symm ξ⁆ = -ξ ⁅x, φ.symm ξ⁆ := by
      conv_lhs => rw [← hφ ξ ⁅x, φ.symm ξ⁆, hB.1.eq, hB.2 x (φ.symm ξ) (φ.symm ξ),
        hφ]
    have h3 : (2 : K) * ξ ⁅x, φ.symm ξ⁆ = 0 := by linear_combination h1
    exact (mul_eq_zero.1 h3).resolve_left h2
  · show (2 : K)⁻¹ * B x (φ.symm (B x)) = B x x / 2
    rw [hφB]
    ring

end General

section CharTwo

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- Outside the source's setting: in characteristic `2` the polar form of every quadratic form
on a line vanishes, so the dual of the line over `𝔽₂` carries no metric Lie coalgebra
structure, although the quadratic form `ξ ↦ ξ(1)²` on it vanishes only at `0`. -/
theorem isEmpty_metricLieCoalgebra_zmod_two : IsEmpty (MetricLieCoalgebra (ZMod 2) (ZMod 2)) := by
  refine ⟨fun M => ?_⟩
  have h := M.nondegenerate.1 LinearMap.id fun η => by
    have hη : η = η 1 • LinearMap.id := LinearMap.ext_ring (by simp)
    rw [hη, map_smul, polarBilin_apply_apply, polar_self]
    have h2 : 2 • M.form LinearMap.id = 0 := by
      generalize M.form LinearMap.id = c
      revert c
      decide
    rw [h2, smul_zero]
  exact one_ne_zero (LinearMap.congr_fun h (1 : ZMod 2))

end CharTwo

section Gl2

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- The quadratic form `q(ξ) = ∑ ξ(E_ij)²` on `gl₂(ℚ)*`. -/
def sumSqForm : QuadraticForm ℚ (Module.Dual ℚ maninPairGl2) :=
  sqEval (eu 0 0) + sqEval (eu 0 1) + sqEval (eu 1 0) + sqEval (eu 1 1)

/-- Non-example: the sum of the squares of the coordinates on `gl₂(ℚ)*` has a non-degenerate
polar form, but it is not invariant under the coadjoint action (`b(E₁₂ · ξ, ξ) = 2` at
`ξ = x₁₁ + x₁₂`), so it is not a metric Lie coalgebra structure. -/
theorem not_exists_form_eq_sumSqForm :
    (polarBilin sumSqForm).Nondegenerate ∧
      ¬ ∃ M : MetricLieCoalgebra ℚ maninPairGl2, M.form = sumSqForm := by
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_⟩ <;> intro ξ h <;>
    · obtain ⟨a, b, c, d, rfl⟩ := dual_gl2_eq ξ
      have h1 := h (ent 0 0)
      have h2 := h (ent 0 1)
      have h3 := h (ent 1 0)
      have h4 := h (ent 1 1)
      simp [sumSqForm, QuadraticMap.polar] at h1 h2 h3 h4
      norm_num at h1 h2 h3 h4
      obtain rfl : a = 0 := by linarith
      obtain rfl : b = 0 := by linarith
      obtain rfl : c = 0 := by linarith
      obtain rfl : d = 0 := by linarith
      simp
  · rintro ⟨M, hM⟩
    have h := M.polar_lie_self (eu 0 1) (ent 0 0 + ent 0 1)
    rw [hM] at h
    simp [sumSqForm, QuadraticMap.polar, Ring.lie_def] at h
    norm_num at h

/-- Value: the metric Lie algebra structure on `gl₂(ℚ)` that corresponds, as in
`exists_isSymm_lieInvariant`, to the metric Lie coalgebra `metricLieCoalgebra_gl2` is half
the trace form, `B(x, y) = tr(x y) / 2`. -/
theorem polar_form_gl2_half_trace (x : maninPairGl2) (η : Module.Dual ℚ maninPairGl2) :
    polar metricLieCoalgebra_gl2.form
      ((2 : ℚ)⁻¹ • (Matrix.traceLinearMap (Fin 2) ℚ ℚ ∘ₗ LinearMap.mulLeft ℚ x)) η = η x := by
  obtain ⟨a, b, c, d, rfl⟩ := dual_gl2_eq η
  simp [metricLieCoalgebra_gl2, preMetricLieCoalgebra_gl2, traceDualForm, QuadraticMap.polar,
    Matrix.trace_fin_two, Matrix.mul_apply, Matrix.single_apply]
  ring

end Gl2

end MetricLieCoalgebraSanity

namespace CasimirLieAlgebraSanity

/-- Agreement with `LieAlgebra.IsSymmInvariantTensor` of `Canon.Lie.InvariantTensor`: the tensors
of the Casimir Lie algebra structures on a finite-dimensional Lie algebra `g` over a field are
exactly the symmetric invariant tensors of `g`. -/
theorem isSymmInvariantTensor_iff_exists_tensor_eq {K : Type*} [Field K] {g : Type*} [LieRing g]
    [LieAlgebra K g] [FiniteDimensional K g] (t : g ⊗[K] g) :
    LieAlgebra.IsSymmInvariantTensor K t ↔ ∃ C : CasimirLieAlgebra K g, C.tensor = t :=
  ⟨fun h => ⟨⟨t, h.1, h.2⟩, rfl⟩, fun ⟨C, hC⟩ => hC ▸ ⟨C.symm, C.lie_tensor⟩⟩

/-- Agreement, as a bijection: a Casimir Lie algebra structure on `g` is the same thing as a
symmetric invariant tensor of `g` (`LieAlgebra.IsSymmInvariantTensor`), through `tensor`. -/
def equivSubtypeIsSymmInvariantTensor (K : Type*) [Field K] (g : Type*) [LieRing g]
    [LieAlgebra K g] [FiniteDimensional K g] :
    CasimirLieAlgebra K g ≃ {t : g ⊗[K] g // LieAlgebra.IsSymmInvariantTensor K t} where
  toFun C := ⟨C.tensor, C.symm, C.lie_tensor⟩
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The bijection with symmetric invariant tensors does not change the tensor. -/
theorem equivSubtypeIsSymmInvariantTensor_apply_coe {K : Type*} [Field K] {g : Type*} [LieRing g]
    [LieAlgebra K g] [FiniteDimensional K g] (C : CasimirLieAlgebra K g) :
    (equivSubtypeIsSymmInvariantTensor K g C : g ⊗[K] g) = C.tensor :=
  rfl

section Form

variable {K : Type*} [Field K] {g : Type*} [LieRing g] [LieAlgebra K g]

/-- The coadjoint action on the two arguments of `(ξ ⊗ η)(t)` is minus the action on `t`. -/
theorem dualDistrib_lie_add (x : g) (ξ η : Module.Dual K g) (t : g ⊗[K] g) :
    TensorProduct.dualDistrib K g g (⁅x, ξ⁆ ⊗ₜ η) t +
        TensorProduct.dualDistrib K g g (ξ ⊗ₜ ⁅x, η⁆) t =
      -TensorProduct.dualDistrib K g g (ξ ⊗ₜ η) ⁅x, t⁆ := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [TensorProduct.LieModule.lie_tmul_right, map_add, TensorProduct.dualDistrib_apply,
      TensorProduct.dualDistrib_apply, TensorProduct.dualDistrib_apply,
      TensorProduct.dualDistrib_apply, PreMetricLieCoalgebraSanity.lie_dual_apply,
      PreMetricLieCoalgebraSanity.lie_dual_apply]
    ring
  | add s t hs ht =>
    rw [map_add, map_add, lie_add, map_add, neg_add, ← hs, ← ht]
    abel

/-- The bilinear form `(ξ, η) ↦ (ξ ⊗ η)(t)` on `g*` of a tensor `t ∈ g ⊗ g`. -/
def tensorForm (t : g ⊗[K] g) : LinearMap.BilinForm K (Module.Dual K g) :=
  LinearMap.mk₂ K (fun ξ η => TensorProduct.dualDistrib K g g (ξ ⊗ₜ η) t)
    (fun ξ ξ' η => by rw [TensorProduct.add_tmul, map_add, LinearMap.add_apply])
    (fun c ξ η => by rw [← TensorProduct.smul_tmul', map_smul, LinearMap.smul_apply])
    (fun ξ η η' => by rw [TensorProduct.tmul_add, map_add, LinearMap.add_apply])
    (fun c ξ η => by rw [TensorProduct.tmul_smul, map_smul, LinearMap.smul_apply])

variable [FiniteDimensional K g]

/-- The source's remark after the definition: the tensor `t` of a Casimir Lie algebra, viewed
as the quadratic form `ξ ↦ (ξ ⊗ ξ)(t)` on `g*`, is invariant under the coadjoint action, so
that `(g*, t)` is a pre-metric Lie coalgebra. -/
theorem exists_preMetricLieCoalgebra_form_apply (C : CasimirLieAlgebra K g) :
    ∃ P : PreMetricLieCoalgebra K g, ∀ ξ : Module.Dual K g,
      P.form ξ = TensorProduct.dualDistrib K g g (ξ ⊗ₜ ξ) C.tensor := by
  refine ⟨⟨(tensorForm C.tensor).toQuadraticMap, fun x ξ => ?_⟩, fun ξ => rfl⟩
  rw [LinearMap.BilinMap.polar_toQuadraticMap]
  change TensorProduct.dualDistrib K g g (⁅x, ξ⁆ ⊗ₜ ξ) C.tensor +
    TensorProduct.dualDistrib K g g (ξ ⊗ₜ ⁅x, ξ⁆) C.tensor = 0
  rw [dualDistrib_lie_add, C.lie_tensor, map_zero, neg_zero]

end Form

section Gl2

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- Example of the source's kind: `gl₂(ℚ)` with the Casimir tensor `∑ E_ij ⊗ E_ji` of its trace
form is a Casimir Lie algebra. -/
theorem exists_tensor_eq_casimirTensor :
    ∃ C : CasimirLieAlgebra ℚ maninPairGl2, C.tensor = casimirTensor :=
  ⟨casimirLieAlgebra_gl2, rfl⟩

/-- Value: the quadratic form on `gl₂(ℚ)*` of the Casimir tensor `∑ E_ij ⊗ E_ji` is the form
`ξ ↦ ∑ ξ(E_ij) ξ(E_ji)` dual to the trace form, the pre-metric Lie coalgebra structure of
`PreMetricLieCoalgebraSanity.exists_form_eq_traceDualForm`. -/
theorem dualDistrib_casimirTensor (ξ : Module.Dual ℚ maninPairGl2) :
    TensorProduct.dualDistrib ℚ maninPairGl2 maninPairGl2 (ξ ⊗ₜ ξ) casimirTensor =
      traceDualForm ξ := by
  simp [casimirTensor, traceDualForm, TensorProduct.dualDistrib_apply]
  ring

end Gl2

end CasimirLieAlgebraSanity

end
