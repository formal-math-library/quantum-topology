import Canon.AlgebraicGeometry.Shimura.BoundedSymmetricDomain
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.NumberTheory.Real.Irrational

open Matrix Set
open scoped Manifold Pointwise ComplexOrder

namespace Matrix.BoundedSymmetricDomainSanity

lemma eq_diagonal_fin_one {R : Type*} [Zero R] (M : Matrix (Fin 1) (Fin 1) R) :
    M = diagonal fun _ ↦ M 0 0 := by
  ext i j; fin_cases i; fin_cases j; rfl

lemma posDef_of_isEmpty {n R : Type*} [Fintype n] [IsEmpty n] [Ring R] [PartialOrder R]
    [StarRing R] (M : Matrix n n R) : M.PosDef :=
  ⟨by ext i; exact isEmptyElim i, fun x hx ↦ (hx (Finsupp.ext fun i ↦ isEmptyElim i)).elim⟩

lemma isSymm_fin_one {R : Type*} (M : Matrix (Fin 1) (Fin 1) R) : M.IsSymm := by
  ext i j; fin_cases i; fin_cases j; rfl

/-- `𝔥_1` is the upper half plane: a `1 × 1` matrix `(z)` lies in `𝔥_1` iff `Im z > 0`.
Catalogue: nt-def-siegel-upper-half-space. -/
theorem mem_siegelUpperHalfSpace_fin_one (Z : Matrix (Fin 1) (Fin 1) ℂ) :
    Z ∈ siegelUpperHalfSpace (Fin 1) ↔ 0 < (Z 0 0).im := by
  show Z.IsSymm ∧ _ ↔ _
  rw [eq_diagonal_fin_one (Z.map Complex.im), posDef_diagonal_iff]
  simp [isSymm_fin_one Z]

/-- The basepoint `iI_n` lies in `𝔥_n` for every `n`.
Catalogue: nt-def-siegel-upper-half-space. -/
theorem I_smul_one_mem_siegelUpperHalfSpace (n : Type*) [Fintype n] [DecidableEq n] :
    Complex.I • (1 : Matrix n n ℂ) ∈ siegelUpperHalfSpace n := by
  refine ⟨by simp [IsSymm], ?_⟩
  have : (Complex.I • (1 : Matrix n n ℂ)).map Complex.im = 1 := by
    ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
  rw [this]; exact PosDef.one

/-- A non-symmetric matrix with positive definite imaginary part, `(i 1; 0 i)`, is not in `𝔥_2`.
Catalogue: nt-def-siegel-upper-half-space. -/
theorem not_mem_siegelUpperHalfSpace_of_not_symm :
    !![Complex.I, 1; 0, Complex.I] ∉ siegelUpperHalfSpace (Fin 2) := by
  rintro ⟨hs, -⟩
  have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hs
  simp at this

/-- `𝔥_0` is a point: every `0 × 0` matrix lies in it.
Catalogue: nt-def-siegel-upper-half-space. -/
theorem siegelUpperHalfSpace_fin_zero : siegelUpperHalfSpace (Fin 0) = univ :=
  eq_univ_of_forall fun Z ↦ ⟨by ext i; exact i.elim0, posDef_of_isEmpty _⟩

/-- For `n = 1`, `g·z = (az + b)/(cz + d)` for `g = (a b; c d)`: the classical action on `𝔥`.
Catalogue: nt-def-siegel-upper-half-space. -/
theorem siegelSMul_fin_one (g : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) (z : ℂ) :
    siegelSMul g !![z] 0 0 = (g (.inl 0) (.inl 0) * z + g (.inl 0) (.inr 0)) /
      (g (.inr 0) (.inl 0) * z + g (.inr 0) (.inr 0)) := by
  simp [siegelSMul, Matrix.mul_apply, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂,
    div_eq_mul_inv, Ring.inverse_eq_inv']

/-- For `n = 1`, the Cayley transform sends `2i` to `(2i - i)/(2i + i) = 1/3`.
Catalogue: nt-con-cayley-transform. -/
theorem cayleyTransform_two_I : cayleyTransform !![2 * Complex.I] 0 0 = 1 / 3 := by
  simp only [cayleyTransform, Matrix.inv_def, Matrix.det_fin_one, Matrix.adjugate_fin_one,
    Ring.inverse_eq_inv', Matrix.mul_apply, Fin.sum_univ_one]
  simp
  field_simp
  ring_nf

/-- The Cayley transform sends the basepoint `iI_n` of `𝔥_n` to the origin of `D_n`.
Catalogue: nt-con-cayley-transform. -/
theorem cayleyTransform_I_smul_one (n : Type*) [Fintype n] [DecidableEq n] :
    cayleyTransform (Complex.I • (1 : Matrix n n ℂ)) = 0 := by
  simp [cayleyTransform]

/-- `D_1` is the open unit disc: `(w) ∈ D_1` iff `|w| < 1`.
Catalogue: nt-def-bounded-domain-d-n-and-its-closure. -/
theorem mem_siegelDisc_fin_one (W : Matrix (Fin 1) (Fin 1) ℂ) :
    W ∈ siegelDisc (Fin 1) ↔ ‖W 0 0‖ < 1 := by
  show W.IsSymm ∧ _ ↔ _
  rw [eq_diagonal_fin_one (1 - W * W.map (starRingEnd ℂ)), posDef_diagonal_iff]
  simp only [isSymm_fin_one W, true_and, forall_const, Matrix.sub_apply, Matrix.mul_apply,
    Fin.sum_univ_one, Matrix.map_apply, Complex.mul_conj, Matrix.one_apply_eq]
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.zero_lt_real, ← Complex.sq_norm]
  constructor <;> intro h <;> nlinarith [norm_nonneg (W 0 0)]

/-- `D̄_1` is the closed unit disc: `(w) ∈ D̄_1` iff `|w| ≤ 1`.
Catalogue: nt-def-bounded-domain-d-n-and-its-closure. -/
theorem mem_closedSiegelDisc_fin_one (W : Matrix (Fin 1) (Fin 1) ℂ) :
    W ∈ closedSiegelDisc (Fin 1) ↔ ‖W 0 0‖ ≤ 1 := by
  show W.IsSymm ∧ _ ↔ _
  rw [eq_diagonal_fin_one (1 - W * W.map (starRingEnd ℂ)), posSemidef_diagonal_iff]
  simp only [isSymm_fin_one W, true_and, forall_const, Matrix.sub_apply, Matrix.mul_apply,
    Fin.sum_univ_one, Matrix.map_apply, Complex.mul_conj, Matrix.one_apply_eq]
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.zero_le_real, ← Complex.sq_norm]
  constructor <;> intro h <;> nlinarith [norm_nonneg (W 0 0)]

/-- `I_1` is a boundary point of `D_1`: it lies in `D̄_1` but not in `D_1`.
Catalogue: nt-def-bounded-domain-d-n-and-its-closure. -/
theorem one_mem_closedSiegelDisc_not_mem_siegelDisc :
    (1 : Matrix (Fin 1) (Fin 1) ℂ) ∈ closedSiegelDisc (Fin 1) \ siegelDisc (Fin 1) := by
  rw [mem_sdiff, mem_siegelDisc_fin_one, mem_closedSiegelDisc_fin_one]
  simp

/-- `D_0` is a point.
Catalogue: nt-def-bounded-domain-d-n-and-its-closure. -/
theorem siegelDisc_fin_zero : siegelDisc (Fin 0) = univ :=
  eq_univ_of_forall fun W ↦ ⟨by ext i; exact i.elim0, posDef_of_isEmpty _⟩

/-- `D_{1,0} = {I_1}`: the standard boundary component of the disc (`r = 0`, `n = 1`) is the point
`1`.
Catalogue: nt-def-standard-boundary-components-d-n-r-of-d-n. -/
theorem standardBoundaryComponent_empty_unit :
    standardBoundaryComponent Empty Unit = {1} := by
  ext W
  simp only [standardBoundaryComponent, mem_image, mem_singleton_iff]
  have h1 : ∀ w : Matrix Empty Empty ℂ, w = 1 := fun w ↦ by ext i; exact i.elim
  constructor
  · rintro ⟨w, -, rfl⟩; rw [h1 w, fromBlocks_one]
  · rintro rfl; exact ⟨1, ⟨by ext i; exact i.elim, posDef_of_isEmpty _⟩, fromBlocks_one⟩

/-- For `r < n` the standard boundary component `D_{n,r}` is disjoint from `D_n`.
Catalogue: nt-def-standard-boundary-components-d-n-r-of-d-n. -/
theorem disjoint_standardBoundaryComponent_siegelDisc (ι κ : Type*) [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Nonempty κ] :
    Disjoint (standardBoundaryComponent ι κ) (siegelDisc (ι ⊕ κ)) := by
  rw [disjoint_left]
  rintro _ ⟨w, -, rfl⟩ ⟨-, hpd⟩
  obtain ⟨k⟩ := ‹Nonempty κ›
  have := hpd.diag_pos (i := Sum.inr k)
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] at this

/-- `{1}` is a boundary component of the unit disc in `ℂ` (supporting line `Re z = 1`).
Catalogue: nt-def-boundary-component-of-a-bounded-symmetric-domain. -/
theorem isBoundaryComponent_ball_singleton_one :
    IsBoundaryComponent (Metric.ball (0 : ℂ) 1) {1} := by
  have hH : Complex.reLm ⁻¹' {1} ∩ closure (Metric.ball (0 : ℂ) 1) = {1} := by
    rw [closure_ball _ one_ne_zero]
    ext z
    simp only [mem_inter_iff, mem_preimage, Complex.reLm_coe, mem_singleton_iff,
      Metric.mem_closedBall, dist_zero_right]
    constructor
    · rintro ⟨hre, hn⟩
      have h2 := Complex.sq_norm z
      rw [Complex.normSq_apply, hre] at h2
      have him : z.im * z.im = 0 :=
        le_antisymm (by nlinarith [norm_nonneg z]) (mul_self_nonneg _)
      exact Complex.ext (by simp [hre]) (by simpa using mul_self_eq_zero.mp him)
    · rintro rfl; simp
  refine ⟨Complex.reLm, 1, fun h ↦ ?_, ?_, ?_, ?_⟩
  · simpa using LinearMap.congr_fun h 1
  · rw [disjoint_left]
    intro z hz hb
    simp only [mem_preimage, Complex.reLm_coe, mem_singleton_iff] at hz
    have := Complex.re_le_norm z
    simp only [Metric.mem_ball, dist_zero_right] at hb
    linarith
  · rw [hH]; exact singleton_nonempty 1
  · rw [hH, intrinsicInterior_singleton]

/-- No boundary component of the unit disc contains the centre `0` (a boundary component lies
in the boundary).
Catalogue: nt-def-boundary-component-of-a-bounded-symmetric-domain. -/
theorem zero_not_mem_of_isBoundaryComponent_ball (F : Set ℂ)
    (hF : IsBoundaryComponent (Metric.ball (0 : ℂ) 1) F) : (0 : ℂ) ∉ F := by
  obtain ⟨ℓ, c, -, hdisj, -, rfl⟩ := hF
  intro h0
  exact disjoint_left.mp hdisj (intrinsicInterior_subset h0).1 (Metric.mem_ball_self one_pos)

/-- The shear `(1 √2; 0 1) ∈ GL_2(ℝ)`. -/
noncomputable def sqrtTwoShear : GL (Fin 2) ℝ :=
  ⟨!![1, √2; 0, 1], !![1, -√2; 0, 1], by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩

lemma exists_int_of_mem_closure_sqrtTwoShear {g : GL (Fin 2) ℝ}
    (hg : g ∈ Subgroup.closure {sqrtTwoShear}) :
    ∃ k : ℤ, (g : Matrix (Fin 2) (Fin 2) ℝ) = !![1, k * √2; 0, 1] := by
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact ⟨1, by rw [mem_singleton_iff.mp hx]; simp [sqrtTwoShear]⟩
  | one => exact ⟨0, by simp [Matrix.one_fin_two]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨a + b, ?_⟩
    rw [Units.val_mul, ha, hb]
    ext i j; fin_cases i <;> fin_cases j <;> simp; ring
  | inv x _ hx =>
    obtain ⟨a, ha⟩ := hx
    refine ⟨-a, ?_⟩
    rw [Matrix.coe_units_inv, ha]
    refine Matrix.inv_eq_left_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The trivial subgroup of `GL_2(ℝ)` is rationally defined.
Catalogue: nt-def-rational-boundary-component-2. -/
theorem hasDenseRationalPoints_bot : HasDenseRationalPoints (⊥ : Subgroup (GL (Fin 2) ℝ)) := by
  intro f hf h hh
  rw [Subgroup.mem_bot] at hh
  subst hh
  refine hf 1 (Subgroup.one_mem _) fun i j ↦ ⟨if i = j then 1 else 0, ?_⟩
  by_cases hij : i = j <;> simp [hij]

/-- The subgroup generated by `(1 √2; 0 1)` is not rationally defined: its only rational point is
`1`, on which the entry `x₁₂` vanishes, while it does not vanish on the generator.
Catalogue: nt-def-rational-boundary-component-2. -/
theorem not_hasDenseRationalPoints_closure_sqrtTwoShear :
    ¬ HasDenseRationalPoints (Subgroup.closure {sqrtTwoShear}) := by
  intro h
  have key := h (MvPolynomial.X (0, 1)) ?_ sqrtTwoShear (Subgroup.subset_closure rfl)
  · simp [sqrtTwoShear] at key
  · intro g hg hrat
    obtain ⟨k, hk⟩ := exists_int_of_mem_closure_sqrtTwoShear hg
    obtain ⟨q, hq⟩ := hrat 0 1
    rw [hk] at hq
    rw [MvPolynomial.eval_X, hk]
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
      cons_val_fin_one] at hq ⊢
    by_cases hk : k = 0
    · simp [hk]
    · exact ((irrational_sqrt_two.intCast_mul hk) ⟨q, hq⟩).elim

/-- The matrix `(1 t; 0 1)` in `GL_2(ℝ)`. -/
noncomputable def unipotentMatrix (t : ℝ) : GL (Fin 2) ℝ :=
  ⟨!![1, t; 0, 1], !![1, -t; 0, 1], by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩

/-- The upper unipotent subgroup `{(1 t; 0 1) : t ∈ ℝ}` of `GL_2(ℝ)`. -/
noncomputable def upperUnipotentSubgroup : Subgroup (GL (Fin 2) ℝ) where
  carrier := {g | ∃ t : ℝ, (g : Matrix (Fin 2) (Fin 2) ℝ) = !![1, t; 0, 1]}
  mul_mem' {g h} := by
    rintro ⟨s, hs⟩ ⟨t, ht⟩
    refine ⟨s + t, ?_⟩
    rw [Units.val_mul, hs, ht]
    ext i j; fin_cases i <;> fin_cases j <;> simp [add_comm]
  one_mem' := ⟨0, by simp [Matrix.one_fin_two]⟩
  inv_mem' {g} := by
    rintro ⟨t, ht⟩
    refine ⟨-t, ?_⟩
    rw [Matrix.coe_units_inv, ht]
    refine Matrix.inv_eq_left_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The upper unipotent subgroup is nontrivial: it contains `(1 1; 0 1)`. -/
lemma upperUnipotentSubgroup_ne_bot : upperUnipotentSubgroup ≠ ⊥ := by
  intro h
  have h1 : unipotentMatrix 1 ∈ upperUnipotentSubgroup := ⟨1, rfl⟩
  rw [h, Subgroup.mem_bot] at h1
  have := congrArg (fun g : GL (Fin 2) ℝ ↦ (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1) h1
  simp [unipotentMatrix] at this

/-- A subgroup `U` of `GL_2(ℝ)` consisting exactly of the `(1 t; 0 1)`, `t ∈ ℝ` (a nontrivial
`ℚ`-group with irrational points such as `(1 √2; 0 1)`), is rationally defined: a polynomial `f`
in the entries restricts to a real polynomial in `t` vanishing on `ℚ`, hence to `0`.
Catalogue: nt-def-rational-boundary-component-2. -/
theorem hasDenseRationalPoints_upperUnipotent (U : Subgroup (GL (Fin 2) ℝ))
    (hU : ∀ g : GL (Fin 2) ℝ, g ∈ U ↔ ∃ t : ℝ, (g : Matrix (Fin 2) (Fin 2) ℝ) = !![1, t; 0, 1]) :
    HasDenseRationalPoints U := by
  intro f hf h hh
  obtain ⟨t, ht⟩ := (hU h).1 hh
  let M : Matrix (Fin 2) (Fin 2) (Polynomial ℝ) := !![1, Polynomial.X; 0, 1]
  let p : Polynomial ℝ := MvPolynomial.aeval (fun q : Fin 2 × Fin 2 ↦ M q.1 q.2) f
  have key (s : ℝ) :
      p.eval s = MvPolynomial.eval (fun q ↦ (!![1, s; 0, 1] : Matrix _ _ ℝ) q.1 q.2) f := by
    rw [← Polynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply,
      ← MvPolynomial.coe_aeval_eq_eval]
    refine congrArg (fun g ↦ MvPolynomial.aeval g f) (funext fun ij ↦ ?_)
    obtain ⟨i, j⟩ := ij
    fin_cases i <;> fin_cases j <;> simp [M]
  have hp : p = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _
      ((Set.infinite_range_of_injective Rat.cast_injective).mono ?_)
    rintro _ ⟨q, rfl⟩
    show p.eval _ = 0
    rw [key]
    refine hf (unipotentMatrix q) ((hU _).2 ⟨q, rfl⟩) fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    · exact ⟨1, by simp [unipotentMatrix]⟩
    · exact ⟨q, by simp [unipotentMatrix]⟩
    · exact ⟨0, by simp [unipotentMatrix]⟩
    · exact ⟨1, by simp [unipotentMatrix]⟩
  rw [ht, ← key, hp, Polynomial.eval_zero]

/-- The upper unipotent subgroup `{(1 t; 0 1) : t ∈ ℝ}` of `GL_2(ℝ)` (nontrivial, with irrational
points) is rationally defined.
Catalogue: nt-def-rational-boundary-component-2. -/
theorem hasDenseRationalPoints_upperUnipotentSubgroup :
    HasDenseRationalPoints upperUnipotentSubgroup :=
  hasDenseRationalPoints_upperUnipotent _ fun _ ↦ Iff.rfl

/-- The trivial action of the trivial group on the closed disc. -/
instance : MulAction (⊥ : Subgroup (GL (Fin 2) ℝ)) (closure (Metric.ball (0 : ℂ) 1)) where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- For the trivial group, the boundary point `{1}` of the disc is a rational boundary component.
Catalogue: nt-def-rational-boundary-component-2. -/
theorem isRationalBoundaryComponent_bot_singleton_one :
    IsRationalBoundaryComponent (⊥ : Subgroup (GL (Fin 2) ℝ)) (Metric.ball (0 : ℂ) 1) {1} := by
  refine ⟨isBoundaryComponent_ball_singleton_one, fun f hf h hh ↦ ?_⟩
  obtain ⟨g, -, rfl⟩ := Subgroup.mem_map.mp hh
  have hg : (⊥ : Subgroup (GL (Fin 2) ℝ)).subtype g = 1 := Subgroup.mem_bot.mp g.2
  rw [hg] at hh ⊢
  refine hf 1 hh fun i j ↦ ⟨if i = j then 1 else 0, ?_⟩
  by_cases hij : i = j <;> simp [hij]

/-- The open disc is not a rational boundary component of itself (it is not a boundary
component at all), whatever the group.
Catalogue: nt-def-rational-boundary-component-2. -/
theorem not_isRationalBoundaryComponent_ball :
    ¬ IsRationalBoundaryComponent (⊥ : Subgroup (GL (Fin 2) ℝ)) (Metric.ball (0 : ℂ) 1)
      (Metric.ball 0 1) := fun h ↦
  zero_not_mem_of_isBoundaryComponent_ball _ h.1 (Metric.mem_ball_self one_pos)

/-- The trivial action of `⟨(1 √2; 0 1)⟩` on the closed disc. -/
local instance shearTrivial :
    MulAction (Subgroup.closure {sqrtTwoShear}) (closure (Metric.ball (0 : ℂ) 1)) where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- `{1}` is a boundary component of the disc, but for `G = ⟨(1 √2; 0 1)⟩` acting trivially its
normaliser is `G`, which is not rationally defined; so `{1}` is not a rational boundary component.
This tests the rationality conjunct.
Catalogue: nt-def-rational-boundary-component-2. -/
theorem not_isRationalBoundaryComponent_sqrtTwoShear_singleton_one :
    ¬ IsRationalBoundaryComponent (Subgroup.closure {sqrtTwoShear}) (Metric.ball (0 : ℂ) 1)
      {1} := by
  rintro ⟨-, h⟩
  refine not_hasDenseRationalPoints_closure_sqrtTwoShear ?_
  have hs : MulAction.stabilizer (Subgroup.closure {sqrtTwoShear})
      (((↑) : closure (Metric.ball (0 : ℂ) 1) → ℂ) ⁻¹' {1}) = ⊤ := by
    ext g; simp only [Subgroup.mem_top, iff_true, MulAction.mem_stabilizer_iff]
    ext x; simp only [Set.mem_smul_set]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx; exact ⟨x, hx, rfl⟩
  rwa [hs, ← MonoidHom.range_eq_map, Subgroup.range_subtype] at h

/-- The trivial action of the upper unipotent group on the closed disc. -/
local instance unipotentTrivial :
    MulAction upperUnipotentSubgroup (closure (Metric.ball (0 : ℂ) 1)) where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- For the nontrivial `ℚ`-group `{(1 t; 0 1)}` (with irrational points) acting trivially on the
closed disc, `{1}` is a rational boundary component: the rationality conjunct holds non-vacuously.
Catalogue: nt-def-rational-boundary-component-2. -/
theorem isRationalBoundaryComponent_upperUnipotent_singleton_one :
    IsRationalBoundaryComponent upperUnipotentSubgroup (Metric.ball (0 : ℂ) 1) {1} := by
  refine ⟨isBoundaryComponent_ball_singleton_one, ?_⟩
  have hs : MulAction.stabilizer upperUnipotentSubgroup
      (((↑) : closure (Metric.ball (0 : ℂ) 1) → ℂ) ⁻¹' {1}) = ⊤ := by
    ext g; simp only [Subgroup.mem_top, iff_true, MulAction.mem_stabilizer_iff]
    ext x; simp only [Set.mem_smul_set]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx; exact ⟨x, hx, rfl⟩
  rw [hs, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  exact hasDenseRationalPoints_upperUnipotentSubgroup

section Cayley

open Filter TopologicalSpace ComplexManifold ComplexConjugate UpperHalfPlane
open scoped Topology ContDiff

/-- The involution of an open `U ⊆ ℂ` given by `g` with `g ∘ g = id` on `U`. -/
def involPerm (U : Opens ℂ) (g : ℂ → ℂ) (hU : ∀ z ∈ U, g z ∈ U) (hg : ∀ z ∈ U, g (g z) = z) :
    Equiv.Perm U where
  toFun z := ⟨g z, hU z z.2⟩
  invFun z := ⟨g z, hU z z.2⟩
  left_inv z := Subtype.ext (hg z z.2)
  right_inv z := Subtype.ext (hg z z.2)

lemma involPerm_mem (U : Opens ℂ) (g : ℂ → ℂ) (hU : ∀ z ∈ U, g z ∈ U)
    (hg : ∀ z ∈ U, g (g z) = z) (hd : ∀ z ∈ U, ContDiffAt ℂ ∞ g z) :
    involPerm U g hU hg ∈ holomorphicAutomorphismGroup ℂ U := by
  have hc : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞ (involPerm U g hU hg) := by
    rw [← ContMDiff.subtypeVal_comp_iff]
    intro z
    exact (contMDiffAt_subtype_iff (U := U) (f := g) (x := z)
      (I := 𝓘(ℂ, ℂ)) (I' := 𝓘(ℂ, ℂ)) (n := ∞)).mpr
      (contMDiffAt_iff_contDiffAt.mpr (hd z z.2))
  have h : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (involPerm U g hU hg) := hc.mdifferentiable (by simp)
  exact ⟨h, h⟩

/-- `z ↦ -z` is a holomorphic symmetry at `0` of a `(-1)`-stable open `U ∋ 0`. -/
lemma neg_isHolomorphicSymmetryAt (U : Opens ℂ) (hU : ∀ z ∈ U, -z ∈ U) (h0 : (0 : ℂ) ∈ U) :
    IsHolomorphicSymmetryAt ℂ (⟨0, h0⟩ : U)
      (involPerm U (fun z ↦ -z) hU fun z _ ↦ neg_neg z) := by
  refine ⟨involPerm_mem _ _ _ _ fun z _ ↦ contDiff_neg.contDiffAt,
    Equiv.ext fun z ↦ Subtype.ext ?_, Subtype.ext neg_zero,
    Eventually.of_forall fun z hz ↦ Subtype.ext ?_⟩
  · show -(-(z : ℂ)) = z
    exact neg_neg _
  · have := congrArg Subtype.val hz
    change -(z : ℂ) = z at this
    change (z : ℂ) = 0
    linear_combination -this / 2

/-- The Möbius involution `z ↦ (a - z) / (1 - ā z)` of the unit disc, swapping `a, 0`. -/
noncomputable def mobius (a z : ℂ) : ℂ := (a - z) / (1 - conj a * z)

lemma normSq_one_sub_conj_mul (a z : ℂ) : Complex.normSq (1 - conj a * z) =
    Complex.normSq (a - z) + (1 - Complex.normSq a) * (1 - Complex.normSq z) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
  ring

lemma normSq_lt_one_of_mem {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : Complex.normSq z < 1 := by
  rw [mem_ball_zero_iff] at hz
  rw [← Complex.sq_norm]
  nlinarith [norm_nonneg z]

lemma mobius_den_ne_zero {a z : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1)
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : 1 - conj a * z ≠ 0 := by
  intro h
  have := normSq_one_sub_conj_mul a z
  rw [h, map_zero] at this
  nlinarith [Complex.normSq_nonneg (a - z), normSq_lt_one_of_mem ha, normSq_lt_one_of_mem hz]

lemma mobius_mem {a z : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    mobius a z ∈ Metric.ball (0 : ℂ) 1 := by
  have hpos : 0 < Complex.normSq (1 - conj a * z) :=
    Complex.normSq_pos.mpr (mobius_den_ne_zero ha hz)
  have key : Complex.normSq (mobius a z) < 1 := by
    rw [mobius, map_div₀, div_lt_one hpos, normSq_one_sub_conj_mul]
    nlinarith [normSq_lt_one_of_mem ha, normSq_lt_one_of_mem hz]
  rw [mem_ball_zero_iff]
  nlinarith [norm_nonneg (mobius a z), Complex.sq_norm (mobius a z)]

lemma mobius_mobius {a z : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1)
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : mobius a (mobius a z) = z := by
  have hd := mobius_den_ne_zero ha hz
  have h1 := mobius_den_ne_zero ha ha
  have e1 : 1 - conj a * mobius a z = (1 - conj a * a) / (1 - conj a * z) := by
    unfold mobius
    rw [eq_div_iff hd, sub_mul, mul_assoc, div_mul_cancel₀ _ hd]
    ring
  have e2 : a - mobius a z = z * (1 - conj a * a) / (1 - conj a * z) := by
    unfold mobius
    rw [eq_div_iff hd, sub_mul, div_mul_cancel₀ _ hd]
    ring
  show (a - mobius a z) / (1 - conj a * mobius a z) = z
  rw [e1, e2, div_eq_iff (div_ne_zero h1 hd), mul_div_assoc]

lemma contDiffAt_mobius {a z : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1)
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : ContDiffAt ℂ ∞ (mobius a) z := by
  show ContDiffAt ℂ ∞ (fun w ↦ (a - w) / (1 - conj a * w)) z
  exact (contDiffAt_const.sub contDiffAt_id).div
    (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)) (mobius_den_ne_zero ha hz)

/-- The open unit disc `D_1` is a bounded symmetric domain. -/
theorem isBoundedSymmetricDomain_ball : IsBoundedSymmetricDomain (Metric.ball (0 : ℂ) 1) := by
  let U : Opens ℂ := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  let m (a : U) : Equiv.Perm U := involPerm U (mobius a) (fun z hz ↦ mobius_mem a.2 hz)
    (fun z hz ↦ mobius_mobius a.2 hz)
  have hm (a : U) : m a ∈ holomorphicAutomorphismGroup ℂ U :=
    involPerm_mem _ _ _ _ fun z hz ↦ contDiffAt_mobius a.2 hz
  refine ⟨⟨Metric.isOpen_ball, Metric.isConnected_ball one_pos, fun x y ↦ ⟨m y * m x,
    mul_mem (hm y) (hm x), Subtype.ext ?_⟩, ⟨⟨0, Metric.mem_ball_self one_pos⟩, _,
    neg_isHolomorphicSymmetryAt U (fun z hz ↦ ?_) (Metric.mem_ball_self one_pos)⟩⟩,
    Metric.isBounded_ball⟩
  · show mobius y (mobius x x) = y
    simp [mobius]
  · show -z ∈ Metric.ball (0 : ℂ) 1
    rw [mem_ball_zero_iff, norm_neg]
    exact mem_ball_zero_iff.mp hz

/-- The Cayley transform `w ↦ (w - i)/(w + i)` on `ℂ`. -/
noncomputable def cayley (w : ℂ) : ℂ := (w - Complex.I) / (w + Complex.I)

/-- Its inverse `w ↦ i(1 + w)/(1 - w)`. -/
noncomputable def cayleyInv (w : ℂ) : ℂ := Complex.I * (1 + w) / (1 - w)

lemma add_I_ne_zero {w : ℂ} (hw : 0 < w.im) : w + Complex.I ≠ 0 := fun h ↦ by
  have := congrArg Complex.im h
  simp at this
  linarith

lemma one_sub_ne_zero {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) : 1 - w ≠ 0 := fun h ↦ by
  rw [sub_eq_zero] at h
  subst h
  simp at hw

lemma cayley_mem {w : ℂ} (hw : 0 < w.im) : cayley w ∈ Metric.ball (0 : ℂ) 1 := by
  have hd := add_I_ne_zero hw
  have hpos : 0 < Complex.normSq (w + Complex.I) := Complex.normSq_pos.mpr hd
  have key : Complex.normSq (cayley w) < 1 := by
    rw [cayley, map_div₀, div_lt_one hpos]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.I_re, Complex.I_im]
    nlinarith
  rw [mem_ball_zero_iff]
  nlinarith [norm_nonneg (cayley w), Complex.sq_norm (cayley w)]

lemma cayleyInv_im_pos {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) : 0 < (cayleyInv w).im := by
  have hd := one_sub_ne_zero hw
  have hn := normSq_lt_one_of_mem hw
  have hpos : 0 < Complex.normSq (1 - w) := Complex.normSq_pos.mpr hd
  rw [cayleyInv, Complex.div_im]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.add_re,
    Complex.add_im, Complex.one_re, Complex.one_im, Complex.sub_re, Complex.sub_im]
  rw [Complex.normSq_apply] at hn
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im] at hpos ⊢
  rw [← sub_div]
  apply div_pos _ hpos
  nlinarith

lemma cayleyInv_cayley {w : ℂ} (hw : 0 < w.im) : cayleyInv (cayley w) = w := by
  have hd := add_I_ne_zero hw
  have h2 : 1 - cayley w = 2 * Complex.I / (w + Complex.I) := by
    rw [cayley, eq_div_iff hd, sub_mul, div_mul_cancel₀ _ hd]; ring
  have h3 : 1 + cayley w = 2 * w / (w + Complex.I) := by
    rw [cayley, eq_div_iff hd, add_mul, div_mul_cancel₀ _ hd]; ring
  rw [cayleyInv, h2, h3]
  field_simp

lemma cayley_cayleyInv {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) : cayley (cayleyInv w) = w := by
  have hd := one_sub_ne_zero hw
  have h1 : cayleyInv w - Complex.I = 2 * Complex.I * w / (1 - w) := by
    rw [cayleyInv, eq_div_iff hd, sub_mul, div_mul_cancel₀ _ hd]; ring
  have h2 : cayleyInv w + Complex.I = 2 * Complex.I / (1 - w) := by
    rw [cayleyInv, eq_div_iff hd, add_mul, div_mul_cancel₀ _ hd]; ring
  rw [cayley, h1, h2]
  field_simp

lemma differentiableAt_cayley {w : ℂ} (hw : 0 < w.im) : DifferentiableAt ℂ cayley w :=
  (differentiableAt_id.sub (differentiableAt_const _)).div
    (differentiableAt_id.add (differentiableAt_const _)) (add_I_ne_zero hw)

/-- The Cayley transform as a homeomorphism `𝔥 ≃ D_1`. -/
noncomputable def cayleyHomeomorph : ℍ ≃ₜ Metric.ball (0 : ℂ) 1 where
  toFun z := ⟨cayley z, cayley_mem z.im_pos⟩
  invFun w := UpperHalfPlane.mk (cayleyInv w) (cayleyInv_im_pos w.2)
  left_inv z := UpperHalfPlane.coe_injective (cayleyInv_cayley z.im_pos)
  right_inv w := Subtype.ext (cayley_cayleyInv w.2)
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_iff_continuousAt.mpr fun z ↦
      ((differentiableAt_cayley z.im_pos).continuousAt).comp
        UpperHalfPlane.continuous_coe.continuousAt
  continuous_invFun := by
    refine UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr ?_
    show Continuous fun w : Metric.ball (0 : ℂ) 1 ↦ cayleyInv w
    refine continuous_iff_continuousAt.mpr fun w ↦ ContinuousAt.comp (g := cayleyInv) ?_
      continuous_subtype_val.continuousAt
    exact (continuousAt_const.mul (continuousAt_const.add continuousAt_id)).div
      (continuousAt_const.sub continuousAt_id) (one_sub_ne_zero w.2)

lemma range_cayley_comp_coe : range (cayley ∘ ((↑) : ℍ → ℂ)) = Metric.ball (0 : ℂ) 1 := by
  have : cayley ∘ ((↑) : ℍ → ℂ) =
      ((↑) : Metric.ball (0 : ℂ) 1 → ℂ) ∘ cayleyHomeomorph := by
    ext z; rfl
  rw [this, range_comp, cayleyHomeomorph.range_coe, image_univ, Subtype.range_coe]

/-- The Harish-Chandra embedding of the upper half plane `𝔥 = SL(2, ℝ)/SO(2)` (Mathlib's `ℍ`,
basepoint `i`): the Cayley transform `z ↦ (z - i)/(z + i)` onto the unit disc `D_1`, the case
`n = 1` of Goresky's `𝔥_n → D_n` (Clay Math. Proc. 4, §2.3, p. 567, and §2.5).
Catalogue: nt-con-harish-chandra-embedding. -/
noncomputable def cayleyHCEmb : HarishChandraEmbedding ℂ ℍ where
  toFun := cayley ∘ ((↑) : ℍ → ℂ)
  basepoint := UpperHalfPlane.I
  mdifferentiable z := (differentiableAt_cayley z.im_pos).mdifferentiableAt.comp z
    (mdifferentiable_coe z)
  isOpenEmbedding := by
    have : cayley ∘ ((↑) : ℍ → ℂ) =
      ((↑) : Metric.ball (0 : ℂ) 1 → ℂ) ∘ cayleyHomeomorph := by
      ext z; rfl
    rw [this]
    exact Metric.isOpen_ball.isOpenEmbedding_subtypeVal.comp cayleyHomeomorph.isOpenEmbedding
  isBoundedSymmetricDomain_range := by
    rw [range_cayley_comp_coe]; exact isBoundedSymmetricDomain_ball
  map_basepoint := by simp [cayley, UpperHalfPlane.I]
  smul_mem_range z hz x := by
    rw [range_cayley_comp_coe, mem_ball_zero_iff, norm_smul, hz, one_mul,
      ← mem_ball_zero_iff, ← range_cayley_comp_coe]
    exact mem_range_self x

end Cayley

/-- `ℂ` has no Harish-Chandra embedding (Liouville: a bounded entire function is constant, so
not injective); `ℂ` is a symmetric domain but not of noncompact type.
Catalogue: nt-con-harish-chandra-embedding. -/
theorem isEmpty_harishChandraEmbedding_complex : IsEmpty (HarishChandraEmbedding ℂ ℂ) := by
  refine ⟨fun e ↦ ?_⟩
  have hd : Differentiable ℂ e.toFun := mdifferentiable_iff_differentiable.mp e.mdifferentiable
  exact zero_ne_one (e.isOpenEmbedding.injective
    (hd.apply_eq_apply_of_bounded e.isBoundedSymmetricDomain_range.2 0 1))

/-- The point `ℂ⁰` has a Harish-Chandra embedding (the identity, basepoint `0`).
Catalogue: nt-con-harish-chandra-embedding. -/
theorem nonempty_harishChandraEmbedding_point :
    Nonempty (HarishChandraEmbedding (Fin 0 → ℂ) (Fin 0 → ℂ)) := by
  refine ⟨⟨id, 0, mdifferentiable_id, Topology.IsOpenEmbedding.id, ?_, rfl,
    fun z _ x ↦ ⟨z • x, rfl⟩⟩⟩
  rw [range_id]
  exact ⟨⟨isOpen_univ, ⟨⟨0, trivial⟩, subsingleton_univ.isPreconnected⟩,
    fun x y ↦ ⟨1, Subgroup.one_mem _, Subsingleton.elim _ _⟩,
    ⟨⟨0, trivial⟩, 1, Subgroup.one_mem _, mul_one _, rfl,
      Filter.Eventually.of_forall fun _ _ ↦ Subsingleton.elim _ _⟩⟩, finite_univ.isBounded⟩

/-- The upper unipotent `(1 1; 0 1) ∈ Sp(2, ℝ)`, indexed by `(Empty ⊕ Unit) ⊕ (Empty ⊕ Unit)`. -/
def unitShear : symplecticGroup (Empty ⊕ Unit) ℝ :=
  ⟨fromBlocks 1 1 0 1, by
    rw [SymplecticGroup.mem_iff]
    ext (x | x) (y | y) <;> rcases x with e | ⟨⟩ <;> rcases y with e' | ⟨⟩ <;>
      first | exact e.elim | exact e'.elim | simp [J, Matrix.mul_apply, Fintype.sum_sum_type]⟩

/-- `-I ∈ Sp(2, ℝ)`. -/
def negOne : symplecticGroup (Empty ⊕ Unit) ℝ :=
  ⟨-1, SymplecticGroup.neg_mem (one_mem _)⟩

/-- `P_{1,0}` is the Borel subgroup of `Sp(2, ℝ) = SL(2, ℝ)`: `(a b; c d) ∈ P_{1,0}` iff `c = 0`
(the stabiliser of `∞ ↔ 1 ∈ ∂D_1`).
Catalogue: nt-def-normalizer-p-n-r-of-the-boundary-component-d-n-r. -/
theorem mem_standardParabolic_empty_unit (g : symplecticGroup (Empty ⊕ Unit) ℝ) :
    g ∈ standardParabolic Empty Unit ↔ g.1 (Sum.inr (Sum.inr ())) (Sum.inl (Sum.inr ())) = 0 := by
  simp only [standardParabolic, Subgroup.mem_mk, Submonoid.mem_mk, Subsemigroup.mem_mk,
    mem_ofPred_eq]
  refine ⟨fun h ↦ h _ _ (by simp [isotropicFlagLevel]), fun h x y hxy ↦ ?_⟩
  rcases x with (e | ⟨⟩) | (e | ⟨⟩) <;> rcases y with (e' | ⟨⟩) | (e' | ⟨⟩) <;>
    first | exact e.elim | exact e'.elim | simp_all [isotropicFlagLevel]

/-- For `r < n`, the symplectic form `J` itself is not in `P_{n,r}`: it moves `W`.
Catalogue: nt-def-normalizer-p-n-r-of-the-boundary-component-d-n-r. -/
theorem J_not_mem_standardParabolic (ι κ : Type*) [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Nonempty κ] :
    (⟨J (ι ⊕ κ) ℝ, SymplecticGroup.J_mem _ _⟩ : symplecticGroup (ι ⊕ κ) ℝ) ∉
      standardParabolic ι κ := by
  obtain ⟨k⟩ := ‹Nonempty κ›
  intro h
  simp only [standardParabolic, Subgroup.mem_mk, Submonoid.mem_mk, Subsemigroup.mem_mk,
    mem_ofPred_eq] at h
  have := h (Sum.inr (Sum.inr k)) (Sum.inl (Sum.inr k)) (by simp [isotropicFlagLevel])
  simp [J] at this

/-- The upper unipotent `(1 1; 0 1)` lies in `P_{1,0}` but not in its Levi factor (the diagonal
torus).
Catalogue: nt-def-explicit-levi-decomposition-p-n-r-lu. -/
theorem unitShear_mem_standardParabolic_not_mem_leviSubgroup :
    unitShear ∈ standardParabolic Empty Unit ∧ unitShear ∉ leviSubgroup Empty Unit := by
  refine ⟨(mem_standardParabolic_empty_unit _).2 (by simp [unitShear]), fun h ↦ ?_⟩
  rw [leviSubgroup, Subgroup.mem_inf, Subgroup.mem_map_equiv] at h
  have h' := (mem_standardParabolic_empty_unit _).1 h.2
  simp [unitShear, SymplecticGroup.coe_inv, J, Matrix.mul_apply, Fintype.sum_sum_type,
    MulAut.conj_symm_apply] at h'

/-- The upper unipotent `(1 1; 0 1)` lies in the unipotent radical of `P_{1,0}`.
Catalogue: nt-def-explicit-levi-decomposition-p-n-r-lu. -/
theorem unitShear_mem_unipotentRadical : unitShear ∈ unipotentRadical Empty Unit := by
  refine ⟨⟨unitShear, (mem_standardParabolic_empty_unit _).2 (by simp [unitShear])⟩,
    MonoidHom.mem_ker.mpr ?_, rfl⟩
  ext (x | x) (y | y) <;> rcases x with e | ⟨⟩ <;> rcases y with e' | ⟨⟩ <;>
    first | exact e.elim | exact e'.elim | simp [isotropicFlagLevel, unitShear]

/-- `-I ∈ P_{1,0}` is not unipotent: it is not in the unipotent radical.
Catalogue: nt-def-explicit-levi-decomposition-p-n-r-lu. -/
theorem negOne_not_mem_unipotentRadical : negOne ∉ unipotentRadical Empty Unit := by
  rintro ⟨h, hh, he⟩
  have h1 := congrArg (fun M : Matrix ((Empty ⊕ Unit) ⊕ (Empty ⊕ Unit))
    ((Empty ⊕ Unit) ⊕ (Empty ⊕ Unit)) ℝ ↦ M (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inr ())))
    (MonoidHom.mem_ker.mp hh)
  have h2 : (h : symplecticGroup (Empty ⊕ Unit) ℝ).1 = negOne.1 := congrArg Subtype.val he
  simp [h2, negOne] at h1
  norm_num at h1

end Matrix.BoundedSymmetricDomainSanity
