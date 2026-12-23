import Canon.CategoryTheory.Monoidal.Fusion.ModularData
import Canon.Models.PointedFusion
import Canon.Models.ToricCodeDatum

noncomputable section

namespace ModularThreeFermion

open CategoryTheory MonoidalCategory Limits RibbonCategory
open PointedFusion PointedFusion.GMat
open scoped PointedFusion.HMat PointedFusion.GMat

section General

variable {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A] {σ : SignForm A}

omit [Fintype A] in
/-- On `GMat σ`, the twist of a simple object with a basis vector of degree `g` is the scalar
`σ(g, g)`. -/
theorem twistScalar_simple (X : GMat σ) [Simple X] (x : X.X.ι) :
    twistScalar X = bc σ (X.deg x) (X.deg x) := by
  have h : (BalancedCategory.twist X).hom = bc σ (X.deg x) (X.deg x) • 𝟙 X :=
    Subtype.ext (HMat.hom_ext fun a b => by
      rw [twist_hom_val, label_unique X x a, label_unique X x b]
      simp [HMat.wperm, HMat.id_apply])
  have hs := Classical.epsilon_spec (p := fun c : ℂ => (BalancedCategory.twist X).hom = c • 𝟙 X)
    ⟨_, h⟩
  exact smul_left_injective ℂ (id_nonzero X) (hs.symm.trans h)

omit [Fintype A] in
/-- On `GMat σ`, the twist of the simple class of degree `g` is `θ_g = σ(g, g)`. -/
theorem twistScalar_cls (g : A) : twistScalar (cls (σ := σ) g).1.out = bc σ g g := by
  have := (cls (σ := σ) g).2
  rw [twistScalar_simple _ (Classical.choice (nonempty_label _))]
  have h : ((cls (σ := σ) g).1.out).deg (Classical.choice (nonempty_label _)) = g := cdeg_cls g
  rw [h]

/-- On `GMat σ`, the Gauss sum `p₊ = Σ_i d_i² θ_i` is `Σ_g σ(g, g)`. -/
theorem gaussSum_eq_sum : gaussSum (GMat σ) = ∑ g : A, bc σ g g := by
  rw [gaussSum, ← finsum_comp_equiv classEquiv, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun g _ => ?_
  have := (classEquiv (σ := σ) g).2
  rw [qdim_simple, one_pow, one_mul]
  exact twistScalar_cls g

end General

/-- The bicharacter `b(x, y) = (-1)^{x₁y₁ + x₁y₂ + x₂y₂}` on `ℤ/2 × ℤ/2`, whose quadratic form
`q(x) = b(x, x)` is `1` at `0` and `-1` at the three other elements. -/
def threeSign : SignForm (ZMod 2 × ZMod 2) where
  b x y := if x.1 * y.1 + x.1 * y.2 + x.2 * y.2 = 1 then -1 else 1
  add_left := by decide
  add_right := by decide
  sq := by decide
  two := by decide

/-- The three-fermion theory `C(ℤ/2 × ℤ/2, q)`, `q = (1, -1, -1, -1)`, on the graded-matrix
carrier. -/
abbrev ThreeFermion : Type 1 := GMat threeSign

/-- The double braiding of the three-fermion theory, `b(x, y) b(y, x) = (-1)^{x₁y₂ + x₂y₁}`,
is that of the toric code. -/
theorem threeSign_monodromy (g h : ZMod 2 × ZMod 2) :
    threeSign.b g h * threeSign.b h g =
      ToricCodeDatum.toricSign.b g h * ToricCodeDatum.toricSign.b h g := by
  revert g h; decide

/-- The quadratic form of the three-fermion theory: `b(x, x) = 1` at `x = 0`, else `-1`. -/
theorem threeSign_diag (g : ZMod 2 × ZMod 2) :
    threeSign.b g g = if g = 0 then 1 else -1 := by
  revert g; decide

/-- The three-fermion theory is modular: its `S`-matrix `((-1)^{x₁y₂ + x₂y₁})` is non-singular.
Catalogue: qt-def-modular-category. -/
theorem isModular_threeFermion : IsModular ThreeFermion := by
  refine isModular_of fun y hy => ToricCodeDatum.toric_nondeg y fun h => ?_
  rw [← hy h]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [bc]
  rw [← Int.cast_mul, ← Int.cast_mul, threeSign_monodromy]

/-- A value of the `S`-matrix of the three-fermion theory: `S_{(1,0),(0,1)} = -1`; the unit row
is `1`: the matrix is not that of a symmetric (all-ones) category.
Catalogue: qt-def-modular-category. -/
theorem sMatrix_threeFermion_apply :
    sMatrix ThreeFermion (cls (1, 0)) (cls (0, 1)) = -1 ∧
      sMatrix ThreeFermion (cls 0) (cls (0, 1)) = 1 := by
  rw [sMatrix_apply, sMatrix_apply, cdeg_cls, cdeg_cls, cdeg_cls]
  simp only [bc]
  rw [← Int.cast_mul, ← Int.cast_mul]
  exact ⟨by exact_mod_cast (by decide : threeSign.b (1, 0) (0, 1) * threeSign.b (0, 1) (1, 0) = -1),
    by exact_mod_cast (by decide : threeSign.b 0 (0, 1) * threeSign.b (0, 1) 0 = 1)⟩

/-- The twists of the three-fermion theory are `θ_0 = 1` and `θ_{(1,0)} = -1`: two distinct
topological spins. -/
theorem twistScalar_threeFermion :
    twistScalar (cls (σ := threeSign) 0).1.out = 1 ∧
      twistScalar (cls (σ := threeSign) (1, 0)).1.out = -1 := by
  rw [twistScalar_cls, twistScalar_cls]
  simp only [bc]
  exact ⟨by exact_mod_cast (by decide : threeSign.b 0 0 = 1),
    by exact_mod_cast (by decide : threeSign.b (1, 0) (1, 0) = -1)⟩

/-- The global dimension of the three-fermion theory is `dim C = Σ_i d_i² = 4`.
Catalogue: qt-def-chiral-modular-category. -/
theorem globalDim_threeFermion : globalDim ThreeFermion = 4 := by
  rw [globalDim_eq_card, Fintype.card_prod, ZMod.card]
  norm_num

/-- The Gauss sum of the three-fermion theory is `p₊ = Σ_i d_i² θ_i = 1 - 1 - 1 - 1 = -2`.
Catalogue: qt-def-chiral-modular-category. -/
theorem gaussSum_threeFermion : gaussSum ThreeFermion = -2 := by
  rw [gaussSum_eq_sum]
  simp only [bc, threeSign_diag]
  rw [Fintype.sum_prod_type]
  simp only [ToricCodeDatum.sum_zmod2]
  have h00 : ((0 : ZMod 2), (0 : ZMod 2)) = 0 := rfl
  have h01 : ((0 : ZMod 2), (1 : ZMod 2)) ≠ 0 := by decide
  have h10 : ((1 : ZMod 2), (0 : ZMod 2)) ≠ 0 := by decide
  have h11 : ((1 : ZMod 2), (1 : ZMod 2)) ≠ 0 := by decide
  rw [if_pos h00, if_neg h01, if_neg h10, if_neg h11]
  norm_num

/-- The Gauss sum of the three-fermion theory is not the positive root of its dimension, while
that of the toric code, with the same S-matrix, is: `-2` against `2` and `2`. -/
theorem gaussSum_ne_sqrt_globalDim :
    gaussSum ThreeFermion ≠ (Real.sqrt (globalDim ThreeFermion).re : ℂ) ∧
      gaussSum ToricCodeDatum.ToricCode =
        (Real.sqrt (globalDim ToricCodeDatum.ToricCode).re : ℂ) := by
  have hg : gaussSum ToricCodeDatum.ToricCode = 2 := by
    rw [gaussSum_eq_sum]
    simp only [Fintype.sum_prod_type, ToricCodeDatum.sum_zmod2, bc, ToricCodeDatum.toricSign]
    norm_num
  have hd : globalDim ToricCodeDatum.ToricCode = 4 := by
    rw [globalDim_eq_card, Fintype.card_prod, ZMod.card]
    norm_num
  rw [gaussSum_threeFermion, globalDim_threeFermion, hg, hd, Complex.re_ofNat,
    ToricCodeDatum.sqrt_four]
  norm_num

/-- The trivial bicharacter `b ≡ 1` on `ℤ/2`: `Vec_{ℤ/2} = Rep(ℤ/2)` with the symmetric
braiding and trivial twist. -/
def trivialSign : SignForm (ZMod 2) where
  b _ _ := 1
  add_left := by decide
  add_right := by decide
  sq := by decide
  two := by decide

/-- `Vec_{ℤ/2}` with the trivial braiding is a ribbon fusion category that is not modular: its
`S`-matrix has all entries `1`, and `x = (1, -1)` lies in its left kernel.
Catalogue: qt-def-modular-category. -/
theorem not_isModular_trivialZ2 : ¬ IsModular (GMat trivialSign) := by
  rintro ⟨-, h⟩
  have hx := h (fun i => if cdeg i = 0 then 1 else -1) (fun j => by
    rw [← finsum_comp_equiv classEquiv, finsum_eq_sum_of_fintype, ToricCodeDatum.sum_zmod2]
    change (if cdeg (cls (σ := trivialSign) 0) = 0 then (1 : ℂ) else -1) *
        sMatrix (GMat trivialSign) (cls 0) j +
      (if cdeg (cls (σ := trivialSign) 1) = 0 then (1 : ℂ) else -1) *
        sMatrix (GMat trivialSign) (cls 1) j = 0
    rw [cdeg_cls, cdeg_cls, if_pos rfl, if_neg (by decide), sMatrix_apply, sMatrix_apply]
    simp [bc, trivialSign])
  have h0 := congrFun hx (cls 0)
  rw [cdeg_cls, if_pos rfl] at h0
  exact one_ne_zero h0

end ModularThreeFermion
