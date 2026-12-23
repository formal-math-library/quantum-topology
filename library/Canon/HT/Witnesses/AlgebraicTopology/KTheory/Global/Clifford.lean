import Canon.AlgebraicTopology.KTheory.Global.Clifford
import Canon.AlgebraicTopology.KTheory.Global.Clifford.Sanity
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

open scoped TensorProduct
open InnerProductSpace
  (realNormSqForm)

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.KTheory.Global.Clifford

/-- `Cl(uℂ, -|w|²)`, the Clifford algebra over `ℝ` of the plane underlying `ℂ`. -/
abbrev Cl : Type :=
  CliffordAlgebra (-realNormSqForm ℂ)

/-- The complexified Clifford algebra `ℂ ⊗_ℝ Cl(uℂ)`. -/
abbrev ClC : Type := ℂ ⊗[ℝ] Cl

/-- The generator `e₁ = [1]`. -/
def e₁ : Cl :=
  CliffordAlgebra.ι _ (1 : ℂ)

/-- The generator `e₂ = [i]`. -/
def e₂ : Cl :=
  CliffordAlgebra.ι _ Complex.I

theorem realNormSqForm_apply (z : ℂ) :
    realNormSqForm ℂ z = z.re ^ 2 + z.im ^ 2 := by
  have hz := Complex.sq_norm z
  rw [Complex.normSq_apply] at hz
  simp only [LinearMap.BilinMap.toQuadraticMap_apply, realNormSqForm]
  simp [sq]
  linarith

theorem ι_sq (z : ℂ) :
    CliffordAlgebra.ι (-realNormSqForm ℂ) z * CliffordAlgebra.ι _ z =
      algebraMap ℝ Cl (-(z.re ^ 2 + z.im ^ 2)) := by
  have hz := congrArg (fun t : ℝ => algebraMap ℝ Cl (-t)) (realNormSqForm_apply z)
  rw [CliffordAlgebra.ι_sq_scalar]
  exact hz

theorem e₁_sq : e₁ * e₁ = -1 := (ι_sq 1).trans (by simp)

theorem e₂_sq : e₂ * e₂ = -1 := (ι_sq Complex.I).trans (by simp)

theorem e₁_e₂ :
    e₂ * e₁ = -(e₁ * e₂) := by
  have hpolar : QuadraticMap.polar (⇑(-realNormSqForm ℂ)) 1 Complex.I = 0 := by
    simp [realNormSqForm_apply, QuadraticMap.polar]
  have hanti := CliffordAlgebra.ι_mul_ι_add_swap (Q := -realNormSqForm ℂ) 1 Complex.I
  rw [hpolar, map_zero, add_comm] at hanti
  exact eq_neg_of_add_eq_zero_left hanti

theorem ι_eq (z : ℂ) :
    CliffordAlgebra.ι (-realNormSqForm ℂ) z = z.re • e₁ + z.im • e₂ := by
  have hz : z.re • (1 : ℂ) + z.im • Complex.I = z := by
    apply Complex.ext <;> simp
  calc CliffordAlgebra.ι (-realNormSqForm ℂ) z
      = CliffordAlgebra.ι (-realNormSqForm ℂ) (z.re • (1 : ℂ) + z.im • Complex.I) := by rw [hz]
    _ = z.re • e₁ + z.im • e₂ := by rw [map_add, map_smul, map_smul, e₁, e₂]

theorem ι_mul_self_of_norm {u : ℂ}
    (hu : u.re ^ 2 + u.im ^ 2 = 1) :
    CliffordAlgebra.ι (-realNormSqForm ℂ) u * CliffordAlgebra.ι _ u = -1 := by
  rw [ι_sq, hu, map_neg, map_one]

/-- For a unit vector `u`, the element `[u]` is a unit whose inverse is `-[u]`. -/
def unitι (u : ℂ)
    (hu : u.re ^ 2 + u.im ^ 2 = 1) : Clˣ where
  val := CliffordAlgebra.ι _ u
  inv := -CliffordAlgebra.ι _ u
  val_inv := by simp only [mul_neg, ι_mul_self_of_norm hu, neg_neg]
  inv_val := by simp only [neg_mul, ι_mul_self_of_norm hu, neg_neg]

/-- If `u` and `v` are unit vectors, then `[u][v]` belongs to `Spin(uℂ)`. -/
theorem ι_mul_ι_mem_spinGroup {u v : ℂ}
    (hu : u.re ^ 2 + u.im ^ 2 = 1) (hv : v.re ^ 2 + v.im ^ 2 = 1) :
    CliffordAlgebra.ι (-realNormSqForm ℂ) u * CliffordAlgebra.ι _ v
      ∈ spinGroup (-realNormSqForm ℂ) := by
  have cancel : ∀ a b : Cl, a * a = -1 → b * b = -1 → a * b * (b * a) = 1 := by
    intro a b ha hb
    rw [mul_assoc, ← mul_assoc b, hb, neg_one_mul, mul_neg, ha, neg_neg]
  have su := ι_mul_self_of_norm hu
  have sv := ι_mul_self_of_norm hv
  refine spinGroup.mem_iff.2 ⟨pinGroup.mem_iff.2 ⟨?_, ?_⟩, ?_⟩
  · exact ⟨unitι u hu * unitι v hv, Subgroup.mul_mem _
      (Subgroup.subset_closure ⟨u, rfl⟩) (Subgroup.subset_closure ⟨v, rfl⟩), rfl⟩
  · refine Unitary.mem_iff.mpr (And.intro ?_ ?_)
    · rw [star_mul, CliffordAlgebra.star_ι, CliffordAlgebra.star_ι, neg_mul_neg]
      exact cancel _ _ sv su
    · rw [star_mul, CliffordAlgebra.star_ι, CliffordAlgebra.star_ι, neg_mul_neg]
      exact cancel _ _ su sv
  · have hev := CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero (-realNormSqForm ℂ) u v
    rw [← CliffordAlgebra.even_toSubmodule] at hev
    exact hev

/-- The inclusion `x ↦ 1 ⊗ x` of `Cl` in `ℂ ⊗ Cl`. -/
abbrev inc : Cl →ₐ[ℝ] ClC :=
  Algebra.TensorProduct.includeRight

/-- The image `E₁ = 1 ⊗ e₁` of the first generator. -/
def E₁ : ClC := inc e₁

/-- The image `E₂ = 1 ⊗ e₂` of the second generator. -/
def E₂ : ClC := inc e₂

/-- The element `K = i ⊗ e₁e₂`; it squares to `1`. -/
def K : ClC :=
  Complex.I • (E₁ * E₂)

theorem E₁_sq :
    E₁ * E₁ = (-1 : ℂ) • (1 : ClC) := by
  have h : inc (e₁ * e₁) = inc (-1) := by rw [e₁_sq]
  rw [map_mul, map_neg, map_one] at h
  exact h.trans (neg_one_smul ℂ (1 : ClC)).symm

theorem E₂_sq :
    E₂ * E₂ = (-1 : ℂ) • (1 : ClC) := by
  have h : inc (e₂ * e₂) = inc (-1) := by rw [e₂_sq]
  rw [map_mul, map_neg, map_one] at h
  exact h.trans (neg_one_smul ℂ (1 : ClC)).symm

theorem E₂_E₁ :
    E₂ * E₁ = (-1 : ℂ) • (E₁ * E₂) := by
  have h : inc (e₂ * e₁) = inc (-(e₁ * e₂)) := by rw [e₁_e₂]
  rw [map_mul, map_neg, map_mul] at h
  exact h.trans (neg_one_smul ℂ (E₁ * E₂)).symm

theorem E₁_E₁' (x : ClC) : E₁ * (E₁ * x) = (-1 : ℂ) • x :=
  (mul_assoc E₁ E₁ x).symm.trans (by rw [E₁_sq, smul_mul_assoc, one_mul])

theorem E₂_E₂' (x : ClC) : E₂ * (E₂ * x) = (-1 : ℂ) • x :=
  (mul_assoc E₂ E₂ x).symm.trans (by rw [E₂_sq, smul_mul_assoc, one_mul])

theorem E₂_E₁' (x : ClC) : E₂ * (E₁ * x) = (-1 : ℂ) • (E₁ * (E₂ * x)) :=
  (mul_assoc E₂ E₁ x).symm.trans (by rw [E₂_E₁, smul_mul_assoc, mul_assoc])

theorem inc_ι (z : ℂ) :
    inc (CliffordAlgebra.ι _ z) = (z.re : ℂ) • E₁ + (z.im : ℂ) • E₂ := by
  rw [E₁, E₂, ι_eq, map_add, map_smul, map_smul, Complex.coe_smul, Complex.coe_smul]
  rfl

/-- The element `L(t) = P₊ + t P₋`, that is `(1+t)/2 + (1-t)/2·K`. -/
def L (t : ℂ) : ClC :=
  ((1 + t) / 2) • 1 + ((1 - t) / 2) • K

theorem tmul_eq (c : ℂ) (a : Cl) :
    c ⊗ₜ[ℝ] a = c • inc a := by
  symm
  rw [inc, Algebra.TensorProduct.includeRight_apply, TensorProduct.smul_tmul',
    smul_eq_mul, mul_one]

theorem K_mul_K : K * K = 1 := by
  simp only [K, mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, E₁_sq, E₂_sq, E₂_E₁',
    E₂_E₂', mul_one, Complex.I_mul_I]
  norm_num

theorem L_mul (s t : ℂ) :
    L s * L t = L (s * t) := by
  simp only [L, mul_add, add_mul, smul_mul_smul_comm, mul_one, one_mul, K_mul_K]
  match_scalars <;> ring

theorem L_one : L 1 = 1 := by norm_num [L]

/-- `z ↦ L(z)` as a monoid homomorphism from `𝕋` to `ℂ ⊗ Cl(uℂ)`. -/
def liftHom : Circle →* ClC where
  toFun z := L z
  map_one' := by simp only [Circle.coe_one, L_one]
  map_mul' a b := by simp only [Circle.coe_mul, L_mul]

/-- The tautological representation of `𝕋 = U(1)` by rotations of `W = ℂ` (so `uW = ℝ²`), together
with its `Spin^c` lift. The lift sends `z` to `s ⊗ (Re s + Im s·e₁e₂)` for either root `s² = z`,
which equals `P₊ + z P₋` (Schwede, Global homotopy theory, §6.3, Construction 6.3.46: the
tautological `U(1)`-representation). -/
def circleSpinc :
    SpincRepresentation ℂ Circle where
  orth := rotation
  continuous_orth := by
    simp only [rotation_apply]
    refine (continuous_subtype_val.comp continuous_fst).mul continuous_snd
  lift := liftHom.toHomUnits
  lift_mem u := by
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (u : ℂ) two_pos
    have hunit : r.re ^ 2 + r.im ^ 2 = 1 := by
      have hsq := congrArg Complex.normSq hr
      rw [map_pow, Circle.normSq_coe] at hsq
      have h1 := (pow_eq_one_iff_of_nonneg (Complex.normSq_nonneg r) two_ne_zero).1 hsq
      rw [Complex.normSq_apply] at h1
      nlinarith [h1]
    refine ⟨r, ?_, e₁ * CliffordAlgebra.ι _ ((-r.re : ℂ) + r.im * Complex.I), ?_, ?_⟩
    · refine (pow_eq_one_iff_of_nonneg (norm_nonneg r) two_ne_zero).1 ?_
      rw [Complex.sq_norm, Complex.normSq_apply]
      nlinarith
    · exact ι_mul_ι_mem_spinGroup (by simp) (by simpa using hunit)
    · have hprod : e₁ * CliffordAlgebra.ι (-realNormSqForm ℂ) ((-r.re : ℂ) + r.im * Complex.I) =
          r.re • (1 : Cl) + r.im • (e₁ * e₂) := by
        rw [ι_eq, mul_add]
        rw [mul_smul_comm, mul_smul_comm, e₁_sq]
        simp
      change L u = _
      rw [hprod, TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
        tmul_eq, tmul_eq, map_one, map_mul, ← E₁, ← E₂, L, K]
      match_scalars
      all_goals
        rw [← hr]
        apply Complex.ext <;> simp [pow_two] <;> nlinarith
  lift_conj u z := by
    rw [← map_inv]
    rw [MonoidHom.coe_toHomUnits, MonoidHom.coe_toHomUnits]
    change L u * inc (CliffordAlgebra.ι _ z) * L ((u⁻¹ : Circle) : ℂ) =
      inc (CliffordAlgebra.ι _ (rotation u z))
    rw [Circle.coe_inv_eq_conj, rotation_apply, inc_ι, inc_ι]
    simp only [L, K, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      mul_assoc, E₂_E₁', E₂_E₂', E₁_E₁', E₂_sq, E₁_sq, E₂_E₁, smul_smul, smul_add]
    match_scalars <;> refine Complex.ext ?_ ?_ <;> simp <;> ring_nf
  continuous_lift := by
    let τ : TopologicalSpace ClC := moduleTopology ℝ ClC
    have hτ : IsModuleTopology ℝ ClC := ⟨rfl⟩
    have hadd := IsModuleTopology.toContinuousAdd ℝ ClC
    have hsmul := IsModuleTopology.toContinuousSMul ℝ ClC
    have hval : Continuous fun u : Circle => (u : ℂ) := continuous_subtype_val
    have hre : Continuous fun u : Circle => (u : ℂ).re := Complex.continuous_re.comp hval
    have him : Continuous fun u : Circle => (u : ℂ).im := Complex.continuous_im.comp hval
    have hlin : (fun u : Circle => (liftHom.toHomUnits u : ClC)) = fun u : Circle =>
        ((1 : ℝ) / 2) • ((1 : ClC) + K) + (u : ℂ).re • (((1 : ℝ) / 2) • ((1 : ClC) - K)) +
          (u : ℂ).im • (((1 : ℝ) / 2) • (Complex.I • ((1 : ClC) - K))) := by
      funext u
      change L u = _
      simp only [L]
      match_scalars
      all_goals refine Complex.ext ?_ ?_ <;> simp <;> ring
    rw [hlin]
    refine (continuous_const.add (hre.smul continuous_const)).add (him.smul continuous_const)

/-- The Hilbert space `ℓ²(ℕ, ℂ)` of square-summable complex sequences. -/
abbrev L2 : Type :=
  lp (fun _ : ℕ => ℂ) 2

theorem l2_linearIndependent_single : LinearIndependent ℂ fun k : ℕ =>
    lp.single (E := fun _ : ℕ => ℂ) 2 k (1 : ℂ) := by
  rw [linearIndependent_iff']
  intro s c hzero j hj
  have hcoord := congrArg (fun x : L2 => x j) hzero
  simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply,
    lp.single_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    if_pos hj] at hcoord
  simpa [hj] using hcoord

/-- Finite linear combinations of the unit vectors `eₙ` are dense in `ℓ²`. -/
theorem l2_dense_span : Dense
    (Submodule.span ℂ
      (Set.range fun k : ℕ => lp.single (E := fun _ : ℕ => ℂ) 2 k (1 : ℂ)) :
      Set L2) := fun x => by
  have hscale : ∀ k : ℕ, lp.single (E := fun _ : ℕ => ℂ) 2 k (x k) =
      x k • lp.single (E := fun _ : ℕ => ℂ) 2 k (1 : ℂ) := fun k => by
    rw [← lp.single_smul]
    rw [smul_eq_mul, mul_one]
  have hlim := lp.hasSum_single (E := fun _ : ℕ => ℂ) ENNReal.ofNat_ne_top x
  refine mem_closure_of_tendsto hlim (Filter.Eventually.of_forall fun s => ?_)
  refine Submodule.sum_mem _ fun k _ => ?_
  rw [hscale k]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

theorem l2_separable :
    TopologicalSpace.SeparableSpace L2 := by
  have hspan : TopologicalSpace.IsSeparable
      (Submodule.span ℂ
        (Set.range fun k : ℕ => lp.single (E := fun _ : ℕ => ℂ) 2 k (1 : ℂ)) :
        Set L2) := (Set.countable_range _).isSeparable.span
  have huniv : TopologicalSpace.IsSeparable (Set.univ : Set L2) :=
    hspan.closure.mono fun x _ => l2_dense_span x
  exact TopologicalSpace.isSeparable_univ_iff.1 huniv

/-- Given a finite-dimensional `W ⊆ ℓ²`, any finite-dimensional inner product space admits an
isometric embedding into `ℓ²` with image in `Wᗮ`. -/
theorem l2_exists_isometry_orthogonal (V : Type) [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (W : Submodule ℂ L2) (hW : FiniteDimensional ℂ W) :
    ∃ f : V →ₗᵢ[ℂ] L2, ∀ v, f v ∈ Wᗮ := by
  have hbig : Cardinal.aleph0 ≤ Module.rank ℂ L2 :=
    l2_linearIndependent_single.aleph0_le_rank
  have hWc := Submodule.isCompl_orthogonal_of_hasOrthogonalProjection (K := W)
  have hrank := HasRankNullity.rank_quotient_add_rank W
  rw [(Submodule.quotientEquivOfIsCompl W Wᗮ hWc).rank_eq] at hrank
  -- Were `Wᗮ` of finite rank, `ℓ²` would be too.
  have hWperp : Cardinal.aleph0 ≤ Module.rank ℂ Wᗮ := by
    by_contra hsmall
    have hfin := Cardinal.add_lt_aleph0 (not_le.1 hsmall) (Module.rank_lt_aleph0 ℂ W)
    exact not_lt.2 hbig (hrank.symm.trans_lt hfin)
  obtain ⟨b, hb⟩ := exists_linearIndependent_of_le_rank (R := ℂ) (M := Wᗮ)
    (n := Module.finrank ℂ V) ((Cardinal.nat_lt_aleph0 _).le.trans hWperp)
  let P : Submodule ℂ Wᗮ := Submodule.span ℂ (Set.range b)
  have : FiniteDimensional ℂ P := FiniteDimensional.span_of_finite ℂ (Set.finite_range b)
  have hdim : Module.finrank ℂ P = Module.finrank ℂ V := by
    rw [finrank_span_eq_card hb, Fintype.card_fin]
  let φ : V ≃ₗᵢ[ℂ] P := (stdOrthonormalBasis ℂ V).repr.trans
    ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (finCongr hdim.symm)).trans
      (stdOrthonormalBasis ℂ P).repr.symm)
  exact ⟨(Wᗮ.subtypeₗᵢ.comp P.subtypeₗᵢ).comp φ.toLinearIsometry, fun v => (φ v : Wᗮ).2⟩

/-- `ℓ²(ℕ, ℂ)` as a complete Hilbert universe for the trivial group (Schwede, Global homotopy
theory, p. 672, in the case `G = e`, where it is the non-equivariant `H`). -/
def l2Universe :
    CompleteHilbertUniverse Unit where
  carrier := L2
  separable := l2_separable
  act := 1
  continuous_act := by
    simpa using continuous_snd
  exists_embedding V _ _ _ σ _ W hW := by
    obtain ⟨emb, hemb⟩ := l2_exists_isometry_orthogonal V W hW
    refine ⟨emb, fun u x => ?_, hemb⟩
    rw [Subsingleton.elim u 1, map_one, map_one]
    rfl

section FiniteUniverse

variable (G : Type)
variable [Group G] [Fintype G]

/-- The space `L²(G, ℓ²(ℕ)) = ℓ²(ℕ) ⊗ L²(G)`: a countable sum of regular representations. -/
abbrev RegL2 : Type :=
  PiLp 2 fun _ : G => L2

/-- `G` acts on `L²(G, ℓ²(ℕ))` by left translation, `(h • f)(g) = f(h⁻¹ g)`. -/
def regAct :
    G →* (RegL2 G ≃ₗᵢ[ℂ] RegL2 G) where
  toFun a := LinearIsometryEquiv.piLpCongrLeft 2 ℂ L2 (Equiv.mulLeft a)
  map_one' := by
    ext f x : 2
    simp [Equiv.piCongrLeft', Equiv.Perm.one_def]
  map_mul' a b := by
    ext f x : 2
    simp [Equiv.piCongrLeft', Equiv.Perm.mul_def]

theorem regAct_apply (a : G) (φ : RegL2 G) (b : G) :
    regAct G a φ b = φ (a⁻¹ * b) := by
  simp [regAct, Equiv.piCongrLeft']

/-- The map `v ↦ |G|^{-1/2} (a ↦ J(σ(a)⁻¹ v))`, which embeds `V` equivariantly. -/
def regEmb {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (σ : G →* (V ≃ₗᵢ[ℂ] V)) (J : V →ₗᵢ[ℂ] L2) :
    V →ₗ[ℂ] RegL2 G where
  toFun v := WithLp.toLp 2 fun a => ((Real.sqrt (Fintype.card G))⁻¹ : ℂ) • J (σ a⁻¹ v)
  map_add' x y := by
    ext g : 1
    simp [smul_add]
  map_smul' c x := by
    ext g : 1
    simp [smul_comm c]

theorem regEmb_apply
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (σ : G →* (V ≃ₗᵢ[ℂ] V))
    (J : V →ₗᵢ[ℂ] L2) (v : V) (a : G) :
    regEmb G σ J v a =
      ((Real.sqrt (Fintype.card G))⁻¹ : ℂ) • J (σ a⁻¹ v) :=
  rfl

theorem inner_regEmb
    {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (σ : G →* (V ≃ₗᵢ[ℂ] V)) (J : V →ₗᵢ[ℂ] L2) (v w : V) :
    inner ℂ (regEmb G σ J v) (regEmb G σ J w) =
      inner ℂ v w := by
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hroot : ((Real.sqrt (Fintype.card G) : ℝ) : ℂ) * ((Real.sqrt (Fintype.card G) : ℝ) : ℂ) =
      (Fintype.card G : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  have hterm : ∀ a : G, inner ℂ (regEmb G σ J v a) (regEmb G σ J w a) =
      (Fintype.card G : ℂ)⁻¹ * inner ℂ v w := by
    intro a
    simp only [regEmb_apply, inner_smul_left, inner_smul_right,
      LinearIsometry.inner_map_map, LinearIsometryEquiv.inner_map_map]
    rw [map_inv₀, Complex.conj_ofReal, ← mul_assoc, ← mul_inv, hroot]
  calc inner ℂ (regEmb G σ J v) (regEmb G σ J w)
      = ∑ _a : G, (Fintype.card G : ℂ)⁻¹ * inner ℂ v w :=
        (PiLp.inner_apply _ _).trans (Finset.sum_congr rfl fun a _ => hterm a)
    _ = inner ℂ v w := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel_left₀ hcard]

variable [TopologicalSpace G]
variable [DiscreteTopology G]

/-- For a finite group `G`, the space `ℓ²(ℕ) ⊗ L²(G)` is a complete Hilbert universe: it contains
the regular representation countably often (Schwede, Global homotopy theory, p. 672). -/
def regUniverse :
    CompleteHilbertUniverse G where
  carrier := RegL2 G
  separable := by
    have hsep := l2_separable
    let Φ := (PiLp.homeomorph 2 fun _ : G => L2).symm
    exact Φ.surjective.denseRange.separableSpace Φ.continuous
  act := regAct G
  continuous_act := by
    refine continuous_prod_of_discrete_left.mpr fun a => ?_
    exact (regAct G a).continuous
  exists_embedding E _ _ _ σ _ W hW := by
    classical
    -- the sum of all coordinate projections of `W`
    let S : Submodule ℂ L2 :=
      ⨆ a : G, W.map (PiLp.proj 2 (𝕜 := ℂ) (fun _ : G => L2) a).toLinearMap
    have hS : FiniteDimensional ℂ S := inferInstance
    obtain ⟨J, hJ⟩ := l2_exists_isometry_orthogonal E S hS
    refine ⟨(regEmb G σ J).isometryOfInner (inner_regEmb G σ J), ?_, ?_⟩
    · intro a v
      ext b : 1
      change _ = regAct G a _ b
      rw [regAct_apply]
      simp only [LinearMap.coe_isometryOfInner, regEmb_apply,
        mul_inv_rev, inv_inv, map_mul, LinearIsometryEquiv.coe_mul,
        Function.comp_apply]
    · intro v
      rw [Submodule.mem_orthogonal]
      intro y hy
      have hcoord : ∀ b : G, y b ∈ S := fun b =>
        Submodule.mem_iSup_of_mem b ⟨y, hy, rfl⟩
      simp only [LinearMap.coe_isometryOfInner, PiLp.inner_apply,
        regEmb_apply, inner_smul_right]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [Submodule.inner_right_of_mem_orthogonal (hcoord b) (hJ _), mul_zero]

end FiniteUniverse

/-- The discrete topology on the group `ℤ/2`. -/
instance topologicalSpaceZ2 :
    TopologicalSpace (Multiplicative (ZMod 2)) :=
  ⊥

instance discreteTopologyZ2 :
    DiscreteTopology (Multiplicative (ZMod 2)) where
  eq_bot := rfl

/-- The case `G = ℤ/2`: the complete Hilbert universe `ℓ²(ℕ) ⊗ L²(ℤ/2)`, in which both
`ℂ_triv` and `ℂ_sign` occur with countably infinite multiplicity (Schwede, Global homotopy theory,
p. 672, prose, immediately before Theorem 6.4.17). -/
def z2Universe :
    CompleteHilbertUniverse (Multiplicative (ZMod 2)) :=
  regUniverse (Multiplicative (ZMod 2))

section Spatial

/-- The functions on two points, `C(Fin 2) = ℂ²`. -/
abbrev C2 : Type :=
  Fin 2 → ℂ

/-- The functions on four points, `C(Fin 2 × Fin 2) = ℂ⁴`. -/
abbrev C4 : Type :=
  Fin 2 × Fin 2 → ℂ

/-- The exterior product of functions, `ι(a, b)(i, j) = a i · b j`. -/
def prodMap :
    C2 →ₗ[ℂ] C2 →ₗ[ℂ] C4 :=
  LinearMap.mk₂ ℂ (fun a b p => a p.1 * b p.2)
    (fun a a' b => funext fun p => add_mul (a p.1) (a' p.1) (b p.2))
    (fun c a b => funext fun p => mul_assoc c (a p.1) (b p.2))
    (fun a b b' => funext fun p => mul_add (a p.1) (b p.2) (b' p.2))
    (fun c a b => funext fun p => mul_left_comm (a p.1) c (b p.2))

theorem prodMap_apply (u v : C2) (q : Fin 2 × Fin 2) :
    prodMap u v q = u q.1 * v q.2 :=
  rfl

/-- The standard basis vector `eᵢ` of `ℂ²`. -/
abbrev e (k : Fin 2) : C2 :=
  Pi.single k 1

theorem tensor_expand (t : C2 ⊗[ℂ] C2) :
    t = ∑ q : Fin 2 × Fin 2,
      TensorProduct.lift prodMap t q • (e q.1 ⊗ₜ e q.2) := by
  have hcoord : ∀ a : C2, a = ∑ i, a i • e i := by
    intro a
    ext m
    simp [e, Pi.single_apply]
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    calc a ⊗ₜ[ℂ] b = (∑ i, a i • e i) ⊗ₜ[ℂ] (∑ j, b j • e j) := by
          rw [← hcoord a, ← hcoord b]
      _ = ∑ i, ∑ j, (a i * b j) • (e i ⊗ₜ[ℂ] e j) := by
          rw [TensorProduct.sum_tmul]
          simp only [TensorProduct.tmul_sum, TensorProduct.smul_tmul_smul]
      _ = _ := by
          rw [Fintype.sum_prod_type]
          simp only [TensorProduct.lift.tmul, prodMap_apply]
  | add s r hs hr =>
    rw [map_add]
    simp only [add_smul, Pi.add_apply, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) hs hr

theorem e_mul_self (k : Fin 2) :
    e k * e k = e k := by
  ext m
  by_cases hm : m = k <;> simp_all

theorem e_mul (k l : Fin 2) :
    e k * e l = if k = l then e k else 0 := by
  by_cases hkl : k = l
  · subst hkl
    rw [if_pos rfl, e_mul_self]
  · rw [if_neg hkl]
    ext m
    by_cases hm : m = k
    · subst hm
      simp [e, Pi.single_apply, hkl]
    · simp [e, Pi.single_apply, hm]

/-- The map `ι(a, b)(i, j) = a i · b j` exhibits `ℂ⁴` as the spatial tensor product `ℂ² ⊗ ℂ²` of
`C(Fin 2)` with itself (Schwede, Global homotopy theory, §6.4: in the commutative case
`C₀(X) ⊗ C₀(Y) = C₀(X × Y)`). -/
theorem isSpatialTensorProduct_C2 :
    CStarAlgebra.IsSpatialTensorProduct C2 C2 C4 prodMap := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u u' v v'
    refine funext fun r => ?_
    simp only [Pi.mul_apply, prodMap_apply]
    ring
  · intro u v
    refine funext fun r => ?_
    simp only [Pi.star_apply, prodMap_apply, star_mul']
  · intro s t hst
    refine (tensor_expand s).trans ?_
    rw [hst]
    exact (tensor_expand t).symm
  · have hall : ∀ f : C4,
        f ∈ Submodule.span ℂ (Set.range fun w : C2 × C2 => prodMap w.1 w.2) := by
      intro f
      rw [pi_eq_sum_univ f]
      refine Submodule.sum_mem _ fun r _ => ?_
      refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      refine ⟨(e r.1, e r.2), funext fun m => ?_⟩
      simp only [prodMap_apply, Pi.single_apply,
        Prod.ext_iff]
      split_ifs <;> simp_all
    intro f
    exact subset_closure (hall f)
  · -- compress by the projection `π = κ(eᵢ, eⱼ)` to read off each coefficient
    intro B _ κ hκm hκs hκi t
    set γ := TensorProduct.lift prodMap t
    have ht := tensor_expand t
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_
    intro k
    set π := κ (e k.1) (e k.2)
    have hidem : π * π = π := by
      rw [← hκm, e_mul, e_mul]
      rw [if_pos rfl, if_pos rfl]
    have hself : star π = π := by
      rw [← hκs]
      congr 1 <;> ext m <;> simp [Pi.single_apply, apply_ite star]
    have hne : π ≠ 0 := by
      intro h0
      have hker : TensorProduct.lift κ (e k.1 ⊗ₜ e k.2) = TensorProduct.lift κ 0 := by
        rw [TensorProduct.lift.tmul, map_zero]
        exact h0
      have hat := congrArg (fun z => TensorProduct.lift prodMap z k) (hκi hker)
      simp [prodMap_apply] at hat
    have hone : ‖π‖ = 1 := by
      have hcs : ‖star π * π‖ = ‖π‖ * ‖π‖ := CStarRing.norm_star_mul_self
      rw [hself, hidem] at hcs
      exact mul_left_cancel₀ (norm_ne_zero_iff.2 hne) (hcs.symm.trans (mul_one _).symm)
    have hcut : ∀ r : Fin 2 × Fin 2,
        π * κ (e r.1) (e r.2) * π = if r = k then π else 0 := by
      intro r
      by_cases hr : r = k
      · rw [hr, if_pos rfl, hidem, hidem]
      · rw [if_neg hr]
        have hcases : r.1 ≠ k.1 ∨ r.2 ≠ k.2 :=
          not_and_or.1 fun hboth => hr (Prod.ext hboth.1 hboth.2)
        rcases hcases with h1 | h2
        · rw [← hκm, e_mul k.1 r.1, if_neg (Ne.symm h1), map_zero, LinearMap.zero_apply,
            zero_mul]
        · rw [← hκm, e_mul k.2 r.2, if_neg (Ne.symm h2), map_zero, zero_mul]
    have hcorner :
        π * TensorProduct.lift κ t * π = γ k • π := by
      conv_lhs => rw [ht]
      simp only [map_sum, map_smul, TensorProduct.lift.tmul,
        Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
        hcut, smul_ite, smul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rfl
    have hbound :
        ‖γ k‖ * ‖π‖ ≤ ‖π‖ * ‖TensorProduct.lift κ t‖ * ‖π‖ := by
      rw [← norm_smul, ← hcorner]
      refine (norm_mul_le _ _).trans ?_
      exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    rw [hone] at hbound
    simpa using hbound

end Spatial

/-- For `ε² = 1`, the isometry of `ℓ²` multiplying the `n`-th coordinate by `εⁿ`. -/
def diag (ε : ℂ) (hε : ε * ε = 1) :
    L2 ≃ₗᵢ[ℂ] L2 where
  toFun x :=
    ⟨fun k => ε ^ k * x k, by
      have hunit : ‖ε‖ = 1 := by
        have hmul := congrArg norm hε
        rw [norm_mul, norm_one] at hmul
        nlinarith [norm_nonneg ε]
      have hsame : (fun k => ‖ε ^ k * x k‖) = fun k => ‖x k‖ := by
        funext k
        rw [norm_mul, norm_pow, hunit, one_pow, one_mul]
      exact memℓp_norm_iff.1 (hsame ▸ memℓp_norm_iff.2 (lp.memℓp x))⟩
  invFun x :=
    ⟨fun k => ε ^ k * x k, by
      have hunit : ‖ε‖ = 1 := by
        have hmul := congrArg norm hε
        rw [norm_mul, norm_one] at hmul
        nlinarith [norm_nonneg ε]
      have hsame : (fun k => ‖ε ^ k * x k‖) = fun k => ‖x k‖ := by
        funext k
        rw [norm_mul, norm_pow, hunit, one_pow, one_mul]
      exact memℓp_norm_iff.1 (hsame ▸ memℓp_norm_iff.2 (lp.memℓp x))⟩
  map_add' x y := lp.ext (funext fun k => mul_add _ _ _)
  map_smul' a x := by
    refine lp.ext (funext fun k => ?_)
    change ε ^ k * (a * x k) = a * (ε ^ k * x k)
    exact mul_left_comm _ _ _
  left_inv x := by
    refine lp.ext (funext fun k => ?_)
    change ε ^ k * (ε ^ k * x k) = x k
    have hk : ε ^ k * ε ^ k = 1 := by rw [← mul_pow, hε, one_pow]
    rw [← mul_assoc, hk, one_mul]
  right_inv x := by
    refine lp.ext (funext fun k => ?_)
    change ε ^ k * (ε ^ k * x k) = x k
    have hk : ε ^ k * ε ^ k = 1 := by rw [← mul_pow, hε, one_pow]
    rw [← mul_assoc, hk, one_mul]
  norm_map' x := by
    have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    have hunit : ‖ε‖ = 1 := by
      have hmul := congrArg norm hε
      rw [norm_mul, norm_one] at hmul
      nlinarith [norm_nonneg ε]
    rw [lp.norm_eq_tsum_rpow h2, lp.norm_eq_tsum_rpow h2]
    congr 2
    funext k
    change ‖ε ^ k * x k‖ ^ _ = _
    rw [norm_mul, norm_pow, hunit, one_pow, one_mul]

theorem diag_apply (ε : ℂ) (hε : ε * ε = 1) (x : L2) (k : ℕ) :
    diag ε hε x k = ε ^ k * x k :=
  rfl

theorem sign_sq (φ : ℝ ≃ₗᵢ[ℝ] ℝ) :
    ((φ 1 : ℝ) : ℂ) * (φ 1 : ℝ) = 1 := by
  have hφ := φ.norm_map 1
  rw [norm_one, Real.norm_eq_abs] at hφ
  have hprod : φ 1 * φ 1 = 1 := by rw [← abs_mul_abs_self, hφ, one_mul]
  exact_mod_cast hprod

theorem lie_apply (φ : ℝ ≃ₗᵢ[ℝ] ℝ) (r : ℝ) :
    φ r = r * φ 1 := by
  calc φ r = φ (r • (1 : ℝ)) := by rw [smul_eq_mul, mul_one]
    _ = r • φ 1 := map_smul φ r (1 : ℝ)
    _ = r * φ 1 := rfl

/-- The action of `O(ℝ) = {±1}` on `ℓ²` in which `±1` sends `eₙ` to `(±1)ⁿ eₙ`. -/
def signAct :
    (ℝ ≃ₗᵢ[ℝ] ℝ) →* (L2 ≃ₗᵢ[ℂ] L2) where
  toFun φ :=
    diag (φ 1 : ℝ) (sign_sq φ)
  map_one' := LinearIsometryEquiv.ext fun x =>
    lp.ext (funext fun k => by
      rw [diag_apply]
      simp)
  map_mul' φ ψ := LinearIsometryEquiv.ext fun x =>
    lp.ext (funext fun k => by
      change diag _ (sign_sq (φ * ψ)) x k = diag _ (sign_sq φ) (diag _ (sign_sq ψ) x) k
      rw [diag_apply]
      rw [diag_apply, diag_apply]
      change ((φ (ψ 1) : ℝ) : ℂ) ^ k * x k = _
      rw [lie_apply φ (ψ 1)]
      push_cast
      ring)

/-- The linear map `ℂ ⊗_ℝ ℝ → ℂ[X]` sending `c ⊗ t` to `ct·X`. -/
def toX :
    ℂ ⊗[ℝ] ℝ →ₗ[ℂ] Polynomial ℂ :=
  LinearMap.toSpanSingleton ℂ (Polynomial ℂ) Polynomial.X
    ∘ₗ (TensorProduct.AlgebraTensorModule.rid ℝ ℂ ℂ).toLinearMap

/-- The identification of `Sym(ℂ ⊗ ℝ)` with `ℂ[X]`, as an algebra map. -/
def symToPoly :
    SymmetricAlgebra ℂ (ℂ ⊗[ℝ] ℝ) →ₐ[ℂ] Polynomial ℂ :=
  SymmetricAlgebra.lift toX

/-- The linear map `ℂ[X] → ℓ²` with `Xⁿ ↦ √n!·eₙ`. -/
def polyToL2 :
    Polynomial ℂ →ₗ[ℂ] L2 :=
  Polynomial.lsum fun j =>
    LinearMap.toSpanSingleton ℂ L2
      (lp.single (E := fun _ : ℕ => ℂ) 2 j ((Real.sqrt j.factorial : ℝ) : ℂ))

/-- The map from `Sym(V_ℂ)` into its completion `H ℝ`, for `V = ℝ`. -/
def fockEmb :
    SymmetricAlgebra ℂ (ℂ ⊗[ℝ] ℝ) →ₗ[ℂ] L2 :=
  polyToL2 ∘ₗ symToPoly.toLinearMap

theorem fockEmb_pow (r : ℝ) (k : ℕ) :
    fockEmb (SymmetricAlgebra.ι ℂ _ ((1 : ℂ) ⊗ₜ r) ^ k) =
      lp.single (E := fun _ : ℕ => ℂ) 2 k
        ((r : ℂ) ^ k * (Real.sqrt k.factorial : ℝ)) := by
  have hlin :
      symToPoly (SymmetricAlgebra.ι ℂ _ ((1 : ℂ) ⊗ₜ r)) = Polynomial.monomial 1 (r : ℂ) := by
    rw [symToPoly, SymmetricAlgebra.lift_ι_apply]
    rw [toX, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [TensorProduct.AlgebraTensorModule.rid_tmul, LinearMap.toSpanSingleton_apply]
    rw [Polynomial.X, Polynomial.smul_monomial]
    simp
  rw [fockEmb, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  rw [map_pow, hlin, Polynomial.monomial_pow, one_mul]
  rw [polyToL2, Polynomial.lsum_apply]
  rw [Polynomial.sum_monomial_index _ _ (by simp)]
  rw [LinearMap.toSpanSingleton_apply, ← lp.single_smul, smul_eq_mul]

/-- The Hilbert space `H ℝ`. It is `ℓ²(ℕ, ℂ)`, seen as the completion of `Sym(ℂ) = ℂ[x]` under
`⟨xⁿ, xᵐ⟩ = δₙₘ n!`; the group `O(ℝ) = {±1}` acts through `xⁿ ↦ (±x)ⁿ` (Schwede, Global homotopy
theory, Construction 6.4.9 and Proposition 6.3.8, for `V = ℝ`). -/
def fockReal :
    SymmetricAlgebra.HilbertCompletion ℝ where
  carrier := L2
  emb := fockEmb
  denseRange := by
    have hsub : Submodule.span ℂ
        (Set.range fun j : ℕ => lp.single (E := fun _ : ℕ => ℂ) 2 j (1 : ℂ)) ≤
          LinearMap.range fockEmb := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      have hj : ((Real.sqrt j.factorial : ℝ) : ℂ) ≠ 0 := by
        have hfact := Nat.factorial_pos j
        exact_mod_cast (Real.sqrt_pos.2 (by exact_mod_cast hfact)).ne'
      refine ⟨((Real.sqrt j.factorial : ℝ) : ℂ)⁻¹ •
        SymmetricAlgebra.ι ℂ _ ((1 : ℂ) ⊗ₜ (1 : ℝ)) ^ j, ?_⟩
      rw [map_smul, fockEmb_pow]
      rw [← lp.single_smul, smul_eq_mul]
      congr 1
      push_cast
      field_simp
      simp
    exact l2_dense_span.mono fun y hy => hsub hy
  inner_pow r t k l := by
    rw [fockEmb_pow, fockEmb_pow]
    rw [lp.inner_single_left, lp.single_apply]
    by_cases hkl : k = l
    · subst hkl
      have hroot : ((Real.sqrt k.factorial : ℝ) : ℂ) * (Real.sqrt k.factorial : ℝ) =
          k.factorial := by
        rw [← Complex.ofReal_mul]
        rw [Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
      simp only [if_true, Pi.single_eq_same]
      simp only [inner, Complex.star_def,
        map_mul, map_pow, Complex.conj_ofReal,
        star_trivial, RCLike.re_to_real]
      push_cast
      linear_combination ((r : ℂ) ^ k * (t : ℂ) ^ k) * hroot
    · simp [hkl, Pi.single_apply, Ne.symm hkl]
  act := signAct
  act_pow φ r k := by
    rw [fockEmb_pow, fockEmb_pow]
    rw [lie_apply φ r]
    refine lp.ext (funext fun j => ?_)
    change ((φ 1 : ℝ) : ℂ) ^ j * (lp.single (E := fun _ : ℕ => ℂ) 2 k
      ((r : ℂ) ^ k * (Real.sqrt k.factorial : ℝ)) : ∀ i, ℂ) j = _
    rw [lp.single_apply]
    rw [lp.single_apply]
    by_cases hjk : j = k
    · subst hjk
      simp only [Pi.single_eq_same]
      push_cast
      ring
    · simp [hjk]

section Comultiplication

open Filter Topology
open scoped ZeroAtInfty
open scoped ComplexOrder

/-- The C*-algebra `M₂(ℂ)`, i.e. the complexified Clifford algebra `Cl₂ ⊗ ℂ` with its C*-norm. -/
abbrev M2 :
    Type :=
  CStarMatrix (Fin 2) (Fin 2) ℂ

/-- First Pauli matrix `σ₁`. -/
def σ₁ :
    M2 :=
  CStarMatrix.ofMatrix !![0, 1; 1, 0]

/-- Second Pauli matrix `σ₂`. -/
def σ₂ :
    M2 :=
  CStarMatrix.ofMatrix !![0, -Complex.I; Complex.I, 0]

theorem σ₁_sa :
    IsSelfAdjoint σ₁ := by
  ext k l
  fin_cases k <;> fin_cases l <;> simp [σ₁, CStarMatrix.star_apply]

theorem σ₂_sa :
    IsSelfAdjoint σ₂ := by
  ext k l
  fin_cases k <;> fin_cases l <;> simp [σ₂, CStarMatrix.star_apply]

theorem σ₁_sq : σ₁ * σ₁ = 1 := by
  ext k l
  fin_cases k <;> fin_cases l <;> simp [σ₁, CStarMatrix.mul_apply, Fin.sum_univ_two]

theorem σ₂_sq : σ₂ * σ₂ = 1 := by
  ext k l
  fin_cases k <;> fin_cases l <;> simp [σ₂, CStarMatrix.mul_apply, Fin.sum_univ_two]

theorem σ_anti :
    σ₁ * σ₂ + σ₂ * σ₁ = 0 := by
  ext k l
  fin_cases k <;> fin_cases l <;> simp [σ₁, σ₂, CStarMatrix.mul_apply, Fin.sum_univ_two]

/-- Extension of a function `h` on `ℝ` to `ℂ` by `z ↦ h (Re z)`, so that the complex functional
calculus applies to it. -/
def lift (h : C₀(ℝ, ℂ)) : ℂ → ℂ := fun w => h w.re

theorem continuous_lift (φ : C₀(ℝ, ℂ)) :
    Continuous (lift φ) :=
  Continuous.comp (map_continuous φ) Complex.continuous_re

section Calc

variable {a : M2}

theorem calc_add (φ ψ : C₀(ℝ, ℂ)) :
    cfc (lift (φ + ψ)) a = cfc (lift φ) a + cfc (lift ψ) a := by
  have hφ : ContinuousOn (lift φ) (spectrum ℂ a) := (continuous_lift φ).continuousOn
  have hψ : ContinuousOn (lift ψ) (spectrum ℂ a) := (continuous_lift ψ).continuousOn
  exact cfc_add (a := a) (lift φ) (lift ψ) hφ hψ

theorem calc_smul (c : ℂ) (φ : C₀(ℝ, ℂ)) : cfc (lift (c • φ)) a = c • cfc (lift φ) a := by
  have hφ : ContinuousOn (lift φ) (spectrum ℂ a) := (continuous_lift φ).continuousOn
  exact cfc_smul c (lift φ) a hφ

theorem calc_mul (φ ψ : C₀(ℝ, ℂ)) :
    cfc (lift (φ * ψ)) a = cfc (lift φ) a * cfc (lift ψ) a := by
  have hφ : ContinuousOn (lift φ) (spectrum ℂ a) := (continuous_lift φ).continuousOn
  have hψ : ContinuousOn (lift ψ) (spectrum ℂ a) := (continuous_lift ψ).continuousOn
  exact cfc_mul (lift φ) (lift ψ) a hφ hψ

theorem calc_star (φ : C₀(ℝ, ℂ)) : cfc (lift (star φ)) a = star (cfc (lift φ) a) :=
  cfc_star (lift φ) a

theorem calc_zero :
    cfc (lift 0) a = 0 :=
  cfc_zero ℂ a

theorem mem_spectrum_of_sq {ρ : ℝ}
    (hρ : a * a = algebraMap ℂ M2 ((ρ : ℂ) ^ 2)) {w : ℂ}
    (hw : w ∈ spectrum ℂ a) :
    w = ρ ∨ w = -ρ := by
  have hsq := spectrum.pow_mem_pow a 2 hw
  rw [sq a, hρ, spectrum.scalar_eq] at hsq
  exact sq_eq_sq_iff_eq_or_eq_neg.1 (Set.mem_singleton_iff.1 hsq)

theorem norm_calc_le {ρ : ℝ}
    (hρ : a * a = algebraMap ℂ M2 ((ρ : ℂ) ^ 2)) (φ : C₀(ℝ, ℂ)) :
    ‖cfc (lift φ) a‖ ≤ ‖φ ρ‖ + ‖φ (-ρ)‖ := by
  refine norm_cfc_le (by positivity) fun w hw => ?_
  obtain rfl | rfl := mem_spectrum_of_sq hρ hw
  all_goals simp [lift]

theorem norm_calc_le_norm (h : C₀(ℝ, ℂ)) : ‖cfc (lift h) a‖ ≤ ‖h‖ := by
  refine norm_cfc_le (norm_nonneg _) fun w _ => ?_
  have hle := h.toBCF.norm_coe_le_norm w.re
  rw [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] at hle
  exact hle

theorem calc_gauss (hsa : IsSelfAdjoint a) {c : ℝ}
    (hc : a * a = algebraMap ℂ M2 c) (g : C₀(ℝ, ℂ))
    (hg : ∀ x, g x = Real.exp (-x ^ 2)) :
    cfc (lift g) a =
      algebraMap ℂ M2 (Real.exp (-c) : ℂ) := by
  have agree : Set.EqOn (lift g) (fun z => (fun w => Complex.exp (-w)) (z ^ 2))
      (spectrum ℂ a) := by
    intro z hz
    rw [hsa.mem_spectrum_eq_re hz]
    simp [hg, lift, Complex.ofReal_exp]
  rw [cfc_congr agree, cfc_comp_pow (fun w => Complex.exp (-w)) 2 a (by fun_prop), sq, hc,
    cfc_algebraMap]
  simp [Complex.ofReal_exp]

theorem calc_odd (hsa : IsSelfAdjoint a) {c : ℝ}
    (hc : a * a = algebraMap ℂ M2 c) (g : C₀(ℝ, ℂ))
    (hg : ∀ x, g x = x * Real.exp (-x ^ 2)) :
    cfc (lift g) a =
      a * algebraMap ℂ M2 (Real.exp (-c) : ℂ) := by
  have agree : Set.EqOn (lift g) (fun z => z * (fun w => Complex.exp (-w)) (z ^ 2))
      (spectrum ℂ a) := by
    intro z hz
    rw [hsa.mem_spectrum_eq_re hz]
    simp [hg, lift, Complex.ofReal_exp]
  rw [cfc_congr agree, cfc_mul (fun z => z) _ a (by fun_prop) (by fun_prop), cfc_id' ℂ a,
    cfc_comp_pow (fun v => Complex.exp (-v)) 2 a (by fun_prop), sq, hc,
    cfc_algebraMap]
  simp [Complex.ofReal_exp]

end Calc

/-- The matrix `x σ₁` attached to the point `q = (x, y)`. -/
def a₁ (q : ℝ × ℝ) : M2 :=
  (q.1 : ℂ) • σ₁

/-- The matrix `y σ₂` attached to the point `q = (x, y)`. -/
def a₂ (q : ℝ × ℝ) : M2 :=
  (q.2 : ℂ) • σ₂

/-- The value `x σ₁ + y σ₂` at `q = (x, y)` of the odd operator `X ⊗ 1 + 1 ⊗ X`. -/
def mσ (q : ℝ × ℝ) : M2 :=
  a₁ q + a₂ q

theorem a₁_sa (p : ℝ × ℝ) : IsSelfAdjoint (a₁ p) := by
  have hx : IsSelfAdjoint (p.1 : ℂ) := Complex.conj_ofReal p.1
  exact hx.smul σ₁_sa

theorem a₂_sa (p : ℝ × ℝ) : IsSelfAdjoint (a₂ p) := by
  have hy : IsSelfAdjoint (p.2 : ℂ) := Complex.conj_ofReal p.2
  exact hy.smul σ₂_sa

theorem mσ_sa (p : ℝ × ℝ) : IsSelfAdjoint (mσ p) := IsSelfAdjoint.add (a₁_sa p) (a₂_sa p)

theorem continuous_a₁ :
    Continuous a₁ := by
  have hfst : Continuous fun q : ℝ × ℝ => (q.1 : ℂ) :=
    Complex.continuous_ofReal.comp continuous_fst
  exact hfst.smul continuous_const

theorem continuous_a₂ :
    Continuous a₂ := by
  have hsnd : Continuous fun q : ℝ × ℝ => (q.2 : ℂ) :=
    Complex.continuous_ofReal.comp continuous_snd
  exact hsnd.smul continuous_const

theorem continuous_mσ : Continuous mσ := Continuous.add continuous_a₁ continuous_a₂

theorem a₁_sq (q : ℝ × ℝ) :
    a₁ q * a₁ q = algebraMap ℂ M2 ((q.1 : ℂ) ^ 2) := by
  rw [Algebra.algebraMap_eq_smul_one, sq, a₁, smul_mul_smul_comm, σ₁_sq]

theorem a₂_sq (q : ℝ × ℝ) :
    a₂ q * a₂ q = algebraMap ℂ M2 ((q.2 : ℂ) ^ 2) := by
  rw [Algebra.algebraMap_eq_smul_one, sq, a₂, smul_mul_smul_comm, σ₂_sq]

theorem mσ_sq (q : ℝ × ℝ) :
    mσ q * mσ q =
      algebraMap ℂ M2 ((q.1 : ℂ) ^ 2 + (q.2 : ℂ) ^ 2) := by
  have cross : a₁ q * a₂ q + a₂ q * a₁ q = 0 := by
    rw [a₁, a₂, smul_mul_smul_comm, smul_mul_smul_comm]
    rw [mul_comm (q.2 : ℂ), ← smul_add, σ_anti, smul_zero]
  calc mσ q * mσ q = a₁ q * a₁ q + (a₁ q * a₂ q + a₂ q * a₁ q) + a₂ q * a₂ q := by
        simp only [mul_add, add_mul, mσ]
        abel
    _ = algebraMap ℂ M2 ((q.1 : ℂ) ^ 2 + (q.2 : ℂ) ^ 2) := by
        rw [cross, add_zero, a₁_sq, a₂_sq, map_add]

theorem a₁_sq' (q : ℝ × ℝ) :
    a₁ q * a₁ q = algebraMap ℂ M2 ((q.1 ^ 2 : ℝ) : ℂ) := by
  rw [a₁_sq, Complex.ofReal_pow]

theorem a₂_sq' (q : ℝ × ℝ) :
    a₂ q * a₂ q = algebraMap ℂ M2 ((q.2 ^ 2 : ℝ) : ℂ) := by
  rw [a₂_sq, Complex.ofReal_pow]

theorem mσ_sq' (q : ℝ × ℝ) :
    mσ q * mσ q = algebraMap ℂ M2 ((q.1 ^ 2 + q.2 ^ 2 : ℝ) : ℂ) := by
  rw [mσ_sq, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_pow]

/-- Distance `√(x² + y²)` of `(x, y)` from the origin. -/
def rad (q : ℝ × ℝ) : ℝ :=
  Real.sqrt (q.1 ^ 2 + q.2 ^ 2)

theorem mσ_sq_rad (q : ℝ × ℝ) :
    mσ q * mσ q = algebraMap ℂ M2 ((rad q : ℂ) ^ 2) := by
  rw [mσ_sq', ← Complex.ofReal_pow, rad, Real.sq_sqrt (by positivity)]

theorem norm_le_rad (q : ℝ × ℝ) :
    ‖q‖ ≤ rad q := by
  have hx : q.1 ^ 2 ≤ q.1 ^ 2 + q.2 ^ 2 := le_add_of_nonneg_right (sq_nonneg q.2)
  have hy : q.2 ^ 2 ≤ q.1 ^ 2 + q.2 ^ 2 := le_add_of_nonneg_left (sq_nonneg q.1)
  simp only [Prod.norm_def, Real.norm_eq_abs]
  exact max_le (Real.abs_le_sqrt hx) (Real.abs_le_sqrt hy)

theorem tendsto_rad :
    Tendsto rad (cocompact (ℝ × ℝ)) atTop := by
  have hnorm : Tendsto (fun q : ℝ × ℝ => ‖q‖) (cocompact (ℝ × ℝ)) atTop :=
    tendsto_norm_cocompact_atTop
  exact tendsto_atTop_mono norm_le_rad hnorm

/-- The quantity `‖φ(t)‖ + ‖φ(-t)‖`, which dominates `‖φ(a)‖` whenever `a² = t²`. -/
def bnd (φ : C₀(ℝ, ℂ)) (t : ℝ) : ℝ :=
  ‖φ t‖ + ‖φ (-t)‖

theorem tendsto_bnd_atTop (φ : C₀(ℝ, ℂ)) :
    Tendsto (bnd φ) atTop (𝓝 0) := by
  have hflip : Tendsto (fun t : ℝ => -t) atTop (cocompact ℝ) :=
    tendsto_neg_atTop_atBot.mono_right atBot_le_cocompact
  have pos := (φ.zero_at_infty'.comp (tendsto_id.mono_left atTop_le_cocompact)).norm
  have neg := (φ.zero_at_infty'.comp hflip).norm
  have total := pos.add neg
  rw [norm_zero, add_zero] at total
  exact total

theorem tendsto_bnd_cocompact (φ : C₀(ℝ, ℂ)) :
    Tendsto (bnd φ) (cocompact ℝ) (𝓝 0) := by
  have reflected := (tendsto_bnd_atTop φ).comp tendsto_neg_atBot_atTop
  rw [cocompact_eq_atBot_atTop]
  refine tendsto_sup.2 ⟨?_, tendsto_bnd_atTop φ⟩
  refine reflected.congr fun t => ?_
  simp [bnd, add_comm]

/-- The function `Δ φ`, whose value at `(x, y)` is `φ(x σ₁ + y σ₂)`. -/
def deltaFun (φ : C₀(ℝ, ℂ)) :
    C₀(ℝ × ℝ, M2) where
  toFun q := cfc (lift φ) (mσ q)
  continuous_toFun :=
    Continuous.cfc_of_mem_nhdsSet (lift φ) (s := Set.univ) Filter.univ_mem
      continuous_mσ (fun q => (mσ_sa q).isStarNormal) (continuous_lift φ).continuousOn
  zero_at_infty' := by
    have lim := (tendsto_bnd_atTop φ).comp tendsto_rad
    exact squeeze_zero_norm (fun q => norm_calc_le (mσ_sq_rad q) φ) lim

/-- The graded tensor `φ ⊗ ψ` as a function: `ι(φ, ψ)` takes the value `φ(x σ₁) ψ(y σ₂)` at
`(x, y)`. -/
def iotaFun (φ ψ : C₀(ℝ, ℂ)) :
    C₀(ℝ × ℝ, M2) where
  toFun q := cfc (lift φ) (a₁ q) * cfc (lift ψ) (a₂ q)
  continuous_toFun :=
    (Continuous.cfc_of_mem_nhdsSet (lift φ) (s := Set.univ) Filter.univ_mem
      continuous_a₁ (fun q => (a₁_sa q).isStarNormal) (continuous_lift φ).continuousOn).mul
    (Continuous.cfc_of_mem_nhdsSet (lift ψ) (s := Set.univ) Filter.univ_mem
      continuous_a₂ (fun q => (a₂_sa q).isStarNormal) (continuous_lift ψ).continuousOn)
  zero_at_infty' := by
    rw [← Filter.coprod_cocompact, Filter.coprod]
    refine tendsto_sup.2 ⟨?_, ?_⟩
    · refine squeeze_zero_norm (fun q => (norm_mul_le _ _).trans
        (mul_le_mul (norm_calc_le (a₁_sq q) φ) (norm_calc_le_norm ψ) (norm_nonneg _)
          (by positivity))) ?_
      have hfst : Tendsto (Prod.fst : ℝ × ℝ → ℝ)
          (Filter.comap (Prod.fst : ℝ × ℝ → ℝ) (cocompact ℝ)) (cocompact ℝ) :=
        tendsto_comap
      have lim := ((tendsto_bnd_cocompact φ).comp hfst).mul_const ‖ψ‖
      rw [zero_mul] at lim
      exact lim
    · refine squeeze_zero_norm (fun q => (norm_mul_le _ _).trans
        (mul_le_mul (norm_calc_le_norm φ) (norm_calc_le (a₂_sq q) ψ) (norm_nonneg _)
          (norm_nonneg _))) ?_
      have hsnd : Tendsto (Prod.snd : ℝ × ℝ → ℝ)
          (Filter.comap (Prod.snd : ℝ × ℝ → ℝ) (cocompact ℝ)) (cocompact ℝ) :=
        tendsto_comap
      have lim := ((tendsto_bnd_cocompact ψ).comp hsnd).const_mul ‖φ‖
      rw [mul_zero] at lim
      exact lim

/-- The bilinear map `ι : s × s → C₀(ℝ², M₂(ℂ))` embedding the graded tensor product, given by
`f ⊗ g ↦ f(x σ₁) g(y σ₂)`. -/
def iota :
    C₀(ℝ, ℂ) →ₗ[ℂ] C₀(ℝ, ℂ) →ₗ[ℂ] C₀(ℝ × ℝ, M2) :=
  LinearMap.mk₂ ℂ iotaFun
    (fun φ φ' ψ => by
      ext q : 1
      exact (congrArg (· * _) (calc_add φ φ')).trans (add_mul _ _ _))
    (fun c φ ψ => by
      ext q : 1
      exact (congrArg (· * _) (calc_smul c φ)).trans (smul_mul_assoc _ _ _))
    (fun φ ψ ψ' => by
      ext q : 1
      exact (congrArg (_ * ·) (calc_add ψ ψ')).trans (mul_add _ _ _))
    (fun c φ ψ => by
      ext q : 1
      exact (congrArg (_ * ·) (calc_smul c ψ)).trans (mul_smul_comm _ _ _))

/-- The star homomorphism `Δ : s → C₀(ℝ², M₂(ℂ))`, `h ↦ h(x σ₁ + y σ₂)`: the comultiplication. -/
def delta :
    C₀(ℝ, ℂ) →⋆ₙₐ[ℂ] C₀(ℝ × ℝ, M2) where
  toFun := deltaFun
  map_smul' c φ := by
    ext q : 1
    exact calc_smul c φ
  map_zero' := by
    ext q : 1
    exact calc_zero
  map_add' φ ψ := by
    ext q : 1
    exact calc_add φ ψ
  map_mul' φ ψ := by
    ext q : 1
    exact calc_mul φ ψ
  map_star' φ := by
    ext q : 1
    exact calc_star φ

open ZeroAtInftyContinuousMap
  (negGrading)

/-- The even part of `φ` at `t`: `E φ t = (φ t + φ (-t)) / 2`. -/
def evenPart (φ : C₀(ℝ, ℂ)) (t : ℝ) : ℂ :=
  (φ t + φ (-t)) / 2

/-- The odd part of `φ` at `t`: `O φ t = (φ t - φ (-t)) / 2`. -/
def oddPart (φ : C₀(ℝ, ℂ)) (t : ℝ) : ℂ :=
  (φ t - φ (-t)) / 2

/-- For a symmetry `τ`, functional calculus gives `φ (t τ) = E φ t + O φ t · τ`. -/
theorem calc_smul_pauli {τ : M2}
    (hτ : IsSelfAdjoint τ) (hττ : τ * τ = 1) (φ : C₀(ℝ, ℂ)) (t : ℝ) :
    cfc (lift φ) ((t : ℂ) • τ) =
      evenPart φ t • (1 : M2) + oddPart φ t • τ := by
  have hreal : IsSelfAdjoint (t : ℂ) := Complex.conj_ofReal t
  have hsa : IsSelfAdjoint ((t : ℂ) • τ) := hreal.smul hτ
  have hnormal := hsa.isStarNormal
  have hsq : ((t : ℂ) • τ) * ((t : ℂ) • τ) = algebraMap ℂ M2 ((t : ℂ) ^ 2) := by
    rw [smul_mul_smul_comm, hττ, Algebra.algebraMap_eq_smul_one, sq]
  obtain rfl | ht := eq_or_ne t 0
  · simp [lift, oddPart, evenPart, Algebra.algebraMap_eq_smul_one]
  · have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht
    -- on the spectrum `{t, -t}` the function `φ` agrees with an affine one
    have affine : Set.EqOn (lift φ) (fun z => evenPart φ t + (oddPart φ t / t) * z)
        (spectrum ℂ ((t : ℂ) • τ)) := by
      intro w hw
      obtain rfl | rfl := mem_spectrum_of_sq hsq hw
      · simp only [lift, Complex.ofReal_re, evenPart, oddPart]
        field_simp; ring
      · simp only [evenPart, oddPart, lift, Complex.ofReal_re, Complex.neg_re]
        field_simp; ring
    rw [cfc_congr affine, cfc_const_add _ _ _ (by fun_prop), cfc_const_mul _ _ _ (by fun_prop),
      cfc_id' ℂ _, smul_smul, div_mul_cancel₀ _ htC, Algebra.algebraMap_eq_smul_one]

theorem calc_a₁ (φ : C₀(ℝ, ℂ)) (q : ℝ × ℝ) :
    cfc (lift φ) (a₁ q) =
      evenPart φ q.1 • (1 : M2) + oddPart φ q.1 • σ₁ :=
  calc_smul_pauli σ₁_sa σ₁_sq φ q.1

theorem calc_a₂ (φ : C₀(ℝ, ℂ)) (q : ℝ × ℝ) :
    cfc (lift φ) (a₂ q) =
      evenPart φ q.2 • (1 : M2) + oddPart φ q.2 • σ₂ :=
  calc_smul_pauli σ₂_sa σ₂_sq φ q.2

theorem negGrading_apply (φ : C₀(ℝ, ℂ)) (x : ℝ) :
    negGrading φ x = φ (-x) :=
  rfl

theorem oddPart_of_even {φ : C₀(ℝ, ℂ)}
    (hφ : φ ∈ negGrading.even) (t : ℝ) :
    oddPart φ t = 0 := by
  have hneg : φ (-t) = φ t := (negGrading_apply φ t).symm.trans (DFunLike.congr_fun hφ t)
  rw [oddPart, hneg, sub_self, zero_div]

theorem evenPart_of_odd {φ : C₀(ℝ, ℂ)}
    (hφ : φ ∈ negGrading.odd) (t : ℝ) :
    evenPart φ t = 0 := by
  have hneg : φ (-t) = -φ t := (negGrading_apply φ t).symm.trans (DFunLike.congr_fun hφ t)
  rw [evenPart, hneg, add_neg_cancel, zero_div]

theorem oddPart_of_odd {φ : C₀(ℝ, ℂ)}
    (hφ : φ ∈ negGrading.odd) (t : ℝ) :
    oddPart φ t = φ t := by
  have hneg : φ (-t) = -φ t := (negGrading_apply φ t).symm.trans (DFunLike.congr_fun hφ t)
  rw [oddPart, hneg]
  ring

theorem star_mem_even {f : C₀(ℝ, ℂ)} (hf : f ∈ negGrading.even) : star f ∈ negGrading.even := by
  change negGrading.toStarAlgEquiv (star f) = star f
  rw [map_star]
  exact congrArg star hf

theorem star_mem_odd {f : C₀(ℝ, ℂ)} (hf : f ∈ negGrading.odd) : star f ∈ negGrading.odd := by
  change negGrading.toStarAlgEquiv (star f) = -star f
  rw [map_star]
  exact (congrArg star hf).trans (star_neg f)

/-- Projection of `φ` to its even component `(φ + α φ)/2`. -/
def evenProj (φ : C₀(ℝ, ℂ)) : C₀(ℝ, ℂ) :=
  (2⁻¹ : ℂ) • (φ + negGrading φ)

/-- Projection of `φ` to its odd component `(φ - α φ)/2`. -/
def oddProj (φ : C₀(ℝ, ℂ)) : C₀(ℝ, ℂ) :=
  (2⁻¹ : ℂ) • (φ - negGrading φ)

theorem evenProj_mem (f : C₀(ℝ, ℂ)) : evenProj f ∈ negGrading.even := by
  change negGrading.toStarAlgEquiv (evenProj f) = evenProj f
  rw [evenProj, map_smul, map_add]
  rw [negGrading.involutive, add_comm]

theorem oddProj_mem (f : C₀(ℝ, ℂ)) : oddProj f ∈ negGrading.odd := by
  change negGrading.toStarAlgEquiv (oddProj f) = -oddProj f
  rw [oddProj, map_smul, map_sub]
  rw [negGrading.involutive]
  module

theorem evenProj_add_oddProj (φ : C₀(ℝ, ℂ)) :
    evenProj φ + oddProj φ = φ := by
  unfold evenProj oddProj
  module

theorem comm_of_even (φ ψ : C₀(ℝ, ℂ)) (q : ℝ × ℝ)
    (hev : φ ∈ negGrading.even ∨ ψ ∈ negGrading.even) :
    cfc (lift ψ) (a₂ q) * cfc (lift φ) (a₁ q) =
      cfc (lift φ) (a₁ q) * cfc (lift ψ) (a₂ q) := by
  rcases hev with hφ | hψ
  · have scalar : cfc (lift φ) (a₁ q) = evenPart φ q.1 • (1 : M2) := by
      rw [calc_a₁, oddPart_of_even hφ, zero_smul, add_zero]
    rw [scalar, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  · have scalar : cfc (lift ψ) (a₂ q) = evenPart ψ q.2 • (1 : M2) := by
      rw [calc_a₂, oddPart_of_even hψ, zero_smul, add_zero]
    rw [scalar, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

theorem σ₂_σ₁ : σ₂ * σ₁ = -(σ₁ * σ₂) := by
  exact eq_neg_of_add_eq_zero_right σ_anti

theorem anticomm_of_odd (φ ψ : C₀(ℝ, ℂ)) (q : ℝ × ℝ)
    (hφ : φ ∈ negGrading.odd) (hψ : ψ ∈ negGrading.odd) :
    cfc (lift ψ) (a₂ q) * cfc (lift φ) (a₁ q) =
      -(cfc (lift φ) (a₁ q) * cfc (lift ψ) (a₂ q)) := by
  have left : cfc (lift φ) (a₁ q) = oddPart φ q.1 • σ₁ := by
    rw [calc_a₁, evenPart_of_odd hφ, zero_smul, zero_add]
  have right : cfc (lift ψ) (a₂ q) = oddPart ψ q.2 • σ₂ := by
    rw [calc_a₂, evenPart_of_odd hψ, zero_smul, zero_add]
  rw [left, right, smul_mul_smul_comm, smul_mul_smul_comm, σ₂_σ₁, smul_neg,
    mul_comm (oddPart ψ q.2)]

theorem iota_apply (φ ψ : C₀(ℝ, ℂ)) (q : ℝ × ℝ) :
    iota φ ψ q = cfc (lift φ) (a₁ q) * cfc (lift ψ) (a₂ q) :=
  rfl

theorem iota_mul_of_even (φ φ' ψ ψ' : C₀(ℝ, ℂ))
    (hev : φ' ∈ negGrading.even ∨ ψ ∈ negGrading.even) :
    iota φ ψ * iota φ' ψ' = iota (φ * φ') (ψ * ψ') := by
  ext q : 1
  have swap : Commute (cfc (lift ψ) (a₂ q)) (cfc (lift φ') (a₁ q)) :=
    comm_of_even φ' ψ q hev
  simp only [iota_apply, calc_mul, ZeroAtInftyContinuousMap.mul_apply]
  exact swap.mul_mul_mul_comm _ _

theorem iota_mul_of_odd (φ φ' ψ ψ' : C₀(ℝ, ℂ))
    (hφ' : φ' ∈ negGrading.odd) (hψ : ψ ∈ negGrading.odd) :
    iota φ ψ * iota φ' ψ' = -iota (φ * φ') (ψ * ψ') := by
  ext q : 1
  have swap := anticomm_of_odd φ' ψ q hφ' hψ
  simp only [iota_apply, calc_mul, ZeroAtInftyContinuousMap.neg_apply,
    ZeroAtInftyContinuousMap.mul_apply]
  rw [mul_assoc, ← mul_assoc (cfc (lift ψ) _), swap]
  simp only [neg_mul, mul_neg, mul_assoc]

theorem iota_star_of_even (φ ψ : C₀(ℝ, ℂ))
    (hev : φ ∈ negGrading.even ∨ ψ ∈ negGrading.even) :
    star (iota φ ψ) = iota (star φ) (star ψ) := by
  have hstar : star φ ∈ negGrading.even ∨ star ψ ∈ negGrading.even :=
    hev.imp star_mem_even star_mem_even
  ext q : 1
  simp only [iota_apply, ZeroAtInftyContinuousMap.star_apply, star_mul, ← calc_star]
  exact comm_of_even (star φ) (star ψ) q hstar

theorem iota_star_of_odd (φ ψ : C₀(ℝ, ℂ))
    (hφ : φ ∈ negGrading.odd) (hψ : ψ ∈ negGrading.odd) :
    star (iota φ ψ) = -iota (star φ) (star ψ) := by
  ext q : 1
  simp only [iota_apply, ZeroAtInftyContinuousMap.neg_apply,
    ZeroAtInftyContinuousMap.star_apply, star_mul, ← calc_star]
  exact anticomm_of_odd (star φ) (star ψ) q (star_mem_odd hφ) (star_mem_odd hψ)

end Comultiplication

section SchwartzModel

open Filter Topology
open scoped ComplexOrder ZeroAtInfty
open ZeroAtInftyContinuousMap
  (negGrading)

/-- Evaluation of an elementary tensor at `(a, b)`: the bilinear map `(φ, ψ) ↦ φ(a) ψ(b)`. -/
def evalBil (a b : ℝ) :
    C₀(ℝ, ℂ) →ₗ[ℂ] C₀(ℝ, ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun φ ψ => φ a * ψ b)
    (fun _ _ _ => add_mul _ _ _)
    (fun c φ ψ => by simp only [ZeroAtInftyContinuousMap.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ => mul_add _ _ _)
    (fun c φ ψ => by simp only [ZeroAtInftyContinuousMap.smul_apply, smul_eq_mul]; ring)

/-- An element of `s ⊙ s` whose associated function on `ℝ²` vanishes is zero. One writes it in
terms of a basis of the right-hand factor and compares coefficients. -/
theorem eq_zero_of_evalBil (ξ : C₀(ℝ, ℂ) ⊗[ℂ] C₀(ℝ, ℂ))
    (hξ : ∀ a b, TensorProduct.lift (evalBil a b) ξ = 0) :
    ξ = 0 := by
  classical
  let β := Module.Free.chooseBasis ℂ C₀(ℝ, ℂ)
  let Θ := TensorProduct.equivFinsuppOfBasisRight (M := C₀(ℝ, ℂ)) β
  have expand : ∀ c, Θ.symm c = c.sum fun k m => m ⊗ₜ β k := by
    intro c
    have hc := LinearMap.congr_fun
      (TensorProduct.equivFinsuppOfBasisRight_symm (M := C₀(ℝ, ℂ)) β) c
    rw [LinearEquiv.coe_coe] at hc
    rw [hc, Finsupp.lsum_apply]; rfl
  suffices hzero : Θ ξ = 0 by simpa using congrArg Θ.symm hzero
  ext k a
  -- the coefficients of `ξ`, evaluated at `a`
  let row : _ →₀ ℂ :=
    (Θ ξ).mapRange (fun m => m a) (ZeroAtInftyContinuousMap.zero_apply a)
  have hrow : Finsupp.linearCombination ℂ β row = 0 := by
    ext b
    let evb : C₀(ℝ, ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun φ => φ b
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have sum_eval : ∀ (S : Finset (Module.Free.ChooseBasisIndex ℂ C₀(ℝ, ℂ)))
        (G : Module.Free.ChooseBasisIndex ℂ C₀(ℝ, ℂ) → C₀(ℝ, ℂ)),
        (∑ i ∈ S, G i) b = ∑ i ∈ S, G i b := by
      intro S G
      have hsum := map_sum evb G S
      exact hsum
    have hab := hξ a b
    rw [← Θ.symm_apply_apply ξ, expand, map_finsuppSum] at hab
    simp only [TensorProduct.lift.tmul] at hab
    rw [Finsupp.sum] at hab
    rw [Finsupp.linearCombination_apply]; simp only [row]
    rw [Finsupp.sum_mapRange_index (by simp), Finsupp.sum, sum_eval]
    simpa [evalBil, mul_comm] using hab
  have hk := congrArg (· k) (β.linearIndependent.finsuppLinearCombination_injective
    (hrow.trans (map_zero _).symm))
  exact (Finsupp.mapRange_apply (hf := ZeroAtInftyContinuousMap.zero_apply a)).symm.trans hk

/-- For a matrix `a·1 + b σ₁ + c σ₂ + d σ₁σ₂`, the sum `a + b + c + d` as a linear function of
the matrix entries. -/
def coeffSum : M2 →ₗ[ℂ] ℂ where
  toFun A := (A 0 0 + A 1 1) / 2 + (A 0 0 - A 1 1) / (2 * Complex.I) + (A 1 0 + A 0 1) / 2 +
    (A 1 0 - A 0 1) / (2 * Complex.I)
  map_add' A B := by simp only [CStarMatrix.add_apply]; ring
  map_smul' r A := by simp only [CStarMatrix.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem coeffSum_mul (p q r s : ℂ) :
    coeffSum ((p • (1 : M2) + q • σ₁) * (r • (1 : M2) + s • σ₂)) =
      (p + q) * (r + s) := by
  simp only [σ₁, σ₂, coeffSum, AddHom.coe_mk, LinearMap.coe_mk, Fin.sum_univ_two,
    CStarMatrix.mul_apply, CStarMatrix.one_apply, CStarMatrix.smul_apply, CStarMatrix.add_apply]
  simp [CStarMatrix.ofMatrix_apply, Matrix.of_apply, Matrix.cons_val']
  field_simp
  ring

theorem evenPart_add_oddPart (φ : C₀(ℝ, ℂ)) (t : ℝ) :
    evenPart φ t + oddPart φ t = φ t := by
  unfold evenPart oddPart
  ring

theorem coeffSum_iota (φ ψ : C₀(ℝ, ℂ)) (q : ℝ × ℝ) :
    coeffSum (iota φ ψ q) = φ q.1 * ψ q.2 := by
  rw [iota_apply, calc_a₁, calc_a₂, coeffSum_mul]
  rw [evenPart_add_oddPart φ, evenPart_add_oddPart ψ]

/-- A copy of `C₀(ℝ², M₂(ℂ))` on which the C*-algebra structure is the only one visible. -/
def E2 : Type := C₀(ℝ × ℝ, M2)

instance :
    NonUnitalCStarAlgebra E2 :=
  inferInstanceAs (NonUnitalCStarAlgebra C₀(ℝ × ℝ, M2))

/-- The linear map `C₀(ℝ², M₂(ℂ)) → E2` which is the identity on elements. -/
def toE2 :
    C₀(ℝ × ℝ, M2) →ₗ[ℂ] E2 where
  toFun G := G
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- An element of `E2`, regarded again as a function in `C₀(ℝ², M₂(ℂ))`. -/
def ofE2 (G : E2) :
    C₀(ℝ × ℝ, M2) :=
  G

theorem toE2_mul (G H : C₀(ℝ × ℝ, M2)) :
    toE2 (G * H) = toE2 G * toE2 H :=
  rfl

theorem toE2_star (G : C₀(ℝ × ℝ, M2)) :
    toE2 (star G) = star (toE2 G) :=
  rfl

theorem toE2_neg (G : C₀(ℝ × ℝ, M2)) :
    toE2 (-G) = -toE2 G :=
  rfl

/-- The linear extension of `iota` to `s ⊙ s`, with values in `C₀(ℝ², M₂(ℂ))`. -/
def iotaT :
    C₀(ℝ, ℂ) ⊗[ℂ] C₀(ℝ, ℂ) →ₗ[ℂ] E2 :=
  toE2 ∘ₗ TensorProduct.lift iota

theorem iotaT_tmul (φ ψ : C₀(ℝ, ℂ)) :
    iotaT (φ ⊗ₜ ψ) = toE2 (iota φ ψ) :=
  congrArg toE2 (TensorProduct.lift.tmul (f' := iota) φ ψ)

theorem coeffSum_iotaT (ξ : C₀(ℝ, ℂ) ⊗[ℂ] C₀(ℝ, ℂ)) (q : ℝ × ℝ) :
    coeffSum (ofE2 (iotaT ξ) q) =
      TensorProduct.lift (evalBil q.1 q.2) ξ := by
  induction ξ using TensorProduct.induction_on with
  | zero =>
    rw [map_zero, map_zero]
    exact map_zero coeffSum
  | add u v hu hv =>
    rw [map_add, map_add, ← hu, ← hv]
    exact map_add coeffSum (ofE2 (iotaT u) q) (ofE2 (iotaT v) q)
  | tmul φ ψ =>
    rw [iotaT_tmul, TensorProduct.lift.tmul]
    exact coeffSum_iota φ ψ q

theorem iotaT_injective : Function.Injective iotaT := by
  refine (injective_iff_map_eq_zero _).2 fun ξ hξ => ?_
  refine eq_zero_of_evalBil ξ fun a b => ?_
  rw [← coeffSum_iotaT ξ (a, b), hξ]
  exact map_zero coeffSum

theorem iota_mem_range (φ ψ : C₀(ℝ, ℂ)) :
    toE2 (iota φ ψ) ∈ LinearMap.range iotaT :=
  ⟨φ ⊗ₜ ψ, iotaT_tmul φ ψ⟩

theorem iota_mul_iota_mem (φ ψ φ' ψ' : C₀(ℝ, ℂ)) :
    toE2 (iota φ ψ) * toE2 (iota φ' ψ') ∈ LinearMap.range iotaT := by
  -- split the two inner factors into their homogeneous parts
  rw [← evenProj_add_oddProj φ', ← evenProj_add_oddProj ψ]
  simp only [LinearMap.add_apply, map_add, add_mul, mul_add]
  refine add_mem ?_ ?_ <;> refine add_mem ?_ ?_
  all_goals try rw [← toE2_mul]
  all_goals first
    | (rw [iota_mul_of_even _ _ _ _ (Or.inl (evenProj_mem φ'))]; exact iota_mem_range _ _)
    | (rw [iota_mul_of_even _ _ _ _ (Or.inr (evenProj_mem ψ))]; exact iota_mem_range _ _)
    | (rw [iota_mul_of_odd _ _ _ _ (oddProj_mem φ') (oddProj_mem ψ), toE2_neg]
       refine neg_mem ?_
       exact iota_mem_range _ _)

theorem iotaT_mul_mem (ξ η : C₀(ℝ, ℂ) ⊗[ℂ] C₀(ℝ, ℂ)) :
    iotaT ξ * iotaT η ∈ LinearMap.range iotaT := by
  induction ξ using TensorProduct.induction_on with
  | zero =>
    rw [map_zero, zero_mul]
    exact zero_mem _
  | tmul φ ψ =>
    induction η using TensorProduct.induction_on with
    | zero =>
      rw [map_zero, mul_zero]
      exact zero_mem _
    | tmul φ' ψ' =>
      rw [iotaT_tmul, iotaT_tmul]
      exact iota_mul_iota_mem φ ψ φ' ψ'
    | add u v hu hv =>
      rw [map_add, mul_add]
      exact add_mem hu hv
  | add u v hu hv =>
    rw [map_add, add_mul]
    exact add_mem hu hv

theorem star_iota_mem (φ ψ : C₀(ℝ, ℂ)) :
    star (toE2 (iota φ ψ)) ∈ LinearMap.range iotaT := by
  -- again reduce to homogeneous elements
  rw [← evenProj_add_oddProj φ, ← evenProj_add_oddProj ψ]
  simp only [LinearMap.add_apply, map_add, star_add]
  refine add_mem ?_ ?_ <;> refine add_mem ?_ ?_
  all_goals try rw [← toE2_star]
  all_goals first
    | (rw [iota_star_of_even _ _ (Or.inl (evenProj_mem φ))]; exact iota_mem_range _ _)
    | (rw [iota_star_of_even _ _ (Or.inr (evenProj_mem ψ))]; exact iota_mem_range _ _)
    | (rw [iota_star_of_odd _ _ (oddProj_mem φ) (oddProj_mem ψ), toE2_neg]
       refine neg_mem ?_
       exact iota_mem_range _ _)

theorem star_iotaT_mem (ξ : C₀(ℝ, ℂ) ⊗[ℂ] C₀(ℝ, ℂ)) :
    star (iotaT ξ) ∈ LinearMap.range iotaT := by
  induction ξ using TensorProduct.induction_on with
  | zero =>
    rw [map_zero, star_zero]
    exact zero_mem _
  | tmul φ ψ =>
    rw [iotaT_tmul]
    exact star_iota_mem φ ψ
  | add u v hu hv =>
    rw [map_add, star_add]
    exact add_mem hu hv

/-- The image `ι(s ⊙ s)`, which is a `*`-subalgebra of `C₀(ℝ², M₂(ℂ))`. -/
def algTensor :
    NonUnitalStarSubalgebra ℂ E2 where
  carrier := LinearMap.range iotaT
  add_mem' := add_mem
  zero_mem' := zero_mem _
  mul_mem' := by
    rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    exact iotaT_mul_mem u v
  smul_mem' r _ hF := Submodule.smul_mem _ r hF
  star_mem' := by
    rintro _ ⟨u, rfl⟩
    exact star_iotaT_mem u

/-- The graded tensor product `s ⊗̂ s`, realised as the norm closure of `ι(s ⊙ s)` inside
`C₀(ℝ², M₂(ℂ))`. -/
def sTensor :
    NonUnitalStarSubalgebra ℂ E2 :=
  algTensor.topologicalClosure

instance :
    NonUnitalCStarAlgebra sTensor :=
  NonUnitalStarSubalgebra.nonUnitalCStarAlgebra
    _ (h_closed := algTensor.isClosed_topologicalClosure)

theorem iotaT_mem (ξ : C₀(ℝ, ℂ) ⊗[ℂ] C₀(ℝ, ℂ)) :
    (iotaT ξ : E2) ∈ sTensor :=
  NonUnitalStarSubalgebra.le_topologicalClosure _ ⟨ξ, rfl⟩

/-- The map `ι` with its codomain restricted to `s ⊗̂ s`. -/
def iotaD :
    C₀(ℝ, ℂ) ⊗[ℂ] C₀(ℝ, ℂ) →ₗ[ℂ] sTensor where
  toFun u := ⟨iotaT u, iotaT_mem u⟩
  map_add' u v := Subtype.ext (map_add iotaT u v)
  map_smul' r u := Subtype.ext (map_smul iotaT r u)

theorem coe_iotaD (ξ : C₀(ℝ, ℂ) ⊗[ℂ] C₀(ℝ, ℂ)) :
    ((iotaD ξ : sTensor) : E2) = iotaT ξ :=
  rfl

theorem iotaD_injective : Function.Injective iotaD := by
  intro u v huv
  exact iotaT_injective (congrArg Subtype.val huv)

theorem iotaD_dense :
    Dense (Set.range iotaD) := by
  have hsub : (LinearMap.range iotaT : Set E2) ⊆ (↑) '' Set.range iotaD := by
    rintro _ ⟨u, rfl⟩
    exact ⟨iotaD u, ⟨u, rfl⟩, rfl⟩
  rw [Subtype.dense_iff]
  intro G hG
  refine closure_mono hsub ?_
  exact hG

/-- Precomposition with `p ↦ -p`, as a `*`-automorphism of `C₀(ℝ², M₂(ℂ))`. -/
def negE2 : E2 ≃⋆ₐ[ℂ] E2 where
  toFun G := toE2 ((ofE2 G).comp (Homeomorph.neg (ℝ × ℝ)).toCocompactMap)
  invFun G := toE2 ((ofE2 G).comp (Homeomorph.neg (ℝ × ℝ)).toCocompactMap)
  left_inv G := ZeroAtInftyContinuousMap.ext fun q => congrArg (ofE2 G) (neg_neg q)
  right_inv G := ZeroAtInftyContinuousMap.ext fun q => congrArg (ofE2 G) (neg_neg q)
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_star' _ := rfl
  map_smul' _ _ := rfl

theorem negE2_negE2 (G : E2) :
    negE2 (negE2 G) = G :=
  ZeroAtInftyContinuousMap.ext fun q => congrArg (ofE2 G) (neg_neg q)

theorem calc_negGrading (φ : C₀(ℝ, ℂ)) {τ : M2}
    (hτ : IsSelfAdjoint τ) :
    cfc (lift (negGrading φ)) τ = cfc (lift φ) (-τ) := by
  have hlift : lift (negGrading φ) = fun z => lift φ (-z) := by
    funext z
    simp [lift, negGrading_apply]
  rw [hlift]
  exact cfc_comp_neg (f := lift φ) (a := τ) (continuous_lift φ).continuousOn hτ.isStarNormal

theorem negE2_iota (φ ψ : C₀(ℝ, ℂ)) :
    negE2 (toE2 (iota φ ψ)) =
      toE2 (iota (negGrading φ) (negGrading ψ)) := by
  refine congrArg toE2 (ZeroAtInftyContinuousMap.ext fun q => ?_)
  show iota φ ψ (-q) = iota (negGrading φ) (negGrading ψ) q
  have flip₁ : a₁ (-q) = -a₁ q := by simp [a₁, neg_smul]
  have flip₂ : a₂ (-q) = -a₂ q := by simp [a₂, neg_smul]
  rw [iota_apply, iota_apply, calc_negGrading φ (a₁_sa q), calc_negGrading ψ (a₂_sa q),
    flip₁, flip₂]

theorem negE2_iotaT_mem (ξ : C₀(ℝ, ℂ) ⊗[ℂ] C₀(ℝ, ℂ)) :
    negE2 (iotaT ξ) ∈ LinearMap.range iotaT := by
  induction ξ using TensorProduct.induction_on with
  | zero =>
    rw [map_zero, map_zero]
    exact zero_mem _
  | tmul φ ψ =>
    rw [iotaT_tmul, negE2_iota]
    exact iota_mem_range _ _
  | add u v hu hv =>
    rw [map_add, map_add]
    exact add_mem hu hv

theorem continuous_negE2 : Continuous negE2 := by
  refine AddMonoidHomClass.continuous_of_bound negE2 1 fun G => ?_
  rw [one_mul]
  show ‖(ofE2 G).comp (Homeomorph.neg (ℝ × ℝ)).toCocompactMap‖ ≤ ‖ofE2 G‖
  iterate 2 rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun q =>
    (ofE2 G).toBCF.norm_coe_le_norm (-q)

theorem negE2_mem {G : E2} (hG : G ∈ sTensor) :
    negE2 G ∈ sTensor :=
  map_mem_closure continuous_negE2 hG fun _ ⟨u, hu⟩ => hu ▸ negE2_iotaT_mem u

/-- Reflection `F ↦ F(-·)` restricted to `s ⊗̂ s`; this is its grading automorphism. -/
def negD :
    sTensor ≃⋆ₐ[ℂ] sTensor where
  toFun F := ⟨negE2 (F : E2), negE2_mem F.2⟩
  invFun F := ⟨negE2 (F : E2), negE2_mem F.2⟩
  left_inv F := Subtype.ext (negE2_negE2 (F : E2))
  right_inv F := Subtype.ext (negE2_negE2 (F : E2))
  map_mul' F G := Subtype.ext (map_mul negE2 (F : E2) (G : E2))
  map_add' F G := Subtype.ext (map_add negE2 (F : E2) (G : E2))
  map_star' F := Subtype.ext (map_star negE2 (F : E2))
  map_smul' z F := Subtype.ext (map_smul negE2 z (F : E2))

/-- `s ⊗̂ s` with its grading `δ`, which satisfies `δ(ι(a ⊗ b)) = ι(α a ⊗ α b)`. -/
def gradD : CStarAlgebra.Grading sTensor := ⟨negD, fun F => Subtype.ext (negE2_negE2 (F : E2))⟩

/-- The triple `(s ⊗̂ s, δ, ι)` satisfies the axioms of a graded tensor product of two copies
of `s`. -/
theorem isGradedTensorProduct_sTensor : CStarAlgebra.IsGradedTensorProduct
    negGrading negGrading gradD iotaD where
  injective := iotaD_injective
  dense_range := iotaD_dense
  grading_tmul φ ψ := by
    refine Subtype.ext ?_
    change negE2 (iotaT _) = iotaT _
    rw [iotaT_tmul φ ψ, negE2_iota, iotaT_tmul]
  star_tmul_of_even f g hfg := by
    refine Subtype.ext ?_
    change star (iotaT _) = iotaT _
    rw [iotaT_tmul, iotaT_tmul, ← toE2_star, iota_star_of_even _ _ hfg]
  star_tmul_of_odd f hf g hg := by
    refine Subtype.ext ?_
    change star (iotaT _) = -iotaT _
    rw [iotaT_tmul, iotaT_tmul, ← toE2_star, iota_star_of_odd _ _ hf hg, toE2_neg]
  mul_tmul_of_even f f' g g' hfg := by
    refine Subtype.ext ?_
    change iotaT _ * iotaT _ = iotaT _
    rw [iotaT_tmul, iotaT_tmul, iotaT_tmul, ← toE2_mul, iota_mul_of_even _ _ _ _ hfg]
  mul_tmul_of_odd f f' g g' hf hg := by
    refine Subtype.ext ?_
    change iotaT _ * iotaT _ = -iotaT _
    rw [iotaT_tmul, iotaT_tmul, iotaT_tmul, ← toE2_mul, iota_mul_of_odd _ _ _ _ hf hg, toE2_neg]

theorem tendsto_sq_cocompact : Tendsto (fun t : ℝ => t ^ 2) (cocompact ℝ) atTop := by
  refine Tendsto.congr (fun t => ?_)
    ((tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cocompact_atTop)
  simp [Real.norm_eq_abs, sq_abs]

theorem tendsto_gauss : Tendsto (fun t : ℝ => Real.exp (-t ^ 2)) (cocompact ℝ) (𝓝 0) := by
  have hneg : Tendsto (fun t : ℝ => -t ^ 2) (cocompact ℝ) atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_sq_cocompact
  exact Real.tendsto_exp_atBot.comp hneg

/-- The even generator `u₊(t) = e^{-t²}` of `s`. -/
def uPlus : C₀(ℝ, ℂ) where
  toFun x := (Real.exp (-x ^ 2) : ℂ)
  continuous_toFun := by fun_prop
  zero_at_infty' := by
    have hlim := (Complex.continuous_ofReal.tendsto 0).comp tendsto_gauss
    rw [Complex.ofReal_zero] at hlim
    exact hlim

/-- The odd generator `u₋(t) = t e^{-t²}` of `s`. -/
def uMinus : C₀(ℝ, ℂ) where
  toFun x := (x * Real.exp (-x ^ 2) : ℂ)
  continuous_toFun := by fun_prop
  zero_at_infty' := by
    -- dominate `|x| e^{-x²}` by `(1 + x²) e^{-x²}`
    have hbound := tendsto_gauss.add
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp tendsto_sq_cocompact)
    rw [add_zero] at hbound
    refine squeeze_zero_norm (fun x => ?_) hbound
    have hx : |x| ≤ 1 + x ^ 2 := by
      nlinarith [sq_nonneg (|x| - 1), abs_nonneg x, sq_abs x]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    simp only [pow_one, Function.comp_apply]
    nlinarith [mul_le_mul_of_nonneg_right hx (Real.exp_pos (-x ^ 2)).le]

theorem uPlus_apply (x : ℝ) :
    uPlus x = Real.exp (-x ^ 2) :=
  rfl

theorem uMinus_apply (x : ℝ) :
    uMinus x = x * Real.exp (-x ^ 2) :=
  rfl

/-- The embedding of `s` in `C(ℝ⁺, ℂ)`, where `ℝ⁺` is the one-point compactification: `φ` is
given the value `0` at `∞`. -/
def toOnePoint (φ : C₀(ℝ, ℂ)) :
    C(OnePoint ℝ, ℂ) :=
  OnePoint.continuousMapMk (φ : C(ℝ, ℂ)) 0 <| by
    rw [Filter.coclosedCompact_eq_cocompact]
    exact φ.zero_at_infty'

theorem toOnePoint_coe (φ : C₀(ℝ, ℂ)) (x : ℝ) :
    toOnePoint φ x = φ x :=
  rfl

theorem toOnePoint_infty (φ : C₀(ℝ, ℂ)) :
    toOnePoint φ OnePoint.infty = 0 :=
  rfl

/-- Adjoining the constants to `B` gives a unital `*`-subalgebra `ℂ + B` of `C(ℝ⁺, ℂ)`. -/
def unitize (B : NonUnitalStarSubalgebra ℂ C₀(ℝ, ℂ)) :
    StarSubalgebra ℂ C(OnePoint ℝ, ℂ) where
  carrier := {G | ∃ z : ℂ, ∃ f ∈ B, G = algebraMap ℂ _ z + toOnePoint f}
  mul_mem' := by
    rintro _ _ ⟨z, f, hf, rfl⟩ ⟨w, g, hg, rfl⟩
    have hmem : z • g + w • f + f * g ∈ B :=
      add_mem (add_mem (SMulMemClass.smul_mem z hg) (SMulMemClass.smul_mem w hf))
        (B.mul_mem hf hg)
    refine ⟨z * w, z • g + w • f + f * g, hmem, ?_⟩
    ext q
    induction q using OnePoint.rec <;> simp [toOnePoint_coe, toOnePoint_infty]
    ring
  add_mem' := by
    rintro _ _ ⟨z, f, hf, rfl⟩ ⟨w, g, hg, rfl⟩
    refine ⟨z + w, f + g, B.add_mem hf hg, ?_⟩
    ext q
    induction q using OnePoint.rec <;> simp [toOnePoint_coe, toOnePoint_infty]
    ring
  algebraMap_mem' z := by
    refine ⟨z, 0, B.zero_mem, ?_⟩
    ext q
    induction q using OnePoint.rec <;> simp [toOnePoint_coe, toOnePoint_infty]
  star_mem' := by
    rintro _ ⟨z, f, hf, rfl⟩
    refine ⟨star z, star f, star_mem hf, ?_⟩
    ext q
    induction q using OnePoint.rec <;> simp [toOnePoint_coe, toOnePoint_infty]

/-- The Stone–Weierstrass theorem in the form needed for `s`: the only closed `*`-subalgebra of
`C₀(ℝ, ℂ)` that contains both `u₊` and `u₋` is the whole algebra. -/
theorem mem_of_uPlus_uMinus (B : NonUnitalStarSubalgebra ℂ C₀(ℝ, ℂ))
    (hB : IsClosed (B : Set C₀(ℝ, ℂ)))
    (hplus : uPlus ∈ B) (hminus : uMinus ∈ B) (φ : C₀(ℝ, ℂ)) :
    φ ∈ B := by
  have hne : ∀ t : ℝ, uPlus t ≠ 0 := fun t => by
    rw [uPlus_apply]
    exact Complex.ofReal_ne_zero.2 (Real.exp_ne_zero _)
  let W := StarAlgebra.adjoin ℂ {toOnePoint uPlus, toOnePoint uMinus}
  have hWplus : toOnePoint uPlus ∈ W :=
    StarAlgebra.subset_adjoin ℂ _ (Set.mem_insert _ _)
  have hWminus : toOnePoint uMinus ∈ W := StarAlgebra.subset_adjoin ℂ _
    (Set.mem_insert_of_mem _ rfl)
  have hWB : W ≤ unitize B := StarAlgebra.adjoin_le (by
    rintro _ (rfl | rfl)
    · exact ⟨0, uPlus, hplus, by simp⟩
    · exact ⟨0, uMinus, hminus, by simp⟩)
  -- `u₊` separates `∞` from `ℝ`; points of `ℝ` with equal `u₊` are separated by `u₋`
  have hpoints : W.SeparatesPoints := by
    intro m n hmn
    induction m using OnePoint.rec with
    | infty =>
      induction n using OnePoint.rec with
      | infty => exact absurd rfl hmn
      | coe t =>
        refine ⟨_, ⟨_, hWplus, rfl⟩, ?_⟩
        exact fun heq => hne t heq.symm
    | coe s =>
      induction n using OnePoint.rec with
      | infty =>
        refine ⟨_, ⟨_, hWplus, rfl⟩, ?_⟩
        exact fun heq => hne s heq
      | coe t =>
        have hst : s ≠ t := by
          rintro rfl
          exact hmn rfl
        by_cases he : uPlus s = uPlus t
        · refine ⟨_, ⟨_, hWminus, rfl⟩, ?_⟩
          intro heq
          have heq' : uMinus s = uMinus t := heq
          rw [uMinus_apply, uMinus_apply, ← uPlus_apply, ← uPlus_apply, he] at heq'
          exact hst (Complex.ofReal_injective (mul_right_cancel₀ (hne t) heq'))
        · exact ⟨_, ⟨_, hWplus, rfl⟩, he⟩
  have htop :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints W hpoints
  have hφW : toOnePoint φ ∈ closure (W : Set C(OnePoint ℝ, ℂ)) := by
    rw [← StarSubalgebra.topologicalClosure_coe, htop]
    trivial
  suffices hmem : φ ∈ closure (B : Set C₀(ℝ, ℂ)) by rwa [hB.closure_eq] at hmem
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨F, hF, hdist⟩ := Metric.mem_closure_iff.1 hφW (ε / 2) (half_pos hε)
  obtain ⟨w, ψ, hψ, rfl⟩ := hWB hF
  refine ⟨ψ, hψ, ?_⟩
  -- evaluation at `∞` controls the constant term
  have hw : ‖w‖ ≤ dist (toOnePoint φ) (algebraMap ℂ _ w + toOnePoint ψ) := by
    have hinf := ContinuousMap.dist_apply_le_dist (f := toOnePoint φ)
      (g := algebraMap ℂ _ w + toOnePoint ψ) OnePoint.infty
    simpa [toOnePoint_infty] using hinf
  have hlt : 2 * dist (toOnePoint φ) (algebraMap ℂ _ w + toOnePoint ψ) < ε := by linarith
  have hbcf : dist φ.toBCF ψ.toBCF < ε := by
    refine lt_of_le_of_lt
      ((BoundedContinuousFunction.dist_le (by positivity)).2 fun x => ?_) hlt
    have hx := ContinuousMap.dist_apply_le_dist (f := toOnePoint φ)
      (g := algebraMap ℂ _ w + toOnePoint ψ) (x : OnePoint ℝ)
    have hconst : (algebraMap ℂ C(OnePoint ℝ, ℂ) w) (x : OnePoint ℝ) = w := by simp
    simp only [toOnePoint_coe, ContinuousMap.add_apply, hconst] at hx
    change dist (φ x) (ψ x) ≤ _
    rw [dist_eq_norm] at hx ⊢
    have hsplit : φ x - ψ x = (φ x - (w + ψ x)) + w := by ring
    rw [hsplit]
    exact (norm_add_le _ _).trans (by linarith)
  rwa [ZeroAtInftyContinuousMap.dist_toBCF_eq_dist] at hbcf

theorem delta_apply (φ : C₀(ℝ, ℂ)) (q : ℝ × ℝ) :
    delta φ q = cfc (lift φ) (mσ q) :=
  rfl

theorem delta_gauss (φ : C₀(ℝ, ℂ))
    (hφ : ∀ x, φ x = Real.exp (-x ^ 2)) :
    delta φ = iota φ φ := by
  refine ZeroAtInftyContinuousMap.ext fun q => ?_
  rw [delta_apply, iota_apply]
  rw [calc_gauss (mσ_sa q) (mσ_sq' q) φ hφ, calc_gauss (a₁_sa q) (a₁_sq' q) φ hφ,
    calc_gauss (a₂_sa q) (a₂_sq' q) φ hφ]
  rw [← map_mul, ← Complex.ofReal_mul, ← Real.exp_add, neg_add]

theorem delta_odd (φ ψ : C₀(ℝ, ℂ))
    (hφ : ∀ x, φ x = Real.exp (-x ^ 2)) (hψ : ∀ x, ψ x = x * Real.exp (-x ^ 2)) :
    delta ψ = iota ψ φ + iota φ ψ := by
  refine ZeroAtInftyContinuousMap.ext fun q => ?_
  -- the scalar `e^{-x²}` is central in `M₂(ℂ)`
  have hcentral : algebraMap ℂ M2 (Real.exp (-q.1 ^ 2) : ℂ) * a₂ q =
      a₂ q * algebraMap ℂ M2 (Real.exp (-q.1 ^ 2) : ℂ) :=
    Algebra.commutes _ _
  rw [ZeroAtInftyContinuousMap.add_apply, delta_apply]
  rw [iota_apply, iota_apply, calc_odd (mσ_sa q) (mσ_sq' q) ψ hψ,
    calc_odd (a₁_sa q) (a₁_sq' q) ψ hψ, calc_odd (a₂_sa q) (a₂_sq' q) ψ hψ,
    calc_gauss (a₁_sa q) (a₁_sq' q) φ hφ, calc_gauss (a₂_sa q) (a₂_sq' q) φ hφ]
  rw [neg_add, Real.exp_add, Complex.ofReal_mul, map_mul, mσ]
  rw [← mul_assoc (algebraMap ℂ M2 _) (a₂ q), hcentral]
  simp only [add_mul, mul_assoc]

/-- The `*`-homomorphism `Δ`, with values in all of `C₀(ℝ², M₂(ℂ))`. -/
def deltaE :
    C₀(ℝ, ℂ) →⋆ₙₐ[ℂ] E2 where
  toFun φ := toE2 (delta φ)
  map_smul' r φ := congrArg toE2 (map_smul delta r φ)
  map_zero' := (congrArg toE2 (map_zero delta)).trans (map_zero toE2)
  map_add' φ ψ := congrArg toE2 (map_add delta φ ψ)
  map_mul' φ ψ := congrArg toE2 (map_mul delta φ ψ)
  map_star' φ := congrArg toE2 (map_star delta φ)

theorem continuous_deltaE : Continuous deltaE := by
  refine AddMonoidHomClass.continuous_of_bound deltaE 1 fun φ => ?_
  change ‖delta φ‖ ≤ 1 * ‖φ‖
  rw [one_mul, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun q => norm_calc_le_norm φ

theorem deltaE_mem (φ : C₀(ℝ, ℂ)) :
    deltaE φ ∈ sTensor := by
  have hplus : deltaE uPlus ∈ sTensor := by
    have hmem := iotaT_mem (uPlus ⊗ₜ uPlus)
    rw [iotaT_tmul, ← delta_gauss uPlus uPlus_apply] at hmem
    exact hmem
  have hminus : deltaE uMinus ∈ sTensor := by
    change toE2 (delta uMinus) ∈ sTensor
    rw [delta_odd uPlus uMinus uPlus_apply uMinus_apply, map_add]
    rw [← iotaT_tmul, ← iotaT_tmul]
    exact add_mem (iotaT_mem (uMinus ⊗ₜ uPlus)) (iotaT_mem (uPlus ⊗ₜ uMinus))
  let R := NonUnitalStarSubalgebra.comap deltaE sTensor
  have hclosed : IsClosed (sTensor : Set E2) := algTensor.isClosed_topologicalClosure
  have hR : IsClosed (R : Set C₀(ℝ, ℂ)) := hclosed.preimage continuous_deltaE
  exact mem_of_uPlus_uMinus R hR hplus hminus φ

/-- `Δ : s → s ⊗̂ s`, the comultiplication, given by `Δ h = h(x σ₁ + y σ₂)`. -/
def deltaD :
    C₀(ℝ, ℂ) →⋆ₙₐ[ℂ] sTensor :=
  NonUnitalStarAlgHom.codRestrict
    deltaE sTensor deltaE_mem

theorem coe_deltaD (φ : C₀(ℝ, ℂ)) :
    ((deltaD φ : sTensor) : E2) = toE2 (delta φ) :=
  rfl

/-- **Comultiplication of `s`** (Schwede §6.4). The model of `s ⊗̂ s` is the closure in
`C₀(ℝ², M₂(ℂ))` of the image of `f ⊗ g ↦ f(x σ₁) g(y σ₂)`, its grading is `F ↦ F(-·)`, and the
comultiplication is `Δ h = h(x σ₁ + y σ₂)`. -/
def schwartzComultiplication : ZeroAtInftyContinuousMap.SchwartzComultiplication
    sTensor gradD iotaD where
  isGradedTensorProduct :=
    isGradedTensorProduct_sTensor
  toStarHom := deltaD
  isGradedHom φ := Subtype.ext <| by
    change toE2 (delta (negGrading φ)) = negE2 (toE2 (delta φ))
    refine congrArg toE2 (ZeroAtInftyContinuousMap.ext fun q => ?_)
    change cfc (lift (negGrading φ)) (mσ q) = cfc (lift φ) (mσ (-q))
    have hflip : mσ (-q) = -mσ q := by
      simp only [mσ, a₁, a₂, neg_smul, neg_add, Complex.ofReal_neg, Prod.fst_neg, Prod.snd_neg]
    rw [calc_negGrading φ (mσ_sa q), hflip]
  map_uPlus v hv := Subtype.ext <| by
    change toE2 (delta v) = iotaT (v ⊗ₜ v)
    rw [delta_gauss v hv, iotaT_tmul]
  map_uMinus v v' hv hv' := Subtype.ext <| by
    change toE2 (delta v') = iotaT (v' ⊗ₜ v) + iotaT (v ⊗ₜ v')
    rw [delta_odd v v' hv hv', map_add, iotaT_tmul, iotaT_tmul]

end SchwartzModel

end HT.Witnesses.AlgebraicTopology.KTheory.Global.Clifford
