import Canon.Geometry.Manifold.Hermitian.Basic
import Canon.Geometry.Manifold.Complex.SymmetricDomain
import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Topology.Instances.Discrete

open Bundle Manifold ComplexManifold ComplexConjugate
open scoped Manifold ContDiff

namespace Manifold.Hermitian.Sanity

noncomputable section

/-- The model space `ℝ⁰` of `0`-dimensional manifolds. -/
abbrev E₀ : Type := Fin 0 → ℝ

/-- The group `G` with the discrete topology. -/
def Disc (G : Type) : Type := G

/-- The group structure of `Disc G`. -/
instance (G : Type) [Group G] : Group (Disc G) := inferInstanceAs (Group G)

/-- The discrete topology on `Disc G`. -/
instance (G : Type) : TopologicalSpace (Disc G) := ⊥

/-- `Disc G` is discrete. -/
instance (G : Type) : DiscreteTopology (Disc G) := ⟨rfl⟩

/-- The charts of the discrete space `Disc G` onto `ℝ⁰`. -/
instance (G : Type) : ChartedSpace E₀ (Disc G) := ChartedSpace.ofDiscreteTopology

/-- A discrete group is a `0`-dimensional Lie group in Mathlib's sense. -/
instance (G : Type) [Group G] : LieGroup 𝓘(ℝ, E₀) ∞ (Disc G) :=
  { (IsManifold.of_discreteTopology ∞ : IsManifold 𝓘(ℝ, E₀) ∞ (Disc G)) with
    contMDiff_mul := contMDiff_of_discreteTopology
    contMDiff_inv := contMDiff_of_discreteTopology }

/-- A countable discrete group is a real Lie group. -/
theorem realLieGroup_disc (G : Type) [Group G] [Countable G] : RealLieGroup 𝓘(ℝ, E₀) (Disc G) :=
  haveI : Countable (Disc G) := ‹Countable G›
  { toLieGroup := inferInstance
    t2Space := inferInstance
    secondCountableTopology := inferInstance }

/-- The dihedral group of order `6`, discrete, is a real Lie group of dimension `0`. -/
instance realLieGroup_dihedral : RealLieGroup 𝓘(ℝ, E₀) (Disc (DihedralGroup 3)) :=
  realLieGroup_disc _

/-- The trivial group is a real Lie group of dimension `0`. -/
instance realLieGroup_trivial : RealLieGroup 𝓘(ℝ, E₀) (Disc Unit) := realLieGroup_disc _

/-- The discrete real line is a Lie group in Mathlib's sense but not a real Lie group: it has
no countable basis. -/
theorem not_realLieGroup_discreteReal :
    LieGroup 𝓘(ℝ, E₀) ∞ (Disc (Multiplicative ℝ)) ∧
      ¬ RealLieGroup 𝓘(ℝ, E₀) (Disc (Multiplicative ℝ)) := by
  refine ⟨inferInstance, fun h ↦ ?_⟩
  have := h.secondCountableTopology
  have hc : Countable (Disc (Multiplicative ℝ)) :=
    TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  exact Cardinal.not_countable_real (@Set.countable_univ ℝ hc)

/-- A Lie algebra with one element is semisimple. -/
theorem isSemisimple_of_subsingleton (L : Type*) {_ : LieRing L} {_ : LieAlgebra ℝ L}
    [Subsingleton L] :
    LieAlgebra.IsSemisimple ℝ L := by
  have hbot : ∀ J : LieIdeal ℝ L, J = ⊥ := fun J ↦
    (LieSubmodule.eq_bot_iff (N := J)).2 fun x _ ↦ Subsingleton.elim x 0
  have hat : {J : LieIdeal ℝ L | IsAtom J} = ∅ :=
    Set.eq_empty_of_forall_notMem fun J hJ ↦ hJ.1 (hbot J)
  exact
    { sSup_atoms_eq_top := by rw [hat, sSup_empty]; exact (hbot ⊤).symm
      sSupIndep_isAtom := by rw [hat]; exact sSupIndep_empty
      non_abelian_of_isAtom := fun J hJ ↦ (hJ.1 (hbot J)).elim }

/-- The trivial group is an adjoint Lie group. -/
theorem isAdjointLieGroup_trivial : IsAdjointLieGroup 𝓘(ℝ, E₀) (Disc Unit) := by
  have : Subsingleton (Disc Unit) := inferInstanceAs (Subsingleton Unit)
  have : Subsingleton (GroupLieAlgebra 𝓘(ℝ, E₀) (Disc Unit)) := inferInstanceAs (Subsingleton E₀)
  unfold IsAdjointLieGroup
  refine ⟨?_, isSemisimple_of_subsingleton _, Subgroup.eq_bot_of_subsingleton _⟩
  exact { isPreconnected_univ := Set.subsingleton_of_subsingleton.isPreconnected
          toNonempty := ⟨()⟩ }

/-- The discrete dihedral group of order `6` has trivial centre, but it is not adjoint: it is not
connected. -/
theorem not_isAdjointLieGroup_dihedral :
    Subgroup.center (DihedralGroup 3) = ⊥ ∧
      ¬ IsAdjointLieGroup 𝓘(ℝ, E₀) (Disc (DihedralGroup 3)) := by
  refine ⟨DihedralGroup.center_eq_bot_of_odd_ne_one ⟨1, rfl⟩ (by decide), ?_⟩
  rintro ⟨hc, -, -⟩
  have hs := (isPreconnected_univ (α := Disc (DihedralGroup 3))).subsingleton
  exact absurd (hs (Set.mem_univ (α := Disc (DihedralGroup 3)) (DihedralGroup.r 1))
    (Set.mem_univ (α := Disc (DihedralGroup 3)) 1))
    (by decide : (DihedralGroup.r 1 : DihedralGroup 3) ≠ 1)

/-- A real Lie algebra of dimension `1` is abelian and nonzero, so it is not semisimple. -/
theorem not_isSemisimple_of_finrank_eq_one (L : Type*) {_ : LieRing L} {_ : LieAlgebra ℝ L}
    (h : Module.finrank ℝ L = 1) : ¬ LieAlgebra.IsSemisimple ℝ L := by
  intro hs
  have hab : IsLieAbelian L := by
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨v, -, hv⟩ := finrank_eq_one_iff'.1 h
    obtain ⟨a, rfl⟩ := hv x
    obtain ⟨b, rfl⟩ := hv y
    rw [smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
  have := LieAlgebra.subsingleton_of_hasTrivialRadical_lie_abelian (R := ℝ) (L := L)
  rw [Module.finrank_zero_of_subsingleton] at h
  exact zero_ne_one h

instance realLieGroup_circle : RealLieGroup (𝓡 1) Circle where
  toLieGroup := LieGroup.of_le (m := ∞) (n := ω) le_top
  t2Space := inferInstance
  secondCountableTopology := inferInstance

/-- The circle group `S¹` is connected, but it is not adjoint: its Lie algebra has dimension `1`,
so it is abelian and nonzero, hence not semisimple. -/
theorem not_isAdjointLieGroup_circle : ¬ IsAdjointLieGroup (𝓡 1) Circle := by
  rintro ⟨-, hs, -⟩
  exact not_isSemisimple_of_finrank_eq_one _ (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)) hs

/-- For the standard hermitian form `(u|v) = u v̄` on `ℂ` (Mathlib's `⟪v, u⟫`), `φ(1, 1) = 1` and
`ψ(1, i) = 1`, since `(1|i) = -i = φ - iψ`. -/
theorem hermitianParts_standard :
    LinearMap.hermitianRealPart (innerₛₗ ℂ (E := ℂ)) 1 1 = 1 ∧
      LinearMap.hermitianImagPart (innerₛₗ ℂ (E := ℂ)) 1 Complex.I = 1 := by
  simp [LinearMap.hermitianRealPart, LinearMap.hermitianImagPart, RCLike.inner_apply]

/-- For a hermitian form, `ψ` is alternating and `φ` is symmetric. -/
theorem hermitianParts_of_isSymm {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hB : B.IsSymm) (u v : V) :
    B.hermitianImagPart u u = 0 ∧ B.hermitianRealPart u v = B.hermitianRealPart v u := by
  refine ⟨?_, ?_⟩
  · have h1 : -(B u u).im = (B u u).im := by simpa using congrArg Complex.im (hB.eq u u)
    simp only [LinearMap.hermitianImagPart, LinearMap.mk₂_apply]
    linarith
  · simpa [LinearMap.hermitianRealPart] using (congrArg Complex.re (hB.eq u v)).symm

/-- Milne's relations `φ(u, v) = ψ(u, Jv)` and `ψ(u, v) = -φ(u, Jv)`, `J` multiplication by `i`. -/
theorem hermitianParts_J {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (u v : V) :
    B.hermitianRealPart u v = B.hermitianImagPart u (Complex.I • v) ∧
      B.hermitianImagPart u v = -B.hermitianRealPart u (Complex.I • v) := by
  simp only [LinearMap.hermitianRealPart, LinearMap.hermitianImagPart, LinearMap.mk₂_apply,
    LinearMap.map_smulₛₗ₂, Complex.conj_I, smul_eq_mul]
  constructor <;> simp [Complex.mul_re, Complex.mul_im]

/-- `⟪uv, uw⟫_ℝ = ⟪v, w⟫_ℝ` on `ℂ` when `|u| = 1`. -/
theorem inner_mul_mul (u v w : ℂ) (hu : u * conj u = 1) :
    inner ℝ (u * v) (u * w) = inner ℝ v w := by
  rw [Complex.inner, Complex.inner, map_mul]
  congr 1
  linear_combination (w * conj v) * hu

/-- A constant `ℝ`-linear `A` with `A ∘ A = -1`, as a complex structure on `Tℂ`. -/
def constCS (A : ℂ →ₗ[ℝ] ℂ) (hA : ∀ v, A (A v) = -v) :
    ComplexStructure ℂ (fun x : ℂ ↦ TangentSpace 𝓘(ℝ, ℂ) x) where
  toFun _ := A
  toFun_toFun _ v := hA v
  continuous_totalSpace := by
    let e := tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)
    exact e.symm.continuous.comp
      ((continuous_id.prodMap A.continuous_of_finiteDimensional).comp e.continuous)

/-- The standard complex structure `J v = i v` on `Tℂ`. -/
def jStd : ComplexStructure ℂ (fun x : ℂ ↦ TangentSpace 𝓘(ℝ, ℂ) x) :=
  constCS (LinearMap.mulLeft ℝ Complex.I) fun v ↦ by simp [← mul_assoc]

/-- The `ℝ`-linear map `x + iy ↦ -2y + ix/2`, with square `-1`. -/
def jBadₗ : ℂ →ₗ[ℝ] ℂ where
  toFun z := ⟨-(2 * z.im), z.re / 2⟩
  map_add' z w := by
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im] <;> ring
  map_smul' r z := by
    apply Complex.ext <;>
      simp only [Complex.smul_re, Complex.smul_im, RingHom.id_apply, smul_eq_mul] <;> ring

/-- The complex structure `x + iy ↦ -2y + ix/2` on `Tℂ`, not orthogonal for the flat
metric. -/
def jBad : ComplexStructure ℂ (fun x : ℂ ↦ TangentSpace 𝓘(ℝ, ℂ) x) :=
  constCS jBadₗ fun z ↦ by
    apply Complex.ext <;>
      simp only [jBadₗ, LinearMap.coe_mk, AddHom.coe_mk, Complex.neg_re, Complex.neg_im] <;> ring

/-- The flat metric of `ℂ` is hermitian for the standard complex structure `J = i`. -/
theorem isHermitianMetric_jStd : IsHermitianMetric 𝓘(ℝ, ℂ) jStd :=
  fun _ v w ↦ inner_mul_mul Complex.I v w (by simp)

/-- The flat metric of `ℂ` is not hermitian for the complex structure `x + iy ↦ -2y + ix/2`. -/
theorem not_isHermitianMetric_jBad : ¬ IsHermitianMetric 𝓘(ℝ, ℂ) jBad := by
  intro h
  have h1 := h 0 (1 : ℂ) (1 : ℂ)
  change inner ℝ (jBadₗ 1) (jBadₗ 1) = inner ℝ (1 : ℂ) 1 at h1
  rw [Complex.inner, Complex.inner] at h1
  simp only [jBadₗ, LinearMap.coe_mk, AddHom.coe_mk, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, Complex.one_re, Complex.one_im] at h1
  norm_num at h1

/-- `ℂ` with its flat metric is a hermitian manifold. -/
instance isHermitianManifold_complex : IsHermitianManifold ℂ ℂ where
  toComplexManifold := { toIsManifold := inferInstance, toT2Space := inferInstance }
  toIsContMDiffRiemannianBundle := ⟨⟨(riemannianMetricVectorSpace ℂ).inner,
    (riemannianMetricVectorSpace ℂ).contMDiff.of_le le_top, fun _ _ _ ↦ rfl⟩⟩
  inner_I_smul _ v w := inner_mul_mul Complex.I v w (by simp)

/-- In a hermitian manifold `J` is skew-adjoint: `g(iv, w) = -g(v, iw)`. -/
theorem inner_I_smul_left_eq_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsHermitianManifold E M] (x : M) (v w : E) :
    (RiemannianBundle.g (E := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)).inner x (Complex.I • v : E) w =
      -(RiemannianBundle.g (E := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)).inner x v
        (Complex.I • w : E) := by
  have h := IsHermitianManifold.inner_I_smul (E := E) (M := M) x (Complex.I • v) w
  rw [smul_smul, Complex.I_mul_I, neg_one_smul] at h
  rw [← h]
  exact congrArg (fun f ↦ f (Complex.I • w : E))
    (map_neg ((RiemannianBundle.g (E := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)).inner x) v)

/-- The stretch `x + iy ↦ x + 2iy` of `ℂ`. -/
def stretchₗ : ℂ →ₗ[ℝ] ℂ where
  toFun z := ⟨z.re, 2 * z.im⟩
  map_add' z w := by
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im]
    ring
  map_smul' r z := by
    apply Complex.ext <;>
      simp only [Complex.smul_re, Complex.smul_im, RingHom.id_apply, smul_eq_mul]
    ring

/-- The inverse stretch `x + iy ↦ x + iy/2` of `ℂ`. -/
def stretchInvₗ : ℂ →ₗ[ℝ] ℂ where
  toFun z := ⟨z.re, z.im / 2⟩
  map_add' z w := by
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im]
    ring
  map_smul' r z := by
    apply Complex.ext <;>
      simp only [Complex.smul_re, Complex.smul_im, RingHom.id_apply, smul_eq_mul]
    ring

/-- The stretch as a continuous linear map. -/
noncomputable def stretch : ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap stretchₗ

/-- The stretched inner product `g(v, w) = ⟪Sv, Sw⟫_ℝ`. -/
noncomputable def stretchedForm : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := (innerSL ℝ).bilinearComp stretch stretch

/-- The constant stretched metric `(x₁ + iy₁)·(x₂ + iy₂) = x₁x₂ + 4y₁y₂` on `Tℂ`. -/
noncomputable def stretchedMetric : RiemannianMetric (fun x : ℂ ↦ TangentSpace 𝓘(ℝ, ℂ) x) where
  inner _ := stretchedForm
  symm _ v w := by
    show inner ℝ (stretch v) (stretch w) = inner ℝ (stretch w) (stretch v)
    exact real_inner_comm _ _
  pos _ v hv := by
    have hv' : (v : ℂ) ≠ 0 := hv
    show 0 < inner ℝ (stretch v) (stretch v)
    refine real_inner_self_pos.2 fun h ↦ hv' (Complex.ext ?_ ?_)
    · exact (by simpa [stretch, stretchₗ] using congrArg Complex.re h : v.re = 0)
    · exact (by simpa [stretch, stretchₗ] using congrArg Complex.im h : v.im = 0)
  continuousAt _ := (stretchedForm.continuous.clm_apply continuous_id).continuousAt
  isVonNBounded _ := by
    refine ((NormedSpace.isVonNBounded_ball ℝ ℂ 1).image
      (LinearMap.toContinuousLinearMap stretchInvₗ)).subset ?_
    intro v hv
    have h : inner ℝ (stretch v) (stretch v) < 1 := hv
    rw [real_inner_self_eq_norm_sq] at h
    refine ⟨stretch v, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right]
      nlinarith [norm_nonneg (stretch v)]
    · apply Complex.ext <;> simp [stretch, stretchₗ, stretchInvₗ]

/-- `ℂ` with the stretched metric `dx² + 4dy²` is not a hermitian manifold. -/
theorem not_isHermitianManifold_stretched :
    letI : RiemannianBundle (fun x : ℂ ↦ TangentSpace 𝓘(ℝ, ℂ) x) := ⟨stretchedMetric⟩
    ¬ IsHermitianManifold ℂ ℂ := by
  intro h
  have h1 := h.inner_I_smul 0 1 1
  change inner ℝ (stretch (Complex.I • (1 : ℂ))) (stretch (Complex.I • (1 : ℂ))) =
    inner ℝ (stretch 1) (stretch 1) at h1
  rw [Complex.inner, Complex.inner] at h1
  simp only [stretch, LinearMap.coe_toContinuousLinearMap', stretchₗ, LinearMap.coe_mk,
    AddHom.coe_mk, smul_eq_mul, mul_one, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im] at h1
  norm_num at h1

/-- The affine permutation `z ↦ uz + b` of `ℂ`, `u ≠ 0`. -/
noncomputable def affinePerm (u b : ℂ) (hu : u ≠ 0) : Equiv.Perm ℂ where
  toFun z := u * z + b
  invFun z := u⁻¹ * z + -(u⁻¹ * b)
  left_inv z := by simp [mul_add, hu]
  right_inv z := by simp [mul_add, hu]

/-- The differential of `z ↦ uz + b` is multiplication by `u`. -/
theorem mfderiv_affinePerm (u b : ℂ) (hu : u ≠ 0) (x v : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (affinePerm u b hu) x v = u * v := by
  have hf : (affinePerm u b hu : ℂ → ℂ) = fun z ↦ u * z + b := rfl
  have hd : HasFDerivAt (fun z : ℂ ↦ u * z + b) (u • ContinuousLinearMap.id ℝ ℂ) x :=
    ((hasFDerivAt_id x).const_mul u).add_const b
  rw [hf, mfderiv_eq_fderiv, hd.fderiv]
  show (u • ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ) v = u * v
  simp

/-- The motions `z ↦ uz + b`, `|u| = 1`, of `ℂ` are holomorphic isometries. -/
theorem affinePerm_mem (u b : ℂ) (hu : u ≠ 0) (hu1 : u * conj u = 1) :
    affinePerm u b hu ∈ holomorphicIsometryGroup ℂ ℂ := by
  have hd : ∀ c d : ℂ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z : ℂ ↦ c * z + d) := fun c d ↦
    contMDiff_iff_contDiff.2 ((contDiff_const.mul contDiff_id).add contDiff_const)
  have hh : ∀ c d : ℂ, MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun z : ℂ ↦ c * z + d) := fun c d ↦
    mdifferentiable_iff_differentiable.2 ((differentiable_id.const_mul c).add_const d)
  refine ⟨⟨hd u b, hd u⁻¹ (-(u⁻¹ * b)), fun x v w ↦ ?_⟩, hh u b, hh u⁻¹ (-(u⁻¹ * b))⟩
  exact (congrArg₂ (inner ℝ) (mfderiv_affinePerm u b hu x v) (mfderiv_affinePerm u b hu x w)).trans
    (inner_mul_mul u v w hu1)

/-- Complex conjugation as a permutation of `ℂ`. -/
def conjPerm : Equiv.Perm ℂ :=
  Function.Involutive.toPerm (conj : ℂ → ℂ) fun z ↦ Complex.conj_conj z

/-- `Is(M, g) = Is(M^∞, g) ∩ Hol(M)`: the group of holomorphic isometries is the intersection of
the smooth isometry group of `M^∞` with the group `Hol(M)` of holomorphic automorphisms. -/
theorem holomorphicIsometryGroup_eq_inf {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (M : Type*) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] :
    holomorphicIsometryGroup E M =
      smoothIsometryGroup 𝓘(ℝ, E) M ⊓ holomorphicAutomorphismGroup E M := by
  ext φ
  exact Iff.rfl

/-- Complex conjugation, an isometry of the flat metric, is not a holomorphic isometry. -/
theorem conjPerm_notMem : conjPerm ∉ holomorphicIsometryGroup ℂ ℂ := by
  rintro ⟨-, h, -⟩
  have hd : DifferentiableAt ℂ (conj : ℂ → ℂ) 0 := (h 0).differentiableAt
  have hL := (hd.hasFDerivAt.restrictScalars ℝ).unique
    (Complex.conjCLE.hasFDerivAt (x := (0 : ℂ)))
  have e1 : fderiv ℂ (conj : ℂ → ℂ) 0 1 = 1 := by
    simpa using congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L 1) hL
  have eI : fderiv ℂ (conj : ℂ → ℂ) 0 Complex.I = -Complex.I := by
    simpa using congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L Complex.I) hL
  have hI : fderiv ℂ (conj : ℂ → ℂ) 0 Complex.I = Complex.I := by
    have := (fderiv ℂ (conj : ℂ → ℂ) 0).map_smul Complex.I 1
    simpa [e1] using this
  rw [eI] at hI
  norm_num [Complex.ext_iff] at hI

/-- The homothety `z ↦ 2z`, holomorphic, is not a holomorphic isometry of the flat metric. -/
theorem double_notMem : affinePerm 2 0 two_ne_zero ∉ holomorphicIsometryGroup ℂ ℂ := by
  rintro ⟨h, -, -⟩
  have h1 := IsRiemannianIsometry.inner_mfderiv (I := 𝓘(ℝ, ℂ)) (J := 𝓘(ℝ, ℂ)) h 0 (1 : ℂ) (1 : ℂ)
  have hv := mfderiv_affinePerm 2 0 two_ne_zero 0 1
  have h2 : inner ℝ ((2 : ℂ) * 1) ((2 : ℂ) * 1) = inner ℝ (1 : ℂ) 1 :=
    (congrArg₂ (inner ℝ) hv hv).symm.trans h1
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h2
  norm_num at h2

/-- `ℂ` with its flat metric is a hermitian symmetric space (the euclidean case; 
`ℂ/Λ` is its quotient by a lattice of translations). -/
theorem isHermitianSymmetricSpace_complex : IsHermitianSymmetricSpace ℂ ℂ := by
  have h1 : (-1 : ℂ) ≠ 0 := by norm_num
  have hs : ∀ z, affinePerm (-1) 0 h1 z = -z := fun z ↦ by simp [affinePerm]
  refine ⟨inferInstance, inferInstance, fun x y ↦ ⟨affinePerm 1 (y - x) one_ne_zero,
    affinePerm_mem _ _ _ (by simp), by simp [affinePerm]⟩, 0, affinePerm (-1) 0 h1,
    affinePerm_mem _ _ _ (by simp), fun x y ↦ ?_, ?_, ?_, ?_⟩
  · rw [hs, hs, ← IsRiemannianManifold.out, ← IsRiemannianManifold.out, edist_neg_neg]
  · ext z
    simp [affinePerm]
  · simp [affinePerm]
  · refine Filter.Eventually.of_forall fun z hz ↦ ?_
    rw [hs] at hz
    have h2 : (2 : ℂ) * z = 0 := by linear_combination -hz
    simpa using h2

/-- `Empty` as a charted space over `ℂ`. -/
instance : ChartedSpace ℂ Empty := ChartedSpace.empty ℂ Empty

/-- The (unique) riemannian metric on the empty manifold. -/
instance : RiemannianBundle (fun x : Empty ↦ TangentSpace 𝓘(ℝ, ℂ) x) :=
  ⟨{ inner := fun b ↦ b.elim, symm := fun b ↦ b.elim, pos := fun b ↦ b.elim,
     continuousAt := fun b ↦ b.elim, isVonNBounded := fun b ↦ b.elim }⟩

/-- The empty manifold is hermitian (a degenerate case). -/
theorem isHermitianManifold_empty : IsHermitianManifold ℂ Empty where
  toComplexManifold := { toIsManifold := inferInstance, toT2Space := inferInstance }
  toIsContMDiffRiemannianBundle := ⟨⟨fun b ↦ b.elim, fun b ↦ b.elim, fun b ↦ b.elim⟩⟩
  inner_I_smul b := b.elim

/-- The empty manifold is not a hermitian symmetric space: it is not connected. -/
theorem not_isHermitianSymmetricSpace_empty : ¬ IsHermitianSymmetricSpace ℂ Empty :=
  fun h ↦ (@ConnectedSpace.toNonempty Empty _ h.2.1).elim Empty.elim

end

end Manifold.Hermitian.Sanity
