import Canon.Geometry.Orbifold.Basic
import Canon.Lemmas.ComplementaryLemmas.Orbifold.FreeChart
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.SingularCohomology.Torsion
import Canon.Manifold3.Irreducible
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv

/-!
# The shell about the origin of three-space

The open shell between the spheres of radius `1/2` and `2` is the product of the sphere with an
interval.  With antipodal points identified it is a neighbourhood of a two-sided projective plane.

* `exists_apply_apply_eq`, `apply_eq_neg`: the square of a linear isometry of `ℝ³` fixes a line, and
  an involution that fixes no line is the antipodal map.
* `range_ne_of_antipodal`, `image_ne_of_antipodal`: a projective plane is not an embedded sphere.
* `boundsBall_image`: the unit sphere of an embedded ball of radius `2` bounds a ball.
-/

namespace ComplementaryLemmas.Shell

open Set Metric Topology TopologicalSpace ComplementaryLemmas.FreeChart

universe u

/-- Euclidean space of dimension `n`. -/
abbrev E (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

variable {X : Type u} [TopologicalSpace X]

/-- The square of a linear isometry of `ℝ³` fixes a vector of length one. -/
theorem exists_apply_apply_eq (L : E 3 ≃ₗᵢ[ℝ] E 3) : ∃ v : E 3, ‖v‖ = 1 ∧ L (L v) = v := by
  let K : E 3 →ₗ[ℝ] E 3 := (L.toLinearEquiv : E 3 →ₗ[ℝ] E 3) - L.symm.toLinearEquiv
  have h1 : LinearMap.adjoint K = -K := by
    rw [map_sub, LinearIsometryEquiv.adjoint_toLinearMap_eq_symm,
      LinearIsometryEquiv.adjoint_toLinearMap_eq_symm, LinearIsometryEquiv.symm_symm, neg_sub]
  have h2 : LinearMap.det (LinearMap.adjoint K) = LinearMap.det K := by
    let b := stdOrthonormalBasis ℝ (E 3)
    rw [← LinearMap.det_toMatrix b.toBasis, LinearMap.toMatrix_adjoint, Matrix.det_conjTranspose,
      LinearMap.det_toMatrix]
    rfl
  have h3 : LinearMap.det K = 0 := by
    rw [h1, ← neg_one_smul ℝ K, LinearMap.det_smul, finrank_euclideanSpace_fin] at h2
    linarith
  obtain ⟨v, hv, hv0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.bot_lt_ker_of_det_eq_zero h3).ne'
  have h4 : L v = L.symm v := sub_eq_zero.1 (LinearMap.mem_ker.1 hv)
  have h5 : L (L v) = v := by rw [h4, L.apply_symm_apply]
  refine ⟨‖v‖⁻¹ • v, ?_, by rw [map_smul, map_smul, h5]⟩
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv0)]

/-- A linear isometry of `ℝ³` whose square fixes all vectors, and which fixes none of length one, is
the antipodal map. -/
theorem apply_eq_neg (L : E 3 ≃ₗᵢ[ℝ] E 3) (h : ∀ v, L (L v) = v) (h1 : ∀ v, ‖v‖ = 1 → L v ≠ v)
    (v : E 3) : L v = -v := by
  by_contra hne
  have h2 : v + L v ≠ 0 := fun h => hne (eq_neg_of_add_eq_zero_right h)
  refine h1 (‖v + L v‖⁻¹ • (v + L v)) ?_ ?_
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h2)]
  · rw [map_smul, map_add, h, add_comm]

/-- The open shell between the spheres of radius `1/2` and `2`. -/
def shell : Opens (E 3) :=
  ⟨{y | 2⁻¹ < ‖y‖ ∧ ‖y‖ < 2}, (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)⟩

/-- The shell is symmetric about the origin. -/
theorem neg_mem_shell {y : E 3} (hy : y ∈ shell) : -y ∈ shell := by
  change 2⁻¹ < ‖-y‖ ∧ ‖-y‖ < 2
  rwa [norm_neg]

/-- A vector of length one lies in the shell. -/
theorem mem_shell_of_norm_eq_one {y : E 3} (hy : ‖y‖ = 1) : y ∈ shell := by
  change 2⁻¹ < ‖y‖ ∧ ‖y‖ < 2
  rw [hy]
  norm_num

/-- The antipodal map of the shell. -/
def antipode : shell ≃ₜ shell where
  toFun y := ⟨-y, neg_mem_shell y.2⟩
  invFun y := ⟨-y, neg_mem_shell y.2⟩
  left_inv y := Subtype.ext (neg_neg (y : E 3))
  right_inv y := Subtype.ext (neg_neg (y : E 3))
  continuous_toFun := continuous_subtype_val.neg.subtype_mk _
  continuous_invFun := continuous_subtype_val.neg.subtype_mk _

/-- The antipodal map is its own inverse. -/
theorem antipode_mul_self : antipode * antipode = 1 :=
  Homeomorph.ext fun y => Subtype.ext (neg_neg (y : E 3))

/-- The antipodal map of the shell has no fixed point. -/
theorem antipode_ne (y : shell) : antipode y ≠ y := fun h => by
  have h1 : (y : E 3) = 0 := by
    have h1 : -(y : E 3) = y := congrArg Subtype.val h
    rw [neg_eq_iff_add_eq_zero, ← two_smul ℝ] at h1
    exact (smul_eq_zero.1 h1).resolve_left two_ne_zero
  have h2 : (2⁻¹ : ℝ) < ‖(y : E 3)‖ := y.2.1
  rw [h1, norm_zero] at h2
  norm_num at h2

/-- The chart given by an open map of the shell that identifies exactly the antipodal points: the
neighbourhood of a two-sided projective plane. -/
def antipodalChart (f : shell → X) (hf : Continuous f) (hfo : IsOpenMap f)
    (h : ∀ y z, f y = f z ↔ z.1 = y.1 ∨ z.1 = -y.1) :
    OrbifoldChart (continuousGroupoid (E 3)) X where
  source := shell
  group :=
    { carrier := {1, antipode}
      one_mem' := Or.inl rfl
      mul_mem' := by rintro a b (rfl | rfl) (rfl | rfl) <;> simp [antipode_mul_self]
      inv_mem' := by
        rintro a (rfl | rfl) <;> simp [inv_eq_of_mul_eq_one_right antipode_mul_self] }
  finite_group := ((Set.finite_singleton antipode).insert 1).to_subtype
  group_mem g _ := exists_eq_of_isOpenEmbedding
    (shell.2.isOpenEmbedding_subtypeVal.comp g.isOpenEmbedding)
  interior_fixedPoints := by
    rintro g (rfl | rfl) hne
    · exact absurd rfl hne
    · exact eq_empty_of_forall_notMem fun y hy =>
        antipode_ne y (interior_subset (s := {x | antipode x = x}) hy)
  proj := f
  continuous_proj := hf
  isOpenMap_proj := hfo
  proj_eq_proj_iff y z := by
    rw [h]
    constructor
    · rintro (h | h)
      · exact ⟨1, Or.inl rfl, Subtype.ext h.symm⟩
      · exact ⟨antipode, Or.inr rfl, Subtype.ext h.symm⟩
    · rintro ⟨g, rfl | rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl

/-- The origin is not in the shell. -/
theorem shell_subset : (shell : Set (E 3)) ⊆ {0}ᶜ := fun y hy h => by
  have h2 : (2⁻¹ : ℝ) < ‖y‖ := hy.1
  rw [mem_singleton_iff.1 h, norm_zero] at h2
  norm_num at h2

/-- The shell is open in the punctured space. -/
theorem isOpenEmbedding_inclusion_shell : IsOpenEmbedding (inclusion shell_subset) :=
  (IsOpenEmbedding.of_comp_iff _ isOpen_compl_singleton.isOpenEmbedding_subtypeVal).1
    shell.2.isOpenEmbedding_subtypeVal

/-- Polar coordinates embed the shell in the product of the sphere and the line, with the sphere at
height `0`. -/
noncomputable def polar : shell → sphere (0 : E 3) 1 × ℝ :=
  Prod.map id (fun r : Ioi (0 : ℝ) => (r : ℝ) - 1) ∘ homeomorphUnitSphereProd (E 3) ∘
    inclusion shell_subset

/-- Polar coordinates are an open embedding. -/
theorem isOpenEmbedding_polar : IsOpenEmbedding polar :=
  (IsOpenEmbedding.id.prodMap ((Homeomorph.subRight (1 : ℝ)).isOpenEmbedding.comp
    isOpen_Ioi.isOpenEmbedding_subtypeVal)).comp
      ((homeomorphUnitSphereProd _).isOpenEmbedding.comp isOpenEmbedding_inclusion_shell)

/-- Polar coordinates of a point of the unit sphere. -/
theorem polar_of_norm_eq_one (y : shell) (hy : ‖(y : E 3)‖ = 1) :
    polar y = (⟨y, mem_sphere_zero_iff_norm.2 hy⟩, 0) := by
  refine Prod.ext (Subtype.ext ?_) ?_
  · change ((homeomorphUnitSphereProd (E 3) (inclusion shell_subset y)).1 : E 3) = y
    rw [homeomorphUnitSphereProd_apply_fst_coe]
    simp [hy]
  · change ((homeomorphUnitSphereProd (E 3) (inclusion shell_subset y)).2 : ℝ) - 1 = 0
    rw [homeomorphUnitSphereProd_apply_snd_coe]
    simp [hy]

/-- In polar coordinates the unit sphere is the sphere at height `0`. -/
theorem image_polar : polar '' {y | ‖(y : E 3)‖ = 1} = range fun x => (x, (0 : ℝ)) := by
  ext p
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, (polar_of_norm_eq_one y hy).symm⟩
  · rintro ⟨x, rfl⟩
    have hx := mem_sphere_zero_iff_norm.1 x.2
    exact ⟨⟨x, mem_shell_of_norm_eq_one hx⟩, hx, polar_of_norm_eq_one ⟨x, _⟩ hx⟩

/-- The product of the sphere and the line as a part of the shell, with the sphere at height `0`. -/
theorem exists_cylinder : ∃ c : sphere (0 : E 3) 1 × ℝ → shell, IsOpenEmbedding c ∧
    ∀ x, (c (x, 0) : E 3) = x := by
  let ρ := OpenPartialHomeomorph.univBall (E := ℝ) (1 : ℝ) (1 / 2)
  have hρ : ∀ t, 2⁻¹ < ρ t ∧ ρ t < 2 := fun t => by
    have h := ρ.map_source (show t ∈ ρ.source by simp [ρ])
    rw [OpenPartialHomeomorph.univBall_target _ (by norm_num), Real.ball_eq_Ioo] at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hρo : IsOpenEmbedding ρ := ρ.isOpenEmbedding (by simp [ρ])
  have h0 : ∀ t, 0 < ρ t := fun t => by linarith [(hρ t).1]
  have hnorm : ∀ p : sphere (0 : E 3) 1 × ℝ, ‖ρ p.2 • (p.1 : E 3)‖ = ρ p.2 := fun p => by
    rw [norm_smul, mem_sphere_zero_iff_norm.1 p.1.2, mul_one, Real.norm_of_nonneg (h0 _).le]
  refine ⟨fun p => ⟨ρ p.2 • (p.1 : E 3), by
    change 2⁻¹ < ‖ρ p.2 • (p.1 : E 3)‖ ∧ ‖ρ p.2 • (p.1 : E 3)‖ < 2
    rw [hnorm]
    exact hρ _⟩, ?_, fun x => ?_⟩
  · refine (IsOpenEmbedding.of_comp_iff _ shell.2.isOpenEmbedding_subtypeVal).1 ?_
    have h1 : IsOpenEmbedding (fun t => (⟨ρ t, h0 t⟩ : Ioi (0 : ℝ))) :=
      (IsOpenEmbedding.of_comp_iff _ isOpen_Ioi.isOpenEmbedding_subtypeVal).1 hρo
    exact isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp
      ((homeomorphUnitSphereProd (E 3)).symm.isOpenEmbedding.comp (IsOpenEmbedding.id.prodMap h1))
  · change ρ 0 • (x : E 3) = x
    rw [OpenPartialHomeomorph.univBall_apply_zero, one_smul]

/-- The image of a sphere on which exactly the antipodal points are identified, a projective plane,
is not an embedded sphere. -/
theorem range_ne_of_antipodal [T2Space X] {f : sphere (0 : E 3) 1 → X} (hf : Continuous f)
    (h : ∀ y z, f y = f z ↔ y = z ∨ y = -z) {g : ball (0 : E 3) 2 → X} (hg : IsOpenEmbedding g) :
    range f ≠ g '' {y | ‖(y : E 3)‖ = 1} := by
  intro himage
  have hi : ∀ x : sphere (0 : E 3) 1, (x : E 3) ∈ ball (0 : E 3) 2 := fun x => by
    rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 x.2]
    exact one_lt_two
  let j : sphere (0 : E 3) 1 → X := fun x => g ⟨x, hi x⟩
  have hjc : Continuous j := hg.continuous.comp (continuous_subtype_val.subtype_mk _)
  have hj : IsClosedEmbedding j := .of_continuous_injective_isClosedMap hjc
    (fun x y hxy => Subtype.ext (by simpa using hg.injective hxy)) hjc.isClosedMap
  have hmem : ∀ x, ∃ y, j y = f x := fun x => by
    obtain ⟨y, hy, hyx⟩ := himage.subset ⟨x, rfl⟩
    exact ⟨⟨y, mem_sphere_zero_iff_norm.2 hy⟩, hyx⟩
  choose q hq using hmem
  have hqc : Continuous q := hj.isInducing.continuous_iff.2 (by
    rwa [show j ∘ q = f from funext hq])
  have hqs : Function.Surjective q := fun y => by
    obtain ⟨x, hxy⟩ := himage.superset ⟨⟨y, hi y⟩, mem_sphere_zero_iff_norm.1 y.2, rfl⟩
    exact ⟨x, hj.injective ((hq _).trans hxy)⟩
  have hfib : ∀ v w, q v = q w ↔ v = w ∨ v = -w := fun v w => by
    rw [← hj.injective.eq_iff, hq, hq, h]
  have hsc := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have hcard := AlgebraicTopology.card_fundamentalGroup_of_antipodal
    (hqc.isClosedMap.isQuotientMap hqc hqs) hfib (q (Classical.arbitrary _))
  have : Subsingleton (FundamentalGroup (sphere (0 : E 3) 1) (q (Classical.arbitrary _))) := by
    infer_instance
  rw [Nat.card_of_subsingleton 1] at hcard
  norm_num at hcard

/-- The sphere in a shell on which exactly the antipodal points are identified is not an embedded
sphere. -/
theorem image_ne_of_antipodal [T2Space X] {f : shell → X} (hf : Continuous f)
    (h : ∀ y z, f y = f z ↔ z.1 = y.1 ∨ z.1 = -y.1) {g : ball (0 : E 3) 2 → X}
    (hg : IsOpenEmbedding g) : f '' {y | ‖(y : E 3)‖ = 1} ≠ g '' {y | ‖(y : E 3)‖ = 1} := by
  let i : sphere (0 : E 3) 1 → shell := fun x =>
    ⟨x, mem_shell_of_norm_eq_one (mem_sphere_zero_iff_norm.1 x.2)⟩
  have hrange : range (f ∘ i) = f '' {y | ‖(y : E 3)‖ = 1} := by
    ext p
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨i x, mem_sphere_zero_iff_norm.1 x.2, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, mem_sphere_zero_iff_norm.2 hy⟩, rfl⟩
  refine hrange ▸ range_ne_of_antipodal (hf.comp (continuous_subtype_val.subtype_mk _))
    (fun v w => (h _ _).trans ?_) hg
  constructor
  · rintro (h | h)
    · exact Or.inl (Subtype.ext h.symm)
    · exact Or.inr (Subtype.ext (neg_eq_iff_eq_neg.2 h).symm)
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (neg_neg (w : E 3)).symm

/-- The unit sphere of an embedded ball of radius `2` bounds a ball. -/
theorem boundsBall_image {g : ball (0 : E 3) 2 → X} (hg : IsOpenEmbedding g) :
    Manifold3.BoundsBall (g '' {y | ‖(y : E 3)‖ = 1}) := by
  have hi : closedBall (0 : E 3) 1 ⊆ ball 0 2 := closedBall_subset_ball one_lt_two
  have himage : ∀ s : Set ℝ, s ⊆ Iic 1 →
      inclusion hi '' {x | ‖(x : E 3)‖ ∈ s} = {y : ball (0 : E 3) 2 | ‖(y : E 3)‖ ∈ s} := by
    intro s hs
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · exact fun hy => ⟨⟨y, mem_closedBall_zero_iff.2 (hs hy)⟩, hy, rfl⟩
  refine ⟨g ∘ inclusion hi, hg.isEmbedding.comp (.inclusion hi), ?_, ?_⟩
  · have h1 := himage (Iio 1) Iio_subset_Iic_self
    rw [image_comp]
    refine hg.isOpenMap _ ?_
    change IsOpen (inclusion hi '' {x | ‖(x : E 3)‖ ∈ Iio 1})
    rw [h1]
    exact isOpen_Iio.preimage continuous_subtype_val.norm
  · rw [image_comp]
    exact congrArg (g '' ·) (himage {1} (singleton_subset_iff.2 self_mem_Iic))

end ComplementaryLemmas.Shell
