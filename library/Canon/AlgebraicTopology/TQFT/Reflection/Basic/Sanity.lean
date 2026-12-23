import Canon.AlgebraicTopology.TQFT.Reflection.Basic
import Canon.Lemmas.ComplementaryLemmas.LinkSphere.OutwardPair
import Canon.Lemmas.ComplementaryLemmas.LinkSphere.TwistedCircle
import Canon.Lemmas.ComplementaryLemmas.MirrorPoint

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Set ModuleCat Bordism MulOpposite
open scoped ComplexOrder TensorProduct HnManifold ContDiff

noncomputable section

universe u

namespace ReflectionSanity

/-- Conjugation on `ℂ` as a `ℂ`-linear map `ℂ̄ → ℂ`. -/
def conjToSelf : complexConjugation.obj (ModuleCat.of ℂ ℂ) →ₗ[ℂ] ℂ where
  toFun z := starRingEnd ℂ (show ℂ from z)
  map_add' x y := map_add (starRingEnd ℂ) (show ℂ from x) (show ℂ from y)
  map_smul' c z := (map_mul (starRingEnd ℂ) (starRingEnd ℂ c) (z : ℂ)).trans
    (by rw [Complex.conj_conj]; rfl)

/-- The form `z̄ ⊗ w ↦ λ z̄ w` on `ℂ`. -/
def scaledForm (l : ℂ) :
    complexConjugation.obj (ModuleCat.of ℂ ℂ) ⊗ ModuleCat.of ℂ ℂ ⟶ 𝟙_ (ModuleCat.{0} ℂ) :=
  ofHom (TensorProduct.lift ((LinearMap.mul ℂ ℂ).comp (l • conjToSelf)))

/-- In `\overline{ℂ}` the scalar `i` acts by `-i`, i.e. `c • z = c̄ z`. Catches a
conjugation that is the identity (restriction along `id`) or leaves scalars untouched.
Catalogue: qt-con-complex-conjugation-functor-on-complex-vector-spaces. -/
theorem complexConjugation_I_smul_one :
    (Complex.I • (show complexConjugation.obj (ModuleCat.of ℂ ℂ) from (1 : ℂ)) : ℂ) =
      -Complex.I := by
  change starRingEnd ℂ Complex.I * 1 = -Complex.I
  simp only [Complex.conj_I, mul_one]

/-- Non-instance: the identity `ℂ → \overline{ℂ}` is not `ℂ`-linear (`V̄ ≇ V` by the identity).
Catches `β_ℂ` = identity functor.
Catalogue: qt-con-complex-conjugation-functor-on-complex-vector-spaces. -/
theorem not_exists_linear_id :
    ¬ ∃ f : ModuleCat.of ℂ ℂ ⟶ complexConjugation.obj (ModuleCat.of ℂ ℂ),
      ∀ z : ℂ, (f.hom z : ℂ) = z := by
  rintro ⟨f, hf⟩
  have h := f.hom.map_smul Complex.I (1 : ℂ)
  rw [hf, hf] at h
  change Complex.I * 1 = starRingEnd ℂ Complex.I * 1 at h
  rw [Complex.conj_I, mul_one, mul_one] at h
  have h2 : (2 : ℂ) * Complex.I = 0 := by linear_combination h
  simp only [mul_eq_zero, OfNat.ofNat_ne_zero, Complex.I_ne_zero, or_self] at h2

/-- The involution unit `η : V → \overline{\overline{V}}` is the identity on vectors. Catches a
unit with a sign or scalar (`η = -id` is also an isomorphism).
Catalogue: qt-con-complex-conjugation-functor-on-complex-vector-spaces. -/
theorem complexConjugationUnit_hom_apply (V : ModuleCat.{0} ℂ) (v : V) :
    ((complexConjugationUnit.hom.app V).hom v : V) = v := rfl

/-- `β_ℂ` is monoidal by `v̄ ⊗ w̄ ↦ \overline{v ⊗ w}` (the same vectors). Catches a
monoidal structure twisted by a scalar.
Catalogue: qt-con-complex-conjugation-functor-on-complex-vector-spaces. -/
theorem complexConjugation_μ_tmul (V W : ModuleCat.{0} ℂ) (v : V) (w : W) :
    (μ complexConjugation V W).hom (@id (complexConjugation.obj V) v ⊗ₜ[ℂ]
      @id (complexConjugation.obj W) w) = @id (complexConjugation.obj (V ⊗ W)) (v ⊗ₜ[ℂ] w) :=
  restrictScalars_μ_tmul (starRingEnd ℂ) V W v w

/-- The tensorator of `β_ℂ` is invertible, and on `ℂ` it sends `i ⊗ 1` to `i ⊗ 1`. -/
theorem complexConjugation_μ_isIso_and_tmul_I :
    IsIso (μ complexConjugation (ModuleCat.of ℂ ℂ) (ModuleCat.of ℂ ℂ)) ∧
    (μ complexConjugation (ModuleCat.of ℂ ℂ) (ModuleCat.of ℂ ℂ)).hom
        (@id (complexConjugation.obj (ModuleCat.of ℂ ℂ)) Complex.I ⊗ₜ[ℂ]
          @id (complexConjugation.obj (ModuleCat.of ℂ ℂ)) (1 : ℂ)) =
      @id (complexConjugation.obj (ModuleCat.of ℂ ℂ ⊗ ModuleCat.of ℂ ℂ))
        (Complex.I ⊗ₜ[ℂ] (1 : ℂ)) :=
  ⟨inferInstance, complexConjugation_μ_tmul _ _ _ _⟩

/-- The unit `ε : ℂ → \overline{ℂ}` of `β_ℂ` is `z ↦ z̄` (so `ε i = -i`). Catches the
identity functor (where `ε i = i`).
Catalogue: qt-con-complex-conjugation-functor-on-complex-vector-spaces. -/
theorem complexConjugation_ε_I : ((ε complexConjugation).hom Complex.I : ℂ) = -Complex.I :=
  (restrictScalars_η (starRingEnd ℂ) Complex.I).trans Complex.conj_I

/-- Test (Example 4.21 shape): `z̄ w ↦ λ z̄ w` is positive definite iff `λ > 0`. Catches
positivity of the real part only (then every `λ` with `Re λ > 0` passes), non-strict positivity,
and `β_ℂ` = identity (then `λ z w` is not even hermitian).
Catalogue: qt-def-reflection-positivity. -/
theorem isPositiveDefiniteForm_scaledForm_iff (l : ℂ) :
    IsPositiveDefiniteForm (scaledForm l) ↔ 0 < l := by
  have key : ∀ v : ℂ, v ≠ 0 → ((0 : ℂ) < l * starRingEnd ℂ v * v ↔ 0 < l) := by
    intro v hv
    have hr : (0 : ℝ) < Complex.normSq v := Complex.normSq_pos.2 hv
    rw [mul_assoc, ← Complex.normSq_eq_conj_mul_self, Complex.lt_def, Complex.lt_def]
    simp only [Complex.zero_re, Complex.zero_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_add]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(pos_iff_pos_of_mul_pos h1).2 hr, ((mul_eq_zero.1 h2.symm).resolve_right hr.ne').symm⟩
    · rintro ⟨h1, h2⟩
      exact ⟨mul_pos h1 hr, by rw [← h2, zero_mul]⟩
  constructor
  · intro h
    exact (key 1 one_ne_zero).1 (h (1 : ℂ) one_ne_zero)
  · intro hl v hv
    exact (key v hv).2 hl

/-- Non-instance (Example 4.21): for non-real `λ = i` the form is not positive. Catches a
positivity that ignores the imaginary part.
Catalogue: qt-def-reflection-positivity. -/
theorem not_isPositiveDefiniteForm_scaledForm_I :
    ¬ IsPositiveDefiniteForm (scaledForm Complex.I) := fun h => by
  have := (isPositiveDefiniteForm_scaledForm_iff _).1 h
  rw [Complex.lt_def] at this
  simp only [Complex.zero_re, Complex.I_re, lt_self_iff_false, Complex.zero_im, Complex.I_im,
    zero_ne_one, and_self] at this

/-- Degenerate: the zero form is not positive definite. Catches `≤` in place of `<`.
Catalogue: qt-def-reflection-positivity. -/
theorem not_isPositiveDefiniteForm_scaledForm_zero : ¬ IsPositiveDefiniteForm (scaledForm 0) :=
  fun h => lt_irrefl (0 : ℂ) ((isPositiveDefiniteForm_scaledForm_iff 0).1 h)

variable {n : ℕ} {G : Type u} [Group G] [TopologicalSpace G]
  {ρ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ} [NeZero n]

/-- Non-instance: an object with empty zero set (`Y = ∅`) is not a link sphere. Catches a link
sphere not required to be the image of the unit sphere.
Catalogue: qt-def-local-operator-2. -/
theorem not_isLinkSphere_of_empty (Y : HnObject.{u} ρ) (h : Y.time ⁻¹' {0} = ∅) :
    ¬ Y.IsLinkSphere := by
  rintro ⟨e, -, he, -⟩
  have hne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1).Nonempty :=
    ⟨EuclideanSpace.single 0 1, by
      simp only [mem_sphere_iff_norm, sub_zero, PiLp.norm_single, norm_one]⟩
  rw [h] at he
  exact (hne.image e).ne_empty he.image_eq

/-- `ℂ` as a complex vector space. -/
abbrev Cc : ModuleCat.{0} ℂ := ModuleCat.of ℂ ℂ

/-- A complex number read as a vector of `\overline{ℂ}`. -/
def toConj (z : ℂ) : complexConjugation.obj Cc := z

/-- A vector of `\overline{ℂ}` read as a complex number. -/
def fromConj (z : complexConjugation.obj Cc) : ℂ := z

/-- `z ↦ z̄` as a linear map `\overline{ℂ} → ℂ`. -/
def conjToC : complexConjugation.obj Cc →ₗ[ℂ] ℂ where
  toFun z := starRingEnd ℂ (fromConj z)
  map_add' x y := map_add (starRingEnd ℂ) (fromConj x) (fromConj y)
  map_smul' c x := by
    change starRingEnd ℂ (starRingEnd ℂ c * fromConj x) = c * starRingEnd ℂ (fromConj x)
    rw [map_mul, Complex.conj_conj]

/-- `z ↦ z̄` as an isomorphism `ℂ ≅ \overline{ℂ}`. -/
def conjIso : Cc ≅ complexConjugation.obj Cc :=
  LinearEquiv.toModuleIso ({ conjToC with
    invFun := fun z => toConj (starRingEnd ℂ z)
    left_inv := fun z => Complex.conj_conj (fromConj z)
    right_inv := fun z => Complex.conj_conj z } : _ ≃ₗ[ℂ] ℂ).symm

variable {B : BarData ρ}

end ReflectionSanity

/-! ### Spheres around a point -/

namespace ReflectionSanity

open Manifold Bundle ComplementaryLemmas.LinkSphere

/-- The points of a sphere around a point form a sphere. -/
theorem nonempty_homeomorph_sphere {n : ℕ} [NeZero n] {G : Type u} [Group G] [TopologicalSpace G]
    {ρ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ} {Y : HnObject.{u} ρ} (h : Y.IsLinkSphere) :
    Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ Y.time ⁻¹' {0}) := by
  obtain ⟨e, κ, he, -, h⟩ := h
  have := Y.t2Space
  have hc : ContinuousOn e (Metric.sphere 0 1) := fun x hx =>
    (h x hx).1.continuousAt.continuousWithinAt
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := he.equiv e)
    (hc.domRestrict.subtype_mk fun x => he.mapsTo x.2)⟩

/-- The round sphere with the structure given by `S` is the sphere around a point when `S` extends
over the ball up to the image of the group. -/
theorem isLinkSphere_roundSphere {n : ℕ} [NeZero n] {G : Type} [Group G] [TopologicalSpace G]
    [ContinuousMul G] {ρ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ}
    {S : C(punctured n, Matrix.orthogonalGroup (Fin n) ℝ)}
    (κ : EuclideanSpace ℝ (Fin n) → Matrix.orthogonalGroup (Fin n) ℝ)
    (hκ : ContinuousOn κ (Metric.closedBall 0 1))
    (hS : ∀ x : punctured n, time x = 0 → ∃ g, S x = ρ g * κ x) :
    (roundSphere ρ S).IsLinkSphere := by
  refine ⟨toPunctured, κ, bijOn_toPunctured, hκ, fun x hx => ?_⟩
  obtain ⟨g, hg⟩ := hS (toPunctured x) (bijOn_toPunctured.mapsTo hx)
  rw [coe_toPunctured (ne_zero_of_mem_sphere hx)] at hg
  exact ⟨contMDiffAt_toPunctured (ne_zero_of_mem_sphere hx), pointsForward_toPunctured ρ S hx,
    (inclusion n).frameOf (toPunctured x) 1, (toPunctured x, g),
    posDef_frameOf_one _ _ fun j =>
      DFunLike.congr_fun (mfderiv_toPunctured (ne_zero_of_mem_sphere hx)) _,
    (HnManifold.ofFrames_θ_eq_iff (h₂ := frames_smul S)).2
      ⟨rfl, (frames_frameOf S _ 1).trans ((mul_one _).trans hg)⟩⟩

/-- The boundary of the unit ball of flat space, with the structure of flat space turned by a
constant matrix, is the sphere around a point. -/
theorem isLinkSphere_unitSphere {n : ℕ} [NeZero n] {G : Type} [Group G] [TopologicalSpace G]
    [ContinuousMul G] (ρ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ)
    (A : Matrix.orthogonalGroup (Fin n) ℝ) : (roundSphere ρ (.const _ A)).IsLinkSphere :=
  isLinkSphere_roundSphere (fun _ => A) continuousOn_const fun _ _ => ⟨1, by simp⟩

/-- The circle with the spin structure that does not extend over the disc is the
sphere around a point. -/
theorem isLinkSphere_nonboundingCircle : (roundSphere spin untwist).IsLinkSphere :=
  isLinkSphere_roundSphere (fun _ => 1) continuousOn_const fun x _ =>
    (exists_spin_eq (angle x)⁻¹).imp fun _ h => h.symm.trans (mul_one _).symm

/-- For framed or oriented lines the sphere around a point consists of two points of opposite
signs: the frame over one of them points along the arrow of time, that is out of the interval, and
the frame over the other against it. -/
theorem exists_opposite_signs {G : Type u} [Group G] [TopologicalSpace G]
    {ρ : G →ₜ* Matrix.orthogonalGroup (Fin 1) ℝ} (hρ : ∀ g, ρ g = 1) {Y : HnObject.{u} ρ}
    (h : Y.IsLinkSphere) :
    ∃ y₁ y₂ : Y.time ⁻¹' {0}, y₁ ≠ y₂ ∧ (∀ y, y = y₁ ∨ y = y₂) ∧
      ∀ (b₁ : OrthonormalBasis (Fin 1) ℝ (TangentSpace (𝓡 1) y₁.1))
        (b₂ : OrthonormalBasis (Fin 1) ℝ (TangentSpace (𝓡 1) y₂.1))
        (p₁ p₂ : Y.germ.hnStructure.bundle.E),
        Y.germ.hnStructure.θ ⟨y₁, b₁⟩ = PrincipalBundle.extendGroup.mk ρ (p₁, 1) →
        Y.germ.hnStructure.θ ⟨y₂, b₂⟩ = PrincipalBundle.extendGroup.mk ρ (p₂, 1) →
        (Y.PointsForward y₁ (b₁ 0) ↔ ¬ Y.PointsForward y₂ (b₂ 0)) := by
  obtain ⟨e, κ, he, hκ, h⟩ := h
  let x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hx : x ∈ Metric.sphere 0 1 := by simp [x]
  have hx' : -x ∈ Metric.sphere 0 1 := by simp [x]
  have hκ' : (κ x : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = (κ (-x) : Matrix (Fin 1) (Fin 1) ℝ) 0 0 :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1).isPreconnected.constant_of_mapsTo
      (T := {1, -1}) (f := fun z => (κ z : Matrix (Fin 1) (Fin 1) ℝ) 0 0)
      (Set.toFinite _).isDiscrete ((continuous_subtype_val.matrix_elem 0 0).comp_continuousOn hκ)
      (fun z _ => entry_eq_or (κ z)) (Metric.sphere_subset_closedBall hx)
      (Metric.sphere_subset_closedBall hx')
  refine ⟨⟨e x, he.mapsTo hx⟩, ⟨e (-x), he.mapsTo hx'⟩, fun h => ?_, fun y => ?_,
    fun b₁ b₂ p₁ p₂ h₁ h₂ => ?_⟩
  · have h₁ := congrFun (congrArg WithLp.ofLp
      (he.injOn hx hx' (congrArg Subtype.val h))) (0 : Fin 1)
    norm_num [x] at h₁
  · obtain ⟨z, hz, hzy⟩ := he.surjOn y.2
    refine (apply_zero_eq_or hz).imp (fun h => Subtype.ext ?_) fun h => Subtype.ext ?_ <;>
      · refine hzy.symm.trans (congrArg e (PiLp.ext fun i => ?_))
        rw [Subsingleton.elim i 0, h]
        simp [x]
  · rw [pointsForward_frame_iff hρ hx (h x hx).2.1 (h x hx).2.2 h₁,
      pointsForward_frame_iff hρ hx' (h (-x) hx').2.1 (h (-x) hx').2.2 h₂, hκ']
    have h₃ : (1 : ℝ) ≠ -1 := by norm_num
    rcases entry_eq_or (κ (-x)) with h | h <;> rw [h] <;> simp [x, h₃, h₃.symm]

/-- Two positive points are not the sphere around a point: their orientations cannot be joined
across an interval. -/
theorem not_isLinkSphere_outwardPair : ¬ outwardPair.IsLinkSphere := fun h => by
  obtain ⟨y₁, y₂, -, -, h⟩ := exists_opposite_signs specialOrthogonalInclusion_one_apply h
  obtain ⟨b₁, p₁, h₁, h₁'⟩ := exists_pointsForward_outwardPair y₁
  obtain ⟨b₂, p₂, h₂, h₂'⟩ := exists_pointsForward_outwardPair y₂
  exact (h b₁ b₂ p₁ p₂ h₁ h₂).1 h₁' h₂'

end ReflectionSanity
