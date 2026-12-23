/-
Tests for the holonomy representation of a fibre.
-/
import Canon.Hyperbolic.FibreHolonomy
import Canon.Lemmas.Hyperbolic.CuspBound
import Canon.Lemmas.Hyperbolic.FibreHolonomy
import Canon.Lemmas.Hyperbolic.FibreMonodromy
import Canon.Lemmas.Hyperbolic.PuncturedPlaneTorus
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.Topology.LocalDegreeNormed

/-!
# Tests for `Hyperbolic.IsFibreHolonomy`

A complete structure with orientation preserving group has a holonomy along the fibre, unique
once the base point is fixed and injective; conjugates of holonomy representations are holonomy
representations, and the holonomy composed with the automorphism induced by the monodromy is
conjugate to the holonomy by a covering isometry, the one read upward along the line at a fixed
point.  The reflection of the punctured plane has no holonomy representation.  For the identity of the punctured plane the mapping torus is a rank two cusp:
the holonomy of the unit circle is a parabolic translation by one period, so the trivial
homomorphism is not a holonomy representation, and the structure does not induce the reversed
orientation.
-/

noncomputable section

namespace Hyperbolic

namespace FibreHolonomySanity

open Filter Topology
open scoped Manifold

universe u

variable {S : Type u} [TopologicalSpace S] {φ : S ≃ₜ S}

/-- Property: a structure with orientation preserving group has one and only one holonomy along
the fibre at each point over the base point. -/
theorem existsUnique_isHolonomyAlong (K : CompleteStructure (MappingTorusB φ))
    (hK : K.Γ ≤ orientationPreserving) {x₀ : S} {q₀ : UpperHalfSpace}
    (hq : K.proj q₀ = MappingTorusB.mk φ (x₀, 0)) :
    ∃! r : FundamentalGroup S x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ,
      IsHolonomyAlong K q₀ r := by
  obtain ⟨r, hr⟩ := exists_isHolonomyAlong K hK hq
  exact ⟨r, hr, fun r' hr' => hr'.unique hr⟩

/-- Property: a holonomy representation is injective. -/
theorem injective_of_isFibreHolonomy [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) 1 S]
    {o : Manifold.Orientation 𝓘(ℝ, ℂ) S} {x₀ : S}
    {r : FundamentalGroup S x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (h : IsFibreHolonomy o φ r) : Function.Injective r := by
  obtain ⟨K, -, q₀, hr⟩ := h
  exact hr.injective

/-- Property: conjugates of a holonomy representation are holonomy representations. -/
theorem isFibreHolonomy_conj [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) 1 S]
    {o : Manifold.Orientation 𝓘(ℝ, ℂ) S} {x₀ : S}
    {r : FundamentalGroup S x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (h : IsFibreHolonomy o φ r) (A : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) :
    IsFibreHolonomy o φ ((MulAut.conj A).toMonoidHom.comp r) :=
  h.conj A

/-- Property: with `φ^*` the automorphism induced by the monodromy and a path back to the base
point, `r ∘ φ^*` is conjugate to `r`. -/
theorem comp_monodromy_isConj [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) 1 S]
    {o : Manifold.Orientation 𝓘(ℝ, ℂ) S} {x₀ : S}
    {r : FundamentalGroup S x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (h : IsFibreHolonomy o φ r) (δ : Path (φ x₀) x₀) :
    ∃ A, ∀ c, r (FundamentalGroup.fundamentalGroupMulEquivOfPath δ
      (FundamentalGroup.map (φ : C(S, S)) x₀ c)) = A * r c * A⁻¹ := by
  obtain ⟨K, hK, q₀, hr⟩ := h
  obtain ⟨A, -, hA⟩ := hr.monodromy_conj hK.1 δ
  exact ⟨A, hA⟩

/-- Value: at a fixed point of the monodromy the direction is that of the line: if the upward
path through the base point lifts to a path from `q₀` to `A⁻¹ q₀`, then `r ∘ φ_* = A⁻¹ r A`. -/
theorem comp_monodromy_of_fixed {x₀ : S} (K : CompleteStructure (MappingTorusB φ))
    (hK : K.Γ ≤ orientationPreserving) (hfix : φ x₀ = x₀) {q₀ : UpperHalfSpace}
    {r : FundamentalGroup S x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (h : IsHolonomyAlong K q₀ r) {L : C(unitInterval, UpperHalfSpace)} (h0 : L 0 = q₀)
    (hL : ∀ t : unitInterval, K.proj (L t) = MappingTorusB.mk φ (x₀, (t : ℝ))) :
    ∃ A, pslIsometry A ∈ K.Γ ∧ L 1 = (pslIsometry A)⁻¹ q₀ ∧
      ∀ c, r (FundamentalGroup.fundamentalGroupMulEquivOfPath ((Path.refl x₀).cast hfix rfl)
        (FundamentalGroup.map (φ : C(S, S)) x₀ c)) = A⁻¹ * r c * A :=
  h.monodromy_conj_of_fixed hK hfix h0 hL

/-- Property: a compatible structure gives a holonomy representation at every base point, and the
representations read from two points of hyperbolic space over the base point are conjugate. -/
theorem isHolonomyAlong_conj {x₀ : S} (K : CompleteStructure (MappingTorusB φ))
    {q₀ q₁ : UpperHalfSpace}
    {r r' : FundamentalGroup S x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (hK : K.Γ ≤ orientationPreserving)
    (h : IsHolonomyAlong K q₀ r) (h' : IsHolonomyAlong K q₁ r') :
    ∃ A, r' = (MulAut.conj A).toMonoidHom.comp r := by
  obtain ⟨g, hg, rfl⟩ := K.proj_eq_iff_exists_mem.1 (h.1.trans h'.1.symm)
  obtain ⟨A, hA⟩ := exists_pslIsometry_eq (hK hg)
  refine ⟨A, h'.unique ⟨h'.1, fun γ => ⟨?_, fun L h0 hL => ?_⟩⟩⟩
  · rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, map_mul, map_mul,
      map_inv, hA]
    exact K.Γ.mul_mem (K.Γ.mul_mem hg (h.2 γ).1) (K.Γ.inv_mem hg)
  · have h1 := (h.2 γ).2 ((⟨⇑(g⁻¹ : UpperHalfSpace ≃ᵢ UpperHalfSpace), g.symm.continuous⟩ :
        C(UpperHalfSpace, UpperHalfSpace)).comp L)
      (show g⁻¹ (L 0) = q₀ by rw [h0, IsometryEquiv.inv_apply_self]) fun t => by
        show K.proj (g⁻¹ (L t)) = _
        rw [K.proj_apply_of_mem (K.Γ.inv_mem hg), hL t]
    have h2 : g⁻¹ (L 1) = (pslIsometry (r (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk γ))))⁻¹ q₀ := h1
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, map_mul, map_mul,
      map_inv, hA]
    simp only [mul_inv_rev, inv_inv, IsometryEquiv.mul_apply, IsometryEquiv.inv_apply_self]
    rw [← h2, IsometryEquiv.apply_inv_self]

/-! ### The punctured plane -/

/-- Example: the structure of the cusp induces the orientation of the plane followed by the
line. -/
theorem isOrientedFor_puncturedTorusStructure :
    IsOrientedFor puncturedOrientation (Homeomorph.refl punctured) puncturedTorusStructure := by
  refine ⟨closure_pair_translation_le_orientationPreserving 1 Complex.I, fun c t => ?_⟩
  obtain ⟨D, a, h1, h2, h3, h4, h5, h6⟩ := exists_oriented_section c t
  exact ⟨D, toPunctured, a, h1, Eventually.of_forall h2, h3, h4, h5, h6⟩

/-- The class of the unit circle of the punctured plane. -/
def circleClass : FundamentalGroup punctured puncturedBase :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk puncturedLoop)

/-- The translation by `b`, in `PSL(2, ℂ)`. -/
def pslTranslation (b : ℂ) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ :=
  (translationMatrix b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)

/-- Value: along the fibre of the cusp the unit circle has as holonomy the translation by `-1`,
for its lift from `(0, 1)` ends at `(1, 1)`. -/
theorem isHolonomyAlong_circleClass
    {r : FundamentalGroup punctured puncturedBase →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (h : IsHolonomyAlong puncturedTorusStructure puncturedLiftBase r) :
    r circleClass = pslTranslation (-1) := by
  obtain ⟨hmem, hlift⟩ := h.2 puncturedLoop
  have h1 := hlift puncturedLoopLift (UpperHalfSpace.ext (by simp [puncturedLoopLift,
    puncturedLiftBase]) rfl) proj_puncturedLoopLift
  obtain ⟨m, n, hmn⟩ := mem_closure_pair_translation.1 hmem
  refine pslIsometry_injective_of_moebius ?_
  show pslIsometry (r circleClass) = moebius (translationMatrix (-1))
  rw [moebius_translationMatrix]
  show pslIsometry (r (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk puncturedLoop))) = _
  rw [hmn] at h1 ⊢
  have h2 : translation (m * 1 + n * Complex.I) (puncturedLoopLift 1) = puncturedLiftBase := by
    rw [h1, IsometryEquiv.apply_inv_self]
  have h3 := congrArg UpperHalfSpace.z h2
  congr 1
  simp [puncturedLoopLift, puncturedLiftBase] at h3 ⊢
  linear_combination h3

/-- Example: the mapping torus of the identity of the punctured plane has a holonomy
representation, and it sends the unit circle to a parabolic translation by `-1`. -/
theorem exists_isFibreHolonomy_punctured :
    ∃ r : FundamentalGroup punctured puncturedBase →*
        Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ,
      IsFibreHolonomy puncturedOrientation (Homeomorph.refl punctured) r ∧
        r circleClass = pslTranslation (-1) := by
  obtain ⟨r, hr⟩ := exists_isHolonomyAlong puncturedTorusStructure
    isOrientedFor_puncturedTorusStructure.1 proj_puncturedLiftBase
  exact ⟨r, ⟨_, isOrientedFor_puncturedTorusStructure, _, hr⟩, isHolonomyAlong_circleClass hr⟩

/-- Example: the structure of the cusp has a holonomy along the fibre at the point `(0, 1)`. -/
theorem exists_isHolonomyAlong_punctured :
    ∃ r : FundamentalGroup punctured puncturedBase →*
        Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ,
      IsHolonomyAlong puncturedTorusStructure puncturedLiftBase r :=
  exists_isHolonomyAlong puncturedTorusStructure isOrientedFor_puncturedTorusStructure.1
    proj_puncturedLiftBase

/-- Non-example: the trivial homomorphism is not a holonomy representation of the identity of
the punctured plane. -/
theorem not_isFibreHolonomy_one :
    ¬ IsFibreHolonomy puncturedOrientation (Homeomorph.refl punctured)
      (1 : FundamentalGroup punctured puncturedBase →*
        Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) := by
  intro h
  obtain ⟨r, -, hr⟩ := exists_isFibreHolonomy_punctured
  rw [show circleClass = 1 from injective_of_isFibreHolonomy h rfl, map_one] at hr
  have h1 := congrArg (fun g => (pslIsometry g puncturedLiftBase).z) hr
  simp only [map_one, pslTranslation] at h1
  rw [show pslIsometry (translationMatrix (-1) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) =
    translation (-1) from moebius_translationMatrix (-1)] at h1
  simp [puncturedLiftBase] at h1

/-- Non-example: the reflection of the punctured plane has no holonomy representation, though
the identity has one: the covering isometry of the upward path would conjugate a parabolic to its
inverse. -/
theorem not_isFibreHolonomy_conjPunctured
    (r : FundamentalGroup punctured puncturedBase →*
      Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) :
    ¬ IsFibreHolonomy puncturedOrientation conjPunctured r := by
  rintro ⟨K, hK, q₀, hr⟩
  obtain ⟨A, hA, hconj⟩ :=
    hr.monodromy_conj hK.1 ((Path.refl puncturedBase).cast conjPunctured_base rfl)
  have e := hconj circleClass
  rw [circleClass, conjPunctured_loop, map_inv] at e
  refine ne_inv_conj_of_free K.free hA ?_ e.symm
  rw [← map_mul]
  intro h1
  have h2 : circleClass * circleClass = 1 := hr.injective (h1.trans (map_one r).symm)
  obtain ⟨r₀, -, hr₀⟩ := exists_isFibreHolonomy_punctured
  have h3 := congrArg r₀ h2
  rw [map_mul, hr₀, map_one] at h3
  have h4 := congrArg (fun g => (pslIsometry g puncturedLiftBase).z) h3
  simp only [map_mul, map_one, pslTranslation] at h4
  rw [show pslIsometry (translationMatrix (-1) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) =
    translation (-1) from moebius_translationMatrix (-1)] at h4
  simp [puncturedLiftBase] at h4

/-- Non-example: the structure of the cusp does not induce the reversed orientation. -/
theorem not_isOrientedFor_neg :
    ¬ IsOrientedFor (-puncturedOrientation) (Homeomorph.refl punctured)
      puncturedTorusStructure := by
  rintro ⟨-, h⟩
  obtain ⟨D, e, a, hD, hproj, hea, he, ⟨A, hA, hAo⟩, hdeg⟩ := h puncturedBase 0
  set K := puncturedTorusStructure
  -- near the point, `D` is a translate of the section
  set s : punctured × ℝ → UpperHalfSpace := cuspSection 1
  have hs : ∀ b, K.proj (s b) = MappingTorusB.mk (Homeomorph.refl punctured) b := fun b => by
    rw [proj_puncturedTorusStructure, cuspUnroll_cuspSection one_ne_zero]
  obtain ⟨γ, hγ, hγD⟩ := K.proj_eq_iff_exists_mem.1
    ((hs (puncturedBase, 0)).trans hproj.self_of_nhds.symm)
  obtain ⟨m, n, rfl⟩ := mem_closure_pair_translation.1 hγ
  obtain ⟨U, hU, hinj⟩ := K.proj_isCoveringMap.isLocalHomeomorph.isLocallyInjective (D (puncturedBase, 0))
  have hs0 : ContinuousAt s (puncturedBase, 0) := continuousAt_cuspSection (c := puncturedBase) 0
  have hnear : ∀ᶠ b in 𝓝 (puncturedBase, (0 : ℝ)),
      D b = translation (m * 1 + n * Complex.I) (s b) := by
    have h1 : ∀ᶠ b in 𝓝 (puncturedBase, (0 : ℝ)), D b ∈ U :=
      hD.eventually_mem (hU.mem_nhds hinj.1)
    have h2 : ∀ᶠ b in 𝓝 (puncturedBase, (0 : ℝ)),
        translation (m * 1 + n * Complex.I) (s b) ∈ U :=
      ((translation _).continuous.continuousAt.comp hs0).eventually_mem
        (hU.mem_nhds (by rw [Function.comp_apply, hγD]; exact hinj.1))
    filter_upwards [h1, h2, hproj] with b hb1 hb2 hb3
    exact hinj.2 hb1 hb2 (by rw [K.proj_apply_of_mem hγ, hs, hb3])
  -- the parametrisation read in the plane
  let k : ℂ → ℂ := fun z => (e z : ℂ)
  have hka : k a = 1 := congrArg Subtype.val hea
  set std : _root_.Orientation ℝ ℂ (Fin (Module.finrank ℝ ℂ)) :=
    _root_.Orientation.reindex ℝ ℂ (finCongr Complex.finrank_real_complex.symm) Complex.orientation
  obtain ⟨B, hB, hBo⟩ : ∃ B : ℂ ≃ₗ[ℝ] ℂ,
      (∀ v : ℂ, B v = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e a v) ∧
        _root_.Orientation.map (Fin (Module.finrank ℝ ℂ)) B std = -std :=
    ⟨A, hA, (Manifold.Orientation.reindex_finCongr_self _ _).symm.trans hAo⟩
  have hk : HasFDerivAt k (LinearMap.toContinuousLinearMap (B : ℂ →ₗ[ℝ] ℂ)) a := by
    have hm : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e a := by
      by_contra hn
      have h0 := hB (1 : ℂ)
      rw [mfderiv_zero_of_not_mdifferentiableAt hn] at h0
      exact one_ne_zero (α := ℂ) (B.map_eq_zero_iff.1 h0)
    have h1 : HasFDerivAt k (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e a : ℂ →L[ℝ] ℂ) a := by
      have h2 : HasFDerivWithinAt k (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e a : ℂ →L[ℝ] ℂ)
          (Set.range (𝓘(ℝ, ℂ) : ℂ → ℂ)) a := hm.hasMFDerivAt.2
      rw [ModelWithCorners.range_eq_univ] at h2
      exact hasFDerivWithinAt_univ.1 h2
    exact h1.congr_fderiv (ContinuousLinearMap.ext fun v => (hB v).symm)
  have hdet : LinearMap.det (B : ℂ →ₗ[ℝ] ℂ) < 0 :=
    (Orientation.map_eq_neg_iff_det_neg std B (by simp)).1 hBo
  set L : ℂ × ℝ →L[ℝ] ℂ × ℝ := (sectionDeriv 1).comp
    ((LinearMap.toContinuousLinearMap (B : ℂ →ₗ[ℝ] ℂ)).prodMap (ContinuousLinearMap.id ℝ ℝ))
  have hL : L.det < 0 := by
    show LinearMap.det ((sectionDeriv 1 : ℂ × ℝ →ₗ[ℝ] ℂ × ℝ) ∘ₗ
      (B : ℂ →ₗ[ℝ] ℂ).prodMap LinearMap.id) < 0
    rw [LinearMap.det_comp, LinearMap.det_prodMap, LinearMap.det_id, mul_one]
    exact mul_neg_of_pos_of_neg (det_sectionDeriv_pos one_ne_zero) hdet
  refine not_isOrientationPreservingAt_of_hasFDerivAt_of_det_neg ?_ hL hdeg
  have hG := (hasFDerivAt_cuspSection (one_ne_zero (α := ℂ)) 0)
  have hcomp : HasFDerivAt
      (fun y : ℂ × ℝ => ((m * 1 + n * Complex.I : ℂ), (0 : ℝ)) +
        UpperHalfSpace.coords (s (toPunctured (k y.1), y.2))) L (a, 0) := by
    refine HasFDerivAt.const_add _ ?_
    have hk' : HasFDerivAt (fun y : ℂ × ℝ => (k y.1, y.2))
        ((LinearMap.toContinuousLinearMap (B : ℂ →ₗ[ℝ] ℂ)).prodMap (ContinuousLinearMap.id ℝ ℝ))
        (a, 0) :=
      hk.prodMap (p := (a, 0)) (hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ))
    rw [← hka] at hG
    have := hG.comp (a, 0) hk'
    simpa [Function.comp_def, hka, s, L] using this
  refine hcomp.congr_of_eventuallyEq ?_
  have he' : ContinuousAt (fun y : ℂ × ℝ => (e y.1, y.2)) (a, 0) :=
    (he.self_of_nhds.comp' continuousAt_fst).prodMk continuousAt_snd
  have h3 : ∀ᶠ y in 𝓝 (a, (0 : ℝ)), D (e y.1, y.2) =
      translation (m * 1 + n * Complex.I) (s (e y.1, y.2)) :=
    he'.eventually (show ∀ᶠ b in 𝓝 (e a, (0 : ℝ)), D b =
      translation (m * 1 + n * Complex.I) (s b) by rw [hea]; exact hnear)
  filter_upwards [h3] with y hy
  rw [hy]
  have hk0 : toPunctured (k y.1) = e y.1 := by
    exact Subtype.ext (toPunctured_eventually (e y.1).2).self_of_nhds
  rw [hk0]
  refine Prod.ext ?_ ?_ <;> simp [UpperHalfSpace.coords, add_comm]

end FibreHolonomySanity

end Hyperbolic

end
