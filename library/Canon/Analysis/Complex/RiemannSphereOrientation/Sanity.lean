/-
Tests for orientation-preserving homeomorphisms of the Riemann sphere.
-/
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Canon.Analysis.Complex.RiemannSphereOrientation
import Canon.Lemmas.RiemannSurface.SphereCharts
import Canon.Lemmas.Topology.LocalDegreeDichotomy
import Canon.Lemmas.Topology.ConeExtension
import Canon.Lemmas.Topology.LocalDegreeFibred
import Canon.Lemmas.Topology.LocalDegreeTransport
import Canon.Lemmas.Topology.PlanarLocalDegree

/-!
# Tests for `RiemannSphere.IsOrientationPreserving`

One finite point decides; the notion is closed under composition and gives back, for a
homeomorphism fixing `∞`, local degree one on the whole plane. Affine maps and the inversion
`z ↦ 1 / z` preserve orientation; conjugation, alone or after the inversion, does not. Through any
homeomorphism with the round sphere it is `Sphere.IsOrientationPreserving`.
-/

noncomputable section

namespace RiemannSphere.Sanity

open Set Topology Filter
open scoped ComplexConjugate

/-- The finite values of a homeomorphism of the sphere, in the coordinate of the plane. -/
def coordinate (f : OnePoint ℂ ≃ₜ OnePoint ℂ) (u : ℂ) : ℂ := (f (u : OnePoint ℂ)).elim 0 id

theorem coordinate_eq {f : OnePoint ℂ ≃ₜ OnePoint ℂ} {u v : ℂ} (h : f (u : OnePoint ℂ) = (v : OnePoint ℂ)) :
    coordinate f u = v := by
  simp [coordinate, h]

/-- The points of the plane with finite image. -/
def finiteSet (f : OnePoint ℂ ≃ₜ OnePoint ℂ) : Set ℂ := {u | f (u : OnePoint ℂ) ≠ OnePoint.infty}

theorem isOpen_finiteSet (f : OnePoint ℂ ≃ₜ OnePoint ℂ) : IsOpen (finiteSet f) :=
  isOpen_ne.preimage (f.continuous.comp OnePoint.continuous_coe)

theorem exists_image_of_mem_finiteSet {f : OnePoint ℂ ≃ₜ OnePoint ℂ} {u : ℂ} (hu : u ∈ finiteSet f) :
    ∃ v : ℂ, f (u : OnePoint ℂ) = (v : OnePoint ℂ) := by
  obtain ⟨v, hv⟩ := OnePoint.ne_infty_iff_exists.1 hu
  exact ⟨v, hv.symm⟩

theorem continuousOn_coordinate (f : OnePoint ℂ ≃ₜ OnePoint ℂ) : ContinuousOn (coordinate f) (finiteSet f) := by
  intro u hu
  obtain ⟨v, hv⟩ := exists_image_of_mem_finiteSet hu
  refine ContinuousAt.continuousWithinAt ?_
  refine (OnePoint.isOpenEmbedding_coe (X := ℂ)).isEmbedding.continuousAt_iff.2 ?_
  refine (f.continuous.comp OnePoint.continuous_coe).continuousAt.congr ?_
  filter_upwards [(isOpen_finiteSet f).mem_nhds hu] with w hw
  obtain ⟨z, hz⟩ := exists_image_of_mem_finiteSet hw
  simp [coordinate_eq hz, hz]

theorem injOn_coordinate (f : OnePoint ℂ ≃ₜ OnePoint ℂ) : InjOn (coordinate f) (finiteSet f) := by
  intro a ha b hb hab
  obtain ⟨p, hp⟩ := exists_image_of_mem_finiteSet ha
  obtain ⟨q, hq⟩ := exists_image_of_mem_finiteSet hb
  rw [coordinate_eq hp, coordinate_eq hq] at hab
  exact OnePoint.coe_injective (f.injective (by rw [hp, hq, hab]))

theorem isPreconnected_finiteSet (f : OnePoint ℂ ≃ₜ OnePoint ℂ) : IsPreconnected (finiteSet f) := by
  have hs : ({u : ℂ | f (u : OnePoint ℂ) = OnePoint.infty}).Countable := by
    refine Set.Subsingleton.countable fun a ha b hb => ?_
    exact OnePoint.coe_injective (f.injective (ha.trans hb.symm))
  have h := (hs.isConnected_compl_of_one_lt_rank (by simp [Complex.rank_real_complex])).isPreconnected
  exact h

/-- One point decides: a homeomorphism of the sphere with local degree one at one finite point
with finite image preserves orientation. -/
theorem isOrientationPreserving_of_exists {f : OnePoint ℂ ≃ₜ OnePoint ℂ} {x y : ℂ} (hxy : f (x : OnePoint ℂ) = (y : OnePoint ℂ))
    (h : IsOrientationPreservingAt (coordinate f) x) : IsOrientationPreserving f := by
  intro a b hab
  refine LocalDegree.isOrientationPreservingAt_of_isPreconnected
    (by rw [Complex.finrank_real_complex]) (isOpen_finiteSet f) (continuousOn_coordinate f)
    (injOn_coordinate f) (isPreconnected_finiteSet f) subset_rfl ?_ ?_ h
  · show f (x : OnePoint ℂ) ≠ _; rw [hxy]; exact OnePoint.coe_ne_infty y
  · show f (a : OnePoint ℂ) ≠ _; rw [hab]; exact OnePoint.coe_ne_infty b

/-- For a homeomorphism fixing `∞` the notion is local degree one at every point of the plane. -/
theorem isOrientationPreserving_onePointCongr_iff (e : ℂ ≃ₜ ℂ) :
    IsOrientationPreserving e.onePointCongr ↔ ∀ z, IsOrientationPreservingAt e z := by
  refine ⟨fun h z => ?_, fun h x y _ => ?_⟩
  · exact h z (e z) rfl
  · exact h x

/-- The identity preserves orientation. -/
theorem isOrientationPreserving_refl : IsOrientationPreserving (Homeomorph.refl (OnePoint ℂ)) :=
  fun x _ _ => isOrientationPreservingAt_id x

/-- Affine maps `z ↦ a z + b`, `a ≠ 0`, preserve orientation. -/
theorem isOrientationPreserving_affine {a : ℂ} (ha : a ≠ 0) (b : ℂ) :
    IsOrientationPreserving
      (((Homeomorph.mulLeft₀ a ha).trans (Homeomorph.addRight b)).onePointCongr) := by
  rw [isOrientationPreserving_onePointCongr_iff]
  intro z
  refine (Complex.isOrientationPreservingAt_of_hasDerivAt
    (((hasDerivAt_id z).const_mul a).add_const b) (by simpa using ha) ?_).congr ?_
  · exact Eventually.of_forall fun _ => (by fun_prop)
  · exact Eventually.of_forall fun w => by simp

/-- The inversion `z ↦ 1 / z`, which exchanges `0` and `∞`, preserves orientation. -/
theorem isOrientationPreserving_inv :
    IsOrientationPreserving Canon.Models.RiemannSphereOnePoint.sphereInvHomeomorph := by
  refine isOrientationPreserving_of_exists (x := 1) (y := 1⁻¹)
    (Canon.Models.RiemannSphereOnePoint.sphereInv_coe_of_ne one_ne_zero) ?_
  have h : IsOrientationPreservingAt (fun w : ℂ => w⁻¹) 1 :=
    Complex.isOrientationPreservingAt_of_hasDerivAt (hasDerivAt_inv one_ne_zero) (by norm_num)
      (by filter_upwards [isOpen_ne.mem_nhds (one_ne_zero (α := ℂ))] with w hw
          exact continuousAt_inv₀ hw)
  refine h.congr ?_
  filter_upwards [isOpen_ne.mem_nhds (one_ne_zero (α := ℂ))] with w hw
  exact (coordinate_eq (f := Canon.Models.RiemannSphereOnePoint.sphereInvHomeomorph)
    (Canon.Models.RiemannSphereOnePoint.sphereInv_coe_of_ne hw)).symm

/-- Complex conjugation, as a homeomorphism of the sphere. -/
def conjSphere : OnePoint ℂ ≃ₜ OnePoint ℂ := Complex.conjLIE.toHomeomorph.onePointCongr

/-- Conjugation does not preserve orientation. -/
theorem not_isOrientationPreserving_conj : ¬ IsOrientationPreserving conjSphere := by
  intro h
  refine not_isOrientationPreservingAt_of_hasFDerivAt
    (g := Complex.conjLIE) (x := (0 : ℂ)) (L := (Complex.conjLIE : ℂ →L[ℝ] ℂ))
    (Complex.conjLIE : ℂ →L[ℝ] ℂ).hasFDerivAt ?_
    ((isOrientationPreserving_onePointCongr_iff _).1 h 0)
  show LinearMap.det (Complex.conjLIE.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) < 0
  simp

/-- Homeomorphisms preserving orientation compose to one that preserves it. -/
theorem isOrientationPreserving_trans {f g : OnePoint ℂ ≃ₜ OnePoint ℂ} (hf : IsOrientationPreserving f)
    (hg : IsOrientationPreserving g) : IsOrientationPreserving (f.trans g) := by
  have hs : ({u : ℂ | f (u : OnePoint ℂ) = OnePoint.infty} ∪
      {u : ℂ | g (f (u : OnePoint ℂ)) = OnePoint.infty}).Finite := by
    refine (Set.Subsingleton.finite fun a ha b hb => ?_).union
      (Set.Subsingleton.finite fun a ha b hb => ?_)
    · exact OnePoint.coe_injective (f.injective (ha.trans hb.symm))
    · exact OnePoint.coe_injective (f.injective (g.injective (ha.trans hb.symm)))
  obtain ⟨x, hx⟩ := hs.exists_notMem
  simp only [mem_union, mem_ofPred_eq, not_or] at hx
  obtain ⟨y, hy⟩ := exists_image_of_mem_finiteSet (f := f) hx.1
  obtain ⟨z, hz⟩ := exists_image_of_mem_finiteSet (f := g) (u := y) (show g (y : OnePoint ℂ) ≠ _ by
    rw [← hy]; exact hx.2)
  refine isOrientationPreserving_of_exists (x := x) (y := z) (by simp [hy, hz]) ?_
  have hfx : coordinate f x = y := coordinate_eq hy
  have hk : IsOrientationPreservingAt (coordinate g) (coordinate f x) := hfx ▸ hg y z hz
  refine (hk.comp (hf x y hy)).congr ?_
  filter_upwards [(isOpen_finiteSet f).mem_nhds (show x ∈ finiteSet f from hx.1)] with w hw
  obtain ⟨v, hv⟩ := exists_image_of_mem_finiteSet hw
  simp [coordinate, hv]

/-- The inversion followed by conjugation, which moves `∞`, does not preserve orientation. -/
theorem not_isOrientationPreserving_inv_trans_conj :
    ¬ IsOrientationPreserving
      (Canon.Models.RiemannSphereOnePoint.sphereInvHomeomorph.trans conjSphere) := by
  intro h
  refine not_isOrientationPreserving_conj ?_
  have h' := isOrientationPreserving_trans isOrientationPreserving_inv h
  convert h'
  ext x
  simp [Canon.Models.RiemannSphereOnePoint.sphereInvHomeomorph,
    Canon.Models.RiemannSphereOnePoint.sphereInv_sphereInv]

section Link

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Two maps intertwined by a map of local degree one have local degree one together. -/
theorem isOrientationPreservingAt_iff_of_intertwined [FiniteDimensional ℝ E] {P G A : E → E}
    {D : Set E} {a : E} (hD : IsOpen D) (hPc : ContinuousOn P D) (hPi : InjOn P D)
    (ha : a ∈ D) (hAa : A a ∈ D) (hP : IsOrientationPreservingAt P a)
    (hP' : IsOrientationPreservingAt P (A a)) (hA : ContinuousAt A a) (h : G ∘ P =ᶠ[𝓝 a] P ∘ A) :
    IsOrientationPreservingAt G (P a) ↔ IsOrientationPreservingAt A a := by
  refine ⟨fun hG => ((hG.comp hP).congr h).of_comp_left hP' hD hPc hPi hAa hA, fun hA' => ?_⟩
  exact ((hP'.comp hA').congr h.symm).of_comp_right hP hD hPc hPi ha

/-- Through any homeomorphism with the round sphere of a three-dimensional inner product space,
the notion is `Sphere.IsOrientationPreserving`. -/
theorem isOrientationPreserving_iff_sphere [FiniteDimensional ℝ E]
    (hE : Module.finrank ℝ E = 3) (e : OnePoint ℂ ≃ₜ Metric.sphere (0 : E) 1)
    (f : OnePoint ℂ ≃ₜ OnePoint ℂ) :
    IsOrientationPreserving f ↔ Sphere.IsOrientationPreserving
      (fun p : (univ : Set (Metric.sphere (0 : E) 1)) =>
        (⟨e (f (e.symm p.1)), mem_univ _⟩ : (univ : Set (Metric.sphere (0 : E) 1)))) := by
  set h : ↥(univ : Set (Metric.sphere (0 : E) 1)) → ↥(univ : Set (Metric.sphere (0 : E) 1)) :=
    fun p => ⟨e (f (e.symm p.1)), mem_univ _⟩ with hh
  set G : E → E := Sphere.coneExtension h
  have hGsmul : ∀ (x : OnePoint ℂ) (t : ℝ), 0 < t → G (t • (e x : E)) = t • (e (f x) : E) := by
    intro x t ht
    have := Sphere.coneExtension_smul h ⟨e x, mem_univ _⟩ ht
    simpa [hh] using this
  have hray : ∀ y : E, y ≠ 0 → ∃ x : OnePoint ℂ, (e x : E) = ‖y‖⁻¹ • y := fun y hy =>
    ⟨e.symm ⟨‖y‖⁻¹ • y, by simp [norm_smul, hy]⟩, by simp⟩
  have hsph : ∀ x, ‖(e x : E)‖ = 1 := fun x => norm_eq_of_mem_sphere (e x)
  have hN : IsOpen {y : E | y ≠ 0} := isOpen_ne
  have hGeq : ∀ y : E, ∀ hy : y ≠ 0,
      G y = ‖y‖ • (e (f (e.symm ⟨‖y‖⁻¹ • y, by simp [norm_smul, hy]⟩)) : E) := by
    intro y hy
    have := hGsmul (e.symm ⟨‖y‖⁻¹ • y, by simp [norm_smul, hy]⟩) ‖y‖ (norm_pos_iff.2 hy)
    rwa [Homeomorph.apply_symm_apply, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hy),
      one_smul] at this
  have hGc : ContinuousOn G {y : E | y ≠ 0} := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.congr ?_ fun y => (hGeq y.1 y.2).symm
    refine (continuous_norm.comp continuous_subtype_val).smul (continuous_subtype_val.comp
      (e.continuous.comp (f.continuous.comp (e.symm.continuous.comp
        ((((continuous_norm.comp continuous_subtype_val).inv₀ fun y =>
          norm_ne_zero_iff.2 y.2).smul continuous_subtype_val).subtype_mk _)))))
  have hGi : InjOn G {y : E | y ≠ 0} := by
    intro a ha b hb hab
    obtain ⟨x, hx⟩ := hray a ha
    obtain ⟨x', hx'⟩ := hray b hb
    have ea : a = ‖a‖ • (e x : E) := by
      rw [hx, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 ha), one_smul]
    have eb : b = ‖b‖ • (e x' : E) := by
      rw [hx', smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hb), one_smul]
    rw [ea, eb, hGsmul _ _ (norm_pos_iff.2 ha), hGsmul _ _ (norm_pos_iff.2 hb)] at hab
    have hn := congrArg norm hab
    rw [norm_smul, norm_smul, hsph, hsph, mul_one, mul_one, norm_norm, norm_norm] at hn
    rw [hn] at hab
    have := f.injective (e.injective (Subtype.ext
      (smul_right_injective E (norm_ne_zero_iff.2 hb) hab)))
    rw [ea, eb, hn, this]
  -- the local coordinates `(z, t) ↦ (1 + t) e z`
  let L : (ℂ × ℝ) ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq
    (by simp [hE, Module.finrank_prod, Complex.finrank_real_complex])
  let D : Set E := L.symm ⁻¹' {q : ℂ × ℝ | -1 < q.2}
  let P : E → E := fun u => (1 + (L.symm u).2) • (e ((L.symm u).1 : OnePoint ℂ) : E)
  have hD : IsOpen D := (isOpen_lt continuous_const continuous_snd).preimage L.symm.continuous
  have hDc : IsPreconnected D :=
    ((convex_halfSpace_gt (LinearMap.snd ℝ ℂ ℝ).isLinear (-1)).linear_preimage
      (L.symm : E →ₗ[ℝ] ℂ × ℝ)).isPreconnected
  have hPc : ContinuousOn P D := by
    refine Continuous.continuousOn ?_
    exact ((continuous_const.add (continuous_snd.comp L.symm.continuous))).smul
      (continuous_subtype_val.comp (e.continuous.comp
        (OnePoint.continuous_coe.comp (continuous_fst.comp L.symm.continuous))))
  have hPi : InjOn P D := by
    intro a ha b hb hab
    have hn := congrArg norm hab
    rw [norm_smul, norm_smul, hsph, hsph, mul_one, mul_one,
      Real.norm_of_nonneg (by linarith [show -1 < (L.symm a).2 from ha]),
      Real.norm_of_nonneg (by linarith [show -1 < (L.symm b).2 from hb])] at hn
    have h2 : (L.symm a).2 = (L.symm b).2 := by linarith
    simp only [P] at hab
    rw [h2] at hab
    have h1 := OnePoint.coe_injective (e.injective (Subtype.ext (smul_right_injective E
      (ne_of_gt (by linarith [show -1 < (L.symm b).2 from hb])) hab)))
    exact L.symm.injective (Prod.ext h1 h2)
  have hrank : 2 ≤ Module.finrank ℝ E := by omega
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let R : E ≃ₗᵢ[ℝ] E := (ℝ ∙ v)ᗮ.reflection
  have hR : LinearMap.det (R.toLinearEquiv : E →ₗ[ℝ] E) = -1 :=
    SphereDegree.det_reflection_orthogonal_singleton hv
  have hmem : ∀ z : ℂ, L (z, 0) ∈ D := fun z => by simp [D]
  -- the equivalence at a point with finite image
  have key : ∀ z w : ℂ, f (z : OnePoint ℂ) = (w : OnePoint ℂ) →
      (IsOrientationPreservingAt G (e (z : OnePoint ℂ) : E) ↔
        IsOrientationPreservingAt (coordinate f) z) := by
    intro z w hzw
    let A : E → E := L ∘ Prod.map (coordinate f) id ∘ L.symm
    have hAa : A (L (z, 0)) = L (w, 0) := by simp [A, coordinate_eq hzw]
    have hz : z ∈ finiteSet f := by
      show f (z : OnePoint ℂ) ≠ _; rw [hzw]; exact OnePoint.coe_ne_infty w
    have hev : ∀ᶠ q : ℂ × ℝ in 𝓝 (z, 0), q.1 ∈ finiteSet f :=
      continuous_fst.continuousAt.eventually_mem ((isOpen_finiteSet f).mem_nhds hz)
    have hAc : ContinuousAt A (L (z, 0)) := by
      refine L.continuous.continuousAt.comp (ContinuousAt.comp ?_ L.symm.continuous.continuousAt)
      rw [L.symm_apply_apply]
      exact ContinuousAt.prodMap'
        ((continuousOn_coordinate f).continuousAt ((isOpen_finiteSet f).mem_nhds hz))
        continuousAt_id
    have heq : G ∘ P =ᶠ[𝓝 (L (z, 0))] P ∘ A := by
      have h1 : Tendsto L.symm (𝓝 (L (z, 0))) (𝓝 (z, 0)) := by
        simpa using L.symm.continuous.tendsto (L (z, 0))
      filter_upwards [hD.mem_nhds (hmem z), h1.eventually hev] with u hu hu'
      obtain ⟨c, hc⟩ := exists_image_of_mem_finiteSet hu'
      show G ((1 + (L.symm u).2) • (e ((L.symm u).1 : OnePoint ℂ) : E)) = _
      rw [hGsmul _ _ (by linarith [show -1 < (L.symm u).2 from hu]), hc]
      simp [P, A, coordinate_eq hc]
    have hA : IsOrientationPreservingAt A (L (z, 0)) ↔
        IsOrientationPreservingAt (coordinate f) z := by
      rw [isOrientationPreservingAt_conj_iff L]
      refine ⟨fun hp => ?_, fun hp => hp.prodMap (isOrientationPreservingAt_id (0 : ℝ))⟩
      have hfib : ∀ᶠ q : ℂ × ℝ in 𝓝 (z, 0),
          (Prod.map (coordinate f) id q).1 = (Prod.map (coordinate f) id (z, (0 : ℝ))).1 →
            q.1 = z :=
        hev.mono fun q hq h0 => injOn_coordinate f hq hz h0
      rcases hp.signs_of_fibred hfib (d := 1) (Or.inl rfl) (isOpen_finiteSet f) hz
        (continuousOn_coordinate f) (injOn_coordinate f) (s := univ) univ_mem
        continuousOn_id (fun a _ b _ hab => by simpa using hab) with ⟨-, h'⟩ | ⟨h', -⟩
      · exact h'
      · norm_num at h'
    have hPz : P (L (z, 0)) = (e (z : OnePoint ℂ) : E) := by simp [P]
    rcases LocalDegree.isOrientationPreservingAt_or_comp hrank hD hPc hPi (hmem z) R hR with hP | hP
    · have hP' := LocalDegree.isOrientationPreservingAt_of_isPreconnected hrank hD hPc hPi hDc
        subset_rfl (hmem z) (hmem w) hP
      rw [← hA, ← hPz]
      exact isOrientationPreservingAt_iff_of_intertwined hD hPc hPi (hmem z)
        (by rw [hAa]; exact hmem w) hP (by rwa [hAa]) hAc heq
    · have hRc : ContinuousOn (R ∘ P) D := R.continuous.comp_continuousOn hPc
      have hRi : InjOn (R ∘ P) D := fun a ha b hb e' => hPi ha hb (R.injective e')
      have hP' := LocalDegree.isOrientationPreservingAt_of_isPreconnected hrank hD hRc hRi hDc
        subset_rfl (hmem z) (hmem w) hP
      rw [← hA, ← isOrientationPreservingAt_conj_iff R.toContinuousLinearEquiv, ← hPz]
      refine isOrientationPreservingAt_iff_of_intertwined (P := R ∘ P) hD hRc hRi (hmem z)
        (by rw [hAa]; exact hmem w) hP (by rwa [hAa]) hAc ?_
      · filter_upwards [heq] with u hu
        simp only [Function.comp_apply] at hu ⊢
        rw [← hu]
        simp
  obtain ⟨x₀, y₀, hxy⟩ : ∃ x y : ℂ, f (x : OnePoint ℂ) = (y : OnePoint ℂ) := by
    by_contra hcon
    push Not at hcon
    have : ∀ x : ℂ, f (x : OnePoint ℂ) = OnePoint.infty := fun x => by
      by_contra hx
      obtain ⟨y, hy⟩ := OnePoint.ne_infty_iff_exists.1 hx
      exact hcon x y hy.symm
    exact zero_ne_one (OnePoint.coe_injective (f.injective ((this 0).trans (this 1).symm)))
  rw [Sphere.isOrientationPreserving_iff_forall_coneExtension isOpen_univ]
  refine ⟨fun hf p => ?_, fun hs => isOrientationPreserving_of_exists hxy
    ((key x₀ y₀ hxy).1 (hs ⟨e (x₀ : OnePoint ℂ), mem_univ _⟩))⟩
  exact LocalDegree.isOrientationPreservingAt_of_isPreconnected hrank hN hGc hGi
    (isPathConnected_compl_singleton_of_one_lt_rank
      (by rw [← Module.finrank_eq_rank, hE]; norm_num) 0).isConnected.isPreconnected
    subset_rfl (ne_zero_of_mem_unit_sphere (e (x₀ : OnePoint ℂ)))
    (ne_zero_of_mem_unit_sphere p.1) ((key x₀ y₀ hxy).2 (hf x₀ y₀ hxy))

/-- Such homeomorphisms with the round sphere exist. -/
theorem nonempty_homeomorph_roundSphere :
    Nonempty (OnePoint ℂ ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  ⟨onePointEquivSphereOfFinrankEq (by simp [Complex.finrank_real_complex])⟩

end Link

end RiemannSphere.Sanity

end
