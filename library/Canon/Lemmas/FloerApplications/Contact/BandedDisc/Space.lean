/-
The plane disc with bands glued across pairs of its ends.
-/
import Canon.Lemmas.FloerApplications.Contact.BandedDisc.Plane
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.OpenGluing
import Canon.Lemmas.Manifold.OpenGluingDesc
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.OpensMap
import Canon.Lemmas.Manifold.Orientation.SignDet
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.Complex

/-!
# The plane disc with bands

For a pairing `e` of the `2 d` ends of the disc into `d` pairs, the open disc of radius `√5` and
`d` open bands are glued: the point `z` of a band is the point with the coordinates `z` of the end
`e (i, true)` when its height is positive and the one with the coordinates `-z` of `e (i, false)`
when it is negative.  The profiles of the disc and of the bands agree on the overlaps.

## Main results

* `FarFloer.Contact.BandedDisc.exists_bandedPlane`: the glued oriented surface with its profile.
-/

open Set Function Filter Complex
open scoped Topology ContDiff Manifold Real

noncomputable section

namespace FarFloer.Contact.BandedDisc

/-- The coordinates of the plane as the model space of surfaces. -/
def planeCoord : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv

/-- The centre of the `i`-th band in the plane of all bands. -/
def bandCentre (i : ℕ) : ℂ := ((10 * i : ℕ) : ℂ)

/-- A band. -/
def band (d : ℕ) : Set ℂ := {z | |z.re| < π / (2 * d) ∧ |z.im| < 1}

/-- A band is open. -/
theorem isOpen_band (d : ℕ) : IsOpen (band d) :=
  (isOpen_lt continuous_re.abs continuous_const).inter
    (isOpen_lt continuous_im.abs continuous_const)

/-- The half turn keeps a band. -/
theorem neg_mem_band {d : ℕ} {z : ℂ} (h : z ∈ band d) : -z ∈ band d := by
  simpa [band] using h

/-- The bands are narrow. -/
theorem abs_re_lt_two {d : ℕ} (hd : 0 < d) {z : ℂ} (hz : z ∈ band d) : |z.re| < 2 := by
  refine hz.1.trans_le ((div_le_iff₀ (by positivity)).2 ?_)
  have : (1 : ℝ) ≤ d := by exact_mod_cast hd
  nlinarith [Real.pi_le_four]

/-- The bands in the plane of all bands are disjoint. -/
theorem eq_of_add_bandCentre {d : ℕ} {i j : Fin d} {z w : ℂ} (hz : z ∈ band d) (hw : w ∈ band d)
    (h : z + bandCentre i = w + bandCentre j) : i = j ∧ z = w := by
  have hd : 0 < d := Fin.pos i
  have h1 := abs_lt.1 (abs_re_lt_two hd hz)
  have h2 := abs_lt.1 (abs_re_lt_two hd hw)
  have hre := congrArg re h
  simp [bandCentre] at hre
  have hij : i = j := Fin.ext (by
    have ha : ((i : ℕ) : ℝ) < j + 1 := by linarith
    have hb : ((j : ℕ) : ℝ) < i + 1 := by linarith
    norm_cast at ha hb
    omega)
  exact ⟨hij, add_right_cancel (hij ▸ h)⟩

/-- The derivative of a map of open sets of the model plane. -/
theorem mfderiv_opens_eq {U V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))} {φ : U → V}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {x : U}
    {L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (h : ∀ᶠ y in 𝓝 x, (φ y : EuclideanSpace ℝ (Fin 2)) = f y)
    (hφ : MDifferentiableAt (𝓡 2) (𝓡 2) φ x) (hf : HasFDerivAt f L x) :
    mfderiv (𝓡 2) (𝓡 2) φ x = L := by
  have h1 := mfderiv_comp x (g := Subtype.val)
    ((contMDiff_subtype_val (U := V) (n := 1)).mdifferentiableAt one_ne_zero) hφ
  have h2 := mfderiv_comp x (f := (Subtype.val : U → _))
    (hf.hasMFDerivAt.mdifferentiableAt)
    ((contMDiff_subtype_val (U := U) (n := 1)).mdifferentiableAt one_ne_zero)
  rw [hf.hasMFDerivAt.mfderiv, Manifold.mfderiv_opens_subtype_val,
    ← Filter.EventuallyEq.mfderiv_eq (f₁ := Subtype.val ∘ φ) (f := f ∘ Subtype.val) h, h1,
    Manifold.mfderiv_opens_subtype_val] at h2
  refine ContinuousLinearMap.ext fun v => ?_
  exact congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => T v) h2

/-- The derivative of an end coordinate has positive determinant. -/
theorem det_endMap_deriv_pos (d j : ℕ) {z : ℂ} (hz : z.im < 5) :
    0 < LinearMap.det ((endMap d j z • ((-(2 * (5 - z.im))⁻¹) • ofRealCLM.comp imCLM +
      I • ofRealCLM.comp reCLM) : ℂ →L[ℝ] ℂ).toLinearMap) := by
  have hA : LinearMap.det (((-(2 * (5 - z.im))⁻¹) • ofRealCLM.comp imCLM +
      I • ofRealCLM.comp reCLM : ℂ →L[ℝ] ℂ)).toLinearMap = (2 * (5 - z.im))⁻¹ := by
    rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, normSq_apply]
  have hc : (endMap d j z • ((-(2 * (5 - z.im))⁻¹) • ofRealCLM.comp imCLM +
      I • ofRealCLM.comp reCLM) : ℂ →L[ℝ] ℂ).toLinearMap =
      (Algebra.lmul ℝ ℂ (endMap d j z)).comp
        ((-(2 * (5 - z.im))⁻¹) • ofRealCLM.comp imCLM +
          I • ofRealCLM.comp reCLM : ℂ →L[ℝ] ℂ).toLinearMap :=
    LinearMap.ext fun v => by simp [Algebra.lmul, mul_add]
  rw [hc, LinearMap.det_comp, hA]
  refine mul_pos ?_ (inv_pos.2 (by linarith))
  rw [show LinearMap.det (Algebra.lmul ℝ ℂ (endMap d j z)) = normSq (endMap d j z) from
    Algebra.norm_complex_apply _]
  exact normSq_pos.2 (exp_ne_zero _)

variable {d : ℕ}

/-- The map that glues a band point of nonzero height into the disc. -/
def gluePoint (e : Fin d × Bool → Fin (2 * d)) (i : Fin d) (z : ℂ) : ℂ :=
  if 0 < z.im then endMap d (e (i, true)) z else endMap d (e (i, false)) (-z)

/-- A glued point lies in the disc. -/
theorem normSq_gluePoint_lt (e : Fin d × Bool → Fin (2 * d)) (i : Fin d) {z : ℂ}
    (hz : z ∈ band d) (h0 : z.im ≠ 0) : normSq (gluePoint e i z) < 5 := by
  have h1 := abs_lt.1 hz.2
  unfold gluePoint
  split_ifs with h
  · rw [normSq_endMap (by linarith)]
    linarith
  · rw [normSq_endMap (by simp only [neg_im]; linarith)]
    simp only [neg_im]
    linarith [lt_of_le_of_ne (not_lt.1 h) h0]

/-- The band profile is the profile at the glued point. -/
theorem profile_gluePoint (e : Fin d × Bool → Fin (2 * d)) (i : Fin d) {z : ℂ}
    (hz : z ∈ band d) : profile d (gluePoint e i z) = bandProfile d z := by
  have h1 := abs_lt.1 hz.2
  unfold gluePoint
  split_ifs with h
  · exact profile_endMap (Fin.pos i) (by linarith)
  · rw [profile_endMap (Fin.pos i) (by simp only [neg_im]; linarith), bandProfile_neg]

/-- Glued points are distinct. -/
theorem gluePoint_injective {e : Fin d × Bool → Fin (2 * d)} (he : Injective e) {i j : Fin d}
    {z w : ℂ} (hz : z ∈ band d) (hw : w ∈ band d) (h : gluePoint e i z = gluePoint e j w) :
    i = j ∧ z = w := by
  have hd : 0 < d := Fin.pos i
  have h1 := abs_lt.1 hz.2
  have h2 := abs_lt.1 hw.2
  have hz' : |(-z).re| < π / (2 * d) := by simpa using hz.1
  have hw' : |(-w).re| < π / (2 * d) := by simpa using hw.1
  unfold gluePoint at h
  split_ifs at h with ha hb hb
  · obtain ⟨hij, hzw⟩ := endMap_eq_endMap hd (e _).2 (e _).2 (by linarith) (by linarith) hz.1 hw.1 h
    exact ⟨(Prod.mk.inj (he (Fin.ext hij))).1, hzw⟩
  · obtain ⟨hij, -⟩ := endMap_eq_endMap hd (e _).2 (e _).2 (by linarith)
      (by simp only [neg_im]; linarith) hz.1 hw' h
    exact absurd (Prod.mk.inj (he (Fin.ext hij))).2 Bool.true_eq_false.mp
  · obtain ⟨hij, -⟩ := endMap_eq_endMap hd (e _).2 (e _).2 (by simp only [neg_im]; linarith)
      (by linarith) hz' hw.1 h
    exact absurd (Prod.mk.inj (he (Fin.ext hij))).2 Bool.false_eq_true.mp
  · obtain ⟨hij, hzw⟩ := endMap_eq_endMap hd (e _).2 (e _).2 (by simp only [neg_im]; linarith)
      (by simp only [neg_im]; linarith) hz' hw' h
    exact ⟨(Prod.mk.inj (he (Fin.ext hij))).1, neg_inj.1 hzw⟩

/-- The gluing is smooth, with a derivative of positive determinant. -/
theorem exists_hasFDerivAt_gluePoint (e : Fin d × Bool → Fin (2 * d)) (i : Fin d) {z : ℂ}
    (hz : z ∈ band d) (h0 : z.im ≠ 0) :
    ContDiffAt ℝ ∞ (gluePoint e i) z ∧
      ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt (gluePoint e i) L z ∧ 0 < LinearMap.det L.toLinearMap := by
  have h1 := abs_lt.1 hz.2
  rcases h0.lt_or_gt with h | h
  · have hev : gluePoint e i =ᶠ[𝓝 z] fun w => endMap d (e (i, false)) (-w) := by
      filter_upwards [(isOpen_lt continuous_im continuous_const).mem_nhds h] with w hw
      exact if_neg (not_lt.2 (le_of_lt hw))
    have hlt : (-z).im < 5 := by simp only [neg_im]; linarith
    refine ⟨((contDiffAt_endMap hlt).comp z contDiffAt_id.neg).congr_of_eventuallyEq hev, _,
      ((hasFDerivAt_endMap hlt).comp z (hasFDerivAt_id z).neg).congr_of_eventuallyEq hev, ?_⟩
    rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    refine mul_pos (det_endMap_deriv_pos d _ hlt) ?_
    rw [show (-ContinuousLinearMap.id ℝ ℂ).toLinearMap = (-1 : ℝ) • LinearMap.id from
      LinearMap.ext fun v => by simp, LinearMap.det_smul, LinearMap.det_id,
      Complex.finrank_real_complex]
    norm_num
  · have hev : gluePoint e i =ᶠ[𝓝 z] endMap d (e (i, true)) := by
      filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds h] with w hw
      exact if_pos hw
    exact ⟨(contDiffAt_endMap (by linarith)).congr_of_eventuallyEq hev, _,
      (hasFDerivAt_endMap (by linarith)).congr_of_eventuallyEq hev,
      det_endMap_deriv_pos d _ (by linarith)⟩

/-- A map of open sets of the model plane that is a map of the plane in coordinates. -/
theorem exists_mfderiv_of_eventually_eq
    {U V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))} {σ : U → V} {p : U} {c : ℂ}
    {g : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ}
    (h : ∀ᶠ q in 𝓝 p, (σ q : EuclideanSpace ℝ (Fin 2)) = planeCoord (g (planeCoord.symm q - c)))
    (hs : ContDiffAt ℝ ∞ g (planeCoord.symm p - c)) (hg : HasFDerivAt g L (planeCoord.symm p - c))
    (hL : 0 < LinearMap.det L.toLinearMap) :
    ContMDiffAt (𝓡 2) (𝓡 2) ∞ σ p ∧
      ∃ L' : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
        mfderiv (𝓡 2) (𝓡 2) σ p = L' ∧ 0 < LinearMap.det L'.toLinearMap := by
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun q => planeCoord (g (planeCoord.symm q - c))
  have hfs : ContDiffAt ℝ ∞ f p :=
    planeCoord.contDiff.contDiffAt.comp (p : EuclideanSpace ℝ (Fin 2))
      (ContDiffAt.comp (g := g) (f := fun q => planeCoord.symm q - c)
        (p : EuclideanSpace ℝ (Fin 2)) hs
        (planeCoord.symm.contDiff.contDiffAt.sub contDiffAt_const))
  have hfd : HasFDerivAt f ((planeCoord : ℂ →L[ℝ] _).comp
      (L.comp (planeCoord.symm : _ →L[ℝ] ℂ))) p :=
    planeCoord.hasFDerivAt.comp (p : EuclideanSpace ℝ (Fin 2))
      (HasFDerivAt.comp (g := g) (f := fun q => planeCoord.symm q - c)
        (p : EuclideanSpace ℝ (Fin 2)) hg (planeCoord.symm.hasFDerivAt.sub_const c))
  have hσs : ContMDiffAt (𝓡 2) (𝓡 2) ∞ σ p := by
    refine Manifold.contMDiffWithinAt_opens_iff.2 ?_
    exact ((hfs.contMDiffAt.comp p (contMDiff_subtype_val p)).congr_of_eventuallyEq h :)
  refine ⟨hσs, _, mfderiv_opens_eq h (hσs.mdifferentiableAt (by simp)) hfd, ?_⟩
  have hconj : ((planeCoord : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
      (L.comp (planeCoord.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ))).toLinearMap =
      (planeCoord.toLinearEquiv : ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).comp
        (L.toLinearMap.comp
          (planeCoord.toLinearEquiv.symm : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℂ)) :=
    LinearMap.ext fun v => by simp only [LinearMap.comp_apply]; rfl
  rw [hconj, LinearMap.det_conj]
  exact hL

/-- A map into an open set of the model plane that is a translate of the coordinates is a local
diffeomorphism. -/
theorem isLocalDiffeomorphAt_planeCoord_add_opens
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))} {φ : ℂ → U} {z : ℂ}
    {c : EuclideanSpace ℝ (Fin 2)}
    (h : ∀ᶠ w in 𝓝 z, (φ w : EuclideanSpace ℝ (Fin 2)) = planeCoord w + c) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ φ z := by
  have hs : ∀ᶠ w in 𝓝 z, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ φ w := by
    filter_upwards [eventually_eventually_nhds.2 h] with w hw
    refine Manifold.contMDiffWithinAt_opens_iff.2 ?_
    exact ((planeCoord.contDiff.add contDiff_const).contMDiff.contMDiffAt.congr_of_eventuallyEq
      hw :)
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint hs ?_
  have h1 := mfderiv_comp z (g := Subtype.val) (f := φ)
    ((contMDiff_subtype_val (U := U) (n := 1)).mdifferentiableAt one_ne_zero)
    (hs.self_of_nhds.mdifferentiableAt (by simp))
  rw [Filter.EventuallyEq.mfderiv_eq (f₁ := Subtype.val ∘ φ) (f := fun w => planeCoord w + c) h,
    (planeCoord.hasFDerivAt.add_const c).hasMFDerivAt.mfderiv,
    Manifold.mfderiv_opens_subtype_val] at h1
  have h2 : (planeCoord : ℂ → EuclideanSpace ℝ (Fin 2)) = mfderiv 𝓘(ℝ, ℂ) (𝓡 2) φ z :=
    funext fun v => congrArg (fun T : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) => T v) h1
  rw [← h2]
  exact planeCoord.bijective

/-- A map into an open set of the model plane that is the coordinates is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_planeCoord_opens
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))} {φ : ℂ → U} {z : ℂ}
    (h : ∀ᶠ w in 𝓝 z, (φ w : EuclideanSpace ℝ (Fin 2)) = planeCoord w) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ φ z :=
  isLocalDiffeomorphAt_planeCoord_add_opens (c := 0) (by simpa using h)

/-- **The plane disc with bands**: an oriented surface with a smooth profile `H`, covered by a
chart of the open disc and one of each band, glued by `gluePoint`. -/
theorem exists_bandedPlane (e : Fin d × Bool → Fin (2 * d)) (he : Injective e) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y)
      (_ : IsManifold (𝓡 2) ∞ Y) (_ : T2Space Y) (_ : Manifold.Orientation (𝓡 2) Y)
      (H : Y → ℝ) (c : ℂ → Y) (b : Fin d → ℂ → Y),
      ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ H ∧
      (∀ ζ, normSq ζ < 5 → IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ c ζ) ∧
      (∀ i, ∀ z ∈ band d, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (b i) z) ∧
      InjOn c {ζ | normSq ζ < 5} ∧
      (∀ i j, ∀ z ∈ band d, ∀ w ∈ band d, b i z = b j w → i = j ∧ z = w) ∧
      (∀ ζ, normSq ζ < 5 → ∀ i, ∀ z ∈ band d,
        (c ζ = b i z ↔ z.im ≠ 0 ∧ gluePoint e i z = ζ)) ∧
      (∀ y, (∃ ζ, normSq ζ < 5 ∧ c ζ = y) ∨ ∃ i, ∃ z ∈ band d, b i z = y) ∧
      (∀ ζ, normSq ζ < 5 → H (c ζ) = profile d ζ) ∧
      ∀ i, ∀ z ∈ band d, H (b i z) = bandProfile d z := by
  classical
  let M : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) :=
    ⟨⋃ i : Fin d, (fun p => planeCoord.symm p - bandCentre i) ⁻¹' band d,
      isOpen_iUnion fun i => (isOpen_band d).preimage (planeCoord.symm.continuous.sub
        continuous_const)⟩
  let N : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) :=
    ⟨{p | normSq (planeCoord.symm p) < 5},
      isOpen_lt (continuous_normSq.comp planeCoord.symm.continuous) continuous_const⟩
  have hzero : (0 : EuclideanSpace ℝ (Fin 2)) ∈ N := by simp [N]
  let o₂ : Manifold.Orientation (𝓡 2) (EuclideanSpace ℝ (Fin 2)) :=
    Manifold.Orientation.ofModel (𝓡 2) (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2))).orientation
  let fN : N → ℝ := fun q => profile d (planeCoord.symm q.1)
  have hfN : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ fN :=
    ((contDiff_profile d).comp planeCoord.symm.contDiff).contMDiff.comp contMDiff_subtype_val
  let toN : ℂ → N := fun ζ =>
    if h : normSq ζ < 5 then ⟨planeCoord ζ, by simpa [N] using h⟩ else ⟨0, hzero⟩
  have htoNv : ∀ ζ, normSq ζ < 5 → (toN ζ : EuclideanSpace ℝ (Fin 2)) = planeCoord ζ :=
    fun ζ h => by simp [toN, h]
  have htoN : ∀ ζ, normSq ζ < 5 → IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ toN ζ :=
    fun ζ h => isLocalDiffeomorphAt_planeCoord_opens
      (eventually_of_mem ((isOpen_lt continuous_normSq continuous_const).mem_nhds h) htoNv)
  have htoNinj : InjOn toN {ζ | normSq ζ < 5} := fun x hx y hy hxy => planeCoord.injective <| by
    rw [← htoNv x hx, ← htoNv y hy, hxy]
  have htoNsurj : ∀ q : N, normSq (planeCoord.symm q.1) < 5 ∧ toN (planeCoord.symm q.1) = q :=
    fun q => ⟨q.2, Subtype.ext ((htoNv _ q.2).trans (planeCoord.apply_symm_apply _))⟩
  rcases Nat.eq_zero_or_pos d with hd0 | hd
  · subst hd0
    exact ⟨N, inferInstance, inferInstance, inferInstance, inferInstance, o₂.restrictOpens N, fN,
      toN, fun i => i.elim0, hfN, htoN, fun i => i.elim0, htoNinj, fun i => i.elim0,
      fun _ _ i => i.elim0, fun y => Or.inl ⟨_, htoNsurj y⟩,
      fun ζ h => by simp [fN, htoNv ζ h], fun i => i.elim0⟩
  have hne : Nonempty M := ⟨⟨planeCoord (bandCentre 0), mem_iUnion.2 ⟨⟨0, hd⟩, by
    simp [band, bandCentre, Real.pi_pos, hd]⟩⟩⟩
  -- band index and coordinate
  have hidx : ∀ p : M, ∃ i : Fin d, planeCoord.symm p - bandCentre i ∈ band d := fun p => by
    simpa using mem_iUnion.1 p.2
  choose idx hidx using hidx
  let loc : M → ℂ := fun p => planeCoord.symm p - bandCentre (idx p)
  have hmem : ∀ (i : Fin d), ∀ z ∈ band d, planeCoord (z + bandCentre i) ∈ M := fun i z hz =>
    mem_iUnion.2 ⟨i, by simpa using hz⟩
  have hloc : ∀ (i : Fin d) (z : ℂ) (hz : z ∈ band d),
      idx ⟨_, hmem i z hz⟩ = i ∧ loc ⟨_, hmem i z hz⟩ = z := fun i z hz => by
    have h : loc ⟨_, hmem i z hz⟩ + bandCentre (idx ⟨_, hmem i z hz⟩) = z + bandCentre i := by
      simp [loc]
    exact eq_of_add_bandCentre (hidx _) hz h
  have hidx_ev : ∀ p : M, ∀ᶠ q : M in 𝓝 p, idx q = idx p := fun p => by
    have ho : IsOpen {q : M | planeCoord.symm q - bandCentre (idx p) ∈ band d} :=
      (isOpen_band d).preimage ((planeCoord.symm.continuous.comp continuous_subtype_val).sub
        continuous_const)
    filter_upwards [ho.mem_nhds (hidx p)] with q hq
    exact (eq_of_add_bandCentre (hidx q) hq (by simp)).1
  have hlocc : Continuous loc := continuous_iff_continuousAt.2 fun p => by
    refine (((planeCoord.symm.continuous.comp continuous_subtype_val).sub
      (continuous_const (y := bandCentre (idx p)))).continuousAt).congr ?_
    filter_upwards [hidx_ev p] with q hq
    simp only [comp_apply, Pi.sub_apply, loc, hq]
  let U : TopologicalSpace.Opens M :=
    ⟨{p | (loc p).im ≠ 0}, isOpen_ne_fun (continuous_im.comp hlocc) continuous_const⟩
  let σ : M → N := fun p =>
    if h : (loc p).im ≠ 0 then ⟨planeCoord (gluePoint e (idx p) (loc p)), by
      show normSq (planeCoord.symm _) < 5
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact normSq_gluePoint_lt e _ (hidx p) h⟩
    else ⟨0, hzero⟩
  have hσinj : InjOn σ U := fun p hp q hq hpq => by
    simp only [σ, dif_pos (show (loc p).im ≠ 0 from hp), dif_pos (show (loc q).im ≠ 0 from hq),
      Subtype.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at hpq
    obtain ⟨h1, h2⟩ := gluePoint_injective he (hidx p) (hidx q) hpq
    refine Subtype.ext (planeCoord.symm.injective ?_)
    simp only [h1, sub_left_inj] at h2
    exact h2
  -- the gluing in the model coordinates
  have hσd : ∀ p ∈ U, ContMDiffAt (𝓡 2) (𝓡 2) ∞ σ p ∧
      ∃ L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
        mfderiv (𝓡 2) (𝓡 2) σ p = L ∧ 0 < LinearMap.det L.toLinearMap := by
    intro p hp
    obtain ⟨hsm, L, hL, hdet⟩ := exists_hasFDerivAt_gluePoint e (idx p) (hidx p) hp
    refine exists_mfderiv_of_eventually_eq (c := bandCentre (idx p)) ?_ hsm hL hdet
    filter_upwards [hidx_ev p, U.isOpen.mem_nhds hp] with q hq hqU
    simp only [σ, dif_pos (show (loc q).im ≠ 0 from hqU), loc, hq]
  have hσl : ∀ p ∈ U, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ σ p := fun p hp => by
    obtain ⟨hs, L, hL, hdet⟩ := hσd p hp
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint ?_ ?_
    · filter_upwards [U.isOpen.mem_nhds hp] with q hq using (hσd q hq).1
    · rw [hL]
      exact ((LinearMap.equivOfDetNeZero L.toLinearMap hdet.ne').bijective :)
  obtain ⟨D, hDU, hDV, hDσ, hD⟩ :=
    Manifold.OpenGluing.exists_of_isLocalDiffeomorphAt (I := 𝓡 2) (n := ∞) U σ hσinj hσl
  have hmf := Manifold.OpenGluing.isManifold hD
  have hT2 : T2Space D.Space := by
    refine D.t2Space fun p q hp hq => ?_
    have hp0 : (loc p).im = 0 := by
      by_contra h
      exact hp (hDU ▸ h)
    set η := (5 - normSq (planeCoord.symm (q : EuclideanSpace ℝ (Fin 2)))) / 2 with hη
    have hη0 : 0 < η := div_pos (sub_pos.2 q.2) two_pos
    refine ⟨{p' | |(loc p').im| < η}, {q' | normSq (planeCoord.symm q'.1) < 5 - η},
      isOpen_lt (continuous_im.comp hlocc).abs continuous_const,
      isOpen_lt (continuous_normSq.comp (planeCoord.symm.continuous.comp continuous_subtype_val))
        continuous_const, by simp [hp0, hη0], show normSq _ < 5 - η by linarith, ?_⟩
    intro p' hp' hU' hB
    have h0 : (loc p').im ≠ 0 := (hDU ▸ hU' : p' ∈ U)
    rw [hDσ] at hB
    simp only [σ, dif_pos h0, mem_ofPred_eq, ContinuousLinearEquiv.symm_apply_apply] at hB
    have h1 := abs_lt.1 (hidx p').2
    have h2 := abs_lt.1 (show |(loc p').im| < η from hp')
    revert hB
    unfold gluePoint
    split_ifs
    · rw [normSq_endMap (by linarith [h1.2])]
      intro hB
      linarith
    · rw [normSq_endMap (by simp only [neg_im]; linarith [h1.1])]
      simp only [neg_im]
      intro hB
      linarith
  have : IsManifold (𝓡 2) 1 D.Space := IsManifold.of_le (n := ∞) (by simp)
  have hD1 : D.IsSmooth (𝓡 2) 1 :=
    ⟨fun x hx => (hD.1 x hx).of_le (by simp), fun x hx => (hD.2 x hx).of_le (by simp)⟩
  obtain ⟨oY, -, -⟩ := Manifold.OpenGluing.exists_orientation hD1 (o₂.restrictOpens M)
    (o₂.restrictOpens N) (fun p hp => by
      rw [hDU] at hp
      obtain ⟨-, L, hL, hdet⟩ := hσd p hp
      rw [hDσ, Manifold.Orientation.preservesAt_iff_carriesOrientation]
      simp only [Manifold.Orientation.restrictOpens_toFun, o₂, Manifold.Orientation.ofModel, hL]
      rw [Manifold.carriesOrientation_iff_sign_det
        (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2))).orientation]
      simp [sign_pos hdet])
  -- the profile and the charts
  let fM : M → ℝ := fun p => bandProfile d (loc p)
  have hagree : ∀ p ∈ D.U, fM p = fN (D.σ p) := fun p hp => by
    have h0 : (loc p).im ≠ 0 := (hDU ▸ hp : p ∈ U)
    simp only [fM, fN, hDσ, σ, dif_pos h0, ContinuousLinearEquiv.symm_apply_apply]
    exact (profile_gluePoint e _ (hidx p)).symm
  have hfM : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ fM := fun p => by
    have h : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 2) =>
        bandProfile d (planeCoord.symm q - bandCentre (idx p)) :=
      (contDiff_bandProfile d).comp (planeCoord.symm.contDiff.sub contDiff_const)
    refine (h.contMDiff.contMDiffAt.comp p (contMDiff_subtype_val p)).congr_of_eventuallyEq ?_
    filter_upwards [hidx_ev p] with q hq
    simp only [fM, loc, hq, comp_apply]
  let b : Fin d → ℂ → D.Space := fun i z =>
    if h : z ∈ band d then D.inl ⟨_, hmem i z h⟩ else D.inr ⟨0, hzero⟩
  have hb : ∀ i z (h : z ∈ band d), b i z = D.inl ⟨_, hmem i z h⟩ := fun i z h => dif_pos h
  refine ⟨D.Space, inferInstance, inferInstance, hmf, hT2, oY, D.desc fM fN, D.inr ∘ toN, b,
    Manifold.OpenGluing.contMDiff_desc hD hagree hfM hfN, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun ζ hζ => IsLocalDiffeomorphAt.comp _ _ (g := D.inr) (htoN ζ hζ)
      (Manifold.OpenGluing.isLocalDiffeomorphAt_inr hD _)
  · intro i z hz
    let φ : ℂ → M := fun w =>
      if h : w ∈ band d then ⟨_, hmem i w h⟩ else ⟨_, hmem i z hz⟩
    have hφ : ∀ᶠ w in 𝓝 z, (φ w : EuclideanSpace ℝ (Fin 2)) =
        planeCoord w + planeCoord (bandCentre i) := by
      filter_upwards [(isOpen_band d).mem_nhds hz] with w hw
      simp [φ, hw]
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp _ _ (g := D.inl) (isLocalDiffeomorphAt_planeCoord_add_opens hφ)
        (Manifold.OpenGluing.isLocalDiffeomorphAt_inl hD _)) ?_
    filter_upwards [(isOpen_band d).mem_nhds hz] with w hw
    simp [φ, b, hw]
  · exact fun x hx y hy h => htoNinj hx hy (D.inr_injective h)
  · intro i j z hz w hw h
    rw [hb i z hz, hb j w hw] at h
    exact eq_of_add_bandCentre hz hw
      (planeCoord.injective (congrArg Subtype.val (D.inl_injective h)))
  · intro ζ hζ i z hz
    rw [hb i z hz, comp_apply, eq_comm, D.inl_eq_inr_iff, hDU, hDσ]
    obtain ⟨h1, h2⟩ := hloc i z hz
    constructor
    · rintro ⟨hu, h⟩
      have hu' : (loc ⟨_, hmem i z hz⟩).im ≠ 0 := hu
      refine ⟨h2 ▸ hu', planeCoord.injective ?_⟩
      rw [← htoNv ζ hζ, ← h]
      simp only [σ, dif_pos hu', h1, h2]
    · rintro ⟨h0, h⟩
      have hu' : (loc ⟨_, hmem i z hz⟩).im ≠ 0 := by rwa [h2]
      refine ⟨hu', Subtype.ext ?_⟩
      rw [htoNv ζ hζ, ← h]
      simp only [σ, dif_pos hu', h1, h2]
  · intro y
    obtain ⟨p | q, rfl⟩ := D.surjective_proj y
    · refine Or.inr ⟨idx p, loc p, hidx p, ?_⟩
      rw [hb _ _ (hidx p)]
      exact congrArg D.inl (Subtype.ext (by simp))
    · exact Or.inl ⟨_, (htoNsurj q).1, congrArg D.inr (htoNsurj q).2⟩
  · intro ζ hζ
    rw [comp_apply, D.desc_inr hagree]
    simp [fN, htoNv ζ hζ]
  · intro i z hz
    rw [hb i z hz, D.desc_inl]
    show bandProfile d (loc _) = _
    rw [(hloc i z hz).2]

end FarFloer.Contact.BandedDisc
