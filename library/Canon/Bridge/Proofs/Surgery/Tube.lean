import Canon.Bridge.Proofs.Surgery.Linking
import Canon.Knot.IntFramed
import Canon.Lemmas.Knot.TubeTransfer
import Canon.Lemmas.Knot.TubeShrink
import Canon.Lemmas.Knot.TubeSqueeze
import Canon.Lemmas.Knot.MeridianLinking
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Knot.TubePushOff
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Canon.Lemmas.Kirby.TubeTrace
import Canon.Other.Proofs.Manifold.Surgery.Gluing
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ShrinkTube

/-!
# Tubes of period `2π` and open tube families of period one

A tube `Knot.Tube` of a link of `ℝ³` is, after the change of parameter `t ↦ 2πt`, the same as an
open tube family `Canon.Link.IsOpenTubeFamily`, and the linking numbers of its core pairs are the
framings realised by the family (`Canon.Link.HasTubeFramings`). A tube in the 3-sphere that misses
the pole is the image of a tube in space; any tube can be thinned to miss the pole once an
isotopy has moved its cores off it, without changing the linking numbers of its core pairs
(`Knot.Tube.exists_toSphere_of_isotopicB`).
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Real Set Function Metric

namespace Knot

namespace Tube

variable {n : ℕ}

section Space

variable {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- The differentials of the parametrizations of a tube in space are bijective. -/
theorem fderiv_bijective (T : Tube L) (i : Fin n) (p : ℝ × ℂ) :
    Bijective (fderiv ℝ (T i) p) := by
  rw [← mfderiv_eq_fderiv]
  exact T.mfderiv_self_bijective i p

end Space

/-! ### The change of parameter -/

/-- A tube in space read in period one: `(t, w) ↦ T i (2πt, w)`. -/
def toPeriodOne {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (T : Tube L) (i : Fin n) (p : ℝ × ℂ)
    : EuclideanSpace ℝ (Fin 3) :=
  T i (2 * π * p.1, p.2)

/-- The maps of a tube of period one. -/
@[simp] theorem toPeriodOne_apply {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (T : Tube L)
    (i : Fin n) (t : ℝ) (w : ℂ) :
    T.toPeriodOne i (t, w) = T i (2 * π * t, w) := rfl

/-- Multiplication of the circle coordinate by a constant. -/
theorem hasFDerivAt_mulFst (c : ℝ) (p : ℝ × ℂ) :
    HasFDerivAt (fun q : ℝ × ℂ => (c * q.1, q.2))
      ((c • ContinuousLinearMap.fst ℝ ℝ ℂ).prod (ContinuousLinearMap.snd ℝ ℝ ℂ)) p :=
  ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_mul c).prodMk hasFDerivAt_snd

/-- A change of speed of the circle coordinate keeps a differential bijective. -/
theorem fderiv_bijective_comp_mulFst {f : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} (hf : ContDiff ℝ ∞ f)
    {c : ℝ} (hc : c ≠ 0)
    (hb : ∀ q, Bijective (fderiv ℝ f q)) (p : ℝ × ℂ) :
    Bijective (fderiv ℝ (fun q => f (c * q.1, q.2)) p) := by
  have hd : HasFDerivAt (fun q : ℝ × ℂ => f (c * q.1, q.2)) _ p :=
    ((hf.differentiable (by simp)) (c * p.1, p.2)).hasFDerivAt.comp p (hasFDerivAt_mulFst c p)
  rw [hd.fderiv]
  refine (hb _).comp (Function.bijective_iff_has_inverse.2 ⟨fun v => (c⁻¹ * v.1, v.2), ?_, ?_⟩)
  · intro v
    simp [inv_mul_cancel_left₀ hc]
  · intro v
    simp [mul_inv_cancel_left₀ hc]

/-- **A tube in space gives an open tube family of the link of period one.** -/
theorem isOpenTubeFamily_toPeriodOne {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (T : Tube L) :
    L.toPeriodOne.IsOpenTubeFamily T.toPeriodOne where
  smooth i := (T.contDiff_apply i).comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)
  periodic i t z := by
    show T i (2 * π * (t + 1), z) = T i (2 * π * t, z)
    rw [mul_add, mul_one]
    exact T.periodic i _ _
  deriv_bijective i p :=
    fderiv_bijective_comp_mulFst (T.contDiff_apply i) (by positivity) (T.fderiv_bijective i) p
  eq_imp i j p q h := by
    obtain ⟨hij, hw, k, hk⟩ := T.injective (i := i) (j := j) h
    refine ⟨hij, hw, -k, ?_⟩
    apply mul_left_cancel₀ (by positivity : 2 * π ≠ 0)
    push_cast
    linear_combination -hk
  core i t := T.core i _

variable {F : Canon.Link} {τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}

/-- **An open tube family gives a tube of the link of period `2π`**, its components numbered by
an equivalence: `(t, w) ↦ τ (e i) (t / 2π, w)`. -/
def ofPeriodOne (h : F.IsOpenTubeFamily τ) (e : Fin n ≃ Fin F.numComponents) :
    Tube (Link.ofPeriodOne F e) where
  toFun i p := τ (e i) ((2 * π)⁻¹ * p.1, p.2)
  contMDiff' i := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact ((h.smooth (e i)).comp
      ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)).contMDiff
  periodic' i t w := by
    simp only [mul_add, inv_mul_cancel₀ (by positivity : 2 * π ≠ 0)]
    exact h.periodic (e i) _ w
  mfderiv_injective' i p := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv]
    exact (fderiv_bijective_comp_mulFst (h.smooth (e i)) (by positivity)
      (h.deriv_bijective (e i)) p).1
  injective' i j s t w w' hst := by
    obtain ⟨hij, hw, k, hk⟩ := h.eq_imp _ _ _ _ hst
    refine ⟨e.injective hij, hw, -k, ?_⟩
    field_simp at hk
    push_cast
    linear_combination -hk
  core' i t := h.core (e i) _

/-- The maps of a tube read off a family of period one. -/
@[simp] theorem ofPeriodOne_apply (h : F.IsOpenTubeFamily τ) (e : Fin n ≃ Fin F.numComponents)
    (i : Fin n) (t : ℝ) (w : ℂ) :
    ofPeriodOne h e i (t, w) = τ (e i) ((2 * π)⁻¹ * t, w) := rfl

/-- Reading in period one undoes reading in period `2π`. -/
theorem toPeriodOne_ofPeriodOne (h : F.IsOpenTubeFamily τ) (e : Fin n ≃ Fin F.numComponents)
    (i : Fin n) : (ofPeriodOne h e).toPeriodOne i = τ (e i) := by
  funext p
  show τ (e i) ((2 * π)⁻¹ * (2 * π * p.1), p.2) = τ (e i) p
  rw [inv_mul_cancel_left₀ (by positivity)]

/-! ### Framings as linking numbers of core pairs -/

/-- The linking number of a component with its parallel does not change when the tube is read in
period one. -/
theorem linkingNumber_toPeriodOne {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (T : Tube L)
    (i : Fin n)
    (h : Canon.AreDisjointLoops (L.toPeriodOne.curve i) fun t => T.toPeriodOne i (t, 1)) :
    Canon.linkingNumber h = (T.corePair i).linkingNumber 0 1 := by
  have h0 : T.corePair i 0 = L i := funext (T.corePair_zero i)
  have h1 : T.corePair i 1 = fun t => T i (t, 1) := funext fun t => by simp [corePair]
  have hne : ∀ s t, L i s ≠ T i (t, 1) := fun s t e => by
    have := (T.corePair i).apply_ne_of_ne (zero_ne_one (α := Fin 2)) s t
    rw [h0, h1] at this
    exact this e
  rw [Link.linkingNumber, if_neg zero_ne_one, h0, h1]
  exact linkingNumber_comp_two_pi ((L.contDiff i).of_le (by simp))
    (((T.contDiff_apply i).comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)) (L.periodic i)
    (fun t => T.periodic i t 1) hne h

/-- **A tube in space realises the integers `f` as framings exactly when they are the linking
numbers of its core pairs.** -/
theorem hasTubeFramings_toPeriodOne_iff {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (T : Tube L)
    (f : Fin n → ℤ) :
    L.toPeriodOne.HasTubeFramings T.toPeriodOne f ↔
      ∀ i, (T.corePair i).linkingNumber 0 1 = f i := by
  refine ⟨fun h i => ?_, fun h => ⟨T.isOpenTubeFamily_toPeriodOne, fun i => ?_⟩⟩
  · obtain ⟨hd, hl⟩ := h.2 i
    exact (T.linkingNumber_toPeriodOne i hd).symm.trans hl
  · have hd : Canon.AreDisjointLoops (L.toPeriodOne.curve i) fun t => T.toPeriodOne i (t, 1) := by
      simpa using T.isOpenTubeFamily_toPeriodOne.areDisjointLoops i (c := 1) one_ne_zero
    exact ⟨hd, (T.linkingNumber_toPeriodOne i hd).trans (h i)⟩

/-- **An open tube family realises the integers `f` as framings exactly when they are the linking
numbers of the core pairs of the tube it gives.** -/
theorem hasTubeFramings_iff (h : F.IsOpenTubeFamily τ) (e : Fin n ≃ Fin F.numComponents)
    (f : Fin F.numComponents → ℤ) :
    F.HasTubeFramings τ f ↔ ∀ i, ((ofPeriodOne h e).corePair i).linkingNumber 0 1 = f (e i) := by
  have hγ : ∀ i, (Link.ofPeriodOne F e).toPeriodOne.curve i = F.curve (e i) := fun i => by
    funext t
    show F.curve (e i) ((2 * π)⁻¹ * (2 * π * t)) = F.curve (e i) t
    rw [inv_mul_cancel_left₀ (by positivity)]
  have key : ∀ {γ γ' δ δ' : ℝ → EuclideanSpace ℝ (Fin 3)} {c : ℤ}, γ = γ' → δ = δ' →
      (∃ hd : Canon.AreDisjointLoops γ δ, Canon.linkingNumber hd = c) →
        ∃ hd : Canon.AreDisjointLoops γ' δ', Canon.linkingNumber hd = c := by
    rintro γ γ' δ δ' c rfl rfl hc
    exact hc
  have hδ : ∀ i, (fun t => (ofPeriodOne h e).toPeriodOne i (t, 1)) = fun t => τ (e i) (t, 1) :=
    fun i => funext fun t => congrFun (toPeriodOne_ofPeriodOne h e i) (t, 1)
  refine Iff.trans ?_ (hasTubeFramings_toPeriodOne_iff (ofPeriodOne h e) (f ∘ e))
  constructor
  · exact fun hf => ⟨(ofPeriodOne h e).isOpenTubeFamily_toPeriodOne,
      fun i => key (hγ i).symm (hδ i).symm (hf.2 (e i))⟩
  · refine fun hf => ⟨h, fun j => ?_⟩
    obtain ⟨i, rfl⟩ := e.surjective j
    exact key (hγ i) (hδ i) (hf.2 i)

/-- The core pair of the image of a tube in the sphere is the image of its core pair. -/
theorem corePair_toSphere {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (T : Tube k) (i : Fin n) :
    T.toSphere.corePair i = (T.corePair i).toSphere :=
  Link.ext fun _ _ => rfl

/-- The linking number in the sphere of a core pair of the image of a tube in space is its linking
number in space. -/
theorem sphereLinkingNumber_corePair_toSphere {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (T : Tube k) (i : Fin n) :
    (T.toSphere.corePair i).sphereLinkingNumber 0 1 = (T.corePair i).linkingNumber 0 1 := by
  rw [corePair_toSphere, Link.sphereLinkingNumber_toSphere]

/-- Tubes of period one with framings `f` give a tube of the link in the 3-sphere whose core
pairs have the linking numbers `f`, the form in which surgery asks for framings. -/
theorem sphereLinkingNumber_corePair_ofPeriodOne {f : Fin F.numComponents → ℤ}
    (h : F.HasTubeFramings τ f) (e : Fin n ≃ Fin F.numComponents) (i : Fin n) :
    ((ofPeriodOne h.1 e).toSphere.corePair i).sphereLinkingNumber 0 1 = f (e i) := by
  rw [sphereLinkingNumber_corePair_toSphere]
  exact (hasTubeFramings_iff h.1 e f).1 h i

/-! ### Thinning a tube -/

section Squeeze

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {L : Link (𝓡 3) M n}

/-- **Thinning does not change the isotopy class of the core pairs.** -/
theorem corePair_squeeze_isotopicB (T : Tube L) (s : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i) (i : Fin n) :
    (T.corePair i).IsotopicB ((T.squeeze s hs).corePair i) := by
  let r : ℝ → ℝ := fun u => (√(1 + s i * Real.smoothTransition u))⁻¹
  have hpos : ∀ u, 0 < 1 + s i * Real.smoothTransition u := fun u => by
    have := mul_nonneg (hs i) (Real.smoothTransition.nonneg u)
    linarith
  have hr : ContDiff ℝ ∞ r :=
    ((contDiff_const.add (contDiff_const.mul Real.smoothTransition.contDiff)).sqrt
      fun u => (hpos u).ne').inv fun u => (Real.sqrt_pos.2 (hpos u)).ne'
  have hr0 : ∀ u, (r u : ℂ) ≠ 0 := fun u =>
    Complex.ofReal_ne_zero.2 (inv_ne_zero (Real.sqrt_pos.2 (hpos u)).ne')
  have hF : Link.IsSmoothFamily fun u : ℝ => T.pushPair i i (r u) (Or.inr (hr0 u)) := by
    intro a
    have h₂ : ContDiff ℝ ∞ fun x : ℝ × ℝ => ![(0 : ℂ), ((r x.1 : ℝ) : ℂ)] a := by
      fin_cases a
      · exact contDiff_const
      · exact Complex.ofRealCLM.contDiff.comp (hr.comp contDiff_fst)
    exact (T.contMDiff _).comp ((Link.contMDiff_prod_iff_contDiff.2 contDiff_snd).prodMk
      (Link.contMDiff_prod_iff_contDiff.2 h₂))
  have e0 : T.pushPair i i (r 0) (Or.inr (hr0 0)) = T.corePair i := by
    refine Link.ext fun a t => ?_
    fin_cases a
    · rw [Fin.zero_eta, pushPair_zero, corePair_zero]
    · simp [r, pushPair, corePair, Real.smoothTransition.zero]
  have e1 : T.pushPair i i (r 1) (Or.inr (hr0 1)) = (T.squeeze s hs).corePair i := by
    refine Link.ext fun a t => ?_
    fin_cases a
    · rw [Fin.zero_eta, pushPair_zero, corePair_zero]
    · show T i (t, (r 1 : ℂ)) = T i (t, radialShrink (s i) ((1 : ℕ) : ℂ))
      simp [r, radialShrink, Real.smoothTransition.one, Complex.real_smul]
  have h := Link.isotopic_of_isSmoothFamily hF 0 1
  rwa [e0, e1] at h

/-- A thinned tube can be made to miss a given closed set that the link misses. -/
theorem exists_squeeze_notMem (T : Tube L) {C : Set M} (hC : IsClosed C)
    (hd : ∀ i t, L i t ∉ C) :
    ∃ (s : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i), ∀ i p, T.squeeze s hs i p ∉ C := by
  have hδ : ∀ i, ∃ δ > 0, ∀ t z, ‖z‖ < δ → T i (2 * π * t, z) ∉ C := fun i =>
    Canon.exists_radius_notMem (f := fun p => T i (2 * π * p.1, p.2))
      ((T.contMDiff i).continuous.comp (by fun_prop))
      (fun t z => by simp only [mul_add, mul_one]; exact T.periodic i _ z) hC
      fun t => by rw [T.core]; exact hd i _
  choose δ hδ hmiss using hδ
  refine ⟨fun i => (δ i ^ 2)⁻¹, fun i => by positivity, fun i p => ?_⟩
  have hlt : ‖radialShrink (δ i ^ 2)⁻¹ p.2‖ < δ i := by
    have h := mul_normSq_radialShrink_lt (by positivity : 0 ≤ (δ i ^ 2)⁻¹) p.2
    rw [Complex.normSq_eq_norm_sq, inv_mul_lt_iff₀ (pow_pos (hδ i) 2), mul_one] at h
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (hδ i).le two_ne_zero).1 h
  have := hmiss i ((2 * π)⁻¹ * p.1) _ hlt
  rwa [mul_inv_cancel_left₀ (by positivity)] at this

end Squeeze

/-! ### Tubes in the sphere that miss the pole -/

/-- **An isotopy moves a tube in the sphere off the pole.**  Let `T` be a tube of a link of the
3-sphere isotopic to the image of a link `k` of space. Then an orientation-preserving
diffeomorphism `Φ` of the sphere carries a thinned copy of `T` onto the image of a tube `S` of
`k`, and the linking numbers of the core pairs of `S` are those of `T`. -/
theorem exists_toSphere_of_isotopicB {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (T : Tube L) {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (h : L.IsotopicB k.toSphere) :
    ∃ (Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (s : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i)
      (S : Tube k),
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Φ ∧
      (∀ i p, S.toSphere i p = Φ (T.squeeze s hs i p)) ∧
      ∀ i, (S.corePair i).linkingNumber 0 1 = (T.corePair i).sphereLinkingNumber 0 1 := by
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ := h.exists_diffeomorph_family_sphere
  have hd : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) (ψ 1) x) := fun x =>
    (((ψ 1).isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).injective
  obtain ⟨s, hs, hav⟩ := T.exists_squeeze_notMem (C := ψ 1 ⁻¹' {spherePole})
    (isClosed_singleton.preimage (ψ 1).continuous)
    fun i t hh => stereoInv_ne_spherePole _ ((hψ1 i t).symm.trans hh)
  let T' : Tube k.toSphere :=
    ((T.squeeze s hs).map (ψ 1) (ψ 1).contMDiff (ψ 1).injective hd).copy _
      fun i t => (hψ1 i t).symm
  obtain ⟨S, hS⟩ := exists_toSphere_eq T' fun i p e =>
    hav i p e
  refine ⟨ψ 1, s, hs, S, Manifold.Orientation.preserves_of_diffeomorph_family _ ψ hψ hψ0 1,
    fun i p => by rw [hS]; rfl, fun i => ?_⟩
  have h1 : ((T.squeeze s hs).corePair i).IsotopicB (T'.corePair i) :=
    Link.isotopic_of_smoothAmbientIsotopic ⟨inferInstance, inferInstance, ψ, hψ, hψ0, rfl⟩
  rw [← sphereLinkingNumber_corePair_toSphere, hS, ← h1.sphereLinkingNumber_eq,
    ← (T.corePair_squeeze_isotopicB s hs i).sphereLinkingNumber_eq]

/-- Every tube of a link of the 3-sphere corresponds, up to isotopy and thinning, to tubes of
period one in space with the linking numbers of its core pairs as framings. -/
theorem exists_hasTubeFramings {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (T : Tube L) {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (h : L.IsotopicB k.toSphere) :
    ∃ S : Tube k, k.toPeriodOne.HasTubeFramings S.toPeriodOne
      fun i => (T.corePair i).sphereLinkingNumber 0 1 := by
  obtain ⟨-, -, -, S, -, -, hS⟩ := T.exists_toSphere_of_isotopicB h
  exact ⟨S, (S.hasTubeFramings_toPeriodOne_iff _).2 hS⟩

end Tube

end Knot
