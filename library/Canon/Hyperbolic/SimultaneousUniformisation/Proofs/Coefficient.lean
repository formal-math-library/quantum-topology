/-
The coefficient of two complex structures read through a covering by the upper half-plane.
-/
import Canon.Hyperbolic.SimultaneousUniformisation.Proofs.Model
import Canon.Lemmas.Kleinian.Uniformisation.DilatationPullback

/-!
# The coefficient of simultaneous uniformisation

Let `q` be a local diffeomorphism of the upper half-plane onto a surface, holomorphic for a complex
structure `X`, and `Y` a structure that turns in the positive sense along the mirror map
`z ↦ q (conj z)` of the lower half-plane.  The coefficient is zero above the line and the
dilatation of `Y` along the mirror map below it.  It is smooth off the line, invariant under the
real Möbius deck maps of `q`, bounded by a number less than one when a compact set meets every
orbit, and a map `R` with `p ∘ R = q` has this dilatation exactly when `p` is holomorphic.

## Main definitions

* `Kleinian.Uniformisation.planeMap`, `mirrorMap`: the covering read in the two half-planes.
* `Kleinian.Uniformisation.deckMap`: a real Möbius transformation as a function on the plane.
* `Kleinian.Uniformisation.gluedCoefficient`: the coefficient.

## Main results

* `contDiffOn_gluedCoefficient`, `exists_norm_gluedCoefficient_le`.
* `gluedCoefficient_of_planeMap_pos`: the structures for which it is no Beltrami coefficient.
* `gluedCoefficient_deck`, `IsDilatationOn.comp_deckMap`.
* `isDilatationOn_upper`, `isDilatationOn_lower`, `holomorphicAt_upper`, `holomorphicAt_lower`.
-/

open Bundle Complex Filter Set Topology
open UpperHalfPlane hiding I continuous_im
open scoped Manifold ContDiff ComplexConjugate MatrixGroups

noncomputable section

attribute [local instance] Complex.finrank_real_complex_fact

namespace Kleinian.Uniformisation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]
  {q : ℍ → S} {X Y : Surface.ComplexStructure ℂ S} {U : Set ℂ} {z : ℂ} {γ : SL(2, ℝ)}

/-- The covering read in the open upper half-plane of `ℂ`. -/
def planeMap (q : ℍ → S) (w : ℂ) : S := q (ofComplex w)

/-- The covering read in the open lower half-plane through complex conjugation. -/
def mirrorMap (q : ℍ → S) (w : ℂ) : S := planeMap q (conj w)

/-- The Möbius transformation of a real matrix as a function on the plane. -/
def deckMap (γ : SL(2, ℝ)) (w : ℂ) : ℂ := num (γ : GL (Fin 2) ℝ) w / denom (γ : GL (Fin 2) ℝ) w

/-- The coefficient: zero above the line, the dilatation of `Y` along the mirror map below it.
The mirror map reverses the orientation, so this is a Beltrami coefficient only for a structure `Y`
that turns in the positive sense along the mirror map, hence in the negative sense along `q`.  For
a `Y` that is positive along `q` the value below the line is zero or has modulus more than one, see
`gluedCoefficient_of_planeMap_pos`. -/
def gluedCoefficient (Y : Surface.ComplexStructure ℂ S) (q : ℍ → S) (z : ℂ) : ℂ :=
  if z.im < 0 then tensorDilatation (pullTensor Y (mirrorMap q) z) else 0

/-! ### Real Möbius transformations on the plane -/

/-- The derivative of a real Möbius transformation off the line. -/
theorem hasDerivAt_deckMap (γ : SL(2, ℝ)) (hz : z.im ≠ 0) :
    HasDerivAt (deckMap γ) (1 / denom (γ : GL (Fin 2) ℝ) z ^ 2) z ∧
      1 / denom (γ : GL (Fin 2) ℝ) z ^ 2 ≠ 0 := by
  have hd := denom_ne_zero_of_im (γ : GL (Fin 2) ℝ) hz
  have h1 : HasDerivAt (fun w => num (γ : GL (Fin 2) ℝ) w) ((γ.1 0 0 : ℝ) : ℂ) z := by
    simpa [num] using ((hasDerivAt_id z).const_mul ((γ.1 0 0 : ℝ) : ℂ)).add_const
      ((γ.1 0 1 : ℝ) : ℂ)
  have h2 : HasDerivAt (fun w => denom (γ : GL (Fin 2) ℝ) w) ((γ.1 1 0 : ℝ) : ℂ) z := by
    simpa [denom] using ((hasDerivAt_id z).const_mul ((γ.1 1 0 : ℝ) : ℂ)).add_const
      ((γ.1 1 1 : ℝ) : ℂ)
  refine ⟨(h1.fun_div h2 hd).congr_deriv ?_, one_div_ne_zero (pow_ne_zero 2 hd)⟩
  congr 1
  have h := γ.2
  rw [Matrix.det_fin_two] at h
  have h' : ((γ.1 0 0 : ℝ) : ℂ) * γ.1 1 1 - γ.1 0 1 * γ.1 1 0 = 1 := by exact_mod_cast h
  simp only [num, denom, Matrix.SpecialLinearGroup.coe_GL_coe_matrix] at *
  linear_combination h'

/-- A real Möbius transformation commutes with complex conjugation. -/
theorem deckMap_conj (γ : SL(2, ℝ)) (w : ℂ) : deckMap γ (conj w) = conj (deckMap γ w) := by
  simp [deckMap, num, denom]

/-- Above the line a real Möbius transformation is the action on `ℍ`. -/
theorem deckMap_of_im_pos (γ : SL(2, ℝ)) {w : ℂ} (hw : 0 < w.im) :
    deckMap γ w = ((γ • ofComplex w : ℍ) : ℂ) := by
  rw [coe_specialLinearGroup_apply, ofComplex_apply_of_im_pos hw]
  rfl

/-- A real Möbius transformation keeps each open half-plane. -/
theorem im_deckMap (γ : SL(2, ℝ)) :
    (0 < z.im → 0 < (deckMap γ z).im) ∧ (z.im < 0 → (deckMap γ z).im < 0) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [deckMap_of_im_pos γ h]; exact UpperHalfPlane.im_pos _
  · have hc : 0 < (conj z).im := by simpa using h
    have h2 : 0 < (deckMap γ (conj z)).im := by
      rw [deckMap_of_im_pos γ hc]; exact UpperHalfPlane.im_pos _
    rw [deckMap_conj, conj_im] at h2
    linarith

omit [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- A deck map leaves the covering read in the upper half-plane unchanged. -/
theorem planeMap_deckMap (hγ : ∀ u, q (γ • u) = q u) {w : ℂ} (hw : 0 < w.im) :
    planeMap q (deckMap γ w) = planeMap q w := by
  rw [planeMap, planeMap, deckMap_of_im_pos γ hw, ofComplex_apply, hγ]

omit [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- A deck map leaves the mirror map unchanged. -/
theorem mirrorMap_deckMap (hγ : ∀ u, q (γ • u) = q u) {w : ℂ} (hw : w.im < 0) :
    mirrorMap q (deckMap γ w) = mirrorMap q w := by
  rw [mirrorMap, mirrorMap, ← deckMap_conj, planeMap_deckMap hγ (by simpa using hw)]

/-! ### The covering read in the plane -/

omit [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- The covering is smooth above the line, and its differential is bijective. -/
theorem planeMap_facts (hq : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ q) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (planeMap q) {w | 0 < w.im} ∧
      ∀ w : ℂ, 0 < w.im → Function.Bijective (planeDeriv (planeMap q) w) := by
  refine ⟨hq.contMDiff.comp_contMDiffOn (contMDiffOn_real_of_complex
    fun _ hw => (contMDiffAt_ofComplex hw).contMDiffWithinAt), fun w hw => ?_⟩
  have h : (planeDeriv (planeMap q) w : ℂ → ℂ) =
      (hq (ofComplex w)).mfderivToContinuousLinearEquiv (by simp) := by
    funext v
    have h1 := mfderiv_comp_apply w ((hq.contMDiff.mdifferentiable (by simp)) (ofComplex w))
      (hasMFDerivAt_ofComplex hw).mdifferentiableAt v
    rw [(hasMFDerivAt_ofComplex hw).mfderiv] at h1
    exact h1
  rw [h]
  exact ((hq (ofComplex w)).mfderivToContinuousLinearEquiv (by simp)).bijective

omit [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- The differential of a map after conjugation of the variable. -/
theorem planeDeriv_comp_conj {q : ℂ → S} {z : ℂ}
    (hq : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) q (conj z)) (v : ℂ) :
    planeDeriv (fun w => q (conj w)) z v = planeDeriv q (conj z) (conj v) := by
  have h := mfderiv_comp_apply z hq
    (conjCLE : ℂ →L[ℝ] ℂ).differentiableAt.mdifferentiableAt v
  rw [mfderiv_eq_fderiv] at h
  have h2 : fderiv ℝ (conjCLE : ℂ →L[ℝ] ℂ) z v = conj v :=
    DFunLike.congr_fun (conjCLE : ℂ →L[ℝ] ℂ).fderiv v
  exact h.trans (congrArg (planeDeriv q (conj z)) h2)

omit [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- The mirror map is smooth below the line, and its differential is bijective. -/
theorem mirrorMap_facts (hq : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ q) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (mirrorMap q) {w | w.im < 0} ∧
      ∀ w : ℂ, w.im < 0 → Function.Bijective (planeDeriv (mirrorMap q) w) := by
  obtain ⟨h1, h2⟩ := planeMap_facts hq
  have hm : MapsTo (fun w => conj w) {w : ℂ | w.im < 0} {w : ℂ | 0 < w.im} :=
    fun w hw => by simpa using hw
  refine ⟨h1.comp conjCLE.contDiff.contMDiff.contMDiffOn hm, fun w hw => ?_⟩
  have hopen : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const continuous_im
  have h : (planeDeriv (mirrorMap q) w : ℂ → ℂ) =
      planeDeriv (planeMap q) (conj w) ∘ conjCLE :=
    funext fun v => planeDeriv_comp_conj
      ((h1.contMDiffAt (hopen.mem_nhds (hm hw))).mdifferentiableAt (by simp)) v
  rw [h]
  exact (h2 _ (hm hw)).comp conjCLE.bijective

/-! ### The coefficient -/

/-- The coefficient vanishes on the closed upper half-plane. -/
theorem gluedCoefficient_of_nonneg (hz : 0 ≤ z.im) : gluedCoefficient Y q z = 0 :=
  if_neg hz.not_gt

/-- Below the line the coefficient is the dilatation of `Y` along the mirror map. -/
theorem gluedCoefficient_of_neg (hz : z.im < 0) :
    gluedCoefficient Y q z = tensorDilatation (pullTensor Y (mirrorMap q) z) :=
  if_pos hz

/-- A field which is multiplication by `i` has dilatation zero. -/
theorem tensorDilatation_eq_zero_of_eq_I_mul {J : ℂ →L[ℝ] ℂ} (h : ∀ v, J v = I * v) :
    tensorDilatation J = 0 := by
  rw [tensorDilatation, (FloerAnalysis.Beltrami.dz_dbar_of_eq (a := I) (b := 0)
    fun v => by rw [h, zero_mul, add_zero]).2, zero_div]

open FloerAnalysis.Beltrami in
/-- A complex structure that turns in the negative sense has no dilatation of modulus less than
one: the quotient vanishes or has modulus more than one. -/
theorem tensorDilatation_of_neg {J : ℂ →L[ℝ] ℂ} (hJ : ∀ v, J (J v) = -v) (hneg : (J 1).im < 0) :
    tensorDilatation J = 0 ∨ 1 < ‖tensorDilatation J‖ := by
  obtain ⟨hz, hb⟩ := dz_dbar_of_eq (L := -J) (a := -dzMap J) (b := -dbarMap J) fun ζ => by
    rw [neg_apply, map_eq_dz_add_dbar J ζ]; ring
  obtain ⟨hre, hsq, hlt, -⟩ := dzMap_facts (J := -J) (fun v => by simp [hJ]) (by simpa using hneg)
  rw [hz] at hre hsq hlt
  rw [hb] at hsq hlt
  set t := (-dzMap J).im
  have ht : t ^ 2 = 1 + ‖dbarMap J‖ ^ 2 := by
    have e := congrArg Complex.re hsq
    rw [sq, add_re, mul_re, hre, Complex.mul_conj, ofReal_re, normSq_eq_norm_sq, norm_neg, neg_re,
      one_re] at e
    linarith
  rw [norm_neg] at hlt
  have hI : ‖I + dzMap J‖ = |1 - t| := by
    have e : I + dzMap J = ((1 - t : ℝ) : ℂ) * I := by
      apply Complex.ext
      · simpa using hre
      · simp [t]
    rw [e, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
  rcases (norm_nonneg (dbarMap J)).eq_or_lt with h0 | h0
  · left
    rw [tensorDilatation, norm_eq_zero.1 h0.symm, zero_div]
  · right
    have h1 : 1 < t := by nlinarith
    rw [tensorDilatation, norm_div, hI, abs_sub_comm, abs_of_pos (by linarith),
      one_lt_div (by linarith)]
    nlinarith

/-- **The case that the coefficient excludes.**  Below the line the value of a structure that is
positive along the covering, and so negative along the mirror map, is no Beltrami coefficient: it
vanishes or has modulus more than one. -/
theorem gluedCoefficient_of_planeMap_pos (hq : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ q)
    (hz : z.im < 0) (hY : 0 < (pullTensor Y (planeMap q) (conj z) 1).im) :
    gluedCoefficient Y q z = 0 ∨ 1 < ‖gluedCoefficient Y q z‖ := by
  have hc : 0 < (conj z).im := by simpa using hz
  obtain ⟨h1, h2⟩ := planeMap_facts hq
  have hb := (mirrorMap_facts hq).2 z hz
  rw [gluedCoefficient_of_neg hz]
  refine tensorDilatation_of_neg (pullTensor_sq hb) ?_
  have hd : ∀ v, planeDeriv (mirrorMap q) z v = planeDeriv (planeMap q) (conj z) (conj v) :=
    planeDeriv_comp_conj ((h1.contMDiffAt
      ((isOpen_lt continuous_const continuous_im).mem_nhds hc)).mdifferentiableAt (by simp))
  have e : conj (pullTensor Y (mirrorMap q) z 1) = pullTensor Y (planeMap q) (conj z) 1 := by
    refine (h2 _ hc).1 ?_
    rw [← hd, planeDeriv_pullTensor hb, planeDeriv_pullTensor (h2 _ hc), hd, map_one]
    rfl
  rw [← e, conj_im] at hY
  linarith

/-- The coefficient is smooth off the line. -/
theorem contDiffOn_gluedCoefficient (hq : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ q)
    (hY : ∀ w : ℂ, w.im < 0 → 0 < (pullTensor Y (mirrorMap q) w 1).im) :
    ContDiffOn ℝ ∞ (gluedCoefficient Y q) offLine := by
  intro z hz
  refine ContDiffAt.contDiffWithinAt ?_
  rcases (show z.im ≠ 0 from hz).lt_or_gt with h | h
  · have hL : IsOpen {w : ℂ | w.im < 0} := isOpen_lt continuous_im continuous_const
    obtain ⟨hs, hb⟩ := mirrorMap_facts hq
    refine ((contDiffOn_tensorDilatation (contDiffOn_pullTensor (X := Y) hL hs hb)
      (fun w hw => pullTensor_sq (hb w hw)) hY).contDiffAt
        (hL.mem_nhds h)).congr_of_eventuallyEq ?_
    filter_upwards [hL.mem_nhds h] with w hw using gluedCoefficient_of_neg hw
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds h] with w hw
    exact gluedCoefficient_of_nonneg (le_of_lt hw)

/-- The coefficient has modulus less than one. -/
theorem norm_gluedCoefficient_lt_one (hq : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ q)
    (hY : ∀ w : ℂ, w.im < 0 → 0 < (pullTensor Y (mirrorMap q) w 1).im) (z : ℂ) :
    ‖gluedCoefficient Y q z‖ < 1 := by
  rcases lt_or_ge z.im 0 with h | h
  · rw [gluedCoefficient_of_neg h]
    exact norm_tensorDilatation_lt_one (pullTensor_sq ((mirrorMap_facts hq).2 z h)) (hY z h)
  · rw [gluedCoefficient_of_nonneg h, norm_zero]; exact one_pos

/-- **Invariance.**  The coefficient is invariant under the real Möbius deck maps. -/
theorem gluedCoefficient_deck (hq : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ q)
    (hγ : ∀ u, q (γ • u) = q u) (hz : z ∈ offLine) :
    gluedCoefficient Y q (deckMap γ z) * conj (deriv (deckMap γ) z) =
      gluedCoefficient Y q z * deriv (deckMap γ) z := by
  obtain ⟨hd, hd0⟩ := hasDerivAt_deckMap γ (show z.im ≠ 0 from hz)
  rcases (show z.im ≠ 0 from hz).lt_or_gt with h | h
  · have h' := (im_deckMap γ).2 h
    rw [gluedCoefficient_of_neg h, gluedCoefficient_of_neg h']
    obtain ⟨hs, hb⟩ := mirrorMap_facts hq
    have hL : IsOpen {w : ℂ | w.im < 0} := isOpen_lt continuous_im continuous_const
    refine tensorDilatation_pullTensor_deck hd.differentiableAt (hd.deriv ▸ hd0)
      ((hs.contMDiffAt (hL.mem_nhds h')).mdifferentiableAt (by simp)) ?_ (hb z h) (hb _ h')
    filter_upwards [hL.mem_nhds h] with w hw using mirrorMap_deckMap hγ hw
  · rw [gluedCoefficient_of_nonneg h.le, gluedCoefficient_of_nonneg ((im_deckMap γ).1 h).le,
      zero_mul, zero_mul]

/-- A map with the dilatation of the coefficient keeps it after a deck map. -/
theorem IsDilatationOn.comp_deckMap {h : ℂ → ℂ}
    (hh : IsDilatationOn (gluedCoefficient Y q) h offLine)
    (hq : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ q) (hγ : ∀ u, q (γ • u) = q u) :
    IsDilatationOn (gluedCoefficient Y q) (h ∘ deckMap γ) offLine := by
  refine hh.comp_right isOpen_offLine isOpen_offLine
    (fun w hw => (hasDerivAt_deckMap γ hw).1.differentiableAt.differentiableWithinAt)
    (fun w hw => ?_) (fun w hw => ?_) fun w hw => gluedCoefficient_deck hq hγ hw
  · rw [(hasDerivAt_deckMap γ hw).1.deriv]; exact (hasDerivAt_deckMap γ hw).2
  · rcases (show w.im ≠ 0 from hw).lt_or_gt with h | h
    · exact ((im_deckMap γ).2 h).ne
    · exact ((im_deckMap γ).1 h).ne'

/-- **The bound.**  If a compact set of the half-plane meets every orbit of the deck maps, the
coefficient is bounded by a number less than one. -/
theorem exists_norm_gluedCoefficient_le (hq : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ q)
    (hY : ∀ w : ℂ, w.im < 0 → 0 < (pullTensor Y (mirrorMap q) w 1).im) {K : Set ℍ}
    (hK : IsCompact K) (hcov : ∀ u : ℍ, ∃ g : SL(2, ℝ), (∀ v, q (g • v) = q v) ∧ g • u ∈ K) :
    ∃ k : ℝ, 0 ≤ k ∧ k < 1 ∧ ∀ z, ‖gluedCoefficient Y q z‖ ≤ k := by
  have hLo : {w : ℂ | w.im < 0} ⊆ offLine := fun w hw => ne_of_lt hw
  obtain ⟨k, hk0, hk1, hk⟩ := exists_norm_le_of_compact_orbits
    ((contDiffOn_gluedCoefficient hq hY).continuousOn.mono hLo)
    (fun z _ => norm_gluedCoefficient_lt_one hq hY z)
    ((hK.image continuous_coe).image Complex.continuous_conj)
    (by rintro _ ⟨_, ⟨u, -, rfl⟩, rfl⟩; simpa using u.im_pos) fun z hz => by
      obtain ⟨g, hg, hgK⟩ := hcov ⟨conj z, by simpa using hz⟩
      refine ⟨_, mem_image_of_mem _ (mem_image_of_mem _ hgK), ?_⟩
      obtain ⟨hd, hd0⟩ := hasDerivAt_deckMap g (z := z) (ne_of_lt hz)
      have hinv := norm_eq_of_invariant hd0
        (hd.deriv ▸ gluedCoefficient_deck (Y := Y) hq hg (hLo hz))
      rw [← hinv]
      congr 2
      have hc : 0 < (conj z).im := by simpa using hz
      rw [← ofComplex_apply_of_im_pos hc, ← deckMap_of_im_pos g hc, deckMap_conj,
        Complex.conj_conj]
  refine ⟨k, hk0, hk1, fun z => ?_⟩
  rcases lt_or_ge z.im 0 with h | h
  · exact hk z h
  · rw [gluedCoefficient_of_nonneg h, norm_zero]; exact hk0

/-! ### Holomorphy through the coefficient -/

/-- Let `p ∘ R = Q` on `U`, where `p` is holomorphic and `Q` has bijective differential.  Then `R`
has the dilatation of the structure pulled back by `Q`. -/
theorem isDilatationOn_of_lift {Q p : ℂ → S} {R : ℂ → ℂ} (hU : IsOpen U)
    (hb : ∀ w ∈ U, Function.Bijective (planeDeriv Q w))
    (hpos : ∀ w ∈ U, 0 < (pullTensor X Q w 1).im) (hR : ContDiffOn ℝ 1 R U)
    (hp : ∀ w ∈ U, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) p (R w)) (he : EqOn (p ∘ R) Q U)
    (hhol : ∀ w ∈ U, ∀ v, planeDeriv p (R w) (I * v) =
      structureAt X (Q w) (planeDeriv p (R w) v)) :
    IsDilatationOn (fun w => tensorDilatation (pullTensor X Q w)) R U := by
  have hRd : ∀ w ∈ U, DifferentiableAt ℝ R w := fun w hw =>
    (hR.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hw)
  refine isDilatationOn_of_tensor hR (fun w hw => pullTensor_sq (hb w hw)) hpos
    (fun w hw h0 => ?_) fun w hw => (intertwines_iff_comp (hp w hw) (hRd w hw)
      (he.eventuallyEq_of_mem (hU.mem_nhds hw)) (hb w hw)).1 (hhol w hw)
  have h := mfderiv_comp_apply w (hp w hw) (hRd w hw).mdifferentiableAt (1 : ℂ)
  rw [mfderiv_eq_fderiv, h0, Filter.EventuallyEq.mfderiv_eq (he.eventuallyEq_of_mem
    (hU.mem_nhds hw))] at h
  refine one_ne_zero (α := ℂ) ((hb w hw).1 ?_)
  exact (h.trans (map_zero _)).trans (map_zero (planeDeriv Q w)).symm

/-- Let `p ∘ R = Q` on `U`, where `R` has the dilatation of the structure pulled back by `Q`.
Then `p` is holomorphic at the points `R w`. -/
theorem holomorphicAt_of_lift {Q p : ℂ → S} {R : ℂ → ℂ} (hU : IsOpen U) (hz : z ∈ U)
    (hb : Function.Bijective (planeDeriv Q z)) (hpos : 0 < (pullTensor X Q z 1).im)
    (hR : IsDilatationOn (fun w => tensorDilatation (pullTensor X Q w)) R U)
    (hp : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) p (R z)) (he : EqOn (p ∘ R) Q U) (v : ℂ) :
    planeDeriv p (R z) (I * v) = structureAt X (Q z) (planeDeriv p (R z) v) :=
  (intertwines_iff_comp hp (hR.differentiableAt hU hz)
    (he.eventuallyEq_of_mem (hU.mem_nhds hz)) hb).2
      (hR.fderiv_tensor hz (pullTensor_sq hb) hpos) v

/-- A lift through a map holomorphic for `X` has the coefficient as dilatation above the line. -/
theorem isDilatationOn_upper {p : ℂ → S} {R : ℂ → ℂ}
    (hq : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ q)
    (hX : ∀ w : ℂ, 0 < w.im → ∀ v, pullTensor X (planeMap q) w v = I * v)
    (hU : IsOpen U) (hUu : U ⊆ {w | 0 < w.im}) (hR : ContDiffOn ℝ 1 R U)
    (hp : ∀ w ∈ U, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) p (R w))
    (he : EqOn (p ∘ R) (planeMap q) U)
    (hhol : ∀ w ∈ U, ∀ v, planeDeriv p (R w) (I * v) =
      structureAt X (planeMap q w) (planeDeriv p (R w) v)) :
    IsDilatationOn (gluedCoefficient Y q) R U :=
  (isDilatationOn_of_lift hU (fun w hw => (planeMap_facts hq).2 w (hUu hw))
    (fun w hw => by simp [hX w (hUu hw)]) hR hp he hhol).congr fun w hw => by
      simp only [gluedCoefficient_of_nonneg (le_of_lt (hUu hw)),
        tensorDilatation_eq_zero_of_eq_I_mul (hX w (hUu hw))]

/-- A lift through a map holomorphic for `Y` of the mirror map has the coefficient as dilatation
below the line. -/
theorem isDilatationOn_lower {p : ℂ → S} {R : ℂ → ℂ}
    (hq : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ q)
    (hY : ∀ w : ℂ, w.im < 0 → 0 < (pullTensor Y (mirrorMap q) w 1).im)
    (hU : IsOpen U) (hUl : U ⊆ {w | w.im < 0}) (hR : ContDiffOn ℝ 1 R U)
    (hp : ∀ w ∈ U, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) p (R w))
    (he : EqOn (p ∘ R) (mirrorMap q) U)
    (hhol : ∀ w ∈ U, ∀ v, planeDeriv p (R w) (I * v) =
      structureAt Y (mirrorMap q w) (planeDeriv p (R w) v)) :
    IsDilatationOn (gluedCoefficient Y q) R U :=
  (isDilatationOn_of_lift hU (fun w hw => (mirrorMap_facts hq).2 w (hUl hw))
    (fun w hw => hY w (hUl hw)) hR hp he hhol).congr fun w hw => by
      rw [gluedCoefficient_of_neg (hUl hw)]

/-- Above the line a map through which a solution of the coefficient lifts the covering is
holomorphic for `X`. -/
theorem holomorphicAt_upper {p : ℂ → S} {R : ℂ → ℂ}
    (hq : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ q)
    (hX : ∀ w : ℂ, 0 < w.im → ∀ v, pullTensor X (planeMap q) w v = I * v)
    (hU : IsOpen U) (hUu : U ⊆ {w | 0 < w.im})
    (hR : IsDilatationOn (gluedCoefficient Y q) R U) (hz : z ∈ U)
    (hp : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) p (R z)) (he : EqOn (p ∘ R) (planeMap q) U) (v : ℂ) :
    planeDeriv p (R z) (I * v) = structureAt X (planeMap q z) (planeDeriv p (R z) v) :=
  holomorphicAt_of_lift hU hz ((planeMap_facts hq).2 z (hUu hz))
    (by simp [hX z (hUu hz)])
    (hR.congr fun w hw => by
      simp only [gluedCoefficient_of_nonneg (le_of_lt (hUu hw)),
        tensorDilatation_eq_zero_of_eq_I_mul (hX w (hUu hw))]) hp he v

/-- Below the line a map through which a solution of the coefficient lifts the mirror map is
holomorphic for `Y`. -/
theorem holomorphicAt_lower {p : ℂ → S} {R : ℂ → ℂ}
    (hq : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ q)
    (hY : ∀ w : ℂ, w.im < 0 → 0 < (pullTensor Y (mirrorMap q) w 1).im)
    (hU : IsOpen U) (hUl : U ⊆ {w | w.im < 0})
    (hR : IsDilatationOn (gluedCoefficient Y q) R U) (hz : z ∈ U)
    (hp : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) p (R z)) (he : EqOn (p ∘ R) (mirrorMap q) U) (v : ℂ) :
    planeDeriv p (R z) (I * v) = structureAt Y (mirrorMap q z) (planeDeriv p (R z) v) :=
  holomorphicAt_of_lift hU hz ((mirrorMap_facts hq).2 z (hUl hz)) (hY z (hUl hz))
    (hR.congr fun _ hw => gluedCoefficient_of_neg (hUl hw)) hp he v

end Kleinian.Uniformisation
