/-
A tube of a link of the 3-sphere read in space.
-/
import Canon.Bridge.Proofs.Surgery.Tube
import Canon.Bridge.Proofs.Surgery.Framing
import Canon.CGP.QuadraticLinking
import Canon.Lemmas.Braid.ClosedBraidTube
import Canon.Lemmas.Knot.TubeCone
import Canon.Lemmas.Knot.TubeScale
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs
import Canon.Other.Proofs.Manifold.Surgery.Charge

/-!
# Tubes of the sphere read in space

A diffeomorphism of the sphere isotopic to the identity carries the solid tori of radius two of
a tube off the pole.  With the discs compressed radially into radius two the tube is then a tube
in space, whose circles of radius `1 / 8` are the boundary tori of the tube and whose circles of
radius one lie outside the collars of the boundary tori.

## Main definitions

* `Knot.Tube.compress T`: the tube with the discs compressed into radius two.
* `Knot.Tube.SpaceReading T`: a framed link of space with tubes that read the tube.

## Main results

* `Knot.Tube.exists_spaceReading_pole`
-/

noncomputable section

open scoped Manifold ContDiff Real
open Set Function Metric

namespace Knot.Tube

variable {n : ℕ}

/-- The factor of the radial compression. -/
def compressScale : ℝ := 16 / √3

theorem compressScale_pos : 0 < compressScale := by unfold compressScale; positivity

/-- The compressed radius: `1 / 8` goes to `1`, and every radius below two. -/
def compressRadius (r : ℝ) : ℝ := compressScale * r / √(1 + 64 / 3 * r ^ 2)

/-- The compression of the disc coordinate. -/
def compressDisc (z : ℂ) : ℂ := (compressScale : ℂ) * Knot.radialShrink (64 / 3) z

theorem compressDisc_apply (z : ℂ) :
    compressDisc z = ((compressScale / √(1 + 64 / 3 * ‖z‖ ^ 2) : ℝ) : ℂ) * z := by
  rw [compressDisc, Knot.radialShrink, Complex.normSq_eq_norm_sq, Complex.real_smul,
    div_eq_mul_inv]
  push_cast
  ring

theorem compressDisc_zero : compressDisc 0 = 0 := by simp [compressDisc_apply]

theorem norm_compressDisc (z : ℂ) : ‖compressDisc z‖ = compressRadius ‖z‖ := by
  have := compressScale_pos
  rw [compressDisc_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    compressRadius]
  ring

/-- The compression on a circle is a change of radius. -/
theorem compressDisc_mul {u : ℂ} (hu : ‖u‖ = 1) {r : ℝ} (hr : 0 ≤ r) :
    compressDisc ((r : ℂ) * u) = (compressRadius r : ℂ) * u := by
  rw [compressDisc_apply, norm_mul, hu, mul_one, Complex.norm_real, Real.norm_of_nonneg hr,
    compressRadius, div_eq_mul_inv, div_eq_mul_inv]
  push_cast
  ring

/-- The circles of radius `1 / 8` become those of radius one. -/
theorem compressRadius_eighth : compressRadius (1 / 8) = 1 := by
  have h3 : (0 : ℝ) < √3 := by positivity
  rw [compressRadius, compressScale,
    show (1 : ℝ) + 64 / 3 * (1 / 8) ^ 2 = 4 / 3 by norm_num,
    show (4 : ℝ) / 3 = (2 / √3) ^ 2 by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num,
    Real.sqrt_sq (by positivity)]
  field_simp
  norm_num

theorem compressRadius_lt_two {r : ℝ} (hr : 0 ≤ r) : compressRadius r < 2 := by
  have h3 : (0 : ℝ) < √3 := by positivity
  rw [compressRadius, div_lt_iff₀ (Real.sqrt_pos.2 (by positivity)),
    show compressScale * r = √(256 / 3 * r ^ 2) by
      rw [show (256 : ℝ) / 3 * r ^ 2 = (compressScale * r) ^ 2 by
        rw [compressScale, mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; ring,
      Real.sqrt_sq (mul_nonneg compressScale_pos.le hr)],
    show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
    ← Real.sqrt_mul (by norm_num)]
  exact Real.sqrt_lt_sqrt (by positivity) (by linarith)

theorem compressRadius_strictMono : StrictMonoOn compressRadius (Ici 0) := by
  intro a (ha : 0 ≤ a) b _ hab
  have hb : 0 < b := lt_of_le_of_lt ha hab
  have ha' : (0 : ℝ) < √(1 + 64 / 3 * a ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hb' : (0 : ℝ) < √(1 + 64 / 3 * b ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [compressRadius, compressRadius, div_lt_div_iff₀ ha' hb', mul_assoc, mul_assoc]
  refine mul_lt_mul_of_pos_left ?_ compressScale_pos
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  nlinarith [mul_self_lt_mul_self ha hab]

/-- The circle of radius one becomes one outside the collars of the boundary tori. -/
theorem lt_compressRadius_one : 15 / 8 < compressRadius 1 := by
  have h3 : (0 : ℝ) < √3 := by positivity
  rw [compressRadius, compressScale, one_pow, mul_one, mul_one,
    lt_div_iff₀ (Real.sqrt_pos.2 (by norm_num)), lt_div_iff₀ h3, mul_assoc,
    ← Real.sqrt_mul (by norm_num), show ((1 : ℝ) + 64 / 3) * 3 = 67 by norm_num]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 67 by norm_num), Real.sqrt_nonneg 67]

section Compress

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {L : Link (𝓡 3) M n}

/-- The tube with the discs compressed into radius two. -/
def compress (T : Tube L) : Tube L :=
  (T.scale compressScale compressScale_pos.ne').squeeze (fun _ => 64 / 3) fun _ => by norm_num

theorem compress_apply (T : Tube L) (i : Fin n) (t : ℝ) (z : ℂ) :
    T.compress i (t, z) = T i (t, compressDisc z) := rfl

/-- The compression does not change the isotopy class of the core pairs. -/
theorem corePair_compress_isotopicB (T : Tube L) (i : Fin n) :
    (T.corePair i).IsotopicB (T.compress.corePair i) := by
  let r : ℝ → ℝ := fun u => 1 + (compressRadius 1 - 1) * Real.smoothTransition u
  have hr : ContDiff ℝ ∞ r :=
    contDiff_const.add (contDiff_const.mul Real.smoothTransition.contDiff)
  have hr0 : ∀ u, (r u : ℂ) ≠ 0 := fun u => Complex.ofReal_ne_zero.2 (by
    have h := mul_nonneg (show (0 : ℝ) ≤ compressRadius 1 - 1 by linarith [lt_compressRadius_one])
      (Real.smoothTransition.nonneg u)
    exact (show (0 : ℝ) < r u by simp only [r]; linarith).ne')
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
  have e1 : T.pushPair i i (r 1) (Or.inr (hr0 1)) = T.compress.corePair i := by
    refine Link.ext fun a t => ?_
    fin_cases a
    · rw [Fin.zero_eta, pushPair_zero, corePair_zero]
    · show T i (t, (r 1 : ℂ)) = T i (t, compressDisc ((1 : ℕ) : ℂ))
      rw [show ((1 : ℕ) : ℂ) = ((1 : ℝ) : ℂ) * 1 by simp,
        compressDisc_mul norm_one zero_le_one, mul_one]
      simp [r, Real.smoothTransition.one]
  have h := Link.isotopic_of_isSmoothFamily hF 0 1
  rwa [e0, e1] at h

end Compress

variable {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- A framed link of space with tubes of period one which reads the compressed tube `T` through a
diffeomorphism of the sphere isotopic to the identity. -/
structure SpaceReading (T : Tube L) where
  /-- The diffeomorphism of the sphere. -/
  toDiffeo : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
  /-- The framed link of space. -/
  link : Canon.SpatialFramedLink
  /-- The numbering of its components. -/
  index : Fin n ≃ Fin link.numComponents
  /-- Its tubes. -/
  tube : Fin link.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)
  hasTubeFramings : link.toLink.HasTubeFramings tube link.framingNumber
  preserves : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) toDiffeo
  stereoInv_tube : ∀ (i : Fin n) (t : ℝ) (z : ℂ),
    stereoInv (tube (index i) (t, z)) = toDiffeo (T i (2 * π * t, compressDisc z))
  linkingMatrix_eq : ∀ i j, link.linkingMatrix (index i) (index j) =
    CGP.IsQuadraticLinkingValue.framedLinkingMatrix T i j

/-- A point off the solid tori of radius two is carried to the pole by a reading. -/
theorem exists_spaceReading_pole (T : Tube L) (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hp : ∀ (i : Fin n) (q : ℝ × ℂ), ‖q.2‖ < 2 → T i q ≠ p) :
    ∃ S : T.SpaceReading, S.toDiffeo p = spherePole := by
  have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 1)
  obtain ⟨g, hg, hgp⟩ := Canon.exists_isIsotopicToIdIn_apply_eq (n := 3)
    (U := (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) isOpen_univ isPreconnected_univ
    (mem_univ p) (mem_univ spherePole)
  obtain ⟨ψ, hψ, -, hψ0, hψ1, -⟩ := hg
  have hψ0' : ψ 0 = Diffeomorph.refl (𝓡 3) _ ∞ := Diffeomorph.ext fun x => hψ0 x
  have hgp' : ψ 1 p = spherePole := (congrFun hψ1 p).trans hgp
  let T₁ : Tube (L.mapDiffeo (ψ 1)) := T.compress.mapDiffeo (ψ 1)
  have hav : ∀ i q, T₁ i q ≠ spherePole := fun i q e => by
    obtain ⟨a, z⟩ := q
    refine hp i (a, compressDisc z) ?_ ((ψ 1).injective (e.trans hgp'.symm))
    show ‖compressDisc z‖ < 2
    rw [norm_compressDisc]
    exact compressRadius_lt_two (norm_nonneg _)
  obtain ⟨k, hk, -⟩ := Link.exists_toSphere_eq (L.mapDiffeo (ψ 1)) fun i t e =>
    hav i (t, 0) ((T₁.core i t).trans e)
  obtain ⟨S, hS⟩ := exists_toSphere_eq (T₁.copy k.toSphere fun i t => by rw [hk]) hav
  have hiso : ∀ {m : ℕ} (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m),
      K.IsotopicB (K.mapDiffeo (ψ 1)) := fun K =>
    Link.isotopic_of_smoothAmbientIsotopic ⟨inferInstance, inferInstance, ψ, hψ, hψ0', rfl⟩
  -- the framings
  have hlk : ∀ i, (S.corePair i).linkingNumber 0 1 = (T.corePair i).sphereLinkingNumber 0 1 := by
    intro i
    rw [← sphereLinkingNumber_corePair_toSphere, hS]
    have h1 : (T₁.copy k.toSphere fun i t => by rw [hk]).corePair i =
        (T.compress.corePair i).mapDiffeo (ψ 1) := Link.ext fun j t => by
      fin_cases j <;> rfl
    rw [h1, ← (hiso _).sphereLinkingNumber_eq]
    exact ((T.corePair_compress_isotopicB i).sphereLinkingNumber_eq 0 1).symm
  obtain ⟨v, hv, hvn⟩ := Canon.SpatialFramedLink.exists_framingNumber_eq_apply k.toPeriodOne
    fun i => (T.corePair i).sphereLinkingNumber 0 1
  let F : Canon.SpatialFramedLink := ⟨k.toPeriodOne, v, hv⟩
  have hTF : F.toLink.HasTubeFramings S.toPeriodOne F.framingNumber := by
    have h := (S.hasTubeFramings_toPeriodOne_iff _).2 hlk
    rwa [show (fun i => (T.corePair i).sphereLinkingNumber 0 1) = F.framingNumber from
      funext fun i => (hvn i).symm] at h
  refine ⟨⟨ψ 1, F, Equiv.refl _, S.toPeriodOne, hTF,
    Manifold.Orientation.preserves_of_diffeomorph_family _ ψ hψ hψ0' 1,
    fun i t z => ?_, fun i j => ?_⟩, hgp'⟩
  · show S.toSphere i (2 * π * t, z) = _
    rw [hS]
    rfl
  · have h1 := congrFun (congrFun
      (Link.linkingMatrix_toSphere_ofPeriodOne F (Equiv.refl (Fin n))) i) j
    rw [Matrix.submatrix_apply] at h1
    rw [← h1, show Link.ofPeriodOne F.toLink (Equiv.refl (Fin n)) = k from
      Link.ofPeriodOne_toPeriodOne k, hk]
    simp only [CGP.IsQuadraticLinkingValue.framedLinkingMatrix, Link.linkingMatrix,
      Matrix.of_apply]
    split_ifs with h
    · exact hvn i
    · exact ((hiso L).sphereLinkingNumber_eq i j).symm

end Knot.Tube
