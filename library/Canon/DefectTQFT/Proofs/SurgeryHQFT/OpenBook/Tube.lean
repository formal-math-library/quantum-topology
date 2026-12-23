/-
Surgery on a closed braid along a tube with exact blackboard discs.
-/
import Canon.Lemmas.Braid.ClosedBraidTube
import Canon.Lemmas.Braid.ClosureSelfLinking
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.TubeAmbient
import Canon.Lemmas.Knot.TubeAmbientSphere
import Canon.Lemmas.Knot.TubeChange
import Canon.Lemmas.Knot.TubeFraming
import Canon.Lemmas.Knot.TubeScale
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold3.SlamDunk.Squash
import Canon.Lemmas.Manifold3.SurgeryMap
import Canon.Lemmas.Manifold3.SurgeryMapDisc

/-!
# Surgery along the blackboard tube of a closed braid

A closed braid has a tube whose discs lie in the half-planes of the axis and are round there,
with the blackboard framing.  A surgery map along any tube with this framing changes, inside an
arbitrarily thin neighbourhood of the link, into one along the round tube.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.exists_roundTube`: the round tube and its framing.
* `DefectTQFT.SurgeryHQFT.OpenBook.exists_surgeryMap_of_framing`: change of tube, supported in
  the new tube.
-/

open scoped Manifold ContDiff Topology
open Metric Set

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook

/-- The radius of the round tube at the disc coordinate `z`, as a factor. -/
def tubeScale (ε : ℝ) (z : ℂ) : ℝ :=
  ε * (√(1 + 2 * ‖z‖ ^ 2))⁻¹

theorem univBall_squash {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    OpenPartialHomeomorph.univBall (0 : ℂ) ε (Knot.radialShrink 1 z) =
      (tubeScale ε z : ℂ) * z := by
  set a := √(1 + ‖z‖ ^ 2) with ha
  have ha0 : 0 < a := by positivity
  have hr : Knot.radialShrink 1 z = ((a⁻¹ : ℝ) : ℂ) * z := by
    rw [Knot.radialShrink, one_mul, Complex.normSq_eq_norm_sq, Complex.real_smul]
  have hn : ‖((a⁻¹ : ℝ) : ℂ) * z‖ = a⁻¹ * ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [Kirby.univBall_zero_apply hε, hr, hn, ← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  have hs : √(1 + (a⁻¹ * ‖z‖) ^ 2) = √(1 + 2 * ‖z‖ ^ 2) / a := by
    rw [ha, ← Real.sqrt_div' _ (by positivity)]
    congr 1
    have : a ^ 2 = 1 + ‖z‖ ^ 2 := Real.sq_sqrt (by positivity)
    field_simp
    rw [← ha, this]
    ring
  rw [tubeScale, hs, inv_div]
  field_simp

theorem univBall_one (z : ℂ) :
    Knot.radialShrink 1 z = OpenPartialHomeomorph.univBall (0 : ℂ) 1 z := by
  rw [Kirby.univBall_zero_apply one_pos, Knot.radialShrink, one_mul, one_mul,
    Complex.normSq_eq_norm_sq, Complex.real_smul]

variable {n m : ℕ} {w : List (Fin (n - 1) × Bool)} {f : Fin m → Fin n}
  {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}

open Braid Braid.ClosedBraid in
/-- **The round tube of a closed braid**, thin, oriented and with the blackboard framing. -/
theorem exists_roundTube (hL : IsClosedBraidFrom w f L) :
    ∃ (T : Knot.Tube L) (ε : ℝ), 0 < ε ∧ ε ≤ 1 / 10 ∧
      T.toSphere.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      (∀ c, (T.toSphere.corePair c).sphereLinkingNumber 0 1 =
        ReshetikhinTuraev.linkingMatrix w (ReshetikhinTuraev.Component.mk w (f c))
          (ReshetikhinTuraev.Component.mk w (f c))) ∧
      ∀ c (x : ℝ × ℂ), T c x = pageDisc (L c)
        (Function.minimalPeriod (strandPerm w) (f c)) (x.1,
          OpenPartialHomeomorph.univBall (0 : ℂ) ε x.2) := by
  set N : Fin m → ℕ := fun c => Function.minimalPeriod (strandPerm w) (f c)
  set Φ : Fin m → ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := fun c => pageDisc (L c) (N c) with hΦdef
  have hΦ : ∀ c, ContDiff ℝ ∞ (Φ c) := fun c => contDiff_pageDisc (L.contDiff c) _
  have hper : ∀ c t z, Φ c (t + 2 * Real.pi, z) = Φ c (t, z) := fun c =>
    pageDisc_add_two_pi (L.periodic c) (N c)
  have hcore : ∀ c t, Φ c (t, 0) = L c t := fun c t => pageDisc_zero (L c) _ t
  have hang : ∀ c t, 0 < Real.cos (N c * t) * deriv (L c) t 1 -
      Real.sin (N c * t) * deriv (L c) t 0 := by
    intro c t
    have h1 := IsClosedBraid.angular_velocity_pos ⟨f, hL⟩ c t
    have hr := one_le_strandPos_fst w (f c) (N c * t)
    have h0 : L c t 0 = (strandPos w (f c) (N c * t)).1 * Real.cos (N c * t) := by
      rw [hL.2 c t, cyl_apply_zero]
    have h0' : L c t 1 = (strandPos w (f c) (N c * t)).1 * Real.sin (N c * t) := by
      rw [hL.2 c t, cyl_apply_one]
    rw [h0, h0'] at h1
    nlinarith [h1, hr]
  have hinv0 : ∀ c t, ∃ e : (ℝ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      (e : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) = fderiv ℝ (Φ c) (t, 0) := fun c t =>
    exists_equiv_fderiv_pageDisc (L.contDiff c) (hang c t)
  have hbr := IsClosedBraid.isBraided (w := w) (L := L) ⟨f, hL⟩
  choose ε₀ hε₀ hlk using fun c => hL.exists_pos_linkingIntegral_pushoff_eq
    (K := upright L hbr) (isBlackboard_upright L hbr) c
  obtain ⟨δ, hδ, hδ0, hδε⟩ : ∃ δ > 0, δ ≤ 1 / 10 ∧ ∀ c, δ ≤ ε₀ c := by
    obtain ⟨o, ho⟩ := Finite.exists_min fun o : Option (Fin m) => o.elim (1 / 10) ε₀
    refine ⟨o.elim (1 / 10) ε₀, ?_, ho none, fun c => ho (some c)⟩
    cases o with
    | none => norm_num
    | some c => exact hε₀ c
  obtain ⟨ε, hε, hεδ, T, hT⟩ := Knot.Tube.exists_eq_comp_univBall L Φ hΦ hper hcore hinv0 hδ
  refine ⟨T, ε, hε, hεδ.trans hδ0, ?_, fun c => ?_, hT⟩
  · refine Knot.Tube.preservesOrientation_toSphere T fun c => ⟨(0, 0), ?_⟩
    have hTc : (T c : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)) =
        fun p => Φ c (p.1, OpenPartialHomeomorph.univBall (0 : ℂ) ε p.2) := funext (hT c)
    rw [hTc]
    refine Knot.Tube.preservesAt_comp_univBall
      (((hΦ c).differentiable (by simp)).differentiableAt) hε ?_
    rw [det_fderiv_pageDisc (L.contDiff c)]
    exact hang c 0
  have he : T.toSphere.corePair c = (T.corePair c).toSphere := Knot.Link.ext fun _ _ => rfl
  rw [he, Knot.Link.sphereLinkingNumber_toSphere]
  refine Knot.Link.linkingNumber_eq_of_linkingIntegral_eq _ (by decide) ?_
  set ρ := ε * (√(1 + ‖(1 : ℂ)‖ ^ 2))⁻¹ with hρ
  have hρε : ρ ≤ ε₀ c := by
    refine le_trans (le_trans ?_ hεδ) (hδε c)
    exact mul_le_of_le_one_right hε.le (inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by simp)))
  rw [← hlk c ρ (by positivity) hρε]
  congr 1
  · funext t
    exact Knot.Tube.corePair_zero T c t
  · funext t
    show T c (t, ((1 : ℕ) : ℂ)) = L c t + ρ • EuclideanSpace.single 2 (1 : ℝ)
    rw [hT, Nat.cast_one, Kirby.univBall_zero_apply hε, ← hρ, mul_one]
    ext i
    fin_cases i <;> simp [Φ, pageDisc, cyl]

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y m}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I' ∞ M] {oM : Manifold.Orientation I' M} {T : Knot.Tube K} {p q : Fin m → ℤ}
  {g : Y → M}

/-- **A surgery map moved by a diffeomorphism of the ambient manifold**: it serves the moved
tube. -/
theorem isSurgeryMap_comp_symm (hg : Manifold3.IsSurgeryMap oY T p q oM g)
    (Ξ : Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y) (hΞ : oY.Preserves oY Ξ.symm) (hΞ' : oY.Preserves oY Ξ)
    {K' : Knot.Link (𝓡 3) Y m} (T' : Knot.Tube K') (hT' : ∀ i z, T' i z = Ξ (T i z)) :
    Manifold3.IsSurgeryMap oY T' p q oM (g ∘ Ξ.symm) := by
  obtain ⟨h2, hTo, h, r, s, he, hgs, ⟨oU, hval, hgo⟩, hhs, hho, hcov, hdet, hglue, hinj, hcore⟩ :=
    hg
  have hfix : ∀ i t, Ξ (K i t) = K' i t := fun i t => by
    rw [← T.core i t, ← hT', T'.core]
  have hmem : ∀ y : Y, y ∈ K'.complement ↔ Ξ.symm y ∈ K.complement := fun y => by
    simp only [Knot.Link.mem_complement]
    refine ⟨fun hy i t e => hy i t ?_, fun hy i t e => hy i t ?_⟩
    · rw [← hfix i t, e, Ξ.apply_symm_apply]
    · rw [← e, ← hfix i t, Ξ.symm_apply_apply]
  set e : K'.complement ≃ₜ K.complement := Ξ.symm.toHomeomorph.subtype hmem with he'
  have hes : ContMDiff (𝓡 3) (𝓡 3) ∞ e := fun y =>
    (ContMDiff.subtypeVal_comp_iff K.complement e).1
      ((Ξ.symm.contMDiff).comp (contMDiff_subtype_val (n := ∞))) y
  refine ⟨h2, fun i z => ?_, h, r, s, he.comp e.isOpenEmbedding, hgs.comp hes,
    ⟨oY.restrictOpens K'.complement, oY.restrictOpens_preserves _, fun y => ?_⟩, hhs, hho, ?_,
    hdet, fun i y t u θ hy => ?_, hinj, fun i t ⟨y, hy⟩ => hcore i t ⟨e y, hy⟩⟩
  · rw [show (T' i : ℝ × ℂ → Y) = Ξ ∘ T i from funext (hT' i)]
    exact (hΞ' _).comp (hTo i z) (Ξ.mdifferentiable (by simp) _)
      ((T.contMDiff_self i).mdifferentiableAt (by simp))
  · refine Manifold.Orientation.PreservesAt.comp (g := fun y : K.complement => g y) (f := e)
      (hgo (e y)) ?_ ((hgs _).mdifferentiableAt (by simp)) ((hes y).mdifferentiableAt (by simp))
    refine Manifold.Orientation.PreservesAt.of_comp_left (g := Subtype.val) (hval (e y)) ?_
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      ((hes y).mdifferentiableAt (by simp))
    exact (hΞ _).comp (oY.restrictOpens_preserves _ y) (Ξ.symm.mdifferentiable (by simp) _)
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
  · rw [← hcov]
    congr 1
    exact e.surjective.range_comp fun y : K.complement => g y
  · refine hglue i (e y) t u θ ?_
    change Ξ.symm (y : Y) = _
    rw [hy, hT', Ξ.symm_apply_apply]

/-- **Uniqueness of framed tubes, with support**: the diffeomorphism moves only points of the two
tubes. -/
theorem exists_diffeomorph_supported
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (A B : Knot.Tube K)
    (hA : A.PreservesOrientation (Manifold.sphereOrientation 3))
    (hB : B.PreservesOrientation (Manifold.sphereOrientation 3))
    (hlk : ∀ i, (A.corePair i).sphereLinkingNumber 0 1 = (B.corePair i).sphereLinkingNumber 0 1) :
    ∃ Ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (∀ o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        o.Preserves o Ξ) ∧
      (∀ i (t : ℝ) (z : ℂ), ‖z‖ ≤ 1 → Ξ (A i (t, z)) = B i (t, z)) ∧
      ∀ x, (∀ i z, A i z ≠ x) → (∀ i z, B i z ≠ x) → Ξ x = x := by
  choose S G k ε Γ₃ Γ₄ hS hG hAG hε hΓ₃ hΓ₄ h3G h43 h4 using A.exists_isCoreFamily_change B
  obtain ⟨Ξ₄, hΞ₄o, hΞ₄, hs₄⟩ := A.exists_diffeomorph_of_isCoreFamily_supported hΓ₄
  obtain ⟨Ξ₃, hΞ₃o, hΞ₃, hs₃⟩ := A.exists_diffeomorph_of_isCoreFamily_supported hΓ₃
  obtain ⟨Ξ₁, hΞ₁o, hΞ₁, hs₁⟩ := B.exists_diffeomorph_of_isCoreFamily_supported fun i =>
    Knot.isCoreFamily_radialShrink (hS i)
  set Ξ := Ξ₄.symm.trans (Ξ₃.trans Ξ₁.symm)
  have ho : ∀ o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      o.Preserves o Ξ := fun o => (hΞ₄o o).diffeomorph_symm.diffeomorph_trans
    ((hΞ₃o o).diffeomorph_trans (hΞ₁o o).diffeomorph_symm)
  have hpos : ∀ i, ε i = true := fun i =>
    (hε i).2 fun t => Knot.Tube.coreDet_pos_of_preservesOrientation hA hB i (hG i) (hAG i) t
  have htw : ∀ i (t : ℝ) (z : ℂ), ‖z‖ ≤ 1 → Ξ (A.twist k i (t, z)) = B i (t, z) := by
    intro i t z hz
    have e4 := hΞ₄ i (t, z) hz
    rw [h4, h43, hpos i] at e4
    have e1 := hΞ₁ i (t, z) hz
    simp only [Real.smoothTransition.zero, mul_zero, Knot.radialShrink_zero_left,
      Real.smoothTransition.one, mul_one] at e1
    show Ξ₁.symm (Ξ₃ (Ξ₄.symm _)) = _
    rw [Knot.Tube.twist_apply]
    simp only [if_true] at e4
    rw [← e4, Ξ₄.symm_apply_apply, hΞ₃ i (t, z) hz, h3G, hAG, ← e1, Ξ₁.symm_apply_apply]
  have hA' : (A.twist k).PreservesOrientation (Manifold.sphereOrientation 3) := fun i =>
    Knot.Tube.twist_preserves k (hA i)
  have hk : ∀ i, k i = 0 := fun i => by
    have h1 := Knot.Tube.sphereLinkingNumber_corePair_eq_of_homeomorph hA' hB Ξ.toHomeomorph htw i
    rw [Knot.Tube.sphereLinkingNumber_corePair_twist_of_preservesOrientation hA k i, hlk i] at h1
    linarith
  refine ⟨Ξ, ho, fun i t z hz => ?_, fun x hxA hxB => ?_⟩
  · have h1 := htw i t z hz
    rw [Knot.Tube.twist_apply, hk i] at h1
    simpa using h1
  · show Ξ₁.symm (Ξ₃ (Ξ₄.symm x)) = x
    have e₄ : Ξ₄.symm x = x := by
      conv_lhs => rw [← hs₄ x hxA, Ξ₄.symm_apply_apply]
    have e₁ : Ξ₁.symm x = x := by
      conv_lhs => rw [← hs₁ x hxB, Ξ₁.symm_apply_apply]
    rw [e₄, hs₃ x hxA, e₁]

/-- A surgery map serves a tube with the same parametrizations. -/
theorem isSurgeryMap_congr (hg : Manifold3.IsSurgeryMap oY T p q oM g) {T' : Knot.Tube K}
    (h : ∀ i x, T' i x = T i x) : Manifold3.IsSurgeryMap oY T' p q oM g := by
  have e : T' = T := by
    cases T
    cases T'
    congr
    funext i x
    exact h i x
  rwa [e]

/-- **Change of tube with the same framing**, inside the new tube: a surgery map along a tube of
the 3-sphere agrees outside the new tube with a surgery map along a squeeze of the new tube. -/
theorem exists_surgeryMap_of_framing
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {A : Knot.Tube K} {p q : Fin m → ℤ}
    {σ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (hσ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) A p q oM σ) (B : Knot.Tube K)
    (hB : B.PreservesOrientation (Manifold.sphereOrientation 3))
    (hlk : ∀ i, (A.corePair i).sphereLinkingNumber 0 1 = (B.corePair i).sphereLinkingNumber 0 1)
    (B' : Knot.Tube K) (hB' : ∀ i x, B' i x = B i (x.1, Knot.radialShrink 1 x.2)) :
    ∃ σ₀ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M,
      Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) B' p q oM σ₀ ∧
      ∀ y, (∀ i z, B i z ≠ y) → σ₀ y = σ y := by
  choose ρ hρ hρmem using fun i => B.exists_pos_forall_mem_range A i
  obtain ⟨r, hr, hrρ⟩ : ∃ r > 0, ∀ i, r ≤ ρ i := by
    obtain ⟨o, ho⟩ := Finite.exists_min fun o : Option (Fin m) => o.elim 1 ρ
    refine ⟨o.elim 1 ρ, ?_, fun i => ho (some i)⟩
    cases o with
    | none => exact one_pos
    | some i => exact hρ i
  -- the thin part of the given tube
  set A' : Knot.Tube K := A.squash (fun _ => r⁻¹ ^ 2) (fun _ => by positivity) with hA'def
  have hA' : A'.PreservesOrientation (Manifold.sphereOrientation 3) :=
    Knot.Tube.squash_preservesOrientation hσ.2.1 _ _
  have hA'B : ∀ i z, A' i z ∈ range (B i) := fun i z => by
    rw [show A' i z = A i (z.1, Knot.radialShrink (r⁻¹ ^ 2) z.2) from rfl]
    exact hρmem i _ _ ((Knot.norm_radialShrink_lt hr le_rfl _).le.trans (hrρ i))
  have hlk' : ∀ i, (A'.corePair i).sphereLinkingNumber 0 1 =
      (B.corePair i).sphereLinkingNumber 0 1 := fun i => by
    rw [hA'def, Knot.Tube.sphereLinkingNumber_corePair_squash]
    exact hlk i
  obtain ⟨Ξ, hΞo, hΞ, hsupp⟩ := exists_diffeomorph_supported A' B hA' hB hlk'
  have hσ' : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) A' p q oM σ := by
    have h := (hσ.scale hr).of_univBall (T' := (A.scale r hr.ne').squash (fun _ => 1)
      (fun _ => zero_le_one)) (R := fun _ => 1) (fun _ => one_pos) fun i x => ?_
    · refine isSurgeryMap_congr (h.scale (inv_pos.2 hr)) fun i x => ?_
      show A i (x.1, Knot.radialShrink (r⁻¹ ^ 2) x.2) =
        A i (x.1, (r : ℂ) * Knot.radialShrink 1 (((r⁻¹ : ℝ) : ℂ) * x.2))
      have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
      rw [Knot.radialShrink, Knot.radialShrink, one_mul, Complex.normSq_mul,
        Complex.normSq_ofReal, Complex.real_smul, Complex.real_smul, ← pow_two,
        Complex.ofReal_inv r, mul_left_comm, ← mul_assoc (r : ℂ), mul_inv_cancel₀ hr', one_mul]
    · show A i (x.1, (r : ℂ) * Knot.radialShrink 1 x.2) =
        A i (x.1, (r : ℂ) * OpenPartialHomeomorph.univBall (0 : ℂ) 1 x.2)
      rw [univBall_one]
  have hfix : ∀ i t, Ξ (K i t) = K i t := fun i t => by
    have := hΞ i t 0 (by simp)
    rwa [A'.core, B.core] at this
  set C : Knot.Tube K := (A'.map Ξ Ξ.contMDiff Ξ.injective
    (fun x => (Ξ.mfderivToContinuousLinearEquiv (by simp) x).injective)).copy K
      fun i t => (hfix i t).symm with hC
  refine ⟨σ ∘ Ξ.symm, ?_, fun y hy => ?_⟩
  · have h := isSurgeryMap_comp_symm hσ' Ξ (hΞo _).diffeomorph_symm (hΞo _) C fun i z => rfl
    refine h.of_univBall (R := fun _ => 1) (fun _ => one_pos) fun i x => ?_
    have hsm : ‖OpenPartialHomeomorph.univBall (0 : ℂ) 1 x.2‖ ≤ 1 := by
      rw [← univBall_one]
      exact (Knot.norm_radialShrink_lt one_pos (by simp) _).le
    rw [hB', univBall_one]
    exact (hΞ i x.1 _ hsm).symm
  · have e : Ξ y = y := hsupp y (fun i z e => by
      obtain ⟨z', hz'⟩ := hA'B i z
      exact hy i z' (hz'.trans e)) hy
    show σ (Ξ.symm y) = σ y
    conv_lhs => rw [← e, Ξ.symm_apply_apply]

end DefectTQFT.SurgeryHQFT.OpenBook
