/-
Shells of cobordisms with an end moved by an isotopy of space.
-/
import Canon.Lasagna.KhovanovTheory
import Canon.Lasagna.SphereProduct.Proofs.Shapes.TubeTransport
import Canon.Lemmas.Knot.Cobordism.AmbientTrack
import Canon.Lemmas.Knot.Cobordism.IsotopyTrack
import Canon.Lemmas.Lasagna.Twist.Proofs.Shells.Transport
import Canon.Lemmas.Lasagna.Twist.ShellTransport
import Canon.Lemmas.Manifold.Orientation.EuclideanLinear
import Canon.Lemmas.FurtherProofs.LasagnaAlgebra.MirrorCobordism

/-!
# Shells with a moved end

An isotopy of space that moves one end of a link cobordism sweeps out a track.  The shell of the
cobordism is carried to the shell of the cobordism followed, or preceded, by the track, by a
diffeomorphism of four-space that keeps the norm and the sphere at the other end, and the maps of
the two shells correspond.  The framings of the links at the ends are arbitrary.

## Main definitions and results

* `Lasagna.endProfile`: the profile along which the ends are moved.
* `Lasagna.IsMirroredMotion`: a motion of space with the mirrored one of the sphere.
* `Lasagna.Diagram.IsShellOf.exists_stack_track`, `Lasagna.Diagram.IsShellOf.exists_track_stack`:
  the upper end and the lower end moved.
-/

open scoped Manifold ContDiff DirectSum Topology
open Metric Set Module Filter

noncomputable section

namespace Knot

variable {m m' : ℕ} {Y : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
  {Y' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m'}

/-- **The track of a moved link.**  A motion that ends with `Y` at the oriented curves of `Y'`,
numbered and parametrised in any way, run along a profile that rests near both ends, sweeps out a
track from `Y` to `Y'`. -/
theorem AmbientMotion.exists_isTrack (θ : AmbientMotion)
    (h : ∃ (e : Fin m ≃ Fin m') (φ : Fin m → ℝ → ℝ), ∀ i, ContDiff ℝ ∞ (φ i) ∧
      (∀ t, 0 < deriv (φ i) t) ∧ (∀ t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi) ∧
      ∀ t, θ.toFun 1 (Y i t) = Y' (e i) (φ i t))
    {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) (h0 : ∃ ε > 0, ∀ t < ε, β t = 0)
    (h1 : ∃ ε > 0, ∀ t > 1 - ε, β t = 1) :
    ∃ T : LinkCobordism Y Y', T.IsTrack ∧
      ∀ x t, (x, t) ∈ T.carrier ↔ x ∈ (θ.moveLink Y (β t)).carrier := by
  obtain ⟨e, φ, hφ⟩ := h
  obtain rfl : m = m' := by simpa using Fintype.card_congr e
  obtain ⟨ε, hε, h0⟩ := h0
  obtain ⟨ε', hε', h1⟩ := h1
  have hone : β 1 = 1 := h1 1 (by linarith)
  let f : Link.Isotopy Y Y' :=
    { toFun := fun t => θ.moveLink Y (β t)
      contMDiff' := fun i => Link.contMDiff_prod_iff_contDiff.2 (θ.contDiff_moveLink Y hβ i)
      start' := ⟨ε, hε, fun t ht => by rw [h0 t ht, θ.moveLink_zero]⟩
      finish' := ⟨ε', hε', fun t ht => by rw [h1 t ht, hone]⟩
      isReparametrization' := ⟨e, φ, fun i => ⟨(hφ i).1, (hφ i).2.1, (hφ i).2.2.1, fun t => by
        rw [hone]
        exact (hφ i).2.2.2 t⟩⟩ }
  exact ⟨f.track (Equiv.refl _) fun _ _ => rfl, ⟨_, f, f.isTrackOf_track _ _⟩, fun _ _ => Iff.rfl⟩

end Knot

namespace Lasagna

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The sphere. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The profile along which the ends of shells are moved: `0` up to the time `1 / 2` and `1` from
some time less than `1` on. -/
def endProfile (t : ℝ) : ℝ :=
  Knot.LinkCobordism.trackProfile (2 * Real.smoothTransition t - 1)

/-- The transition is symmetric about `1 / 2`. -/
theorem smoothTransition_one_sub (t : ℝ) :
    Real.smoothTransition (1 - t) = 1 - Real.smoothTransition t := by
  have h := (Real.smoothTransition.pos_denom t).ne'
  rw [Real.smoothTransition, Real.smoothTransition, sub_sub_cancel, eq_sub_iff_add_eq,
    add_comm (expNegInvGlue (1 - t)), ← add_div, add_comm (expNegInvGlue (1 - t)), div_self h]

/-- The profile is smooth. -/
theorem contDiff_endProfile : ContDiff ℝ ∞ endProfile :=
  Knot.LinkCobordism.contDiff_trackProfile.comp
    ((contDiff_const.mul Real.smoothTransition.contDiff).sub contDiff_const)

/-- The transition has the value `1 / 2` at `1 / 2`. -/
theorem smoothTransition_half : Real.smoothTransition (1 / 2) = 1 / 2 := by
  have h := smoothTransition_one_sub (1 / 2)
  norm_num at h ⊢
  linarith

/-- The profile vanishes until some time after `1 / 2`. -/
theorem exists_endProfile_eq_zero : ∃ ε > 0, ∀ t < 1 / 2 + ε, endProfile t = 0 := by
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1
    (Real.smoothTransition.continuous.continuousAt.eventually_lt_const
      (show Real.smoothTransition (1 / 2) < 2 / 3 by rw [smoothTransition_half]; norm_num))
  refine ⟨ε, hε, fun t ht => Knot.LinkCobordism.trackProfile_of_le ?_⟩
  have : Real.smoothTransition t < 2 / 3 := by
    rcases le_total t (1 / 2) with h' | h'
    · exact (Real.smoothTransition.monotone h').trans_lt (by rw [smoothTransition_half]; norm_num)
    · exact h (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  linarith

/-- The profile is `1` from some time less than `1` on. -/
theorem exists_endProfile_eq_one : ∃ ε > 0, ∀ t > 1 - ε, endProfile t = 1 := by
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1
    (Real.smoothTransition.continuous.continuousAt.eventually_const_lt
      (show 5 / 6 < Real.smoothTransition 1 by rw [Real.smoothTransition.one]; norm_num))
  refine ⟨ε, hε, fun t ht => Knot.LinkCobordism.trackProfile_of_ge ?_⟩
  have : 5 / 6 < Real.smoothTransition t := by
    rcases le_total 1 t with h' | h'
    · rw [Real.smoothTransition.one_of_one_le h']
      norm_num
    · exact h (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  linarith

/-- **Diffeomorphisms with a given profile.**  A smooth family of diffeomorphisms of the sphere that
starts at the identity gives norm preserving diffeomorphisms of four-space that act on the sphere
of radius `(1 + t) / 2`, `0 ≤ t`, by the stage `σ (smoothTransition t)`, for every smooth `σ`. -/
theorem exists_profileExtension {Ψ : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × S3 => Ψ p.1 p.2)
    (h0 : ∀ y, Ψ 0 y = y) {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) :
    ∃ Φ : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4,
      (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) Φ ∧
      (∀ x, ‖Φ x‖ = ‖x‖) ∧ ∀ (p : S3) (t : ℝ), 0 ≤ t →
        Φ (((1 + t) / 2) • (p : E4)) =
          ((1 + t) / 2) • (Ψ (σ (Real.smoothTransition t)) p : E4) := by
  have : Fact (finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  set v : S3 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hrun : ∀ {a : ℝ → ℝ}, ContDiff ℝ ∞ a →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × S3 => Ψ (a p.1) p.2 := fun ha =>
    hΨ.comp ((ha.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  have hrad : ∀ ψ : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3,
      (ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × S3 => ψ p.1 p.2) →
      (∀ y, ψ 0 y = y) → ∃ Φ : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4,
        (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) Φ ∧
        (∀ x, ‖Φ x‖ = ‖x‖) ∧ ∀ (p : S3) (r : ℝ), 0 < r →
          Φ (r • (p : E4)) = r • (ψ (Real.smoothTransition (4 * r - 1)) p : E4) := by
    intro ψ hψ hψ0
    obtain ⟨Φ, ho, h⟩ := exists_radialDiffeomorph v (ψ := ψ) hψ hψ0
    refine ⟨Φ, ho, fun x => ?_, fun p r hr => ?_⟩
    · have e : ∀ (s : ℝ) (y : S3), ‖(‖x‖ • (ψ s y : E4))‖ = ‖x‖ := fun s y => by
        rw [norm_smul, norm_norm, norm_eq_of_mem_sphere, mul_one]
      rw [h]
      exact e _ _
    · have hn : ‖r • (p : E4)‖ = r := by
        rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hr.le]
      have e : ∀ (s : ℝ) (y : S3), s = Real.smoothTransition (4 * r - 1) → y = p →
          ‖r • (p : E4)‖ • (ψ s y : E4) =
            r • (ψ (Real.smoothTransition (4 * r - 1)) p : E4) := fun s y hs hy => by
        rw [hs, hy, hn]
      rw [h]
      refine e _ _ ?_ (by apply Manifold.SphereCone.radial_smul v hr)
      refine congrArg Real.smoothTransition ?_
      rw [hn]
  obtain ⟨Φ₁, ho₁, hn₁, h₁⟩ := hrad (fun s => Ψ (s * σ 0))
    (hrun (contDiff_id.mul contDiff_const)) fun y => by simp only [zero_mul, h0]
  obtain ⟨Φ₂, ho₂, hn₂, h₂⟩ := hrad (fun s => (Ψ (σ 0)).symm.trans (Ψ (σ s)))
    ((hrun hσ).comp (contMDiff_fst.prodMk ((Ψ (σ 0)).symm.contMDiff.comp contMDiff_snd)))
    fun y => (Ψ (σ 0)).apply_symm_apply y
  let H : E4 ≃L[ℝ] E4 := ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℝ) two_ne_zero)
  have hH : ∀ x, H x = (2 : ℝ) • x := fun x => rfl
  have hH' : ∀ x, H.symm x = (2 : ℝ)⁻¹ • x := fun x => rfl
  have hpos : ∀ A : E4 ≃L[ℝ] E4, (∃ a : ℝ, 0 < a ∧ ∀ x, A x = a • x) →
      (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) A := by
    rintro A ⟨a, ha, hA⟩
    refine Manifold.Orientation.euclidean_preserves_of_det_pos A ?_
    rw [show (A.toLinearEquiv : E4 →ₗ[ℝ] E4) = a • LinearMap.id from LinearMap.ext hA,
      LinearMap.det_smul, LinearMap.det_id, mul_one]
    positivity
  have hd : ∀ f : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4, MDifferentiable (𝓡 4) (𝓡 4) f := fun f =>
    f.mdifferentiable (by simp)
  set D := H.toDiffeomorph.symm.trans (Φ₂.trans H.toDiffeomorph)
  have hD : ∀ x, D x = (2 : ℝ) • Φ₂ ((2 : ℝ)⁻¹ • x) := fun x => rfl
  refine ⟨Φ₁.trans D, ?_, fun x => ?_, fun p t ht => ?_⟩
  · exact ((hpos H ⟨2, two_pos, hH⟩).comp (ho₂.comp (hpos H.symm ⟨2⁻¹, by norm_num, hH'⟩)
      (hd Φ₂) (hd H.toDiffeomorph.symm)) (hd H.toDiffeomorph)
      (hd (H.toDiffeomorph.symm.trans Φ₂))).comp ho₁ (hd D) (hd Φ₁)
  · show ‖D (Φ₁ x)‖ = ‖x‖
    rw [hD, norm_smul, hn₂, norm_smul, hn₁, ← mul_assoc, ← norm_mul,
      mul_inv_cancel₀ two_ne_zero, norm_one, one_mul]
  · have ht' : (0 : ℝ) < (1 + t) / 2 := by linarith
    have hs : (0 : ℝ) < (2 : ℝ)⁻¹ * ((1 + t) / 2) := mul_pos (by norm_num) ht'
    have e₁ : Real.smoothTransition (4 * ((1 + t) / 2) - 1) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    have e₂ : Real.smoothTransition (4 * ((2 : ℝ)⁻¹ * ((1 + t) / 2)) - 1) =
        Real.smoothTransition t := by
      congr 1
      ring
    show D (Φ₁ _) = _
    rw [h₁ p _ ht', e₁, one_mul, hD, smul_smul, h₂ _ _ hs, e₂, smul_smul,
      mul_inv_cancel_left₀ two_ne_zero]
    exact congrArg (fun y : S3 => ((1 + t) / 2) • (Ψ (σ (Real.smoothTransition t)) y : E4))
      ((Ψ (σ 0)).symm_apply_apply p)

/-- **The ends of a diagram moved separately.** -/
theorem Diagram.exists_carried_ends {R : Type} [CommRing R] {N : ℕ} (A : Theory.{0} R N)
    {K K₁ L L₁ : SphereLink} {Φ : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4} {Ξ Ξ' : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hΦ : (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) Φ)
    (hn : ∀ x, ‖Φ x‖ = ‖x‖)
    (hΦr : ∀ p : S3, Φ ((1 / 2 : ℝ) • (p : E4)) = (1 / 2 : ℝ) • (Ξ p : E4))
    (hΦ1 : ∀ p : S3, Φ p = Ξ' p)
    (hΞ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Ξ)
    (hΞ' : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Ξ')
    (hK : K.IsMappedTo Ξ K₁) (hL : L.IsMappedTo Ξ' L₁) (E : Diagram (fun _ : Unit => K) L)
    (hb : ∀ p ∈ closedBall (0 : E4) 1, (E.ball ()).toFun p = (1 / 2 : ℝ) • p) :
    ∃ E₁ : Diagram (fun _ : Unit => K₁) L₁, E₁.ball = E.ball ∧
      E₁.surface.carrier = Φ '' E.surface.carrier ∧
      A.totalMap E₁ ∘ₗ (A.transportSum Ξ hΞ K K₁ hK).toLinearMap =
        (A.transportSum Ξ' hΞ' L L₁ hL).toLinearMap ∘ₗ A.totalMap E := by
  obtain ⟨E₁, hball, hcl, hc⟩ :=
    E.exists_carried_of_norm_eq (by norm_num) hn hΦr hΦ1 hΞ hK hL hb
  refine ⟨E₁, hball, hc.1.symm, DirectSum.linearMap_ext R fun d => LinearMap.ext fun v => ?_⟩
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, DirectSum.lof_eq_of,
    Theory.transportSum_of, Theory.totalMap_of]
  have key := A.evaluate_natural' E E₁ Φ (Equiv.refl Unit) (fun _ => Ξ) Ξ' hc hΦ hcl hΦ1 hΞ' hL
    (fun _ => d) (fun _ => d) (fun _ => v) (fun _ => A.transport Ξ hΞ K K₁ hK d v) fun _ => rfl
  rwa [koszulSign_of_subsingleton, Units.val_one, one_smul] at key

open FurtherProofs.LasagnaAlgebra (mirrorCobordism isotopicB_mirrorCobordism heightMirror
  heightMirror_apply heightMirror_heightMirror)

variable {K L : SphereLink} {m m' : ℕ} {X : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
  {Y : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m'} {S S' : Knot.LinkCobordism X Y}
  {E : Diagram (fun _ : Unit => K) L}

/-- A mirrored shell of a cobordism is an unmirrored one of the mirror image. -/
theorem isShellOf_iff_isShellOver :
    E.IsShellOf S ↔ E.IsShellOver (mirrorCobordism S) := by
  refine and_congr_right fun _ => ?_
  have h : shellPoint '' S.surface = radialPoint '' (mirrorCobordism S).surface := by
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      refine ⟨heightMirror q, ⟨?_, hq.2⟩, rfl⟩
      show heightMirror (heightMirror q) ∈ S.carrier
      rw [heightMirror_heightMirror]
      exact hq.1
    · rintro ⟨q, hq, rfl⟩
      refine ⟨heightMirror q, ⟨hq.1, hq.2⟩, ?_⟩
      conv_rhs => rw [← heightMirror_heightMirror q]
      rfl
  rw [h]

/-- **Shells over isotopic cobordisms**, mirrored. -/
theorem Theory.exists_isShellOf_of_isotopicB {R : Type} [CommRing R] {N : ℕ} (A : Theory.{0} R N)
    (hE : E.IsShellOf S) (h : S.IsotopicB S') :
    ∃ E' : Diagram (fun _ : Unit => K) L, E'.IsShellOf S' ∧ A.totalMap E' = A.totalMap E := by
  obtain ⟨E', hE', e⟩ := A.exists_isShellOver_of_isotopicB (isShellOf_iff_isShellOver.1 hE)
    (isotopicB_mirrorCobordism h)
  exact ⟨E', isShellOf_iff_isShellOver.2 hE', e⟩

/-- A motion of space and the family of diffeomorphisms of the sphere that it gives after the
mirror. -/
structure IsMirroredMotion (Ψ : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3) (θ : Knot.AmbientMotion) : Prop where
  /-- The family is smooth. -/
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × S3 => Ψ p.1 p.2
  /-- It starts at the identity. -/
  map_zero : ∀ y, Ψ 0 y = y
  /-- In space it is the mirrored motion. -/
  apply_stereoInv : ∀ s x, Ψ s (Knot.stereoInv (Knot.mirrorMap x)) =
    Knot.stereoInv (Knot.mirrorMap (θ.toFun s x))

variable {Ψ : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} {θ : Knot.AmbientMotion}

/-- The stages keep the orientation. -/
theorem IsMirroredMotion.preserves (h : IsMirroredMotion Ψ θ) :
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (Ψ 1) :=
  preserves_of_isotopicRefl (.of_family (Ψ := Ψ) h.contMDiff h.map_zero fun _ => rfl)

/-- The extension over the shell. -/
theorem IsMirroredMotion.exists_extension (h : IsMirroredMotion Ψ θ) {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ ∞ σ) :
    ∃ Φ : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4,
      (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) Φ ∧
      (∀ x, ‖Φ x‖ = ‖x‖) ∧
      (∀ p : S3, Φ ((1 / 2 : ℝ) • (p : E4)) = (1 / 2 : ℝ) • (Ψ (σ 0) p : E4)) ∧
      (∀ p : S3, Φ p = Ψ (σ 1) p) ∧ ∀ x t, 0 ≤ t →
        Φ (shellPoint (x, t)) = shellPoint (θ.toFun (σ (Real.smoothTransition t)) x, t) := by
  obtain ⟨Φ, ho, hn, hΦ⟩ := exists_profileExtension h.contMDiff h.map_zero hσ
  refine ⟨Φ, ho, hn, fun p => ?_, fun p => ?_, fun x t ht => ?_⟩
  · simpa using hΦ p 0 le_rfl
  · simpa using hΦ p 1 zero_le_one
  · rw [shellPoint, hΦ _ t ht, h.apply_stereoInv]
    rfl

section Moves

variable {R : Type} [CommRing R] {N : ℕ} (A : Theory.{0} R N) {K L L₁ : SphereLink} {m m' m'' : ℕ}
  {X : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
  {Y : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m'}
  {Y' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m''} {T : Knot.LinkCobordism Y Y'}

/-- The identity maps a link to itself. -/
private theorem isMappedTo_refl (K : SphereLink) :
    K.IsMappedTo (Diffeomorph.refl (𝓡 3) S3 ∞) K := by
  simp [OrientedFramedLink.IsMappedTo, Diffeomorph.coe_refl, tangentMap_id]

/-- The transport along the identity is the identity. -/
private theorem transportSum_refl (K : SphereLink) (v : ⨁ d, A.space K d) :
    A.transportSum (Diffeomorph.refl (𝓡 3) S3 ∞) (Manifold.Orientation.preserves_diffeomorph_refl _)
      K K (isMappedTo_refl K) v = v := by
  induction v using DirectSum.induction_on with
  | zero => rw [map_zero]
  | of d v => rw [Theory.transportSum_of, A.transport_refl']
  | add v w hv hw => rw [map_add, hv, hw]

/-- The image of a shell under a map that moves its levels by the stages of a motion. -/
private theorem image_shell {Φ : E4 → E4} {g : ℝ → ℝ}
    (hΦ : ∀ x t, 0 ≤ t → Φ (shellPoint (x, t)) = shellPoint (θ.toFun (g t) x, t))
    {n₀ n₁ n₂ n₃ : ℕ} {A₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₀}
    {A₁ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁}
    {A₂ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₂}
    {A₃ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₃} {C : Knot.LinkCobordism A₀ A₁}
    {C' : Knot.LinkCobordism A₂ A₃}
    (h : ∀ x t, (θ.toFun (g t) x, t) ∈ C'.carrier ↔ (x, t) ∈ C.carrier) :
    Φ '' (shellPoint '' C.surface) = shellPoint '' C'.surface := by
  ext y
  constructor
  · rintro ⟨_, ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨(h x t).2 hx, ht⟩, (hΦ x t ht.1).symm⟩
  · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    have e := θ.right_inv (g t) x
    exact ⟨_, ⟨(θ.invFun (g t) x, t), ⟨(h _ t).1 (e.symm ▸ hx), ht⟩, rfl⟩,
      (hΦ _ t ht.1).trans (by rw [e])⟩

/-- **The upper end of a shell moved.** -/
theorem Diagram.IsShellOf.exists_stack_track (h : IsMirroredMotion Ψ θ)
    (hT : ∀ x t, (x, t) ∈ T.carrier ↔ x ∈ (θ.moveLink Y (endProfile ((1 + t) / 2))).carrier)
    (hL : L.IsMappedTo (Ψ 1) L₁) {S : Knot.LinkCobordism X Y} {E : Diagram (fun _ : Unit => K) L}
    (hE : E.IsShellOf S) :
    ∃ E₁ : Diagram (fun _ : Unit => K) L₁, E₁.IsShellOf (S.stack T) ∧
      ∀ v, A.totalMap E₁ v = A.transportSum (Ψ 1) h.preserves L L₁ hL (A.totalMap E v) := by
  obtain ⟨E', hE', e⟩ :=
    A.exists_isShellOf_of_isotopicB hE (Knot.LinkCobordism.isotopic_stack_cylinder S)
  have hσ : ContDiff ℝ ∞ fun s : ℝ => Knot.LinkCobordism.trackProfile (2 * s - 1) :=
    Knot.LinkCobordism.contDiff_trackProfile.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)
  obtain ⟨Φ, ho, hn, h₀, h₁, hΦ⟩ := h.exists_extension hσ
  have e0 : Knot.LinkCobordism.trackProfile (2 * 0 - 1) = 0 :=
    Knot.LinkCobordism.trackProfile_of_le (by norm_num)
  have e1 : Knot.LinkCobordism.trackProfile (2 * 1 - 1) = 1 :=
    Knot.LinkCobordism.trackProfile_of_ge (by norm_num)
  simp only [e0, e1, h.map_zero] at h₀ h₁
  obtain ⟨E₁, hb, hc, hm⟩ := Diagram.exists_carried_ends A (Ξ := Diffeomorph.refl (𝓡 3) S3 ∞) ho hn
    h₀ h₁ (Manifold.Orientation.preserves_diffeomorph_refl _) h.preserves (isMappedTo_refl K) hL E'
    hE'.1
  refine ⟨E₁, ⟨hb.symm ▸ hE'.1, ?_⟩, fun v => ?_⟩
  · rw [hc, hE'.2]
    refine image_shell (g := endProfile) hΦ fun x t => ?_
    refine or_congr (and_congr_right fun ht => ?_) (and_congr_right fun ht => ?_)
    · obtain ⟨ε, hε, h0⟩ := exists_endProfile_eq_zero
      dsimp only at ht ⊢
      rw [h0 t (by linarith), θ.map_zero]
    · refine (hT _ _).trans ?_
      rw [θ.mem_carrier_moveLink]
      dsimp only
      rw [show (1 + (2 * t - 1)) / 2 = t by ring, θ.left_inv]
      rfl
  · have := LinearMap.congr_fun hm v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, transportSum_refl, e] at this
    exact this

/-- **The lower end of a shell moved.** -/
theorem Diagram.IsShellOf.exists_track_stack (h : IsMirroredMotion Ψ θ)
    (hT : ∀ x t, (x, t) ∈ T.carrier ↔ x ∈ (θ.moveLink Y (endProfile ((1 + t) / 2))).carrier)
    (hL : L.IsMappedTo (Ψ 1) L₁) {S : Knot.LinkCobordism Y X} {E : Diagram (fun _ : Unit => L) K}
    (hE : E.IsShellOf S) :
    ∃ E₁ : Diagram (fun _ : Unit => L₁) K, E₁.IsShellOf (T.reverse.stack S) ∧
      ∀ v, A.totalMap E₁ (A.transportSum (Ψ 1) h.preserves L L₁ hL v) = A.totalMap E v := by
  obtain ⟨E', hE', e⟩ :=
    A.exists_isShellOf_of_isotopicB hE (Knot.LinkCobordism.isotopic_cylinder_stack S)
  have hσ : ContDiff ℝ ∞ fun s : ℝ => Knot.LinkCobordism.trackProfile (1 - 2 * s) :=
    Knot.LinkCobordism.contDiff_trackProfile.comp
      (contDiff_const.sub (contDiff_const.mul contDiff_id))
  obtain ⟨Φ, ho, hn, h₀, h₁, hΦ⟩ := h.exists_extension hσ
  have e0 : Knot.LinkCobordism.trackProfile (1 - 2 * 0) = 1 :=
    Knot.LinkCobordism.trackProfile_of_ge (by norm_num)
  have e1 : Knot.LinkCobordism.trackProfile (1 - 2 * 1) = 0 :=
    Knot.LinkCobordism.trackProfile_of_le (by norm_num)
  simp only [e0, e1, h.map_zero] at h₀ h₁
  obtain ⟨E₁, hb, hc, hm⟩ := Diagram.exists_carried_ends A (Ξ' := Diffeomorph.refl (𝓡 3) S3 ∞) ho hn
    h₀ h₁ h.preserves (Manifold.Orientation.preserves_diffeomorph_refl _) hL (isMappedTo_refl K) E'
    hE'.1
  refine ⟨E₁, ⟨hb.symm ▸ hE'.1, ?_⟩, fun v => ?_⟩
  · rw [hc, hE'.2]
    refine image_shell (θ := θ) (g := fun t => endProfile (1 - t)) (fun x t ht => ?_) fun x t => ?_
    · rw [hΦ x t ht, endProfile, smoothTransition_one_sub]
      congr 4
      ring
    refine or_congr (and_congr_right fun ht => ?_) (and_congr_right fun ht => ?_)
    · refine (hT _ _).trans ?_
      rw [θ.mem_carrier_moveLink]
      dsimp only
      rw [show (1 + (1 - 2 * t)) / 2 = 1 - t by ring, θ.left_inv]
      rfl
    · obtain ⟨ε, hε, h0⟩ := exists_endProfile_eq_zero
      dsimp only at ht ⊢
      rw [h0 (1 - t) (by linarith), θ.map_zero]
  · have := LinearMap.congr_fun hm v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, transportSum_refl, e] at this
    exact this

end Moves

end Lasagna

end
