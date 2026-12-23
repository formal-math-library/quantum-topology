/-
Two presentations glued onto one manifold are related by the moves.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.TwoGluings.Displacement
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.TwoGluings.PairRemoval
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.TwoGluings.PushOff
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.TwoGluings.ReadBack
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DualPresentation

/-!
# Two gluings

Framed tangles whose closed components are glued onto one manifold by exterior maps that agree
along the tangles are related by the moves.

Route: the cores of the first surgery are moved off the second link and give, with it, the dual
presentation of the sphere. The main lemma for the first tangle, its components pushed off, beside
that link gives the second tangle with the cores and their meridians, which the slam-dunk removes.
Departure: the moves are relative to the ends, so every isotopy is supported in the box.

## Main results

* `FiniteTypeFoundations.RelativeKirby.eqvGen_of_gluings`
-/

open Set Filter Topology Function
open Canon (SphereThree SpatialFramedLink toSphereThree unitPoint squeeze ManifoldOrientation)
open Canon.Link (tubeVector)
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.RelativeKirby

/-- Three-space. -/
private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {a k k' : ℕ}

/-- Curves agreeing on the unit interval have the same velocity there. -/
theorem deriv_eq_of_eqOn_Icc {f g : ℝ → ℝ × ℝ × ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, f t = g t) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    deriv f t = deriv g t := by
  have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) t := (uniqueDiffOn_Icc one_pos) t ht
  exact hu.eq_deriv _ ((hf.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt)
    (((hg.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt).congr_of_mem h ht)

/-- The frame of a tube along the core is a positive multiple of that of the thinned tube. -/
theorem exists_tubeVector_squeeze {L : Canon.Link} {τ : Fin L.numComponents → ℝ × ℂ → E}
    (h : L.IsOpenTubeFamily τ) {η : ℝ} (hη : 0 < η) (i : Fin L.numComponents) :
    ∃ c : ℝ, 0 < c ∧ ∀ t,
      tubeVector (fun i p => τ i (p.1, squeeze η p.2)) i t = c • tubeVector τ i t := by
  obtain ⟨c, hc, h0⟩ := exists_radial_squeeze (h.smooth i) hη 0
  exact ⟨c, hc, fun t => by simpa [squeezeRadius, unitPoint, tubeVector] using h0 t 0⟩

/-- **Two tangles glued onto one manifold by exterior maps that agree along them are related by
the moves.** -/
theorem eqvGen_of_gluings {M : Canon.ClosedOrientedManifold 3} {S : FramedTangleB a k}
    {S' : FramedTangleB a k'} {L L₂ : SpatialFramedLink} {ψ ψ₂ : SphereThree → M.carrier}
    {θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hw : S'.width = S.width) (hh : S'.height = S.height)
    (hC : IsCirclesOf S L) (hC₂ : IsCirclesOf S' L₂) (g : L.IsGluedBy M.orientation ψ)
    (g₂ : L₂.IsGluedBy M.orientation ψ₂) (h : AgreeAlong S S' L L₂ ψ ψ₂ θ) :
    Relation.EqvGen TangleMove ⟨k, S⟩ ⟨k', S'⟩ := by
  obtain ⟨eC, hC⟩ := hC
  obtain ⟨eC₂, hC₂⟩ := hC₂
  obtain ⟨τ₀, σ₀, hτ₀, gL⟩ := g
  obtain ⟨τ₂, σ₂, hτ₂, gL₂⟩ := g₂
  obtain ⟨hX, harcs⟩ := h
  have hbox : ∀ p : ℝ × ℝ × ℝ, p ∉ TangleB.openBox S.width S.height →
      boxSphere p ∈ boxExterior S.width S.height :=
    fun p hp ⟨q, hq, e⟩ => hp ((boxSphere_spec q).1 e ▸ hq)
  have hoffL : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, boxSphere (S.arc i t) ∉ L.toLink.sphereImage := by
    intro i t ht hm
    obtain ⟨l, u, e⟩ := mem_iUnion.1 (toSphereThree_mem_sphereImage.1 hm)
    exact S.arc_ne_circle i (eC l) t ht u (spaceEquiv.injective (e.symm.trans (hC l u).1))
  have hoffL₂ : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, boxSphere (S'.arc i t) ∉ L₂.toLink.sphereImage := by
    intro i t ht hm
    obtain ⟨l, u, e⟩ := mem_iUnion.1 (toSphereThree_mem_sphereImage.1 hm)
    exact S'.arc_ne_circle i (eC₂ l) t ht u (spaceEquiv.injective (e.symm.trans (hC₂ l u).1))
  -- move the cores of the first surgery off the second link
  obtain ⟨f, hf, hd, hext, harc⟩ :
      ∃ f : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M.carrier,
        Canon.IsOrientationPreserving M.orientation M.orientation f ∧
        (∀ j t, ∃ x ∉ L₂.toLink.image, ψ₂ (toSphereThree x) = f (σ₀ j (t, 0))) ∧
        (∀ᶠ q in 𝓝ˢ (boxExterior S.width S.height), q ∉ L.toLink.sphereImage ∧
          q ∉ L₂.toLink.sphereImage ∧ ψ₂ q = (f ∘ ψ) q) ∧
        ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ p in 𝓝 (S.arc i t), ContDiffAt ℝ ∞ θ p ∧
          boxSphere p ∉ L.toLink.sphereImage ∧ boxSphere (θ p) ∉ L₂.toLink.sphereImage ∧
          ψ₂ (boxSphere (θ p)) = (f ∘ ψ) (boxSphere p) := by
    obtain ⟨V, hV, hVsub, hV'⟩ := eventually_nhdsSet_iff_exists.1 hX
    obtain ⟨K₁, hK₁, hK₁sub, hK₁V⟩ :=
      exists_compact_between (isCompact_boxExterior S.width S.height).1 hV hVsub
    obtain ⟨K₂, hK₂, hK₂sub, hK₂L⟩ := exists_compact_between
      (isCompact_iUnion fun i => isCompact_Icc.image (S.arc_contDiff i).continuous)
      (L.toLink.isClosed_sphereImage.isOpen_compl.preimage (boxSphere_spec 0).2.2.1)
      (iUnion_subset fun i => image_subset_iff.2 fun t ht => hoffL i t ht)
    have hsub : K₁ ∪ boxSphere '' K₂ ⊆ L.toLink.sphereImageᶜ :=
      union_subset (fun q hq => (hV' q (hK₁V hq)).1) (image_subset_iff.2 hK₂L)
    obtain ⟨f, hf, hfix, hd⟩ := exists_displaced gL gL₂
      ((hK₁.union (hK₂.image (boxSphere_spec 0).2.2.1)).image_of_continuousOn fun q hq =>
        (gL.exterior_localDiffeomorph q (hsub hq)).contMDiffAt.continuousAt.continuousWithinAt)
      (image_mono hsub)
    refine ⟨f, hf, hd, ?_, fun i t ht => ?_⟩
    · filter_upwards [hX, mem_nhdsSet_iff_forall.2 fun q hq =>
        isOpen_interior.mem_nhds (hK₁sub hq)] with q hq hqK
      exact ⟨hq.1, hq.2.1,
        hq.2.2.trans (hfix _ (mem_image_of_mem ψ (.inl (interior_subset hqK)))).symm⟩
    · obtain ⟨hev, hθ, -⟩ := harcs i t ht
      have hc : Continuous boxSphere := (boxSphere_spec 0).2.2.1
      have hS' : ∀ᶠ p in 𝓝 (S.arc i t), boxSphere (θ p) ∉ L₂.toLink.sphereImage :=
        (hc.continuousAt.comp hev.self_of_nhds.1.continuousAt).eventually_mem
          (L₂.toLink.isClosed_sphereImage.isOpen_compl.mem_nhds
            (by show boxSphere (θ _) ∉ _; rw [hθ]; exact hoffL₂ i t ht))
      filter_upwards [hev, hS', isOpen_interior.mem_nhds
        (hK₂sub (mem_iUnion.2 ⟨i, t, ht, rfl⟩))] with p hp hp' hpK
      exact ⟨hp.1, hK₂L (interior_subset hpK), hp',
        hp.2.trans (hfix _ (mem_image_of_mem ψ (.inr (mem_image_of_mem _
          (interior_subset hpK))))).symm⟩
  have gL' := gL.comp_diffeomorph f hf
  obtain ⟨T, e, τT, χ, σT, δ, δ₂, hδ, hδ₂, hτT, hfT, gT, hl, -, hr, -, hσ, hq, -, -⟩ :=
    Canon.SpatialFramedLink.exists_dualPresentation hτ₀ gL' hτ₂ gL₂ hd
  have hcoreT : ∀ i t, T.curve (e (.inl i)) t = L₂.curve i t := fun i t => by
    show T.toLink.curve _ t = L₂.toLink.curve i t
    rw [← hτT.1.core, hl, Canon.squeeze_zero, hτ₂.1.core]
  -- what comes from space off the first link is off the new one
  have hoffT : ∀ q q', q ∉ L₂.toLink.sphereImage → q' ∉ L.toLink.sphereImage →
      ψ₂ q = (f ∘ ψ) q' → q ∉ T.toLink.sphereImage ∧ χ q = q' := by
    intro q q' hqL₂ hq' hψ
    have hqT : q ∉ T.toLink.sphereImage := by
      rintro ⟨x, hx, rfl⟩
      obtain ⟨b, t, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨i | j, rfl⟩ := e.surjective b
      · exact hqL₂ (mem_image_of_mem _ (mem_iUnion.2 ⟨i, t, (hcoreT i t).symm⟩))
      · refine gL'.core_notMem j t ⟨q', hq', ?_⟩
        rw [← hψ, ← hτT.1.core, hr, Canon.squeeze_zero]
    obtain ⟨-, hχL, hψχ⟩ := hq q hqT
    exact ⟨hqT, gL'.exterior_injective hχL hq' (hψχ.trans hψ)⟩
  have hextT : ∀ᶠ q in 𝓝ˢ (boxExterior S.width S.height),
      q ∉ T.toLink.sphereImage ∧ χ q = q := by
    filter_upwards [hext] with q hq' using hoffT q q hq'.2.1 hq'.1 hq'.2.2
  have harcT : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ p in 𝓝 (S.arc i t), ContDiffAt ℝ ∞ θ p ∧
      boxSphere (θ p) ∉ T.toLink.sphereImage ∧ χ (boxSphere (θ p)) = boxSphere p := fun i t ht => by
    filter_upwards [harc i t ht] with p hp using ⟨hp.1, hoffT _ _ hp.2.2.1 hp.2.1 hp.2.2.2⟩
  have hTbox : ∀ x ∈ T.toLink.image, spaceEquiv.symm x ∈ TangleB.openBox S.width S.height :=
    fun x hx => by
      by_contra hb
      refine (hextT.self_of_nhdsSet _ (hbox _ hb)).1 ⟨x, hx, ?_⟩
      simp [boxSphere]
  -- thin tubes of the new link in the box off the arcs of the second tangle
  set O : Set E := spaceEquiv '' TangleB.openBox S.width S.height ∩
    (spaceEquiv '' ⋃ i, S'.arc i '' Icc (0 : ℝ) 1)ᶜ
  obtain ⟨η, hη, hηO⟩ : ∃ η : ℝ, 0 < η ∧
      ∀ b (p : ℝ × ℂ), τT b (p.1, squeeze η p.2) ∈ O := by
    refine hτT.1.isTubeSystem.exists_shrink_subset ?_ fun x hx => ?_
    · refine (spaceEquiv.toHomeomorph.isOpenMap _ ?_).inter
        ((isCompact_iUnion fun i => isCompact_Icc.image (S'.arc_contDiff i).continuous).image
          spaceEquiv.continuous).isClosed.isOpen_compl
      rw [← TangleB.interior_closedBox]
      exact isOpen_interior
    · obtain ⟨b, t, rfl⟩ := mem_iUnion.1 hx
      have hm : τT b (t, 0) ∈ T.toLink.image :=
        mem_iUnion.2 ⟨b, t, (hτT.1.core b t).symm⟩
      refine ⟨⟨_, hTbox _ hm, spaceEquiv.apply_symm_apply _⟩, ?_⟩
      rintro ⟨p, hp, e'⟩
      obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.1 hp
      have h1 := (harcT i u hu).self_of_nhds.2.1
      rw [(harcs i u hu).2.1] at h1
      refine h1 ⟨τT b (t, 0), hm, ?_⟩
      show toSphereThree _ = toSphereThree (spaceEquiv _)
      rw [e']
  have hball : ∀ b t w, ‖w‖ < η → τT b (t, w) ∈ O := fun b t w hw => by
    obtain ⟨z, rfl⟩ : ∃ z, squeeze η z = w :=
      ⟨_, (OpenPartialHomeomorph.univBall (0 : ℂ) η).right_inv
        (by rwa [OpenPartialHomeomorph.univBall_target _ hη, mem_ball_zero_iff])⟩
    exact hηO b (t, z)
  set ρ : Fin L.numComponents → ℝ × ℂ → E := fun l p => τ₀ l (p.1, squeeze δ p.2)
  have hρ : L.toLink.HasTubeFramings ρ L.framingNumber := hτ₀.shrink fun _ => hδ
  have hpush : ∀ l t (r : ℝ), 0 < r →
      χ (toSphereThree (τT (e (.inr l)) (0, (r : ℂ) * unitPoint t))) =
        toSphereThree (ρ l (t, (r : ℂ))) := fun l t r hr0 => by
    rw [← gT.gluing (e (.inr l)) t 0 r hr0, hσ]
    simp [ρ, unitPoint]
  set c := squeezeRadius η 1
  have hc : 0 < c := by
    show 0 < η * (√(1 + (1 : ℝ) ^ 2))⁻¹ * 1
    positivity
  have hcη : c < η := by
    have h1 := Canon.norm_squeeze_lt hη ((1 : ℝ) : ℂ)
    have h2 : squeeze η ((1 : ℝ) : ℂ) = (c : ℂ) := by
      simpa [unitPoint] using squeeze_ofReal_mul hη 1 0
    rwa [h2, Complex.norm_real, Real.norm_of_nonneg hc.le] at h1
  obtain ⟨P, hPw, hPh, hPa, hPf, hPc, hSP⟩ := exists_pushed hC hρ hc.le fun l t r hr0 => by
    rcases hr0.1.eq_or_lt with rfl | hpos
    · have e0 : spaceEquiv.symm (ρ l (t, ((0 : ℝ) : ℂ))) = S.circle (eC l) t := by
        rw [Complex.ofReal_zero, hρ.1.core, (hC l t).1, spaceEquiv.symm_apply_apply]
      rw [e0]
      exact ⟨S.circle_mem_openBox _ t, fun i u hu => S.arc_ne_circle i _ u hu t⟩
    set y := spaceEquiv.symm (ρ l (t, (r : ℂ))) with hy
    set x := τT (e (.inr l)) (0, (r : ℂ) * unitPoint t)
    have hxO : x ∈ O := hball _ _ _ (by
      rw [norm_mul, Complex.norm_real, Canon.norm_unitPoint, mul_one, Real.norm_of_nonneg hpos.le]
      exact hr0.2.trans_lt hcη)
    have hz : (r : ℂ) * unitPoint t ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hpos.ne')
      (Circle.coe_ne_zero _)
    have hxT : toSphereThree x ∈ T.toLink.sphereImageᶜ := fun hm =>
      hτT.1.apply_notMem_image _ hz (toSphereThree_mem_sphereImage.1 hm)
    have hχx : χ (toSphereThree x) = boxSphere y := by
      rw [hpush l t r hpos, boxSphere, hy, ContinuousLinearEquiv.apply_symm_apply]
    refine ⟨?_, fun i u hu hyS => ?_⟩
    · by_contra hb
      obtain ⟨h1, h2⟩ := hextT.self_of_nhdsSet _ (hbox _ hb)
      obtain ⟨p, hp, hpx⟩ := hxO.1
      have h3 := gT.exterior_injective hxT h1 (hχx.trans h2.symm)
      exact hb ((boxSphere_spec p).1 ((congrArg toSphereThree hpx).trans h3) ▸ hp)
    · obtain ⟨-, h1, h2⟩ := (harcT i u hu).self_of_nhds
      rw [(harcs i u hu).2.1] at h1 h2
      have h3 := gT.exterior_injective hxT h1
        (hχx.trans ((congrArg boxSphere hyS).symm.trans h2.symm))
      exact hxO.2 ⟨_, mem_iUnion.2 ⟨i, u, hu, rfl⟩, (Canon.toSphereThree_injective h3).symm⟩
  refine hSP.trans _ _ _ ?_
  -- read back through the exterior map of the new link
  set u := readBack χ T.toLink.sphereImage
  have hi := gT.exterior_injective
  have hu_eq : ∀ p x, toSphereThree x ∉ T.toLink.sphereImage →
      χ (toSphereThree x) = boxSphere p → u p = x := fun p x => readBack_eq hi
  have hPu : ∀ l t, u (P.circle (eC l) t) = τT (e (.inr l)) (0, (c : ℂ) * unitPoint t) ∧
      toSphereThree (τT (e (.inr l)) (0, (c : ℂ) * unitPoint t)) ∉ T.toLink.sphereImage ∧
      χ (toSphereThree (τT (e (.inr l)) (0, (c : ℂ) * unitPoint t))) =
        boxSphere (P.circle (eC l) t) := fun l t => by
    have h1 : toSphereThree (τT (e (.inr l)) (0, (c : ℂ) * unitPoint t)) ∉ T.toLink.sphereImage :=
      fun hm => hτT.1.apply_notMem_image _ (mul_ne_zero (Complex.ofReal_ne_zero.2 hc.ne')
        (Circle.coe_ne_zero _)) (toSphereThree_mem_sphereImage.1 hm)
    have h2 : χ (toSphereThree (τT (e (.inr l)) (0, (c : ℂ) * unitPoint t))) =
        boxSphere (P.circle (eC l) t) := by
      rw [hpush l t c hc, boxSphere, (hPc l t).1]
    exact ⟨hu_eq _ _ h1 h2, h1, h2⟩
  have hu : ∀ᶠ p in 𝓝ˢ P.carrier, ContDiffAt ℝ ∞ u p ∧ u p ∉ T.toLink.image ∧
      χ (toSphereThree (u p)) = boxSphere p := by
    have key : ∀ p x, toSphereThree x ∉ T.toLink.sphereImage →
        χ (toSphereThree x) = boxSphere p → ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ u q ∧
          u q ∉ T.toLink.image ∧ χ (toSphereThree (u q)) = boxSphere q := fun p x hx hχ => by
      filter_upwards [eventually_readBack T.toLink.isClosed_sphereImage
        gT.exterior_localDiffeomorph hi hx hχ] with q hq'
      exact ⟨hq'.1, fun hm => hq'.2.1 (toSphereThree_mem_sphereImage.2 hm), hq'.2.2⟩
    refine eventually_nhdsSet_iff_forall.2 fun p hp => ?_
    rcases hp with hp | hp
    · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
      obtain ⟨-, h1, h2⟩ := (harcT i t ht).self_of_nhds
      rw [hPa]
      exact key _ (spaceEquiv (θ (S.arc i t))) h1 h2
    · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
      obtain ⟨l, rfl⟩ := eC.surjective j
      exact key _ _ (hPu l t).2.1 (hPu l t).2.2
  obtain ⟨N, ⟨hNw, hNh, hNa, hNc, hNl⟩, hNP⟩ := exists_normalForm_eqvGen ⟨τT, σT, hτT, gT⟩
    (P := P) (by rw [hPw, hPh]; exact hextT) hu
  refine (Relation.EqvGen.symm _ _ hNP).trans _ _ _ ?_
  simp only [readBox_refl] at hNa hNc hNl
  have hθ : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, N.arc i t = S'.arc i t ∧
      IsPositiveMultiple (deriv (S'.arc i) t) (S'.arcFrame i t) (N.arcFrame i t) := by
    intro i t ht
    have hev : spaceEquiv.symm ∘ u =ᶠ[𝓝 (S.arc i t)] θ := by
      filter_upwards [harcT i t ht] with p hp
      show spaceEquiv.symm (u p) = θ p
      rw [hu_eq p (spaceEquiv (θ p)) hp.2.1 hp.2.2, spaceEquiv.symm_apply_apply]
    obtain ⟨h1, h2⟩ := hNa i t ht
    rw [hPa] at h1 h2
    rw [hPf, hev.fderiv_eq] at h2
    refine ⟨h1.trans (hev.self_of_nhds.trans (harcs i t ht).2.1), ?_⟩
    rw [h2]
    obtain ⟨c', d', hc', e'⟩ := (harcs i t ht).2.2
    exact ⟨c', d', hc', e'⟩
  -- the closed components of the normal form
  set τD : Fin T.numComponents → ℝ × ℂ → E := fun b p => τT b (p.1, squeeze η p.2)
  have hτD : T.toLink.IsOpenTubeFamily τD := hτT.1.shrink fun _ => hη
  obtain ⟨k₁, hk₁, hrad⟩ : ∃ k₁ : Fin L.numComponents → ℝ, (∀ l, 0 < k₁ l) ∧
      ∀ l t, fderiv ℝ (τD (e (.inr l))) (0, unitPoint t) (0, unitPoint t) =
        k₁ l • fderiv ℝ (τT (e (.inr l))) (0, (c : ℂ) * unitPoint t) (0, unitPoint t) := by
    choose k₁ hk₁ hrad using fun l =>
      exists_radial_squeeze (hτT.1.smooth (e (.inr l))) hη 1
    exact ⟨k₁, hk₁, fun l t => by simpa using hrad l 0 t⟩
  have hmer : ∀ l t, spaceEquiv (N.circle (Fin.castAdd _ (eC l)) t) =
        τD (e (.inr l)) (0, unitPoint t) ∧
      spaceEquiv (N.circleFrame (Fin.castAdd _ (eC l)) t) =
        fderiv ℝ (τT (e (.inr l))) (0, (c : ℂ) * unitPoint t) (0, unitPoint t) := by
    intro l t
    refine ⟨?_, ?_⟩
    · rw [(hNc _ t).1, ContinuousLinearEquiv.apply_symm_apply, (hPu l t).1]
      show _ = τT _ (0, squeeze η (unitPoint t))
      rw [← squeeze_ofReal_mul hη, Complex.ofReal_one, one_mul]
    -- both sides are velocities of one curve
    have hp : P.circle (eC l) t ∈ P.carrier := .inr (mem_iUnion.2 ⟨_, t, rfl⟩)
    have hud := (hu.self_of_nhdsSet _ hp).1
    rw [(hNc _ t).2, ContinuousLinearEquiv.comp_fderiv]
    show spaceEquiv (spaceEquiv.symm (fderiv ℝ u (P.circle (eC l) t) _)) = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
    have h1 := hasDerivAt_radial (f := τT (e (.inr l))) (z := unitPoint t) (s := 0)
      ((hτT.1.smooth _).differentiable (by simp) _) (hasDerivAt_id' c)
    have h2 := hasDerivAt_radial (f := ρ l) (z := (1 : ℂ)) (s := t)
      ((hρ.1.smooth l).differentiable (by simp) _) (hasDerivAt_id' c)
    have hval : P.circle (eC l) t = spaceEquiv.symm (ρ l (t, (c : ℂ) * 1)) := by
      rw [mul_one, ← (hPc l t).1, ContinuousLinearEquiv.symm_apply_apply]
    have h3 := (hud.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq c
      (spaceEquiv.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt c h2) hval
    have hev : (fun y : ℝ => τT (e (.inr l)) (0, (y : ℂ) * unitPoint t)) =ᶠ[𝓝 c]
        u ∘ (⇑spaceEquiv.symm.toContinuousLinearMap ∘ fun y => ρ l (t, (y : ℂ) * 1)) := by
      filter_upwards [eventually_gt_nhds hc] with y hy
      refine (hu_eq _ _ (fun hm => hτT.1.apply_notMem_image _ (mul_ne_zero
        (Complex.ofReal_ne_zero.2 hy.ne') (Circle.coe_ne_zero _))
          (toSphereThree_mem_sphereImage.1 hm)) ?_).symm
      refine (hpush l t y hy).trans ?_
      simp [boxSphere]
    have e1 := (h3.congr_of_eventuallyEq hev).unique h1
    simp only [one_smul, ContinuousLinearEquiv.coe_coe, mul_one] at e1
    rw [show P.circleFrame (eC l) t = spaceEquiv.symm (fderiv ℝ (ρ l) (t, (c : ℂ)) (0, 1)) by
      rw [← (hPc l t).2, ContinuousLinearEquiv.symm_apply_apply]]
    exact e1
  have hlink : ∀ b t, spaceEquiv (N.circle (Fin.natAdd k b) t) = T.curve b t ∧
      spaceEquiv (N.circleFrame (Fin.natAdd k b) t) = tubeVector τT b t := fun b t => by
    rw [(hNl b t).1, (hNl b t).2, ContinuousLinearEquiv.fderiv]
    simp [hfT]
  -- the second tangle with the framings of the new link
  let g₀ : Fin k' ↪ Fin (k + T.numComponents) :=
    ⟨fun j => Fin.natAdd k (e (.inl (eC₂.symm j))),
      (Fin.natAdd_injective _ _).comp
        (e.injective.comp (Sum.inl_injective.comp eC₂.symm.injective))⟩
  let R := selectCircles N g₀
  have hRc : ∀ j t, spaceEquiv (R.circle j t) = L₂.curve (eC₂.symm j) t ∧
      spaceEquiv (R.circleFrame j t) = tubeVector τT (e (.inl (eC₂.symm j))) t := fun j t =>
    ⟨(hlink _ t).1.trans (hcoreT _ t), (hlink _ t).2⟩
  let ep : Fin k' ⊕ (Fin L.numComponents ⊕ Fin L.numComponents) ≃ Fin (k + T.numComponents) :=
    ((Equiv.sumAssoc _ _ _).symm.trans (Equiv.sumComm _ _)).trans
      ((eC.sumCongr ((eC₂.symm.sumCongr (Equiv.refl _)).trans e)).trans finSumFinEquiv)
  have hep : (∀ j, ep (.inl j) = g₀ j) ∧ (∀ l, ep (.inr (.inl l)) = Fin.natAdd k (e (.inr l))) ∧
      ∀ l, ep (.inr (.inr l)) = Fin.castAdd _ (eC l) :=
    ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have hNR : Relation.EqvGen TangleMove ⟨_, N⟩ ⟨k', R⟩ := by
    refine eqvGen_of_pairs hτD (fun l => e (.inr l)) (e.injective.comp Sum.inr_injective)
      (fun l p => ⟨?_, ?_⟩) ep rfl rfl (fun _ _ _ => ⟨rfl, rfl⟩)
      (fun j t => by rw [hep.1]; exact ⟨rfl, rfl⟩) (fun l t => ?_) fun l t => ?_
    · obtain ⟨y, hy, hye⟩ := (hηO (e (.inr l)) p).1
      show spaceEquiv.symm (τT (e (.inr l)) (p.1, squeeze η p.2)) ∈
        TangleB.openBox N.width N.height
      rw [hNw, hNh, hPw, hPh, ← hye, ContinuousLinearEquiv.symm_apply_apply]
      exact hy
    · rintro (hm | hm)
      · obtain ⟨i, t, ht, e'⟩ := mem_iUnion.1 hm
        refine (hηO (e (.inr l)) p).2 ⟨_, mem_iUnion.2 ⟨i, t, ht, rfl⟩, ?_⟩
        rw [← (hθ i t ht).1]
        exact (congrArg spaceEquiv e').trans (spaceEquiv.apply_symm_apply _)
      · obtain ⟨j, t, e'⟩ := mem_iUnion.1 hm
        have h1 : τD (e (.inr l)) p = τD (e (.inl (eC₂.symm j))) (t, 0) := by
          rw [hτD.core]
          refine ((congrArg spaceEquiv e').trans (spaceEquiv.apply_symm_apply _)).symm.trans ?_
          exact (hlink _ t).1
        exact Sum.inr_ne_inl (e.injective (hτD.eq_imp _ _ _ _ h1).1)
    · rw [hep.2.1]
      refine ⟨(hlink _ t).1.trans (hτD.core _ t).symm, ?_⟩
      obtain ⟨k₀, hk₀, h0⟩ := exists_tubeVector_squeeze hτT.1 hη (e (.inr l))
      rw [(hlink _ t).2, h0]
      exact (IsPositiveMultiple.refl _ _).of_smul hk₀
    · rw [hep.2.2]
      refine ⟨(hmer l t).1, ?_⟩
      rw [(hmer l t).2, hrad]
      exact (IsPositiveMultiple.refl _ _).of_smul (hk₁ l)
  refine hNR.trans _ _ _ (.rel _ _ (tangleMove_of_framings (Equiv.refl _) (fun _ => false)
    ((hw.trans hPw.symm).trans hNw.symm) ((hh.trans hPh.symm).trans hNh.symm)
    (fun i t ht => ⟨(hθ i t ht).1.symm, ?_⟩) (fun j t => ?_) fun j => ?_))
  · rw [show deriv (R.arc i) t = deriv (S'.arc i) t from
      deriv_eq_of_eqOn_Icc (R.arc_contDiff i) (S'.arc_contDiff i) (fun s hs => (hθ i s hs).1) ht]
    exact (hθ i t ht).2.symm
  · refine spaceEquiv.injective ?_
    simp [TangleB.negParam, (hRc j t).1, (hC₂ _ t).1]
  · obtain ⟨l, rfl⟩ := eC₂.surjective j
    have hw₂ := fun i => (hτ₂.1.shrink fun _ => hδ₂).isFraming_tubeVector i
    have hnum := Canon.SpatialFramedLink.framingNumber_eq_of_hasPushOffLinking
      (F := ⟨L₂.toLink, tubeVector fun i p => τ₂ i (p.1, squeeze δ₂ p.2), hw₂⟩) l
      ((hτ₂.shrink fun _ => hδ₂).hasPushOffLinking l)
    have h1 := Canon.SpatialFramedLink.areFramingsHomotopic_of_framingNumber_eq hw₂ L₂.isFraming l
      hnum
    have h2 : Canon.AreFramingsHomotopic (L₂.curve l) (L₂.framing l)
        fun t => spaceEquiv (S'.circleFrame (eC₂ l) t) := by
      have hcurve : L₂.curve l = fun t => spaceEquiv (S'.circle (eC₂ l) t) :=
        funext fun t => (hC₂ l t).1
      refine areFramingsHomotopic_of_multiple (L₂.isFraming l)
        (by simpa [hcurve, TangleB.negParam] using isFraming_circle S' (eC₂ l) false) fun t => ?_
      obtain ⟨-, c', d', hc', e'⟩ := hC₂ l t
      rw [hcurve, deriv_spaceEquiv ((S'.circle_contDiff _).differentiable (by simp) t), e']
      exact (IsPositiveMultiple.map spaceEquiv.toLinearEquiv.toLinearMap
        ⟨c', d', hc', rfl⟩).symm
    have h3 := h1.trans h2
    have hcurve : L₂.curve l = fun t => spaceEquiv (R.circle (eC₂ l) t) := funext fun t => by
      rw [(hRc _ t).1, Equiv.symm_apply_apply]
    have hframe : (fun t => spaceEquiv (R.circleFrame (eC₂ l) t)) =
        tubeVector (fun i p => τ₂ i (p.1, squeeze δ₂ p.2)) l := funext fun t => by
      rw [(hRc _ t).2, Equiv.symm_apply_apply, tubeVector, show τT (e (.inl l)) = _ from
        funext (hl l)]
      rfl
    rw [← hframe, show L₂.toLink.curve l = _ from hcurve] at h3
    simpa [TangleB.negParam] using h3

end FiniteTypeFoundations.RelativeKirby

end
