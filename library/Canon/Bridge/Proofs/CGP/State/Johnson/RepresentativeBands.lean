/-
Representatives of a mapping class up to band twists round the points, and their relabellings.
-/
import Canon.Bridge.Proofs.CGP.State.ClassPullback
import Canon.Bridge.Proofs.CGP.State.Johnson.DiscModel
import Canon.Bridge.Proofs.CGP.State.Johnson.Representative
import Canon.Bridge.Proofs.CGP.State.Surface
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Relabel

/-!
# Representatives up to band twists round the points

The full turns of discs round the marked points of `CGP.exists_turns_degreeShift_isMappingCylinder`
are isotopic, by an isotopy which fixes neighbourhoods of the points and the complement of the
discs, to the twists of the bands round the centres of the discs; they are also homotopic to the
identity.  A diffeomorphism which fixes the marked points with their vectors and has a mapping
cylinder is a relabelling of the image of the decorated surface in the other part of the library, once it
keeps the Lagrangian.

## Main results

* `CGP.exists_bandTwists_degreeShift_isMappingCylinder`: the comparison with band twists.
* `CGP.exists_relabelling_of_isMappingCylinder`: the relabelling.
-/

open scoped Manifold ContDiff Topology Real
open AlgebraicTopology Set Function Filter Surface

noncomputable section

namespace CGP

private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- The angle at square radius `u` of the twist by `k` turns of the band round the centre of a
disc, extended to the centre. -/
private def bandAngle (ρ : ℝ) (k : ℤ) (u : ℝ) : ℝ :=
  2 * π * k * if u ≤ 0 then 1 else Canon.Band.step (Real.log (ρ ^ 2 / u) / 4)

/-- Inside the band the angle is a full turn. -/
private theorem bandAngle_of_le {ρ : ℝ} (hρ : 0 < ρ) (k : ℤ) {u : ℝ}
    (hu : u ≤ ρ ^ 2 * Real.exp (-2)) : bandAngle ρ k u = 2 * π * k := by
  rw [bandAngle]
  split_ifs with h
  · rw [mul_one]
  · rw [Canon.Band.step, Real.smoothTransition.one_of_one_le, mul_one]
    have h1 : Real.log u ≤ Real.log (ρ ^ 2 * Real.exp (-2)) := Real.log_le_log (not_le.1 h) hu
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h1
    rw [Real.log_div (by positivity) (not_le.1 h).ne']
    linarith

/-- Outside the band the angle vanishes. -/
private theorem bandAngle_of_ge {ρ : ℝ} (hρ : 0 < ρ) (k : ℤ) {u : ℝ}
    (hu : ρ ^ 2 * Real.exp 2 ≤ u) : bandAngle ρ k u = 0 := by
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu
  rw [bandAngle, if_neg (not_le.2 hu0), Canon.Band.step, Real.smoothTransition.zero_of_nonpos,
    mul_zero]
  have h1 : Real.log (ρ ^ 2 * Real.exp 2) ≤ Real.log u := Real.log_le_log (by positivity) hu
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h1
  rw [Real.log_div (by positivity) hu0.ne']
  linarith

/-- The angle is a smooth function of the square radius. -/
private theorem contDiff_bandAngle {ρ : ℝ} (hρ : 0 < ρ) (k : ℤ) :
    ContDiff ℝ ∞ (bandAngle ρ k) := by
  refine contDiff_iff_contDiffAt.2 fun u => ?_
  rcases lt_or_ge u (ρ ^ 2 * Real.exp (-2)) with h | h
  · exact contDiffAt_const.congr_of_eventuallyEq
      (eventually_of_mem (Iio_mem_nhds h) fun v hv => bandAngle_of_le hρ k (le_of_lt hv))
  · have hu : 0 < u := lt_of_lt_of_le (by positivity) h
    have hev : bandAngle ρ k =ᶠ[𝓝 u]
        fun v => 2 * π * k * Canon.Band.step (Real.log (ρ ^ 2 / v) / 4) :=
      eventually_of_mem (Ioi_mem_nhds hu) fun v hv => by rw [bandAngle, if_neg (not_le.2 hv)]
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    refine contDiffAt_const.mul (Canon.Band.contDiff_step.contDiffAt.comp u ?_)
    exact (((contDiffAt_const.div contDiffAt_id hu.ne')).log
      (div_ne_zero (by positivity) hu.ne')).div_const _

section Twist

variable {S : Type} [TopologicalSpace S] [ChartedSpace E2 S] [IsManifold (𝓡 2) ∞ S] {c : ℂ → S}

omit [IsManifold (𝓡 2) ∞ S] in
/-- The twist of the band round the centre of a disc, read in the disc, is a radial turn. -/
private theorem twist_discBand (hsm : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ c) (hinj : Injective c)
    (hbij : ∀ z, Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) c z)) {ρ : ℝ} (hρ : 0 < ρ) (k : ℤ) (z : ℂ) :
    Canon.Band.twist (Canon.discBand c ρ) k (c z) = c (radialTurn (bandAngle ρ k) z) := by
  have he := Canon.isAnnularBand_discBand hsm hinj hbij hρ
  rcases eq_or_ne z 0 with rfl | hz
  · rw [radialTurn_zero]
    refine Canon.Band.twist_of_notMem (fun h => ?_) k
    obtain ⟨q, hq⟩ := h
    refine mul_ne_zero (Complex.ofReal_ne_zero.2 ?_) (Complex.exp_ne_zero _) (hinj hq)
    positivity
  · have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
    set x : ℝ := Complex.arg z / (2 * π)
    set s : ℝ := Real.log (ρ / ‖z‖) / 2
    have hs : ρ * Real.exp (-(2 * s)) = ‖z‖ := by
      rw [mul_div_cancel₀ _ two_ne_zero, Real.exp_neg, Real.exp_log (div_pos hρ hn), inv_div,
        mul_div_cancel₀ _ hρ.ne']
    have hpi : (2 * π) ≠ 0 := by positivity
    have hz' : c z = Canon.discBand c ρ (x, s) := by
      refine congrArg c ?_
      rw [hs, show 2 * π * x = Complex.arg z from mul_div_cancel₀ _ hpi]
      exact (Complex.norm_mul_exp_arg_mul_I z).symm
    rw [hz', Canon.Band.twist_apply he]
    refine congrArg c ?_
    have hlog : Real.log (ρ ^ 2 / ‖z‖ ^ 2) / 4 = s := by
      rw [← div_pow, Real.log_pow]
      ring
    have hang : bandAngle ρ k (‖z‖ ^ 2) = 2 * π * k * Canon.Band.step s := by
      rw [bandAngle, if_neg (not_le.2 (by positivity)), hlog]
    dsimp only [Canon.Band.shear]
    rw [radialTurn, hang, hs]
    conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
    rw [mul_left_comm, ← Complex.exp_add]
    refine congrArg (fun w : ℂ => (‖z‖ : ℂ) * Complex.exp w) ?_
    rw [← show 2 * π * x = Complex.arg z from mul_div_cancel₀ _ hpi]
    push_cast
    ring

end Twist

variable {r : ℕ} [NeZero r]

/-- **Diffeomorphisms of one mapping class up to band twists round the points.**  As
`CGP.exists_turns_degreeShift_isMappingCylinder`, with the full turns replaced by the twists of
the bands of radius `ρ` round the centres of the discs; the composite `g` of these twists is the
identity near the marked points and is homotopic to the identity. -/
theorem exists_bandTwists_degreeShift_isMappingCylinder {S : DecoratedSurface r}
    {f h : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    (hfh : SmoothIsotopicThrough (𝓡 2)
      (diffeoGroup S.surface.orientation (MarkedPoint.pt '' S.marks))
      f.toHomeomorph h.toHomeomorph)
    (hf : ∀ p ∈ S.marks, ∀ q ∈ S.marks, f p.pt = q.pt → ∃ α : ℝ, 0 < α ∧
      (mfderiv (𝓡 2) (𝓡 2) f p.pt p.vec : E2) = α • (q.vec : E2))
    (hh : ∀ p ∈ S.marks, ∀ q ∈ S.marks, h p.pt = q.pt → ∃ α : ℝ, 0 < α ∧
      (mfderiv (𝓡 2) (𝓡 2) h p.pt p.vec : E2) = α • (q.vec : E2))
    (hhb : ∀ i, h (S.base i) ∈ range S.base) (c : S.marks → ℂ → S.surface.carrier)
    (hinj : ∀ p, Injective (c p)) (hsm : ∀ p, ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ (c p))
    (hbij : ∀ p z, Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (c p) z)) (hc0 : ∀ p, c p 0 = p.1.pt)
    (hdisj : ∀ p q, p ≠ q → Disjoint (range (c p)) (range (c q)))
    (hbase : ∀ p i, S.base i ∉ range (c p)) {ρ : ℝ} (hρ : 0 < ρ)
    {M : DecoratedCobordism S S} (hM : M.IsMappingCylinder f) :
    ∃ (k : S.marks → ℤ) (g : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier),
      g.toHomeomorph ∈ diffeoGroup S.surface.orientation (MarkedPoint.pt '' S.marks) ∧
      (∀ p, ∀ x ∈ range (c p), g x = Canon.Band.twist (Canon.discBand (c p) ρ) (k p) x) ∧
      (∀ x, (∀ p, x ∉ range (c p)) → g x = x) ∧
      (∀ p : S.marks, ∀ᶠ x in 𝓝 p.1.pt, g x = x) ∧
      ContinuousMap.Homotopic ⟨g, g.continuous⟩ (ContinuousMap.id S.surface.carrier) ∧
      ∃ φ : Fin S.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ),
        (M.degreeShift φ).IsMappingCylinder (h.trans g) := by
  set a := ρ ^ 2 * Real.exp (-2)
  set b := ρ ^ 2 * Real.exp 2
  have ha : 0 < a := by positivity
  have hab : a < b := mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by norm_num)) (by positivity)
  have hb : 0 < b := ha.trans hab
  obtain ⟨k, g₀, hg₀, hg₀c, hg₀o, φ, hφ⟩ := exists_turns_degreeShift_isMappingCylinder hfh hf hh hhb
    c hinj hsm hbij hc0 hdisj hbase ha hab hM
  have hfin : Finite S.marks := S.finite_marks.to_subtype
  have hP : ∀ p, ∀ x ∈ MarkedPoint.pt '' S.marks, x ∈ range (c p) → x = c p 0 := by
    rintro p _ ⟨q, hq, rfl⟩ hxr
    by_cases hqp : (⟨q, hq⟩ : S.marks) = p
    · rw [← hqp, hc0]
    · exact absurd hxr fun hr => disjoint_left.1 (hdisj _ _ hqp) ⟨0, hc0 ⟨q, hq⟩⟩ hr
  -- from the profile of the turns to that of the bands
  obtain ⟨T, hTm, hTs, hTc, hTo⟩ := exists_radialTurn_family S.surface.orientation c hinj hsm
    hbij hP hdisj hb
    (A := fun p t u => t * (bandAngle ρ (k p) u - 2 * π * k p * PlanarHalfTwist.cutoff a b u))
    (fun p => contDiff_fst.mul (((contDiff_bandAngle hρ (k p)).comp contDiff_snd).sub
      (contDiff_const.mul ((PlanarHalfTwist.contDiff_cutoff a b).comp contDiff_snd))))
    fun p t u hu => by
      rw [bandAngle_of_ge hρ _ hu, PlanarHalfTwist.cutoff_of_ge hab hu, mul_zero, sub_zero,
        mul_zero]
  have hT0 : ∀ x, T 0 x = x := fun x => by
    by_cases hx : ∀ p, x ∉ range (c p)
    · exact hTo 0 x hx
    · push Not at hx
      obtain ⟨p, w, rfl⟩ := hx
      rw [hTc, radialTurn, zero_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
  -- near a point the isotopy does nothing and the turns are full turns
  have hopen : ∀ p : S.marks, c p '' Metric.ball 0 (Real.sqrt a) ∈ 𝓝 p.1.pt := fun p => by
    have hloc : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ (c p) := fun z =>
      AnnulusExtension.isLocalDiffeomorphAt_of_isInteriorPoint (hsm p)
        BoundarylessManifold.isInteriorPoint (hbij p z)
    exact (hloc.isOpenMap _ Metric.isOpen_ball).mem_nhds
      ⟨0, Metric.mem_ball_self (Real.sqrt_pos.2 ha), hc0 p⟩
  have hsmall : ∀ z : ℂ, z ∈ Metric.ball (0 : ℂ) (Real.sqrt a) → ‖z‖ ^ 2 ≤ a := fun z hz => by
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [← Real.sq_sqrt ha.le]
    gcongr
  have hTnear : ∀ t, ∀ p : S.marks, ∀ᶠ x in 𝓝 p.1.pt, T t x = x := fun t p => by
    refine eventually_of_mem (hopen p) ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [hTc, radialTurn, bandAngle_of_le hρ _ (hsmall z hz),
      PlanarHalfTwist.cutoff_of_le hab (hsmall z hz), mul_one, sub_self, mul_zero,
      Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
  have hgnear : ∀ p : S.marks, ∀ᶠ x in 𝓝 p.1.pt, g₀ x = x := fun p => by
    refine eventually_of_mem (hopen p) ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [hg₀c, rotation_zero_eq_radialTurn, radialTurn,
      PlanarHalfTwist.cutoff_of_le hab (hsmall z hz), mul_one]
    refine congrArg (c p) ?_
    rw [show ((π * (2 * k p) : ℝ) : ℂ) * Complex.I = (k p : ℤ) * (2 * π * Complex.I) by
      push_cast; ring, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  have hM' := hφ.trans_isotopy T hTs hT0
    (fun t p hp => (hTnear t ⟨p, hp⟩).self_of_nhds)
    (fun t p hp => ⟨1, one_pos, by
      have e : ⇑(T t) =ᶠ[𝓝 p.pt] id := hTnear t ⟨p, hp⟩
      rw [e.mfderiv_eq, mfderiv_id, one_smul]
      rfl⟩)
    (Or.inl fun t i => hTo t _ fun p => hbase p i)
  -- a homotopy of the turns to the identity
  obtain ⟨R, -, hRs, hRc, hRo⟩ := exists_turn_family S.surface.orientation c hinj hsm hbij hP
    hdisj hab hb (s := fun p t => t * (2 * k p)) fun p => contDiff_id.mul contDiff_const
  have hR0 : ∀ x, R 0 x = x := fun x => by
    by_cases hx : ∀ p, x ∉ range (c p)
    · exact hRo 0 x hx
    · push Not at hx
      obtain ⟨p, w, rfl⟩ := hx
      rw [hRc, zero_mul, PlanarHalfTwist.rotation_zero]
  have hR1 : ∀ x, R 1 x = g₀ x := fun x => by
    by_cases hx : ∀ p, x ∉ range (c p)
    · rw [hRo 1 x hx, hg₀o x hx]
    · push Not at hx
      obtain ⟨p, w, rfl⟩ := hx
      rw [hRc, one_mul, hg₀c]
  refine ⟨k, g₀.trans (T 1), mul_mem (hTm 1) hg₀, fun p x ⟨z, hz⟩ => ?_,
    fun x hx => ?_, fun p => ?_, ⟨?_⟩, φ, ?_⟩
  · subst hz
    change T 1 (g₀ (c p z)) = _
    rw [hg₀c, hTc, twist_discBand (hsm p) (hinj p) (hbij p) hρ, rotation_zero_eq_radialTurn]
    refine congrArg (c p) ?_
    simp only [radialTurn]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring_nf
  · change T 1 (g₀ x) = x
    rw [hg₀o x hx, hTo 1 x hx]
  · filter_upwards [hgnear p, hTnear 1 p] with x h1 h2
    exact (congrArg (T 1) h1).trans h2
  · exact
      { toFun := fun q => T (1 - q.1 : ℝ) (R (1 - q.1 : ℝ) q.2)
        continuous_toFun := by
          have h1 : Continuous fun q : unitInterval × S.surface.carrier => (1 - q.1 : ℝ) := by
            fun_prop
          exact hTs.continuous.comp
            (h1.prodMk (hRs.continuous.comp (h1.prodMk continuous_snd)))
        map_zero_left := fun x => by
          change T (1 - ((0 : unitInterval) : ℝ)) (R (1 - ((0 : unitInterval) : ℝ)) x) =
            T 1 (g₀ x)
          rw [Icc.coe_zero, sub_zero, hR1]
        map_one_left := fun x => by
          change T (1 - ((1 : unitInterval) : ℝ)) (R (1 - ((1 : unitInterval) : ℝ)) x) = x
          rw [Icc.coe_one, sub_self, hR0, hT0] }
  · exact Diffeomorph.ext (h := (h.trans g₀).trans (T 1)) (h' := h.trans (g₀.trans (T 1)))
      (fun x => rfl) ▸ hM'

/-- **A diffeomorphism with a mapping cylinder as a relabelling.**  A diffeomorphism which has a
mapping cylinder, fixes the marked points with their vectors and keeps the Lagrangian of the
surface is a relabelling of the image of the decorated surface in the other part of the library. -/
theorem exists_relabelling_of_isMappingCylinder [r.AtLeastTwo] {S : DecoratedSurface r}
    {g : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier} {M : DecoratedCobordism S S}
    (hM : M.IsMappingCylinder g) (hfix : ∀ p ∈ S.marks, g p.pt = p.pt)
    (hvec : ∀ p ∈ S.marks, (mfderiv (𝓡 2) (𝓡 2) g p.pt p.vec : E2) = (p.vec : E2))
    (hlag : S.toOther.lagrangian = S.toOther.lagrangian.comap
      (Canon.RealFirstCohomology.map ⟨g, g.continuous⟩)) :
    ∃ K : Canon.DecoratedSurface.Relabelling S.toOther S.toOther, K.toDiffeomorph = g := by
  have hpb := hM.isPullbackOn
  have hbase : ⇑g '' range S.base = range S.base := by
    have hsub : ⇑g '' range S.base ⊆ range S.base := by
      obtain ⟨ι, hι, hιv, -⟩ := hpb
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      have h1 : (ι ⟨S.base i, S.base_notMem i⟩ : S.surface.carrier) ∈ range S.base :=
        hι (mem_range_self i)
      rwa [hιv] at h1
    exact ((finite_range S.base).subset hsub).eq_of_subset_of_encard_le hsub
      (InjOn.encard_image (f := ⇑g) g.injective.injOn).ge
  have hpres : S.surface.orientation.Preserves S.surface.orientation g :=
    hM.choose_spec.1.preserves
  refine ⟨
    { toDiffeomorph := g
      preserves := (Manifold.Orientation.preserves_toOther_iff _ _ _).2 hpres
      pointEquiv := Equiv.refl _
      range_basePoint := hbase
      point_eq := fun i => ?_
      sign_eq := fun _ => rfl
      colour_eq := fun _ => rfl
      omega_eq := fun k hk hkv => ?_
      lagrangian_eq := hlag }, rfl⟩
  · have key : ∀ {x : S.surface.carrier} (w : E2), x = (S.mark i).pt →
        w = (if (S.mark i).positive then ((S.mark i).vec : E2) else -(S.mark i).vec) →
        (⟨(S.mark i).pt,
          if (S.mark i).positive then (S.mark i).vec else -(S.mark i).vec⟩ :
            TangentBundle (𝓡 2) S.surface.carrier) = ⟨x, w⟩ := by
      rintro x w rfl rfl
      rfl
    refine key _ (hfix _ (S.mark_mem i)) ?_
    let L : E2 →L[ℝ] E2 := mfderiv (𝓡 2) (𝓡 2) g (S.mark i).pt
    have hL : L (S.mark i).vec = (S.mark i).vec := hvec _ (S.mark_mem i)
    have hv : ∀ (s : Bool) (v : E2), L v = v →
        L (if s then v else -v) = (if s then v else -v) := by
      intro s v h
      cases s
      · simp [h]
      · simpa using h
    exact hv _ _ hL
  · refine relativeCohomology.map_neg_equivOther_of_isPullbackOn ?_ S.markCompl
      S.mapsTo_markCompl S.markCompl S.mapsTo_markCompl k hk fun y => hkv y
    obtain ⟨ι, hι, hιv, hιc⟩ := hpb
    have himg : ⇑g '' (MarkedPoint.pt '' S.marks) = MarkedPoint.pt '' S.marks := hM.image_pt_marks
    let ι' : C(↥(MarkedPoint.pt '' S.marks)ᶜ, ↥(MarkedPoint.pt '' S.marks)ᶜ) :=
      ⟨fun y => ⟨g.symm y.1, fun hy =>
        y.2 (himg.subset ⟨_, hy, g.apply_symm_apply y.1⟩)⟩,
        (g.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
    have hι' : MapsTo ι' (Subtype.val ⁻¹' range S.base) (Subtype.val ⁻¹' range S.base) :=
      fun y hy => by
        obtain ⟨x, hx, hxy⟩ := hbase.superset hy
        change g.symm y.1 ∈ range S.base
        rwa [← hxy, g.symm_apply_apply]
    refine ⟨ι', hι', fun _ => rfl, ?_⟩
    rw [← hιc, relativeCohomology.map_map ℤ _ 1 ι ι' hι hι' _ (hι.comp hι')]
    have h1 : ι.comp ι' = ContinuousMap.id _ :=
      ContinuousMap.ext fun y => Subtype.ext ((hιv _).trans (g.apply_symm_apply y.1))
    rw [relativeCohomology.map_congr ℤ _ 1 (f := ι.comp ι') (g := ContinuousMap.id _)
        (hι.comp hι') (mapsTo_id _) h1]
    exact (LinearMap.congr_fun (relativeCohomology.map_id ℤ _ _ 1 _) _).trans hιc.symm

end CGP
