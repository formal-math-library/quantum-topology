/-
A graph cut along a non-separating sphere read beside the unit circle.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.SelfCollar
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.SelfDescent
import Canon.Other.Proofs.Lemmas.Manifold.Graph.LoopAvoidance
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DilationReading
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DilationShell
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DilationTransfer

/-!
# A non-separating cut read beside the unit circle

If the piece is surgery on a link that sees its two balls in the standard chart and in the scaled
chart of the pole, the manifold glued along the collars is surgery on that link, moved and carried
beside the unit circle, together with this circle run clockwise and framed zero.  The new loop,
the south ray of the product of circle and sphere, is moved off the graph away from the inner part
of the period, where the collar of the first ball is seen.

## Main results

* `DGGPR.SphereSum.IsSelfGraphCut.exists_isIsotopicToIdIn_southRay`
* `DGGPR.SphereSum.IsSelfGraphCut.exists_windowReading`
-/

noncomputable section

open Set Function Metric Filter Canon
open Canon.CircleSurgery
open scoped Real Manifold ContDiff Topology

namespace DGGPR.SphereSum

universe u v

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {X Y : Canon.ClosedOrientedManifold 3} {φ₁ φ₂ : E3 → Y.carrier} {e : Y.carrier → X.carrier}
  {TX : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) X.carrier}
  {T : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Y.carrier} {n : ℕ} {x : Fin n → ℝ}
  {L : SpatialFramedLink} {τ : Fin L.numComponents → ℝ × ℂ → E3}
  {ψ : SphereThree → Y.carrier} {σ : Fin L.numComponents → ℝ × ℂ → Y.carrier}

/-- A point of the axis in the glued collar is off the graph. -/
private lemma axis_notMem (h : IsSelfGraphCut X Y φ₁ φ₂ e TX T x)
    {v : E3} (hv : v ∈ collarShell) (hv1 : v 1 = 0) : e (φ₁ v) ∉ TX.1.image := by
  rw [h.apply_collar_mem_image_iff hv]
  rintro ⟨j, s, hs, rfl⟩
  simp [hs.ne'] at hv1

/-- The south ray: at the time `t` its radius is `2 exp (2π (t - 1/4))`. -/
private lemma stereoProd_eq_shellProj (t : ℝ) : stereoProd 1 (t, 0) =
    shellProj ((2 * Real.exp (2 * π * (t - 1 / 4))) • !₂[(0 : ℝ), 0, -1]) := by
  refine congrArg CircleProdSphere.quotientMap ?_
  show polarVec 1 (t, (0 : ℂ)) = shellEquiv _
  rw [shellEquiv_apply, polarVec,
    show 2 * π * t = π / 2 + 2 * π * (t - 1 / 4) by ring, Real.exp_add]
  ext i
  fin_cases i <;> simp [Link.zReflection, sphereVec]
  ring

/-- **The new loop.** The south ray is moved in the window between the radii `3` and
`2 exp (2π)` off the link and the graph. -/
theorem IsSelfGraphCut.exists_isIsotopicToIdIn_southRay (h : IsSelfGraphCut X Y φ₁ φ₂ e TX T x)
    (hg : L.toLink.IsSurgeryGluing Y.orientation τ ψ σ)
    (hk₁ : ∀ w ∈ closedBall (0 : E3) 4,
      toSphereThree w ∉ L.toLink.sphereImage ∧ ψ (toSphereThree w) = φ₁ w)
    (hk₂ : ∀ w ∈ closedBall (0 : E3) 4,
      periodTurnChart w ∉ L.toLink.sphereImage ∧ ψ (periodTurnChart w) = φ₂ w)
    (hcore : ∀ i s, σ i (s, 0) ∉ T.1.image)
    {τ' : Fin L.numComponents → ℝ × ℂ → E3} {σ' : Fin L.numComponents → ℝ × ℂ → X.carrier}
    {E : CircleTimesSphere → X.carrier}
    (h' : IsDilationGluing X.orientation L.toLink τ' E σ')
    (hE : ∀ v : E3, 1 < ‖v‖ → ‖v‖ < 4 * Real.exp (2 * π) → v ∉ L.toLink.image →
      ψ (toSphereThree v) ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1 ∧
        E (shellProj v) = e (ψ (toSphereThree v))) :
    ∃ g, IsIsotopicToIdIn (𝓡 3)
        (shellProj '' {v : E3 | 3 < ‖v‖ ∧ ‖v‖ < 2 * Real.exp (2 * π)}) g ∧
      ∀ s, g (stereoProd 1 (s, 0)) ∉ shellProj '' L.toLink.image ∧
        E (g (stereoProd 1 (s, 0))) ∉ TX.1.image := by
  set Λ := Real.exp (2 * π) with hΛdef
  have hΛ : 7 < Λ := seven_lt_exp_two_pi
  set S := {v : E3 | 3 < ‖v‖ ∧ ‖v‖ < 2 * Λ}
  set W := shellProj '' S
  set Z := shellProj '' L.toLink.image
  have hcurve := ColouredTriple.norm_curve_mem (L := L) (fun w hw => (hk₁ w hw).1)
    fun w hw => (hk₂ w hw).1
  have hSp : S ⊆ periodShell := fun v hv => ⟨by linarith [hv.1], hv.2⟩
  have hZW : Z ⊆ W := image_mono fun v hv => by
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hv
    exact ⟨by linarith [(hcurve i s).1], by linarith [(hcurve i s).2]⟩
  have hW : IsOpen W := (isOpen_image_and_contMDiffAt_invFunOn
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const))
    (fun v hv => isLocalDiffeomorphAt_shellProj (periodShell_ne_zero (hSp hv)))
    (shellProj_injOn.mono hSp)).1
  -- a coupon is seen in the window
  have hQ : ∀ q, TX.1.coupon q '' Icc 0 1 ⊆ E '' (W \ Z) := fun q => by
    rintro _ ⟨p, hp, rfl⟩
    have hm := TX.1.coupon_mem_image q hp
    obtain ⟨z, ⟨hzT, hzB⟩, hz⟩ := h.image_eq.le hm
    have hcol := disjoint_left.1 (h.disjoint_coupon_collar q) (mem_image_of_mem _ hp)
    obtain ⟨v, h1, h2, hvL, rfl⟩ :=
      exists_mem_shell hg hk₁ hk₂ hzB fun i s hs => hcore i s (hs ▸ hzT)
    have hv4 : 4 ≤ ‖v‖ := not_lt.1 fun h4 => hcol
      ⟨φ₁ v, ⟨v, ⟨h1, h4⟩, rfl⟩,
        by rw [← (hk₁ v (mem_closedBall_zero_iff.2 h4.le)).2, hz]⟩
    have hvΛ : ‖v‖ ≤ Λ := not_lt.1 fun h5 => by
      obtain ⟨hn, hp'⟩ := periodTurnChart_sphereTurn_smul (zero_lt_one.trans h1)
      have hw : Canon.sphereTurn (Λ⁻¹ • v) ∈ collarShell := by
        constructor <;> rw [hn]
        · rwa [one_lt_div (zero_lt_one.trans h1)]
        · rw [div_lt_iff₀ (zero_lt_one.trans h1)]
          linarith
      refine hcol ⟨φ₁ _, ⟨_, sphereTurn_mem_collarShell hw, rfl⟩, ?_⟩
      rw [h.cut.turn _ (sphereTurn_mem_collarShell hw), sphereTurn_sphereTurn,
        ← (hk₂ _ (mem_closedBall_zero_iff.2 hw.2.le)).2, hp', hz]
    have hv : v ∈ S := ⟨by linarith, by linarith⟩
    exact ⟨_, ⟨⟨v, hv, rfl⟩, fun hm => hvL ((h'.shellProj_mem_iff (hSp hv)).1 hm)⟩,
      ((hE v h1 h2 hvL).2).trans hz⟩
  -- the ray outside the window
  have hper : Periodic (fun t : ℝ => stereoProd 1 (t, (0 : ℂ))) 1 := fun t => by
    show stereoProd 1 (t + 1, _) = stereoProd 1 (t, _)
    rw [stereoProd_eq, stereoProd_eq, mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]
  have hout : ∀ s, stereoProd 1 (s, 0) ∉ W →
      stereoProd 1 (s, 0) ∉ Z ∧ E (stereoProd 1 (s, 0)) ∉ TX.1.image := fun s hs => by
    refine ⟨fun hm => hs (hZW hm), ?_⟩
    set k : ℤ := ⌊s - 1 / 4⌋
    set s₁ := s - k with hs₁
    have hk0 : 0 ≤ s₁ - 1 / 4 := by rw [hs₁]; linarith [Int.floor_le (s - 1 / 4)]
    have hk1 : s₁ - 1 / 4 < 1 := by rw [hs₁]; linarith [Int.lt_floor_add_one (s - 1 / 4)]
    have hshift : stereoProd 1 (s, (0 : ℂ)) = stereoProd 1 (s₁, 0) := by
      simpa [hs₁] using (hper.int_mul k s₁)
    rw [hshift, stereoProd_eq_shellProj] at hs ⊢
    set ρ := 2 * Real.exp (2 * π * (s₁ - 1 / 4))
    set v := ρ • !₂[(0 : ℝ), 0, -1]
    have hρ2 : 2 ≤ ρ := le_mul_of_one_le_right zero_le_two
      (Real.one_le_exp (mul_nonneg Real.two_pi_pos.le hk0))
    have hρΛ : ρ < 2 * Λ := mul_lt_mul_of_pos_left
      (Real.exp_lt_exp.2 (mul_lt_of_lt_one_right Real.two_pi_pos hk1)) two_pos
    have hn : ‖v‖ = ρ := by
      simp [v, norm_smul, EuclideanSpace.norm_eq, Fin.sum_univ_three,
        abs_of_nonneg (zero_le_two.trans hρ2)]
    have hρ3 : ρ ≤ 3 := not_lt.1 fun h3 => hs ⟨v, ⟨by rwa [hn], by rwa [hn]⟩, rfl⟩
    have hv4 : v ∈ closedBall (0 : E3) 4 := mem_closedBall_zero_iff.2 (by rw [hn]; linarith)
    have hvL : v ∉ L.toLink.image := fun hm => (hk₁ v hv4).1 ⟨v, hm, rfl⟩
    rw [(hE v (by linarith) (by linarith) hvL).2, (hk₁ v hv4).2]
    exact axis_notMem h ⟨by linarith, by linarith⟩ (by simp [v])
  -- the ray
  have hc : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ fun s : ℝ => stereoProd 1 (s, (0 : ℂ)) := fun s =>
    (isLocalDiffeomorphAt_stereoProd 1 _).contMDiffAt.comp s
      (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffAt
  exact TX.1.exists_isIsotopicToIdIn_loop_off_preimage h'.isClosed_image
    (k := fun i s => shellProj (L.curve i s))
    (fun i s => (isLocalDiffeomorphAt_shellProj
      (norm_pos_iff.1 (by linarith [(hcurve i s).1]))).contMDiffAt.comp s
        (L.toLink.smooth i).contMDiff.contMDiffAt)
    (by rintro _ ⟨v, hv, rfl⟩
        obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hv
        exact mem_iUnion.2 ⟨i, s, rfl⟩)
    h'.exterior_localDiffeomorph h'.exterior_injOn hW (fun q => .inl (hQ q)) hc hper hout

/-- **The reading beside the circle.** The manifold glued along the collars is surgery on the moved
link carried into the window beside the unit circle, and on that circle.  The exterior map is the
gluing followed by the map of the exterior, read through the motion and the map of the window; the
motion fixes the inner part of the period, where the first collar is seen.  The new cores and the
pole avoid the graph: the cores are those of the piece and the moved south ray backwards. -/
theorem IsSelfGraphCut.exists_windowReading (h : IsSelfGraphCut X Y φ₁ φ₂ e TX T x)
    (hg : L.toLink.IsSurgeryGluing Y.orientation τ ψ σ)
    (hτ : L.toLink.HasTubeFramings τ L.framingNumber)
    (hk₁ : ∀ w ∈ closedBall (0 : E3) 4,
      toSphereThree w ∉ L.toLink.sphereImage ∧ ψ (toSphereThree w) = φ₁ w)
    (hk₂ : ∀ w ∈ closedBall (0 : E3) 4,
      periodTurnChart w ∉ L.toLink.sphereImage ∧ ψ (periodTurnChart w) = φ₂ w)
    (hcore : ∀ i s, σ i (s, 0) ∉ T.1.image) :
    ∃ (A : AmbientIsotopy) (L' U : SpatialFramedLink) (hap : L'.IsApart U)
      (hn : L'.numComponents = L.numComponents)
      (τ' : Fin (L'.join U hap).numComponents → ℝ × ℂ → E3)
      (ψ' : SphereThree → X.carrier)
      (σ' : Fin (L'.join U hap).numComponents → ℝ × ℂ → X.carrier),
      (U.numComponents = 1 ∧
        (∀ k s, U.curve k s = !₂[Real.cos (2 * π * s), -Real.sin (2 * π * s), 0]) ∧
        ∀ k, U.framingNumber k = 0) ∧
      (∀ i s, L'.curve i s = windowMap (A.toFun 1 (L.curve (Fin.cast hn i) s)) ∧
        A.toFun 1 (L.curve (Fin.cast hn i) s) ∈ range boxShell ∧
        3 < ‖A.toFun 1 (L.curve (Fin.cast hn i) s)‖) ∧
      ((L'.join U hap).toLink.HasTubeFramings τ' (L'.join U hap).framingNumber ∧
        (L'.join U hap).toLink.IsSurgeryGluing X.orientation τ' ψ' σ' ∧
        (L'.join U hap).sigmaPos = L.sigmaPos ∧ (L'.join U hap).sigmaNeg = L.sigmaNeg) ∧
      ((∀ i s, σ' i (s, 0) ∉ TX.1.image) ∧ ψ' SphereThree.northPole ∉ TX.1.image) ∧
      (∀ v, v ∈ periodShell → v ∉ L.toLink.image → A.toFun 1 v ∈ range boxShell →
        windowMap (A.toFun 1 v) ∉ (L'.join U hap).toLink.image ∧
          ψ' (toSphereThree (windowMap (A.toFun 1 v))) = e (ψ (toSphereThree v))) ∧
      (∀ v, v ∈ range boxShell → ‖v‖ ≤ 3 →
        A.toFun 1 v = v ∧ windowMap v ∉ (L'.join U hap).toLink.image ∧
          ψ' (toSphereThree (windowMap v)) = e (φ₁ v)) ∧
      ∃ (E : CircleTimesSphere → X.carrier) (f : CircleTimesSphere → CircleTimesSphere),
        IsIsotopicToIdIn (𝓡 3)
          (shellProj '' {v : E3 | 3 < ‖v‖ ∧ ‖v‖ < 2 * Real.exp (2 * π)}) f ∧
        ψ' = (E ∘ f) ∘ flatExterior ∧
        (∀ v : E3, 1 < ‖v‖ → ‖v‖ < 4 * Real.exp (2 * π) → v ∉ L.toLink.image →
          ψ (toSphereThree v) ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1 ∧
            E (shellProj v) = e (ψ (toSphereThree v))) ∧
        (∀ i s, σ' (Fin.castAdd U.numComponents i) (s, 0) = e (σ (Fin.cast hn i) (s, 0)) ∧
          σ (Fin.cast hn i) (s, 0) ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1 ∧
          f (shellProj (A.toFun 1 (L.curve (Fin.cast hn i) s))) =
            shellProj (L.curve (Fin.cast hn i) s)) ∧
        (∀ k s, f (stereoProd 1 (-s, 0)) ∉ shellProj '' L.toLink.image ∧
          σ' (Fin.natAdd L'.numComponents k) (s, 0) = E (f (stereoProd 1 (-s, 0)))) ∧
        (∀ v ∈ periodShell,
          A.toFun 1 v ∈ periodShell ∧ f (shellProj (A.toFun 1 v)) = shellProj v) ∧
        ∀ i, L'.framingNumber i = L.framingNumber (Fin.cast hn i) := by
  set Λ := Real.exp (2 * π) with hΛdef
  have hΛ : 7 < Λ := seven_lt_exp_two_pi
  obtain ⟨τ₁, σ₁, E, hτ₁, hd₁, hσ₁, hE⟩ := h.cut.exists_isDilationGluing hg hτ hk₁ hk₂
  obtain ⟨f, hf, hfoff⟩ :=
    h.exists_isIsotopicToIdIn_southRay hg hk₁ hk₂ hcore hd₁ hE
  obtain ⟨A, τ₂, hA, hd₂, hτ₂, hsp, hsn⟩ := hd₁.exists_transfer hτ₁ hf
    (image_mono fun v hv => ⟨by linarith [hv.1], hv.2⟩)
  -- the motion fixes the inner part of the period
  have hfix : ∀ v : E3, 2 ≤ ‖v‖ → ‖v‖ ≤ 3 → f (shellProj v) = shellProj v := fun v h2 h3 =>
    hf.apply_of_notMem (shellProj_notMem_middle h2 h3)
  have hAfix : ∀ v ∈ periodShell, ‖v‖ ≤ 3 → A.toFun 1 v = v := fun v hv h3 => by
    refine shellProj_injOn (hA v hv).1 hv (hf.bijective.1 ?_)
    rw [(hA v hv).2, hfix v hv.1.le h3]
  -- the moved link lies in the window
  have hcurve := ColouredTriple.norm_curve_mem (L := L) (fun w hw => (hk₁ w hw).1)
    fun w hw => (hk₂ w hw).1
  have hper : ∀ i s, L.curve i s ∈ periodShell := fun i s =>
    ⟨by linarith [(hcurve i s).1], by rw [← hΛdef]; linarith [(hcurve i s).2]⟩
  have hAL : ∀ i s,
      A.toFun 1 (L.curve i s) ∈ range boxShell ∧ 3 < ‖A.toFun 1 (L.curve i s)‖ := fun i s => by
    obtain ⟨hp, hpe⟩ := hA _ (hper i s)
    have h3 : 3 < ‖A.toFun 1 (L.curve i s)‖ := not_le.1 fun h3 => by
      rw [A.injective_at 1 (hAfix _ hp h3)] at h3
      linarith [(hcurve i s).1]
    refine ⟨mem_range_boxShell.2 ⟨hp.1, hp.2, ?_⟩, h3⟩
    have hge : 0 ≤ ‖A.toFun 1 (L.curve i s)‖ + A.toFun 1 (L.curve i s) 2 := by
      have := abs_le.1 (PiLp.norm_apply_le (A.toFun 1 (L.curve i s)) 2)
      linarith
    refine hge.lt_of_ne fun h0 => ?_
    obtain ⟨u, hu⟩ := exists_shellProj_south (periodShell_ne_zero hp) h0.symm
    refine (hfoff u).1 ?_
    rw [← hu, hpe]
    exact mem_image_of_mem _ (mem_iUnion.2 ⟨i, s, rfl⟩)
  obtain ⟨L', U, hap, hn, τ', σ', hU1, hUimg, hU, hU0, hL', hLf, hτ', hgl, hσL, hσU, hsp', hsn'⟩ :=
    hd₂.exists_isSurgeryGluing hτ₂ (by
      rintro _ hz
      obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hz
      exact (hAL i s).1)
  set ψ' := (E ∘ f) ∘ flatExterior with hψ'
  -- points of the window
  have hoffJ : ∀ v ∈ periodShell, v ∉ L.toLink.image → A.toFun 1 v ∈ range boxShell →
      windowMap (A.toFun 1 v) ∉ (L'.join U hap).toLink.image := fun v _ hvL hr hm => by
    obtain ⟨a, s, ha⟩ := mem_iUnion.1 hm
    induction a using Fin.addCases with
    | left i =>
      rw [SpatialFramedLink.join_curve_left, hL'] at ha
      exact hvL (mem_iUnion.2 ⟨_, s, A.injective_at 1 (windowMap_injOn (hAL _ s).1 hr ha)⟩)
    | right k =>
      rw [SpatialFramedLink.join_curve_right] at ha
      obtain ⟨y, hy⟩ := hr
      refine boxSpace_notMem_unlink y (hUimg ▸ mem_iUnion.2 ⟨k, s, ?_⟩)
      rw [← windowMap_boxShell, hy]
      exact ha
  have hval : ∀ v ∈ periodShell, v ∉ L.toLink.image → A.toFun 1 v ∈ range boxShell →
      ψ' (toSphereThree (windowMap (A.toFun 1 v))) = e (ψ (toSphereThree v)) :=
    fun v hv hvL hr => by
      show E (f (flatExterior _)) = _
      rw [flatExterior_windowMap hr, (hA v hv).2]
      exact (hE v (by linarith [hv.1]) (by linarith [hv.2]) hvL).2
  -- the new cores and the pole
  have hσ₀ : ∀ i s, σ₁ i (s, 0) ∉ TX.1.image := fun i s => by
    rw [(hσ₁ i s).1, h.apply_mem_image_iff (hσ₁ i s).2]
    exact hcore i s
  have hcoreJ : ∀ a s, σ' a (s, 0) ∉ TX.1.image := fun a s => by
    induction a using Fin.addCases with
    | left i => rw [hσL]; exact hσ₀ _ s
    | right k => rw [hσU]; exact (hfoff (-s)).2
  have hN2 : ‖(!₂[(0 : ℝ), 0, 2] : E3)‖ = 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [Real.sqrt_sq]
  have hN4 : (!₂[(0 : ℝ), 0, 2] : E3) ∈ closedBall (0 : E3) 4 :=
    mem_closedBall_zero_iff.2 (by rw [hN2]; norm_num)
  have hpole : ψ' SphereThree.northPole ∉ TX.1.image := by
    have hvL : (!₂[(0 : ℝ), 0, 2] : E3) ∉ L.toLink.image := fun hm =>
      (hk₁ _ hN4).1 (mem_image_of_mem _ hm)
    show E (f (flatExterior _)) ∉ _
    rw [flatExterior_northPole, hfix _ hN2.ge (by rw [hN2]; norm_num),
      (hE _ (by rw [hN2]; norm_num) (by rw [hN2]; linarith) hvL).2, (hk₁ _ hN4).2]
    exact axis_notMem h ⟨by rw [hN2]; norm_num, by rw [hN2]; norm_num⟩ (by simp)
  refine ⟨A, L', U, hap, hn, τ', ψ', σ', ⟨hU1, hU, hU0⟩,
    fun i s => ⟨hL' i s, hAL _ s⟩, ⟨hτ', hgl, hsp'.trans hsp, hsn'.trans hsn⟩,
    ⟨hcoreJ, hpole⟩, fun v hv hvL hr => ⟨hoffJ v hv hvL hr, hval v hv hvL hr⟩, fun v hv h3 => ?_,
    E, f, hf, rfl, hE, fun i s =>
      ⟨(hσL i s).trans (hσ₁ _ s).1, (hσ₁ _ s).2, (hA _ (hper _ s)).2⟩,
    fun k s => ⟨(hfoff (-s)).1, hσU k s⟩, hA, fun i => (hLf i).trans ?_⟩
  on_goal 2 =>
    show (L.stage A 1).framingNumber (Fin.cast hn i) = _
    exact SpatialFramedLink.framingNumber_stage L A _
  obtain ⟨h2, h2', -⟩ := mem_range_boxShell.1 hv
  have hv4 : v ∈ closedBall (0 : E3) 4 := mem_closedBall_zero_iff.2 (by linarith)
  have hvL : v ∉ L.toLink.image := fun hm => (hk₁ _ hv4).1 (mem_image_of_mem _ hm)
  have hAv := hAfix v ⟨h2, h2'⟩ h3
  have h1 := hoffJ v ⟨h2, h2'⟩ hvL (hAv.symm ▸ hv)
  have h2 := hval v ⟨h2, h2'⟩ hvL (hAv.symm ▸ hv)
  rw [hAv] at h1 h2
  exact ⟨hAv, h1, h2.trans (congrArg e (hk₁ _ hv4).2)⟩

end DGGPR.SphereSum

end
