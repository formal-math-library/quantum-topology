/-
A sutured manifold made of balls with one suture each has a gradient-like field without zeros.
-/
import Canon.Bridge.Proofs.Sutured.BallNormalForm
import Canon.Lemmas.Sutured.BoundaryCoordinate
import Canon.Sutured.Diagram
import Canon.Sutured.Models.BallField

/-!
# Balls with one suture each

If a sutured manifold without tori is a disjoint union of closed balls with one annulus in each,
it has a gradient-like field without zeros, and so a diagram without circles.  In each ball the
band is the standard one after a diffeomorphism, and the field and the height are those of the
standard ball.

## Main results

* `Sutured.exists_isGradientLike_of_balls`
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Function Module Manifold

noncomputable section

namespace Sutured

attribute [local instance] finrank_real_complex_fact'

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev Icyl := ModelWithCorners.prod (𝓡 1) 𝓘(ℝ, ℝ)

/-- On the band the field of the standard ball is a positive multiple of the upward velocity. -/
theorem ballFlow_band (z : Circle) {t : ℝ} (ht : |t| ≤ 1) :
    (Test.ballFlow (Test.band (z, t)) : E3) = Real.sqrt (1 + t ^ 2) •
      (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => Test.band (z, s)) t (1 : ℝ) : E3) := by
  set r := (Real.sqrt (1 + t ^ 2))⁻¹ with hr
  have hr2 : r ^ 2 * (1 + t ^ 2) = 1 := by
    rw [hr, inv_pow, Real.sq_sqrt (by positivity)]; field_simp
  have hd : HasDerivAt (fun s : ℝ => (Test.band (z, s)).val)
      (r ^ 3 • !₂[-(t * (z : ℂ).re), -(t * (z : ℂ).im), 1]) t := by
    refine Test.hasDerivAt_euclidean fun i => ?_
    have h := Test.hasDerivAt_sqrt_inv t
    fin_cases i
    · refine ((h.mul_const (z : ℂ).re).congr_deriv ?_).congr_of_eventuallyEq
        (Eventually.of_forall fun s => by simp [Test.band, Test.bandPoint])
      simp [← hr]
      ring
    · refine ((h.mul_const (z : ℂ).im).congr_deriv ?_).congr_of_eventuallyEq
        (Eventually.of_forall fun s => by simp [Test.band, Test.bandPoint])
      simp [← hr]
      ring
    · refine ((h.mul (hasDerivAt_id t)).congr_deriv ?_).congr_of_eventuallyEq
        (Eventually.of_forall fun s => by simp [Test.band, Test.bandPoint])
      simp [← hr]
      linear_combination (-r) * hr2
  have hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => Test.band (z, s)) t :=
    ((Test.contMDiff_band.comp (contMDiff_const.prodMk contMDiff_id)) t).mdifferentiableAt
      (by simp)
  have hv : mvfderiv (𝓡∂ 3) (ClosedBall.val : ClosedBall 3 → E3) (Test.band (z, t))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => Test.band (z, s)) t (1 : ℝ)) =
      r ^ 3 • !₂[-(t * (z : ℂ).re), -(t * (z : ℂ).im), 1] := by
    refine (congrArg (fun L => L (1 : ℝ)) (mvfderiv_comp_mfderiv (x := t)
      ((ClosedBall.contMDiff_val (n := 3) _).mdifferentiableAt (by simp)) hc)).symm.trans ?_
    show mvfderiv 𝓘(ℝ, ℝ) (ClosedBall.val ∘ fun s : ℝ => Test.band (z, s)) t (1 : ℝ) = _
    simp only [mvfderiv]
    rw [mfderiv_eq_fderiv]
    exact congrArg (fun L : ℝ →L[ℝ] _ => L 1) hd.hasFDerivAt.fderiv |>.trans (by simp)
  apply (ClosedBall.bijective_mvfderiv_val (Test.band (z, t))).1
  rw [map_smul, hv, Test.mvfderiv_val_ballFlow, Test.ambientFlow, Test.radialWeight_eq_one]
  · have hne : Real.sqrt (1 + t ^ 2) ≠ 0 := by positivity
    have h2 : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
    show !₂[0, 0, 1] - (1 * Test.bandPoint (z, t) 2) • Test.bandPoint (z, t) = _
    ext j
    fin_cases j <;> simp [Test.bandPoint, hr] <;> field_simp <;> rw [h2] <;> ring
  · show Test.bandPoint (z, t) 2 ^ 2 ≤ 1 / 2
    rw [Test.bandPoint_apply_two, div_pow, Real.sq_sqrt (by positivity),
      div_le_iff₀ (by positivity)]
    have := (sq_le_one_iff_abs_le_one t).2 ht
    linarith

/-- A boundary point of the ball off the poles is the point of the band with its coordinates. -/
theorem band_bandCoord {p : ClosedBall 3} (hn : ‖p.val‖ = 1) (hu : equatorPlane p.val ≠ 0) :
    Test.band (bandCoord p.val) = p := by
  let u : Metric.sphere (0 : E3) 1 := ⟨p.val, mem_sphere_zero_iff_norm.2 hn⟩
  refine ClosedBall.ext ?_
  exact congrArg (fun v : Metric.sphere (0 : E3) 1 => (v : E3)) (sphereBand_bandCoord (u := u) hu)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡∂ 3) M} (γ : SuturedManifold o)

/-- A parametrisation of the ball around a collar can be changed so that the collar is the
standard band. -/
theorem exists_ball_chart_band {ι : ClosedBall 3 → M} (hι : IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ ι)
    (hinj : Injective ι) (i : Fin γ.numAnnuli) (hcol : range (γ.collar i) ⊆ range ι) :
    ∃ (ι' : ClosedBall 3 → M) (κ : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle),
      IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ ι' ∧ Injective ι' ∧ range ι' = range ι ∧
      ∀ z t, |t| ≤ 2 → γ.collar i (z, t) = ι' (Test.band (κ z, t)) := by
  choose c hc using fun q => hcol (mem_range_self q)
  have hcs : ContMDiff Icyl (𝓡∂ 3) ∞ c := by
    intro q
    have h := hι (c q)
    refine (ContMDiffAt.comp q (hc q ▸ h.localInverse_contMDiffAt)
      (γ.collar i).contMDiff.contMDiffAt).congr_of_eventuallyEq ?_
    have hev : ∀ᶠ q' in 𝓝 q, ι (h.localInverse (γ.collar i q')) = γ.collar i q' :=
      ((γ.collar i).contMDiff.continuous.continuousAt.eventually
        (hc q ▸ h.localInverse_eventuallyEq_right :))
    filter_upwards [hev] with q' hq'
    exact hinj ((hc q').trans hq'.symm)
  have hci : Injective c := fun a b h =>
    (γ.collar_isEmbedding i).injective (by rw [← hc a, ← hc b, h])
  have hcd : ∀ q, Injective (mfderiv Icyl (𝓡∂ 3) c q) := fun q => by
    have h := γ.injective_mfderiv_collar i q
    rw [show (γ.collar i : Circle × ℝ → M) = ι ∘ c from funext fun x => (hc x).symm,
      mfderiv_comp q (hι.contMDiff.mdifferentiableAt (by simp))
        (hcs.mdifferentiableAt (by simp))] at h
    intro v w hvw
    exact h (congrArg (fun x => mfderiv (𝓡∂ 3) (𝓡∂ 3) ι (c q) x) hvw)
  have hcn : ∀ q, ‖(c q).val‖ = 1 := fun q => by
    have h : c q ∈ ι ⁻¹' (𝓡∂ 3).boundary M := by
      show ι (c q) ∈ (𝓡∂ 3).boundary M
      rw [hc q]
      exact γ.collar_subset i (mem_range_self q)
    rw [hι.preimage_boundary (by simp), ClosedBall.boundary_eq] at h
    exact h
  obtain ⟨Φ, κ, hΦ⟩ := exists_diffeomorph_ball_band hcs hci hcd hcn
  refine ⟨ι ∘ Φ.symm, κ, fun p => IsLocalDiffeomorphAt.comp (𝓡∂ 3) M (Φ.symm.isLocalDiffeomorph p)
    (hι _), hinj.comp Φ.symm.injective, Φ.symm.surjective.range_comp ι, fun z t ht => ?_⟩
  rw [comp_apply, ← hΦ z t ht, Φ.symm_apply_apply, hc]

/-- **Balls with one suture each.**  A sutured manifold without tori whose underlying manifold is
the disjoint union of closed balls, one for each annulus and containing it, has a gradient-like
field without zeros. -/
theorem exists_isGradientLike_of_balls (ht : γ.tori = ∅) (ι : Fin γ.numAnnuli → ClosedBall 3 → M)
    (hι : ∀ i, IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ (ι i)) (hinj : ∀ i, Injective (ι i))
    (hdisj : Pairwise fun i j => Disjoint (range (ι i)) (range (ι j)))
    (hcover : ∀ q, ∃ i, q ∈ range (ι i)) (hcol : ∀ i, range (γ.collar i) ⊆ range (ι i)) :
    ∃ (w : ∀ q : M, TangentSpace (𝓡∂ 3) q) (f : M → ℝ),
      IsGradientLike γ (d := 0) w f Fin.elim0 Fin.elim0 := by
  choose φ κ hφ hφi hφr hband using fun i => exists_ball_chart_band γ (hι i) (hinj i) i (hcol i)
  have hφd : ∀ {i j : Fin γ.numAnnuli} {p p' : ClosedBall 3}, φ i p = φ j p' → i = j ∧ p = p' := by
    intro i j p p' h
    obtain rfl : i = j := by
      by_contra hne
      exact disjoint_left.1 (hdisj hne) (hφr i ▸ mem_range_self p) (h ▸ hφr j ▸ mem_range_self p')
    exact ⟨rfl, hφi i h⟩
  choose idx g hg using fun q => (by
    obtain ⟨i, hi⟩ := hcover q
    rw [← hφr i] at hi
    obtain ⟨p, hp⟩ := hi
    exact ⟨i, p, hp⟩ : ∃ i p, φ i p = q)
  set w : ∀ q : M, TangentSpace (𝓡∂ 3) q := fun q =>
    (show E3 from mfderiv (𝓡∂ 3) (𝓡∂ 3) (φ (idx q)) (g q) (Test.ballFlow (g q))) with hw
  set f : M → ℝ := fun q => Test.ballHeight (g q) with hf
  have hval : ∀ i p, f (φ i p) = Test.ballHeight p ∧ (w (φ i p) : E3) =
      (mfderiv (𝓡∂ 3) (𝓡∂ 3) (φ i) p (Test.ballFlow p) : E3) := by
    intro i p
    have key : ∀ j p', j = i → p' = p → Test.ballHeight p' = Test.ballHeight p ∧
        (mfderiv (𝓡∂ 3) (𝓡∂ 3) (φ j) p' (Test.ballFlow p') : E3) =
          (mfderiv (𝓡∂ 3) (𝓡∂ 3) (φ i) p (Test.ballFlow p) : E3) := by
      rintro _ _ rfl rfl
      exact ⟨rfl, rfl⟩
    exact key _ _ (hφd (hg (φ i p))).1 (hφd (hg (φ i p))).2
  have hsurj : ∀ q, ∃ i p, φ i p = q := fun q => ⟨_, _, hg q⟩
  have hbd : ∀ i p, φ i p ∈ (𝓡∂ 3).boundary M ↔ ‖p.val‖ = 1 := fun i p => by
    have h := Set.ext_iff.1 ((hφ i).preimage_boundary (by simp)) p
    rwa [ClosedBall.boundary_eq] at h
  -- where the annuli and the two parts of the boundary are
  have hcap : ∀ i {σ : ℝ}, (σ = 1 ∨ σ = -1) → φ i '' Test.cap σ ⊆ γ.rPlus ∪ γ.rMinus := by
    rintro i σ hσ _ ⟨p, ⟨hn, hp⟩, rfl⟩
    have hb : φ i p ∈ (𝓡∂ 3).boundary M := (hbd i p).2 hn
    rw [γ.boundary_eq, ht, union_empty] at hb
    refine hb.resolve_right fun h => ?_
    obtain ⟨j, ⟨z, t⟩, htI, heq⟩ := mem_iUnion.1 h
    rw [hband j z t ((abs_lt.2 htI).le.trans one_le_two)] at heq
    obtain ⟨rfl, rfl⟩ := hφd heq
    rcases hσ with rfl | rfl
    · exact not_le.2 htI.2 ((Test.band_mem_cap_one (κ j z, t)).1 ⟨hn, hp⟩)
    · exact not_le.2 htI.1 ((Test.band_mem_cap_neg (κ j z, t)).1 ⟨hn, hp⟩)
  have hcapσ : ∀ i, φ i '' Test.cap 1 ⊆ γ.rPlus ∧ φ i '' Test.cap (-1) ⊆ γ.rMinus := by
    intro i
    have key : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
        φ i '' Test.cap σ ⊆ γ.rPlus ∨ φ i '' Test.cap σ ⊆ γ.rMinus := fun σ hσ =>
      isPreconnected_iff_subset_of_disjoint_closed.1
        ((Test.isPreconnected_cap (by rcases hσ with rfl | rfl <;> norm_num)).image _
          (hφ i).contMDiff.continuous.continuousOn) _ _ γ.isClosed_rPlus γ.isClosed_rMinus
        (hcap i hσ) (by
          rw [γ.disjoint_rPlus_rMinus.inter_eq, inter_empty])
    have h1 : φ i (Test.band (κ i 1, 1)) ∈ γ.rPlus := by
      rw [← hband i 1 1 (by norm_num)]
      exact (γ.mem_rPlus_iff i _).2 le_rfl
    have h2 : φ i (Test.band (κ i 1, -1)) ∈ γ.rMinus := by
      rw [← hband i 1 (-1) (by norm_num)]
      exact (γ.mem_rMinus_iff i _).2 le_rfl
    refine ⟨(key 1 (Or.inl rfl)).resolve_right fun h => ?_,
      (key (-1) (Or.inr rfl)).resolve_left fun h => ?_⟩
    · exact disjoint_left.1 γ.disjoint_rPlus_rMinus h1
        (h (mem_image_of_mem _ ((Test.band_mem_cap_one _).2 le_rfl)))
    · exact disjoint_left.1 γ.disjoint_rPlus_rMinus
        (h (mem_image_of_mem _ ((Test.band_mem_cap_neg _).2 le_rfl))) h2
  have hside : ∀ i (p : ClosedBall 3), ‖p.val‖ = 1 → φ i p ∈ γ.rPlus ∪ γ.rMinus →
      (φ i p ∈ γ.rPlus → p ∈ Test.cap 1) ∧ (φ i p ∈ γ.rMinus → p ∈ Test.cap (-1)) := by
    intro i p hn hR
    have hnot : ¬ |p.val 2| < (Real.sqrt 2)⁻¹ := fun h => by
      obtain ⟨⟨z', t⟩, htI, hp⟩ := Test.exists_band_eq hn h
      obtain ⟨z, rfl⟩ : ∃ z, κ i z = z' := (κ i).surjective z'
      have h' : γ.collar i (z, t) = φ i p := by
        rw [hband i z t ((abs_lt.2 htI).le.trans one_le_two), hp]
      rw [← h'] at hR
      rcases hR with h | h
      · exact not_le.2 htI.2 ((γ.mem_rPlus_iff i (z, t)).1 h)
      · exact not_le.2 htI.1 ((γ.mem_rMinus_iff i (z, t)).1 h)
    rcases le_abs.1 (not_lt.1 hnot) with h | h
    · have hp : p ∈ Test.cap 1 := ⟨hn, by simpa using h⟩
      exact ⟨fun _ => hp, fun hm => absurd hm (disjoint_left.1 γ.disjoint_rPlus_rMinus
        ((hcapσ i).1 (mem_image_of_mem _ hp)))⟩
    · have hp : p ∈ Test.cap (-1) := ⟨hn, by simpa using h⟩
      exact ⟨fun hP => absurd hP (disjoint_right.1 γ.disjoint_rPlus_rMinus
        ((hcapσ i).2 (mem_image_of_mem _ hp))), fun _ => hp⟩
  have hR : ∀ i p, φ i p ∈ γ.rPlus ∪ γ.rMinus → ‖p.val‖ = 1 := fun i p h => by
    refine (hbd i p).1 ?_
    rw [γ.boundary_eq]
    exact Or.inl (Or.inl h)
  -- the height on the ball
  have hlow : ∀ p ∈ Test.cap (-1), Test.ballHeight p = -1 := fun p ⟨hn, hz⟩ => by
    have hA : Test.lowerDefect p.val = 0 := by
      have : expNegInvGlue ((Real.sqrt 2)⁻¹ + p.val 2) = 0 := expNegInvGlue.zero_of_nonpos
        (by linarith [show (Real.sqrt 2)⁻¹ ≤ -p.val 2 by simpa using hz])
      simp [Test.lowerDefect, hn, this]
    have := Test.defects_pos p
    rw [hA, zero_add] at this
    rw [Test.ballHeight, hA, zero_sub, zero_add, neg_div, div_self this.ne']
  have hhigh : ∀ p ∈ Test.cap 1, Test.ballHeight p = 1 := fun p ⟨hn, hz⟩ => by
    have hB : Test.upperDefect p.val = 0 := by
      have : expNegInvGlue ((Real.sqrt 2)⁻¹ - p.val 2) = 0 := expNegInvGlue.zero_of_nonpos
        (by linarith [show (Real.sqrt 2)⁻¹ ≤ p.val 2 by simpa using hz])
      simp [Test.upperDefect, hn, this]
    have := Test.defects_pos p
    rw [hB, add_zero] at this
    rw [Test.ballHeight, hB, sub_zero, add_zero, div_self this.ne']
  -- smoothness
  have hsm : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun q => (⟨q, w q⟩ : TangentBundle (𝓡∂ 3) M)) ∧ ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f := by
    have key : ∀ q, ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
        (fun q => (⟨q, w q⟩ : TangentBundle (𝓡∂ 3) M)) q ∧
          ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f q := by
      intro q
      obtain ⟨i, p, rfl⟩ := hsurj q
      have h := hφ i p
      have hev : ∀ᶠ q' in 𝓝 (φ i p), φ i (h.localInverse q') = q' :=
        h.localInverse_eventuallyEq_right
      constructor
      · have ht' : ContMDiff (𝓡∂ 3).tangent (𝓡∂ 3).tangent ∞ (tangentMap (𝓡∂ 3) (𝓡∂ 3) (φ i)) :=
          (hφ i).contMDiff.contMDiff_tangentMap (by simp)
        refine ((ht'.comp Test.contMDiff_ballFlow).contMDiffAt.comp _
          h.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
        filter_upwards [hev] with q' hq'
        refine Bundle.TotalSpace.ext hq'.symm (heq_of_eq ?_)
        show (w q' : E3) = (mfderiv (𝓡∂ 3) (𝓡∂ 3) (φ i) (h.localInverse q')
          (Test.ballFlow (h.localInverse q')) : E3)
        conv_lhs => rw [← hq']
        exact (hval i _).2
      · refine (Test.contMDiff_ballHeight.contMDiffAt.comp _
          h.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
        filter_upwards [hev] with q' hq'
        conv_lhs => rw [← hq']
        exact (hval i _).1
    exact ⟨fun q => (key q).1, fun q => (key q).2⟩
  have hne : ∀ q, w q ≠ 0 := fun q h => by
    obtain ⟨i, p, rfl⟩ := hsurj q
    have h' : (mfderiv (𝓡∂ 3) (𝓡∂ 3) (φ i) p (Test.ballFlow p) : E3) = 0 :=
      (hval i p).2.symm.trans h
    exact Test.ballFlow_ne_zero p (((hφ i p).mfderivToContinuousLinearEquiv (by simp)).injective
      (h'.trans (map_zero ((hφ i p).mfderivToContinuousLinearEquiv (by simp))).symm))
  refine ⟨w, f, hsm.1, hsm.2, ⟨fun i => i.elim0, fun i => i.elim0, by simp [Set.range_eq_empty]⟩,
    fun q => by simp [hne q], fun i => i.elim0, fun i => i.elim0,
    ⟨fun q => Test.abs_ballHeight_le _, fun q hq => ?_, fun q hq => ?_, fun i z => ?_⟩, ?_, ?_⟩
  · obtain ⟨i, p, rfl⟩ := hsurj q
    rw [(hval i p).1]
    exact hlow p ((hside i p (hR i p (Or.inr hq)) (Or.inr hq)).2 hq)
  · obtain ⟨i, p, rfl⟩ := hsurj q
    rw [(hval i p).1]
    exact hhigh p ((hside i p (hR i p (Or.inl hq)) (Or.inl hq)).1 hq)
  · rw [SuturedManifold.suture, hband i z 0 (by norm_num), (hval i _).1,
      Test.ballHeight_eq_zero_iff]
    simp [Test.band, Test.bandPoint]
  · intro q hedge _
    obtain ⟨i, p, rfl⟩ := hsurj q
    have hchain : (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (φ i p) (w (φ i p)) : ℝ) =
        (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) Test.ballHeight p (Test.ballFlow p) : ℝ) := by
      have e : f ∘ φ i = Test.ballHeight := funext fun p' => (hval i p').1
      have hc : (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (f ∘ φ i) p (Test.ballFlow p) : ℝ) =
          (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (φ i p)
            (mfderiv (𝓡∂ 3) (𝓡∂ 3) (φ i) p (Test.ballFlow p)) : ℝ) :=
        DFunLike.congr_fun (mfderiv_comp p (hsm.2.mdifferentiableAt (by simp))
          ((hφ i).contMDiff.mdifferentiableAt (by simp))) _
      rw [e] at hc
      exact (congrArg (fun v : E3 => (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (φ i p) v : ℝ)) (hval i p).2).trans
        hc.symm
    show 0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (φ i p) (w (φ i p)))
    rw [hchain]
    refine Test.mfderiv_ballHeight_ballFlow_pos p fun hn h2 => ?_
    have hs : p.val 0 ^ 2 + p.val 1 ^ 2 = 1 / 2 := by
      linarith [Test.sum_sq_of_norm_eq_one hn]
    have hu : equatorPlane p.val ≠ 0 := fun h => by
      have e : ‖equatorPlane p.val‖ ^ 2 = p.val 0 ^ 2 + p.val 1 ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [equatorPlane]; ring
      rw [h, norm_zero, hs] at e
      norm_num at e
    set q' := bandCoord p.val with hq'
    have hp : Test.band q' = p := band_bandCoord hn hu
    have ht2 : q'.2 ^ 2 = 1 := by
      have e := congrArg (fun x : ClosedBall 3 => x.val 2 ^ 2) hp
      simp only [Test.band, ClosedBall.val_mk, Test.bandPoint_apply_two, h2, div_pow] at e
      rw [Real.sq_sqrt (by positivity), div_eq_iff (by positivity)] at e
      linarith
    obtain ⟨z, hz⟩ : ∃ z, κ i z = q'.1 := (κ i).surjective _
    refine hedge ⟨i, z, ?_⟩
    rcases sq_eq_one_iff.1 ht2 with h | h
    · refine Or.inr ?_
      rw [hband i z 1 (by norm_num), hz, ← h, Prod.mk.eta, hp]
    · refine Or.inl ?_
      rw [hband i z (-1) (by norm_num), hz, ← h, Prod.mk.eta, hp]
  · intro q
    obtain ⟨i, p, rfl⟩ := hsurj q
    have hwp := (hval i p).2
    have hout : ∀ {v : E3}, ‖p.val‖ = 1 →
        0 < ⟪mvfderiv (𝓡∂ 3) (ClosedBall.val : ClosedBall 3 → E3) p v, p.val⟫ →
        IsOutwardPointing (𝓡∂ 3) (φ i p)
          (mfderiv (𝓡∂ 3) (𝓡∂ 3) (φ i) p v) := fun {v} hn hv =>
      IsOutwardPointing.map_mfderiv ((hφ i).contMDiff.mdifferentiableAt (by simp))
        ((hφ i p).mfderivToContinuousLinearEquiv (by simp)).bijective ((hbd i p).2 hn)
        ((ClosedBall.isOutwardPointing_iff_inner_pos hn _).2 hv)
    have hstrict : ∀ {σ : ℝ}, (σ = 1 ∨ σ = -1) → p ∈ Test.cap σ → φ i p ∉ γ.annuli →
        Test.radialWeight p.val < 1 ∧ 0 < σ * p.val 2 := by
      intro σ hσ hp hA
      have hpos : 0 < σ * p.val 2 := lt_of_lt_of_le (by positivity) hp.2
      refine ⟨Test.radialWeight_lt_one ?_, hpos⟩
      rcases hp.2.lt_or_eq with h | h
      · have := pow_lt_pow_left₀ h (by positivity) two_ne_zero
        rcases hσ with rfl | rfl <;> nlinarith [Test.two_mul_inv_sqrt_two_sq]
      · exfalso
        have hu : equatorPlane p.val ≠ 0 := fun h0 => by
          have h0r : p.val 0 = 0 := by simpa [equatorPlane] using congrArg Complex.re h0
          have h0i : p.val 1 = 0 := by simpa [equatorPlane] using congrArg Complex.im h0
          have := Test.sum_sq_of_norm_eq_one hp.1
          have h2 := congrArg (· ^ 2) h
          simp only [mul_pow] at h2
          rcases hσ with rfl | rfl <;>
            · rw [h0r, h0i] at this
              nlinarith [Test.two_mul_inv_sqrt_two_sq]
        have hband' : Test.band (bandCoord p.val) = p := band_bandCoord hp.1 hu
        have habs : |(bandCoord p.val).2| ≤ 1 := by
          have e := congrArg (fun x : ClosedBall 3 => x.val 2 ^ 2) hband'
          simp only [Test.band, ClosedBall.val_mk, Test.bandPoint_apply_two, div_pow] at e
          rw [Real.sq_sqrt (by positivity), div_eq_iff (by positivity)] at e
          have hh : p.val 2 ^ 2 = 1 / 2 := by
            have h2 := congrArg (· ^ 2) h
            simp only [mul_pow] at h2
            rcases hσ with rfl | rfl <;> nlinarith [Test.two_mul_inv_sqrt_two_sq]
          rw [hh] at e
          rw [← sq_le_one_iff_abs_le_one]
          linarith
        obtain ⟨z, hz⟩ : ∃ z, κ i z = (bandCoord p.val).1 := (κ i).surjective _
        refine hA (mem_iUnion.2 ⟨i, (z, (bandCoord p.val).2), abs_le.1 habs, ?_⟩)
        rw [hband i z _ (habs.trans one_le_two), hz, Prod.mk.eta, hband']
    refine ⟨fun ⟨hq, hA⟩ => ?_, fun ⟨hq, hA⟩ => ?_, fun j z t htI heq => ?_⟩
    · have hp := (hside i p (hR i p (Or.inl hq)) (Or.inl hq)).1 hq
      obtain ⟨hw1, hz⟩ := hstrict (Or.inl rfl) hp hA
      rw [show w (φ i p) = mfderiv (𝓡∂ 3) (𝓡∂ 3) (φ i) p (Test.ballFlow p) from hwp]
      refine hout hp.1 ?_
      rw [Test.mvfderiv_val_ballFlow, Test.inner_ambientFlow, hp.1, one_pow, mul_one]
      nlinarith
    · have hp := (hside i p (hR i p (Or.inr hq)) (Or.inr hq)).2 hq
      obtain ⟨hw1, hz⟩ := hstrict (Or.inr rfl) hp hA
      rw [show -w (φ i p) = mfderiv (𝓡∂ 3) (𝓡∂ 3) (φ i) p (-Test.ballFlow p) by
        rw [map_neg]; exact congrArg Neg.neg hwp]
      refine hout hp.1 ?_
      rw [map_neg, inner_neg_left, Test.mvfderiv_val_ballFlow, Test.inner_ambientFlow, hp.1,
        one_pow, mul_one]
      nlinarith
    · have ht2 : |t| ≤ 1 := abs_le.2 htI
      rw [hband j z t (ht2.trans one_le_two)] at heq
      obtain ⟨rfl, rfl⟩ := hφd heq
      refine ⟨Real.sqrt (1 + t ^ 2), by positivity, ?_⟩
      have hev : (fun s : ℝ => γ.collar j (z, s)) =ᶠ[𝓝 t]
          φ j ∘ fun s : ℝ => Test.band (κ j z, s) := by
        filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds
          (show |t| < 2 by linarith)] with s hs
        exact hband j z s (le_of_lt hs)
      have hd : (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (φ j ∘ fun s : ℝ => Test.band (κ j z, s)) t (1 : ℝ) : E3) =
          (mfderiv (𝓡∂ 3) (𝓡∂ 3) (φ j) (Test.band (κ j z, t))
            (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => Test.band (κ j z, s)) t (1 : ℝ)) : E3) :=
        DFunLike.congr_fun (mfderiv_comp t ((hφ j).contMDiff.mdifferentiableAt (by simp))
          (((Test.contMDiff_band.comp (contMDiff_const.prodMk contMDiff_id)) t).mdifferentiableAt
            (by simp))) (1 : ℝ)
      show (w (φ j (Test.band (κ j z, t))) : E3) = Real.sqrt (1 + t ^ 2) •
        (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => γ.collar j (z, s)) t (1 : ℝ) : E3)
      rw [hev.mfderiv_eq]
      refine hwp.trans (((congrArg (fun v : E3 => (mfderiv (𝓡∂ 3) (𝓡∂ 3) (φ j)
        (Test.band (κ j z, t)) v : E3)) (ballFlow_band (κ j z) ht2)).trans
          (map_smul _ _ _)).trans ?_)
      exact congrArg (fun v : E3 => Real.sqrt (1 + t ^ 2) • v) hd.symm

end Sutured
