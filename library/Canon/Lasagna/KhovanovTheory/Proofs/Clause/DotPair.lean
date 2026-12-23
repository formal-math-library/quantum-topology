/-
Flat discs with two dots in lasagna algebras.
-/
import Canon.Lasagna.KhovanovTheory.Proofs.Clause.Dot
import Canon.Lemmas.FloerAnalysis.HS.OutsideBands
import Canon.Lemmas.Lasagna.Cutting.ImageFrames
import Canon.Lemmas.Lasagna.Twist.Handle.SmoothField
import Canon.Lemmas.Lasagna.Twist.Shells.OfCollars
import Canon.Models.LasagnaBall.Radial

/-!
# A flat disc with two dots

A ball is a dot on a flat disc if it meets the disc in the image of the flat disc that the round
unknot bounds.  Let a surface be the flat disc with two dots, framed by positive multiples of `e₂`.
There is a smooth positive function, the norm near the outer circle, which scales `e₂` to the images
of `e₂` along the circles of both dots.  The disc that it frames can be cut along both dots, and up
to isotopy rel boundary the pieces are the given surface and two discs.  So in every lasagna algebra
the surface gives the label of one dot, if the other has the value of a disc for label: the disc may
be put back, and a disc with one dot gives the label of this dot, because the dot slides to the
centre, where the disc with it is the product over the unknot.

## Main results

* `FurtherNotions.FrobeniusReading.exists_disc_of_dots`: a disc which can be cut along two dots.
* `FurtherNotions.FrobeniusReading.of_evaluate_dot`: a disc with one dot.
* `FurtherNotions.FrobeniusReading.of_evaluate_eq_of_filled`: a disc with two dots, one of them filled.
-/

open scoped Manifold ContDiff Topology DirectSum
open Set Function Filter Metric Module

noncomputable section

namespace FurtherNotions.FrobeniusReading

open Lasagna Lasagna.DotSlide FurtherTheory.KhRTwoDot

universe v w

/-- **A smooth scale.**  There is a positive smooth function which is the norm near the unit sphere
and, along the unit circle of every ball, the third coordinate of the image of `e₂`. -/
theorem exists_scale {ι : Type} [Finite ι] (φ : ι → Ball (Manifold.Orientation.euclidean 4))
    (hd : Pairwise fun i j => Disjoint (φ i).image (φ j).image)
    (hφ : ∀ i, (φ i).image ⊆ ball 0 1)
    (hpos : ∀ i, ∀ p ∈ sphere (0 : Space) 1 ∩ (flatPlane : Set Space),
      0 < fderiv ℝ (φ i).toFun p planeNormal 2) :
    ∃ (r : ℝ) (ρ : Space → ℝ), 0 < r ∧ r < 1 ∧ (∀ i, (φ i).image ⊆ ball 0 r) ∧
      ContDiff ℝ ∞ ρ ∧ (∀ y, 0 < ρ y) ∧ (∀ y, r ≤ ‖y‖ → ρ y = ‖y‖) ∧
      ∀ i, ∀ p ∈ sphere (0 : Space) 1 ∩ (flatPlane : Set Space),
        ρ ((φ i).toFun p) = fderiv ℝ (φ i).toFun p planeNormal 2 := by
  have hcomp : ∀ i, IsClosed (φ i).image := fun i => (φ i).isCompact_image.isClosed
  obtain ⟨r, hr, hsub⟩ := exists_pos_lt_subset_ball one_pos (isClosed_iUnion_of_finite hcomp)
    (iUnion_subset hφ)
  have hφr : ∀ i, (φ i).image ⊆ ball 0 r := fun i => (subset_iUnion _ i).trans hsub
  set Γ : Set Space := sphere (0 : Space) 1 ∩ (flatPlane : Set Space)
  have hΓ : IsCompact Γ := (isCompact_sphere 0 1).inter_right
    (Submodule.closed_of_finiteDimensional flatPlane)
  have hΓc : Γ ⊆ closedBall (0 : Space) 1 := fun p hp => sphere_subset_closedBall hp.1
  let t : Space → Set ℝ := fun y => {c | 0 < c ∧ (r ≤ ‖y‖ → c = ‖y‖) ∧
    ∀ i, ∀ p ∈ Γ, (φ i).toFun p = y → c = fderiv ℝ (φ i).toFun p planeNormal 2}
  have htc : ∀ y, Convex ℝ (t y) := by
    intro y c hc c' hc' α β hα hβ hαβ
    have key : ∀ s : ℝ, c = s → c' = s → α • c + β • c' = s := by
      rintro s rfl rfl
      rw [← add_smul, hαβ, one_smul]
    exact ⟨convex_Ioi (0 : ℝ) hc.1 hc'.1 hα hβ hαβ, fun h => key _ (hc.2.1 h) (hc'.2.1 h),
      fun i p hp e => key _ (hc.2.2 i p hp e) (hc'.2.2 i p hp e)⟩
  have hK : IsClosed (⋃ i, (φ i).toFun '' Γ) := by
    refine isClosed_iUnion_of_finite fun i => ?_
    obtain ⟨U, -, hUb, hsm, -⟩ := (φ i).exists_open'
    exact (hΓ.image_of_continuousOn (hsm.continuousOn.mono (hΓc.trans hUb))).isClosed
  have hloc : ∀ y : Space, ∃ U ∈ 𝓝 y, ∃ g : Space → ℝ,
      ContMDiffOn 𝓘(ℝ, Space) 𝓘(ℝ, ℝ) ∞ g U ∧ ∀ z ∈ U, g z ∈ t z := by
    intro y
    by_cases hy : y ∈ ⋃ i, (φ i).toFun '' Γ
    · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hy
      obtain ⟨U, hU, hUb, hsm, hinj, hpres, -⟩ := (φ i).exists_open'
      have hsm' : ContDiffOn ℝ ∞ (φ i).toFun U := contMDiffOn_iff_contDiffOn.1 hsm
      have hbij : ∀ x ∈ U, Bijective (fderiv ℝ (φ i).toFun x) := fun x hx => by
        have hi : Injective (fderiv ℝ (φ i).toFun x) := (LinearMap.equivOfDetNeZero
          (fderiv ℝ (φ i).toFun x : Space →ₗ[ℝ] Space)
          (Manifold.Orientation.det_pos_of_preservesAt_euclidean (hpres x hx)).ne').injective
        exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩
      obtain ⟨hV, hf⟩ := Manifold.contDiffOn_invFunOn_of_bijective_fderiv hU hsm' hinj hbij
      set f : Space → Space := invFunOn (φ i).toFun U
      have hfφ : ∀ q ∈ U, f ((φ i).toFun q) = q := fun q hq => hinj.leftInvOn_invFunOn hq
      set g : Space → ℝ := fun z => fderiv ℝ (φ i).toFun (f z) planeNormal 2
      have hg : ContDiffOn ℝ ∞ g ((φ i).toFun '' U) := by
        have h1 : ContDiffOn ℝ ∞ (fun q => fderiv ℝ (φ i).toFun q planeNormal) U :=
          (hsm'.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
        have h2 := h1.comp hf fun z hz => invFunOn_mem hz
        exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.comp_contDiffOn h2
      have hpU : p ∈ U := hUb (hΓc hp)
      have hgp : 0 < g ((φ i).toFun p) := by
        simp only [g, hfφ p hpU]
        exact hpos i p hp
      have hpV : (φ i).toFun '' U ∈ 𝓝 ((φ i).toFun p) := hV.mem_nhds (mem_image_of_mem _ hpU)
      have hev : ∀ᶠ z in 𝓝 ((φ i).toFun p), 0 < g z :=
        (hg.continuousOn.continuousAt hpV).eventually (lt_mem_nhds hgp)
      have hpi : (φ i).toFun p ∈ (φ i).image := mem_image_of_mem _ (hΓc hp)
      have hoff : ∀ᶠ z in 𝓝 ((φ i).toFun p), ∀ j, j ≠ i → z ∉ (φ j).image :=
        eventually_all.2 fun j => by
          by_cases hj : j = i
          · exact Eventually.of_forall fun z h => absurd hj h
          · filter_upwards [(hcomp j).isOpen_compl.mem_nhds
              (disjoint_right.1 (hd hj) hpi)] with z hz _ using hz
      refine ⟨_, inter_mem (inter_mem hpV hev) (inter_mem hoff (isOpen_ball.mem_nhds (hφr i hpi))),
        g, (hg.mono (inter_subset_left.trans inter_subset_left)).contMDiffOn,
        fun z hz => ⟨hz.1.2, fun h => absurd (mem_ball_zero_iff.1 hz.2.2) (not_lt.2 h),
          fun j q hq e => ?_⟩⟩
      obtain rfl : j = i := by
        by_contra hj
        exact hz.2.1 j hj (e ▸ mem_image_of_mem _ (hΓc hq))
      simp only [g, ← e, hfφ q (hUb (hΓc hq))]
    · have hyK := hK.isOpen_compl.mem_nhds hy
      have hoff : ∀ z ∈ (⋃ i, (φ i).toFun '' Γ)ᶜ, ∀ j, ∀ q ∈ Γ, (φ j).toFun q ≠ z :=
        fun z hz j q hq e => hz (mem_iUnion.2 ⟨j, q, hq, e⟩)
      rcases lt_or_ge ‖y‖ r with hyr | hyr
      · refine ⟨_, inter_mem hyK (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hyr)), fun _ => 1,
          contMDiffOn_const, fun z hz => ?_⟩
        exact ⟨one_pos, fun h => absurd (mem_ball_zero_iff.1 hz.2) (not_lt.2 h),
          fun j q hq e => absurd e (hoff z hz.1 j q hq)⟩
      · refine ⟨_, inter_mem hyK (isOpen_ne.mem_nhds (norm_pos_iff.1 (hr.1.trans_le hyr))),
          fun z => ‖z‖, (contDiffOn_id.norm ℝ fun z hz => hz.2).contMDiffOn, fun z hz => ?_⟩
        exact ⟨norm_pos_iff.2 hz.2, fun _ => rfl,
          fun j q hq e => absurd e (hoff z hz.1 j q hq)⟩
  obtain ⟨ρ, hρ⟩ :=
    exists_contMDiffMap_forall_mem_convex_of_local (n := (⊤ : ℕ∞)) 𝓘(ℝ, Space) htc hloc
  exact ⟨r, ρ, hr.1, hr.2, hφr, ρ.contMDiff.contDiff, fun y => (hρ y).1, fun y => (hρ y).2.1,
    fun i p hp => (hρ _).2.2 i p hp rfl⟩

/-- The disc framed by a multiple of `e₂` which is `e₂` itself on the unit sphere. -/
theorem exists_scaledDisc {ρ : Space → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hpos : ∀ y, 0 < ρ y)
    (h1 : ∀ y, ‖y‖ = 1 → ρ y = 1) :
    ∃ W : Diagram (fun e : Empty => (e.elim : SphereLink)) roundUnknot,
      W.surface.carrier = flatDisc ∧ W.surface.frames = FlatDisc.discFrames ∧
      W.surface.normal =
        (fun y => (⟨y, ρ y • planeNormal⟩ : TangentBundle (𝓡 4) Space)) '' flatDisc := by
  obtain ⟨V, hVc, hVf, hVn⟩ := exists_flatDiscDiagram
  let M : Space → Space := fun y => ρ y • planeNormal
  have hM : ContDiff ℝ ∞ M := hρ.smul contDiff_const
  have hspan : ∀ q ∈ V.surface.frames,
      M q.1.proj ∉ Submodule.span ℝ ({q.1.snd, q.2.snd} : Set Space) := by
    rw [hVf]
    rintro _ ⟨z, u, v, -, -, rfl⟩ h
    have hle : Submodule.span ℝ ({FlatDisc.plane u, FlatDisc.plane v} : Set Space) ≤ flatPlane := by
      refine Submodule.span_le.2 ?_
      rintro _ (rfl | rfl) <;> exact mem_flatPlane.2 (by simp [FlatDisc.plane_apply])
    have h2 := (mem_flatPlane.1 (hle h)).1
    simp [M, planeNormal, (hpos _).ne'] at h2
  obtain ⟨S, hSc, hSb, hSf, hSn⟩ := V.surface.exists_field hM hspan
  obtain ⟨W, -, hW⟩ := V.exists_withSurface S hSc hSb hSf fun v hv hvb => by
    rw [hVn] at hv
    obtain ⟨s, rfl⟩ := hv
    rw [V.boundary_eq', iUnion_of_empty, union_empty] at hvb
    obtain ⟨p, -, hp⟩ := hvb
    have hn : ‖FlatDisc.disc s‖ = 1 :=
      (congrArg norm hp.symm).trans (mem_sphere_zero_iff_norm.1 p.2)
    rw [hSn]
    refine ⟨FlatDisc.disc s, V.surface.proj_mem_carrier_of_mem_normal
      (hVn ▸ mem_range_self s), Bundle.TotalSpace.ext rfl (heq_of_eq ?_)⟩
    show ρ (FlatDisc.disc s) • planeNormal = FlatDisc.normalVector
    rw [h1 _ hn, one_smul]
    rfl
  exact ⟨W, by rw [hW, hSc, hVc], by rw [hW, hSf, hVf], by rw [hW, hSn, hVc]⟩

/-- The tangent vectors of a surface in the plane lie in the plane. -/
theorem mem_flatPlane_of_mem_frames {S : Surface (𝓡 4) Space} (hS : S.carrier ⊆ flatPlane)
    {q : TangentBundle (𝓡 4) Space × TangentBundle (𝓡 4) Space} (hq : q ∈ S.frames) :
    fibreVec q.1 ∈ flatPlane ∧ fibreVec q.2 ∈ flatPlane := by
  obtain ⟨X, _, _, _, _, _, oX, i, -, hi, -, -, -, -, -, hc, -, hf, -⟩ :=
    S.exists_parametrization'
  rw [hf] at hq
  obtain ⟨s, b, -, rfl⟩ := hq
  have key : ∀ (k : Fin 4), (∀ y ∈ flatPlane, y k = 0) → ∀ v : TangentSpace (𝓡∂ 2) s,
      (show Space from mfderiv (𝓡∂ 2) (𝓡 4) i s v) k = 0 := by
    intro k hk v
    have e : (EuclideanSpace.proj (𝕜 := ℝ) k : Space →L[ℝ] ℝ) ∘ i = fun _ => 0 :=
      funext fun r => hk _ (hS (hc ▸ mem_range_self r))
    have h := mfderiv_comp s
      ((EuclideanSpace.proj (𝕜 := ℝ) k : Space →L[ℝ] ℝ).contMDiff.mdifferentiable
        (n := ∞) (by simp) (i s)) (hi.mdifferentiable (by simp) s)
    rw [e, mfderiv_const, mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h
    exact (congrArg (fun L : TangentSpace (𝓡∂ 2) s →L[ℝ] ℝ => L v) h).symm
  exact ⟨mem_flatPlane.2 ⟨key 2 (fun y hy => hy.1) _, key 3 (fun y hy => hy.2) _⟩,
    mem_flatPlane.2 ⟨key 2 (fun y hy => hy.1) _, key 3 (fun y hy => hy.2) _⟩⟩

/-- On a connected surface two fields off its tangent planes complete all positive bases to
positive bases of `ℝ⁴` if they complete one. -/
theorem isPartner_of_isPreconnected {S : Surface (𝓡 4) Space} {n m : Space → Space}
    (hn : ContinuousOn n S.carrier) (hm : ContinuousOn m S.carrier) (hc : IsPreconnected S.carrier)
    (hne : ∀ q ∈ S.frames, vol (fibreVec q.1) (fibreVec q.2) (n q.1.proj) (m q.1.proj) ≠ 0)
    {q₀ : TangentBundle (𝓡 4) Space × TangentBundle (𝓡 4) Space} (h₀ : q₀ ∈ S.frames)
    (hpos : 0 < vol (fibreVec q₀.1) (fibreVec q₀.2) (n q₀.1.proj) (m q₀.1.proj)) :
    S.IsPartner n m := by
  let D : TangentBundle (𝓡 4) Space × TangentBundle (𝓡 4) Space → ℝ := fun q =>
    vol (fibreVec q.1) (fibreVec q.2) (n q.1.proj) (m q.1.proj)
  let P : Space → Space → Prop := fun x y => ∀ q ∈ S.frames, ∀ q' ∈ S.frames,
    q.1.proj = x → q'.1.proj = y → 0 < D q * D q'
  have hrel : ∀ q ∈ S.frames, ∀ q' ∈ S.frames, q.1.proj = q'.1.proj → ∃ c > 0, D q' = c * D q := by
    intro q hq q' hq' e
    obtain ⟨α, β, γ, δ, hdet, e₁, e₂⟩ := S.frames_rel hq hq' e
    exact ⟨_, hdet, by simp only [D, e₁, e₂, ← e]; exact vol_change _ _ _ _ _ _ _ _⟩
  suffices h : ∀ x ∈ S.carrier, ∀ y ∈ S.carrier, P x y from fun q hq =>
    (mul_pos_iff_of_pos_left hpos).1 (h _ (S.proj_mem_carrier_of_mem_frames h₀).1 _
      (S.proj_mem_carrier_of_mem_frames hq).1 q₀ h₀ q hq rfl rfl)
  intro x hx y hy
  refine hc.induction₂ P (fun x hx => ?_) (fun x y z hx hy hz hxy hyz q hq q' hq' e e' => ?_)
    (fun x y _ _ h q hq q' hq' e e' => mul_comm (D q') (D q) ▸ h q' hq' q hq e' e) hx hy
  · obtain ⟨O, T₁, T₂, hO, h₁, h₂, hT⟩ := S.exists_local_frames hx
    have hxO : x ∈ S.carrier ∩ O := ⟨hx, mem_of_mem_nhds hO⟩
    have hcont : ContinuousOn (fun y => vol (T₁ y) (T₂ y) (n y) (m y)) (S.carrier ∩ O) :=
      continuousOn_vol h₁ h₂ (hn.mono inter_subset_left) (hm.mono inter_subset_left)
    have hx0 := hne _ (hT x hxO)
    have hev : ∀ᶠ y in 𝓝[S.carrier] x,
        0 < vol (T₁ x) (T₂ x) (n x) (m x) * vol (T₁ y) (T₂ y) (n y) (m y) := by
      rw [← nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds hO)]
      exact ((continuousOn_const.mul hcont) x hxO).eventually (lt_mem_nhds (mul_self_pos.2 hx0))
    filter_upwards [hev, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hO]
      with y hy hyS hyO q hq q' hq' e e'
    obtain ⟨c, hc, e₁⟩ := hrel _ (hT x hxO) q hq e.symm
    obtain ⟨c', hc', e₂⟩ := hrel _ (hT y ⟨hyS, hyO⟩) q' hq' e'.symm
    rw [e₁, e₂, mul_mul_mul_comm]
    exact mul_pos (mul_pos hc hc') hy
  · obtain ⟨O, T₁, T₂, hO, -, -, hT⟩ := S.exists_local_frames hy
    have hq₁ := hT y ⟨hy, mem_of_mem_nhds hO⟩
    have h₁ := hxy q hq _ hq₁ e rfl
    have h₂ := hyz _ hq₁ q' hq' rfl e'
    refine (mul_pos_iff_of_pos_left (mul_self_pos.2 (hne _ hq₁))).1 ?_
    exact lt_of_lt_of_eq (mul_pos h₁ h₂) (by ring)

/-- A closed connected set stays connected when a ball which meets it in the flat disc is taken out
of it. -/
theorem isPreconnected_sdiff_dot (φ : Ball (Manifold.Orientation.euclidean 4)) {S : Set Space}
    (hS : IsClosed S) (hp : IsPreconnected S)
    (hmeet : φ.toFun '' closedBall 0 1 ∩ S = φ.toFun '' flatDisc) :
    IsPreconnected (S \ φ.toFun '' ball 0 1) := by
  obtain ⟨U, -, hU, hsm, hinj, -⟩ := φ.exists_open'
  have hcont : ContinuousOn φ.toFun (closedBall 0 1) := hsm.continuousOn.mono hU
  have hflat : flatDisc ⊆ closedBall (0 : Space) 1 := fun y hy => (mem_flatDisc_iff.1 hy).1
  have hclosed : IsClosed (φ.toFun '' flatDisc) := by
    rw [← hmeet]
    exact ((isCompact_closedBall 0 1).image_of_continuousOn hcont).isClosed.inter hS
  refine FloerAnalysis.HS.isPreconnected_left_of_union (t := φ.toFun '' flatDisc)
    (hS.sdiff φ.isOpen_image_ball) hclosed ?_ ?_
  · convert hp using 1
    ext y
    constructor
    · rintro (hy | hy)
      exacts [hy.1, (hmeet.superset hy).2]
    · intro hy
      by_cases hyb : y ∈ φ.toFun '' ball 0 1
      · exact Or.inr (hmeet.subset ⟨image_mono ball_subset_closedBall hyb, hy⟩)
      · exact Or.inl ⟨hy, hyb⟩
  · convert (isPreconnected_range (f := circlePoint) (by unfold circlePoint; fun_prop)).image
      φ.toFun (hcont.mono ?_) using 1
    · ext y
      constructor
      · rintro ⟨⟨-, hyb⟩, z, hz, rfl⟩
        have hn : ‖z‖ = 1 := (mem_closedBall_zero_iff.1 (hflat hz)).eq_of_not_lt fun h =>
          hyb (mem_image_of_mem _ (mem_ball_zero_iff.2 h))
        obtain ⟨t, ht⟩ := exists_circlePoint_eq (mem_sphere_zero_iff_norm.2 hn)
          (mem_flatDisc_iff.1 hz).2
        exact ⟨z, ⟨t, ht⟩, rfl⟩
      · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
        obtain ⟨ht, htP⟩ := circlePoint_mem t
        have hz := mem_image_of_mem φ.toFun
          (mem_flatDisc_iff.2 ⟨sphere_subset_closedBall ht, htP⟩)
        exact ⟨⟨(hmeet.superset hz).2, φ.sphereMap_notMem_image_ball ⟨_, ht⟩⟩, hz⟩
    · rintro _ ⟨t, rfl⟩
      exact sphere_subset_closedBall (circlePoint_mem t).1

/-- The multiples of `e₂`. -/
theorem smul_planeNormal (c : ℝ) : c • planeNormal = EuclideanSpace.single 2 c := by
  ext i
  fin_cases i <;> simp [planeNormal]

/-- The determinant of two vectors with the last two unit vectors. -/
theorem vol_planeNormal (a b : Space) :
    vol a b planeNormal (EuclideanSpace.single 3 1) = a 0 * b 1 - a 1 * b 0 := by
  simp [vol_eq, planeNormal]

/-- A connected surface in the flat disc with the round unknot as output is oriented as the disc. -/
theorem frames_subset_discFrames {ι : Type} [Finite ι] {L : ι → SphereLink}
    {D : Diagram L roundUnknot} (hD : D.surface.carrier ⊆ flatDisc)
    (hc : IsPreconnected D.surface.carrier) : D.surface.frames ⊆ FlatDisc.discFrames := by
  have hP : D.surface.carrier ⊆ flatPlane := fun y hy => (mem_flatDisc_iff.1 (hD hy)).2
  let v : TangentBundle (𝓡 3) (sphere (0 : Space) 1) := ⟨Knot.SphereTube.greatCircle 0 0,
    (1 : ℝ) • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Knot.SphereTube.greatCircle 0) 0 (1 : ℝ)⟩
  obtain ⟨a, ha, hq⟩ := D.crosses_standard'.2.1 v ⟨0, 1, one_pos, rfl⟩
  have hpart : D.surface.IsPartner (fun _ => planeNormal) fun _ => EuclideanSpace.single 3 1 := by
    refine isPartner_of_isPreconnected continuousOn_const continuousOn_const hc (fun q hq h => ?_)
      hq ?_
    · obtain ⟨h1, h2⟩ := mem_flatPlane_of_mem_frames hP hq
      rw [vol_planeNormal] at h
      have hi := D.surface.independent_of_mem_frames hq
      have e0 := hi (fibreVec q.2 1) (-fibreVec q.1 1) (by
        ext i
        fin_cases i <;> simp [h1.1, h1.2, h2.1, h2.2] <;> linarith)
      have e1 := hi (fibreVec q.2 0) (-fibreVec q.1 0) (by
        ext i
        fin_cases i <;> simp [h1.1, h1.2, h2.1, h2.2] <;> linarith)
      refine one_ne_zero (hi 1 0 ?_).1
      ext i
      fin_cases i <;> simp [h1.1, h1.2, neg_eq_zero.1 e0.2, neg_eq_zero.1 e1.2]
    · have hv : ((v.proj : sphere (0 : Space) 1) : Space) = FlatDisc.plane !₂[1, 0] := by
        simpa using FlatDisc.coe_greatCircle_eq_plane 0
      have e₁ : fibreVec ⟨(v.proj : Space),
          mfderiv (𝓡 4) (𝓡 4) (id : Space → Space) v.proj a⟩ = a := by
        rw [mfderiv_id]
        rfl
      have e : vol (fibreVec ⟨(v.proj : Space),
            mfderiv (𝓡 4) (𝓡 4) (id : Space → Space) v.proj a⟩)
          (mfderiv (𝓡 3) (𝓡 4) ((↑) : sphere (0 : Space) 1 → Space)
            (Knot.SphereTube.greatCircle 0 0)
            ((1 : ℝ) • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Knot.SphereTube.greatCircle 0) 0 (1 : ℝ)))
          planeNormal (EuclideanSpace.single 3 1) = a 0 := by
        rw [e₁, FlatDisc.mfderiv_coe_greatCircle, vol_planeNormal]
        simp [FlatDisc.plane_apply]
      refine lt_of_lt_of_eq ?_ e.symm
      rw [hv] at ha
      simpa [FlatDisc.plane_apply, PiLp.inner_apply, Fin.sum_univ_four] using ha
  intro q hq
  obtain ⟨⟨y, a⟩, ⟨z, b⟩⟩ := q
  obtain rfl : z = y := D.surface.proj_snd_of_mem_frames hq
  have hy := mem_flatDisc_iff.1 (hD (D.surface.proj_mem_carrier_of_mem_frames hq).1)
  obtain ⟨h1, h2⟩ := mem_flatPlane_of_mem_frames hP hq
  have hdet := hpart _ hq
  rw [vol_planeNormal] at hdet
  have key : ∀ c ∈ flatPlane, FlatDisc.plane !₂[c 0, c 1] = c := fun c hc => by
    ext i
    fin_cases i <;> simp [FlatDisc.plane_apply, (mem_flatPlane.1 hc).1, (mem_flatPlane.1 hc).2]
  let a' : Space := a
  let b' : Space := b
  refine ⟨!₂[z 0, z 1], !₂[a' 0, a' 1], !₂[b' 0, b' 1], ?_, hdet, ?_⟩
  · rw [← FlatDisc.norm_plane, key z hy.2]
    exact mem_closedBall_zero_iff.1 hy.1
  · rw [key z hy.2, key a' h1, key b' h2]

/-- The framing of the round unknot at a ball is the image of `e₂`. -/
theorem tangentMap_coreField (φ : Ball (Manifold.Orientation.euclidean 4)) (t : ℝ) :
    tangentMap (𝓡 3) (𝓡 4) φ.sphereMap ((Knot.SphereTube.tube 0).coreField 1 0 t) =
      (⟨φ.toFun (circlePoint t), fderiv ℝ φ.toFun (circlePoint t) planeNormal⟩ :
        TangentBundle (𝓡 4) Space) := by
  have : Fact (finrank ℝ Space = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  rw [show tangentMap (𝓡 3) (𝓡 4) φ.sphereMap ((Knot.SphereTube.tube 0).coreField 1 0 t) =
      tangentMap (𝓡 4) (𝓡 4) φ.toFun (tangentMap (𝓡 3) (𝓡 4)
        ((↑) : sphere (0 : Space) 1 → Space) ((Knot.SphereTube.tube 0).coreField 1 0 t)) from
    tangentMap_comp_at _ (φ.mdifferentiableAt_toFun
      (sphere_subset_closedBall (((Knot.SphereTube.tube 0).coreField 1 0 t).proj).2))
      (((contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp)) _),
    FlatDisc.tangentMap_coe_coreField, tangentMap_space]
  have e : FlatDisc.plane !₂[Real.cos t, Real.sin t] = circlePoint t := by
    rw [FlatDisc.plane_apply]
    simp [circlePoint]
  rw [e]
  rfl

section Dots

variable {E : Diagram (fun _ : Bool => roundUnknot) roundUnknot}
  (hmeet : ∀ b, (E.ball b).toFun '' closedBall 0 1 ∩ flatDisc = (E.ball b).toFun '' flatDisc)
  (hcar : E.surface.carrier = flatDisc \ ⋃ b, (E.ball b).toFun '' ball 0 1)
  (hn : ∀ n ∈ E.surface.normal, ∃ a : ℝ, 0 < a ∧ n.snd = EuclideanSpace.single 2 a)

include hmeet hcar

/-- The disc with two dots is connected. -/
theorem isPreconnected_carrier : IsPreconnected E.surface.carrier := by
  have hflat : flatDisc = closedBall (0 : Space) 1 ∩ (flatPlane : Set Space) :=
    ext fun _ => mem_flatDisc_iff
  have hcl : IsClosed flatDisc := hflat ▸ isClosed_closedBall.inter
    (Submodule.closed_of_finiteDimensional flatPlane)
  have hpre : IsPreconnected flatDisc :=
    hflat ▸ ((convex_closedBall (0 : Space) 1).inter flatPlane.convex).isPreconnected
  have e : E.surface.carrier =
      (flatDisc \ (E.ball false).toFun '' ball 0 1) \ (E.ball true).toFun '' ball 0 1 := by
    rw [hcar, sdiff_sdiff]
    exact congrArg _ (iSup_bool_eq.trans (union_comm _ _))
  rw [e]
  refine isPreconnected_sdiff_dot _ (hcl.sdiff (E.ball false).isOpen_image_ball)
    (isPreconnected_sdiff_dot _ hcl hpre (hmeet false)) ?_
  rw [← hmeet true]
  ext y
  refine ⟨fun hy => ⟨hy.1, hy.2.1⟩, fun hy => ⟨hy.1, hy.2, fun h => ?_⟩⟩
  exact disjoint_left.1 (E.disjoint' (by decide : true ≠ false)) hy.1
    (image_mono ball_subset_closedBall h)

include hn

/-- **The disc under two dots.**  There is a disc without balls, framed by multiples of `e₂` and
near the unit sphere by the norm times `e₂`, which crosses the balls along the round unknot. -/
theorem exists_disc_of_dots :
    ∃ (r : ℝ) (ρ : Space → ℝ) (W : Diagram (fun e : Empty => (e.elim : SphereLink)) roundUnknot),
      0 < r ∧ r < 1 ∧ Continuous ρ ∧ (∀ y, 0 < ρ y) ∧ (∀ y, r ≤ ‖y‖ → ρ y = ‖y‖) ∧
      W.surface.carrier = flatDisc ∧ W.surface.frames = FlatDisc.discFrames ∧
      W.surface.normal =
        (fun y => (⟨y, ρ y • planeNormal⟩ : TangentBundle (𝓡 4) Space)) '' flatDisc ∧
      ∀ b, W.surface.Crosses (E.ball b) roundUnknot := by
  have hfr : ∀ b, ∀ p ∈ sphere (0 : Space) 1 ∩ (flatPlane : Set Space), ∃ a : ℝ, 0 < a ∧
      fderiv ℝ (E.ball b).toFun p planeNormal = EuclideanSpace.single 2 a := by
    rintro b p ⟨hp, hpP⟩
    obtain ⟨t, rfl⟩ := exists_circlePoint_eq hp hpP
    exact hn _ (tangentMap_coreField (E.ball b) t ▸
      (E.crosses' b).2.2 (mem_image_of_mem _ (mem_range_self t)))
  obtain ⟨r, ρ, hr, hr1, -, hρ, hρ0, hρr, hρb⟩ := exists_scale E.ball E.disjoint' E.image_subset'
    fun b p hp => by
      obtain ⟨a, ha, e⟩ := hfr b p hp
      rw [e]
      simpa using ha
  obtain ⟨W, hWc, hWf, hWn⟩ := exists_scaledDisc hρ hρ0 fun y hy => by
    rw [hρr y (hy ▸ hr1.le), hy]
  refine ⟨r, ρ, W, hr, hr1, hρ.continuous, hρ0, hρr, hWc, hWf, hWn, fun b => ?_⟩
  obtain ⟨h1, h2, -⟩ := E.crosses' b
  have hsub : E.surface.carrier ⊆ flatDisc := hcar ▸ sdiff_subset
  refine ⟨?_, fun v hv => ?_, ?_⟩
  · rw [← h1, hWc]
    refine subset_antisymm ?_ (inter_subset_inter_left _ hsub)
    rintro _ ⟨hy, p, rfl⟩
    refine ⟨hcar ▸ ⟨hy, fun h => ?_⟩, p, rfl⟩
    obtain ⟨c, hc⟩ := mem_iUnion.1 h
    by_cases hbc : b = c
    · exact (E.ball b).sphereMap_notMem_image_ball p (hbc ▸ hc)
    · exact disjoint_left.1 (E.disjoint' hbc)
        (mem_image_of_mem _ (sphere_subset_closedBall p.2)) (image_mono ball_subset_closedBall hc)
  · obtain ⟨a, ha, hq⟩ := h2 v hv
    exact ⟨a, ha, hWf ▸ frames_subset_discFrames hsub (isPreconnected_carrier hmeet hcar) hq⟩
  · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    obtain ⟨a, ha, e⟩ := hfr b _ (circlePoint_mem t)
    rw [tangentMap_coreField, hWn]
    have hy := mem_image_of_mem (E.ball b).toFun (mem_flatDisc_iff.2
      ⟨sphere_subset_closedBall (circlePoint_mem t).1, (circlePoint_mem t).2⟩)
    refine ⟨_, ((hmeet b).superset hy).2, Bundle.TotalSpace.ext rfl (heq_of_eq ?_)⟩
    show ρ ((E.ball b).toFun (circlePoint t)) • planeNormal =
      fderiv ℝ (E.ball b).toFun (circlePoint t) planeNormal
    rw [hρb b _ (circlePoint_mem t), e, smul_planeNormal]
    simp

end Dots

/-- **The cylinder in the disc.**  A radial diagram of the round unknot is a disc, framed by the
norm times `e₂` off the inner ball, dotted with this ball. -/
theorem exists_isDottedOn_of_isRadial {r : ℝ} {ρ : Space → ℝ} (hρ : ∀ y, r ≤ ‖y‖ → ρ y = ‖y‖)
    {W : Diagram (fun e : Empty => (e.elim : SphereLink)) roundUnknot}
    (hWc : W.surface.carrier = flatDisc) (hWf : W.surface.frames = FlatDisc.discFrames)
    (hWn : W.surface.normal =
      (fun y => (⟨y, ρ y • planeNormal⟩ : TangentBundle (𝓡 4) Space)) '' flatDisc)
    {R : Diagram (fun _ : Unit => roundUnknot) roundUnknot} (hR : R.IsRadial)
    (hRb : ∀ q ∈ closedBall (0 : Space) 1, (R.ball ()).toFun q = r • q) :
    ∃ R' : Diagram (fun c : Option Empty => c.elim roundUnknot fun e => e.elim) roundUnknot,
      W.IsDottedOn R' ∧ R'.ball none = R.ball () ∧ R'.surface = R.surface := by
  obtain ⟨r', hst, hb⟩ := hR.exists_isStraight
  obtain rfl : r' = r := by
    have hz : (EuclideanSpace.single 0 1 : Space) ∈ closedBall (0 : Space) 1 := by simp
    have h := congrArg (fun y : Space => y 0) ((hb _ hz).symm.trans (hRb _ hz))
    simpa using h
  have hr := hst.pos
  set b := R.ball ()
  have hball : ∀ y, y ∈ b.toFun '' ball 0 1 ↔ ‖y‖ < r' := by
    intro y
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [hb z (ball_subset_closedBall hz), norm_smul, Real.norm_of_nonneg hr.le]
      exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.1 hz)
    · intro hy
      have hz : r'⁻¹ • y ∈ ball (0 : Space) 1 := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_pos.2 hr).le,
          inv_mul_lt_iff₀ hr, mul_one]
        exact hy
      refine ⟨_, hz, ?_⟩
      rw [hb _ (ball_subset_closedBall hz), smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hge : R.surface.carrier ⊆ {y | r' ≤ ‖y‖} := fun y hy =>
    not_lt.1 fun h => notMem_image_ball hy () ((hball y).2 h)
  obtain ⟨R', hR'b, hR'S⟩ := R.exists_rename
    (L' := fun c : Option Empty => c.elim roundUnknot fun e => e.elim)
    (Equiv.ofUnique (Option Empty) Unit) (by rintro (_ | e) <;> first | rfl | exact e.elim)
  have hR'n : R'.ball none = b := hR'b none
  refine ⟨R', ⟨fun e => e.elim, ?_, ?_, ?_, ?_⟩, hR'n, hR'S⟩
  · rw [hR'n, hWc]
    ext y
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hy⟩
      rw [hb z hz] at hy
      exact ⟨z, mem_flatDisc_iff.2 ⟨hz,
        (flatPlane.smul_mem_iff hr.ne').1 (mem_flatDisc_iff.1 hy).2⟩, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨hzc, hzP⟩ := mem_flatDisc_iff.1 hz
      refine ⟨mem_image_of_mem _ hzc, mem_flatDisc_iff.2 ⟨?_, ?_⟩⟩
      · exact ball_subset_closedBall (R.image_subset' () (mem_image_of_mem _ hzc))
      · rw [hb z hzc]
        exact flatPlane.smul_mem _ hzP
  · rw [hR'n, hR'S, ← inter_eq_left.2 hge, hst.carrier_inter, cone_roundUnknot hr, hWc]
    ext y
    simp only [Set.mem_sdiff, mem_inter_iff, mem_ofPred_eq, hball, not_lt]
  · have h := hst.frames_inter
    rw [inter_eq_left.2 (show R.surface.frames ⊆ {w | r' ≤ ‖w.1.proj‖} from
        fun q hq => hge (R.surface.proj_mem_carrier_of_mem_frames hq).1),
      coneFrames_roundUnknot hr] at h
    rw [hR'n, hR'S, h, hWf]
    ext q
    simp only [mem_ofPred_eq, hball, not_lt]
  · have h := hst.normal_inter
    rw [inter_eq_left.2 (show R.surface.normal ⊆ {w | r' ≤ ‖w.proj‖} from
        fun v hv => hge (R.surface.proj_mem_carrier_of_mem_normal hv)),
      coneFraming_roundUnknot hr] at h
    rw [hR'n, hR'S, h, hWn]
    ext v
    constructor
    · rintro ⟨y, ⟨hy, hry⟩, rfl⟩
      exact ⟨⟨y, hy, by simp only [hρ y hry]⟩, by rw [hball]; exact not_lt.2 hry⟩
    · rintro ⟨⟨y, hy, rfl⟩, hv⟩
      rw [hball, not_lt] at hv
      exact ⟨y, ⟨hy, hv⟩, by simp only [hρ y hv]⟩

/-- Two diagrams in the plane with the same balls and the same oriented surface, both framed by
positive multiples of `e₂`, are isotopic rel boundary. -/
theorem isIsotopicRel_of_flat {ι : Type} [Finite ι] {L : ι → SphereLink} {T : SphereLink}
    {D D' : Diagram (fun b : Option ι => b.elim roundUnknot L) T}
    (hb : ∀ b, EqOn (D.ball b).toFun (D'.ball b).toFun (closedBall 0 1))
    (hc : D.surface.carrier = D'.surface.carrier) (hf : D.surface.frames = D'.surface.frames)
    (hP : D.surface.carrier ⊆ flatPlane)
    (hn : ∀ v ∈ D.surface.normal, ∃ a : ℝ, 0 < a ∧ v.snd = EuclideanSpace.single 2 a)
    (hn' : ∀ v ∈ D'.surface.normal, ∃ a : ℝ, 0 < a ∧ v.snd = EuclideanSpace.single 2 a) :
    D.IsIsotopicRel D' := by
  obtain ⟨M, hM, hMp, hMn, -⟩ := D.surface.exists_continuousOn_field
  obtain ⟨M', hM', hMp', hMn', -⟩ := D'.surface.exists_continuousOn_field
  rw [← hc] at hM' hMp' hMn'
  let w : Space → Space := fun x => (M x).2
  let w' : Space → Space := fun x => (M' x).2
  have hsnd := (contMDiff_snd_tangentBundle_modelSpace Space (𝓡 4) (n := ∞)).continuous
  have hw : ContinuousOn w D.surface.carrier := hsnd.comp_continuousOn hM
  have hw' : ContinuousOn w' D.surface.carrier := hsnd.comp_continuousOn hM'
  have hmem : ∀ x ∈ D.surface.carrier, (⟨x, w x⟩ : TangentBundle (𝓡 4) Space) ∈ D.surface.normal :=
    fun x hx => by
      rw [show (⟨x, w x⟩ : TangentBundle (𝓡 4) Space) = M x from
        Bundle.TotalSpace.ext (hMp x hx).symm HEq.rfl, hMn]
      exact mem_image_of_mem M hx
  have hmem' : ∀ x ∈ D.surface.carrier,
      (⟨x, w' x⟩ : TangentBundle (𝓡 4) Space) ∈ D'.surface.normal := fun x hx => by
    rw [show (⟨x, w' x⟩ : TangentBundle (𝓡 4) Space) = M' x from
      Bundle.TotalSpace.ext (hMp' x hx).symm HEq.rfl, hMn']
    exact mem_image_of_mem M' hx
  refine D.isIsotopicRel_of_homotopy D' (fun b p hp => hb b hp) hc hf
    (fun t x => (1 - t) • w x + t • w' x) ?_ (fun t ht q hq h => ?_) (fun t ht x hx => ?_) ?_ ?_
  · have h2 : MapsTo Prod.snd (Icc (0 : ℝ) 1 ×ˢ D.surface.carrier) D.surface.carrier :=
      fun q hq => hq.2
    exact ((continuous_const.sub continuous_fst).continuousOn.smul
      (hw.comp continuous_snd.continuousOn h2)).add
        (continuous_fst.continuousOn.smul (hw'.comp continuous_snd.continuousOn h2))
  · have hx := (D.surface.proj_mem_carrier_of_mem_frames hq).1
    obtain ⟨h1, h2⟩ := mem_flatPlane_of_mem_frames hP hq
    have hle : Submodule.span ℝ ({q.1.snd, q.2.snd} : Set Space) ≤ flatPlane :=
      Submodule.span_le.2 (by rintro _ (rfl | rfl) <;> assumption)
    obtain ⟨a, ha, e⟩ := hn _ (hmem _ hx)
    obtain ⟨a', ha', e'⟩ := hn' _ (hmem' _ hx)
    have h := (mem_flatPlane.1 (hle h)).1
    rw [show w q.1.proj = EuclideanSpace.single 2 a from e,
      show w' q.1.proj = EuclideanSpace.single 2 a' from e'] at h
    simp at h
    rcases ht.1.eq_or_lt with rfl | ht0
    · simp at h
      exact ha.ne' h
    · nlinarith [mul_pos ht0 ha', mul_nonneg (sub_nonneg.2 ht.2) ha.le]
  · obtain ⟨u, hu, hu'⟩ := exists_normal_of_mem_boundary hb hx
    have hxC := D.surface.proj_mem_carrier_of_mem_normal hu
    have e : w x = u := eq_of_heq (Bundle.TotalSpace.mk.inj (normal_unique (hmem x hxC) hu rfl)).2
    have e' : w' x = u :=
      eq_of_heq (Bundle.TotalSpace.mk.inj (normal_unique (hmem' x hxC) hu' rfl)).2
    simp only [e, e']
    module
  · have e : ∀ u u' : Space, u = (1 - 0 : ℝ) • u + (0 : ℝ) • u' := fun u u' => by module
    rw [hMn]
    exact image_congr fun x hx => Bundle.TotalSpace.ext (hMp x hx) (heq_of_eq (e _ _))
  · have e : ∀ u u' : Space, u' = (1 - 1 : ℝ) • u + (1 : ℝ) • u' := fun u u' => by module
    rw [hMn']
    exact image_congr fun x hx => Bundle.TotalSpace.ext (hMp' x hx) (heq_of_eq (e _ _))

section Values

variable {E : Diagram (fun _ : Bool => roundUnknot) roundUnknot}
  (hmeet : ∀ b, (E.ball b).toFun '' closedBall 0 1 ∩ flatDisc = (E.ball b).toFun '' flatDisc)
  (hcar : E.surface.carrier = flatDisc \ ⋃ b, (E.ball b).toFun '' ball 0 1)
  (hn : ∀ n ∈ E.surface.normal, ∃ a : ℝ, 0 < a ∧ n.snd = EuclideanSpace.single 2 a)

include hmeet hcar hn in
/-- **A disc with two dots, cut at both.**  It arises, up to isotopy rel boundary, from a disc with
one dot by taking out a ball with a disc. -/
theorem exists_cut_of_dots (b : Bool) :
    ∃ (r : ℝ) (ρ : Space → ℝ) (W : Diagram (fun e : Empty => (e.elim : SphereLink)) roundUnknot)
      (D₁ : Diagram (fun c : Option Empty => c.elim roundUnknot fun e => e.elim) roundUnknot)
      (D₀ : Diagram (fun e : Empty => (e.elim : SphereLink)) roundUnknot)
      (D₂ E' : Diagram (fun c : Option (Option Empty) =>
        c.elim roundUnknot fun i : Option Empty => i.elim roundUnknot fun e => e.elim) roundUnknot),
      0 < r ∧ r < 1 ∧ (∀ y, r ≤ ‖y‖ → ρ y = ‖y‖) ∧ W.surface.carrier = flatDisc ∧
      W.surface.frames = FlatDisc.discFrames ∧
      W.surface.normal =
        (fun y => (⟨y, ρ y • planeNormal⟩ : TangentBundle (𝓡 4) Space)) '' flatDisc ∧
      W.IsDottedOn D₁ ∧ D₀.surface.carrier = flatDisc ∧
      IsInsertion D₀ D₂.ball D₂.surface (Sum.elim (fun e : Empty => e.elim) D₁.ball) D₁.surface ∧
      E'.ball none = E.ball (!b) ∧ E'.ball (some none) = E.ball b ∧ E'.surface = E.surface ∧
      E'.IsIsotopicRel D₂ := by
  obtain ⟨r, ρ, W, hr, hr1, -, hρ0, hρr, hWc, hWf, hWn, hcross⟩ := exists_disc_of_dots hmeet hcar hn
  have hdis : Disjoint (E.ball b).image (E.ball !b).image := E.disjoint' (by cases b <;> decide)
  obtain ⟨D₁, hD₁, hD₁b, -⟩ := W.exists_isDottedOn_of_crosses (E.ball b)
    (fun y hy => ⟨E.image_subset' b hy, fun h => (mem_iUnion.1 h).elim fun e => e.elim⟩)
    (hWc ▸ hmeet b) (hcross b)
  have hX : D₁.surface.Crosses (E.ball !b) roundUnknot :=
    crosses_of_cut hD₁.carrier hD₁.frames hD₁.normal (fun _ _ => rfl) (fun p h =>
      disjoint_right.1 hdis (mem_image_of_mem _ (sphere_subset_closedBall p.2))
        (image_mono ball_subset_closedBall (hD₁b ▸ h))) (hcross !b)
  obtain ⟨D₀, D₂, hins, hD₂n, hD₂s, hD₂c, hD₂f, hD₂N, hD₀, -, -⟩ :=
    D₁.exists_insertion_of_crosses_outer (E.ball !b) roundUnknot (E.image_subset' _)
      (by rintro (_ | e); exacts [hD₁b ▸ hdis, e.elim]) hX
  let e : Option (Option Empty) ≃ Bool :=
    { toFun := fun c => c.elim (!b) fun _ => b
      invFun := fun c => if c = b then some none else none
      left_inv := by rintro (_ | _ | e) <;> cases b <;> first | rfl | exact e.elim
      right_inv := by intro c; cases b <;> cases c <;> rfl }
  obtain ⟨E', hE'b, hE'S⟩ := E.exists_rename (L' := fun c : Option (Option Empty) =>
    c.elim roundUnknot fun i : Option Empty => i.elim roundUnknot fun e => e.elim) e
    (by rintro (_ | _ | e) <;> first | rfl | exact e.elim)
  refine ⟨r, ρ, W, D₁, D₀, D₂, E', hr, hr1, hρr, hWc, hWf, hWn, hD₁, ?_, hins, hE'b none,
    hE'b (some none), hE'S, ?_⟩
  · obtain ⟨O, -, hO, -, hinj, -⟩ := (E.ball !b).exists_open'
    have hflat : flatDisc ⊆ closedBall (0 : Space) 1 := fun y hy => (mem_flatDisc_iff.1 hy).1
    refine ((hinj.mono hO).image_eq_image_iff D₀.carrier_subset' hflat).1 (hD₀.trans ?_)
    rw [← hmeet, hD₁.carrier, hD₁b, hWc]
    ext y
    exact ⟨fun hy => ⟨hy.2, hy.1.1⟩, fun hy => ⟨⟨hy.2, fun h => disjoint_right.1 hdis hy.1
      (image_mono ball_subset_closedBall h)⟩, hy.1⟩⟩
  · have hcar' : E.surface.carrier =
        (flatDisc \ (E.ball b).toFun '' ball 0 1) \ (E.ball !b).toFun '' ball 0 1 := by
      rw [hcar, sdiff_sdiff]
      refine congrArg _ (iSup_bool_eq.trans ?_)
      cases b
      exacts [union_comm _ _, rfl]
    have hc : E'.surface.carrier = D₂.surface.carrier := by
      rw [hE'S, hcar', hD₂c, hD₁.carrier, hWc, hD₁b]
    have hsub : E'.surface.carrier ⊆ flatDisc := by
      rw [hE'S, hcar]
      exact sdiff_subset
    have hfsub : E'.surface.frames ⊆ D₂.surface.frames := by
      intro q hq
      have hx := (hc ▸ E'.surface.proj_mem_carrier_of_mem_frames hq).1
      rw [hD₂c, hD₁.carrier] at hx
      rw [hD₂f, hD₁.frames, hWf]
      exact ⟨⟨frames_subset_discFrames hsub (hE'S ▸ isPreconnected_carrier hmeet hcar) hq, hx.1.2⟩,
        hx.2⟩
    refine isIsotopicRel_of_flat ?_ hc (hfsub.antisymm fun q hq => ?_)
      (fun y hy => (mem_flatDisc_iff.1 (hsub hy)).2) (hE'S ▸ hn) fun v hv => ?_
    · rintro (_ | _ | e)
      · rw [hE'b, hD₂n]
        exact eqOn_refl _ _
      · rw [hE'b, hD₂s, hD₁b]
        exact eqOn_refl _ _
      · exact e.elim
    · have h := E'.surface.mem_frames_image D₂.surface (f := id) (by simpa [tangentMap_id]) hq
        (by rw [image_id, hc]; exact (D₂.surface.proj_mem_carrier_of_mem_frames hq).1)
      simpa [tangentMap_id] using h
    · rw [hD₂N, hD₁.normal, hWn] at hv
      obtain ⟨⟨⟨y, -, rfl⟩, -⟩, -⟩ := hv
      exact ⟨ρ y, hρ0 y, smul_planeNormal _⟩

variable {R : Type} [CommRing R] {N : ℕ} (A : Theory.{0} R N)

/-- A disc with one dot gives the label of the dot. -/
theorem of_evaluate_dot {r : ℝ} (hr : 0 < r) (hr1 : r < 1) {ρ : Space → ℝ}
    (hρ : ∀ y, r ≤ ‖y‖ → ρ y = ‖y‖)
    {W : Diagram (fun e : Empty => (e.elim : SphereLink)) roundUnknot}
    (hWc : W.surface.carrier = flatDisc) (hWf : W.surface.frames = FlatDisc.discFrames)
    (hWn : W.surface.normal =
      (fun y => (⟨y, ρ y • planeNormal⟩ : TangentBundle (𝓡 4) Space)) '' flatDisc)
    {D : Diagram (fun c : Option Empty => c.elim roundUnknot fun e => e.elim) roundUnknot}
    (hD : W.IsDottedOn D) {p : ℤ × ℤ} (x : A.space roundUnknot p) :
    letI := optionOrder Empty
    DirectSum.of (fun q => A.space roundUnknot q)
        (D.surface.degree N fun c : Option Empty => c.elim p fun e => e.elim)
        (A.evaluate D (fun c : Option Empty => c.elim p fun e => e.elim) fun c => match c with
          | none => x
          | some e => e.elim) =
      DirectSum.of (fun q => A.space roundUnknot q) p x := by
  let := optionOrder Empty
  obtain ⟨C, hC, hCb⟩ := Diagram.exists_isRadial roundUnknot hr hr1
  obtain ⟨C', hC', hC'b, hC'S⟩ := exists_isDottedOn_of_isRadial hρ hWc hWf hWn hC hCb
  have hsub : ball (0 : Space) 1 ∩ (flatPlane : Set Space) ⊆
      W.surface.carrier \ W.surface.boundary := by
    rintro y ⟨hy, hyP⟩
    refine ⟨hWc.symm ▸ mem_flatDisc_iff.2 ⟨ball_subset_closedBall hy, hyP⟩, ?_⟩
    rw [W.boundary_eq', iUnion_of_empty, union_empty]
    rintro ⟨q, -, rfl⟩
    rw [mem_ball_zero_iff, show ‖Ball.standard.sphereMap q‖ = 1 from
      mem_sphere_zero_iff_norm.1 q.2] at hy
    exact lt_irrefl _ hy
  have hcentre : ∀ {G : Diagram (fun c : Option Empty => c.elim roundUnknot fun e => e.elim)
      roundUnknot}, W.IsDottedOn G →
      (G.ball none).toFun 0 ∈ ball (0 : Space) 1 ∩ (flatPlane : Set Space) := fun {G} hG =>
    ⟨G.image_subset' none (mem_image_of_mem _ (mem_closedBall_self zero_le_one)),
      (mem_flatDisc_iff.1 (hWc.subset (centre_mem hG).1)).2⟩
  refine (A.of_evaluate_eq_of_slide hC' hD
    ((convex_ball (0 : Space) 1).inter flatPlane.convex).isPreconnected hsub (hcentre hC')
    (hcentre hD) _ _).trans (Eq.trans ?_ (A.evaluate_radial' C hC p x))
  let e : Unit ≃ Option Empty :=
    { toFun := fun _ => none
      invFun := fun _ => ()
      left_inv := fun _ => rfl
      right_inv := by rintro (_ | e) <;> first | rfl | exact e.elim }
  refine (A.of_evaluate_eq_of_renamed C C' e (fun i z _ => congrArg (fun b => b.toFun z) hC'b)
    ⟨by rw [hC'S], by rw [hC'S], by rw [hC'S]⟩ (fun _ => rfl) (d := fun _ => p) (fun _ => rfl)
    (v := fun _ => x) (fun _ => HEq.rfl)).trans ?_
  rw [koszulSign_of_subsingleton, Units.val_one, one_smul]

/-- The value of a diagram depends on a label as an element of all bidegrees together. -/
theorem of_evaluate_congr {κ : Type} [Fintype κ] [LinearOrder (Option κ)] {K T : SphereLink}
    {L : κ → SphereLink} (G : Diagram (fun c : Option κ => c.elim K L) T) {P P' : ℤ × ℤ}
    {u : A.space K P} {u' : A.space K P'}
    (h : DirectSum.of (fun q => A.space K q) P u = DirectSum.of (fun q => A.space K q) P' u')
    {d : κ → ℤ × ℤ} (v : ∀ i, A.space (L i) (d i)) :
    DirectSum.of (fun q => A.space T q) (G.surface.degree N fun c : Option κ => c.elim P d)
        (A.evaluate G (fun c : Option κ => c.elim P d) fun c => match c with
          | none => u
          | some i => v i) =
      DirectSum.of (fun q => A.space T q) (G.surface.degree N fun c : Option κ => c.elim P' d)
        (A.evaluate G (fun c : Option κ => c.elim P' d) fun c => match c with
          | none => u'
          | some i => v i) := by
  by_cases hP : P = P'
  · subst hP
    rw [DirectSum.of_injective (β := fun q => A.space K q) _ h]
  · have h0 : u = 0 := by
      have e := congrArg (fun z => z P) h
      simpa only [DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ hP] using e
    have h0' : u' = 0 := by
      have e := congrArg (fun z => z P') h
      simpa only [DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hP), eq_comm] using e
    subst h0 h0'
    rw [(A.evaluate G _).map_coord_zero none rfl, (A.evaluate G _).map_coord_zero none rfl,
      map_zero, map_zero]

include hmeet hcar hn in
/-- **The unit of the product.**  A flat disc with two dots, framed by positive multiples of `e₂`,
gives the label of one dot if the other is labelled by the value of a disc. -/
theorem of_evaluate_eq_of_filled
    {V : Diagram (fun e : Empty => (e.elim : SphereLink)) roundUnknot}
    (hV : V.surface.carrier = flatDisc) (b : Bool) {d : Bool → ℤ × ℤ} (hd : Even (d b).1)
    (x : ∀ c, A.space roundUnknot (d c))
    (hx : DirectSum.of (fun q => A.space roundUnknot q) (d !b) (x !b) =
      DirectSum.of (fun q => A.space roundUnknot q) (V.surface.degree N fun e : Empty => e.elim)
        (A.evaluate V (fun e : Empty => e.elim) fun e => e.elim)) :
    DirectSum.of (fun q => A.space roundUnknot q) (E.surface.degree N d) (A.evaluate E d x) =
      DirectSum.of (fun q => A.space roundUnknot q) (d b) (x b) := by
  obtain ⟨r, ρ, W, D₁, D₀, D₂, E', hr, hr1, hρ, hWc, hWf, hWn, hD₁, hD₀, hins, hE'n, hE's, hE'S,
    hiso⟩ := exists_cut_of_dots hmeet hcar hn b
  let := optionOrder Empty
  let := optionOrder (Option Empty)
  obtain ⟨V₀, hV₀c, hV₀f, hV₀n⟩ := exists_flatDiscDiagram
  have hdisc := hx.trans ((of_evaluate_eq_of_flatDisc A hV hV₀c hV₀f hV₀n).trans
    (of_evaluate_eq_of_flatDisc A hD₀ hV₀c hV₀f hV₀n).symm)
  let e : Option (Option Empty) ≃ Bool :=
    { toFun := fun c => c.elim (!b) fun _ => b
      invFun := fun c => if c = b then some none else none
      left_inv := by rintro (_ | _ | e) <;> cases b <;> first | rfl | exact e.elim
      right_inv := by intro c; cases b <;> cases c <;> rfl }
  let v : ∀ c : Option Empty, A.space (c.elim roundUnknot fun e => e.elim)
      (c.elim (d b) fun e => e.elim) := fun c => match c with
    | none => x b
    | some e => e.elim
  have h1 := of_evaluate_dot A hr hr1 hρ hWc hWf hWn hD₁ (x b)
  have h2 := A.of_evaluate_eq_of_insertion_outer D₀ D₂ D₁ hins _ v
  have h3 := of_evaluate_congr A D₂ hdisc v
  let d₂ : Option (Option Empty) → ℤ × ℤ := fun c =>
    c.elim (d !b) fun i => i.elim (d b) fun e => e.elim
  let v₂ : ∀ c : Option (Option Empty), A.space (c.elim roundUnknot fun i : Option Empty =>
      i.elim roundUnknot fun e => e.elim) (d₂ c) := fun c => match c with
    | none => x !b
    | some i => v i
  have h4 := A.evaluate_isotopic' E' D₂ hiso d₂ v₂
  have h5 := A.of_evaluate_eq_of_renamed E' E e (d := d₂) (d' := d) (v := v₂) (v' := x)
    (by
      rintro (_ | _ | e)
      exacts [hE'n ▸ eqOn_refl _ _, hE's ▸ eqOn_refl _ _, e.elim])
    ⟨by rw [hE'S], by rw [hE'S], by rw [hE'S]⟩
    (by rintro (_ | _ | e) <;> first | rfl | exact e.elim)
    (by rintro (_ | _ | e) <;> first | rfl | exact e.elim)
    (by rintro (_ | _ | e) <;> first | exact HEq.rfl | exact e.elim)
  rw [koszulSign_eq_one, Units.val_one, one_smul] at h5
  · exact h5.trans (h4.symm.trans (Eq.trans
      (congrArg _ (congrArg _ (funext (by rintro (_ | i) <;> rfl)))) (h3.trans (h2.symm.trans h1))))
  · rintro (_ | _ | e) (_ | _ | e') h -
    exacts [absurd h (lt_irrefl _), hd.mul_left _, e'.elim, hd.mul_right _, absurd h (lt_irrefl _),
      e'.elim, e.elim, e.elim, e.elim]

end Values

end FurtherNotions.FrobeniusReading

end
