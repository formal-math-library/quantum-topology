/-
The homeomorphism of two capped manifolds made smooth.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.SmoothGlue.CappedHomeomorph
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.SmoothGlue.ArcMap
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.SmoothGlue.Push
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.Support
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.SmoothRel

/-!
# The diffeomorphism of two capped manifolds

The homeomorphism of the capped manifolds of two regular presentations with one speed is the
identity in the coordinates at the ends.  Pushing the outside of the box off its faces elsewhere
makes it smooth near the exterior of the box and near thin tubes of the arcs, so an
orientation-preserving diffeomorphism agrees with it there.

## Main results

* `FiniteTypeFoundations.RelativeKirby.IsRegularPresentation.exists_diffeomorph`
-/

open Set Filter Topology Metric Function
open Canon (SphereThree SpatialFramedLink toSphereThree PreservesOrientationAt)
open Canon.Smoothing (regularSet)
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.RelativeKirby

variable {g f k k' : ℕ}

/-- Space without the cube and the zone of the ends, seen in the sphere, is open. -/
theorem isOpen_compl_union_endZone (c r : ℝ) :
    IsOpen ((cubeSphere '' standardCube)ᶜ ∪ cubeSphere '' endZone g f c r) :=
  (((isCompact_iff_compactSpace.2 cubeCobordism.compactSpace : IsCompact standardCube).image
    continuous_cubeSphere).isClosed.isOpen_compl).union
    ((Canon.isOpenEmbedding_toSphereThree.isOpenMap.comp cubeShift.isOpenMap) _ isOpen_endZone)

namespace IsRegularPresentation

variable {S : FramedTangleB (g + f) k} {S' : FramedTangleB (g + f) k'}
  {B B' : BottomTopTangle g f} {K K' : ArcIndex g f → ℝ × ℂ → Space}
  {J : Fin k → ℝ × ℂ → Space} {J' : Fin k' → ℝ × ℂ → Space} {c ρ ρ' r : ℝ}
  {L L' : SpatialFramedLink}

/-- The cores of the circles and closed thin tubes of the arcs. -/
private def coresAndTubes (K : ArcIndex g f → ℝ × ℂ → Space) (J : Fin k → ℝ × ℂ → Space)
    (r : ℝ) : Set Space :=
  (⋃ i, J i '' (Icc 0 1 ×ˢ {0})) ∪ ⋃ a, K a '' (Icc 0 1 ×ˢ closedBall 0 r)

private theorem coresAndTubes_spec (h : IsRegularPresentation S B K J c ρ) (hL : IsCirclesOf S L)
    (hr0 : 0 < r) (hr : r ≤ ρ) :
    IsClosed (coresAndTubes K J (r / 2)) ∧
      (∀ y ∈ coresAndTubes K J (r / 2), y ∉ openCube → y ∈ endZone g f c r) ∧
      L.toLink.image ⊆ cubeShift '' coresAndTubes K J (r / 2) := by
  have hr2 : r / 2 ≤ 2 := by linarith [h.radius_le]
  refine ⟨((isCompact_iUnion fun i => (isCompact_Icc.prod isCompact_singleton).image_of_continuousOn
      ((h.soft.circle_continuous i).mono (prod_mono (subset_univ _) (by simp)))).union
    (isCompact_iUnion fun a => (isCompact_Icc.prod (isCompact_closedBall _ _)).image_of_continuousOn
      ((h.soft.arc_continuous a).mono (prod_mono subset_rfl (closedBall_subset_closedBall hr2))))
    ).isClosed, ?_, ?_⟩
  · rintro y (hy | hy) hout
    · obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hy
      obtain rfl : w = 0 := hw
      exact absurd (h.soft.circle_interior i t 0 (by simp)).1 hout
    · obtain ⟨a, ⟨t, w⟩, ⟨ht, hw⟩, rfl⟩ := mem_iUnion.1 hy
      have hw' : ‖w‖ ≤ r / 2 := mem_closedBall_zero_iff.1 hw
      refine h.arc_end_mem_endZone hr0 hr a ?_ (hw'.trans_lt (half_lt_self hr0))
      rcases eq_or_lt_of_le ht.1 with h0 | h0
      · exact .inl h0.symm
      rcases eq_or_lt_of_le ht.2 with h1 | h1
      · exact .inr h1
      · exact absurd (h.soft.arc_interior a t ⟨h0, h1⟩ w (hw'.trans hr2)) hout
  · obtain ⟨e, he⟩ := hL
    intro x hx
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    refine ⟨J (e i) (Int.fract t, 0), .inl (mem_iUnion.2 ⟨e i, (Int.fract t, 0),
      ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, mem_singleton _⟩, rfl⟩), ?_⟩
    have hp := h.soft.circle_periodic (e i) t 0 (by simp) (-⌊t⌋)
    rw [show t + ((-⌊t⌋ : ℤ) : ℝ) = Int.fract t by simp [Int.fract, sub_eq_add_neg]] at hp
    rw [hp, (h.soft.circle_core (e i) t trivial).2.1,
      cubeShift_boxToCube h.soft.width h.soft.height, (he i t).1]

/-- A tube of an arc seen in the sphere is a local diffeomorphism. -/
private theorem isLocalDiffeomorphAt_tube (h : IsRegularPresentation S B K J c ρ)
    (a : ArcIndex g f) {p : ℝ × ℂ} (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ ball (0 : ℂ) ρ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (cubeSphere ∘ K a) p := by
  have hK : ∀ q ∈ Ioo (0 : ℝ) 1 ×ˢ ball (0 : ℂ) ρ,
      ContDiffAt ℝ ∞ (K a) q ∧ Bijective (fderiv ℝ (K a) q) :=
    fun q hq => h.arc_immersed a q.1 (Ioo_subset_Icc_self hq.1) q.2 (mem_ball_zero_iff.1 hq.2)
  have hd : HasFDerivAt (cubeShift ∘ K a) (fderiv ℝ (K a) p) p :=
    (((hK p hp).1.differentiableAt (by simp)).hasFDerivAt.add_const _ :)
  exact (Canon.isLocalDiffeomorphAt_of_bijective_mfderiv (g := cubeShift ∘ K a)
    (isOpen_Ioo.prod isOpen_ball)
    (fun q hq => ((hK q hq).1.add contDiffAt_const).contMDiffAt.contMDiffWithinAt) hp
    (by rw [mfderiv_eq_fderiv, hd.fderiv]; exact (hK p hp).2)).comp (K := 𝓡 3) (P := SphereThree)
      (Canon.CircleSurgery.isLocalDiffeomorphAt_toSphereThree _)

variable {M M' : Canon.ClosedOrientedManifold 3} {ψ : SphereThree → M.carrier}
  {ψ' : SphereThree → M'.carrier} {j : C(B.carrier, M.carrier)} {j' : C(B'.carrier, M'.carrier)}

/-- **The diffeomorphism of two capped manifolds**, commuting with the exterior maps near the
exterior of the box and on thin tubes of the arcs. -/
theorem exists_diffeomorph (h : IsRegularPresentation S B K J c ρ)
    (h' : IsRegularPresentation S' B' K' J' c ρ') (hL : IsCirclesOf S L)
    (hL' : IsCirclesOf S' L') (hg : IsCappedGluing B K L M ψ j)
    (hg' : IsCappedGluing B' K' L' M' ψ' j') (Θ : M'.carrier ≃ₜ M.carrier)
    (hext : ∀ q ∈ boxExterior 2 2, Θ (ψ' q) = ψ q)
    (htube : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, ∀ w : ℂ, ‖w‖ ≤ 1 →
      Θ (ψ' (cubeSphere (K' a (t, w)))) = ψ (cubeSphere (K a (t, w)))) :
    ∃ (Φ : M'.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier) (V : Set SphereThree) (r : ℝ),
      Canon.IsOrientationPreserving M'.orientation M.orientation Φ ∧
      IsOpen V ∧ boxExterior 2 2 ⊆ V ∧
      (∀ q ∈ V, q ∉ L.toLink.sphereImage ∧ q ∉ L'.toLink.sphereImage ∧ Φ (ψ' q) = ψ q) ∧
      0 < r ∧ r ≤ ρ ∧ r ≤ ρ' ∧ ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, ∀ w : ℂ, ‖w‖ < r →
        Φ (ψ' (cubeSphere (K' a (t, w)))) = ψ (cubeSphere (K a (t, w))) := by
  set r₀ := min ρ ρ'
  have hr₀ : 0 < r₀ := lt_min h.radius_pos h'.radius_pos
  have hr₀1 : r₀ ≤ 1 / 2 := (min_le_left _ _).trans h.radius_le
  obtain ⟨hA, hAU, hAL⟩ := h.coresAndTubes_spec hL hr₀ (min_le_left _ _)
  obtain ⟨hA', hAU', hAL'⟩ := h'.coresAndTubes_spec hL' hr₀ (min_le_right _ _)
  set A := coresAndTubes K J (r₀ / 2) ∪ coresAndTubes K' J' (r₀ / 2) with hAdef
  obtain ⟨d, C, hC, hCA, hfix, hpush⟩ := exists_exterior_push (A := A) (hA.union hA')
    isOpen_endZone fun y hy _ hout => hy.elim (hAU y · hout) (hAU' y · hout)
  have hCA' : ∀ x ∈ cubeShift '' A, d x = x :=
    fun x hx => hfix x fun hm => disjoint_left.1 hCA hm hx
  obtain ⟨D, H, -, hD, hDN, hH⟩ := exists_followed hg.glued d hC
    (hCA.mono_right (hAL.trans (image_mono subset_union_left))) hfix
  obtain ⟨D', H', -, hD', hD'N, hH'⟩ := exists_followed hg'.glued d hC
    (hCA.mono_right (hAL'.trans (image_mono subset_union_right))) hfix
  have hDD : ∀ q, D' q = D q := fun q => by
    by_cases hq : q = SphereThree.northPole
    · rw [hq, hDN, hD'N]
    · rw [← Canon.toSphereThree_ofSphereThree hq, hD, hD']
  -- where the homeomorphism is the identity of the sphere
  set V₀ := (cubeSphere '' standardCube)ᶜ ∪ cubeSphere '' endZone g f c r₀
  have hout : ∀ q ∈ boxExterior 2 2,
      q ∉ L.toLink.sphereImage ∧ q ∉ L'.toLink.sphereImage ∧ Θ (ψ' q) = ψ q :=
    fun q hq => ⟨hg.exterior_off q hq, hg'.exterior_off q hq, hext q hq⟩
  have hV₀ : ∀ q ∈ V₀, q ∉ L.toLink.sphereImage ∧ q ∉ L'.toLink.sphereImage ∧
      Θ (ψ' q) = ψ q := by
    rintro q (hq | ⟨y, hy, rfl⟩)
    · exact hout q (compl_image_standardCube_subset hq)
    rcases h.notMem_or_exists_of_mem_endZone h' (min_le_left _ _) (min_le_right _ _) hy with
      hy | ⟨a, t, ht, w, hw, e, e'⟩
    · exact hout _ (cubeSphere_mem_boxExterior hy)
    · refine ⟨e ▸ hg.arc_off a t ht w (by linarith), e' ▸ hg'.arc_off a t ht w (by linarith), ?_⟩
      have := htube a t ht w (by linarith)
      rwa [e, e'] at this
  let Θ₁ : M'.carrier ≃ₜ M.carrier := H'.toHomeomorph.trans (Θ.trans H.symm.toHomeomorph)
  have hΘ₁ : ∀ x, Θ₁ x = H.symm (Θ (H' x)) := fun _ => rfl
  set V := D ⁻¹' V₀ with hVdef
  have hV : IsOpen V := (isOpen_compl_union_endZone c r₀).preimage D.continuous
  have hfixed : ∀ x ∈ cubeShift '' A, D (toSphereThree x) = toSphereThree x := fun x hx => by
    rw [hD, hCA' x hx]
  have hVq : ∀ q ∈ V, q ∉ L.toLink.sphereImage ∧ q ∉ L'.toLink.sphereImage ∧
      Θ₁ (ψ' q) = ψ q := fun q hq => by
    obtain ⟨h1, h2, h3⟩ := hV₀ _ hq
    have hqL : q ∉ L.toLink.sphereImage := fun hm => by
      obtain ⟨x, hx, rfl⟩ := hm
      exact h1 ((hfixed x (image_mono subset_union_left (hAL hx))).symm ▸ ⟨x, hx, rfl⟩)
    have hqL' : q ∉ L'.toLink.sphereImage := fun hm => by
      obtain ⟨x, hx, rfl⟩ := hm
      exact h2 ((hfixed x (image_mono subset_union_right (hAL' hx))).symm ▸ ⟨x, hx, rfl⟩)
    refine ⟨hqL, hqL', ?_⟩
    rw [hΘ₁, ← (hH' q hqL').2, hDD, h3, (hH q hqL).2, Diffeomorph.symm_apply_apply]
  have hBV : boxExterior 2 2 ⊆ V := fun q hq => by
    show D q ∈ V₀
    by_cases hN : q = SphereThree.northPole
    · rw [hN, hDN]
      exact .inl fun ⟨_, _, e⟩ => Canon.toSphereThree_ne_northPole _ e
    · obtain ⟨y, rfl⟩ : ∃ y, cubeSphere y = q :=
        ⟨cubeShift.symm (Canon.ofSphereThree q), by
          rw [cubeSphere, Homeomorph.apply_symm_apply, Canon.toSphereThree_ofSphereThree hN]⟩
      have hy : y ∉ openCube := fun hm => by
        rw [boxExterior_two] at hq
        exact hq ⟨y, hm, rfl⟩
      rw [show D (cubeSphere y) = cubeSphere (cubeShift.symm (d (cubeShift y))) by
        rw [cubeSphere, cubeSphere, hD, Homeomorph.apply_symm_apply]]
      rcases hpush y hy with hz | hz
      · exact .inl fun ⟨z, hz', e⟩ => hz (cubeSphere_injective e ▸ hz')
      · exact .inr ⟨_, hz, rfl⟩
  have hthin : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, ∀ w : ℂ, ‖w‖ ≤ r₀ / 2 →
      Θ₁ (ψ' (cubeSphere (K' a (t, w)))) = ψ (cubeSphere (K a (t, w))) := fun a t ht w hw => by
    have hmem : ((t, w) : ℝ × ℂ) ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) (r₀ / 2) :=
      ⟨ht, mem_closedBall_zero_iff.2 hw⟩
    have h1 : cubeShift (K a (t, w)) ∈ cubeShift '' A :=
      mem_image_of_mem _ (.inl (.inr (mem_iUnion.2 ⟨a, _, hmem, rfl⟩)))
    have h2 : cubeShift (K' a (t, w)) ∈ cubeShift '' A :=
      mem_image_of_mem _ (.inr (.inr (mem_iUnion.2 ⟨a, _, hmem, rfl⟩)))
    rw [hΘ₁, ← (hH' _ (hg'.arc_off a t ht w (by linarith))).2, hDD,
      show D (cubeSphere (K' a (t, w))) = cubeSphere (K' a (t, w)) from hfixed _ h2,
      htube a t ht w (by linarith)]
    have e := (hH _ (hg.arc_off a t ht w (by linarith))).2
    rw [show D (cubeSphere (K a (t, w))) = cubeSphere (K a (t, w)) from hfixed _ h1] at e
    rw [e, Diffeomorph.symm_apply_apply, ← e]
  -- regularity
  have hregV : ∀ q ∈ V, ψ' q ∈ regularSet Θ₁ := fun q hq => by
    refine (hg'.exterior_spec.1 q (hVq q hq).2.1).1.of_comp_right
      ((hg.exterior_spec.1 q (hVq q hq).1).1.congr_of_eventuallyEq ?_)
    filter_upwards [hV.mem_nhds hq] with z hz using (hVq z hz).2.2
  have hregK : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, ∀ w : ℂ, ‖w‖ < r₀ / 2 →
      ψ' (cubeSphere (K' a (t, w))) ∈ regularSet Θ₁ := fun a t ht w hw => by
    by_cases hi : t ∈ Ioo (0 : ℝ) 1
    · have hp : ((t, w) : ℝ × ℂ) ∈ Ioo (0 : ℝ) 1 ×ˢ ball (0 : ℂ) (r₀ / 2) :=
        ⟨hi, mem_ball_zero_iff.2 hw⟩
      have hm : ∀ {R : ℝ}, r₀ ≤ R → ((t, w) : ℝ × ℂ) ∈ Ioo (0 : ℝ) 1 ×ˢ ball (0 : ℂ) R :=
        fun hR => ⟨hi, mem_ball_zero_iff.2 (by linarith)⟩
      refine ((h'.isLocalDiffeomorphAt_tube a (hm (min_le_right _ _))).comp (K := 𝓡 3)
        (P := M'.carrier) (hg'.exterior_spec.1 _ (hg'.arc_off a t ht w (by linarith))).1
        ).of_comp_right
        (((h.isLocalDiffeomorphAt_tube a (hm (min_le_left _ _))).comp (K := 𝓡 3) (P := M.carrier)
          (hg.exterior_spec.1 _ (hg.arc_off a t ht w (by linarith))).1).congr_of_eventuallyEq ?_)
      filter_upwards [(isOpen_Ioo.prod isOpen_ball).mem_nhds hp] with z hz
      exact hthin a z.1 (Ioo_subset_Icc_self hz.1) z.2 (mem_ball_zero_iff.1 hz.2).le
    · refine hregV _ (hBV (cubeSphere_mem_boxExterior ?_))
      rcases eq_or_lt_of_le ht.1 with h0 | h0
      · subst h0
        rw [(h'.soft.arc_ends a w (by linarith)).1]
        exact (mem_modelSurface_zero.1 (endPoint a false w).2).2
      · obtain rfl : t = 1 := le_antisymm ht.2 (not_lt.1 fun h1 => hi ⟨h0, h1⟩)
        rw [(h'.soft.arc_ends a w (by linarith)).2]
        exact (mem_modelSurface_zero.1 (endPoint a true w).2).2
  obtain ⟨C₁, hC₁, hBC₁, hC₁V⟩ := exists_compact_between (isCompact_boxExterior 2 2).1 hV hBV
  set X := ψ' '' C₁ ∪ ⋃ a, (ψ' ∘ cubeSphere ∘ K' a) '' (Icc 0 1 ×ˢ closedBall 0 (r₀ / 4))
  have hX : IsClosed X := by
    refine ((hC₁.image_of_continuousOn fun q hq => ?_).union (isCompact_iUnion fun a =>
      (isCompact_Icc.prod (isCompact_closedBall _ _)).image_of_continuousOn
        fun p hp => ?_)).isClosed
    · exact
        (hg'.exterior_spec.1 q (hVq q (hC₁V hq)).2.1).1.contMDiffAt.continuousAt.continuousWithinAt
    · have hw : ‖p.2‖ ≤ 2 := (mem_closedBall_zero_iff.1 hp.2).trans (by linarith)
      have hK : ContinuousWithinAt (K' a) (Icc 0 1 ×ˢ closedBall 0 (r₀ / 4)) p :=
        ((h'.soft.arc_continuous a) p ⟨hp.1, mem_closedBall_zero_iff.2 hw⟩).mono
          (prod_mono subset_rfl (closedBall_subset_closedBall (by linarith)))
      exact (hg'.exterior_spec.1 _ (hg'.arc_off a p.1 hp.1 p.2 hw)).1.contMDiffAt.continuousAt
        |>.comp_continuousWithinAt (f := cubeSphere ∘ K' a)
          (continuous_cubeSphere.continuousAt.comp_continuousWithinAt hK)
  have hXr : X ⊆ regularSet Θ₁ := by
    rintro x (⟨q, hq, rfl⟩ | hx)
    · exact hregV q (hC₁V hq)
    · obtain ⟨a, ⟨t, w⟩, ⟨ht, hw⟩, rfl⟩ := mem_iUnion.1 hx
      exact hregK a t ht w ((mem_closedBall_zero_iff.1 hw).trans_lt (by linarith))
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_eqOn_of_cover Θ₁ isCompact_univ hX hXr (univ_union X)
  have hΦV : ∀ q ∈ interior C₁, q ∉ L.toLink.sphereImage ∧ q ∉ L'.toLink.sphereImage ∧
      Φ (ψ' q) = ψ q := fun q hq => by
    obtain ⟨h1, h2, h3⟩ := hVq q (hC₁V (interior_subset hq))
    exact ⟨h1, h2, (hΦ (.inl (mem_image_of_mem _ (interior_subset hq)))).trans h3⟩
  refine ⟨Φ, interior C₁, r₀ / 4, ?_, isOpen_interior, hBC₁, hΦV, by positivity,
    by linarith [min_le_left ρ ρ'], by linarith [min_le_right ρ ρ'],
    fun a t ht w hw => (hΦ (.inr (mem_iUnion.2 ⟨a, (t, w),
      ⟨ht, mem_closedBall_zero_iff.2 hw.le⟩, rfl⟩))).trans (hthin a t ht w (by linarith))⟩
  -- orientation
  have hbd : ∀ q ∈ boxExterior 2 2,
      PreservesOrientationAt M'.orientation M.orientation Φ (ψ' q) := fun q hq => by
    obtain ⟨hd', ho'⟩ := hg'.exterior_spec.1 q (hg'.exterior_off q hq)
    refine ho'.of_comp_right ((hg.exterior_spec.1 q (hg.exterior_off q hq)).2.congr ?_)
      (Φ.contMDiff.mdifferentiableAt (by simp)) (hd'.mdifferentiableAt (by simp))
    filter_upwards [isOpen_interior.mem_nhds (hBC₁ hq)] with z hz using (hΦV z hz).2.2
  intro x
  rcases hg'.mem_range_or x with hx | ⟨q, hq, rfl⟩
  · let q₀ : modelSurface 0 0 := ⟨!₂[0, 0, 1], mem_modelSurface_zero.2
      ⟨by simp [standardCube], fun hm => by simpa using hm.2.2⟩⟩
    have hb₀ := hbd (cubeSphere q₀)
      (cubeSphere_mem_boxExterior (mem_modelSurface_zero.1 q₀.2).2)
    rw [← hg'.param q₀] at hb₀
    have := B'.connectedSpace
    exact PreservesOrientationAt.of_isPreconnected (isPreconnected_range j'.continuous)
      (fun y _ => Φ.contMDiff.contMDiffAt.of_le (by simp))
      (fun y _ => Canon.bijective_differential (Φ.isLocalDiffeomorph y) (by simp))
      ⟨_, rfl⟩ hb₀ hx
  · exact hbd q hq

end IsRegularPresentation

end FiniteTypeFoundations.RelativeKirby

end
