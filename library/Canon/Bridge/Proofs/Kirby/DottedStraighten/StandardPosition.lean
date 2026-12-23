/-
The ball less pushed discs of dotted circles in standard position and the hollow ball.
-/
import Canon.Bridge.Proofs.Kirby.DottedStraighten.Collar
import Canon.Bridge.Proofs.Kirby.DottedStraighten.Opening

/-!
# Standard position of dotted components

If the marked components of a link are the circles `w = c i` of a dot configuration, they have
spanning discs whose pushed copies a homeomorphism of 4-space, fixed outside the open ball, makes
flat; the opening of the flat discs then identifies the dotted ball with the interior of the
hollow ball, fixing a given compact part of the sphere, differentiably below given points of it.

## Main results

* `Kirby.Straightening.exists_standardPosition`
-/

noncomputable section

open Set Metric Filter Topology
open scoped Manifold ContDiff

namespace Kirby.Straightening

/-- **Standard position.**  Let the marked components of a link be the circles `w = c i` of a dot
configuration and `C` a compact set of the sphere off the closed neighbourhoods of the circles.
There are spanning discs, a homeomorphism `G` of 4-space fixed outside the open ball, and a map
`O`, the identity on `C` and on a nonempty open set, such that `O ∘ G` carries the dotted ball
bijectively onto the interior of the hollow ball, with continuous inverse `G⁻¹ ∘ O'`.  Below the
points of a given finite part of `C` on the sphere `O ∘ G` is differentiable with positive
Jacobian. -/
theorem exists_standardPosition {L : Canon.Link} {S : Finset (Fin L.numComponents)}
    {c : Fin L.numComponents → ℂ} {ε : ℝ} (hc : IsDotConfiguration (c '' ↑S) ε)
    (hinj : InjOn c ↑S)
    (hcurve : ∀ i ∈ S, range (L.curve i) =
      {y | secondCoord (Canon.toSphereThree y).1 = c i})
    {C : Set (EuclideanSpace ℝ (Fin 4))} (hC : IsCompact C)
    (hC' : ∀ x ∈ C, 1 ≤ ‖x‖ ∧ ∀ b ∈ c '' ↑S, ε < ‖secondCoord x - b‖)
    {P : Finset (EuclideanSpace ℝ (Fin 4))} (hPC : ↑P ⊆ C) (hP : ∀ x ∈ P, ‖x‖ = 1) :
    ∃ (Δ : Fin L.numComponents → ℂ → EuclideanSpace ℝ (Fin 3))
      (G : EuclideanSpace ℝ (Fin 4) ≃ₜ EuclideanSpace ℝ (Fin 4))
      (O O' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)),
      L.IsSpanningDiscs S Δ ∧ (∀ p, 1 ≤ ‖p‖ → G p = p) ∧
      G '' L.dottedBall S Δ = ball 0 1 \ {p | ∃ b ∈ c '' ↑S, secondCoord p = b} ∧
      BijOn (O ∘ G) (L.dottedBall S Δ) (interior (hollowBall (c '' ↑S) ε)) ∧
      ContinuousOn (O ∘ G) {p | ∀ b ∈ c '' ↑S, secondCoord (G p) ≠ b} ∧
      ContinuousOn (G.symm ∘ O') {p | ∀ b ∈ c '' ↑S, ε < ‖secondCoord p - b‖} ∧
      (∀ p ∈ L.dottedBall S Δ, G.symm (O' (O (G p))) = p) ∧
      (∀ p, ‖p‖ = 1 → ‖O (G p)‖ = 1) ∧ (∀ x ∈ C, O (G x) = x) ∧
      (∀ x ∈ P, ∀ᶠ s in 𝓝[<] (1 : ℝ), DifferentiableAt ℝ (O ∘ G) (s • x) ∧
        0 < LinearMap.det
          (fderiv ℝ (O ∘ G) (s • x) : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] _)) ∧
      ∃ U : Set (EuclideanSpace ℝ (Fin 4)), IsOpen U ∧ U.Nonempty ∧ U ⊆ L.dottedBall S Δ ∧
        ∀ p ∈ U, O (G p) = G p := by
  obtain ⟨φ, a, ha, hid, hφ, hφ0⟩ := exists_moveDots (P := P.image secondCoord) hinj
    (fun i hi => by linarith [hc.2.2.1 _ (mem_image_of_mem c hi), hc.2.1]) fun w hw i hi h => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hw
      have h' := (hC' x (hPC hx)).2 _ (mem_image_of_mem c hi)
      rw [h, sub_self, norm_zero] at h'
      linarith [hc.2.1]
  obtain ⟨O, O', hO, hO', hinv, -, hsph, hbij, hOC, U, hUo, hUne, hUsub, hOU⟩ :=
    exists_opening hc hC fun x hx => (hC' x hx).2
  set Δ : Fin L.numComponents → ℂ → EuclideanSpace ℝ (Fin 3) :=
    fun i u => proj (fibreMap φ.symm (cap (rayUnit i) u)) with hΔ
  set G := straighten ha hid with hG
  have hpush : L.pushedDiscs S Δ = ⋃ i ∈ S, {x | (∃ q, ‖q‖ = 1 ∧ secondCoord q = c i ∧
        ∃ s ∈ Icc (1 / 2 : ℝ) 1, x = s • q) ∨
      ∃ u ∈ closedBall (0 : ℂ) 1, x = (1 / 2 : ℝ) • fibreMap φ.symm (cap (rayUnit i) u)} := by
    have hΔ' : ∀ (i : Fin L.numComponents) u,
        (Canon.toSphereThree (Δ i u)).1 = fibreMap φ.symm (cap (rayUnit i) u) := fun i u =>
      toSphereThree_proj (norm_symm_cap (φ := φ) (norm_rayUnit i) (rayUnit_re_pos i) ha hid u).1
        (norm_symm_cap (φ := φ) (norm_rayUnit i) (rayUnit_re_pos i) ha hid u).2
    ext x
    simp only [Canon.Link.pushedDiscs, mem_ofPred_eq, mem_iUnion₂, exists_prop, hΔ']
    constructor
    · rintro (⟨i, hi, t, s, hs, rfl⟩ | ⟨i, hi, u, hu, rfl⟩)
      · exact ⟨i, hi, Or.inl ⟨_, mem_sphere_zero_iff_norm.1 (Canon.toSphereThree _).2,
          (hcurve i hi).le ⟨t, rfl⟩, s, hs, rfl⟩⟩
      · exact ⟨i, hi, Or.inr ⟨u, hu, rfl⟩⟩
    · rintro ⟨i, hi, ⟨q, hq, hqw, s, hs, rfl⟩ | ⟨u, hu, rfl⟩⟩
      · have h3 : q 3 ≠ 1 := by
          intro h3
          have h1 := hc.2.2.1 _ (mem_image_of_mem c hi)
          have h2 : 1 ≤ ‖c i‖ := by
            rw [← hqw]
            exact le_trans (by simp [secondCoord, h3]) (Complex.abs_im_le_norm _)
          linarith [hc.2.1]
        obtain ⟨t, ht⟩ := (hcurve i hi).ge (show secondCoord
          (Canon.toSphereThree (proj q)).1 = c i by rw [toSphereThree_proj hq h3, hqw])
        exact Or.inl ⟨i, hi, t, s, hs, by rw [ht, toSphereThree_proj hq h3]⟩
      · exact Or.inr ⟨i, hi, u, hu, rfl⟩
  have hdot : G '' L.dottedBall S Δ = ball 0 1 \ {p | ∃ b ∈ c '' ↑S, secondCoord p = b} := by
    rw [Canon.Link.dottedBall, ← sdiff_inter_self_eq_sdiff, image_sdiff G.injective,
      image_straighten_ball, hpush, iUnion₂_inter, image_iUnion₂,
      iUnion₂_congr fun (i : Fin L.numComponents) hi =>
        image_straighten_pushed ha hid (norm_rayUnit i) (hφ i hi)]
    ext p
    constructor
    · rintro ⟨hp, hq⟩
      refine ⟨hp, ?_⟩
      rintro ⟨b, ⟨i, hi, rfl⟩, hw⟩
      exact hq (mem_iUnion₂.2 ⟨i, hi, mem_ball_zero_iff.1 hp, hw⟩)
    · rintro ⟨hp, hq⟩
      refine ⟨hp, fun h => ?_⟩
      obtain ⟨i, hi, -, hw⟩ := mem_iUnion₂.1 h
      exact hq ⟨c i, mem_image_of_mem c hi, hw⟩
  have hGd : ∀ p ∈ L.dottedBall S Δ, ∀ b ∈ c '' ↑S, secondCoord (G p) ≠ b := fun p hp b hb h =>
    (hdot.le (mem_image_of_mem G hp)).2 ⟨b, hb, h⟩
  refine ⟨Δ, G, O, O', isSpanningDiscs_proj_cap hcurve ha hid hφ,
    fun p => straighten_of_one_le ha hid, hdot, hbij.comp (hdot ▸ G.injective.injOn.bijOn_image),
    hO.comp G.continuous.continuousOn fun p hp => hp, G.symm.continuous.comp_continuousOn hO',
    fun p hp => by rw [hinv _ (hGd p hp), G.symm_apply_apply],
    fun p hp => by rw [hG, straighten_of_one_le ha hid hp.ge]; exact hsph p hp,
    fun x hx => by rw [hG, straighten_of_one_le ha hid (hC' x hx).1]; exact (hOC x hx).self_of_nhds,
    fun x hx => ?_, G ⁻¹' U, hUo.preimage G.continuous, hUne.preimage G.surjective, fun p hp => ?_,
    fun p hp => hOU _ hp⟩
  · have hGx : G x = x := straighten_of_one_le ha hid (hP x hx).ge
    have hsx : Tendsto (fun s : ℝ => G (s • x)) (𝓝[<] 1) (𝓝 x) := by
      have h : Continuous fun s : ℝ => G (s • x) :=
        G.continuous.comp (continuous_id.smul continuous_const)
      simpa [hGx] using (h.tendsto 1).mono_left nhdsWithin_le_nhds
    filter_upwards [eventually_straighten_det_pos ha hid (hP x hx)
      (hφ0 _ (Finset.mem_image_of_mem _ hx)),
      hsx.eventually (hOC x (hPC hx)).eventually_nhds] with s hs hO
    have he : O ∘ G =ᶠ[𝓝 (s • x)] G :=
      (G.continuous.continuousAt.eventually hO).mono fun p hp => hp
    exact ⟨hs.1.congr_of_eventuallyEq he, by rw [he.fderiv_eq]; exact hs.2⟩
  obtain ⟨q, hq, hqp⟩ := hdot.ge (hUsub hp)
  rwa [← G.injective hqp]

end Kirby.Straightening

end
