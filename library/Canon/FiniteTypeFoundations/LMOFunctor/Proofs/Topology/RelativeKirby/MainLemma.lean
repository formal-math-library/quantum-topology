/-
The normal form of a configuration is related to the tangle by the moves.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.IsotopyStep
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.TwistStep

/-!
# The moves relative to a tangle

A surgery of the sphere onto itself is joined to a diffeomorphism by isotopy steps and unit circle
steps, and along each step the normal form of a configuration changes by moves.  So a normal form
is related to the tangle alone by the moves of Fenn and Rourke relative to the ends.

Route: `IsGluedBy.exists_gluingChain_sphere` gives the steps; the induction is along the chain.

## Main results

* `FiniteTypeFoundations.RelativeKirby.IsConfiguration.eqvGen_tangleMove`
-/

open Set Filter Topology Function
open Canon (SphereThree SpatialFramedLink toSphereThree fullTwist twistWall twistCylinder
  horizontalUnitCircle ManifoldOrientation)
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.RelativeKirby

/-- Three-space. -/
private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {a m : ℕ} {P : FramedTangleB a m} {L L' : SpatialFramedLink}
  {ψ ψ' : SphereThree → SphereThree}

/-- The property carried along the steps: every normal form is related to the tangle alone. -/
def HasRelatedNormalForms (P : FramedTangleB a m) (L : SpatialFramedLink)
    (ψ : SphereThree → SphereThree) : Prop :=
  ∀ (G A : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree) (u : ℝ × ℝ × ℝ → E)
    (S : FramedTangleB a (m + L.numComponents)),
    IsConfiguration P L ψ G A u → IsNormalForm P L A u S →
      Relation.EqvGen TangleMove ⟨_, S⟩ ⟨m, P⟩

variable {G A : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} {u : ℝ × ℝ × ℝ → E}
  {e : Option (Fin L'.numComponents) ≃ Fin L.numComponents} {ε : ℤ}

/-- In a unit circle step the other components, their twists and the circle cover the links. -/
theorem circleStep_images (hK : L.curve (e none) = Canon.HopfPair.horizontalCircle)
    (hk : ∀ l t, L.curve (e (some l)) t ∉ twistWall ∧
      L'.curve l t = fullTwist (-ε) (L.curve (e (some l)) t)) :
    IsCompact (⋃ l, range (L.curve (e (some l)))) ∧
      Disjoint (⋃ l, range (L.curve (e (some l)))) twistWall ∧
      L.toLink.image = horizontalUnitCircle ∪ ⋃ l, range (L.curve (e (some l))) ∧
      Disjoint L'.toLink.image twistWall ∧
      ∀ x, x ∉ twistWall → (fullTwist (-ε) x ∈ L'.toLink.image ↔ x ∈ L.toLink.image) := by
  have himg : L.toLink.image = horizontalUnitCircle ∪ ⋃ l, range (L.curve (e (some l))) := by
    show (⋃ i, range (L.curve i)) = _
    rw [← e.surjective.iUnion_comp fun i => range (L.curve i), iUnion_option, hK,
      Canon.SurgeryExamples.range_horizontalCircle]
    rfl
  refine ⟨isCompact_iUnion fun l => (L.periodic _).compact_of_continuous one_ne_zero
      (L.smooth _).continuous, disjoint_left.2 fun x hx hw => ?_, himg,
    disjoint_left.2 fun x hx hw => ?_, fun x hx => ⟨fun hm => ?_, fun hm => ?_⟩⟩
  · obtain ⟨l, t, rfl⟩ := mem_iUnion.1 hx
    exact (hk l t).1 hw
  · obtain ⟨l, t, rfl⟩ := mem_iUnion.1 hx
    rw [show L'.toLink.curve l t = _ from (hk l t).2, Canon.fullTwist_mem_twistWall_iff] at hw
    exact (hk l t).1 hw
  · obtain ⟨l, t, ht⟩ := mem_iUnion.1 hm
    rw [show L'.toLink.curve l t = _ from (hk l t).2] at ht
    rw [← Canon.fullTwist_injective _ ht]
    exact mem_iUnion.2 ⟨e (some l), t, rfl⟩
  · rw [himg] at hm
    rcases hm with hm | hm
    · exact absurd ⟨hm.1, by rw [hm.2, abs_zero]; exact zero_le_one⟩ hx
    · obtain ⟨l, t, rfl⟩ := mem_iUnion.1 hm
      exact mem_iUnion.2 ⟨l, t, (hk l t).2⟩

/-- On a compact set off the wall the exterior maps of a unit circle step differ by the twist
followed by one diffeomorphism of the sphere. -/
theorem exists_twist_followed (g' : L'.IsGluedBy (ManifoldOrientation.sphere 3) ψ') {C : Set E}
    (φ : Canon.AmbientIsotopy)
    (hφ : ∀ᶠ x in cocompact E, ∀ s, φ.toFun s x = x)
    (hφB : ∀ᶠ x in 𝓝ˢ L'.toLink.image, ∀ s, φ.toFun s x = x)
    (hC : ∀ p ∈ C, p ∉ L.toLink.image →
      φ.toFun 1 (fullTwist (-ε) p) ∉ L'.toLink.image ∧
        ψ' (toSphereThree (φ.toFun 1 (fullTwist (-ε) p))) = ψ (toSphereThree p)) :
    ∃ H : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree, ∀ p ∈ C, p ∉ L.toLink.image →
      fullTwist (-ε) p ∉ L'.toLink.image ∧
        H (ψ' (toSphereThree (fullTwist (-ε) p))) = ψ (toSphereThree p) := by
  let h : E ≃ₘ⟮𝓡 3, 𝓡 3⟯ E :=
    { toFun := φ.toFun 1, invFun := φ.invFun 1, left_inv := φ.left_inv 1,
      right_inv := φ.right_inv 1, contMDiff_toFun := (φ.smooth_at 1).contMDiff,
      contMDiff_invFun := (φ.smooth_inv_at 1).contMDiff }
  obtain ⟨K, hK, hKfix⟩ := Filter.hasBasis_cocompact.eventually_iff.1 hφ
  obtain ⟨V, hV, hBV, hVfix⟩ := eventually_nhdsSet_iff_exists.1 hφB
  obtain ⟨Φ, H, -, hΦ, -, hH⟩ := exists_followed g' h (hK.inter_right hV.isClosed_compl)
    (disjoint_left.2 fun x hx hxB => hx.2 (hBV hxB)) fun x hx => by
      by_cases hxK : x ∈ K
      · exact hVfix x (not_not.1 fun hn => hx ⟨hxK, hn⟩) 1
      · exact hKfix hxK 1
  refine ⟨H, fun p hp hpL => ?_⟩
  obtain ⟨h1, h2⟩ := hC p hp hpL
  have hnot : fullTwist (-ε) p ∉ L'.toLink.image := fun hm => h1 (by
    rwa [hVfix _ (hBV hm) 1])
  refine ⟨hnot, ?_⟩
  rw [← (hH _ fun hm => hnot (toSphereThree_mem_sphereImage.1 hm)).2, hΦ]
  exact h2

/-- A compact neighbourhood off the wall of what a configuration in good position places. -/
theorem exists_compact_offWall {X Y : Set E} (hX : IsCompact X) (hY : IsCompact Y)
    (hXd : Disjoint X twistCylinder) (hYd : Disjoint Y twistWall) :
    ∃ C, IsCompact C ∧ X ∪ Y ⊆ interior C ∧ Disjoint C twistWall := by
  have hwall : IsClosed twistWall := by
    have h1 : Continuous fun p : E => p 0 ^ 2 + p 1 ^ 2 := by fun_prop
    have h2 : Continuous fun p : E => |p 2| := by fun_prop
    exact (isClosed_eq h1 continuous_const).inter (isClosed_le h2 continuous_const)
  obtain ⟨C, hC, hsub, hCW⟩ := exists_compact_between (hX.union hY) hwall.isOpen_compl
    fun x hx hw => hx.elim (fun h => disjoint_left.1 hXd h ⟨hw.1.le, hw.2⟩)
      fun h => disjoint_left.1 hYd h hw
  exact ⟨C, hC, hsub, disjoint_left.2 fun x hx => hCW hx⟩

namespace IsConfiguration

/-- Near the exterior a configuration places points of space off the cylinder. -/
theorem eventually_exterior (hc : IsConfiguration P L ψ G A u) {C : Set E}
    (hX : Disjoint (placedExterior P.width P.height A) twistCylinder)
    (hC : placedExterior P.width P.height A ⊆ interior C) :
    ∀ᶠ q in 𝓝ˢ (boxExterior P.width P.height),
      ∃ x, A q = toSphereThree x ∧ x ∈ C ∧ x ∉ twistCylinder := by
  refine eventually_nhdsSet_iff_forall.2 fun q hq => ?_
  obtain ⟨x, hx⟩ : ∃ x, toSphereThree x = A q :=
    ⟨_, Canon.toSphereThree_ofSphereThree (hc.exterior_finite q hq)⟩
  have hxX : x ∈ placedExterior P.width P.height A := ⟨q, hq, hx.symm⟩
  have ho : IsOpen (toSphereThree '' (interior C \ twistCylinder)) :=
    Canon.isOpenEmbedding_toSphereThree.isOpenMap _
      (isOpen_interior.sdiff Canon.isCompact_twistCylinder.isClosed)
  filter_upwards [A.contMDiff.continuous.continuousAt.eventually (ho.mem_nhds
    ⟨x, ⟨hC hxX, fun hm => disjoint_left.1 hX hxX hm⟩, hx⟩)] with q' hq'
  obtain ⟨y, hy, hyq⟩ := hq'
  exact ⟨y, hyq.symm, interior_subset hy.1, hy.2⟩

/-- **Along a unit circle step, from the link with the circle.** -/
theorem exists_circleStep (hc : IsConfiguration P L ψ G A u) (hs : L.IsUnitCircleStep ψ L' ψ')
    (g : L.IsGluedBy (ManifoldOrientation.sphere 3) ψ)
    (g' : L'.IsGluedBy (ManifoldOrientation.sphere 3) ψ')
    {S : FramedTangleB a (m + L.numComponents)} (hS : IsNormalForm P L A u S) :
    ∃ (G' A' : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree) (u' : ℝ × ℝ × ℝ → E)
      (S' : FramedTangleB a (m + L'.numComponents)),
      IsConfiguration P L' ψ' G' A' u' ∧ IsNormalForm P L' A' u' S' ∧
        Relation.EqvGen TangleMove ⟨_, S⟩ ⟨_, S'⟩ := by
  obtain ⟨e, ε, hε, hK, hn, hk, -, -, hC⟩ := hs
  obtain ⟨hF, hFW, himg, -, hiff⟩ := circleStep_images hK fun l t => ⟨(hk l t).1, (hk l t).2.1⟩
  obtain ⟨G₁, A₁, u₁, hc₁, hX, hu, hN⟩ := hc.exists_off_wall g hF hFW himg.le
    (himg ▸ hc.isCompact_placed.2.2)
  obtain ⟨hXc, huc, -⟩ := hc₁.isCompact_placed
  obtain ⟨C, hCc, hsub, hCW⟩ := exists_compact_offWall hXc huc hX hu
  obtain ⟨φ, hφ, hφB, hφC⟩ := hC C hCc hCW
  obtain ⟨H, hH⟩ := exists_twist_followed g' φ hφ hφB hφC
  have hc' : IsConfiguration P L' ψ' (G₁.trans H.symm) A₁ (fullTwist (-ε) ∘ u₁) := by
    refine ⟨hc₁.orientation, hc₁.exterior_finite, ?_, ?_⟩
    · filter_upwards [hc₁.exterior, hc₁.eventually_exterior hX fun x hx => hsub (.inl hx)]
        with q hq ⟨x, hx, hxC, hxcyl⟩
      rw [hx] at hq ⊢
      obtain ⟨h1, h2⟩ := hH x hxC fun hm => hq.1 (toSphereThree_mem_sphereImage.2 hm)
      rw [Canon.fullTwist_of_notMem_twistCylinder _ hxcyl] at h1 h2
      refine ⟨fun hm => h1 (toSphereThree_mem_sphereImage.1 hm), ?_⟩
      show _ = H.symm (G₁ q)
      rw [← hq.2, ← h2, H.symm_apply_apply]
    · refine eventually_nhdsSet_iff_forall.2 fun p hp => ?_
      have hev := eventually_nhdsSet_iff_forall.1 hc₁.passive p hp
      filter_upwards [hev, hev.self_of_nhds.1.continuousAt.eventually
        (isOpen_interior.mem_nhds (hsub (.inr (mem_image_of_mem u₁ hp))))] with q hq hqC
      have hqC' : u₁ q ∈ C := interior_subset hqC
      obtain ⟨h1, h2⟩ := hH _ hqC' hq.2.1
      refine ⟨(Canon.contDiffAt_fullTwist _ fun hm => disjoint_left.1 hCW hqC' hm).comp q hq.1,
        h1, ?_⟩
      show _ = H.symm (G₁ (boxSphere q))
      rw [← hq.2.2, ← h2, H.symm_apply_apply]
      rfl
  obtain ⟨S', hS'⟩ := hc'.exists_isNormalForm g'
  exact ⟨_, _, _, S', hc', hS', eqvGen_of_twist hε hK hn hk hc₁ g hX hu (hN S hS) hS'⟩

/-- **Along a unit circle step, towards the link with the circle.** -/
theorem exists_circleStep' {G A : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} {u : ℝ × ℝ × ℝ → E}
    (hc : IsConfiguration P L' ψ' G A u) (hs : L.IsUnitCircleStep ψ L' ψ')
    (g : L.IsGluedBy (ManifoldOrientation.sphere 3) ψ)
    (g' : L'.IsGluedBy (ManifoldOrientation.sphere 3) ψ')
    {S' : FramedTangleB a (m + L'.numComponents)} (hS' : IsNormalForm P L' A u S') :
    ∃ (G₀ A₀ : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree) (u₀ : ℝ × ℝ × ℝ → E)
      (S : FramedTangleB a (m + L.numComponents)),
      IsConfiguration P L ψ G₀ A₀ u₀ ∧ IsNormalForm P L A₀ u₀ S ∧
        Relation.EqvGen TangleMove ⟨_, S⟩ ⟨_, S'⟩ := by
  obtain ⟨e, ε, hε, hK, hn, hk, -, -, hC⟩ := hs
  obtain ⟨-, -, himg, hW', hiff⟩ := circleStep_images hK fun l t => ⟨(hk l t).1, (hk l t).2.1⟩
  obtain ⟨G₁, A₁, u₁, hc₁, hd₁, hN₁⟩ := hc.exists_off_circle g' (disjoint_left.2 fun x hx hm =>
    disjoint_left.1 hW' hm ⟨hx.1, by rw [hx.2, abs_zero]; exact zero_le_one⟩)
  obtain ⟨G₂, A₂, u₂, hc₂, hX, hu, hN₂⟩ := hc₁.exists_off_wall g' L'.toLink.isCompact_image hW'
    subset_union_right (hd₁.union_right hc₁.isCompact_placed.2.2)
  obtain ⟨hXc, huc, -⟩ := hc₂.isCompact_placed
  have hinv : ∀ x, fullTwist (-ε) (fullTwist ε x) = x := fun x => by
    rw [Canon.fullTwist_fullTwist, neg_add_cancel, Canon.fullTwist_zero]
  have hu' : Disjoint (fullTwist ε ∘ u₂ '' P.carrier) twistWall := by
    rw [image_comp]
    exact disjoint_left.2 fun x ⟨y, hy, e⟩ hw =>
      disjoint_left.1 hu hy ((Canon.fullTwist_mem_twistWall_iff ε y).1 (e ▸ hw))
  obtain ⟨C, hCc, hsub, hCW⟩ := exists_compact_offWall hXc
    (huc.image_of_continuousOn fun x hx => (Canon.contDiffAt_fullTwist ε fun hm =>
      disjoint_left.1 hu hx hm).continuousAt.continuousWithinAt) hX
    (by rwa [← image_comp])
  obtain ⟨φ, hφ, hφB, hφC⟩ := hC C hCc hCW
  obtain ⟨H, hH⟩ := exists_twist_followed g' φ hφ hφB hφC
  have hc' : IsConfiguration P L ψ (G₂.trans H) A₂ (fullTwist ε ∘ u₂) := by
    refine ⟨hc₂.orientation, hc₂.exterior_finite, ?_, ?_⟩
    · filter_upwards [hc₂.exterior, hc₂.eventually_exterior hX fun x hx => hsub (.inl hx)]
        with q hq ⟨x, hx, hxC, hxcyl⟩
      rw [hx] at hq ⊢
      have htw : fullTwist (-ε) x = x := Canon.fullTwist_of_notMem_twistCylinder _ hxcyl
      have hxL : x ∉ L.toLink.image := fun hm => hq.1 (toSphereThree_mem_sphereImage.2
        (htw ▸ (hiff x fun hw => hxcyl ⟨hw.1.le, hw.2⟩).2 hm))
      obtain ⟨-, h2⟩ := hH x hxC hxL
      refine ⟨fun hm => hxL (toSphereThree_mem_sphereImage.1 hm), ?_⟩
      rw [← h2, htw, hq.2]
      rfl
    · refine eventually_nhdsSet_iff_forall.2 fun p hp => ?_
      have hev := eventually_nhdsSet_iff_forall.1 hc₂.passive p hp
      have hpw : u₂ p ∉ twistWall := fun hm => disjoint_left.1 hu (mem_image_of_mem u₂ hp) hm
      have hct : ContinuousAt (fullTwist ε ∘ u₂) p :=
        (Canon.contDiffAt_fullTwist ε hpw).continuousAt.comp hev.self_of_nhds.1.continuousAt
      filter_upwards [hev, hct.eventually (isOpen_interior.mem_nhds
        (hsub (.inr ⟨u₂ p, mem_image_of_mem u₂ hp, rfl⟩)))] with q hq hqC
      have hqC' : fullTwist ε (u₂ q) ∈ C := interior_subset hqC
      have hqw : fullTwist ε (u₂ q) ∉ twistWall := fun hm => disjoint_left.1 hCW hqC' hm
      have hqL : fullTwist ε (u₂ q) ∉ L.toLink.image := fun hm =>
        hq.2.1 (by simpa [hinv] using (hiff _ hqw).2 hm)
      obtain ⟨-, h2⟩ := hH _ hqC' hqL
      refine ⟨(Canon.contDiffAt_fullTwist ε fun hm =>
        hqw ((Canon.fullTwist_mem_twistWall_iff ε _).2 hm)).comp q hq.1, hqL, ?_⟩
      show ψ (toSphereThree (fullTwist ε (u₂ q))) = H (G₂ (boxSphere q))
      rw [← h2, hinv, hq.2.2]
  obtain ⟨S, hS⟩ := hc'.exists_isNormalForm g
  have hu₂ : fullTwist (-ε) ∘ (fullTwist ε ∘ u₂) = u₂ := funext fun p => hinv (u₂ p)
  exact ⟨_, _, _, S, hc', hS, eqvGen_of_twist hε hK hn hk hc' g hX hu' hS
    (hu₂.symm ▸ hN₂ S' (hN₁ S' hS'))⟩

end IsConfiguration

/-- **Every normal form of a configuration is related to the tangle by the moves.** -/
theorem IsConfiguration.eqvGen_tangleMove (hc : IsConfiguration P L ψ G A u)
    (g : L.IsGluedBy (ManifoldOrientation.sphere 3) ψ)
    {S : FramedTangleB a (m + L.numComponents)} (hS : IsNormalForm P L A u S) :
    Relation.EqvGen TangleMove ⟨_, S⟩ ⟨m, P⟩ := by
  suffices ∀ {p q : SpatialFramedLink × (SphereThree → SphereThree)},
      Relation.ReflTransGen (SpatialFramedLink.IsGluingStep (ManifoldOrientation.sphere 3)) p q →
      q.1.numComponents = 0 → p.1.IsGluedBy (ManifoldOrientation.sphere 3) p.2 →
      HasRelatedNormalForms P p.1 p.2 by
    obtain ⟨D, -, hs⟩ := g.exists_gluingChain_sphere
    exact this hs rfl g G A u S hc hS
  intro p q h hq
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun g G A u S hc hS => hc.eqvGen_of_numComponents_eq_zero g hq hS
  | @head p₁ p₂ hab _ ih =>
    intro g₁ G A u S hc hS
    obtain ⟨g₂, hs | hs | hs⟩ := hab
    · obtain ⟨G', A', u', S', hc', hS', hmove⟩ := hc.exists_isotopyStep hs g₂ hS
      exact (Relation.EqvGen.rel _ _ hmove).trans _ _ _ (ih g₂ G' A' u' S' hc' hS')
    · obtain ⟨G', A', u', S', hc', hS', hmove⟩ := hc.exists_circleStep hs g₁ g₂ hS
      exact hmove.trans _ _ _ (ih g₂ G' A' u' S' hc' hS')
    · obtain ⟨G', A', u', S', hc', hS', hmove⟩ := hc.exists_circleStep' hs g₂ g₁ hS
      exact (Relation.EqvGen.symm _ _ hmove).trans _ _ _ (ih g₂ G' A' u' S' hc' hS')

end FiniteTypeFoundations.RelativeKirby

end
