/-
Surgery on two separated links gives the sum of two manifolds along a sphere.
-/
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.SumGluing

/-!
# Surgery on two links for a sum of manifolds

A closed oriented three-manifold is the sum of two others along a sphere when it is covered by
the exteriors of a ball in each, which meet in the collars alone, where the charts of the balls
differ by the turn.  If the two summands are surgeries on links that see the balls in the standard
chart and in the chart of the pole, the union of the links has the sum as its surgery.  Colours and
graphs play no part.

## Main definitions

* `DGGPR.SphereSum.IsExteriorEmbedding`, `DGGPR.SphereSum.IsJoinedSum`.

## Main results

* `DGGPR.SphereSum.IsJoinedSum.exists_gluing`.
-/

noncomputable section

open Set Function Metric Filter
open Canon
open scoped Real Manifold ContDiff Topology

namespace DGGPR.SphereSum

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The map `e` carries the part of `Y` outside `B` into `X` by positive local diffeomorphisms. -/
structure IsExteriorEmbedding (X Y : ClosedOrientedManifold 3) (B : Set Y.carrier)
    (e : Y.carrier → X.carrier) : Prop where
  /-- Outside the set it is a local diffeomorphism. -/
  isLocalDiffeomorphAt : ∀ p ∉ B, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ e p
  /-- Outside the set it is positive. -/
  positive : ∀ p ∉ B, PreservesOrientationAt Y.orientation X.orientation e p

/-- `X` is the sum of `Y₁` and `Y₂` along a sphere: it is covered by the exteriors of the unit
balls of the charts, which meet in the collars alone, where the charts differ by the turn. -/
structure IsJoinedSum (X Y₁ Y₂ : ClosedOrientedManifold 3) (φ₁ : E3 → Y₁.carrier)
    (φ₂ : E3 → Y₂.carrier) (e₁ : Y₁.carrier → X.carrier) (e₂ : Y₂.carrier → X.carrier) :
    Prop where
  /-- The first chart is injective. -/
  injective₁ : Injective φ₁
  /-- The second chart is injective. -/
  injective₂ : Injective φ₂
  /-- The exterior of the first ball. -/
  exterior₁ : IsExteriorEmbedding X Y₁ (φ₁ '' closedBall 0 1) e₁
  /-- The exterior of the second ball. -/
  exterior₂ : IsExteriorEmbedding X Y₂ (φ₂ '' closedBall 0 1) e₂
  /-- The first exterior is embedded. -/
  injOn₁ : InjOn e₁ (φ₁ '' closedBall 0 1)ᶜ
  /-- The second exterior is embedded. -/
  injOn₂ : InjOn e₂ (φ₂ '' closedBall 0 1)ᶜ
  /-- In the collars the charts differ by the turn. -/
  turn : ∀ v ∈ collarShell, e₁ (φ₁ v) = e₂ (φ₂ (sphereTurn v))
  /-- The exteriors cover. -/
  cover : e₁ '' (φ₁ '' closedBall 0 1)ᶜ ∪ e₂ '' (φ₂ '' closedBall 0 1)ᶜ = univ
  /-- The exteriors meet in the collars alone. -/
  overlap : e₁ '' (φ₁ '' closedBall 0 1)ᶜ ∩ e₂ '' (φ₂ '' closedBall 0 1)ᶜ ⊆
    e₁ '' (φ₁ '' collarShell)

variable {X Y₁ Y₂ : ClosedOrientedManifold 3} {φ₁ : E3 → Y₁.carrier} {φ₂ : E3 → Y₂.carrier}
  {e₁ : Y₁.carrier → X.carrier} {e₂ : Y₂.carrier → X.carrier}
  {L₁ L₂ : SpatialFramedLink} {τ₁ : Fin L₁.numComponents → ℝ × ℂ → E3}
  {τ₂ : Fin L₂.numComponents → ℝ × ℂ → E3} {ψ₁ : SphereThree → Y₁.carrier}
  {ψ₂ : SphereThree → Y₂.carrier}
  {σ₁ : Fin L₁.numComponents → ℝ × ℂ → Y₁.carrier}
  {σ₂ : Fin L₂.numComponents → ℝ × ℂ → Y₂.carrier}

/-- A point of a triple whose capped ball is seen in the standard chart lies outside the ball of
radius one when its point in the sphere does. -/
lemma notMem_ball_of_chart (hg₁ : L₁.toLink.IsSurgeryGluing Y₁.orientation τ₁ ψ₁ σ₁)
    (hk₁ : ∀ w ∈ closedBall (0 : E3) 4,
      toSphereThree w ∉ L₁.toLink.sphereImage ∧ ψ₁ (toSphereThree w) = φ₁ w)
    {q : SphereThree} (hq : q ∉ toSphereThree '' closedBall (0 : E3) 1)
    (hqL : q ∉ L₁.toLink.sphereImage) : ψ₁ q ∉ φ₁ '' closedBall 0 1 := by
  rintro ⟨v, hv, e⟩
  have hv4 : v ∈ closedBall (0 : E3) 4 := closedBall_subset_closedBall (by norm_num) hv
  exact hq ⟨v, hv, hg₁.exterior_injective (hk₁ v hv4).1 hqL ((hk₁ v hv4).2.trans e)⟩

/-- A point of a triple whose capped ball is seen about the pole lies outside the ball of radius
one when its point in space lies in the ball of radius four. -/
lemma notMem_ball_of_turnChart (hg₂ : L₂.toLink.IsSurgeryGluing Y₂.orientation τ₂ ψ₂ σ₂)
    (hk₂ : ∀ v ∈ closedBall (0 : E3) 4,
      turnChart v ∉ L₂.toLink.sphereImage ∧ ψ₂ (turnChart v) = φ₂ v)
    {w : E3} (hw : ‖w‖ < 4) (hwL : toSphereThree w ∉ L₂.toLink.sphereImage) :
    ψ₂ (toSphereThree w) ∉ φ₂ '' closedBall 0 1 := by
  rintro ⟨v, hv, e⟩
  have hv4 : v ∈ closedBall (0 : E3) 4 := closedBall_subset_closedBall (by norm_num) hv
  exact turnChart_ne_of_norm_lt hw hv
    (hg₂.exterior_injective (hk₂ v hv4).1 hwL ((hk₂ v hv4).2.trans e))

open scoped Classical in
/-- **Surgery on two separated links gives the sum.** The gluing map is that of the first triple
outside the unit ball and that of the second inside the ball of radius four, each followed by the
map of the exterior. -/
theorem IsJoinedSum.exists_gluing (h : IsJoinedSum X Y₁ Y₂ φ₁ φ₂ e₁ e₂)
    (hg₁ : L₁.toLink.IsSurgeryGluing Y₁.orientation τ₁ ψ₁ σ₁)
    (hτ₁ : L₁.toLink.HasTubeFramings τ₁ L₁.framingNumber)
    (hg₂ : L₂.toLink.IsSurgeryGluing Y₂.orientation τ₂ ψ₂ σ₂)
    (hτ₂ : L₂.toLink.HasTubeFramings τ₂ L₂.framingNumber)
    (hk₁ : ∀ w ∈ closedBall (0 : E3) 4,
      toSphereThree w ∉ L₁.toLink.sphereImage ∧ ψ₁ (toSphereThree w) = φ₁ w)
    (hk₂ : ∀ v ∈ closedBall (0 : E3) 4,
      turnChart v ∉ L₂.toLink.sphereImage ∧ ψ₂ (turnChart v) = φ₂ v)
    (hd₁ : ∀ i p, τ₁ i p ∉ closedBall (0 : E3) 4) (hd₂ : ∀ i p, τ₂ i p ∈ ball (0 : E3) 1)
    (hap : L₁.IsApart L₂) :
    ∃ (ψ : SphereThree → X.carrier)
      (σ : Fin (L₁.join L₂ hap).numComponents → ℝ × ℂ → X.carrier),
      (L₁.join L₂ hap).toLink.HasTubeFramings (Fin.append τ₁ τ₂)
        (L₁.join L₂ hap).framingNumber ∧
      (L₁.join L₂ hap).toLink.IsSurgeryGluing X.orientation (Fin.append τ₁ τ₂) ψ σ ∧
      (∀ q ∉ toSphereThree '' closedBall (0 : E3) 1, ψ q = e₁ (ψ₁ q)) ∧
      (∀ w ∈ ball (0 : E3) 4, toSphereThree w ∉ L₂.toLink.sphereImage →
        ψ (toSphereThree w) = e₂ (ψ₂ (toSphereThree w))) ∧
      (∀ i, σ (Fin.castAdd _ i) = e₁ ∘ σ₁ i) ∧ ∀ j, σ (Fin.natAdd _ j) = e₂ ∘ σ₂ j := by
  set L := L₁.join L₂ hap
  set ψ : SphereThree → X.carrier := fun q =>
    if q ∈ toSphereThree '' closedBall (0 : E3) 1 then e₂ (ψ₂ q) else e₁ (ψ₁ q)
  have hcirc : ∀ i t, L₁.curve i t ∉ closedBall (0 : E3) 4 := fun i t => by
    rw [← hg₁.tubes.core i t]; exact hd₁ i _
  have hcirc₂ : ∀ j t, L₂.curve j t ∈ ball (0 : E3) 1 := fun j t => by
    rw [← hg₂.tubes.core j t]; exact hd₂ j _
  have hL : L.toLink.sphereImage = L₁.toLink.sphereImage ∪ L₂.toLink.sphereImage := by
    rw [Link.sphereImage, SpatialFramedLink.image_join, image_union]
    rfl
  have hin : ∀ {w : E3}, ‖w‖ ≤ 4 → toSphereThree w ∉ L₁.toLink.sphereImage := fun {w} hw =>
    (hk₁ w (mem_closedBall_zero_iff.2 hw)).1
  -- the two descriptions agree on the collar
  have hψ₁ : ∀ q ∉ toSphereThree '' closedBall (0 : E3) 1, ψ q = e₁ (ψ₁ q) := fun q hq =>
    if_neg hq
  have hψ₂ : ∀ w ∈ ball (0 : E3) 4, ψ (toSphereThree w) = e₂ (ψ₂ (toSphereThree w)) := by
    intro w hw
    by_cases h1 : w ∈ closedBall (0 : E3) 1
    · exact if_pos (mem_image_of_mem _ h1)
    · have hwn : 1 < ‖w‖ := not_le.1 fun h' => h1 (mem_closedBall_zero_iff.2 h')
      obtain ⟨e, hm⟩ := toSphereThree_eq_turnChart hwn.le
      rw [hψ₁ _ fun ⟨v, hv, e⟩ => h1 (toSphereThree_injective e ▸ hv),
        (hk₁ w (ball_subset_closedBall hw)).2, e, (hk₂ _ hm).2]
      exact h.turn w ⟨hwn, mem_ball_zero_iff.1 hw⟩
  have hcase : ∀ q, q ∉ toSphereThree '' closedBall (0 : E3) 1 ∨
      ∃ w ∈ closedBall (0 : E3) 1, q = toSphereThree w := fun q =>
    (em (q ∈ toSphereThree '' closedBall (0 : E3) 1)).symm.imp id
      fun ⟨w, hw, e⟩ => ⟨w, hw, e.symm⟩
  have hsub : closedBall (0 : E3) 1 ⊆ ball 0 4 := closedBall_subset_ball (by norm_num)
  -- a point in both images comes from the collar
  have hmeet : ∀ p ∉ φ₁ '' closedBall 0 1, ∀ p' ∉ φ₂ '' closedBall 0 1, e₁ p = e₂ p' →
      ∃ v ∈ collarShell, p = φ₁ v ∧ p' = φ₂ (sphereTurn v) := fun p hp p' hp' e => by
    obtain ⟨_, ⟨v, hv, rfl⟩, hpv⟩ := h.overlap ⟨⟨p, hp, rfl⟩, p', hp', e.symm⟩
    have hv' : φ₁ v ∉ φ₁ '' closedBall 0 1 := fun ⟨u, hu, e'⟩ => by
      rw [h.injective₁ e'] at hu
      linarith [mem_closedBall_zero_iff.1 hu, hv.1]
    have hv₂ : φ₂ (sphereTurn v) ∉ φ₂ '' closedBall 0 1 := fun ⟨u, hu, e'⟩ => by
      rw [h.injective₂ e'] at hu
      linarith [mem_closedBall_zero_iff.1 hu, (sphereTurn_mem_collarShell hv).1]
    exact ⟨v, hv, h.injOn₁ hp hv' hpv.symm,
      h.injOn₂ hp' hv₂ (e.symm.trans (hpv.symm.trans (h.turn v hv)))⟩
  have hQ₁ : Disjoint (toSphereThree '' closedBall (0 : E3) 4) L₁.toLink.sphereImage :=
    disjoint_left.2 fun _ ⟨w, hw, e⟩ => e ▸ (hk₁ w hw).1
  have hQ₂ : Disjoint (turnChart '' closedBall (0 : E3) 4) L₂.toLink.sphereImage :=
    disjoint_left.2 fun _ ⟨w, hw, e⟩ => e ▸ (hk₂ w hw).1
  have hs₁ : ∀ i p, σ₁ i p ∉ φ₁ '' closedBall 0 4 := fun i p ⟨v, hv, e⟩ =>
    hg₁.solid_notMem hQ₁ (i := i) (fun p ⟨w, hw, e⟩ => hd₁ i p (toSphereThree_injective e ▸ hw)) p
      ⟨_, mem_image_of_mem _ hv, ((hk₁ v hv).2).trans e⟩
  have hs₂ : ∀ j p, σ₂ j p ∉ φ₂ '' closedBall 0 4 := fun j p ⟨v, hv, e⟩ =>
    hg₂.solid_notMem hQ₂ (i := j) (fun p ⟨w, hw, e⟩ => by
      rcases eq_or_ne w 0 with rfl | hw0
      · exact toSphereThree_ne_northPole _ (e.symm.trans turnChart_zero)
      · rw [turnChart_eq hw0] at e
        have hn := mem_ball_zero_iff.1 (hd₂ j p)
        rw [← toSphereThree_injective e, norm_sphereTurn,
          div_lt_one (norm_pos_iff.2 hw0)] at hn
        linarith [mem_closedBall_zero_iff.1 hw]) p
      ⟨_, mem_image_of_mem _ hv, ((hk₂ v hv).2).trans e⟩
  have hb14 : ∀ {Y : Type} (φ : E3 → Y), φ '' closedBall 0 1 ⊆ φ '' closedBall 0 4 :=
    fun φ => image_mono (closedBall_subset_closedBall (by norm_num))
  have hpre : ∀ q, q ∉ L.toLink.sphereImage →
      q ∉ L₁.toLink.sphereImage ∧ q ∉ L₂.toLink.sphereImage := fun q hq =>
    ⟨fun h' => hq (hL ▸ .inl h'), fun h' => hq (hL ▸ .inr h')⟩
  have hopen₁ : ∀ q ∉ toSphereThree '' closedBall (0 : E3) 1, ψ =ᶠ[𝓝 q] e₁ ∘ ψ₁ := fun q hq =>
    eventually_of_mem (((isCompact_closedBall (0 : E3) 1).image continuous_toSphereThree).isClosed
      |>.isOpen_compl.mem_nhds hq) hψ₁
  have hdiff : ∀ q ∉ L.toLink.sphereImage, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ψ q ∧
      ∀ w, q = toSphereThree w → IsPositiveFrame (X.orientation.orient (ψ q))
        fun i => differential 𝓘(ℝ, E3) (𝓡 3) (ψ ∘ toSphereThree) w
          (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) 1) := by
    intro q hq
    obtain ⟨hq₁, hq₂⟩ := hpre q hq
    have frame : ∀ {Y : ClosedOrientedManifold 3} {L' : SpatialFramedLink}
        {τ' : Fin L'.numComponents → ℝ × ℂ → E3} {ψ' : SphereThree → Y.carrier}
        {σ' : Fin L'.numComponents → ℝ × ℂ → Y.carrier}
        {B : Set Y.carrier} {e : Y.carrier → X.carrier},
        L'.toLink.IsSurgeryGluing Y.orientation τ' ψ' σ' → IsExteriorEmbedding X Y B e →
        q ∉ L'.toLink.sphereImage → ψ' q ∉ B → ψ =ᶠ[𝓝 q] e ∘ ψ' →
        IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ψ q ∧
          ∀ w, q = toSphereThree w → IsPositiveFrame (X.orientation.orient (ψ q))
            fun i => differential 𝓘(ℝ, E3) (𝓡 3) (ψ ∘ toSphereThree) w
              (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) 1) := by
      intro Y L' τ' ψ' σ' B e hg he hq' hB hev
      refine ⟨((hg.exterior_localDiffeomorph q hq').comp (hg := he.isLocalDiffeomorphAt _ hB)
        ).congr_of_eventuallyEq hev, ?_⟩
      rintro w rfl
      have hw : w ∉ L'.toLink.image := fun h' => hq' (mem_image_of_mem _ h')
      have hd : MDifferentiableAt 𝓘(ℝ, E3) (𝓡 3) (ψ' ∘ toSphereThree) w :=
        ((hg.exterior_localDiffeomorph _ hq').mdifferentiableAt (by simp)).comp w
          (contMDiff_toSphereThree.mdifferentiableAt (by simp))
      have hev' : ψ ∘ toSphereThree =ᶠ[𝓝 w] e ∘ (ψ' ∘ toSphereThree) :=
        hev.comp_tendsto continuous_toSphereThree.continuousAt
      obtain ⟨hr, hp⟩ := he.positive _ hB
      rw [hev.self_of_nhds, differential, hev'.mfderiv_eq,
        mfderiv_comp w ((he.isLocalDiffeomorphAt _ hB).mdifferentiableAt (by simp)) hd]
      exact (hp _).1 (hg.exterior_oriented w hw)
    rcases hcase q with hout | ⟨w, hw, rfl⟩
    · exact frame hg₁ h.exterior₁ hq₁ (notMem_ball_of_chart hg₁ hk₁ hout hq₁) (hopen₁ q hout)
    · refine frame hg₂ h.exterior₂ hq₂
        (notMem_ball_of_turnChart hg₂ hk₂ (mem_ball_zero_iff.1 (hsub hw)) hq₂) ?_
      have ho : toSphereThree '' ball (0 : E3) 4 ∈ 𝓝 (toSphereThree w) :=
        isOpenEmbedding_toSphereThree.isOpenMap.image_mem_nhds
          (isOpen_ball.mem_nhds (hsub hw))
      exact eventually_of_mem ho fun _ ⟨v, hv, e⟩ => e ▸ hψ₂ v hv
  -- the gluing
  refine ⟨ψ, Fin.append (fun i => e₁ ∘ σ₁ i) fun j => e₂ ∘ σ₂ j,
    SpatialFramedLink.hasTubeFramings_join hap hτ₁ hτ₂ fun i j p q e =>
      hd₁ i p (e ▸ closedBall_subset_closedBall (by norm_num) (ball_subset_closedBall (hd₂ j q))),
    ?_, hψ₁, fun w hw _ => hψ₂ w hw, fun i => Fin.append_left .., fun j => Fin.append_right ..⟩
  refine
    { tubes := (SpatialFramedLink.hasTubeFramings_join hap hτ₁ hτ₂ fun i j p q e =>
        hd₁ i p (e ▸ closedBall_subset_closedBall (by norm_num)
          (ball_subset_closedBall (hd₂ j q)))).1
      exterior_localDiffeomorph := fun q hq => (hdiff q hq).1
      exterior_injective := ?_
      exterior_oriented := fun w hw => (hdiff _ fun h' => hw
        (toSphereThree_injective.mem_set_image.1 h')).2 w rfl
      solid_localDiffeomorph := ?_
      solid_periodic := ?_
      gluing := ?_
      core_eq_imp := ?_
      core_notMem := ?_
      cover := ?_ }
  · -- injective
    intro q hq q' hq' e
    obtain ⟨hq₁, hq₂⟩ := hpre q hq
    obtain ⟨hq₁', hq₂'⟩ := hpre q' hq'
    have cross : ∀ {q : SphereThree} {w : E3}, q ∉ toSphereThree '' closedBall (0 : E3) 1 →
        q ∉ L₁.toLink.sphereImage → w ∈ closedBall (0 : E3) 1 →
        toSphereThree w ∉ L₂.toLink.sphereImage → ψ q ≠ ψ (toSphereThree w) := by
      intro q w hout hq₁ hw hw₂ e
      rw [hψ₁ q hout, hψ₂ w (hsub hw)] at e
      obtain ⟨v, hv, -, e'⟩ := hmeet _ (notMem_ball_of_chart hg₁ hk₁ hout hq₁) _
        (notMem_ball_of_turnChart hg₂ hk₂ (mem_ball_zero_iff.1 (hsub hw)) hw₂) e
      obtain ⟨hv', hm⟩ := toSphereThree_eq_turnChart hv.1.le
      have hwv : w = v := toSphereThree_injective
        (hg₂.exterior_injective hw₂ (hv' ▸ (hk₂ _ hm).1) (e'.trans (hv' ▸ (hk₂ _ hm).2).symm))
      linarith [hwv ▸ mem_closedBall_zero_iff.1 hw, hv.1]
    rcases hcase q with hout | ⟨w, hw, rfl⟩ <;> rcases hcase q' with hout' | ⟨w', hw', rfl⟩
    · rw [hψ₁ q hout, hψ₁ q' hout'] at e
      exact hg₁.exterior_injective hq₁ hq₁' (h.injOn₁ (notMem_ball_of_chart hg₁ hk₁ hout hq₁)
        (notMem_ball_of_chart hg₁ hk₁ hout' hq₁') e)
    · exact absurd e (cross hout hq₁ hw' hq₂')
    · exact absurd e.symm (cross hout' hq₁' hw hq₂)
    · rw [hψ₂ w (hsub hw), hψ₂ w' (hsub hw')] at e
      exact hg₂.exterior_injective hq₂ hq₂' (h.injOn₂
        (notMem_ball_of_turnChart hg₂ hk₂ (mem_ball_zero_iff.1 (hsub hw)) hq₂)
        (notMem_ball_of_turnChart hg₂ hk₂ (mem_ball_zero_iff.1 (hsub hw')) hq₂') e)
  · intro i p
    induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      exact (hg₁.solid_localDiffeomorph i p).comp
        (hg := h.exterior₁.isLocalDiffeomorphAt _ fun hm => hs₁ i p (hb14 φ₁ hm))
    | right j =>
      rw [Fin.append_right]
      exact (hg₂.solid_localDiffeomorph j p).comp
        (hg := h.exterior₂.isLocalDiffeomorphAt _ fun hm => hs₂ j p (hb14 φ₂ hm))
  · intro i a b
    induction i using Fin.addCases <;> simp [hg₁.solid_periodic, hg₂.solid_periodic]
  · intro i a u ρ hρ
    induction i using Fin.addCases with
    | left i =>
      simp only [Fin.append_left, comp_apply]
      rw [hg₁.gluing i a u ρ hρ, hψ₁]
      exact fun ⟨w, hw, e⟩ => hd₁ i _ (toSphereThree_injective e ▸
        closedBall_subset_closedBall (by norm_num) hw)
    | right j =>
      simp only [Fin.append_right, comp_apply]
      rw [hg₂.gluing j a u ρ hρ, hψ₂ _ (ball_subset_ball (by norm_num) (hd₂ j _))]
  · intro i j s u e
    have cross : ∀ i j s u, e₁ (σ₁ i (s, 0)) ≠ e₂ (σ₂ j (u, 0)) := fun i j s u e => by
      obtain ⟨v, hv, hv', -⟩ := hmeet _ (fun hm => hs₁ i _ (hb14 φ₁ hm)) _
        (fun hm => hs₂ j _ (hb14 φ₂ hm)) e
      exact hs₁ i _ ⟨v, mem_closedBall_zero_iff.2 hv.2.le, hv'.symm⟩
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [Fin.append_left, Fin.append_right, comp_apply] at e
    · obtain ⟨rfl, hk⟩ := hg₁.core_eq_imp _ _ s u
        (h.injOn₁ (fun hm => hs₁ _ _ (hb14 φ₁ hm)) (fun hm => hs₁ _ _ (hb14 φ₁ hm)) e)
      exact ⟨rfl, hk⟩
    · exact absurd e (cross _ _ s u)
    · exact absurd e.symm (cross _ _ u s)
    · obtain ⟨rfl, hk⟩ := hg₂.core_eq_imp _ _ s u
        (h.injOn₂ (fun hm => hs₂ _ _ (hb14 φ₂ hm)) (fun hm => hs₂ _ _ (hb14 φ₂ hm)) e)
      exact ⟨rfl, hk⟩
  · rintro i a ⟨q, hq, e⟩
    obtain ⟨hq₁, hq₂⟩ := hpre q hq
    induction i using Fin.addCases with
    | left i =>
      simp only [Fin.append_left, comp_apply] at e
      rcases hcase q with hout | ⟨w, hw, rfl⟩
      · rw [hψ₁ q hout] at e
        exact hg₁.core_notMem i a ⟨q, hq₁, h.injOn₁ (notMem_ball_of_chart hg₁ hk₁ hout hq₁)
          (fun hm => hs₁ i _ (hb14 φ₁ hm)) e⟩
      · rw [hψ₂ w (hsub hw)] at e
        obtain ⟨v, hv, hv', -⟩ := hmeet _ (fun hm => hs₁ i _ (hb14 φ₁ hm)) _
          (notMem_ball_of_turnChart hg₂ hk₂ (mem_ball_zero_iff.1 (hsub hw)) hq₂) e.symm
        exact hs₁ i _ ⟨v, mem_closedBall_zero_iff.2 hv.2.le, hv'.symm⟩
    | right j =>
      simp only [Fin.append_right, comp_apply] at e
      rcases hcase q with hout | ⟨w, hw, rfl⟩
      · rw [hψ₁ q hout] at e
        obtain ⟨v, hv, -, hv'⟩ := hmeet _ (notMem_ball_of_chart hg₁ hk₁ hout hq₁) _
          (fun hm => hs₂ j _ (hb14 φ₂ hm)) e
        exact hs₂ j _ ⟨_, mem_closedBall_zero_iff.2 (sphereTurn_mem_collarShell hv).2.le, hv'.symm⟩
      · rw [hψ₂ w (hsub hw)] at e
        exact hg₂.core_notMem j a ⟨_, hq₂, h.injOn₂
          (notMem_ball_of_turnChart hg₂ hk₂ (mem_ball_zero_iff.1 (hsub hw)) hq₂)
          (fun hm => hs₂ j _ (hb14 φ₂ hm)) e⟩
  · intro y
    rcases h.cover.ge (mem_univ y) with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · rcases hg₁.cover p with ⟨q, hq, rfl⟩ | ⟨i, a, rfl⟩
      · have hout : q ∉ toSphereThree '' closedBall (0 : E3) 1 := fun ⟨w, hw, e⟩ => hp
          ⟨w, hw, by rw [← (hk₁ w (closedBall_subset_closedBall (by norm_num) hw)).2, e]⟩
        refine .inl ⟨q, ?_, hψ₁ q hout⟩
        rw [hL]
        exact fun hm => hm.elim hq fun ⟨w, hw, e⟩ => by
          obtain ⟨j, b, rfl⟩ := mem_iUnion.1 hw
          exact hout ⟨_, ball_subset_closedBall (hcirc₂ j b), e⟩
      · exact .inr ⟨Fin.castAdd _ i, a, by simp⟩
    · rcases hg₂.cover p with ⟨q, hq, rfl⟩ | ⟨j, a, rfl⟩
      · have hqN : q ≠ SphereThree.northPole := fun e => hp ⟨0, mem_closedBall_self zero_le_one,
          (hk₂ 0 (mem_closedBall_self (by norm_num))).2.symm.trans
            (congrArg ψ₂ (turnChart_zero.trans e.symm))⟩
        obtain ⟨w, rfl⟩ : ∃ w, q = toSphereThree w :=
          ⟨_, (toSphereThree_ofSphereThree hqN).symm⟩
        have hw : w ∈ ball (0 : E3) 4 := by
          refine mem_ball_zero_iff.2 (not_le.1 fun h4 => hp ?_)
          obtain ⟨e, hm⟩ := toSphereThree_eq_turnChart (w := w) (by linarith)
          refine ⟨sphereTurn w, mem_closedBall_zero_iff.2 ?_, by rw [← (hk₂ _ hm).2, ← e]⟩
          rw [norm_sphereTurn]
          exact div_le_one_of_le₀ h4 (norm_nonneg _)
        refine .inl ⟨_, ?_, hψ₂ w hw⟩
        rw [hL]
        exact fun hm => hm.elim (hin (mem_ball_zero_iff.1 hw).le) hq
      · exact .inr ⟨Fin.natAdd _ j, a, by simp⟩

end DGGPR.SphereSum

end
