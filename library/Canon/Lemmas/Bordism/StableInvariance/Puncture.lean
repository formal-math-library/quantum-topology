/-
Bordisms with a ball removed.
-/
import Canon.Lemmas.Bordism.SphereLagrangian
import Canon.Lemmas.Bordism.StableInvariance.Ball
import Canon.Lemmas.Bordism.StableInvariance.Domain
import Canon.Lemmas.Bordism.StableInvariance.Radial

/-!
# Punctures of a bordism

A puncture of a bordism with empty source is what remains when the open unit ball of a positive
ball is removed, read as a bordism from the sphere.

## Main definitions

* `BordismB.IsPuncture W i V`.

## Main results

* `BordismB.exists_isGluing_ball`: the cut along the unit sphere of a ball.
* `BordismB.exists_isPuncture`, `BordismB.IsPuncture.connectedSpace`: existence and
  connectedness.
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace Topology.IsOpenEmbedding

/-- A continuous function which is constant outside a compact set extends by that constant along
an open embedding to a continuous function. -/
theorem continuous_extend_const {A X Y : Type*} [TopologicalSpace A] [TopologicalSpace X]
    [T2Space X] [TopologicalSpace Y] {i : A → X} (hi : IsOpenEmbedding i) {h : A → Y}
    (hh : Continuous h) {C : Set A} (hC : IsCompact C) {y : Y} (hout : ∀ a ∉ C, h a = y) :
    Continuous (Function.extend i h fun _ => y) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ range i
  · obtain ⟨a, rfl⟩ := hx
    refine hi.continuousAt_iff.1 ?_
    rw [show (Function.extend i h fun _ => y) ∘ i = h from
      funext fun b => hi.injective.extend_apply _ _ b]
    exact hh.continuousAt
  · refine (continuousAt_const (y := y)).congr ?_
    filter_upwards [(hC.image hi.continuous).isClosed.isOpen_compl.mem_nhds
      (fun h' => hx (image_subset_range _ _ h') : x ∉ i '' C)] with z hz
    by_cases hz' : z ∈ range i
    · obtain ⟨a, rfl⟩ := hz'
      rw [hi.injective.extend_apply, hout a fun ha => hz ⟨a, ha, rfl⟩]
    · rw [Function.extend_apply' _ _ _ hz']

end Topology.IsOpenEmbedding

namespace BordismB

variable {m : ℕ} {N : ClosedOrientedManifold m}

/-- A collar eventually stays in an open set which contains the boundary it parametrises. -/
theorem exists_collar_mapsTo {M' N' : ClosedOrientedManifold m} (W : BordismB M' N')
    {L : ClosedOrientedManifold m} {c : EuclideanHalfSpace 1 × L.carrier → W.carrier}
    (hc : Continuous c) {O : Set W.carrier} (hO : IsOpen O)
    (hb : ∀ y, c (Manifold.halfLineMk 0, y) ∈ O) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × L.carrier, p.1.1 0 < ε → c p ∈ O := by
  have h : ∀ᶠ t in 𝓝 (Manifold.halfLineMk 0), ∀ y : L.carrier, c (t, y) ∈ O := by
    refine (isCompact_univ (X := L.carrier)).eventually_forall_of_forall_eventually
      (P := fun t y => c (t, y) ∈ O) (fun y _ => ?_) |>.mono fun t ht y => ht y (mem_univ y)
    exact (hc.continuousAt).eventually (hO.mem_nhds (hb y))
  obtain ⟨U, hU, hUo, h0U⟩ := eventually_nhds_iff.1 h
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1
    (hUo.preimage Manifold.continuous_halfLineMk) 0 h0U
  refine ⟨ε, hε, fun p hp => ?_⟩
  have hp' := hU _ (hεU (a := Manifold.halfLineCoord p.1) ?_) p.2
  · rwa [Manifold.halfLineMk_coord] at hp'
  · rw [mem_ball_zero_iff, Real.norm_of_nonneg (Manifold.halfLineCoord_nonneg p.1)]
    exact hp

/-- A collar eventually avoids a compact set which misses the boundary. -/
theorem exists_collar_avoid {M' N' : ClosedOrientedManifold m} (W : BordismB M' N')
    {L : ClosedOrientedManifold m} {c : EuclideanHalfSpace 1 × L.carrier → W.carrier}
    (hc : Continuous c) (hb : ∀ y, c (Manifold.halfLineMk 0, y) ∈ (𝓡∂ (m + 1)).boundary W.carrier)
    {K : Set W.carrier} (hK : IsClosed K) (hd : ∀ x ∈ K, x ∉ (𝓡∂ (m + 1)).boundary W.carrier) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × L.carrier, p.1.1 0 < ε → c p ∉ K :=
  exists_collar_mapsTo W hc hK.isOpen_compl fun y h => hd _ h (hb y)

/-- The incoming end lies in the boundary. -/
theorem inEnd_mem_boundary {M' N' : ClosedOrientedManifold m} (W : BordismB M' N')
    (x : M'.carrier) : W.inEnd x ∈ (𝓡∂ (m + 1)).boundary W.carrier := by
  rw [W.boundary_eq]
  exact Or.inl ⟨_, Manifold.halfLineCoord_mk_of_nonneg le_rfl, rfl⟩

/-- The outgoing end lies in the boundary. -/
theorem outEnd_mem_boundary {M' N' : ClosedOrientedManifold m} (W : BordismB M' N')
    (y : N'.carrier) : W.outEnd y ∈ (𝓡∂ (m + 1)).boundary W.carrier := by
  rw [W.boundary_eq]
  exact Or.inr ⟨_, Manifold.halfLineCoord_mk_of_nonneg le_rfl, rfl⟩

/-- `V` is the bordism `W` without the open unit ball of the ball `i`, read from the sphere. -/
def IsPuncture (W : BordismB (ClosedOrientedManifold.empty m) N)
    (i : EuclideanSpace ℝ (Fin (m + 1)) → W.carrier)
    (V : BordismB (ClosedOrientedManifold.sphere m) N) : Prop :=
  W.IsBall i ∧ ∃ j : V.carrier → W.carrier, IsDomain W.orientation V j ∧
    range j = (i '' ball 0 1)ᶜ ∧
    (∀ z : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      j (V.inEnd z) = i (z : EuclideanSpace ℝ (Fin (m + 1)))) ∧
    ∀ y, j (V.outEnd y) = W.outEnd y

variable {W W' : BordismB (ClosedOrientedManifold.empty m) N}
  {i i' : EuclideanSpace ℝ (Fin (m + 1)) → W.carrier}

/-- Every ball cuts the bordism into two domains, the closed unit ball and what lies off the open
one, whose gluing it is. -/
theorem exists_isGluing_ball (hm : 0 < m) (hi : W.IsBall i) :
    ∃ (B : BordismB (ClosedOrientedManifold.empty m) (ClosedOrientedManifold.sphere m))
      (V : BordismB (ClosedOrientedManifold.sphere m) N) (j₁ : B.carrier → W.carrier)
      (j : V.carrier → W.carrier),
      IsGluing B V W j₁ j ∧ IsDomain W.orientation V j ∧ range j₁ = i '' closedBall 0 1 ∧
      range j = (i '' ball 0 1)ᶜ ∧
      (∀ z : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
        j (V.inEnd z) = i (z : EuclideanSpace ℝ (Fin (m + 1)))) ∧
      ∀ y, j (V.outEnd y) = W.outEnd y := by
  let β : ℝ × (ClosedOrientedManifold.sphere m).carrier → W.carrier := i ∘ Manifold.radial
  let h : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun v => min (‖v‖ - 1) 1
  let g : W.carrier → ℝ := Function.extend i h fun _ => 1
  have hgi : ∀ v, g (i v) = min (‖v‖ - 1) 1 := fun v => hi.2.1.extend_apply _ _ v
  have hout : ∀ v ∉ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 2, h v = 1 := fun v hv => by
    rw [mem_closedBall_zero_iff, not_le] at hv
    exact min_eq_right (by linarith)
  have hg : Continuous g := hi.isOpenEmbedding.continuous_extend_const
    (by fun_prop) (isCompact_closedBall 0 2) hout
  have hone : ∀ x ∉ i '' closedBall 0 2, g x = 1 := fun x hx => by
    by_cases hr : x ∈ range i
    · obtain ⟨v, rfl⟩ := hr
      rw [hgi]
      exact hout v fun hv => hx ⟨v, hv, rfl⟩
    · exact Function.extend_apply' _ _ _ hr
  have hlt : ∀ {p : ℝ × (ClosedOrientedManifold.sphere m).carrier}, |p.1| < 1 / 2 → -1 < p.1 :=
    fun hp => by linarith [(abs_lt.1 hp).1]
  obtain ⟨ε, hε, hav⟩ := exists_collar_avoid W W.isLocalDiffeomorph_outCollar.contMDiff.continuous
    (fun y => outEnd_mem_boundary W y)
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 2).image
      hi.1.contMDiff.continuous).isClosed (fun x ⟨v, _, hv⟩ => hv ▸ hi.notMem_boundary v)
  obtain ⟨W₁, V, j₁, j, hG, -, hj, hr₁, hr, -, hin, -, hend⟩ :=
    exists_cut_isGluing (L := ClosedOrientedManifold.sphere m) W β g (δ := 1 / 2) (by norm_num) hg
      (fun p hp => IsLocalDiffeomorphAt.comp _ _
        (Manifold.isLocalDiffeomorphAt_radial (hlt hp)) (hi.1 _))
      (fun p hp q hq hpq => by
        have e : Manifold.radial p = Manifold.radial q := hi.2.1 hpq
        have e1 : p.1 = q.1 := by
          linarith [(Manifold.norm_radial (hlt hp)).symm.trans
            ((congrArg norm e).trans (Manifold.norm_radial (hlt hq)))]
        refine Prod.ext e1 (Subtype.ext ?_)
        simp only [Manifold.radial, e1] at e
        exact smul_right_injective _ (by linarith [hlt (p := q) hq]) e)
      (fun p hp => Manifold.Orientation.PreservesAt.comp
        (Manifold.Orientation.preserves_iff_forall_preservesAt.1 hi.2.2 _)
        (Manifold.preservesAt_radial hm (hlt hp))
        ((hi.1 _).contMDiffAt.mdifferentiableAt (by simp))
        (Manifold.contMDiff_radial.mdifferentiableAt (by simp)))
      (fun p hp => by
        show g (i (Manifold.radial p)) = p.1
        rw [hgi, Manifold.norm_radial (hlt hp), add_sub_cancel_left,
          min_eq_left (by linarith [(abs_lt.1 hp).2])])
      (fun x hx => by
        have hx2 : x ∈ i '' closedBall 0 2 := by
          by_contra h'
          rw [hone x h', abs_one] at hx
          norm_num at hx
        obtain ⟨v, -, rfl⟩ := hx2
        rw [hgi] at hx
        have h1 : |‖v‖ - 1| < 1 / 2 := by
          rcases le_total (‖v‖ - 1) 1 with h | h
          · rwa [min_eq_left h] at hx
          · rw [min_eq_right h, abs_one] at hx
            norm_num at hx
        have hv : v ≠ 0 := by
          rintro rfl
          norm_num at h1
        exact ⟨(‖v‖ - 1, Schoenflies.sphereRetraction m v), h1,
          congrArg i (Manifold.radial_sub_one_retraction hv)⟩)
      ⟨1, one_pos, fun p => isEmptyElim p.2⟩
      ⟨ε, hε, fun p hp => by rw [hone _ (hav p hp)]; norm_num⟩
  refine ⟨W₁, V, j₁, j, hG, hj, ?_, ?_, fun z => ?_, hend⟩
  · rw [hr₁]
    ext x
    simp only [mem_ofPred_eq]
    constructor
    · intro hx
      have hx2 : x ∈ i '' closedBall 0 2 := by
        by_contra h'
        rw [hone x h'] at hx
        linarith
      obtain ⟨v, -, rfl⟩ := hx2
      rw [hgi] at hx
      refine ⟨v, mem_closedBall_zero_iff.2 ?_, rfl⟩
      rcases le_total (‖v‖ - 1) 1 with h | h
      · rw [min_eq_left h] at hx
        linarith
      · rw [min_eq_right h] at hx
        linarith
    · rintro ⟨v, hv, rfl⟩
      rw [mem_closedBall_zero_iff] at hv
      rw [hgi, min_eq_left (by linarith)]
      linarith
  · rw [hr]
    ext x
    simp only [mem_ofPred_eq, mem_compl_iff]
    constructor
    · rintro hx ⟨v, hv, rfl⟩
      rw [mem_ball_zero_iff] at hv
      rw [hgi, min_eq_left (by linarith)] at hx
      linarith
    · intro hx
      by_cases hr' : x ∈ i '' closedBall 0 2
      · obtain ⟨v, -, rfl⟩ := hr'
        rw [hgi]
        refine le_min ?_ zero_le_one
        have : ¬ ‖v‖ < 1 := fun h => hx ⟨v, mem_ball_zero_iff.2 h, rfl⟩
        linarith
      · rw [hone x hr']
        exact zero_le_one
  · refine (hin z).trans ?_
    show i (Manifold.radial (0, z)) = _
    exact congrArg i (by simp [Manifold.radial])

/-- Every ball cuts the bordism into a filling of the sphere and a puncture. -/
theorem exists_filling_puncture (hm : 0 < m) (hi : W.IsBall i) :
    ∃ (B : BordismB (ClosedOrientedManifold.empty m) (ClosedOrientedManifold.sphere m))
      (V : BordismB (ClosedOrientedManifold.sphere m) N),
      W.IsPuncture i V ∧ (Hom.mk B).comp (Hom.mk V) = Hom.mk W := by
  obtain ⟨B, V, _, j, hG, hj, -, hr, hin, hend⟩ := exists_isGluing_ball hm hi
  exact ⟨B, V, ⟨hi, j, hj, hr, hin, hend⟩, Hom.mk_comp_mk_eq_of_isGluing hG⟩

/-- Every ball gives a puncture. -/
theorem exists_isPuncture (hm : 0 < m) (hi : W.IsBall i) :
    ∃ V : BordismB (ClosedOrientedManifold.sphere m) N, W.IsPuncture i V :=
  let ⟨_, V, hV, _⟩ := exists_filling_puncture hm hi
  ⟨V, hV⟩

/-- A diffeomorphism carries a domain to a domain. -/
theorem IsDomain.comp_diffeomorph {M₀ N₀ M₁ N₁ M₂ N₂ : ClosedOrientedManifold m}
    {U : BordismB M₀ N₀} {A : BordismB M₁ N₁} {B : BordismB M₂ N₂} {ι : U.carrier → A.carrier}
    (h : IsDomain A.orientation U ι)
    (ψ : A.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ B.carrier)
    (hψ : A.orientation.Preserves B.orientation ψ) : IsDomain B.orientation U (ψ ∘ ι) :=
  h.comp_left ψ.injective ψ.contMDiff
    (fun {E' _ _ H' _} J {S _ _} f s hf => by
      have := (ψ.symm.contMDiff _).comp s hf
      rwa [← comp_assoc, show (ψ.symm ∘ ψ : A.carrier → A.carrier) = id from
        funext ψ.symm_apply_apply] at this) hψ

/-- A puncture is carried by a diffeomorphism of bordisms. -/
theorem IsPuncture.map {V : BordismB (ClosedOrientedManifold.sphere m) N}
    (h : W.IsPuncture i V) (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W'.carrier)
    (hψ : W.orientation.Preserves W'.orientation ψ) (hout : ∀ y, ψ (W.outEnd y) = W'.outEnd y) :
    W'.IsPuncture (ψ ∘ i) V := by
  obtain ⟨⟨hd, hinj, ho⟩, j, hj, hr, hin, hend⟩ := h
  refine ⟨⟨fun v => IsLocalDiffeomorphAt.comp _ _ (hd v) (ψ.isLocalDiffeomorph _),
    ψ.injective.comp hinj, Manifold.Orientation.preserves_iff_forall_preservesAt.2 fun v =>
      Manifold.Orientation.PreservesAt.comp
        (Manifold.Orientation.preserves_iff_forall_preservesAt.1 hψ _)
        (Manifold.Orientation.preserves_iff_forall_preservesAt.1 ho v)
        (ψ.contMDiff.mdifferentiableAt (by simp)) (hd.contMDiff.mdifferentiableAt (by simp))⟩,
    ψ ∘ j, hj.comp_diffeomorph ψ hψ, ?_,
    fun z => congrArg ψ (hin z), fun y => (congrArg ψ (hend y)).trans (hout y)⟩
  rw [range_comp, hr, image_comp]
  exact image_compl_eq ψ.bijective

/-- A puncture of a connected bordism is connected. -/
theorem IsPuncture.connectedSpace (hm : 0 < m) [ConnectedSpace W.carrier]
    {V : BordismB (ClosedOrientedManifold.sphere m) N} (h : W.IsPuncture i V) :
    ConnectedSpace V.carrier := by
  obtain ⟨hi, j, hj, hr, hin, -⟩ := h
  have : Nonempty V.carrier := ⟨V.inEnd (ClosedOrientedManifold.nonempty_sphere_carrier m).some⟩
  have hemb : IsClosedEmbedding j := hj.2.1.continuous.isClosedEmbedding hj.1
  have hsph : IsPreconnected (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by
      rw [finrank_euclideanSpace_fin]; omega)) 0 zero_le_one).isPreconnected
  refine { toPreconnectedSpace := ⟨?_⟩, toNonempty := inferInstance }
  rw [← hemb.isInducing.isPreconnected_image, image_univ]
  have hK : IsClosed (i '' closedBall 0 1) :=
    ((isCompact_closedBall 0 1).image hi.1.contMDiff.continuous).isClosed
  have hS : i '' sphere 0 1 ⊆ range j := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨V.inEnd (⟨z, hz⟩ : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1), hin _⟩
  have hu : range j ∪ i '' closedBall 0 1 = univ := by
    rw [hr, ← ball_union_sphere, image_union, ← union_assoc, compl_union_self, univ_union]
  have hint : range j ∩ i '' closedBall 0 1 = i '' sphere 0 1 := by
    refine subset_antisymm ?_ (subset_inter hS (image_mono sphere_subset_closedBall))
    rintro _ ⟨hx, v, hv, rfl⟩
    rw [hr] at hx
    refine ⟨v, ?_, rfl⟩
    rw [← closedBall_sdiff_ball]
    exact ⟨hv, fun hb => hx ⟨v, hb, rfl⟩⟩
  rw [isPreconnected_closed_iff]
  intro P Q hP hQ hPQ hPne hQne
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hSpre : IsPreconnected (i '' sphere 0 1) :=
    hsph.image i hi.1.contMDiff.continuous.continuousOn
  -- the sphere lies in one of the two closed sets
  suffices key : ∀ {P Q : Set W.carrier}, IsClosed P → IsClosed Q → range j ⊆ P ∪ Q →
      range j ∩ (P ∩ Q) = ∅ → i '' sphere 0 1 ⊆ P → (range j ∩ Q).Nonempty → False by
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hSpre P Q hP hQ (hS.trans hPQ)
      (subset_empty_iff.1 (hne ▸ inter_subset_inter_left _ hS)) with hsP | hsQ
    · exact key hP hQ hPQ hne hsP hQne
    · exact key hQ hP (union_comm P Q ▸ hPQ) (inter_comm P Q ▸ hne) hsQ hPne
  intro P Q hP hQ hPQ hne hsP hQne
  have hA : IsClosed ((range j ∩ P) ∪ i '' closedBall 0 1) :=
    (hemb.isClosed_range.inter hP).union hK
  have hB : IsClosed (range j ∩ Q) := hemb.isClosed_range.inter hQ
  obtain ⟨q, hq⟩ := hQne
  have hpt : i 0 ∈ i '' closedBall 0 1 := ⟨0, mem_closedBall_self zero_le_one, rfl⟩
  obtain ⟨x, -, (hxA | hxK), hxB⟩ := isPreconnected_closed_iff.1 isPreconnected_univ _ _ hA hB
    (fun x _ => by
      rcases (hu ▸ mem_univ x : x ∈ range j ∪ i '' closedBall 0 1) with hx | hx
      · exact (hPQ hx).imp (fun h => Or.inl ⟨hx, h⟩) fun h => ⟨hx, h⟩
      · exact Or.inl (Or.inr hx))
    ⟨i 0, mem_univ _, Or.inr hpt⟩ ⟨q, mem_univ _, hq⟩
  · exact (hne ▸ ⟨hxA.1, hxA.2, hxB.2⟩ : x ∈ (∅ : Set W.carrier))
  · have hxs : x ∈ i '' sphere 0 1 := hint ▸ ⟨hxB.1, hxK⟩
    exact (hne ▸ ⟨hxB.1, hsP hxs, hxB.2⟩ : x ∈ (∅ : Set W.carrier))

end BordismB
