/-
Lemmas only: the hits of a curve near a hole.
-/
import Canon.Lemmas.BareCurves.HolePassing
import Canon.Lemmas.BareCurves.Node.Gluing
import Canon.Lemmas.BareCurves.NodeHits
import Canon.Lemmas.BareCurves.NoHits

/-!
# Hits near an elliptic node

An interior point of a curve passes the threefold.  The hits of the curve with the chain that leaves
the threefold at this point jump by two; half way lies the number of hits of the curves with a small
hole, which grow out of the node.

## Main results

* `BareCurves.ChainSystem.eventually_forall_mem`: the places of the hits move continuously.
* `BareCurves.ChainSystem.exists_forall_hasHits`: the hits of the moving curve near the node.
* `BareCurves.ChainSystem.exists_hits_hole`: the jump.
-/

open Filter Manifold Metric Module Set SignedZeros SkeinCount Topology TopologicalSpace
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The coordinates of three-space. -/
private abbrev b : Basis (Fin 3) ℝ R3 := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis

variable {F : Set ℂ} {c : ℤˣ}

/-- The sign of a frame of a thickened surface. -/
theorem HasFrameSign.sign_det_eq {m : thickening F} {x y z : R3}
    (h : HasFrameSign (thickeningOrientation F) m x y z c) :
    (SignType.sign (b.det ![x, y, z]) : ℤ) = c := by
  obtain ⟨e, he, h⟩ := h
  let b₀ := b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
  have h1 : b₀.orientation = (thickeningOrientation F).toFun m := Basis.orientation_reindex _ _
  have h2 := (e.orientation_eq_iff_det_pos b₀).1 (he.trans h1.symm)
  have h3 := congrArg (fun f => f (![x, y, z] ∘ finCongr finrank_euclideanSpace_fin))
    (e.det.eq_smul_basis_det b₀)
  have h4 : b₀.det (![x, y, z] ∘ finCongr finrank_euclideanSpace_fin) = b.det ![x, y, z] := by
    rw [Basis.det_reindex]
    rfl
  simp only [AlternatingMap.smul_apply, smul_eq_mul, h4] at h3
  rw [h3, mul_left_comm, mul_pos_iff_of_pos_left h2] at h
  rcases Int.units_eq_one_or c with rfl | rfl
  · rw [sign_pos (show 0 < b.det ![x, y, z] by simpa using h)]
    rfl
  · rw [sign_neg (show b.det ![x, y, z] < 0 by simpa using h)]
    rfl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {ι : Type} {part : R3 → ι} {J : ℝ → EndoField E X} {i : thickening F → X}
  (C : ChainSystem part J i) {t₀ : ℝ} {u : BareMap (range i)} {w : ℝ → u.carrier → X}

/-- The points where a chain meets a moving surface move continuously. -/
theorem ChainSystem.eventually_forall_mem {S : Type} [TopologicalSpace S] {f : ℝ → S → X}
    (hf : Continuous fun q : ℝ × S => f q.1 q.2) {η : R3} (hη : η ∈ ball 0 1) {k : ι} {K : Set S}
    (hK : IsCompact K) {O : Set (S × C.carrier k)} (hO : IsOpen O)
    (h : ∀ p ∈ K, ∀ w, C.room (f t₀ p) = C.toFun k (t₀, η) w → (p, w) ∈ O) :
    ∀ᶠ t in 𝓝 t₀, ∀ p ∈ K, ∀ w, C.room (f t p) = C.toFun k (t, η) w → (p, w) ∈ O := by
  obtain ⟨Y, hY, hY'⟩ := C.exists_isCompact k (closedBall t₀ 1) (isCompact_closedBall _ _)
    (C.room '' ((fun q : ℝ × S => f q.1 q.2) '' (closedBall t₀ 1 ×ˢ K))) (image_subset_range _ _)
    ((((isCompact_closedBall _ _).prod hK).image hf).image C.contMDiff_room.continuous)
  have h1 := ((hK.prod hY).diff hO).eventually_forall_of_forall_eventually (x₀ := t₀)
    (P := fun t q => C.room (f t q.1) - C.toFun k (t, η) q.2 ≠ 0) fun q hq => by
      have h2 : Continuous fun z : ℝ × S × C.carrier k =>
          C.room (f z.1 z.2.1) - C.toFun k (z.1, η) z.2.2 :=
        (C.contMDiff_room.continuous.comp (hf.comp (by fun_prop : Continuous
          fun z : ℝ × S × C.carrier k => (z.1, z.2.1)))).sub
            ((C.contMDiff_toFun k hη).continuous.comp (by fun_prop : Continuous
              fun z : ℝ × S × C.carrier k => (z.1, z.2.2)))
      exact h2.continuousAt.eventually_ne fun h3 => hq.2 (h _ hq.1.1 _ (sub_eq_zero.1 h3))
  filter_upwards [h1, closedBall_mem_nhds t₀ one_pos] with t ht ht' p hp w hpw
  by_contra h2
  exact ht (p, w) ⟨⟨hp, hY' t ht' η hη w ⟨_, ⟨(t, p), ⟨ht', hp⟩, rfl⟩, hpw⟩⟩, h2⟩
    (sub_eq_zero.2 hpw)

/-- The signs of the two sheets of a chain. -/
private theorem sign_add_sign {x d : ℝ} (hx : x ≠ 0) (hd : d ≠ 0) :
    (if 0 < x * d then (SignType.sign d : ℤ) else 0) +
      (if 0 < x * -d then (SignType.sign (-d) : ℤ) else 0) = SignType.sign x := by
  rcases hx.lt_or_gt with hx | hx <;> rcases hd.lt_or_gt with hd | hd
  · have h1 := mul_pos_of_neg_of_neg hx hd
    simp [h1, h1.not_gt, hx, hd, sign_neg]
  · have h1 := mul_neg_of_neg_of_pos hx hd
    simp [h1, h1.not_gt, hx, hd, sign_neg]
  · have h1 := mul_neg_of_pos_of_neg hx hd
    simp [h1, h1.not_gt, hx, hd, sign_pos]
  · have h1 := mul_pos hx hd
    simp [h1, h1.not_gt, hx, hd, sign_pos]

/-- The disc of a hole is an open map. -/
private theorem Hole.isOpen_image_disc (B : Hole J i t₀ u) {O : Set ℂ} (hO : IsOpen O)
    (hOB : O ⊆ ball 0 B.radius) : IsOpen (B.disc '' O) := by
  have h := B.isOpenEmbedding_disc.isOpenMap _ (hO.preimage continuous_subtype_val)
  rwa [← image_image B.disc Subtype.val, Subtype.image_preimage_coe, inter_eq_right.2 hOB] at h

variable (hi : IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i)
include hi

include C in
/-- The sign of a hole in the coordinates of the disc. -/
theorem ChainSystem.exists_sign_eq (B : Hole J i t₀ u) (h : IsElliptic E t₀ u w)
    (hc : HasHoleSign (J t₀) i (thickeningOrientation F) t₀ u w c) {m : thickening F}
    (hm : i m = u.toFun (B.disc 0)) {α β : R3}
    (hαβ : (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun (B.disc 0)
        (EuclideanSpace.single 1 (1 : ℝ))) = (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i m α) +
      (show E from J t₀ (i m) (mfderiv (𝓡 3) 𝓘(ℝ, E) i m β))) :
    ∃ ξ ζ : R3, velocity E (fun t => w t (B.disc 0)) t₀ =
      (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i m ξ) +
        (show E from J t₀ (i m) (mfderiv (𝓡 3) 𝓘(ℝ, E) i m ζ)) ∧
      (SignType.sign ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![α, β, ζ]) : ℤ) =
        closedSign (B.disc 0) * c := by
  obtain ⟨p, hp, m', x, y, ξ, ζ, hm', hxy, hv, hsign⟩ := hc
  obtain ⟨-, q, hq, hqi, -⟩ := h
  obtain rfl : p = B.disc 0 := ((hqi p hp).1 ⟨m', hm'⟩).trans
    ((hqi _ (B.disc_mem_interior 0 (mem_ball_self B.radius_pos))).1 ⟨m, hm⟩).symm
  obtain rfl : m' = m := hi.isEmbedding.injective (hm'.trans hm.symm)
  let D : R3 →L[ℝ] E := mfderiv (𝓡 3) 𝓘(ℝ, E) i m'
  let Q : E →L[ℝ] E := J t₀ (i m')
  have h1 : D (x - α) = Q (D (β - y)) := by
    have h2 : D x + Q (D y) = D α + Q (D β) := hxy.symm.trans hαβ
    rw [map_sub, map_sub, map_sub, sub_eq_sub_iff_add_eq_add, h2, add_comm]
  obtain ⟨h2, h3⟩ := C.eq_zero_of_eq hi.contMDiff t₀ m' h1
  obtain rfl := sub_eq_zero.1 h2
  obtain rfl := sub_eq_zero.1 h3
  exact ⟨ξ, ζ, hv, by simpa using hsign.sign_det_eq⟩

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- Near the node the nodal curve meets a chain only in the node. -/
theorem ChainSystem.exists_forall_eq_zero (B : Hole J i t₀ u)
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun) {η : R3} (hη : η ∈ ball 0 1) {m : thickening F}
    (hm : i m = u.toFun (B.disc 0)) {α β : R3}
    (hαβ : (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun (B.disc 0)
        (EuclideanSpace.single 1 (1 : ℝ))) = (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i m α) +
      (show E from J t₀ (i m) (mfderiv (𝓡 3) 𝓘(ℝ, E) i m β)))
    (hm' : LinearIndependent ℝ ![α, β, C.direction (t₀, η) m]) (k : ι) :
    ∃ ε > 0, ∀ a ∈ ball 0 B.radius, ‖a‖ < ε → ∀ w,
      C.room (u.toFun (B.disc a)) = C.toFun k (t₀, η) w →
        a = 0 ∧ w ∈ (𝓡∂ 4).boundary (C.carrier k) := by
  obtain ⟨hmU, hm1, hm2⟩ := B.mfderiv_two_ne_zero hu (hi.contMDiff.mdifferentiableAt (by simp))
    (hi.isImmersion.injective_mfderiv (by simp) m) hm hαβ hm'
  obtain ⟨ε, hε, h⟩ := C.exists_forall_mem_boundary hi.contMDiff k hη (pow_pos B.radius_pos 2)
    B.contDiffOn_time B.isFlatChart hmU hm1 (by rwa [B.time_zero])
  refine ⟨ε, hε, fun a ha haε w hw => ?_⟩
  obtain ⟨h1, h2⟩ := B.path_disc 0 (mem_ball_self (pow_pos B.radius_pos 2)) a ha
    (by simpa using mul_nonneg B.radius_pos.le (norm_nonneg a))
  rw [B.path_zero] at h1 h2
  simp only [Complex.ofReal_zero, zero_div, add_zero, sub_zero] at h2
  have h3 := h 0 _ (by simpa using hε) h1 (by
    rw [h2]
    refine (pi_norm_lt_iff hε).2 fun l => ?_
    fin_cases l <;> simpa) (by rw [h2]; rfl) w (by rw [B.time_zero]; exact hw.symm)
  refine ⟨?_, h3⟩
  obtain ⟨m', hm'⟩ := C.mem_range_core hη h3 (t := t₀)
  have h4 := (B.isFlatChart.mem_range_iff _ h1).1
    ⟨_, C.isOpenEmbedding_room.injective (hm'.trans hw.symm)⟩
  rw [h2] at h4
  exact Complex.ext (by simpa using h4 1) (h4 0)

/-- **Hits near an elliptic node**: one hit appears or disappears. -/
theorem ChainSystem.exists_forall_hasHits (B : Hole J i t₀ u) (hw : IsEdgeMotion J t₀ u w)
    {η : R3} (hη : η ∈ ball 0 1) {m : thickening F} (hm : i m = u.toFun (B.disc 0)) {α β : R3}
    (hαβ : (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun (B.disc 0)
        (EuclideanSpace.single 1 (1 : ℝ))) = (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i m α) +
      (show E from J t₀ (i m) (mfderiv (𝓡 3) 𝓘(ℝ, E) i m β)))
    (hm' : LinearIndependent ℝ ![α, β, C.direction (t₀, η) m]) {ξ ζ : R3}
    (hv : velocity E (fun t => w t (B.disc 0)) t₀ = (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i m ξ) +
      (show E from J t₀ (i m) (mfderiv (𝓡 3) 𝓘(ℝ, E) i m ζ)))
    (hζ : b.det ![α, β, ζ] ≠ 0) (k : ι) [Decidable (part m = k)] :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ᶠ t in 𝓝[≠] t₀,
      HasHits (C.orientation k) (B.disc '' ball 0 ε) (C.room ∘ w t) (C.toFun k (t, η))
        (if part m = k then (SignType.sign ((t - t₀) * b.det ![α, β, ζ]) : ℤ) else 0) := by
  have hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun :=
    hw.2.1 ▸ hw.1.comp (contMDiff_const.prodMk contMDiff_id)
  obtain ⟨ε₁, hε₁, h1⟩ := C.exists_forall_eq_zero hi B hu hη hm hαβ hm' k
  refine ⟨min ε₁ B.radius, lt_min hε₁ B.radius_pos, fun ε hε => ?_⟩
  have hε' := lt_min_iff.1 hε.2
  have hK : IsCompact (B.disc '' closedBall 0 ε) :=
    (isCompact_closedBall _ _).image_of_continuousOn
      (B.contMDiffOn_disc.continuousOn.mono (closedBall_subset_ball hε'.2))
  have h2 (p) (hp : p ∈ B.disc '' closedBall 0 ε) (y) (hy : C.room (w t₀ p) = C.toFun k (t₀, η) y) :
      p = B.disc 0 ∧ ∃ e, C.edge k t₀ e = y ∧ C.core k (Sum.elim id id e) = C.room (i m) := by
    obtain ⟨a, ha, rfl⟩ := hp
    rw [mem_closedBall_zero_iff] at ha
    rw [hw.2.1] at hy
    obtain ⟨rfl, h3⟩ := h1 a (mem_ball_zero_iff.2 (ha.trans_lt hε'.2)) (ha.trans_lt hε'.1) y hy
    have h4 := C.isWall k t₀ η hη
    obtain ⟨e, rfl⟩ := h4.isBoundary.2.2.1.symm ▸ h3
    exact ⟨rfl, e, rfl, (h4.apply_edge e).symm.trans (hy.symm.trans (congrArg C.room hm.symm))⟩
  split_ifs with hk
  · let μ : C.piece k := ⟨m, (C.mem_piece_iff m m.2 k).2 hk⟩
    obtain ⟨α', β', hS, s, hs, hdet⟩ := B.exists_mfderiv_disc_eq hu hm hαβ
    have h0 : b.det ![α', β', ζ] ≠ 0 := (hdet ζ).trans_ne (mul_ne_zero hs.ne' hζ)
    have h3 : b.det ![α', β', C.direction (t₀, η) m] ≠ 0 := by
      have h4 := b.isUnit_det (basisOfLinearIndependentOfCardEqFinrank hm' (by simp))
      rw [coe_basisOfLinearIndependentOfCardEqFinrank] at h4
      exact (hdet _).trans_ne (mul_ne_zero hs.ne' h4.ne_zero)
    have h3' : b.det ![α', β', -C.direction (t₀, η) m] =
        -b.det ![α', β', C.direction (t₀, η) m] := by
      simp [Basis.det_apply, Matrix.det_fin_three, Basis.toMatrix_apply]
      ring
    have he := (C.isWall k t₀ η hη).isBoundary.2.1.injective
    obtain ⟨U₁, U₂, hU₁, hU₂, hμ₁, hμ₂, hU⟩ :=
      t2_separation (he.ne (Sum.inl_ne_inr (a := μ) (b := μ)))
    have hD : B.disc '' ball 0 ε ∈ 𝓝 (B.disc 0) :=
      (B.isOpen_image_disc isOpen_ball (ball_subset_ball hε'.2.le)).mem_nhds
        (mem_image_of_mem _ (mem_ball_self hε.1))
    obtain ⟨V₁, hV₁, hV₁o, hV₁0, hn₁⟩ := C.exists_eventually_hasZeroNumber hi B hw hη (.inl μ)
      (μ := μ) rfl hm hS hv rfl h3 h0 (prod_mem_nhds hD (hU₁.mem_nhds hμ₁))
    obtain ⟨V₂, hV₂, hV₂o, hV₂0, hn₂⟩ := C.exists_eventually_hasZeroNumber hi B hw hη (.inr μ)
      (μ := μ) rfl hm hS hv rfl (h3'.trans_ne (neg_ne_zero.2 h3)) h0
        (prod_mem_nhds hD (hU₂.mem_nhds hμ₂))
    have h4 := C.eventually_forall_mem hw.1.continuous hη hK (O := V₁ ∪ V₂) (hV₁o.union hV₂o)
      fun p hp y hy => by
        obtain ⟨rfl, e, rfl, h4⟩ := h2 p hp y hy
        have h5 : Sum.elim id id e = μ := (C.isCore t₀ k).isEmbedding.injective h4
        rcases e with e | e
        · exact .inl ((show e = μ from h5) ▸ hV₁0)
        · exact .inr ((show e = μ from h5) ▸ hV₂0)
    filter_upwards [nhdsWithin_le_nhds h4, hn₁, hn₂, self_mem_nhdsWithin] with t ht hn₁ hn₂ ht0
    obtain ⟨κ, hκ⟩ := exists_isInsideAtlas (BorderedRiemannSurface.orientation u.carrier)
    obtain ⟨κ', hκ'⟩ := exists_isInsideAtlas (C.orientation k)
    have h5 := (hκ.isOrientedAtlas.prod hκ'.isOrientedAtlas).hasZeroNumber_iUnion
      (V := fun b : Bool => {r : (𝓡∂ 2).interior u.carrier × (𝓡∂ 4).interior (C.carrier k) |
        ((r.1 : u.carrier), (r.2 : C.carrier k)) ∈ cond b V₁ V₂}) (n := fun b => cond b _ _)
      (f := fun r => C.room (w t r.1) - C.toFun k (t, η) r.2) ?_
      (by rintro (_ | _); exacts [hn₂ κ κ' hκ hκ', hn₁ κ κ' hκ hκ'])
    · have h6 := sign_add_sign (mul_ne_zero (sub_ne_zero.2 ht0) h0) h3
      have h7 : SignType.sign ((t - t₀) * b.det ![α', β', ζ]) =
          SignType.sign ((t - t₀) * b.det ![α, β, ζ]) := by
        rw [hdet ζ, mul_left_comm, sign_mul s, sign_pos hs, one_mul]
      rw [h7, mul_assoc, mul_assoc, ← h3'] at h6
      rw [Fintype.sum_bool] at h5
      refine ⟨κ, κ', hκ, hκ', HasZeroNumber.mono ((congrArg (HasZeroNumber _ _ _) ?_).mp h5)
        (iUnion_subset ?_) fun r hr hr0 => ?_⟩
      · exact h6
      · rintro (_ | _) r hr
        exacts [(hV₂ hr).1, (hV₁ hr).1]
      · obtain h7 | h7 := ht r.1 (image_mono ball_subset_closedBall hr) r.2 (sub_eq_zero.1 hr0)
        exacts [mem_iUnion.2 ⟨true, h7⟩, mem_iUnion.2 ⟨false, h7⟩]
    · have h6 : Disjoint V₁ V₂ := disjoint_left.2 fun r hr hr' =>
        disjoint_left.1 hU (hV₁ hr).2 (hV₂ hr').2
      rintro (_ | _) (_ | _) hbc
      · exact (hbc rfl).elim
      · exact disjoint_left.2 fun r hr hr' => disjoint_left.1 h6 hr' hr
      · exact disjoint_left.2 fun r hr hr' => disjoint_left.1 h6 hr hr'
      · exact (hbc rfl).elim
  · have h3 := C.eventually_forall_mem hw.1.continuous hη hK (O := ∅) isOpen_empty
      fun p hp y hy => by
        obtain ⟨-, e, -, h3⟩ := h2 p hp y hy
        exact hk ((C.room_mem_range_core hi.isEmbedding.injective).1 ⟨_, h3⟩)
    filter_upwards [nhdsWithin_le_nhds h3] with t ht
    refine (hasHits_empty_iff.2 rfl).mono (empty_subset _) fun x hx => ?_
    exact (ht x.1 (image_mono ball_subset_closedBall hx.1.1) x.2 hx.2.2).elim

/-- **Near an elliptic node** the number of hits jumps by two. -/
theorem ChainSystem.exists_hits_hole (B : Hole J i t₀ u) (hw : IsEdgeMotion J t₀ u w)
    (h : IsElliptic E t₀ u w) (hc : HasHoleSign (J t₀) i (thickeningOrientation F) t₀ u w c)
    {η : R3} (hη : η ∈ ball 0 1) (hη' : C.IsSkew (t₀, η) u) {m : thickening F}
    (hm : i m = u.toFun (B.disc 0)) {α β : R3}
    (hαβ : (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun (B.disc 0)
        (EuclideanSpace.single 1 (1 : ℝ))) = (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i m α) +
      (show E from J t₀ (i m) (mfderiv (𝓡 3) 𝓘(ℝ, E) i m β)))
    (hm' : LinearIndependent ℝ ![α, β, C.direction (t₀, η) m]) (k : ι)
    {K : Set u.carrier} (hK : IsClopen K) :
    ∃ n, (∀ᶠ r in 𝓝[>] 0, C.hits k (B.time r, η) (B.curve r)
        (B.map r '' (K \ B.disc '' {x | ‖x‖ ^ 2 < r})) = n) ∧
      ∀ᶠ t in 𝓝[≠] t₀, ∀ (v : BareMap (range i)) (e : u.carrier → v.carrier),
        IsEdgeHolomorphic (J t) v.toFun → IsOrientedDiffeo e → v.toFun ∘ e = w t →
          (B.disc 0 ∈ K → k = part m →
            C.hits k (t, η) v (e '' K) =
              if t < t₀ then n - closedSign (B.disc 0) * c else n + closedSign (B.disc 0) * c) ∧
          ((B.disc 0 ∈ K → k ≠ part m) → C.hits k (t, η) v (e '' K) = n) := by
  obtain ⟨-, hw0, -, hw2⟩ := id hw
  have hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun :=
    hw0 ▸ hw.1.comp (contMDiff_const.prodMk contMDiff_id)
  have hρ := B.radius_pos
  have h0 : (0 : ℂ) ∈ ball 0 B.radius := mem_ball_self hρ
  obtain ⟨hmU, hm1, hm2⟩ := B.mfderiv_two_ne_zero hu (hi.contMDiff.mdifferentiableAt (by simp))
    (hi.isImmersion.injective_mfderiv (by simp) m) hm hαβ hm'
  obtain ⟨ε, hε, hnode⟩ := C.exists_forall_mem_boundary hi.contMDiff k hη (pow_pos hρ 2)
    B.contDiffOn_time B.isFlatChart hmU hm1 (by rwa [B.time_zero])
  -- there are no hits near the node
  have hno {r : ℝ} (hr : r ∈ Ico 0 (B.radius ^ 2)) {a : ℂ} (ha : a ∈ ball 0 B.radius)
      (har : r ≤ ‖a‖ ^ 2) (haε : ‖a‖ < ε / 2) (haε' : r < ε) {w : C.carrier k}
      (hw : w ∈ (𝓡∂ 4).interior (C.carrier k))
      (hwx : C.room (B.path r (B.disc a)) = C.toFun k (B.time r, η) w) : False := by
    have hr1 := abs_of_nonneg hr.1
    have h1 : r ≤ B.radius * ‖a‖ := har.trans (by nlinarith [norm_nonneg a, mem_ball_zero_iff.1 ha])
    obtain ⟨h2, h3⟩ := B.path_disc r (by simpa [hr1, abs_of_pos hρ] using hr.2) a ha
      (hr1.trans_le h1)
    have h4 : ‖(r : ℂ) / a‖ ≤ ‖a‖ := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.1]
      exact div_le_of_le_mul₀ (norm_nonneg a) (norm_nonneg a) (har.trans_eq (sq _))
    refine (𝓡∂ 4).disjoint_interior_boundary.le_bot ⟨hw, hnode r _ (hr1.trans_lt haε') h2 ?_
      (by rw [h3]; rfl) w hwx.symm⟩
    rw [h3]
    refine (pi_norm_lt_iff hε).2 fun l => ?_
    fin_cases l
    · exact (norm_add_le _ _).trans_lt (by linarith)
    · refine (norm_mul_le _ _).trans_lt ?_
      rw [norm_neg, Complex.norm_I, one_mul]
      exact (norm_sub_le _ _).trans_lt (by linarith)
    · exact norm_zero.trans_lt hε
  obtain ⟨ξ, ζ, hv, hζ⟩ := C.exists_sign_eq hi B h hc hm hαβ
  classical
  obtain ⟨ε₁, hε₁, hdisc⟩ := C.exists_forall_hasHits hi B hw hη hm hαβ hm' hv (fun h0 => by
    have h1 := hζ.symm
    rw [h0, sign_zero] at h1
    exact (closedSign (B.disc 0) * c).ne_zero (by exact_mod_cast h1)) k
  obtain ⟨ε₂, hε₂, hnear⟩ := C.exists_forall_eq_zero hi B hu hη hm hαβ hm' k
  obtain ⟨s, hs, hs'⟩ := exists_between (lt_min hρ (lt_min (half_pos hε) (lt_min hε₁ hε₂)))
  obtain ⟨s', hss', hs'⟩ := exists_between hs'
  simp only [lt_min_iff] at hs'
  obtain ⟨hsρ, hsε, hs1, hs2⟩ := hs'
  -- the part of the curve off the node
  let K' : Set u.carrier := K \ B.disc '' closedBall 0 s
  have hcs : IsCompact (B.disc '' closedBall 0 s) :=
    (isCompact_closedBall _ _).image_of_continuousOn
      (B.contMDiffOn_disc.continuousOn.mono (closedBall_subset_ball (hss'.trans hsρ)))
  have hK'o : IsOpen K' := hK.isOpen.sdiff hcs.isClosed
  let A : Set u.carrier := K \ B.disc '' ball 0 s'
  have hA : IsCompact A := (hK.isClosed.sdiff
    (B.isOpen_image_disc isOpen_ball (ball_subset_ball hsρ.le))).isCompact
  have hAK : A ⊆ K' := sdiff_subset_sdiff_right (image_mono (closedBall_subset_ball hss'))
  have hK'0 : B.disc 0 ∉ K' := fun h => h.2 (mem_image_of_mem _ (mem_closedBall_self hs.le))
  have hap := C.isApart_of_isEdgeMotion hi hw hη hη' k (K := K') fun p hp hpi => by
    obtain ⟨-, q, hq, hqi, -⟩ := h
    rw [(hqi p hp.2).1 hpi, ← (hqi _ (B.disc_mem_interior 0 h0)).1 ⟨m, hm⟩] at hp
    exact hK'0 hp.1
  obtain ⟨n, hn⟩ := C.exists_hasHits hi hu hη k hap hK'o hA hAK fun x hx => by
    refine ⟨⟨hx.1.1.1, ?_⟩, mem_univ _⟩
    rintro ⟨a, ha, hax⟩
    rw [mem_ball_zero_iff] at ha
    have h1 := (hnear a (mem_ball_zero_iff.2 (ha.trans hsρ)) (ha.trans hs2) x.2 (hax ▸ hx.2.2)).1
    exact hK'0 (h1 ▸ hax ▸ hx.1.1)
  have hne {x : u.carrier} (hx : x ∈ K') : x ≠ B.disc 0 := fun h => hK'0 (h ▸ hx)
  refine ⟨n, ?_, ?_⟩
  · have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 (B.radius ^ 2) ∧ r < ε ∧ r < s ^ 2 := by
      filter_upwards [Ioo_mem_nhdsGT (pow_pos hρ 2), Ioo_mem_nhdsGT hε,
        Ioo_mem_nhdsGT (pow_pos hs 2)] with r h1 h2 h3 using ⟨h1, h2.2, h3.2⟩
    have hoff {r : ℝ} (hr : r < s ^ 2) {x : u.carrier} (hx : x ∈ K') :
        x ∉ B.disc '' {a | ‖a‖ ^ 2 ≤ r} := by
      rintro ⟨a, ha, rfl⟩
      exact hx.2 (mem_image_of_mem _ (mem_closedBall_zero_iff.2
        (lt_of_pow_lt_pow_left₀ 2 hs.le ((show ‖a‖ ^ 2 ≤ r from ha).trans_lt hr)).le))
    have hoff' {r : ℝ} (hr : r < s ^ 2) : K' ⊆ (B.disc '' {a | ‖a‖ ^ 2 < r})ᶜ := fun x hx hx' =>
      hoff hr hx (image_mono (fun a ha => (show ‖a‖ ^ 2 < r from ha).le) hx')
    have hτ : Tendsto B.time (𝓝[>] 0) (𝓝 t₀) := by
      have h3 := B.contDiffOn_time.continuousOn.continuousAt (ball_mem_nhds 0 (pow_pos hρ 2))
      rw [ContinuousAt, B.time_zero] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    have hC1 : TendsC1 (𝓡∂ 2) 𝓘(ℝ, E) (𝓝[>] 0) B.path u.toFun K' := by
      rw [← B.path_zero]
      exact tendsC1_of_contMDiffAt (I'' := 𝓘(ℝ, ℝ)) (f := B.path) (τ := id)
        (fun x hx => (B.contMDiffAt_path x (hne hx)).of_le (by simp))
          (tendsto_id.mono_left nhdsWithin_le_nhds)
    have h3 := eventually_hasHits (C := C) hi.isEmbedding hτ hη hK'o hA hAK hu.contMDiffOn
      (f' := B.path) ?_ hC1 ?_ k hap ?_ hn
    · filter_upwards [h3, hsmall] with r h3 ⟨hr, h4, h5⟩
      have h8 : HasHits (C.orientation k) (B.map r '' K') (C.room ∘ (B.curve r).toFun)
          (C.toFun k (B.time r, η)) n := by
        refine (hasHits_image_iff hK'o ((B.contMDiffOn_map r hr).mono (hoff' h5))
          ((B.bijOn_map r hr).injOn.mono (hoff' h5))
          (fun p hp => B.preservesAt_map r hr p (hoff h5 hp)) fun p hp => ?_).2
            (h3.congr fun p hp => congrArg C.room (B.curve_map r hr p (hoff' h5 hp)).symm)
        exact (B.map_mem_boundary_iff r hr p (hoff' h5 hp)).trans (or_iff_left fun hp' =>
          hoff h5 hp (image_mono (fun a ha => (show ‖a‖ ^ 2 = r from ha).le) hp'))
      refine C.hits_eq hη (B.isClopen_image_map hK hr).isOpen
        (h8.mono (image_mono fun x hx => ⟨hx.1, hoff' h5 hx⟩) fun y hy => ⟨?_, mem_univ _⟩)
      obtain ⟨⟨⟨x, hx, hxy⟩, -⟩, hyw, hye⟩ := hy
      rw [← hxy, Function.comp_apply, B.curve_map r hr x hx.2] at hye
      by_cases hxK : x ∈ K'
      · exact ⟨x, hxK, hxy⟩
      obtain ⟨a, ha, rfl⟩ := not_not.1 fun h => hxK ⟨hx.1, h⟩
      rw [mem_closedBall_zero_iff] at ha
      exact (hno (Ioo_subset_Ico_self hr) (mem_ball_zero_iff.2 (ha.trans_lt (hss'.trans hsρ)))
        (not_lt.1 fun h => hx.2 (mem_image_of_mem _ h)) (ha.trans_lt (hss'.trans hsε)) h4 hyw
          hye).elim
    · filter_upwards [hsmall] with r ⟨hr, h4, h5⟩
      exact ((B.isEdgeHolomorphic r hr).1.comp_contMDiffOn ((B.contMDiffOn_map r hr).mono
        (hoff' h5))).congr fun x hx => (B.curve_map r hr x (hoff' h5 hx)).symm
    · filter_upwards [hsmall] with r ⟨hr, h4, h5⟩ p hp
      rw [← B.curve_map r hr p (hoff' h5 hp.1)]
      exact (B.curve r).mapsTo_boundary
        ((B.map_mem_boundary_iff r hr p (hoff' h5 hp.1)).2 (.inl hp.2))
    · filter_upwards [hsmall] with r ⟨hr, h4, h5⟩ x hx
      refine ⟨⟨hx.1.1.1, ?_⟩, mem_univ _⟩
      rintro ⟨a, ha, hax⟩
      have h6 : s < ‖a‖ := not_le.1 fun h => hx.1.1.2 ⟨a, mem_closedBall_zero_iff.2 h, hax⟩
      rw [mem_ball_zero_iff] at ha
      exact hno (Ioo_subset_Ico_self hr) (mem_ball_zero_iff.2 (ha.trans hsρ))
        (h5.le.trans (by gcongr)) (ha.trans hsε) h4 hx.2.1 (hax ▸ hx.2.2)
  · have hR : IsCompact (B.disc '' (closedBall 0 s' \ ball 0 s)) :=
      ((isCompact_closedBall _ _).diff isOpen_ball).image_of_continuousOn
        (B.contMDiffOn_disc.continuousOn.mono (sdiff_subset.trans (closedBall_subset_ball hsρ)))
    have h1 := C.eventually_forall_mem hw.1.continuous hη hR (O := ∅) (k := k) (t₀ := t₀)
      isOpen_empty fun p hp y hy => by
        obtain ⟨a, ha, rfl⟩ := hp
        rw [hw0] at hy
        have h1 := mem_closedBall_zero_iff.1 ha.1
        exact ha.2 ((hnear a (mem_ball_zero_iff.2 (h1.trans_lt hsρ)) (h1.trans_lt hs2) y hy).1 ▸
          mem_ball_self hs)
    have h2 := C.eventually_hasHits_of_isEdgeMotion hi.isEmbedding hw hη k hK'o hA hAK hap (by
      filter_upwards [h1] with t h1 x hx
      refine ⟨⟨hx.1.1.1, ?_⟩, mem_univ _⟩
      rintro ⟨a, ha, hax⟩
      exact h1 x.1 ⟨a, ⟨ball_subset_closedBall ha, fun ha' =>
        hx.1.1.2 ⟨a, ball_subset_closedBall ha', hax⟩⟩, hax⟩ x.2 hx.2.2) hn
    filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2, hdisc s ⟨hs, hss'.trans hs1⟩,
      self_mem_nhdsWithin] with t h1 h2 h3 ht v e _ he hve
    have h4 : B.disc '' closedBall 0 s ⊆ B.disc '' ball 0 B.radius :=
      image_mono (closedBall_subset_ball (hss'.trans hsρ))
    have h5 : IsPreconnected (B.disc '' ball 0 B.radius) :=
      (convex_ball _ _).isPreconnected.image _ B.contMDiffOn_disc.continuousOn
    by_cases hK0 : B.disc 0 ∈ K
    · have h6 := h5.subset_isClopen hK ⟨_, mem_image_of_mem _ h0, hK0⟩
      have h7 := (h2.add (disjoint_left.2 fun x hx hx' =>
        hx.2 (image_mono ball_subset_closedBall hx')) h3).mono (K' := K) (union_subset sdiff_subset
          ((image_mono ball_subset_closedBall).trans (h4.trans h6))) fun x hx => by
            refine ⟨or_iff_not_imp_left.2 fun hx' => ?_, mem_univ _⟩
            obtain ⟨a, ha, hax⟩ := not_not.1 fun h => hx' ⟨hx.1.1, h⟩
            by_contra h8
            exact h1 x.1 ⟨a, ⟨closedBall_subset_closedBall hss'.le ha, fun ha' =>
              h8 ⟨a, ha', hax⟩⟩, hax⟩ x.2 hx.2.2
      rw [← hve] at h7
      rw [C.hits_image_eq hη he hK.isOpen h7]
      refine ⟨fun _ hk => ?_, fun hk => ?_⟩
      · rw [if_pos hk.symm, sign_mul, SignType.coe_mul, hζ]
        rcases (show t ≠ t₀ from ht).lt_or_gt with ht | ht
        · rw [if_pos ht, sign_neg (sub_neg.2 ht)]
          simp [sub_eq_add_neg]
        · rw [if_neg ht.not_gt, sign_pos (sub_pos.2 ht)]
          simp
      · rw [if_neg (hk hK0).symm, add_zero]
    · have h7 : HasHits (C.orientation k) K (C.room ∘ w t) (C.toFun k (t, η)) n :=
        h2.mono sdiff_subset fun x hx => ⟨⟨hx.1.1, fun hx' => ?_⟩, mem_univ _⟩
      · rw [← hve] at h7
        exact ⟨fun h => (hK0 h).elim, fun _ => C.hits_image_eq hη he hK.isOpen h7⟩
      · exact hK0 (h5.subset_isClopen hK ⟨_, h4 hx', hx.1.1⟩ (mem_image_of_mem _ h0))

end BareCurves
