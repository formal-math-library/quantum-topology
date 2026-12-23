/-
The pieces into which the projection of a link cuts a small disc.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Other.Proofs.Lemmas.Knot.Virtual.FaceSides

/-!
# The pieces round a point of a regular projection

The regular projection of a link to a surface cuts a small disc round a point that is no double
point into two pieces, one on either side, and a small disc round a double point into four.  A curve
that leaves the projection to one of its sides enters the piece on this side.

## Main results

* `Canon.SurfaceLink.exists_sides`: two pieces.
* `Canon.SurfaceLink.exists_quadrants`: four pieces.
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold Topology ContDiff

namespace Canon.SurfaceLink

open SmoothDisc (cross)

variable {S : ClosedOrientedManifold 2} {L : SurfaceLink S}

namespace AxisChart

variable {p : Fin L.numComponents × ℝ} {d : ℝ → S.carrier} (A : L.AxisChart p d)
  {W : Set (EuclideanSpace ℝ (Fin 2))}

/-- The image of an open set is open. -/
theorem isOpen_image (hW : IsOpen W) (hb : W ⊆ ball 0 A.radius) : IsOpen (A.toFun '' W) :=
  isOpen_iff_mem_nhds.2 <| by
    rintro _ ⟨q, hq, rfl⟩
    rw [← (A.isLocalDiffeomorphAt q (hb hq)).map_nhds_eq']
    exact image_mem_map (hW.mem_nhds hq)

/-- The image of a convex set is connected. -/
theorem isPreconnected_image (hW : Convex ℝ W) (hb : W ⊆ ball 0 A.radius) :
    IsPreconnected (A.toFun '' W) :=
  hW.isPreconnected.image _ fun q hq =>
    (A.isLocalDiffeomorphAt q (hb hq)).contMDiffAt.continuousAt.continuousWithinAt

/-- What holds near the origin of the chart holds near the point of the parameter. -/
theorem eventually_nhds {P : S.carrier → Prop}
    (h : ∀ᶠ q in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), P (A.toFun q)) :
    ∀ᶠ w in 𝓝 (L.shadow p.1 p.2), P w := by
  rw [← A.toFun_zero, ← (A.isLocalDiffeomorphAt 0 (mem_ball_self A.radius_pos)).map_nhds_eq']
  exact h

/-- A convex piece of the chart just off one side of the axis lies in the region on that side, and
every curve that leaves to that side enters it. -/
theorem image_subset_sideRegion {q₀ u : EuclideanSpace ℝ (Fin 2)} (hq₀ : q₀ ∈ ball 0 A.radius)
    {i : Fin L.numComponents} {t : ℝ} (hval : A.toFun q₀ = L.shadow i t)
    (hu : differential (𝓡 2) (𝓡 2) A.toFun q₀ u = L.shadowVelocity i t) (hu0 : u ≠ 0) (left : Bool)
    (hW : Convex ℝ W) (hb : W ⊆ ball 0 A.radius) (hmiss : ∀ q ∈ W, A.toFun q ∉ L.shadowImage)
    (hside : ∀ᶠ q in 𝓝 q₀, 0 < sideSign left * cross u (q - q₀) → q ∈ W) (hne : W.Nonempty) :
    A.toFun '' W ⊆ L.sideRegion i t left ∧
      ∀ c, L.IsLeaving i t left c → ∀ᶠ h in 𝓝[>] (0 : ℝ), c h ∈ A.toFun '' W := by
  refine ⟨?_, (A.sideRegion_eq hq₀ hval hu hu0 left hW hb hmiss hside hne.some_mem).1⟩
  rintro _ ⟨q, hq, rfl⟩
  rw [(A.sideRegion_eq hq₀ hval hu hu0 left hW hb hmiss hside hq).2]
  exact mem_connectedComponentIn (hmiss q hq)

end AxisChart

/-- **Two sides.**  Round a point that is no double point the projection cuts a small disc into two
pieces.  A curve that leaves to one side enters the piece on this side. -/
theorem exists_sides (hL : L.IsGeneric) {i : Fin L.numComponents} {t : ℝ}
    (hnd : ¬L.IsDoublePoint (i, t)) {U : Set S.carrier} (hU : U ∈ 𝓝 (L.shadow i t)) :
    ∃ C : Bool → Set S.carrier,
      (∀ s, IsOpen (C s) ∧ IsPreconnected (C s) ∧ C s ⊆ U \ L.shadowImage) ∧
      Disjoint (C true) (C false) ∧
      (∀ᶠ w in 𝓝 (L.shadow i t), w ∉ L.shadowImage → ∃ s, w ∈ C s) ∧
      ∀ᶠ u in 𝓝 t, ∀ s, C s ⊆ L.sideRegion i u s ∧
        ∀ c, L.IsLeaving i u s c → ∀ᶠ h in 𝓝[>] (0 : ℝ), c h ∈ C s := by
  obtain ⟨m, hm⟩ := exists_isPositiveFrame_second (S.orientation.orient (L.shadow i t))
    (hL.immersed i t)
  obtain ⟨V, d, hV, hV0, hd, hd0, hdm⟩ := exists_curve_velocity (L.shadow i t) m
  obtain ⟨A⟩ := L.nonempty_axisChart (i, t) hV hV0 hd hd0 (by rw [hdm]; exact hm)
  have hT : ∀ j u, L.shadow j u = L.shadow i t →
      ∃ τ ∈ ({(i, t)} : Set (Fin L.numComponents × ℝ)), τ.1 = j ∧ ∃ k : ℤ, u = τ.2 + k := by
    intro j u h
    refine ⟨(i, t), rfl, ?_⟩
    by_contra hne
    refine hnd ⟨(j, Int.fract u), ⟨Int.fract_nonneg u, Int.fract_lt_one u⟩, fun ⟨h₁, k, hk⟩ => ?_,
      (L.shadow_eq_of_sameParam (L.sameParam_fract (j, u))).trans h⟩
    refine hne ⟨h₁.symm, ⌊u⌋ - k, ?_⟩
    simp only [Int.fract] at hk
    push_cast
    linarith
  have hUA : ∀ᶠ q in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), A.toFun q ∈ U :=
    (A.isLocalDiffeomorphAt 0 (mem_ball_self A.radius_pos)).contMDiffAt.continuousAt
      (by rwa [A.toFun_zero])
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff_ball.1 ((A.eventually_mem_axes hT).and hUA)
  set ρ := min r A.radius
  have hρ : 0 < ρ := lt_min hr A.radius_pos
  have hρA : ball (0 : EuclideanSpace ℝ (Fin 2)) ρ ⊆ ball 0 A.radius :=
    ball_subset_ball (min_le_right _ _)
  have hax : ∀ q ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) ρ, A.toFun q ∈ L.shadowImage →
      ∃ x, |x| < ρ ∧ q = planePoint x 0 := fun q hq hs => by
    obtain ⟨τ, rfl, x, hx, he⟩ := (hr' q (ball_subset_ball (min_le_left _ _) hq)).1 hs
    rw [← A.horizontal x hx] at he
    obtain rfl := A.injOn (hρA hq) (by simpa [(norm_planePoint_axis x).1] using hx) he
    exact ⟨x, by simpa [(norm_planePoint_axis x).1] using hq, rfl⟩
  let C : Bool → Set (EuclideanSpace ℝ (Fin 2)) := fun s => {q | q ∈ ball 0 ρ ∧ 0 < sideSign s * q 1}
  have hC : ∀ s, C s ⊆ ball 0 ρ := fun s q hq => hq.1
  have hmiss : ∀ s, ∀ q ∈ C s, A.toFun q ∉ L.shadowImage := fun s q hq hs => by
    obtain ⟨x, -, rfl⟩ := hax q hq.1 hs
    simpa [planePoint] using hq.2
  have hopen : ∀ s, IsOpen (C s) := fun s => isOpen_ball.inter
    (isOpen_lt continuous_const (continuous_const.mul (PiLp.continuous_apply 2 _ 1)))
  have hne : ∀ s, (C s).Nonempty := fun s => by
    refine ⟨(ρ / 2 * sideSign s) • planePoint 0 1, ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, (norm_planePoint_axis 1).2]
      cases s <;> simp [sideSign, abs_of_pos hρ, hρ]
    · cases s <;> simp [sideSign, planePoint, hρ]
  refine ⟨fun s => A.toFun '' C s, fun s => ⟨A.isOpen_image (hopen s) ((hC s).trans hρA),
    A.isPreconnected_image (convex_setOf_coord_pos ρ 1 _) ((hC s).trans hρA), ?_⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact ⟨(hr' q (ball_subset_ball (min_le_left _ _) hq.1)).2, hmiss s q hq⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', he⟩
    obtain rfl := A.injOn (hρA hq'.1) (hρA hq.1) he
    have h₁ := hq.2
    have h₂ := hq'.2
    simp only [sideSign, if_true, Bool.false_eq_true, if_false] at h₁ h₂
    linarith
  · refine A.eventually_nhds (p := (i, t)) ?_
    filter_upwards [ball_mem_nhds 0 hρ] with q hq hs
    rcases lt_trichotomy (q 1) 0 with h | h | h
    · exact ⟨false, q, ⟨hq, by simpa [sideSign] using h⟩, rfl⟩
    · refine absurd ?_ hs
      have hq' : q = planePoint (q 0) 0 := plane_ext (by simp [planePoint]) (by simp [planePoint, h])
      have hq0 : |q 0| < A.radius := by
        have := hρA hq
        rw [hq'] at this
        simpa [(norm_planePoint_axis _).1] using this
      rw [hq', A.horizontal _ hq0]
      exact mem_iUnion.2 ⟨i, _, rfl⟩
    · exact ⟨true, q, ⟨hq, by simpa [sideSign] using h⟩, rfl⟩
  · filter_upwards [ball_mem_nhds t hρ] with u hu s
    obtain ⟨x, rfl⟩ : ∃ x, u = t + x := ⟨u - t, by ring⟩
    have hx : |x| < ρ := by simpa [Real.dist_eq] using hu
    have hx' : |x| < A.radius := hx.trans_le (min_le_right _ _)
    have hball : planePoint x 0 ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) ρ := by
      simpa [(norm_planePoint_axis x).1] using hx
    refine A.image_subset_sideRegion (hρA hball) (A.horizontal x hx')
      (A.differential_horizontal hx') ?_ s (convex_setOf_coord_pos ρ 1 _) ((hC s).trans hρA)
      (hmiss s) ?_ (hne s)
    · simp [discSurface.planePoint_eq_zero]
    · filter_upwards [isOpen_ball.mem_nhds hball] with q hq hpos
      exact ⟨hq, by simpa [cross, planePoint] using hpos⟩

/-- **Four quadrants.**  Round a crossing with a positive pair of strands `a`, `b` the projection
cuts a small disc into four pieces.  The piece with the signs `s` and `s'` is to the left of `a` or
to its right, as `s'` says, after the crossing or before it, as `s` says; and likewise for `b`. -/
theorem exists_quadrants (hL : L.IsGeneric) {a b : Fin L.numComponents × ℝ}
    (hab : L.shadow a.1 a.2 = L.shadow b.1 b.2)
    (hpos : IsPositiveFrame (S.orientation.orient (L.shadow a.1 a.2))
      (planeFrame (L.shadowVelocity a.1 a.2) (L.shadowVelocity b.1 b.2))) :
    ∃ C : Bool → Bool → Set S.carrier,
      (∀ s s', IsOpen (C s s') ∧ IsPreconnected (C s s') ∧ C s s' ⊆ L.shadowImageᶜ) ∧
      (∀ s s' u u', (C s s' ∩ C u u').Nonempty → s = u ∧ s' = u') ∧
      (∀ᶠ w in 𝓝 (L.shadow a.1 a.2), w ∉ L.shadowImage → ∃ s s', w ∈ C s s') ∧
      ∀ᶠ x in 𝓝[>] (0 : ℝ), ∀ s s',
        (C s s' ⊆ L.sideRegion a.1 (a.2 + sideSign s * x) s' ∧
          ∀ c, L.IsLeaving a.1 (a.2 + sideSign s * x) s' c →
            ∀ᶠ h in 𝓝[>] (0 : ℝ), c h ∈ C s s') ∧
        C s s' ⊆ L.sideRegion b.1 (b.2 + sideSign s' * x) (!s) ∧
          ∀ c, L.IsLeaving b.1 (b.2 + sideSign s' * x) (!s) c →
            ∀ᶠ h in 𝓝[>] (0 : ℝ), c h ∈ C s s' := by
  have hne : ¬SameParam a b := fun h => by
    rw [L.shadowVelocity_eq_of_sameParam h] at hpos
    exact (linearIndependent_of_isPositiveFrame hpos).injective.ne
      (show (0 : Fin 2) ≠ 1 by decide) rfl
  set d : ℝ → S.carrier := fun x => L.shadow b.1 (x + b.2)
  obtain ⟨A⟩ := L.nonempty_axisChart a (d := d) isOpen_univ (mem_univ 0)
    ((L.contMDiff_shadow b.1).comp (contDiff_id.add contDiff_const).contMDiff).contMDiffOn
    (by simpa [d] using hab.symm)
    (by rw [curveVelocity_add_const (L.contMDiff_shadow b.1)]; exact hpos)
  have hd : ∀ x, |x| < A.radius → d x = L.shadow b.1 (b.2 + x) := fun x _ => by simp [d, add_comm]
  have hT : ∀ j u, L.shadow j u = L.shadow a.1 a.2 →
      ∃ τ ∈ ({a, b} : Set (Fin L.numComponents × ℝ)), τ.1 = j ∧ ∃ k : ℤ, u = τ.2 + k := by
    intro j u h
    have hI : ∀ t : ℝ, Int.fract t ∈ Ico (0 : ℝ) 1 := fun t =>
      ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
    have hf : ∀ q : Fin L.numComponents × ℝ, L.shadow q.1 (Int.fract q.2) = L.shadow q.1 q.2 :=
      fun q => L.shadow_eq_of_sameParam (L.sameParam_fract q)
    have hsame : ∀ {q q' : Fin L.numComponents × ℝ},
        (q.1, Int.fract q.2) = (q'.1, Int.fract q'.2) → SameParam q q' := fun {q q'} h =>
      (L.sameParam_fract q).symm.trans (h ▸ L.sameParam_fract q')
    rcases hL.double (a.1, Int.fract a.2) (b.1, Int.fract b.2) (j, Int.fract u) (hI _) (hI _) (hI _)
      ((hf a).trans (hab.trans (hf b).symm)) ((hf a).trans (h.symm.trans (hf (j, u)).symm))
      with e | e | e
    · exact absurd (hsame e) hne
    · exact ⟨a, .inl rfl, hsame (q' := (j, u)) e⟩
    · exact ⟨b, .inr rfl, hsame (q' := (j, u)) e⟩
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff_ball.1 (A.eventually_mem_axes hT)
  set ρ := min r A.radius
  have hρ : 0 < ρ := lt_min hr A.radius_pos
  have hρA : ball (0 : EuclideanSpace ℝ (Fin 2)) ρ ⊆ ball 0 A.radius :=
    ball_subset_ball (min_le_right _ _)
  have hax : ∀ q ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) ρ, A.toFun q ∈ L.shadowImage →
      ∃ x, |x| < ρ ∧ (q = planePoint x 0 ∨ q = planePoint 0 x) := fun q hq hs => by
    obtain ⟨τ, hτ, x, hx, he⟩ := hr' q (ball_subset_ball (min_le_left _ _) hq) hs
    rcases hτ with rfl | rfl
    · rw [← A.horizontal x hx] at he
      obtain rfl := A.injOn (hρA hq) (by simpa [(norm_planePoint_axis x).1] using hx) he
      exact ⟨x, by simpa [(norm_planePoint_axis x).1] using hq, .inl rfl⟩
    · rw [← hd x hx, ← A.vertical x hx] at he
      obtain rfl := A.injOn (hρA hq) (by simpa [(norm_planePoint_axis x).2] using hx) he
      exact ⟨x, by simpa [(norm_planePoint_axis x).2] using hq, .inr rfl⟩
  let C : Bool → Bool → Set (EuclideanSpace ℝ (Fin 2)) := fun s s' =>
    {q | q ∈ ball 0 ρ ∧ 0 < sideSign s * q 0} ∩ {q | q ∈ ball 0 ρ ∧ 0 < sideSign s' * q 1}
  have hC : ∀ s s', C s s' ⊆ ball 0 ρ := fun s s' q hq => hq.1.1
  have hCc : ∀ s s', Convex ℝ (C s s') := fun s s' =>
    (convex_setOf_coord_pos ρ 0 _).inter (convex_setOf_coord_pos ρ 1 _)
  have hmiss : ∀ s s', ∀ q ∈ C s s', A.toFun q ∉ L.shadowImage := fun s s' q hq hs => by
    obtain ⟨x, -, rfl | rfl⟩ := hax q hq.1.1 hs
    · simpa [planePoint] using hq.2.2
    · simpa [planePoint] using hq.1.2
  have hopen : ∀ (k : Fin 2) (s : Bool),
      IsOpen {q : EuclideanSpace ℝ (Fin 2) | q ∈ ball 0 ρ ∧ 0 < sideSign s * q k} := fun k s =>
    isOpen_ball.inter
      (isOpen_lt continuous_const (continuous_const.mul (PiLp.continuous_apply 2 _ k)))
  have hz : ∀ (s : Bool) (x : ℝ), x ∈ Ioo 0 (ρ / 2) →
      |sideSign s * x| < ρ / 2 ∧ 0 < sideSign s * (sideSign s * x) := fun s x hx => by
    cases s <;> simp [sideSign, abs_of_pos hx.1, hx.1, hx.2]
  have hne' : ∀ s s', (C s s').Nonempty := fun s s' => by
    have hx : ρ / 4 ∈ Ioo 0 (ρ / 2) := ⟨by linarith, by linarith⟩
    obtain ⟨hxρ, hxs⟩ := hz s _ hx
    obtain ⟨hxρ', hxs'⟩ := hz s' _ hx
    have : planePoint (sideSign s * (ρ / 4)) (sideSign s' * (ρ / 4)) ∈
        ball (0 : EuclideanSpace ℝ (Fin 2)) ρ := by
      rw [mem_ball_zero_iff, show planePoint (sideSign s * (ρ / 4)) (sideSign s' * (ρ / 4)) =
        planePoint (sideSign s * (ρ / 4)) 0 + planePoint 0 (sideSign s' * (ρ / 4)) from
          plane_ext (by simp [planePoint]) (by simp [planePoint])]
      refine (norm_add_le _ _).trans_lt ?_
      rw [(norm_planePoint_axis _).1, (norm_planePoint_axis _).2]
      linarith
    exact ⟨_, ⟨this, by simpa [planePoint] using hxs⟩, this, by simpa [planePoint] using hxs'⟩
  have hnear : ∀ {k : Fin 2} {σ : ℝ} {q₀ : EuclideanSpace ℝ (Fin 2)}, 0 < σ * q₀ k →
      ∀ᶠ q in 𝓝 q₀, 0 < σ * q k := fun {k σ q₀} h =>
    (continuous_const.mul (PiLp.continuous_apply 2 _ k)).continuousAt.eventually (lt_mem_nhds h)
  have hsign : ∀ {s u : Bool} {x : ℝ}, 0 < sideSign s * x → 0 < sideSign u * x → s = u := by
    intro s u x h h'
    cases s <;> cases u <;> simp only [sideSign, if_true, Bool.false_eq_true, if_false] at h h' ⊢ <;>
      linarith
  refine ⟨fun s s' => A.toFun '' C s s', fun s s' =>
    ⟨A.isOpen_image ((hopen 0 s).inter (hopen 1 s')) ((hC s s').trans hρA),
      A.isPreconnected_image (hCc s s') ((hC s s').trans hρA), ?_⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact hmiss s s' q hq
  · rintro s s' u u' ⟨_, ⟨q, hq, rfl⟩, q', hq', he⟩
    obtain rfl := A.injOn (hρA (hC _ _ hq')) (hρA (hC _ _ hq)) he
    exact ⟨hsign hq.1.2 hq'.1.2, hsign hq.2.2 hq'.2.2⟩
  · refine A.eventually_nhds ?_
    filter_upwards [ball_mem_nhds 0 hρ] with q hq hs
    have h0 : q 0 ≠ 0 := fun h => hs <| by
      have hq' : q = planePoint 0 (q 1) := plane_ext (by simp [planePoint, h]) (by simp [planePoint])
      have hq1 : |q 1| < A.radius := by
        have := hρA hq
        rw [hq'] at this
        simpa [(norm_planePoint_axis _).2] using this
      rw [hq', A.vertical _ hq1, hd _ hq1]
      exact mem_iUnion.2 ⟨b.1, _, rfl⟩
    have h1 : q 1 ≠ 0 := fun h => hs <| by
      have hq' : q = planePoint (q 0) 0 := plane_ext (by simp [planePoint]) (by simp [planePoint, h])
      have hq0 : |q 0| < A.radius := by
        have := hρA hq
        rw [hq'] at this
        simpa [(norm_planePoint_axis _).1] using this
      rw [hq', A.horizontal _ hq0]
      exact mem_iUnion.2 ⟨a.1, _, rfl⟩
    have hs' : ∀ x : ℝ, x ≠ 0 → ∃ s, 0 < sideSign s * x := fun x hx => by
      rcases hx.lt_or_gt with h | h
      exacts [⟨false, by simpa [sideSign] using h⟩, ⟨true, by simpa [sideSign] using h⟩]
    obtain ⟨s, hs₀⟩ := hs' _ h0
    obtain ⟨s', hs₁⟩ := hs' _ h1
    exact ⟨s, s', q, ⟨⟨hq, hs₀⟩, hq, hs₁⟩, rfl⟩
  · filter_upwards [Ioo_mem_nhdsGT (half_pos hρ)] with x hx s s'
    obtain ⟨hxρ, hxs⟩ := hz s x hx
    obtain ⟨hxρ', hxs'⟩ := hz s' x hx
    have hball₁ : planePoint (sideSign s * x) 0 ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) ρ := by
      rw [mem_ball_zero_iff, (norm_planePoint_axis _).1]; linarith
    have hball₂ : planePoint 0 (sideSign s' * x) ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) ρ := by
      rw [mem_ball_zero_iff, (norm_planePoint_axis _).2]; linarith
    have hxA : |sideSign s * x| < A.radius := by linarith [min_le_right r A.radius]
    have hxA' : |sideSign s' * x| < A.radius := by linarith [min_le_right r A.radius]
    refine ⟨A.image_subset_sideRegion (hρA hball₁) (A.horizontal _ hxA)
      (A.differential_horizontal hxA) (by simp [discSurface.planePoint_eq_zero]) s' (hCc s s')
      ((hC s s').trans hρA) (hmiss s s') ?_ (hne' s s'),
      A.image_subset_sideRegion (hρA hball₂) ((A.vertical _ hxA').trans (hd _ hxA'))
      (A.differential_vertical hd hxA') (by simp [discSurface.planePoint_eq_zero]) (!s) (hCc s s')
      ((hC s s').trans hρA) (hmiss s s') ?_ (hne' s s')⟩
    · filter_upwards [isOpen_ball.mem_nhds hball₁,
        hnear (k := 0) (σ := sideSign s) (by simpa [planePoint] using hxs)] with q hq h0 hpos
      exact ⟨⟨hq, h0⟩, hq, by simpa [cross, planePoint] using hpos⟩
    · filter_upwards [isOpen_ball.mem_nhds hball₂,
        hnear (k := 1) (σ := sideSign s') (by simpa [planePoint] using hxs')] with q hq h1 hpos
      refine ⟨⟨hq, ?_⟩, hq, h1⟩
      cases s <;> simpa [sideSign, cross, planePoint] using hpos

/-- Near a parameter there is no double point but perhaps itself. -/
theorem eventually_not_isDoublePoint (hL : L.IsGeneric) (i : Fin L.numComponents) (t : ℝ) :
    ∀ᶠ u in 𝓝[≠] t, ¬L.IsDoublePoint (i, u) := by
  have hfin : ({u | L.IsDoublePoint (i, u)} ∩ Ioo (t - 1 / 2) (t + 1 / 2)).Finite := by
    refine Set.Finite.of_finite_image ((hL.finite_doublePoints.image Prod.snd).subset ?_)
      (f := Int.fract) ?_
    · rintro _ ⟨u, ⟨hu, -⟩, rfl⟩
      exact ⟨(i, Int.fract u), ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
        L.isDoublePoint_congr (L.sameParam_fract (i, u)).symm hu⟩, rfl⟩
    · rintro u ⟨-, hu⟩ u' ⟨-, hu'⟩ h
      obtain ⟨k, hk⟩ := Int.fract_eq_fract.1 h
      have h1 : |(k : ℝ)| < 1 := by rw [← hk, abs_lt]; constructor <;> linarith [hu.1, hu.2, hu'.1, hu'.2]
      rw [← Int.cast_abs] at h1
      have hk0 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
      rw [hk0, Int.cast_zero, sub_eq_zero] at hk
      exact hk
  filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (show t - 1 / 2 < t by linarith)
    (show t < t + 1 / 2 by linarith)), nhdsWithin_le_nhds
      ((hfin.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds
        (show t ∉ ({u | L.IsDoublePoint (i, u)} ∩ Ioo (t - 1 / 2) (t + 1 / 2)) \ {t} by simp)),
    self_mem_nhdsWithin] with u hu hu' hne hd
  exact hu' ⟨⟨hd, hu⟩, hne⟩

/-- What holds for the parameters near those over a point holds for the parameters over the points
near it. -/
theorem eventually_forall_param {y : S.carrier} {T : Set (Fin L.numComponents × ℝ)} (hfin : T.Finite)
    (hT : ∀ p : Fin L.numComponents × ℝ, L.shadow p.1 p.2 = y → ∃ r ∈ T, SameParam r p)
    {R : Fin L.numComponents → ℝ → Prop} (hper : ∀ i u (k : ℤ), R i (u + k) → R i u)
    (hR : ∀ r ∈ T, ∀ᶠ u in 𝓝 r.2, R r.1 u) :
    ∀ᶠ z in 𝓝 y, ∀ i u, L.shadow i u = z → R i u := by
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > 0, ∀ r ∈ T, ∀ u, |u - r.2| < δ → R r.1 u := by
    choose! δ hδ hδ' using fun r hr => Metric.eventually_nhds_iff.1 (hR r hr)
    rcases T.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    obtain ⟨r₀, hr₀, hmin⟩ := Set.exists_min_image T δ hfin hne
    exact ⟨δ r₀, hδ r₀ hr₀, fun r hr u hu => hδ' r hr (hu.trans_le (hmin r hr))⟩
  filter_upwards [eventually_exists_near (g := L.shadow) (A := univ) (S := T)
    (fun j => (L.contMDiff_shadow j).continuous)
    (fun j t => congrArg Prod.fst (L.isFamily.periodic j t)) isClosed_univ (fun _ _ _ => mem_univ _)
    (fun p _ hp => hT p hp) hδ] with z hz i u hu
  obtain ⟨r, hr, h1, k, hk⟩ := hz (i, u) (mem_univ _) hu
  have h := hδ' r hr _ hk
  rw [h1] at h
  exact hper i u k h

end Canon.SurfaceLink

end
