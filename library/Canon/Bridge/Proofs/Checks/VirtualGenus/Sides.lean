/-
The pieces into which the projection of a link cuts a small disc.
-/
import Canon.Bridge.Proofs.Virtual.StableClasses
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds

/-!
# The pieces round a point of a regular projection

The regular projection of a link to a surface cuts a small disc round a point that is no double
point into two pieces, one on either side, and a small disc round a double point into four.  A curve
that leaves the projection to one of its sides enters the piece on this side.

Both follow from one statement on a chart in which the strands through its centre run along some of
the two axes: the pieces are the sets on which the coordinates that vanish on these axes have given
signs.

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

/-- A number has the sign `s` if it is not zero and `s` says whether it is positive. -/
private theorem sideSign_mul_pos_iff {s : Bool} {y : ℝ} :
    0 < sideSign s * y ↔ y ≠ 0 ∧ s = decide (0 < y) := by
  rcases lt_trichotomy y 0 with h | rfl | h
  · cases s <;> simp [sideSign, h, h.le, h.ne]
  · simp
  · cases s <;> simp [sideSign, h, h.le, h.ne']

/-- The point `x` of the axis number `k`, on which the coordinate number `k` is zero. -/
private def onAxis (k : Fin 2) (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if k = 0 then planePoint 0 x else planePoint x 0

private theorem norm_onAxis (k : Fin 2) (x : ℝ) : ‖onAxis k x‖ = |x| := by
  unfold onAxis
  split_ifs
  exacts [(norm_planePoint_axis x).2, (norm_planePoint_axis x).1]

private theorem onAxis_apply (k j : Fin 2) (x : ℝ) : onAxis k x j = if j = k then 0 else x := by
  fin_cases k <;> fin_cases j <;> simp [onAxis, planePoint]

/-- A point at which the coordinate number `k` is zero is on the axis number `k`. -/
private theorem exists_eq_onAxis {k : Fin 2} {q : EuclideanSpace ℝ (Fin 2)} (h : q k = 0) :
    ∃ x, q = onAxis k x := by
  refine ⟨q (1 - k), plane_ext ?_ ?_⟩ <;> fin_cases k <;> simp_all [onAxis_apply]

/-- The sides of the axis number `k` are those on which the coordinate number `k` has a sign. -/
private theorem sideSign_mul_cross (k : Fin 2) (s : Bool) (x : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    sideSign (if k = 0 then !s else s) * cross (onAxis k 1) (q - onAxis k x) =
      sideSign s * q k := by
  fin_cases k <;> cases s <;> simp [onAxis_apply, cross, sideSign]

namespace AxisChart

variable {p : Fin L.numComponents × ℝ} {d : ℝ → S.carrier} (A : L.AxisChart p d)

/-- The strand of the projection at the parameter `a` runs along the axis number `k`. -/
private def IsStrand (k : Fin 2) (a : Fin L.numComponents × ℝ) : Prop :=
  ∀ x, |x| < A.radius → A.toFun (onAxis k x) = L.shadow a.1 (a.2 + x) ∧
    differential (𝓡 2) (𝓡 2) A.toFun (onAxis k x) (onAxis k 1) = L.shadowVelocity a.1 (a.2 + x)

private theorem isStrand_one : A.IsStrand 1 p := fun _ hx =>
  ⟨A.horizontal _ hx, A.differential_horizontal hx⟩

private theorem isStrand_zero {a : Fin L.numComponents × ℝ}
    (h : ∀ x, d x = L.shadow a.1 (a.2 + x)) : A.IsStrand 0 a := fun _ hx =>
  ⟨(A.vertical _ hx).trans (h _), A.differential_vertical (fun x _ => h x) hx⟩

/-- What holds near the centre of the chart holds near its image. -/
private theorem eventually_nhds {R : S.carrier → Prop}
    (h : ∀ᶠ q in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), R (A.toFun q)) :
    ∀ᶠ w in 𝓝 (L.shadow p.1 p.2), R w := by
  rwa [← A.toFun_zero, ← (A.isLocalDiffeomorphAt 0 (mem_ball_self A.radius_pos)).map_nhds_eq']

/-- **The pieces of a small disc.**  Let the strands through the centre of a chart run along the
axes with numbers in `K`.  They cut a small disc into pieces, on each of which the coordinates with
numbers in `K` have given signs.  A piece is beside a strand wherever the other strand, if there is
one, leaves room for it, and curves that leave the strand to this side enter the piece. -/
private theorem exists_pieces {K : Set (Fin 2)} {b : Fin 2 → Fin L.numComponents × ℝ}
    (hb : ∀ k ∈ K, A.IsStrand k (b k))
    (hall : ∀ x : Fin L.numComponents × ℝ, L.shadow x.1 x.2 = L.shadow p.1 p.2 →
      ∃ k ∈ K, SameParam (b k) x) {U : Set S.carrier} (hU : U ∈ 𝓝 (L.shadow p.1 p.2)) :
    ∃ r > 0, ∃ C : (Fin 2 → Bool) → Set S.carrier,
      (∀ σ, IsOpen (C σ) ∧ IsPreconnected (C σ) ∧ C σ ⊆ U \ L.shadowImage) ∧
      (∀ σ σ', (C σ ∩ C σ').Nonempty → ∀ k ∈ K, σ k = σ' k) ∧
      (∀ᶠ w in 𝓝 (L.shadow p.1 p.2), w ∉ L.shadowImage →
        ∃ σ : Fin 2 → Bool, ∀ σ', (∀ k ∈ K, σ' k = σ k) → w ∈ C σ') ∧
      ∀ k ∈ K, ∀ x, |x| < r → ∀ σ, (∀ j ∈ K, j ≠ k → 0 < sideSign (σ j) * x) →
        C σ ⊆ L.sideRegion (b k).1 ((b k).2 + x) (if k = 0 then !σ k else σ k) ∧
        ∀ c, L.IsLeaving (b k).1 ((b k).2 + x) (if k = 0 then !σ k else σ k) c →
          ∀ᶠ h in 𝓝[>] (0 : ℝ), c h ∈ C σ := by
  have hcont : ∀ q ∈ ball 0 A.radius, ContinuousAt A.toFun q := fun q hq =>
    (A.isLocalDiffeomorphAt q hq).contMDiffAt.continuousAt
  obtain ⟨r₀, hr₀, hr₀'⟩ := Metric.eventually_nhds_iff_ball.1 <|
    (A.eventually_mem_axes (T := b '' K) fun j u h => by
      obtain ⟨k, hk, h⟩ := hall (j, u) h
      exact ⟨b k, ⟨k, hk, rfl⟩, h⟩).and
    (hcont 0 (mem_ball_self A.radius_pos) (by rwa [A.toFun_zero]))
  obtain ⟨r, hr, h₀, hA⟩ : ∃ r > 0, r ≤ r₀ ∧ r ≤ A.radius :=
    ⟨min r₀ A.radius, lt_min hr₀ A.radius_pos, min_le_left _ _, min_le_right _ _⟩
  have hzero : ∀ q ∈ ball 0 r, A.toFun q ∈ L.shadowImage ↔ ∃ k ∈ K, q k = 0 := by
    refine fun q hq => ⟨fun h => ?_, fun ⟨k, hk, h⟩ => ?_⟩
    · obtain ⟨-, ⟨k, hk, rfl⟩, x, hx, he⟩ := (hr₀' q (ball_subset_ball h₀ hq)).1 h
      refine ⟨k, hk, ?_⟩
      rw [A.injOn (ball_subset_ball hA hq) (by simpa [norm_onAxis] using hx)
        (he.trans (hb k hk x hx).1.symm), onAxis_apply, if_pos rfl]
    · obtain ⟨x, rfl⟩ := exists_eq_onAxis h
      rw [mem_ball_zero_iff, norm_onAxis] at hq
      exact (hb k hk x (hq.trans_le hA)).1 ▸ mem_iUnion.2 ⟨_, _, rfl⟩
  let W : (Fin 2 → Bool) → Set (EuclideanSpace ℝ (Fin 2)) := fun σ =>
    ball 0 r ∩ ⋂ k ∈ K, {q | 0 < sideSign (σ k) * q k}
  have hW : ∀ {σ q}, q ∈ W σ ↔ q ∈ ball 0 r ∧ ∀ k ∈ K, 0 < sideSign (σ k) * q k := by simp [W]
  have hWA : ∀ σ, W σ ⊆ ball 0 A.radius := fun σ => inter_subset_left.trans (ball_subset_ball hA)
  have hWo : ∀ σ, IsOpen (W σ) := fun σ => isOpen_ball.inter <|
    K.toFinite.isOpen_biInter fun k _ => isOpen_lt continuous_const (by fun_prop)
  have hWc : ∀ σ, Convex ℝ (W σ) := fun σ => (convex_ball 0 r).inter <| convex_iInter₂ fun k _ =>
    (convex_Ioi (0 : ℝ)).linear_preimage
      (sideSign (σ k) • (EuclideanSpace.proj k : _ →L[ℝ] ℝ).toLinearMap)
  have hoff : ∀ σ, ∀ q ∈ W σ, A.toFun q ∉ L.shadowImage := fun σ q hq h => by
    obtain ⟨k, hk, h⟩ := (hzero q hq.1).1 h
    simpa [h] using (hW.1 hq).2 k hk
  have hne : ∀ σ, (W σ).Nonempty := fun σ => by
    refine ⟨planePoint (sideSign (σ 0) * (r / 2)) (sideSign (σ 1) * (r / 2)), hW.2 ⟨?_, ?_⟩⟩
    · refine mem_ball_zero_iff.2 (lt_of_pow_lt_pow_left₀ 2 hr.le ?_)
      have h : ∀ s, (sideSign s * (r / 2)) ^ 2 = r ^ 2 / 4 := fun s => by
        rw [mul_pow, sq (sideSign s), sideSign_mul_self]; ring
      simp only [norm_sq_plane, planePoint, Matrix.cons_val_zero, Matrix.cons_val_one, h]
      linarith [pow_pos hr 2]
    · refine fun k _ => ?_
      fin_cases k <;> simp [planePoint, ← mul_assoc, sideSign_mul_self, hr]
  refine ⟨r, hr, fun σ => A.toFun '' W σ, fun σ => ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨q, hq, rfl⟩
    rw [← (A.isLocalDiffeomorphAt q (hWA σ hq)).map_nhds_eq']
    exact image_mem_map ((hWo σ).mem_nhds hq)
  · exact (hWc σ).isPreconnected.image _ fun q hq => (hcont q (hWA σ hq)).continuousWithinAt
  · rintro _ ⟨q, hq, rfl⟩
    exact ⟨(hr₀' q (ball_subset_ball h₀ hq.1)).2, hoff σ q hq⟩
  · rintro σ σ' ⟨_, ⟨q, hq, rfl⟩, q', hq', he⟩ k hk
    obtain rfl := A.injOn (hWA _ hq') (hWA _ hq) he
    exact (sideSign_mul_pos_iff.1 ((hW.1 hq).2 k hk)).2.trans
      (sideSign_mul_pos_iff.1 ((hW.1 hq').2 k hk)).2.symm
  · refine A.eventually_nhds ?_
    filter_upwards [ball_mem_nhds 0 hr] with q hq h
    exact ⟨fun k => decide (0 < q k), fun σ hσ => ⟨q, hW.2 ⟨hq, fun k hk =>
      sideSign_mul_pos_iff.2 ⟨fun h0 => h ((hzero q hq).2 ⟨k, hk, h0⟩), hσ k hk⟩⟩, rfl⟩⟩
  · intro k hk x hx σ hσ
    have hq₀ : onAxis k x ∈ ball 0 r := by rwa [mem_ball_zero_iff, norm_onAxis]
    obtain ⟨h1, h2⟩ := hb k hk x (hx.trans_le hA)
    obtain ⟨q₁, hq₁⟩ := hne σ
    have hnear : ∀ j, ∀ᶠ q in 𝓝 (onAxis k x), j ∈ K → j ≠ k → 0 < sideSign (σ j) * q j := by
      intro j
      by_cases h : j ∈ K ∧ j ≠ k
      · have hj : 0 < sideSign (σ j) * onAxis k x j := by
          rw [onAxis_apply, if_neg h.2]
          exact hσ j h.1 h.2
        have hc : Continuous fun q : EuclideanSpace ℝ (Fin 2) => sideSign (σ j) * q j := by fun_prop
        exact ((hc.tendsto _).eventually_const_lt hj).mono fun q hq _ _ => hq
      · exact .of_forall fun q h₁ h₂ => absurd ⟨h₁, h₂⟩ h
    have h := A.sideRegion_eq (ball_subset_ball hA hq₀) h1 h2
      (norm_ne_zero_iff.1 (by simp [norm_onAxis])) (if k = 0 then !σ k else σ k) (hWc σ) (hWA σ)
      (hoff σ) (by
        filter_upwards [isOpen_ball.mem_nhds hq₀, eventually_all.2 hnear] with q hq hq' hs
        refine hW.2 ⟨hq, fun j hj => ?_⟩
        by_cases hjk : j = k
        · rwa [sideSign_mul_cross, ← hjk] at hs
        · exact hq' j hj hjk) hq₁
    refine ⟨h.2 ▸ ?_, h.1⟩
    exact ((hWc σ).isPreconnected.image _ fun q hq =>
      (hcont q (hWA σ hq)).continuousWithinAt).subset_connectedComponentIn ⟨q₁, hq₁, rfl⟩
        (image_subset_iff.2 (hoff σ))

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
  obtain ⟨m, hm⟩ := exists_isPositiveFrame_second _ (hL.immersed i t)
  obtain ⟨V, d, hV, h0, hd, hd0, rfl⟩ := exists_curve_velocity (L.shadow i t) m
  obtain ⟨A⟩ := L.nonempty_axisChart (i, t) hV h0 hd hd0 hm
  obtain ⟨r, hr, C, hC, hdisj, hcov, hside⟩ := A.exists_pieces (K := {1}) (b := fun _ => (i, t))
    (by rintro _ rfl; exact A.isStrand_one)
    (fun x hx => ⟨1, rfl, by_contra fun h => hnd (L.isDoublePoint_of_shadow_eq hx (h ·.symm))⟩) hU
  refine ⟨fun s => C fun _ => s, fun s => hC _, ?_, ?_, ?_⟩
  · exact disjoint_iff_inter_eq_empty.2 <| not_nonempty_iff_eq_empty.1 fun h => by
      simpa using hdisj _ _ h 1 rfl
  · exact hcov.mono fun w hw h => (hw h).elim fun σ hσ => ⟨σ 1, hσ _ (by simp)⟩
  · filter_upwards [ball_mem_nhds t hr] with u hu s
    simpa using hside 1 rfl (u - t) (by simpa [Real.dist_eq] using hu) (fun _ => s) (by simp)

section Crossing

variable {a b : Fin L.numComponents × ℝ}
  (hpos : IsPositiveFrame (S.orientation.orient (L.shadow a.1 a.2))
    (planeFrame (L.shadowVelocity a.1 a.2) (L.shadowVelocity b.1 b.2)))

include hpos

/-- The two strands at a crossing, their velocities a positive pair, have two parameters. -/
theorem not_sameParam_of_isPositiveFrame : ¬SameParam a b :=
  fun h => zero_ne_one <| (linearIndependent_of_isPositiveFrame hpos).injective
    (by simp [L.shadowVelocity_eq_of_sameParam h])

/-- **Four quadrants.**  Round a crossing with a positive pair of strands `a`, `b` the projection
cuts a small disc into four pieces.  The piece with the signs `s` and `s'` is to the left of `a` or
to its right, as `s'` says, after the crossing or before it, as `s` says; and likewise for `b`. -/
theorem exists_quadrants (hL : L.IsGeneric) (hab : L.shadow a.1 a.2 = L.shadow b.1 b.2) :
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
  obtain ⟨A⟩ := L.nonempty_axisChart a (d := fun x => L.shadow b.1 (x + b.2)) isOpen_univ
    (mem_univ 0) ((L.contMDiff_shadow b.1).comp (contMDiff_id.add contMDiff_const)).contMDiffOn
    (by simpa using hab.symm)
    (by rwa [curveVelocity_add_const (L.contMDiff_shadow b.1)])
  obtain ⟨r, hr, C, hC, hdisj, hcov, hside⟩ := A.exists_pieces (K := univ) (b := ![b, a])
    (Fin.forall_fin_two.2 ⟨fun _ => A.isStrand_zero fun x => congrArg _ (add_comm x b.2),
      fun _ => A.isStrand_one⟩)
    (fun x hx => (hL.sameParam_or_of_shadow_eq hab (not_sameParam_of_isPositiveFrame hpos) hx).elim
      (fun h => ⟨1, trivial, h.symm⟩) fun h => ⟨0, trivial, h.symm⟩) univ_mem
  refine ⟨fun s s' => C ![s, s'], fun s s' => ?_, fun s s' u u' h => ?_, ?_, ?_⟩
  · exact ⟨(hC _).1, (hC _).2.1, (hC _).2.2.trans fun _ h => h.2⟩
  · exact ⟨hdisj _ _ h 0 trivial, hdisj _ _ h 1 trivial⟩
  · exact hcov.mono fun w hw h => (hw h).elim fun σ hσ => ⟨σ 0, σ 1, hσ _ fun k _ => by
      fin_cases k <;> rfl⟩
  · filter_upwards [Ioo_mem_nhdsGT hr] with x hx s s'
    have hlt : ∀ s, |sideSign s * x| < r := fun s => by
      rw [abs_mul, abs_sideSign, one_mul, abs_of_pos hx.1]
      exact hx.2
    have hpos : ∀ s, 0 < sideSign s * (sideSign s * x) := fun s => by
      rw [← mul_assoc, sideSign_mul_self, one_mul]
      exact hx.1
    have h1 := hside 1 trivial (sideSign s * x) (hlt s) ![s, s'] fun j _ hj => by
      obtain rfl : j = 0 := by omega
      exact hpos s
    have h0 := hside 0 trivial (sideSign s' * x) (hlt s') ![s, s'] fun j _ hj => by
      obtain rfl : j = 1 := by omega
      exact hpos s'
    exact ⟨by simpa using h1, by simpa using h0⟩

end Crossing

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
      have h1 : |(k : ℝ)| < 1 := by
        rw [← hk, abs_lt]
        constructor <;> linarith [hu.1, hu.2, hu'.1, hu'.2]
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
theorem eventually_forall_param {y : S.carrier} {T : Set (Fin L.numComponents × ℝ)}
    (hT : ∀ p : Fin L.numComponents × ℝ, L.shadow p.1 p.2 = y → ∃ r ∈ T, SameParam r p)
    {R : Fin L.numComponents → ℝ → Prop} (hper : ∀ i u (k : ℤ), R i (u + k) → R i u)
    (hR : ∀ r ∈ T, ∀ᶠ u in 𝓝 r.2, R r.1 u) :
    ∀ᶠ z in 𝓝 y, ∀ i u, L.shadow i u = z → R i u := by
  refine eventually_all.2 fun i => ?_
  have hB : IsCompact (Icc 0 1 ∩ {u | ∀ᶠ v in 𝓝 u, R i v}ᶜ) :=
    isCompact_Icc.inter_right isOpen_setOfPred_eventually_nhds.isClosed_compl
  have hy : y ∉ L.shadow i '' (Icc 0 1 ∩ {u | ∀ᶠ v in 𝓝 u, R i v}ᶜ) := by
    rintro ⟨u, ⟨-, hu⟩, rfl⟩
    obtain ⟨r, hr, rfl, k, hk⟩ := hT (i, u) rfl
    have h : Tendsto (fun v : ℝ => v + ((-k : ℤ) : ℝ)) (𝓝 u) (𝓝 r.2) :=
      Continuous.tendsto' (by fun_prop) _ _ (by push_cast; linarith)
    exact hu ((h.eventually (hR r hr)).mono fun v => hper _ v _)
  filter_upwards [(hB.image (L.contMDiff_shadow i).continuous).isClosed.isOpen_compl.mem_nhds hy]
    with z hz u hu
  by_contra hu'
  refine hz ⟨Int.fract u, ⟨⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩, fun h => hu' ?_⟩, ?_⟩
  · exact hper i u (-⌊u⌋) (by simpa [Int.fract, sub_eq_add_neg] using h.self_of_nhds)
  · rw [← hu, ← L.shadow_add_int i (Int.fract u) ⌊u⌋, Int.fract_add_floor]

end Canon.SurfaceLink

end
