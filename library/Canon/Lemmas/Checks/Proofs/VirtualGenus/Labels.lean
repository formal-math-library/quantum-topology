/-
Labels on the sides of the projection of a link, spread over a neighbourhood.
-/
import Canon.Lemmas.Checks.Proofs.VirtualGenus.Sides
import Canon.Other.Proofs.Lemmas.Knot.Virtual.CrossingChart
import Canon.Other.Proofs.Lemmas.Knot.Virtual.SideChart

/-!
# Labels beside the projection of a link

The two sides of a regular projection get labels, which do not change along an edge and at a
crossing are the same for the two strands that a quadrant lies between.  Then a locally constant
function near the projection has these labels as its values beside it.

## Main definitions

* `Canon.SurfaceLink.IsSideLabelling`: labels on the sides.

## Main results

* `Canon.SurfaceLink.IsSideLabelling.exists_label`: the function.
-/

noncomputable section

open Set Filter Function
open scoped Topology

namespace Canon.SurfaceLink

variable {S : ClosedOrientedManifold 2} {L : SurfaceLink S} {F : Type*}

/-- Labels on the two sides of the projection at each parameter: they are constant between double
points, and at a crossing with a positive pair of strands each of the four quadrants has one. -/
structure IsSideLabelling (L : SurfaceLink S) (lab : Fin L.numComponents → ℝ → Bool → F) :
    Prop where
  add_int : ∀ i t (k : ℤ), lab i (t + k) = lab i t
  eventually_eq : ∀ i t, ¬L.IsDoublePoint (i, t) → ∀ᶠ u in 𝓝 t, lab i u = lab i t
  exists_corner : ∀ a b : Fin L.numComponents × ℝ, L.shadow a.1 a.2 = L.shadow b.1 b.2 →
    IsPositiveFrame (S.orientation.orient (L.shadow a.1 a.2))
      (planeFrame (L.shadowVelocity a.1 a.2) (L.shadowVelocity b.1 b.2)) →
    ∃ Q : Bool → Bool → F, ∀ᶠ x in 𝓝[>] (0 : ℝ), ∀ s s',
      lab a.1 (a.2 + sideSign s * x) s' = Q s s' ∧ lab b.1 (b.2 + sideSign s' * x) (!s) = Q s s'

/-- A function is locally constant off the projection near the point `y`, and beside the projection
it has the labels as its values. -/
private structure HasLabelsAt (lab : Fin L.numComponents → ℝ → Bool → F) (m : S.carrier → F)
    (y : S.carrier) : Prop where
  off : ∀ᶠ w in 𝓝 y, w ∉ L.shadowImage → (∀ᶠ w' in 𝓝 w, m w' = m w) ∧
    ∃ i t t' left, L.shadow i t' = y ∧ ¬L.IsDoublePoint (i, t) ∧ w ∈ L.sideRegion i t left ∧
      lab i t left = m w
  leaving : ∀ᶠ z in 𝓝 y, ∀ i t, L.shadow i t = z → (L.IsDoublePoint (i, t) ∧ L.shadow i t = y) ∨
    (¬L.IsDoublePoint (i, t) ∧ ∀ left c, L.IsLeaving i t left c →
      ∀ᶠ h in 𝓝[>] (0 : ℝ), m (c h) = lab i t left)

/-- Functions given near the points of a compact set, off this set, are the germs of one function
if they agree near each point near theirs. -/
theorem exists_eventually_eq {X : Type*} [TopologicalSpace X] [RegularSpace X] [Nonempty F]
    {Γ : Set X} (hΓ : IsCompact Γ) (M : X → X → F)
    (h : ∀ y ∈ Γ, ∀ᶠ z in 𝓝 y, z ∈ Γ → ∀ᶠ w in 𝓝 z, w ∉ Γ → M y w = M z w) :
    ∃ m : X → F, ∀ y ∈ Γ, ∀ᶠ w in 𝓝 y, w ∉ Γ → m w = M y w := by
  classical
  choose! K hK hKc hKs using fun y hy => exists_mem_nhds_isClosed_subset (h y hy)
  obtain ⟨T, hT, hΓT⟩ := hΓ.elim_nhds_subcover (fun y => interior (K y))
    fun y hy => interior_mem_nhds.2 (hK y hy)
  refine ⟨fun w => if h : ∃ t ∈ T, w ∈ K t then M h.choose w else Classical.arbitrary F,
    fun y hy => ?_⟩
  have h1 : ∀ᶠ w in 𝓝 y, ∃ t ∈ T, w ∈ K t := by
    obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 (hΓT hy)
    filter_upwards [isOpen_interior.mem_nhds hyt] with w hw
    exact ⟨t, ht, interior_subset hw⟩
  have h2 : ∀ᶠ w in 𝓝 y, ∀ t ∈ T, w ∈ K t → w ∉ Γ → M t w = M y w := by
    refine (Filter.eventually_all_finset T).2 fun t ht => ?_
    by_cases hyt : y ∈ K t
    · exact (hKs t (hT t ht) hyt hy).mono fun w hw _ => hw
    · filter_upwards [(hKc t (hT t ht)).isOpen_compl.mem_nhds hyt] with w hw h
      exact absurd h hw
  filter_upwards [h1, h2] with w hw hw' hwΓ
  rw [dif_pos hw]
  exact hw' _ hw.choose_spec.1 hw.choose_spec.2 hwΓ

/-- Some curve leaves the projection to either side. -/
theorem exists_isLeaving (hL : L.IsGeneric) {i : Fin L.numComponents} {t : ℝ}
    (hnd : ¬L.IsDoublePoint (i, t)) (left : Bool) : ∃ c, L.IsLeaving i t left c := by
  obtain ⟨δ, hδ, y, hy, -, hreg⟩ := exists_sideRegion_near hL hnd left
  have h := hreg 0 (by simpa using hδ)
  rw [add_zero] at h
  obtain ⟨-, c, hc, -⟩ := h.superset (mem_connectedComponentIn hy)
  exact ⟨c, hc⟩

/-- Two functions that are locally constant off the projection near one of its points, and have the
same values beside it, agree near this point off the projection. -/
private theorem eventually_eq_of_isLeaving (hL : L.IsGeneric) {i : Fin L.numComponents} {t : ℝ}
    (hnd : ¬L.IsDoublePoint (i, t)) {m m' : S.carrier → F} {f : Bool → F}
    (hm : ∀ᶠ w in 𝓝 (L.shadow i t), w ∉ L.shadowImage → ∀ᶠ w' in 𝓝 w, m w' = m w)
    (hm' : ∀ᶠ w in 𝓝 (L.shadow i t), w ∉ L.shadowImage → ∀ᶠ w' in 𝓝 w, m' w' = m' w)
    (hc : ∀ left c, L.IsLeaving i t left c → ∀ᶠ h in 𝓝[>] (0 : ℝ), m (c h) = f left)
    (hc' : ∀ left c, L.IsLeaving i t left c → ∀ᶠ h in 𝓝[>] (0 : ℝ), m' (c h) = f left) :
    ∀ᶠ w in 𝓝 (L.shadow i t), w ∉ L.shadowImage → m w = m' w := by
  obtain ⟨C, hC, -, hcov, hside⟩ := exists_sides hL hnd (hm.and hm')
  have hconst : ∀ (g : S.carrier → F) (s : Bool), (∀ w ∈ C s, ∀ᶠ w' in 𝓝 w, g w' = g w) →
      ∀ w ∈ C s, ∀ w' ∈ C s, g w = g w' := fun g s hg w hw w' hw' =>
    (hC s).2.1.induction₂ (fun a b => g a = g b)
      (fun a ha => nhdsWithin_le_nhds ((hg a ha).mono fun b hb => hb.symm))
      (fun a b c _ _ _ h h' => h.trans h') (fun a b _ _ h => h.symm) hw hw'
  have hs : ∀ s, ∀ w ∈ C s, m w = m' w := fun s w hw => by
    obtain ⟨c, hcs⟩ := exists_isLeaving hL hnd s
    obtain ⟨h, h1, h2, h3⟩ := ((hc s c hcs).and ((hc' s c hcs).and
      ((hside.self_of_nhds s).2 c hcs))).exists
    rw [hconst m s (fun w hw => ((hC s).2.2 hw).1.1 ((hC s).2.2 hw).2) w hw _ h3,
      hconst m' s (fun w hw => ((hC s).2.2 hw).1.2 ((hC s).2.2 hw).2) w hw _ h3, h1, h2]
  filter_upwards [hcov] with w hw hwΓ
  obtain ⟨s, hws⟩ := hw hwΓ
  exact hs s w hws

/-- What holds on both sides of a number close to it holds close to it. -/
theorem eventually_ne_of_sideSign {t : ℝ} {R : ℝ → Prop}
    (h : ∀ᶠ x in 𝓝[>] (0 : ℝ), ∀ s, R (t + sideSign s * x)) : ∀ᶠ u in 𝓝[≠] t, R u := by
  obtain ⟨δ, hδ, h'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds t hδ), self_mem_nhdsWithin] with u hu hne
  rw [Metric.mem_ball, Real.dist_eq] at hu
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := h' (show t - u ∈ Ioo 0 δ from
      ⟨by linarith, by rwa [abs_of_neg (by linarith), neg_sub] at hu⟩) false
    simpa [sideSign] using this
  · have := h' (show u - t ∈ Ioo 0 δ from
      ⟨by linarith, by rwa [abs_of_pos (by linarith)] at hu⟩) true
    simpa [sideSign] using this

/-- The two parameters over a double point, in the order that makes their velocities positive. -/
private theorem exists_positive_pair (hL : L.IsGeneric) {p : Fin L.numComponents × ℝ}
    (hp : L.IsDoublePoint p) : ∃ a b : Fin L.numComponents × ℝ,
      L.shadow a.1 a.2 = L.shadow p.1 p.2 ∧ L.shadow b.1 b.2 = L.shadow p.1 p.2 ∧
      IsPositiveFrame (S.orientation.orient (L.shadow a.1 a.2))
        (planeFrame (L.shadowVelocity a.1 a.2) (L.shadowVelocity b.1 b.2)) ∧ ¬SameParam a b ∧
      ∀ x : Fin L.numComponents × ℝ, L.shadow x.1 x.2 = L.shadow p.1 p.2 →
        SameParam a x ∨ SameParam b x := by
  obtain ⟨q, -, hne, hq⟩ := hp
  have hne' : ¬SameParam p q := fun h => hne h.symm
  have hind : LinearIndependent ℝ ![L.shadowVelocity p.1 p.2, L.shadowVelocity q.1 q.2] := by
    have h := hL.transverse (p.1, Int.fract p.2) (q.1, Int.fract q.2)
      ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      (fun e => hne' ((L.sameParam_fract p).symm.trans (e ▸ L.sameParam_fract q)))
      ((L.shadow_eq_of_sameParam (L.sameParam_fract p)).trans
        (hq.symm.trans (L.shadow_eq_of_sameParam (L.sameParam_fract q)).symm))
    rwa [L.shadowVelocity_eq_of_sameParam (L.sameParam_fract p),
      L.shadowVelocity_eq_of_sameParam (L.sameParam_fract q)] at h
  have hall : ∀ x : Fin L.numComponents × ℝ, L.shadow x.1 x.2 = L.shadow p.1 p.2 →
      SameParam p x ∨ SameParam q x := fun x hx =>
    (hL.sameParam_or_of_shadow_eq hq.symm hne' hx).imp SameParam.symm SameParam.symm
  rcases isPositiveFrame_or_swap (S.orientation.orient (L.shadow p.1 p.2)) hind with h | h
  · exact ⟨p, q, rfl, hq, h, hne', hall⟩
  · exact ⟨q, p, hq, rfl, by rwa [hq], fun h => hne' h.symm, fun x hx => (hall x hx).symm⟩

/-- A number close to `t` on either side of it. -/
private theorem tendsto_add_sideSign (t : ℝ) (s : Bool) :
    Tendsto (fun x => t + sideSign s * x) (𝓝[>] 0) (𝓝[≠] t) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin.mono fun x (hx : (0 : ℝ) < x) => by
      simpa [sideSign_ne_zero] using hx.ne')

/-- Near every point of the projection there is a function with the labels as its values. -/
private theorem exists_hasLabelsAt (hL : L.IsGeneric) {lab : Fin L.numComponents → ℝ → Bool → F}
    (h : L.IsSideLabelling lab) {y : S.carrier} (hy : y ∈ L.shadowImage) :
    ∃ m, HasLabelsAt lab m y := by
  classical
  obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hy
  have hleave : ∀ {i : Fin L.numComponents} {u : ℝ} {k : ℤ} {left : Bool} {c : ℝ → S.carrier},
      L.IsLeaving i u left c → L.IsLeaving i (u + k) left c := fun {i u k left c} hc => by
    unfold IsLeaving
    rwa [L.shadow_add_int, L.shadowVelocity_add_int]
  have hper : ∀ (m : S.carrier → F) (y : S.carrier) (j : Fin L.numComponents) (u : ℝ) (k : ℤ),
      ((L.IsDoublePoint (j, u + k) ∧ L.shadow j (u + k) = y) ∨ (¬L.IsDoublePoint (j, u + k) ∧
        ∀ left c, L.IsLeaving j (u + k) left c →
          ∀ᶠ h in 𝓝[>] (0 : ℝ), m (c h) = lab j (u + k) left)) →
      (L.IsDoublePoint (j, u) ∧ L.shadow j u = y) ∨ (¬L.IsDoublePoint (j, u) ∧
        ∀ left c, L.IsLeaving j u left c → ∀ᶠ h in 𝓝[>] (0 : ℝ), m (c h) = lab j u left) := by
    intro m y j u k hk
    have hsame : SameParam (j, u) (j, u + k) := ⟨rfl, k, rfl⟩
    rw [L.shadow_add_int, h.add_int] at hk
    exact hk.imp (fun h => ⟨L.isDoublePoint_congr hsame.symm h.1, h.2⟩) fun h =>
      ⟨fun h' => h.1 (L.isDoublePoint_congr hsame h'), fun left c hc => h.2 left c (hleave hc)⟩
  by_cases hd : L.IsDoublePoint (i, t)
  · obtain ⟨a, b, ha, hb, hpos, hne, hall⟩ := exists_positive_pair hL hd
    obtain ⟨C, hC, hdisj, hcov, hside⟩ := exists_quadrants hL (ha.trans hb.symm) hpos
    obtain ⟨Q, hQ⟩ := h.exists_corner a b (ha.trans hb.symm) hpos
    rw [ha] at hcov
    obtain ⟨m, hm⟩ : ∃ m : S.carrier → F, ∀ s s', ∀ w ∈ C s s', m w = Q s s' := by
      refine ⟨fun w => if h : ∃ p : Bool × Bool, w ∈ C p.1 p.2 then Q h.choose.1 h.choose.2 else
        Q true true, fun s s' w hw => ?_⟩
      have hex : ∃ p : Bool × Bool, w ∈ C p.1 p.2 := ⟨(s, s'), hw⟩
      obtain ⟨h1, h2⟩ := hdisj _ _ s s' ⟨w, hex.choose_spec, hw⟩
      exact (dif_pos hex).trans (by rw [h1, h2])
    have hda : ∀ (r : Fin L.numComponents × ℝ), ∀ᶠ x in 𝓝[>] (0 : ℝ), ∀ s,
        ¬L.IsDoublePoint (r.1, r.2 + sideSign s * x) := fun r =>
      eventually_all.2 fun s =>
        (tendsto_add_sideSign r.2 s).eventually (eventually_not_isDoublePoint hL r.1 r.2)
    have hdb : ∀ r r' : Fin L.numComponents × ℝ, L.shadow r.1 r.2 = L.shadow r'.1 r'.2 →
        ¬SameParam r r' → ∀ R : ℝ → Prop, (∀ᶠ x in 𝓝[>] (0 : ℝ), ∀ s, R (r.2 + sideSign s * x)) →
        ∀ᶠ u in 𝓝 r.2, (L.IsDoublePoint (r.1, u) ∧ L.shadow r.1 u = L.shadow r.1 r.2) ∨
          (¬L.IsDoublePoint (r.1, u) ∧ R u) := fun r r' hrr hne R hR => by
      have h' := eventually_ne_of_sideSign (R := fun u => ¬L.IsDoublePoint (r.1, u) ∧ R u)
        (((hda r).and hR).mono fun x hx s => ⟨hx.1 s, hx.2 s⟩)
      filter_upwards [eventually_nhdsWithin_iff.1 h'] with u hu
      by_cases hur : u = r.2
      · subst hur
        exact .inl ⟨L.isDoublePoint_of_shadow_eq hrr.symm fun h => hne h.symm, rfl⟩
      · exact .inr (hu hur)
    refine ⟨m, ?_, ?_⟩
    · filter_upwards [hcov] with w hw hwΓ
      obtain ⟨s, s', hws⟩ := hw hwΓ
      obtain ⟨x, hx, hx', hx''⟩ := (hside.and (hQ.and (hda a))).exists
      refine ⟨?_, a.1, a.2 + sideSign s * x, a.2, s', ha, hx'' s, (hx s s').1.1 hws,
        ((hx' s s').1.trans (hm s s' w hws).symm)⟩
      filter_upwards [(hC s s').1.mem_nhds hws] with w' hw'
      rw [hm s s' w' hw', hm s s' w hws]
    · refine eventually_forall_param (T := {a, b}) (by simp) (fun p hp => ?_)
        (hper m _) ?_
      · rcases hall p hp with h | h
        exacts [⟨a, by simp, h⟩, ⟨b, by simp, h⟩]
      · rintro r (rfl | rfl)
        · rw [← ha]
          refine hdb r b (ha.trans hb.symm) hne _ ?_
          filter_upwards [hside, hQ] with x hx hx' s s' c hc
          exact ((hx s s').1.2 c hc).mono fun h hh => (hm s s' _ hh).trans (hx' s s').1.symm
        · rw [← hb]
          refine hdb r a (hb.trans ha.symm) (fun h => hne h.symm) _ ?_
          filter_upwards [hside, hQ] with x hx hx' s' s c hc
          have h1 := (hx (!s) s').2.2 c (by rwa [Bool.not_not])
          refine h1.mono fun h hh => (hm _ s' _ hh).trans ?_
          rw [← (hx' (!s) s').2, Bool.not_not]
  · obtain ⟨C, hC, hdisj, hcov, hside⟩ := exists_sides hL hd univ_mem
    let m : S.carrier → F := fun w => lab i t (if w ∈ C true then true else false)
    have hm : ∀ s, ∀ w ∈ C s, m w = lab i t s := fun s w hw => by
      cases s
      · rw [show m w = _ from congrArg (lab i t) (if_neg fun h => disjoint_left.1 hdisj h hw)]
      · rw [show m w = _ from congrArg (lab i t) (if_pos hw)]
    refine ⟨m, ?_, ?_⟩
    · filter_upwards [hcov] with w hw hwΓ
      obtain ⟨s, hws⟩ := hw hwΓ
      refine ⟨?_, i, t, t, s, rfl, hd, (hside.self_of_nhds s).1 hws, (hm s w hws).symm⟩
      filter_upwards [(hC s).1.mem_nhds hws] with w' hw'
      rw [hm s w' hw', hm s w hws]
    · refine eventually_forall_param (T := {(i, t)}) (finite_singleton _) (fun p hp => ?_) ?_ ?_
      · refine ⟨_, rfl, ?_⟩
        by_contra hne
        exact hd (L.isDoublePoint_of_shadow_eq hp fun h => hne h.symm)
      · exact hper m _
      · rintro _ rfl
        filter_upwards [h.eventually_eq i t hd, hside,
          eventually_nhdsWithin_iff.1 (eventually_not_isDoublePoint hL i t)] with u hu hu' hu''
        refine .inr ⟨?_, fun left c hc => ((hu' left).2 c hc).mono fun h hh => ?_⟩
        · by_cases hut : u = t
          exacts [hut ▸ hd, hu'' hut]
        · rw [hm left _ hh, hu]

/-- **Labels spread.**  For labels on the sides of the projection there is a function on the surface
that is locally constant near the projection and off it, and whose value at a point there is the
label of a side in whose region the point lies, at a component through the point of the projection
nearby.  Every label is taken arbitrarily close to its parameter. -/
theorem IsSideLabelling.exists_label [Nonempty F] (hL : L.IsGeneric)
    {lab : Fin L.numComponents → ℝ → Bool → F} (h : L.IsSideLabelling lab) :
    ∃ m : S.carrier → F,
      (∀ y ∈ L.shadowImage, ∀ᶠ w in 𝓝 y, w ∉ L.shadowImage → (∀ᶠ w' in 𝓝 w, m w' = m w) ∧
        ∃ i t t' left, L.shadow i t' = y ∧ ¬L.IsDoublePoint (i, t) ∧ w ∈ L.sideRegion i t left ∧
          lab i t left = m w) ∧
      ∀ i t, ¬L.IsDoublePoint (i, t) → ∀ left,
        ∃ᶠ w in 𝓝 (L.shadow i t), w ∈ L.sideRegion i t left ∧ m w = lab i t left := by
  have hopen := L.isOpen_compl_shadowImage
  choose! M hM using fun y hy => exists_hasLabelsAt hL h (y := y) hy
  obtain ⟨m, hm⟩ := exists_eventually_eq L.isCompact_shadowImage M fun y hy => by
    filter_upwards [(hM y hy).leaving, (hM y hy).off.eventually_nhds] with z hz hz' hzΓ
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hzΓ
    rcases hz i t rfl with ⟨-, hzy⟩ | ⟨hnd, hc⟩
    · rw [hzy]
      exact .of_forall fun _ _ => rfl
    · refine eventually_eq_of_isLeaving hL hnd (hz'.mono fun w hw hwΓ => (hw hwΓ).1)
        ((hM _ hzΓ).off.mono fun w hw hwΓ => (hw hwΓ).1) hc ?_
      exact (((hM _ hzΓ).leaving.self_of_nhds i t rfl).resolve_left fun h => hnd h.1).2
  refine ⟨m, fun y hy => ?_, fun i t hnd left => ?_⟩
  · filter_upwards [(hm y hy).eventually_nhds, (hM y hy).off] with w hw hw' hwΓ
    have he := hw.self_of_nhds hwΓ
    obtain ⟨h1, h2⟩ := hw' hwΓ
    refine ⟨?_, by rwa [he]⟩
    filter_upwards [hw, h1, hopen.mem_nhds hwΓ] with w' h3 h4 h5
    rw [h3 h5, h4, he]
  · have hy : L.shadow i t ∈ L.shadowImage := mem_iUnion.2 ⟨i, t, rfl⟩
    obtain ⟨c, hc⟩ := exists_isLeaving hL hnd left
    obtain ⟨C, hC, -, -, hside⟩ := exists_sides hL hnd univ_mem
    have h1 := (hside.self_of_nhds left).2 c hc
    have h2 := (((hM _ hy).leaving.self_of_nhds i t rfl).resolve_left fun h => hnd h.1).2 left c hc
    have ht : Tendsto c (𝓝[>] 0) (𝓝 (L.shadow i t)) := by
      rw [← hc.2.1]
      exact hc.1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine ht.frequently (Eventually.frequently ?_)
    filter_upwards [h1, h2, ht.eventually (hm _ hy)] with x h3 h4 h5
    exact ⟨(hside.self_of_nhds left).1 h3, (h5 ((hC left).2.2 h3).2).trans h4⟩

end Canon.SurfaceLink

end
