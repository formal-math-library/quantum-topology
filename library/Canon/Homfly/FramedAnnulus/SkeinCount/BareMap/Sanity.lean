/-
Tests for bare maps and their convergence.
-/
import Canon.Geometry.SkeinCount.Curve
import Canon.Homfly.FramedAnnulus.SkeinCount.BareMap
import Canon.Homfly.FramedAnnulus.SkeinCount.BorderedOrientation
import Canon.Lemmas.Supplements.SkeinCount.SphereDisc
import Canon.Lemmas.FurtherProofs.SkeinCount.BareDiscs
import Canon.Lemmas.FurtherProofs.SkeinCount.BareMap
import Canon.Lemmas.FurtherProofs.SkeinCount.RectangularTorus
import Canon.Lemmas.RiemannSurface.SphereCharts
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Tests for bare maps

A disc with boundary on a Lagrangian cylinder is a bare map, and a disc next to a disc that is
mapped to a point is none.  The smooth bare maps are the bare curves of `SkeinsOnBranes.Curve`
without nodes.  Discs of degree two tend to two discs that touch, and discs whose boundary shrinks
to a point tend to a sphere: these are the two kinds of boundary nodes.  The reflection of a disc
does not tend to the disc.
-/

noncomputable section

open Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff ComplexConjugate

namespace SkeinCount.BareMapSanity

open Canon.Models.CayleyDisc EuclideanHalfSpace DiscMaps
open SkeinsOnBranes.Disc (middle val_middle)

open Canon.Models.RiemannSphereOnePoint in
attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-! ### Bare maps -/

/-- The disc `z ↦ (z, 0, 0)` is a bare map with boundary on the cylinder. -/
theorem exists_disc : ∃ (u : BareMap cylinder) (e : Surface ≃ₜ u.carrier),
    ∀ p, u.toFun (e p) = axis (val p) :=
  ⟨disc, Homeomorph.refl _, fun _ => rfl⟩

/-- The empty curve is a bare map. -/
theorem exists_isEmpty {X : Type} [TopologicalSpace X] (L : Set X) :
    ∃ u : BareMap L, IsEmpty u.carrier :=
  letI : ChartedSpace (EuclideanHalfSpace 2) Empty := ChartedSpace.empty _ _
  have : BorderedRiemannSurface Empty :=
    { compatible := fun {e} _ he => absurd he (notMem_empty e)
      isHolomorphicInside := fun e he => absurd he (notMem_empty e) }
  ⟨{carrier := Empty
    toFun := Empty.elim
    continuous_toFun := continuous_of_const fun p => p.elim
    mapsTo_boundary := fun p => p.elim
    isBare := fun p => p.elim}, inferInstanceAs (IsEmpty Empty)⟩

/-- The identity of the Riemann sphere is a closed bare map. -/
theorem exists_sphere : ∃ (u : BareMap (∅ : Set (OnePoint ℂ))) (e : OnePoint ℂ ≃ₜ u.carrier),
    u.toFun ∘ e = id :=
  ⟨{carrier := Unbordered (OnePoint ℂ)
    toFun := fun p => p
    continuous_toFun := by exact continuous_id
    mapsTo_boundary := by exact Unbordered.boundary_eq_empty.subset
    isBare := fun p => by
      obtain ⟨q, hq⟩ := exists_ne (show OnePoint ℂ from p)
      exact ⟨q, PreconnectedSpace.connectedComponent_eq_univ p ▸ mem_univ _, hq⟩},
    Homeomorph.refl _, rfl⟩

/-- Without a Lagrangian the domain has no boundary. -/
theorem boundary_eq_empty (u : BareMap (∅ : Set (Fin 3 → ℂ))) :
    (𝓡∂ 2).boundary u.carrier = ∅ :=
  eq_empty_of_forall_notMem fun _ hp => u.mapsTo_boundary hp

/-- A disc next to which another disc is mapped to a point is no bare map. -/
theorem not_exists_constant_disc : ¬ ∃ (u : BareMap cylinder)
    (e : Surface ⊕ Surface ≃ₜ u.carrier) (x : Fin 3 → ℂ),
      (∀ p, u.toFun (e (.inl p)) = axis (val p)) ∧ ∀ p, u.toFun (e (.inr p)) = x := by
  rintro ⟨u, e, x, -, h⟩
  obtain ⟨q, hq, hne⟩ := u.isBare (e (.inr middle))
  have hr : IsClopen (range (Sum.inr : Surface → Surface ⊕ Surface)) :=
    ⟨isClosed_range_inr, isOpen_range_inr⟩
  have hs := (hr.preimage e.symm.continuous).connectedComponent_subset
    (show e (.inr middle) ∈ _ from ⟨middle, (e.symm_apply_apply _).symm⟩) hq
  obtain ⟨p, hp⟩ := hs
  refine hne ?_
  rw [h, ← h p, hp, e.apply_symm_apply]

/-- A bare curve with boundary in `L`, as a bare map. -/
abbrev ofCurve {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
    [ChartedSpace E X] {L : Set X} (w : SkeinsOnBranes.NodalMap E X) (hw : w.IsBare)
    (hL : MapsTo w.toFun ((𝓡∂ 2).boundary w.carrier) L) : BareMap L where
  carrier := w.carrier
  toFun := w.toFun
  continuous_toFun := w.contMDiff_toFun.continuous
  mapsTo_boundary := hL
  isBare := hw

/-- The smooth bare maps are the bare curves without nodes. -/
theorem exists_ofCurve_eq {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] {L : Set X} {u : BareMap L}
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun) :
    ∃ (w : SkeinsOnBranes.NodalMap E X) (hw : w.IsBare)
      (hL : MapsTo w.toFun ((𝓡∂ 2).boundary w.carrier) L), w.nodes = ∅ ∧ ofCurve w hw hL = u :=
  ⟨{carrier := u.carrier
    orientation := BorderedRiemannSurface.orientation u.carrier
    orientation_eq := fun _ => rfl
    toFun := u.toFun
    contMDiff_toFun := hu
    nodes := ∅
    isNodeSet := SkeinsOnBranes.isNodeSet_empty _}, u.isBare, u.mapsTo_boundary, rfl, rfl⟩

/-- The image of a bare map is compact. -/
theorem isCompact_range_toFun {X : Type} [TopologicalSpace X] {L : Set X} (u : BareMap L) :
    IsCompact (range u.toFun) :=
  isCompact_range u.continuous_toFun

/-! ### Closed components -/

/-- The disc has no closed component. -/
theorem disc_mem_reduced : disc ∈ BareMap.reduced cylinder := fun p =>
  ⟨pole true, PreconnectedSpace.connectedComponent_eq_univ (X := Surface) p ▸ mem_univ _,
    (mem_boundary_iff _).2 (by rw [val_pole, norm_centre])⟩

/-- A closed bare map has closed components, unless it is empty. -/
theorem mem_reduced_empty_iff {X : Type} [TopologicalSpace X] {u : BareMap (∅ : Set X)} :
    u ∈ BareMap.reduced ∅ ↔ IsEmpty u.carrier :=
  ⟨fun h => ⟨fun p => (h p).elim fun _ hq => u.mapsTo_boundary hq.2⟩, fun h p => h.elim p⟩

/-- The unit circle in the Riemann sphere. -/
def unitCircle : Set (OnePoint ℂ) := (↑) '' {z : ℂ | ‖z‖ = 1}

/-- One closed component is enough. -/
theorem exists_notMem_reduced : ∃ u : BareMap unitCircle,
    ((𝓡∂ 2).boundary u.carrier).Nonempty ∧ u ∉ BareMap.reduced unitCircle := by
  have hb : (𝓡∂ 2).boundary (Surface ⊕ Unbordered (OnePoint ℂ)) =
      Sum.inl '' (𝓡∂ 2).boundary Surface := by
    rw [ModelWithCorners.boundary_disjointUnion, Unbordered.boundary_eq_empty, image_empty,
      union_empty]
  let u : BareMap unitCircle :=
    { carrier := Surface ⊕ Unbordered (OnePoint ℂ)
      toFun := Sum.elim (fun p => (val p : OnePoint ℂ)) fun p => p
      continuous_toFun := by
        exact (OnePoint.continuous_coe.comp continuous_val).sumElim continuous_id
      mapsTo_boundary := by
        rw [hb]
        rintro _ ⟨p, hp, rfl⟩
        exact ⟨val p, (mem_boundary_iff p).1 hp, rfl⟩
      isBare := by
        rintro (p | p)
        · obtain ⟨q, hq⟩ := exists_val_ne (val p)
          exact ⟨.inl q, (isPreconnected_range continuous_inl).subset_connectedComponent ⟨p, rfl⟩
            ⟨q, rfl⟩, fun h => hq (OnePoint.coe_injective h)⟩
        · obtain ⟨q, hq⟩ := exists_ne (show OnePoint ℂ from p)
          exact ⟨.inr q, (isPreconnected_range continuous_inr).subset_connectedComponent ⟨p, rfl⟩
            ⟨q, rfl⟩, hq⟩ }
  refine ⟨u, ⟨_, hb.symm.subset ⟨pole true, (mem_boundary_iff _).2 (by
    rw [val_pole, norm_centre]), rfl⟩⟩, fun h => ?_⟩
  obtain ⟨q, hq, hq'⟩ := h (.inr (show OnePoint ℂ from OnePoint.infty))
  obtain ⟨p, -, rfl⟩ := hb.subset hq'
  have hr : IsClopen (range (Sum.inr : Unbordered (OnePoint ℂ) → Surface ⊕ _)) :=
    ⟨isClosed_range_inr, isOpen_range_inr⟩
  obtain ⟨r, hr⟩ := hr.connectedComponent_subset ⟨_, rfl⟩ hq
  cases hr

/-! ### Isomorphic bare maps -/

/-- A half turn of the domain is an isomorphism, and a reflection is not. -/
theorem isIsomorphic_disc : disc.IsIsomorphic turnedDisc ∧ ¬ disc.IsIsomorphic conjDisc := by
  refine ⟨⟨halfTurn, isBiholomorphism_halfTurn, funext fun p => congrArg axis (neg_neg (val p))⟩,
    fun ⟨e, he, h⟩ => not_isHolomorphic_reflection (O := ⊤) trivial (f := e) (fun p => ?_)
      (isHolomorphic_comp_coe he.1 _)⟩
  rw [← axis_injective (congrFun h p), Complex.conj_conj]

/-! ### Convergence off a finite set -/

/-- Isomorphic bare maps tend to each other, off every finite set. -/
theorem exists_pure_le_approach {X : Type} [TopologicalSpace X] {L : Set X} {u v : BareMap L}
    (h : u.IsIsomorphic v) (P : Finset u.carrier) :
    ∃ ψ, pure (⟨v, ψ⟩ : Σ v : BareMap L, u.carrier → v.carrier) ≤ u.approach P :=
  let ⟨e, he, h⟩ := h
  ⟨e, BareMap.pure_le_approach he h P⟩

/-- The images of the bare maps that tend to `u` lie in the end in each neighbourhood of that of
`u`. -/
theorem eventually_range_subset {X : Type} [TopologicalSpace X] {L : Set X} {u : BareMap L}
    {N : Set X} (hN : IsOpen N) (hu : range u.toFun ⊆ N) (P : Finset u.carrier) :
    ∀ᶠ q in u.approach P, range q.1.toFun ⊆ N := by
  filter_upwards [BareMap.eventually_isCloseOff isOpen_univ (subset_univ _) (isOpen_univ.prod hN)
    (fun p => ⟨trivial, hu ⟨p, rfl⟩⟩) one_pos] with q hq
  rintro _ ⟨r, rfl⟩
  obtain ⟨p, -, hp⟩ := hq.2.2 r (by simp)
  exact hp.2

/-- No part of a bare map that is as close as wished to `u` leaves the image of `u`. -/
theorem range_subset_of_pure_le_approach {X : Type} [TopologicalSpace X] [T1Space X] {L : Set X}
    {u v : BareMap L} {ψ : u.carrier → v.carrier} {P : Finset u.carrier}
    (h : pure (⟨v, ψ⟩ : Σ v : BareMap L, u.carrier → v.carrier) ≤ u.approach P) :
    range v.toFun ⊆ range u.toFun := by
  simp only [BareMap.approach, le_iInf_iff, le_principal_iff, mem_pure] at h
  rintro _ ⟨q, rfl⟩
  by_contra hq
  obtain ⟨p, -, hp⟩ := (h univ ⟨isOpen_univ, subset_univ _⟩ {x | x.2 ≠ v.toFun q}
    ⟨isOpen_ne.preimage continuous_snd, fun p hp => hq ⟨p, hp⟩⟩ 1
      (mem_Ioi.2 one_pos)).2.2 q (by simp)
  exact hp rfl

/-- A bare map that is as close as wished to `u` off the finite set `P` agrees with `u` there. -/
theorem eq_of_pure_le_approach {X : Type} [TopologicalSpace X] [T1Space X] {L : Set X}
    {u v : BareMap L} {ψ : u.carrier → v.carrier} {P : Finset u.carrier}
    (h : pure (⟨v, ψ⟩ : Σ v : BareMap L, u.carrier → v.carrier) ≤ u.approach P)
    {p : u.carrier} (hp : p ∉ P) : v.toFun (ψ p) = u.toFun p := by
  simp only [BareMap.approach, le_iInf_iff, le_principal_iff, mem_pure] at h
  by_contra hne
  refine (h {p}ᶜ ⟨isOpen_compl_singleton, fun q hq hqp => hp (mem_singleton_iff.1 hqp ▸ hq)⟩
    {(p, v.toFun (ψ p))}ᶜ ⟨isOpen_compl_singleton, ?_⟩ 1 (mem_Ioi.2 one_pos)).2.1 p (by simp) rfl
  rintro q hq
  obtain ⟨rfl, hq⟩ := Prod.ext_iff.1 (mem_singleton_iff.1 hq)
  exact hne hq.symm

/-- A bare map that is as close as wished to `u` off the finite set `P` has the domain of `u`,
without `P`, as an **open part** of its own domain. -/
theorem isOpenEmbedding_of_pure_le_approach {X : Type} [TopologicalSpace X] {L : Set X}
    {u v : BareMap L} {ψ : u.carrier → v.carrier} {P : Finset u.carrier}
    (h : pure (⟨v, ψ⟩ : Σ v : BareMap L, u.carrier → v.carrier) ≤ u.approach P) :
    IsOpenEmbedding fun p : {p // p ∉ P} => ψ p := by
  simp only [BareMap.approach, le_iInf_iff, le_principal_iff, mem_pure] at h
  have key (p q : u.carrier) (hp : p ∉ P) (hq : q ∉ P) :
      ∃ O : Opens u.carrier, p ∈ O ∧ q ∈ O ∧ IsOpenEmbedding fun r : O => ψ r := by
    obtain ⟨⟨O, hO, he, -⟩, -⟩ := h {p, q}ᶜ ⟨(toFinite {p, q}).isClosed.isOpen_compl,
      fun r hr hr' => hr'.elim (fun h => hp (h ▸ hr)) fun h => hq (mem_singleton_iff.1 h ▸ hr)⟩
        univ ⟨isOpen_univ, fun _ => trivial⟩ 1 (mem_Ioi.2 one_pos)
    exact ⟨O, hO (by simp), hO (by simp), he⟩
  have hn (p : {p // p ∉ P}) : map (fun p : {p // p ∉ P} => ψ p) (𝓝 p) = 𝓝 (ψ p) := by
    obtain ⟨O, hp, -, he⟩ := key p p p.2 p.2
    have h1 := (P.finite_toSet.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal).map_nhds_eq p
    have h2 := O.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨p, hp⟩
    rw [← he.map_nhds_eq ⟨p, hp⟩, ← Function.comp_def ψ, ← Function.comp_def ψ, ← map_map,
      ← map_map]
    exact congrArg (map ψ) (h1.trans h2.symm)
  refine .of_continuous_injective_isOpenMap (continuous_iff_continuousAt.2 fun p => (hn p).le)
    (fun p q hpq => ?_) (isOpenMap_iff_nhds_le.2 fun p => (hn p).ge)
  obtain ⟨O, hp, hq, he⟩ := key p q p.2 q.2
  exact Subtype.ext (congrArg (fun r : O => (r : u.carrier))
    (he.injective (a₁ := ⟨p, hp⟩) (a₂ := ⟨q, hq⟩) hpq))

/-- The disc `z ↦ z (z - a) / (1 - a z)` of degree two. -/
abbrev double {a : ℝ} (ha : |a| < 1) : BareMap cylinder :=
  discMap (fun p => val p * moebius (-a) (val p))
    (continuous_val.mul ((continuousOn_moebius (by rwa [abs_neg])).comp_continuous continuous_val
      fun p => mem_closedBall_zero_iff.2 (norm_val_le p)))
    (fun p hp => by
      rw [norm_mul, hp, norm_moebius_eq (by rwa [abs_neg]) hp, one_mul]) fun c => by
    by_cases h : c = 0
    · refine ⟨pole true, fun h' => ?_⟩
      have h1 := norm_moebius_eq (a := -a) (by rwa [abs_neg]) (norm_centre true)
      have h2 := congrArg norm (h'.trans h)
      rw [norm_mul, val_pole, h1, norm_centre] at h2
      norm_num at h2
    · exact ⟨middle, by simpa [val_middle] using Ne.symm h⟩

/-- Two discs that touch: `z ↦ -z` and `z ↦ z`. -/
abbrev twoDiscs : BareMap cylinder where
  carrier := Surface ⊕ Surface
  toFun := Sum.elim (fun p => axis (-val p)) fun p => axis (val p)
  continuous_toFun := (axis.continuous.comp continuous_val.neg).sumElim
    (axis.continuous.comp continuous_val)
  mapsTo_boundary := by
    rw [ModelWithCorners.boundary_disjointUnion]
    rintro _ (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact axis_mem_cylinder.2 ((norm_neg _).trans ((mem_boundary_iff p).1 hp))
    · exact axis_mem_cylinder.2 ((mem_boundary_iff p).1 hp)
  isBare := by
    have hne : ∀ p : Surface, ∃ q, val q ≠ val p := fun p => by
      by_cases h : val p = 1
      · exact ⟨pole false, by simp [h, val_pole, centre]; norm_num⟩
      · exact ⟨pole true, by simpa [val_pole, centre] using Ne.symm h⟩
    rintro (p | p) <;> obtain ⟨q, hq⟩ := hne p
    · exact ⟨.inl q, (isPreconnected_range continuous_inl).subset_connectedComponent ⟨p, rfl⟩
        ⟨q, rfl⟩, fun h => hq (neg_injective (axis_injective h))⟩
    · exact ⟨.inr q, (isPreconnected_range continuous_inr).subset_connectedComponent ⟨p, rfl⟩
        ⟨q, rfl⟩, fun h => hq (axis_injective h)⟩

/-- The open discs of radius `r` about the two points over the node. -/
def caps (r : ℝ) : Set (Surface ⊕ Surface) :=
  {p | p.elim (fun q => ‖val q - 1‖) (fun q => ‖val q + 1‖) < r}

/-- The distances to the two points over the node are continuous. -/
theorem continuous_elim : Continuous fun p : Surface ⊕ Surface =>
    p.elim (fun q => ‖val q - 1‖) fun q => ‖val q + 1‖ :=
  (continuous_val.sub continuous_const).norm.sumElim (continuous_val.add continuous_const).norm

/-- A neighbourhood of the two points contains small discs. -/
theorem exists_caps {W : Set (Surface ⊕ Surface)} (hW : IsOpen W)
    (h1 : .inl (pole true) ∈ W) (h2 : .inr (pole false) ∈ W) : ∃ r > 0, caps r ⊆ W := by
  have hi : IsInducing val := IsInducing.subtypeVal
  have key : ∀ (f : Surface → Surface ⊕ Surface) (b : Bool), Continuous f → f (pole b) ∈ W →
      ∃ r > 0, ∀ q, ‖val q - centre b‖ < r → f q ∈ W := fun f b hf hb => by
    obtain ⟨r, hr, h⟩ := (Metric.nhds_basis_ball.comap val).mem_iff.1
      (hi.nhds_eq_comap (pole b) ▸ hf.continuousAt (hW.mem_nhds hb))
    exact ⟨r, hr, fun q hq => h (mem_ball_iff_norm.2 hq)⟩
  obtain ⟨r, hr, h⟩ := key _ true continuous_inl h1
  obtain ⟨s, hs, h'⟩ := key _ false continuous_inr h2
  refine ⟨min r s, lt_min hr hs, ?_⟩
  rintro (q | q) hq
  · exact h q (lt_of_lt_of_le (by simpa [caps, centre] using hq) (min_le_left r s))
  · exact h' q (lt_of_lt_of_le (by simpa [caps, centre] using hq) (min_le_right r s))

/-- If `s` is small, the disc of degree two for `1 - s` is close to two discs off small caps. -/
theorem isCloseOff_caps {s r ε : ℝ} (hs : 0 < s) (hs1 : s < 1) (hr : 0 < r) (hrε : 2 * r ≤ ε)
    (hsr : s < r / 2) (hq : 2 * s / (r / 2 - s) < r / 2)
    {U : Set ((Surface ⊕ Surface) × (Fin 3 → ℂ))}
    (hU : ∀ p x, ‖x - twoDiscs.toFun p‖ < ε → (p, x) ∈ U) {δ : ℝ} (hδ : 0 < δ) (ha : |1 - s| < 1) :
    BareMap.IsCloseOff (u := twoDiscs) (v := double ha) (caps r) U δ (parts ha) := by
  have ha' : |-(1 - s)| < 1 := by rwa [abs_neg]
  have hle : 2 * s / (r - s) < r / 2 := lt_of_le_of_lt
    (div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)) hq
  refine ⟨?_, ?_, fun q hq' => ?_⟩
  · let O : Opens (Surface ⊕ Surface) := ⟨{p | r / 2 < p.elim (fun q => ‖val q - 1‖)
      fun q => ‖val q + 1‖}, isOpen_lt continuous_const continuous_elim⟩
    have hcross : ∀ p q : Surface, Sum.inl p ∈ O → Sum.inr q ∈ O → p ≠ turn ha q := by
      rintro p q hp hq' rfl
      have h := norm_moebius_sub_le hs hs1 hsr (norm_val_le q) (le_of_lt hq')
      exact absurd (h.trans_lt hq) (not_lt.2 (le_of_lt hp))
    have hinj : Function.Injective fun p : O => parts ha p := by
      rintro ⟨p | p, hp⟩ ⟨q | q, hq'⟩ h
      · exact Subtype.ext (congrArg Sum.inl h)
      · exact absurd h (hcross p q hp hq')
      · exact absurd h.symm (hcross q p hq' hp)
      · exact Subtype.ext (congrArg Sum.inr ((turnHomeomorph ha).injective h))
    exact ⟨O, fun p (hp : ¬ _ < r) => lt_of_lt_of_le (by linarith) (not_lt.1 hp),
      .of_continuous_injective_isOpenMap ((continuous_parts ha).comp continuous_subtype_val) hinj
        ((isOpenMap_parts ha).comp O.isOpen.isOpenMap_subtype_val),
      isHolomorphicUpTo_of_isHolomorphic (isHolomorphic_parts ha O) hδ.le⟩
  · rintro (p | p) hp <;> refine hU _ _ ?_
    · have h := norm_moebius_add_le hs hs1 (by linarith) (norm_val_le p) (not_lt.1 hp)
      show ‖axis (val p * moebius (-(1 - s)) (val p)) - axis (-val p)‖ < ε
      rw [← map_sub, norm_axis, sub_neg_eq_add, ← mul_add_one, norm_mul]
      calc _ ≤ 1 * ‖moebius (-(1 - s)) (val p) + 1‖ :=
            mul_le_mul_of_nonneg_right (norm_val_le p) (norm_nonneg _)
        _ < ε := by linarith
    · have h := norm_moebius_sub_le hs hs1 (by linarith) (norm_val_le p) (not_lt.1 hp)
      show ‖axis (moebius (1 - s) (val p) * moebius (-(1 - s)) (moebius (1 - s) (val p))) -
        axis (val p)‖ < ε
      rw [moebius_neg_moebius ha (norm_val_le p), ← map_sub, norm_axis, ← sub_one_mul, norm_mul]
      calc _ ≤ ‖moebius (1 - s) (val p) - 1‖ * 1 :=
            mul_le_mul_of_nonneg_left (norm_val_le p) (norm_nonneg _)
        _ < ε := by linarith
  · have h1 : ‖val q - 1‖ < r := by_contra fun h => hq' ⟨.inl q, h, rfl⟩
    have h2 : ‖moebius (-(1 - s)) (val q) + 1‖ < r := by_contra fun h =>
      hq' ⟨.inr ((turnHomeomorph ha).symm q), h, (turnHomeomorph ha).apply_symm_apply q⟩
    refine ⟨.inl (pole true), by simpa [caps, val_pole, centre] using hr, hU _ _ ?_⟩
    show ‖axis (val q * moebius (-(1 - s)) (val q)) - axis (-val (pole true))‖ < ε
    have e : val q * moebius (-(1 - s)) (val q) - -val (pole true) =
        val q * (moebius (-(1 - s)) (val q) + 1) - (val q - 1) := by
      rw [val_pole]; simp only [centre, if_true]; ring
    rw [← map_sub, norm_axis, e]
    refine (norm_sub_le _ _).trans_lt ?_
    rw [norm_mul]
    have := mul_le_mul_of_nonneg_right (norm_val_le q)
      (norm_nonneg (moebius (-(1 - s)) (val q) + 1))
    linarith

/-- The parameters `1 - 1 / (n + 2)` lie between `-1` and `1`. -/
theorem abs_radius_lt (n : ℕ) : |1 - 1 / ((n : ℝ) + 2)| < 1 := by
  have h : 0 < 1 / ((n : ℝ) + 2) := by positivity
  have h' : 1 / ((n : ℝ) + 2) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  exact abs_lt.2 ⟨by linarith, by linarith⟩

open Classical in
/-- The two points over the node. -/
def overNode : Finset (Surface ⊕ Surface) := {.inl (pole true), .inr (pole false)}

/-- The discs `z ↦ z (z - a) / (1 - a z)` tend, as `a → 1`, to two discs off the two points over
the node. -/
theorem tendsto_double : Tendsto (fun n : ℕ =>
      (⟨double (abs_radius_lt n), parts (abs_radius_lt n)⟩ :
        Σ v : BareMap cylinder, twoDiscs.carrier → v.carrier))
    atTop (twoDiscs.approach overNode) := by
  simp only [BareMap.approach, tendsto_iInf, tendsto_principal]
  rintro W ⟨hW, hPW⟩ U ⟨hU, hu⟩ δ hδ
  have hPW : .inl (pole true) ∈ W ∧ .inr (pole false) ∈ W :=
    ⟨hPW (by simp [overNode]), hPW (by simp [overNode])⟩
  obtain ⟨ε, hε, hU⟩ := BareMap.exists_tube _ hU hu
  obtain ⟨r₀, hr₀, hr₀W⟩ := exists_caps hW hPW.1 hPW.2
  set r := min r₀ (ε / 2) with hr
  have hr0 : 0 < r := lt_min hr₀ (by positivity)
  have hlim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  have hlim' : Tendsto (fun s : ℝ => 2 * s / (r / 2 - s)) (𝓝 0) (𝓝 0) := by
    have : ContinuousAt (fun s : ℝ => 2 * s / (r / 2 - s)) 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by simp [hr0.ne'])
    simpa [ContinuousAt] using this
  filter_upwards [hlim.eventually (gt_mem_nhds (half_pos hr0)),
    (hlim'.comp hlim).eventually (gt_mem_nhds (half_pos hr0))] with n h1 h2
  refine BareMap.IsCloseOff.mono (isCloseOff_caps (by positivity) ?_ hr0 ?_ h1 h2 hU hδ _)
    fun p hp => hr₀W ((show _ < r from hp).trans_le (min_le_left _ _))
  · rw [div_lt_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  · linarith [min_le_right r₀ (ε / 2)]

/-- Connected curves may tend to a curve that is not connected. -/
theorem exists_tendsto_of_connectedSpace :
    ∃ (u : BareMap cylinder) (P : Finset u.carrier)
      (v : ℕ → Σ v : BareMap cylinder, u.carrier → v.carrier),
      ¬ ConnectedSpace u.carrier ∧ (∀ n, ConnectedSpace (v n).1.carrier) ∧
        Tendsto v atTop (u.approach P) := by
  refine ⟨twoDiscs, overNode, _, fun _ => ?_, fun _ => inferInstanceAs (ConnectedSpace Surface),
    tendsto_double⟩
  rcases isClopen_iff.1 (⟨isClosed_range_inl, isOpen_range_inl⟩ :
    IsClopen (range (Sum.inl : Surface → Surface ⊕ Surface))) with h | h
  · exact (h ▸ mem_range_self middle : Sum.inl middle ∈ (∅ : Set (Surface ⊕ Surface)))
  · obtain ⟨q, hq⟩ := h.symm.subset (mem_univ (Sum.inr middle))
    cases hq

/-! ### The complex structure of the domain -/

/-- **Without exceptional points** a bare map that is as close as wished to `u` is `u` itself, in
another parametrisation. -/
theorem pure_le_approach_empty_iff {X : Type} [TopologicalSpace X] [T1Space X] {L : Set X}
    {u v : BareMap L} {ψ : u.carrier → v.carrier} :
    pure (⟨v, ψ⟩ : Σ v : BareMap L, u.carrier → v.carrier) ≤ u.approach ∅ ↔
      IsHomeomorph ψ ∧ BorderedRiemannSurface.IsHolomorphic ψ ∧ v.toFun ∘ ψ = u.toFun := by
  constructor
  · intro h
    have hv : v.toFun ∘ ψ = u.toFun :=
      funext fun p => eq_of_pure_le_approach h (Finset.notMem_empty p)
    simp only [BareMap.approach, le_iInf_iff, le_principal_iff, mem_pure] at h
    have h1 (δ : ℝ) (hδ : 0 < δ) : (IsOpenEmbedding fun p : (⊤ : Opens u.carrier) => ψ p) ∧
        IsHolomorphicUpTo δ ψ ∧ Function.Surjective ψ := by
      obtain ⟨⟨O, hO, he, hh⟩, -, h2⟩ := h ∅ ⟨isOpen_empty, by simp⟩ univ
        ⟨isOpen_univ, fun _ => trivial⟩ δ hδ
      obtain rfl : O = ⊤ := top_le_iff.1 fun p _ => hO (notMem_empty p)
      refine ⟨he, isHolomorphicUpTo_top_iff.1 hh, fun q => by_contra fun hq => ?_⟩
      obtain ⟨p, hp, -⟩ := h2 q fun ⟨p, _, hp⟩ => hq ⟨p, hp⟩
      exact hp
    have he : IsOpenEmbedding ψ :=
      (h1 1 one_pos).1.comp (topDiffeo u.carrier).toHomeomorph.isOpenEmbedding
    exact ⟨⟨he.continuous, he.isOpenMap, he.injective, (h1 1 one_pos).2.2⟩,
      isHolomorphic_iff_forall.2 fun δ hδ => (h1 δ hδ).2.1, hv⟩
  · rintro ⟨hψ, hh, hv⟩
    simp only [BareMap.approach, le_iInf_iff, le_principal_iff, mem_pure]
    rintro W - U ⟨-, hU⟩ δ hδ
    have hg (p) : (p, v.toFun (ψ p)) ∈ U := by
      rw [show v.toFun (ψ p) = u.toFun p from congrFun hv p]
      exact hU p
    refine ⟨⟨⊤, fun _ _ => trivial, hψ.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal,
      isHolomorphicUpTo_top_iff.2 (isHolomorphicUpTo_of_isHolomorphic hh (le_of_lt hδ))⟩,
      fun p _ => hg p, fun q hq => ?_⟩
    obtain ⟨p, rfl⟩ := hψ.surjective q
    exact ⟨p, by_contra fun hp => hq ⟨p, hp, rfl⟩, hg p⟩

/-- The reflected disc does not tend to the disc. -/
theorem not_pure_le_approach_conj :
    ¬ pure (⟨conjDisc, conjPoint⟩ : Σ v : BareMap cylinder, Surface → v.carrier) ≤
      disc.approach ∅ := fun h =>
  not_isHolomorphic_reflection (O := ⊤) trivial val_conjPoint
    (isHolomorphic_comp_coe (pure_le_approach_empty_iff (u := disc) (v := conjDisc).1 h).2.1 _)

open Manifold RectangularTorus

/-- **The change of the complex structure.** The identity `ℂ / (ℤ + i eˢ ℤ) → ℂ / (ℤ + i eᵗ ℤ)`
changes the complex structure by `|1 - r| / (1 + r)`, where `r = e^(t - s)`. -/
theorem isHolomorphicUpTo_ident_iff {s t δ : ℝ} : IsHolomorphicUpTo δ (ident s t) ↔
    |1 - Real.exp (t - s)| ≤ δ * (1 + Real.exp (t - s)) := by
  have h0 : 0 < 1 + Real.exp (t - s) := by positivity
  have h1 (c z : ℂ) : HasFDerivAt (fun w => stretch (t - s) w + c) (stretch (t - s)) z :=
    (stretch (t - s)).hasFDerivAt.add_const c
  have h2 : stretch (t - s) 1 + Complex.I * stretch (t - s) Complex.I =
      ((1 - Real.exp (t - s) : ℝ) : ℂ) := by
    simp only [stretch_apply]
    apply Complex.ext <;> simp
    ring
  have h3 : stretch (t - s) 1 - Complex.I * stretch (t - s) Complex.I =
      ((1 + Real.exp (t - s) : ℝ) : ℂ) := by
    simp only [stretch_apply]
    apply Complex.ext <;> simp
  constructor
  · intro h
    let x : Unbordered (RectangularTorus s) := proj s 0
    let e := chartAt (EuclideanHalfSpace 2) x
    have hx : e x = ofComplex Complex.I := congrArg ofComplex (add_sub_cancel _ _)
    have hs : x ∈ e.source := mem_chart_source _ x
    have hI : 0 < Complex.I.im := by simp
    have hz : ofComplex Complex.I ∈ e.target ∩ e.symm ⁻¹' (ident s t ⁻¹'
        (chartAt (EuclideanHalfSpace 2) (ident s t x)).source) := by
      refine ⟨hx ▸ e.map_source hs, ?_⟩
      rw [← hx, mem_preimage, mem_preimage, e.left_inv hs]
      exact mem_chart_source _ _
    obtain ⟨c, hc⟩ := exists_eventuallyEq s t (chart_mem_atlas _ x) (chart_mem_atlas _ _) hI hz
    have h4 := (h.2 e (chart_mem_atlas _ x) _ (chart_mem_atlas _ (ident s t x)) _ hI hz).2
    rw [hc.fderiv_eq, (h1 c _).fderiv, h2, h3, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_of_nonneg h0.le] at h4
    exact h4
  · intro h
    refine ⟨continuous_id, fun e he e' he' z hz hz' => ?_⟩
    obtain ⟨c, hc⟩ := exists_eventuallyEq s t he he' hz hz'
    refine ⟨((stretch (t - s)).contDiff.add contDiff_const).contDiffAt.congr_of_eventuallyEq hc, ?_⟩
    rw [hc.fderiv_eq, (h1 c z).fderiv, h2, h3, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_of_nonneg h0.le]
    exact h

/-- The torus `ℂ / (ℤ + i eᵗ ℤ)`, mapped identically to the pairs of angles. -/
abbrev torus (t : ℝ) : BareMap (∅ : Set SquareTorus) where
  carrier := Unbordered (RectangularTorus t)
  toFun := fun p => p
  continuous_toFun := by exact continuous_id
  mapsTo_boundary := by exact Unbordered.boundary_eq_empty.subset
  isBare := fun p => by
    obtain ⟨q, hq⟩ := exists_ne (show RectangularTorus t from p)
    exact ⟨q, PreconnectedSpace.connectedComponent_eq_univ p ▸ mem_univ _, hq⟩

/-- Tori of different shapes are not isomorphic. -/
theorem isIsomorphic_torus_iff {s t : ℝ} : (torus s).IsIsomorphic (torus t) ↔ s = t := by
  refine ⟨fun ⟨e, he, h⟩ => ?_, fun h => h ▸ ⟨Diffeomorph.refl _ _ _,
    BorderedRiemannSurface.isBiholomorphism_refl, rfl⟩⟩
  have h1 : IsHolomorphicUpTo 0 (ident s t) := by
    rw [show ident s t = e from h.symm]
    exact isHolomorphicUpTo_of_isHolomorphic he.1 le_rfl
  have h2 := isHolomorphicUpTo_ident_iff.1 h1
  rw [zero_mul, abs_nonpos_iff, sub_eq_zero, eq_comm, Real.exp_eq_one_iff, sub_eq_zero] at h2
  exact h2.symm

/-- Tori of almost the same shape are close. -/
theorem isCloseOff_torus {s t δ : ℝ} (h : |1 - Real.exp (t - s)| ≤ δ * (1 + Real.exp (t - s)))
    {W : Set (torus s).carrier} {U : Set ((torus s).carrier × SquareTorus)}
    (hU : ∀ p, (p, (torus s).toFun p) ∈ U) :
    BareMap.IsCloseOff (u := torus s) (v := torus t) W U δ (ident s t) := by
  have he : IsOpenEmbedding fun p : (⊤ : Opens (torus s).carrier) => ident s t p := by
    exact isOpen_univ.isOpenEmbedding_subtypeVal
  have hh : IsHolomorphicUpTo δ fun p : (⊤ : Opens (torus s).carrier) => ident s t p :=
    isHolomorphicUpTo_top_iff.2 (isHolomorphicUpTo_ident_iff.2 h)
  exact ⟨⟨⊤, fun _ _ => trivial, he, hh⟩, fun p _ => hU p, fun q hq =>
    ⟨q, by_contra fun h => hq ⟨q, h, rfl⟩, hU q⟩⟩

/-- **The complex structure of the domain may change.** The torus `ℂ / (ℤ + i eᵗ ℤ)` tends to
`ℂ / (ℤ + i eˢ ℤ)` as `t` tends to `s`. -/
theorem tendsto_torus (s : ℝ) :
    Tendsto (fun t => (⟨torus t, ident s t⟩ : Σ v : BareMap (∅ : Set SquareTorus),
      (torus s).carrier → v.carrier)) (𝓝 s) ((torus s).approach ∅) := by
  simp only [BareMap.approach, tendsto_iInf, tendsto_principal]
  rintro W - U ⟨-, hU⟩ δ (hδ : 0 < δ)
  have h1 : Continuous fun t => |1 - Real.exp (t - s)| := by fun_prop
  have h2 : Continuous fun t => δ * (1 + Real.exp (t - s)) := by fun_prop
  filter_upwards [(h1.continuousAt (x := s)).eventually_lt (h2.continuousAt (x := s))
    (by simpa using hδ)] with t ht
  exact isCloseOff_torus ht.le hU

end SkeinCount.BareMapSanity

namespace Supplements.BareMapConvergence

open SkeinCount SkeinCount.DiscMaps Canon.Models.CayleyDisc SphereDisc

open Canon.Models.RiemannSphereOnePoint in
attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-! ### Boundary circles that shrink to a point -/

/-- The Riemann sphere, mapped identically to itself. -/
abbrev sphere (L : Set (OnePoint ℂ)) : BareMap L where
  carrier := Unbordered (OnePoint ℂ)
  toFun := fun p => p
  continuous_toFun := by exact continuous_id
  mapsTo_boundary := by
    rw [Unbordered.boundary_eq_empty]
    exact mapsTo_empty _ _
  isBare := fun p => by
    obtain ⟨q, hq⟩ := exists_ne (show OnePoint ℂ from p)
    exact ⟨q, PreconnectedSpace.connectedComponent_eq_univ p ▸ mem_univ _, hq⟩

/-- The disc of radius `r` in the Riemann sphere, with its boundary in `L`. -/
abbrev roundDisc {L : Set (OnePoint ℂ)} {r : ℝ} (hr : 0 < r)
    (hL : ∀ z : ℂ, ‖z‖ = r → (z : OnePoint ℂ) ∈ L) : BareMap L where
  carrier := Surface
  toFun p := (r * val p : ℂ)
  continuous_toFun := OnePoint.continuous_coe.comp (continuous_const.mul continuous_val)
  mapsTo_boundary p hp := hL _ (by
    rw [norm_mul, (mem_boundary_iff p).1 hp, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le])
  isBare p := by
    obtain ⟨q, hq⟩ := exists_val_ne (val p)
    exact ⟨q, PreconnectedSpace.connectedComponent_eq_univ (X := Surface) p ▸ mem_univ _,
      fun h => hq (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') (OnePoint.coe_injective h))⟩

/-- **The elliptic node.** Discs in the Riemann sphere whose radius tends to infinity, so that their
boundary shrinks to the point at infinity, tend to the whole sphere off this point. -/
theorem tendsto_roundDisc {L : Set (OnePoint ℂ)}
    (hL : ∀ n : ℕ, ∀ z : ℂ, ‖z‖ = n + 1 → (z : OnePoint ℂ) ∈ L) :
    Tendsto (fun n : ℕ => (⟨roundDisc (by positivity) (hL n), shrink (n + 1)⟩ :
      Σ v : BareMap L, (sphere L).carrier → v.carrier)) atTop
        ((sphere L).approach {show OnePoint ℂ from OnePoint.infty}) := by
  simp only [BareMap.approach, tendsto_iInf, tendsto_principal]
  rintro W ⟨hW, hPW⟩ U ⟨-, hU⟩ δ (hδ : 0 < δ)
  -- the complement of `W` lies in a disc
  have h0 : OnePoint.infty ∈ (show Set (OnePoint ℂ) from W) :=
    hPW (Finset.mem_coe.2 (Finset.mem_singleton_self _))
  obtain ⟨R, hR⟩ := ((OnePoint.isOpen_iff_of_mem h0).1 hW).2.isBounded.subset_ball (0 : ℂ)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop R] with n hn
  have hr : (0 : ℝ) < n + 1 := by positivity
  have hv (z : ℂ) (hz : ‖z‖ ≤ n + 1) :
      (roundDisc hr (hL n)).toFun (shrink (n + 1) (show OnePoint ℂ from z)) = z := by
    show ((((n : ℝ) + 1 : ℝ) * val (shrink (n + 1) _) : ℂ) : OnePoint ℂ) = z
    rw [val_shrink hz, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hr.ne')]
  have hW' (p : Unbordered (OnePoint ℂ)) (hp : p ∉ W) :
      ∃ z : ℂ, ‖z‖ < n + 1 ∧ (z : OnePoint ℂ) = p := by
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 fun h : (show OnePoint ℂ from p) = _ =>
      hp (h ▸ h0)
    exact ⟨z, (mem_ball_zero_iff.1 (hR fun h => hp (hz ▸ h))).trans_le (by linarith), hz⟩
  refine ⟨⟨ball (n + 1), fun p hp => ?_, isOpenEmbedding_shrink hr,
    isHolomorphicUpTo_of_isHolomorphic (isHolomorphic_shrink _) hδ.le⟩, fun p hp => ?_,
    fun q hq => ⟨(roundDisc hr (hL n)).toFun q, by_contra fun hp => hq ?_, hU _⟩⟩
  · obtain ⟨z, hz, rfl⟩ := hW' p hp
    exact ⟨z, mem_ball_zero_iff.2 hz, rfl⟩
  · obtain ⟨z, hz, rfl⟩ := hW' p hp
    exact (hv z hz.le).symm ▸ hU _
  · have h1 : ‖(((n : ℝ) + 1 : ℝ) : ℂ) * val q‖ ≤ n + 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
      exact mul_le_of_le_one_right hr.le (norm_val_le q)
    exact ⟨_, hp, val_injective ((val_shrink h1).trans
      (mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hr.ne')))⟩

/-- Curves with boundary may tend to a closed curve. -/
theorem exists_tendsto_of_boundary_nonempty :
    ∃ (L : Set (OnePoint ℂ)) (u : BareMap L) (P : Finset u.carrier)
      (v : ℕ → Σ v : BareMap L, u.carrier → v.carrier), (𝓡∂ 2).boundary u.carrier = ∅ ∧
        (∀ n, ((𝓡∂ 2).boundary (v n).1.carrier).Nonempty) ∧ Tendsto v atTop (u.approach P) :=
  ⟨univ, sphere univ, {show OnePoint ℂ from OnePoint.infty},
    fun n => ⟨roundDisc (by positivity) fun _ _ => mem_univ _, shrink (n + 1)⟩,
    Unbordered.boundary_eq_empty (S := OnePoint ℂ), fun _ => ⟨pole true, (mem_boundary_iff _).2 (by
      rw [val_pole, norm_centre])⟩, tendsto_roundDisc fun _ _ _ => mem_univ _⟩

end Supplements.BareMapConvergence

end
