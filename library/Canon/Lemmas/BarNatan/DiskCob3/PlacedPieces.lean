/-
The components of surfaces that are placed into the holes of a picture.
-/
import Canon.Lemmas.BarNatan.ArcPicture.Placing.Seams
import Canon.Lemmas.BarNatan.DiscSystem.SurfaceType
import Canon.Lemmas.BarNatan.DiskCob3.HoleCut
import Canon.Lemmas.Khovanov.MarkedRegion.CurveEnds

/-!
# The components of a placed surface

Cobordisms are placed into the cylinders over the holes of a picture and joined by the curtains over
its arcs.  A component of the result consists of curtains and of components of the cobordisms.

## Main result

* `BarNatan.ArcPicture.two_mul_eulerCharacteristic_of_mem_pieces`: the Euler characteristic of a
  component.
-/

open Set Metric Topology AlgebraicTopology FurtherNotions

noncomputable section

namespace BarNatan.ArcPicture

open CylinderCobordism (solidCylinder)
open DiskCob3 (IsCobordism)

/-- A connected part of a set lies in a component as soon as it meets it. -/
theorem subset_of_mem_pieces_of_mem {E : Type*} [TopologicalSpace E] {F K A : Set E}
    (hK : K ∈ pieces F) (hA : IsPreconnected A) (hAF : A ⊆ F) {x : E} (hx : x ∈ A) (hxK : x ∈ K) :
    A ⊆ K := by
  obtain ⟨y, -, rfl⟩ := hK
  rw [connectedComponentIn_eq hxK]
  exact hA.subset_connectedComponentIn hx hAF

variable {ι : Type} {ks : ι → ℕ} {k : ℕ} {P : ArcPicture ι ks k} (hP : P.IsCollared)
  {S S' : ∀ i, DiskCob3 (circlePoints (ks i))} {C : ι → Set (ℂ × ℝ)}
  (hC : ∀ i, IsCobordism (S i) (S' i) (C i))

include hC

/-- The levels of the cobordisms fit into the holes. -/
theorem fits_level {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : Fits ks fun i => {w | (w, t) ∈ C i} where
  subset i w hw := ((hC i).subset_solidCylinder hw).1
  sphere i w hw := by
    obtain ⟨r, hr, h⟩ := (hC i).exists_radial
    refine (h w t (by rwa [hw]) hw.le ht.1 ht.2).trans ?_
    rw [mem_rays_iff (norm_pos_iff.1 (by linarith)), hw, Complex.ofReal_one, div_one]

include hP

/-- In a hole the surface is the cobordism that is placed into it. -/
theorem coord_mem_actSurface {i : ι} {w : ℂ} {t : ℝ} (hw : ‖w‖ ≤ 1) :
    (P.coord i w, t) ∈ P.actSurface C ↔ (w, t) ∈ C i := by
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · rw [mem_actSurface ht]
    exact coord_mem_actCurve hP (fits_level hC ht) hw
  · exact iff_of_false (fun h => ht (actSurface_subset (fun i => (hC i).subset_solidCylinder) h).2)
      fun h => ht ((hC i).subset_solidCylinder h).2

/-- Off the open holes the surface consists of the curtains over the arcs. -/
theorem mem_actSurface_iff {p : ℂ × ℝ} (hp : ∀ i, p.1 ∉ ball (P.centre i) (P.radius i)) :
    p ∈ P.actSurface C ↔ p ∈ (⋃₀ P.arcs) ×ˢ Icc (0 : ℝ) 1 := by
  refine ⟨fun h => ?_, Or.inl⟩
  have ht := (actSurface_subset (fun i => (hC i).subset_solidCylinder) h).2
  exact ⟨mem_sUnion_arcs_of_mem_actCurve hP (fits_level hC ht) ((mem_actSurface ht).1 h) hp, ht⟩

variable [Finite ι]

/-- Near the boundary of a hole the surface consists of radial strips. -/
theorem exists_coord_smul_mem_iff (i : ι) : ∃ ε > 0, ∀ v : ℂ, ‖v‖ = 1 → ∀ r t : ℝ, |r - 1| < ε →
    ((P.coord i (r • v), t) ∈ P.actSurface C ↔ v ∈ circlePoints (ks i) ∧ t ∈ Icc (0 : ℝ) 1) := by
  obtain ⟨ε, hε, -, hcol⟩ := hP.exists_collar
  obtain ⟨r₀, hr₀, hrad⟩ := (hC i).exists_radial
  obtain ⟨δ, hδ, hfar⟩ := P.exists_forall_coord_notMem i
  have hr₀' : 0 < 1 - r₀ := by linarith
  refine ⟨min (min ε (1 - r₀)) (min δ 1), by positivity, fun v hv r t hr => ?_⟩
  rw [lt_min_iff, lt_min_iff, lt_min_iff] at hr
  simp only [abs_lt] at hr
  have hn : ‖r • v‖ = r := by
    rw [norm_smul, hv, mul_one, Real.norm_of_nonneg (by linarith)]
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast (show 0 < r by linarith).ne'
  have hdiv : r • v / ‖r • v‖ = v := by
    rw [hn, Complex.real_smul, mul_div_cancel_left₀ v hr0]
  rcases le_or_gt r 1 with h1 | h1
  · rw [coord_mem_actSurface hP hC (by rwa [hn])]
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · rw [hrad _ t (by linarith) (by linarith) ht.1 ht.2, and_iff_left ht,
        mem_rays_iff (norm_pos_iff.1 (by linarith)), hdiv]
    · exact iff_of_false (fun h => ht ((hC i).subset_solidCylinder h).2) fun h => ht h.2
  · have h2 : ∀ j, P.coord i (r • v) ∉ ball (P.centre j) (P.radius j) := fun j h => by
      by_cases hj : j = i
      · subst hj
        linarith [coord_mem_ball.1 h]
      · exact hfar _ (by linarith) j hj (ball_subset_closedBall h)
    rw [mem_actSurface_iff hP hC h2, mem_prod, hcol i _ (by linarith) (by linarith), hdiv]

variable {K : Set (ℂ × ℝ)} (hK : K ∈ pieces (P.actSurface C))
include hK

/-- A component of the surface is radial near the boundaries of the holes. -/
theorem isRadialAt_of_mem_pieces (i : ι) : P.IsRadialAt K i := by
  obtain ⟨ε, hε, h⟩ := exists_coord_smul_mem_iff hP hC i
  refine ⟨ε, hε, fun v hv r t hr => ?_⟩
  by_cases hvt : v ∈ circlePoints (ks i) ∧ t ∈ Icc (0 : ℝ) 1
  · have hA : IsPreconnected ((fun s : ℝ => (P.coord i (s • v), t)) '' ball 1 ε) :=
      (convex_ball (1 : ℝ) ε).isPreconnected.image _
        (((P.coordHomeomorph i).continuous.comp (by fun_prop)).prodMk continuous_const).continuousOn
    have hAF : (fun s : ℝ => (P.coord i (s • v), t)) '' ball 1 ε ⊆ P.actSurface C := by
      rintro _ ⟨s, hs, rfl⟩
      exact (h v hv s t hs).2 hvt
    have h1 : (P.coord i v, t) ∈ (fun s : ℝ => (P.coord i (s • v), t)) '' ball 1 ε :=
      ⟨1, mem_ball_self hε, by simp⟩
    have h2 : (P.coord i (r • v), t) ∈ (fun s : ℝ => (P.coord i (s • v), t)) '' ball 1 ε :=
      ⟨r, hr, rfl⟩
    exact ⟨fun h' => subset_of_mem_pieces_of_mem hK hA hAF h2 h' h1,
      fun h' => subset_of_mem_pieces_of_mem hK hA hAF h1 h' h2⟩
  · have h1 := h v hv 1 t (by simpa using hε)
    rw [one_smul] at h1
    exact iff_of_false (fun h' => hvt ((h v hv r t hr).1 (subset_of_mem_pieces hK h')))
      fun h' => hvt (h1.1 (subset_of_mem_pieces hK h'))

omit [Finite ι] hP hC hK in
/-- The curtain over an arc has half as many ends as its Euler characteristic. -/
theorem two_mul_eulerCharacteristic_curtain {A : Set ℂ} (hA : A ∈ P.arcs) :
    (∃ N, IsHomologyFinite ↥(A ×ˢ Icc (0 : ℝ) 1) N) ∧
      2 * eulerCharacteristic ↥(A ×ˢ Icc (0 : ℝ) 1) = {x | P.mark x ∈ A}.ncard := by
  have := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have key : ∀ n : ℤ, IsHomologyFinite A 3 ∧ eulerCharacteristic A = n →
      (∃ N, IsHomologyFinite ↥(A ×ˢ Icc (0 : ℝ) 1) N) ∧
        eulerCharacteristic ↥(A ×ˢ Icc (0 : ℝ) 1) = n := fun n h => by
    have h1 := h.1.prod_of_contractibleSpace (Y := Icc (0 : ℝ) 1)
    let e := Homeomorph.Set.prod A (Icc (0 : ℝ) 1)
    exact ⟨⟨3, h1.1.of_homeomorph e.symm⟩, by
      rw [eulerCharacteristic_eq_of_homeomorph e, h1.2, h.2]⟩
  rcases P.closed_or_ends A hA with h | ⟨x, y, h, h'⟩
  · obtain ⟨h1, h2⟩ := key 0 (Supplements.MarkedRegion.eulerCharacteristic_jordanCurve h.1)
    have h3 : {x | P.mark x ∈ A} = ∅ := eq_empty_of_forall_notMem fun x hx =>
      (P.disjoint_inner_range _).le_bot ⟨h.2 hx, P.mark_mem x⟩
    exact ⟨h1, by rw [h2, h3, ncard_empty]; rfl⟩
  · obtain ⟨h1, h2⟩ := key 1 (Supplements.MarkedRegion.eulerCharacteristic_arc h)
    have h3 : {z | P.mark z ∈ A} = {x, y} := by
      ext z
      refine ⟨fun hz => ?_, ?_⟩
      · by_contra hne
        refine (P.disjoint_inner_range _).le_bot ⟨h' ⟨hz, fun h'' => hne ?_⟩, P.mark_mem z⟩
        exact h''.imp (fun e => P.mark_injective e) fun e => P.mark_injective e
      · rintro (rfl | rfl)
        exacts [h.left_mem, h.right_mem]
    have h4 : x ≠ y := fun e => h.ne (by rw [e])
    exact ⟨h1, by rw [h2, h3, ncard_pair h4]; rfl⟩

omit [Finite ι] hP hC in
/-- A component contains a curtain as soon as it meets it. -/
theorem curtain_subset_of_mem_pieces {A : Set ℂ} (hA : A ∈ P.arcs) {p : ℂ × ℝ}
    (hp : p ∈ A ×ˢ Icc (0 : ℝ) 1) (hpK : p ∈ K) : A ×ˢ Icc (0 : ℝ) 1 ⊆ K :=
  subset_of_mem_pieces_of_mem hK ((isPreconnected_of_mem_arcs hA).prod isPreconnected_Icc)
    (fun _ hq => Or.inl ⟨⟨A, hA, hq.1⟩, hq.2⟩) hp hpK

/-- The part of a component off the holes. -/
theorem two_mul_eulerCharacteristic_partOff : (∃ N, IsHomologyFinite ↥(P.partOff K univ) N) ∧
    2 * eulerCharacteristic ↥(P.partOff K univ) = {x | (P.mark x, (0 : ℝ)) ∈ K}.ncard := by
  classical
  have hT : {A ∈ P.arcs | A ×ˢ Icc (0 : ℝ) 1 ⊆ K}.Finite := P.finite_arcs.subset (sep_subset _ _)
  have e : P.partOff K univ = ⋃ A ∈ hT.toFinset, A ×ˢ Icc (0 : ℝ) 1 := by
    ext p
    simp only [mem_iUnion, Finite.mem_toFinset, exists_prop]
    refine ⟨fun ⟨hp, hp'⟩ => ?_, fun ⟨A, hA, hp⟩ => ⟨hA.2 hp, fun i _ hi => ?_⟩⟩
    · obtain ⟨⟨A, hA, hz⟩, ht⟩ :=
        (mem_actSurface_iff hP hC fun i => hp' i trivial).1 (subset_of_mem_pieces hK hp)
      exact ⟨A, ⟨hA, curtain_subset_of_mem_pieces hK hA ⟨hz, ht⟩ hp⟩, hz, ht⟩
    · exact (P.sUnion_arcs_subset ⟨A, hA.1, hp.1⟩).2 (mem_iUnion.2 ⟨i, hi⟩)
  have h1 := Underlying.eulerCharacteristic_biUnion (s := hT.toFinset)
    (K := fun A => A ×ˢ Icc (0 : ℝ) 1)
    (fun A hA => (isCompact_of_mem_arcs (hT.mem_toFinset.1 hA).1).prod isCompact_Icc)
    (fun A hA B hB hAB => ?_)
    fun A hA => (two_mul_eulerCharacteristic_curtain (hT.mem_toFinset.1 hA).1).1
  · rw [e]
    refine ⟨h1.1, ?_⟩
    have := Fintype.ofFinite (ArcEnd ι ks k)
    have h2 : {x | (P.mark x, (0 : ℝ)) ∈ K} =
        ↑(hT.toFinset.biUnion fun A => Finset.univ.filter fun x => P.mark x ∈ A) := by
      ext x
      simp only [Finset.coe_biUnion, Finset.mem_coe, Finite.mem_toFinset, mem_iUnion, exists_prop,
        Finset.mem_filter_univ]
      refine ⟨fun hx => ?_, fun ⟨A, hA, hx⟩ => hA.2 ⟨hx, by simp⟩⟩
      exact ⟨P.arcAt x, ⟨arcAt_mem x, curtain_subset_of_mem_pieces hK (arcAt_mem x)
        (p := (P.mark x, 0)) ⟨mark_mem_arcAt x, by simp⟩ hx⟩, mark_mem_arcAt x⟩
    rw [h1.2, Finset.mul_sum, h2, ncard_coe_finset, Finset.card_biUnion, Nat.cast_sum]
    · refine Finset.sum_congr rfl fun A hA => ?_
      rw [(two_mul_eulerCharacteristic_curtain (hT.mem_toFinset.1 hA).1).2, ← ncard_coe_finset,
        Finset.coe_filter_univ]
    · refine fun A hA B hB hAB => Finset.disjoint_filter.2 fun x _ hx hx' => ?_
      exact disjoint_left.1 (P.disjoint_arcs (hT.mem_toFinset.1 hA).1 (hT.mem_toFinset.1 hB).1 hAB)
        hx hx'
  · exact disjoint_left.2 fun p hp hp' => disjoint_left.1
      (P.disjoint_arcs (hT.mem_toFinset.1 hA).1 (hT.mem_toFinset.1 hB).1 hAB) hp.1 hp'.1

omit [Finite ι] hC hK in
/-- The marked points of a hole of a collared picture. -/
theorem mark_hole (i : ι) (p : Fin (ks i)) :
    P.mark (Sum.inr ⟨i, p⟩) = P.coord i (Circle.exp (markAngle (ks i) p)) :=
  (congrArg (P.point (some i)) (hP.angle_eq (some i) p)).trans (P.point_eq_coord i _)

omit [Finite ι] hP hC in
/-- A component contains the segment over a marked point as soon as it meets it. -/
theorem mark_mem_iff (x : ArcEnd ι ks k) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (P.mark x, t) ∈ K ↔ (P.mark x, (0 : ℝ)) ∈ K :=
  ⟨fun h => curtain_subset_of_mem_pieces hK (arcAt_mem x) (p := (P.mark x, t))
      ⟨mark_mem_arcAt x, ht⟩ h ⟨mark_mem_arcAt x, by simp⟩,
    fun h => curtain_subset_of_mem_pieces hK (arcAt_mem x) (p := (P.mark x, 0))
      ⟨mark_mem_arcAt x, by simp⟩ h ⟨mark_mem_arcAt x, ht⟩⟩

/-- The part of a component over the boundary of a hole. -/
theorem eulerCharacteristic_partOn (i : ι) : (∃ N, IsHomologyFinite ↥(P.partOn K i) N) ∧
    eulerCharacteristic ↥(P.partOn K i) =
      {p | (P.mark (Sum.inr ⟨i, p⟩), (0 : ℝ)) ∈ K}.ncard := by
  classical
  let T : Finset (Fin (ks i)) := {p | (P.mark (Sum.inr ⟨i, p⟩), (0 : ℝ)) ∈ K}
  have e : P.partOn K i = ⋃ p ∈ T, {P.mark (Sum.inr ⟨i, p⟩)} ×ˢ Icc (0 : ℝ) 1 := by
    ext ⟨z, t⟩
    simp only [mem_iUnion, exists_prop, T, Finset.mem_filter_univ]
    constructor
    · rintro ⟨hz, hzi⟩
      obtain ⟨ε, hε, h⟩ := exists_coord_smul_mem_iff hP hC i
      obtain ⟨v, rfl⟩ := (P.coordHomeomorph i).surjective z
      have hv : ‖v‖ = 1 := by
        have h1 : dist (P.coord i v) (P.centre i) = P.radius i := hzi
        rwa [P.dist_coord, mul_eq_left₀ (P.radius_pos i).ne'] at h1
      have h1 := h v hv 1 t (by simpa using hε)
      rw [one_smul] at h1
      obtain ⟨⟨p, rfl⟩, ht⟩ := h1.1 (subset_of_mem_pieces hK hz)
      rw [P.coordHomeomorph_apply, ← mark_hole hP] at hz ⊢
      exact ⟨p, (mark_mem_iff hK _ ht).1 hz, rfl, ht⟩
    · rintro ⟨p, hp, rfl, ht⟩
      refine ⟨(mark_mem_iff hK _ ht).2 hp, ?_⟩
      change dist (P.mark _) (P.centre i) = P.radius i
      rw [mark_hole hP, P.dist_coord, Circle.norm_coe, mul_one]
  have hc : ∀ p, ContractibleSpace ↥({P.mark (Sum.inr ⟨i, p⟩)} ×ˢ Icc (0 : ℝ) 1) := fun p =>
    ((convex_singleton _).prod (convex_Icc (0 : ℝ) 1)).contractibleSpace ⟨(_, 0), rfl, by simp⟩
  have h1 := Underlying.eulerCharacteristic_biUnion (s := T)
    (K := fun p => {P.mark (Sum.inr ⟨i, p⟩)} ×ˢ Icc (0 : ℝ) 1)
    (fun p _ => isCompact_singleton.prod isCompact_Icc)
    (fun p _ q _ hpq => disjoint_left.2 fun x hx hx' => hpq ?_)
    fun p _ => ⟨1, isHomologyFinite_of_contractibleSpace⟩
  · rw [e]
    refine ⟨h1.1, ?_⟩
    rw [h1.2, Finset.sum_congr rfl fun p _ =>
      BordismB.eulerCharacteristic_eq_one_of_contractibleSpace _, Finset.sum_const, nsmul_one,
      ← ncard_coe_finset, Finset.coe_filter_univ]
  · simpa using P.mark_injective (hx.1.symm.trans hx'.1)

omit [Finite ι] in
/-- The part of a component in a hole. -/
theorem eulerCharacteristic_partIn (i : ι) : (∃ N, IsHomologyFinite ↥(P.partIn K i) N) ∧
    eulerCharacteristic ↥(P.partIn K i) =
      ∑ᶠ Q ∈ {Q ∈ pieces (C i) | Prod.map (P.coord i) id '' Q ⊆ K}, eulerCharacteristic Q := by
  have hB : (circlePoints (ks i)).Finite := finite_range _
  have := DiscSystem.locallyConnectedSpace_of_isCobordism hB (hC i)
  have hT := (finite_pieces (hC i).isCompact).subset
    (sep_subset (pieces (C i)) fun Q => Prod.map (P.coord i) id '' Q ⊆ K)
  let e := (P.coordHomeomorph i).prodCongr (Homeomorph.refl ℝ)
  have e1 : P.partIn K i = ⋃ Q ∈ hT.toFinset, e '' Q := by
    ext ⟨z, t⟩
    simp only [mem_iUnion, Finite.mem_toFinset, exists_prop]
    constructor
    · rintro ⟨hz, hzi⟩
      obtain ⟨w, rfl⟩ := (P.coordHomeomorph i).surjective z
      have h1 := (coord_mem_actSurface hP hC ((P.coord_mem_closedBall i).1 hzi)).1
        (subset_of_mem_pieces hK hz)
      have h2 := mem_connectedComponentIn h1
      exact ⟨_, ⟨⟨_, h1, rfl⟩, subset_of_mem_pieces_of_mem hK
        (isPreconnected_connectedComponentIn.image _ e.continuous.continuousOn)
        ((image_mono (connectedComponentIn_subset _ _)).trans fun _ h => .inr (mem_iUnion.2 ⟨i, h⟩))
        ⟨_, h2, rfl⟩ hz⟩, _, h2, rfl⟩
    · rintro ⟨Q, hQ, ⟨w, s⟩, hw, hwt⟩
      refine ⟨hQ.2 ⟨_, hw, hwt⟩, ?_⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hwt
      exact (P.coord_mem_closedBall i).2
        (mem_closedBall_zero_iff.1 ((hC i).subset_solidCylinder (subset_of_mem_pieces hQ.1 hw)).1)
  have h1 := Underlying.eulerCharacteristic_biUnion (s := hT.toFinset) (K := fun Q => e '' Q)
    (fun Q hQ => ((hC i).isCompact.of_isClosed_subset (isClosed_of_mem_pieces
      (hC i).isCompact.isClosed (hT.mem_toFinset.1 hQ).1)
      (subset_of_mem_pieces (hT.mem_toFinset.1 hQ).1)).image e.continuous)
    (fun Q hQ Q' hQ' hne => (disjoint_image_iff e.injective).2 (disjoint_left.2 fun x hx hx' => hne
      (Underlying.eq_of_mem_pieces (hT.mem_toFinset.1 hQ).1 (hT.mem_toFinset.1 hQ').1 hx hx')))
    fun Q hQ => (DiscSystem.exists_genus hB (hC i) (hT.mem_toFinset.1 hQ).1 (by
      rintro _ ⟨q, rfl⟩
      exact Circle.norm_coe _)).1.imp fun N hN => hN.of_homeomorph (e.image Q)
  rw [e1, finsum_mem_eq_finite_toFinset_sum _ hT]
  refine ⟨h1.1, ?_⟩
  rw [h1.2]
  exact Finset.sum_congr rfl fun Q _ => (eulerCharacteristic_eq_of_homeomorph (e.image Q)).symm

omit [Finite ι] in
/-- **The Euler characteristic of a component of a placed surface** is the sum of those of the
components of the surfaces in the holes of which it consists, plus half the number of its ends on
the outer circle, minus half the number of its ends on the holes. -/
theorem two_mul_eulerCharacteristic_of_mem_pieces [Fintype ι] : (∃ N, IsHomologyFinite K N) ∧
    2 * eulerCharacteristic K = {q | (P.mark (Sum.inl q), (0 : ℝ)) ∈ K}.ncard + ∑ i,
      (2 * (∑ᶠ Q ∈ {Q ∈ pieces (C i) | Prod.map (P.coord i) id '' Q ⊆ K}, eulerCharacteristic Q) -
        {p | (P.mark (Sum.inr ⟨i, p⟩), (0 : ℝ)) ∈ K}.ncard) := by
  have h1 := two_mul_eulerCharacteristic_partOff hP hC hK
  have h2 := eulerCharacteristic_partIn hP hC hK
  have h3 := eulerCharacteristic_partOn hP hC hK
  have h := HoledDisc.exists_isHomologyFinite_cut (isRadialAt_of_mem_pieces hP hC hK) h1.1
    (fun i => (h2 i).1) fun i => (h3 i).1
  refine ⟨h.1, ?_⟩
  classical
  have hn : ∀ {α : Type} [Fintype α] (p : α → Prop),
      ({x | p x}.ncard : ℤ) = ∑ x, if p x then 1 else 0 := fun p => by
    rw [← Finset.coe_filter_univ, ncard_coe_finset, Finset.card_filter]
    push_cast
    rfl
  have h4 : ({x | (P.mark x, (0 : ℝ)) ∈ K}.ncard : ℤ) =
      {q | (P.mark (Sum.inl q), (0 : ℝ)) ∈ K}.ncard +
        ∑ i, ({p | (P.mark (Sum.inr ⟨i, p⟩), (0 : ℝ)) ∈ K}.ncard : ℤ) := by
    simp only [hn, Fintype.sum_sum_type, Fintype.sum_sigma]
  rw [h.2, mul_add, h1.2, Finset.mul_sum, h4, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(h2 i).2, (h3 i).2]
  ring

end BarNatan.ArcPicture

end
