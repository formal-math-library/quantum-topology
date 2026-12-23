/-
Where the coupons and ribbons of a drawn network lie with respect to a disc.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Drawn
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Region
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Splice.Join

/-!
# Drawn networks and their discs

The coupons of a drawn network avoid the rims of its discs and the collar over them, its ribbons
meet the outer half of the collar only along the lines of the boundary fields, and no ribbon ends
on a rim.

## Main results

* `DefectTQFT.FRS.IsDrawnAlong.exists_depth`: a depth beyond the coupons at a disc.
* `DefectTQFT.FRS.IsDrawnAlong.strand_leg`: ribbons in the collar are those of boundary fields.

## Main definitions

* `DefectTQFT.FRS.Network.agreedPoints N N'`: where the ribbons of `N` run along those of `N'`.
-/

open CategoryTheory MonoidalCategory Set Filter Metric
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT

/-- The frontier of an open disc lies in its circle. -/
theorem Net.Disc.frontier_openPart_subset {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 2) X] (D : Net.Disc X) : frontier D.openPart ⊆ D.rim := by
  intro x hx
  rw [D.isOpen_openPart.frontier_eq] at hx
  have := D.openPart_union_rim ▸ D.closure_openPart_subset hx.1
  exact this.resolve_left hx.2

namespace FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

/-- An end of a ribbon which is not free lies on a coupon. -/
theorem Network.exists_plaque_eq_of_not_isFree (N : Network X)
    {b : Fin N.graph.ribbons × Bool} (hb : ¬ N.graph.IsFree b) :
    ∃ c, ∃ q ∈ RibbonGraphB.unitSquare,
      N.strand b.1 (RibbonGraphB.level b.2) = (N.plaque c q, 0) := by
  simp only [RibbonGraphB.IsFree, N.annular_eq, true_and, not_forall, not_not] at hb
  obtain ⟨c, top, hb⟩ := hb
  obtain ⟨xs, -, hxs, hf⟩ := N.legs_attached c top
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
  refine ⟨c, ((xs[i]'(hf.length_eq ▸ hi)), RibbonGraphB.level top),
    ⟨Ioo_subset_Icc_self (hxs _ (List.getElem_mem _)), ?_⟩, (hf.get hi (hf.length_eq ▸ hi)).1⟩
  cases top <;> simp [RibbonGraphB.level]

/-- The points over which every ribbon point of `N` is one of `N'`, with the same direction,
framing and colour. -/
def Network.agreedPoints (N N' : Network X) : Set X.carrier :=
  {y | ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).1 = y → ∃ ρ, ∃ t ∈ Icc (0 : ℝ) 1,
    SameAt (N.strand r) (N.framing r) s (N'.strand ρ) (N'.framing ρ) t ∧
      N'.colouring.ribbon ρ = N.colouring.ribbon r}

variable {D : Double X} {P : Model D}

/-- The union of the open zones of a model. -/
abbrev Model.zones (P : Model D) : Set X.carrier :=
  ⋃ b, (P.zone b).openPart

namespace Model

/-- Boundary points lie in no zone. -/
theorem notMem_zone_of_boundary {x : X.carrier} (hx : x ∈ (𝓡∂ 2).boundary X.carrier)
    (b : X.Bulk) : x ∉ (P.zone b).carrier := fun h => by
  have := P.zone_interior b h
  rw [← ModelWithCorners.compl_interior] at hx
  exact hx this

/-- The points of the zones are deeper than the line of the module ribbons. -/
theorem one_lt_depth_of_mem_zone {x : X.carrier} {b : X.Bulk} (hx : x ∈ (P.zone b).carrier) :
    1 < P.depth x := by
  have := P.one_lt_depth_push (P.zone_interior b hx)
  rwa [P.push_zone b x hx] at this

/-- A pushed point lies in the zones exactly when the point does. -/
theorem push_mem_zones_iff {x : X.carrier} : P.push x ∈ P.zones ↔ x ∈ P.zones := by
  simp only [mem_iUnion]
  constructor
  · rintro ⟨b, hb⟩
    have := P.push_zone b _ ((P.zone b).openPart_subset_carrier hb)
    exact ⟨b, P.injective_push this ▸ hb⟩
  · rintro ⟨b, hb⟩
    exact ⟨b, (P.push_zone b x ((P.zone b).openPart_subset_carrier hb)).symm ▸ hb⟩

/-- Outside the zones the points deeper than `1/2` lie over the rest of the surface. -/
theorem mem_reach_compl_zones {x : X.carrier} (h : 1 / 2 ≤ P.depth x) (hz : x ∉ P.zones) :
    x ∈ P.reach P.zonesᶜ := by
  rcases lt_or_ge (P.depth x) 1 with h1 | h1
  · refine Or.inr ⟨h, h1, fun hp => ?_⟩
    obtain ⟨b, hb⟩ := mem_iUnion.1 hp
    exact P.notMem_zone_of_boundary (P.proj_mem_boundary h1.le) b
      ((P.zone b).openPart_subset_carrier hb)
  · obtain ⟨y, rfl⟩ : x ∈ range P.push := by rw [P.range_push]; exact h1
    exact Or.inl ⟨y, fun hy => hz (P.push_mem_zones_iff.2 hy), rfl⟩

/-- Points in the reach of a set are at least of depth `1/2`. -/
theorem le_depth_of_mem_reach {S : Set X.carrier} {x : X.carrier} (h : x ∈ P.reach S) :
    1 / 2 ≤ P.depth x := by
  rcases h with ⟨y, -, rfl⟩ | h
  · linarith [P.one_le_depth_push y]
  · exact h.1

/-- In the collar, being in the reach of a set is lying over it. -/
theorem proj_mem_of_mem_reach {S : Set X.carrier} {x : X.carrier} (h : x ∈ P.reach S)
    (hx : P.depth x ≤ 1) : P.proj x ∈ S := by
  rcases h with ⟨y, hy, rfl⟩ | h
  · have hb := P.depth_push_eq_one_iff.1 (le_antisymm hx (P.one_le_depth_push y))
    rwa [(P.push_boundary y hb).2]
  · exact h.2.2

/-- Disjoint sets have disjoint reaches. -/
theorem disjoint_reach {S T : Set X.carrier} (h : Disjoint S T) :
    Disjoint (P.reach S) (P.reach T) := by
  rw [disjoint_left]
  rintro x (⟨y, hy, rfl⟩ | hx) hT
  · exact disjoint_left.1 h hy (P.push_mem_reach_iff.1 hT)
  · exact disjoint_left.1 h hx.2.2 (P.proj_mem_of_mem_reach hT hx.2.1.le)

/-- The closure of an open region over a disc lies in the reach of the closed disc. -/
theorem closure_openReach_openPart_subset {c : ℝ} (hc : 1 / 2 ≤ c)
    (W : Net.Disc X.carrier) :
    closure (P.openReach c W.openPart) ⊆ P.reach W.carrier := by
  intro x hx
  rcases P.closure_openReach_subset c _ hx with h | ⟨h1, h2, h3⟩
  · exact Or.inl (image_mono W.closure_openPart_subset h)
  · rcases eq_or_lt_of_le h2 with h | h
    · exact Or.inl ⟨_, W.closure_openPart_subset h3, (P.eq_push_proj h).symm⟩
    · exact Or.inr ⟨hc.trans h1, h, W.closure_openPart_subset h3⟩

end Model

namespace IsDrawnAlong

variable {G V E : Set X.carrier} {disc : X.carrier → Net.Disc X.carrier} {K : Network X}
  (hK : IsDrawnAlong P G V E disc K)
include hK

theorem bulkPt_mem_union (b : X.Bulk) : X.bulkPt b ∈ V ∪ E :=
  Or.inl (hK.division.marks (Or.inl (mem_range_self b)))

theorem bdryPt_mem_union (b : X.Bdry) : X.bdryPt b ∈ V ∪ E :=
  Or.inl (hK.division.marks (Or.inr (mem_range_self b)))

/-- The boundary insertions in a disc are its centre. -/
theorem bdryPt_eq {q : X.carrier} (hq : q ∈ V ∪ E) {b : X.Bdry}
    (hb : X.bdryPt b ∈ (disc q).carrier) : X.bdryPt b = q :=
  hK.marks_centre q hq ⟨Or.inr (mem_range_self b), hb⟩

theorem mem_openPart {q : X.carrier} (hq : q ∈ V ∪ E) : q ∈ (disc q).openPart := by
  have := (disc q).centrePt_mem_openPart
  rwa [hK.centre q hq] at this

theorem notMem_zones {q : X.carrier} (hq : q ∈ V ∪ E) {x : X.carrier} (hx : x ∈ (disc q).rim) :
    x ∉ P.zones := by
  intro h
  obtain ⟨b, hb⟩ := mem_iUnion.1 h
  have hb' := hK.zone_subset b ((P.zone b).openPart_subset_carrier hb)
  rcases eq_or_ne (X.bulkPt b) q with e | e
  · rw [e] at hb'
    exact (mem_ball.1 hb'.2).ne (mem_sphere.1 hx.2)
  · exact disjoint_left.1 (hK.apart _ (hK.bulkPt_mem_union b) _ hq e)
      ((disc _).openPart_subset_carrier hb') ((disc q).rim_subset_carrier hx)

/-- A zone is in the region of its disc or away from the disc. -/
theorem zone_cases {q : X.carrier} (hq : q ∈ V ∪ E) (b : X.Bulk) :
    (P.zone b).openPart ⊆ P.push '' (disc q).openPart ∨
      Disjoint (P.zone b).openPart (P.reach (disc q).carrier) := by
  rcases eq_or_ne (X.bulkPt b) q with e | e
  · exact Or.inl fun x hx =>
      ⟨x, e ▸ hK.zone_subset b ((P.zone b).openPart_subset_carrier hx),
        P.push_zone b x ((P.zone b).openPart_subset_carrier hx)⟩
  · refine Or.inr (disjoint_left.2 fun x hx hx' => ?_)
    have hxc := (P.zone b).openPart_subset_carrier hx
    rw [← P.push_zone b x hxc] at hx'
    exact disjoint_left.1 (hK.apart _ (hK.bulkPt_mem_union b) _ hq e)
      ((disc _).openPart_subset_carrier (hK.zone_subset b hxc)) (P.push_mem_reach_iff.1 hx')

/-- The coupons outside the zones are deeper than `1/2`. -/
theorem half_lt_depth_coupon {c : Fin K.graph.coupons}
    (hc : ¬ K.plaque c '' RibbonGraphB.unitSquare ⊆ P.zones) {p : ℝ × ℝ}
    (hp : p ∈ RibbonGraphB.unitSquare) : 1 / 2 < P.depth (K.plaque c p) := by
  obtain ⟨q, -, hq⟩ := hK.coupon_in_disc c hc
  obtain ⟨_, ⟨p', hp', rfl⟩, hz⟩ := not_subset.1 hc
  have hr := P.mem_reach_compl_zones (P.le_depth_of_mem_reach (hq (mem_image_of_mem _ hp'))) hz
  rcases hK.planar.coupon c p' hp' hr with ⟨-, h⟩ | ⟨-, -, -, -, -, h⟩
  · linarith [h p hp]
  · exact h p hp

/-- A coupon lies over the open disc, deeper than `1/2`, or away from the closed disc. -/
theorem coupon_cases {q : X.carrier} (hq : q ∈ V ∪ E) (c : Fin K.graph.coupons) :
    (∀ p ∈ RibbonGraphB.unitSquare, K.plaque c p ∈ P.reach (disc q).openPart ∧
        1 / 2 < P.depth (K.plaque c p)) ∨
      Disjoint (K.plaque c '' RibbonGraphB.unitSquare) (P.reach (disc q).carrier) := by
  by_cases hc : K.plaque c '' RibbonGraphB.unitSquare ⊆ P.zones
  · have hconn : IsPreconnected (K.plaque c '' RibbonGraphB.unitSquare) :=
      ((isPreconnected_Icc.prod isPreconnected_Icc).image _
        (K.plaque_contMDiffOn c).continuousOn)
    by_cases hd : Disjoint (K.plaque c '' RibbonGraphB.unitSquare) (P.reach (disc q).carrier)
    · exact Or.inr hd
    obtain ⟨x, hx, hxq⟩ := not_disjoint_iff.1 hd
    obtain ⟨b, hb⟩ := mem_iUnion.1 (hc hx)
    have hsub : K.plaque c '' RibbonGraphB.unitSquare ⊆ (P.zone b).openPart := by
      refine hconn.subset_left_of_subset_union (v := ⋃ b' ∈ ({b}ᶜ : Set X.Bulk),
        (P.zone b').openPart) (P.zone b).isOpen_openPart
        (isOpen_biUnion fun b' _ => (P.zone b').isOpen_openPart) ?_ (hc.trans ?_) ⟨x, hx, hb⟩
      · refine disjoint_iUnion₂_right.2 fun b' hb' => ?_
        exact (P.zone_disjoint b b' (Ne.symm hb')).mono (P.zone b).openPart_subset_carrier
          (P.zone b').openPart_subset_carrier
      · refine iUnion_subset fun b' => ?_
        rcases eq_or_ne b' b with rfl | h
        exacts [subset_union_left, subset_union_of_subset_right
          (subset_biUnion_of_mem (u := fun i => (P.zone i).openPart) h) _]
    rcases hK.zone_cases hq b with h | h
    · exact Or.inl fun p hp => ⟨Or.inl (h (hsub (mem_image_of_mem _ hp))), by
        linarith [P.one_lt_depth_of_mem_zone
          ((P.zone b).openPart_subset_carrier (hsub (mem_image_of_mem _ hp)))]⟩
    · exact absurd hxq (disjoint_left.1 h hb)
  · obtain ⟨q', hq', hs⟩ := hK.coupon_in_disc c hc
    rcases eq_or_ne q' q with rfl | e
    · exact Or.inl fun p hp => ⟨hs (mem_image_of_mem _ hp), hK.half_lt_depth_coupon hc hp⟩
    · exact Or.inr ((P.disjoint_reach (hK.apart q' hq' q hq e)).mono_left
        (hs.trans (P.reach_mono (disc q').openPart_subset_carrier)))

/-- **A depth beyond the coupons.** Below some depth the coupons over the open disc do not reach
into the collar. -/
theorem exists_depth {q : X.carrier} (hq : q ∈ V ∪ E) :
    ∃ c₁ ∈ Ioc (1 / 2 : ℝ) 1, ∀ c, 1 / 2 ≤ c → c < c₁ → ∀ i,
      K.plaque i '' RibbonGraphB.unitSquare ⊆ P.openReach c (disc q).openPart ∨
        Disjoint (K.plaque i '' RibbonGraphB.unitSquare) (P.reach (disc q).carrier) := by
  have hsq : IsCompact (RibbonGraphB.unitSquare) := isCompact_Icc.prod isCompact_Icc
  have hne : (RibbonGraphB.unitSquare).Nonempty := ⟨(0, 0), by simp [RibbonGraphB.unitSquare]⟩
  have hex : ∀ i, ∃ m ∈ Ioc (1 / 2 : ℝ) 1, ∀ c, 1 / 2 ≤ c → c < m →
      K.plaque i '' RibbonGraphB.unitSquare ⊆ P.openReach c (disc q).openPart ∨
        Disjoint (K.plaque i '' RibbonGraphB.unitSquare) (P.reach (disc q).carrier) := by
    intro i
    rcases hK.coupon_cases hq i with h | h
    · obtain ⟨p₀, hp₀, hmin⟩ := hsq.exists_isMinOn hne
        (P.continuous_depth.comp_continuousOn (K.plaque_contMDiffOn i).continuousOn)
      refine ⟨min (P.depth (K.plaque i p₀)) 1,
        ⟨lt_min (h p₀ hp₀).2 (by norm_num), min_le_right _ _⟩, fun c _ hc => Or.inl ?_⟩
      rintro _ ⟨p, hp, rfl⟩
      rcases (h p hp).1 with h' | ⟨-, h1, h2⟩
      · exact Or.inl h'
      · exact Or.inr ⟨(hc.trans_le (min_le_left _ _)).trans_le (hmin hp), h1, h2⟩
    · exact ⟨1, by norm_num, fun _ _ _ => Or.inr h⟩
  choose m hm hmc using hex
  obtain ⟨c₁, hc₁, hle⟩ : ∃ c₁ ∈ Ioc (1 / 2 : ℝ) 1, ∀ i, c₁ ≤ m i := by
    rcases isEmpty_or_nonempty (Fin K.graph.coupons) with h | h
    · exact ⟨1, by norm_num, isEmptyElim⟩
    · obtain ⟨i₀, hi₀⟩ := Finite.exists_min m
      exact ⟨m i₀, hm i₀, hi₀⟩
  exact ⟨c₁, hc₁, fun c h1 h2 i => hmc i c h1 (h2.trans_le (hle i))⟩

/-- **The collar holds only the ribbons of boundary fields**, over their insertions. -/
theorem strand_leg {r : Fin K.graph.ribbons} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : 1 / 2 ≤ P.depth (K.strand r s).1) (h' : P.depth (K.strand r s).1 < 1) :
    ∃ b, K.IsBoundaryLeg b r ∧ P.proj (K.strand r s).1 = X.bdryPt b := by
  refine hK.planar.outer r s hs (P.mem_reach_compl_zones h fun hz => ?_) h'
  obtain ⟨b, hb⟩ := mem_iUnion.1 hz
  linarith [P.one_lt_depth_of_mem_zone ((P.zone b).openPart_subset_carrier hb)]

/-- An end of a ribbon lies over the open disc deeper than `c`, away from the closed disc, or in
the outer half of the collar. -/
theorem end_cases {q : X.carrier} (hq : q ∈ V ∪ E) {c : ℝ}
    (hcoupon : ∀ i, K.plaque i '' RibbonGraphB.unitSquare ⊆ P.openReach c (disc q).openPart ∨
      Disjoint (K.plaque i '' RibbonGraphB.unitSquare) (P.reach (disc q).carrier))
    (b : Fin K.graph.ribbons × Bool) :
    (K.strand b.1 (RibbonGraphB.level b.2)).1 ∈ P.openReach c (disc q).openPart ∨
      (K.strand b.1 (RibbonGraphB.level b.2)).1 ∉ P.reach (disc q).carrier := by
  by_cases hb : K.graph.IsFree b
  · rcases hK.free_end b hb with h | h
    · exact Or.inr fun hr => absurd (P.le_depth_of_mem_reach hr) (not_le.2 h)
    · obtain ⟨b', hb'⟩ := mem_iUnion.1 h
      rcases hK.zone_cases hq b' with hz | hz
      · exact Or.inl (Or.inl (hz hb'))
      · exact Or.inr (disjoint_left.1 hz hb')
  · obtain ⟨i, p, hp, e⟩ := K.exists_plaque_eq_of_not_isFree hb
    rw [e]
    rcases hcoupon i with h | h
    · exact Or.inl (h (mem_image_of_mem _ hp))
    · exact Or.inr (disjoint_left.1 h (mem_image_of_mem _ hp))

end IsDrawnAlong

end FRS

end DefectTQFT

end
