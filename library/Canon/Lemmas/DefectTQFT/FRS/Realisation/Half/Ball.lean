/-
A larger half disc around a half disc in which a network is nice.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Half.HalfPart

/-!
# Larger half balls

A network which is nice in a half disc is planar over a larger half ball of coordinates, where it
has no other coupons, ends or insertions than over the half disc itself.

## Main definitions

* `DefectTQFT.FRS.halfBall W R`: the points with coordinates in the closed ball of radius `R`.
* `DefectTQFT.FRS.IsHalfBall P W R N`: the larger half ball is good for the network.

## Main results

* `DefectTQFT.FRS.exists_halfBall`: good half balls for two networks.
-/

open CategoryTheory MonoidalCategory Set Metric
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

open Net (Plane Disc upper)

/-- The points with coordinates in the closed ball of radius `R` about the centre. -/
def halfBall {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
    (W : Disc X) (R : ℝ) : Set X :=
  W.coord.symm '' (closedBall W.centre R ∩ upper)

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}

/-- Over the half ball of radius `R` the network is planar and covers the line, and it has no
coupons, ends or insertions there besides those over the half disc. -/
structure IsHalfBall (P : Model D) (W : Disc X.carrier) (R : ℝ) (N : Network X) : Prop where
  radius_lt : W.radius < R
  target : closedBall W.centre R ∩ upper ⊆ W.coord.target
  planar : N.IsPlanarNearBoundary P (halfBall W R)
  line : ∀ x, P.depth x = 1 → P.proj x ∈ halfBall W R → x ∈ N.trace
  coupon : ∀ c, N.plaque c '' RibbonGraphB.unitSquare ⊆ P.reach W.openPart ∨
    Disjoint (N.plaque c '' RibbonGraphB.unitSquare) (P.reach (halfBall W R))
  ends : ∀ b, (N.strand b.1 (RibbonGraphB.level b.2)).1 ∈ P.reach (halfBall W R) →
    ∃ c top, b ∈ N.graph.legs c top
  marks : markSet X ∩ halfBall W R ⊆ {W.centrePt}

namespace IsHalfBall

variable {P : Model D} {W : Disc X.carrier} {R : ℝ} {N : Network X}

theorem pos (h : IsHalfBall P W R N) : 0 < R :=
  W.radius_pos.trans h.radius_lt

/-- The half disc lies in the half ball. -/
theorem carrier_subset (h : IsHalfBall P W R N) : W.carrier ⊆ halfBall W R := by
  rw [W.carrier_eq_image]
  exact image_mono (inter_subset_inter_left _ (closedBall_subset_closedBall h.radius_lt.le))

end IsHalfBall

variable {P : Model D}

/-- The places over which the reach meets a compact set form a closed set. -/
theorem isClosed_reachShadow {A' : Set X.carrier} (hA : IsCompact A') :
    IsClosed (P.push ⁻¹' A' ∪
      P.proj '' (A' ∩ {x | 1 / 2 ≤ P.depth x ∧ P.depth x ≤ 1})) := by
  refine (hA.isClosed.preimage P.continuous_push).union (IsCompact.isClosed ?_)
  refine (hA.inter_right ?_).image_of_continuousOn fun x hx =>
    (P.continuousAt_proj hx.2.2).continuousWithinAt
  exact (isClosed_le continuous_const P.continuous_depth).inter
    (isClosed_le P.continuous_depth continuous_const)

/-- Over places away from the shadow of a set the reach avoids the set. -/
theorem disjoint_reach_of_shadow {A' S : Set X.carrier}
    (h : Disjoint S (P.push ⁻¹' A' ∪
      P.proj '' (A' ∩ {x | 1 / 2 ≤ P.depth x ∧ P.depth x ≤ 1}))) :
    Disjoint A' (P.reach S) := by
  rw [disjoint_left]
  rintro x hx (⟨y, hy, rfl⟩ | ⟨h1, h2, h3⟩)
  · exact h.notMem_of_mem_left hy (Or.inl hx)
  · exact h.notMem_of_mem_left h3 (Or.inr ⟨x, ⟨hx, h1, h2.le⟩, rfl⟩)

/-- A set apart from the reach of `S` has its shadow apart from `S`. -/
theorem disjoint_shadow_of_reach {A' S : Set X.carrier} (h : Disjoint A' (P.reach S)) :
    Disjoint S (P.push ⁻¹' A' ∪
      P.proj '' (A' ∩ {x | 1 / 2 ≤ P.depth x ∧ P.depth x ≤ 1})) := by
  rw [disjoint_left]
  rintro y hy (hy' | ⟨x, ⟨hx, h1, h2⟩, rfl⟩)
  · exact h.notMem_of_mem_left hy' (P.push_mem_reach_iff.2 hy)
  · refine h.notMem_of_mem_left hx ?_
    rcases h2.lt_or_eq with h2 | h2
    · exact Or.inr ⟨h1, h2, hy⟩
    · exact Or.inl ⟨_, hy, (P.eq_push_proj h2).symm⟩

/-- **Half balls good for two networks exist.** -/
theorem exists_halfBall {W : Disc X.carrier} (hM : markSet X ∩ W.carrier ⊆ {W.centrePt})
    {N N' : Network X} (h : IsHalfDiscPart P N W) (h' : IsHalfDiscPart P N' W) :
    ∃ R, IsHalfBall P W R N ∧ IsHalfBall P W R N' := by
  classical
  -- what has to be avoided
  let sh : Set X.carrier → Set X.carrier := fun A' =>
    P.push ⁻¹' A' ∪ P.proj '' (A' ∩ {x | 1 / 2 ≤ P.depth x ∧ P.depth x ≤ 1})
  let bad : Network X → Set X.carrier := fun M =>
    (⋃ c ∈ {c | Disjoint (M.plaque c '' RibbonGraphB.unitSquare) (P.reach W.carrier)},
      sh (M.plaque c '' RibbonGraphB.unitSquare)) ∪
    sh ({x | x ∉ P.reach W.carrier} ∩ range fun b : Fin M.graph.ribbons × Bool =>
      (M.strand b.1 (RibbonGraphB.level b.2)).1)
  have hbad : ∀ M, IsClosed (bad M) := fun M =>
    ((toFinite _).isClosed_biUnion fun c _ =>
      isClosed_reachShadow (M.isCompact_image_plaque c)).union
      (isClosed_reachShadow ((finite_range _).subset inter_subset_right).isCompact)
  have hbadW : ∀ M, Disjoint W.carrier (bad M) := fun M => by
    refine disjoint_union_right.2 ⟨?_, disjoint_shadow_of_reach (disjoint_left.2 fun x hx => hx.1)⟩
    rw [disjoint_iUnion₂_right]
    exact fun c hc => disjoint_shadow_of_reach hc
  obtain ⟨U, hUo, hWU, hU, hUl⟩ := h.planar
  obtain ⟨U', hU'o, hWU', hU', hUl'⟩ := h'.planar
  have hfin : (markSet X \ {W.centrePt}).Finite :=
    ((finite_range _).union (finite_range _)).sdiff
  set O := U ∩ U' ∩ (bad N ∪ bad N' ∪ (markSet X \ {W.centrePt}))ᶜ with hO
  have hOo : IsOpen O := (hUo.inter hU'o).inter
    (((hbad N).union (hbad N')).union hfin.isClosed).isOpen_compl
  have hWO : W.carrier ⊆ O := fun x hx => ⟨⟨hWU hx, hWU' hx⟩, fun hb => hb.elim
    (fun hb => hb.elim ((hbadW N).notMem_of_mem_left hx) ((hbadW N').notMem_of_mem_left hx))
    fun hm => hm.2 (hM ⟨hm.1, hx⟩)⟩
  -- in coordinates
  obtain ⟨T₂, hT₂o, hT₂⟩ := _root_.continuousOn_iff'.1
    (W.chart.continuousOn_extend_symm (I := 𝓡∂ 2)) O hOo
  set T : Set Plane := (𝓡∂ 2).symm ⁻¹' W.chart.target ∩ T₂ with hT
  have hTo : IsOpen T := (W.chart.open_target.preimage (𝓡∂ 2).continuous_symm).inter hT₂o
  have hTt : T ∩ upper ⊆ W.coord.target ∩ W.coord.symm ⁻¹' O := fun z hz => by
    have hzt : z ∈ W.coord.target := by
      show z ∈ (W.chart.extend (𝓡∂ 2)).target
      rw [W.chart.extend_target]
      exact ⟨hz.1.1, Net.range_model ▸ hz.2⟩
    exact ⟨hzt, ((Set.ext_iff.1 hT₂ z).2 ⟨hz.1.2, hzt⟩).1⟩
  have hball : closedBall W.centre W.radius ∩ upper ⊆ T := fun z hz => by
    have hzt := W.subset_target hz
    refine ⟨?_, ((Set.ext_iff.1 hT₂ z).1 ⟨?_, hzt⟩).1⟩
    · rw [W.chart.extend_target] at hzt
      exact hzt.1
    · rw [mem_preimage]
      refine hWO ?_
      rw [W.carrier_eq_image]
      exact mem_image_of_mem _ hz
  obtain ⟨δ, hδ, hsub⟩ : ∃ δ > 0, closedBall W.centre (δ + W.radius) ∩ upper ⊆ T := by
    obtain ⟨δ, hδ, hsub⟩ := ((isCompact_closedBall _ _).inter_right
      Net.isClosed_upper).exists_cthickening_subset_open hTo hball
    refine ⟨δ, hδ, fun z hz => hsub ?_⟩
    -- move radially into the disc
    rcases le_or_gt (dist z W.centre) W.radius with hle | hlt
    · exact self_subset_cthickening _ ⟨mem_closedBall.2 hle, hz.2⟩
    set t := W.radius / dist z W.centre with ht
    have hd : 0 < dist z W.centre := W.radius_pos.trans hlt
    have ht1 : t ∈ Icc (0 : ℝ) 1 :=
      ⟨by have := W.radius_pos; positivity, (div_le_one hd).2 hlt.le⟩
    refine mem_cthickening_of_dist_le z (W.centre + t • (z - W.centre)) δ _ ⟨?_, ?_⟩ ?_
    · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        ← dist_eq_norm, abs_of_nonneg ht1.1, ht, div_mul_cancel₀ _ hd.ne']
    · show 0 ≤ (W.centre + t • (z - W.centre)) 0
      have h0 : 0 ≤ W.centre 0 := W.centre_mem
      have h1 : 0 ≤ z 0 := hz.2
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      nlinarith [ht1.1, ht1.2]
    · rw [dist_eq_norm, show z - (W.centre + t • (z - W.centre)) = (1 - t) • (z - W.centre) by
        module, norm_smul, Real.norm_eq_abs, ← dist_eq_norm, abs_of_nonneg (by linarith [ht1.2]),
        sub_mul, one_mul, ht, div_mul_cancel₀ _ hd.ne']
      linarith [mem_closedBall.1 hz.1]
  set R := δ + W.radius with hR
  have hK : ∀ z ∈ closedBall W.centre R ∩ upper, z ∈ W.coord.target ∧ W.coord.symm z ∈ O :=
    fun z hz => hTt ⟨hsub hz, hz.2⟩
  have hKO : halfBall W R ⊆ O := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hK z hz).2
  have hmain : ∀ (M : Network X) (UM : Set X.carrier), IsHalfDiscPart P M W →
      bad M ⊆ bad N ∪ bad N' → halfBall W R ⊆ UM → M.IsPlanarNearBoundary P UM →
      (∀ x, P.depth x = 1 → P.proj x ∈ UM → x ∈ M.trace) → IsHalfBall P W R M := by
    intro M UM hd hbM hKU hUM hline
    have hdis : Disjoint (halfBall W R) (bad M) := disjoint_left.2 fun x hx hxb =>
      (hKO hx).2 (Or.inl (hbM hxb))
    refine ⟨by linarith, fun z hz => (hK z hz).1, ?_, fun x hx hx' => hline x hx (hKU hx'),
      fun c => ?_, fun b hb => ?_, fun x hx => by_contra fun hne => (hKO hx.2).2
        (Or.inr ⟨hx.1, hne⟩)⟩
    · exact
        { coupon := fun c q hq h0 => hUM.coupon c q hq (P.reach_mono hKU h0)
          slice := fun r s hs h0 => hUM.slice r s hs (P.reach_mono hKU h0)
          framing := fun r s hs h0 => hUM.framing r s hs (P.reach_mono hKU h0)
          inner := fun r s hs h0 => hUM.inner r s hs (P.reach_mono hKU h0)
          line := fun r s hs h0 => hUM.line r s hs (P.reach_mono hKU h0)
          outer := fun r s hs h0 => hUM.outer r s hs (P.reach_mono hKU h0) }
    · refine (hd.coupon c).imp_right fun hc => disjoint_reach_of_shadow ?_
      exact hdis.mono_right ((subset_biUnion_of_mem (u := fun c =>
        sh (M.plaque c '' RibbonGraphB.unitSquare)) hc).trans subset_union_left)
    · by_contra hcon
      have hout : (M.strand b.1 (RibbonGraphB.level b.2)).1 ∉ P.reach W.carrier := fun hin =>
        hcon (hd.ends b hin)
      exact (disjoint_reach_of_shadow (hdis.mono_right subset_union_right)).notMem_of_mem_left
        ⟨hout, b, rfl⟩ hb
  exact ⟨R, hmain N U h subset_union_left (fun x hx => (hKO hx).1.1) hU hUl,
    hmain N' U' h' subset_union_right (fun x hx => (hKO hx).1.2) hU' hUl'⟩

end DefectTQFT.FRS

end
