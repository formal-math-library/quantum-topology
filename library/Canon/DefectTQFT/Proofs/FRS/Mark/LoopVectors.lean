/-
A loop around a fragment keeps the vectors.
-/
import Canon.DefectTQFT.Proofs.FRS.Filling.Carry
import Canon.DefectTQFT.Proofs.FRS.Mark.LoopNetwork
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Fragment.LoopChart
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Fragment.LoopMoved
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Fragment.SettledDiscs

/-!
# The vectors of a network with a loop around a fragment

Moved back by the shear, the network with the spliced loop shows in one chart the sketch with a
loop where the network without it shows the sketch without one, and the two sketches have one
value.

## Main results

* `DefectTQFT.FRS.exists_isCarried_ringChange`: carrying through a change in a planar ring.
* `DefectTQFT.FRS.haveEqualVectors_loopNetwork`: the loop keeps the vectors.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj Set Filter Real Metric Clasper DGGPR
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

section

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}

/-- **Carrying survives a change in a planar ring**: a network in the region which is planar in an
open set without insertions or boundary points and agrees off a closed part of it with a carried
network is carried. -/
theorem exists_isCarried_ringChange {N N' : Network X} {S K : Set X.carrier} (hS : IsOpen S)
    (hK : IsClosed K) (hKS : K ⊆ S) (hpos : ∀ x ∈ S, 0 < D.height x)
    (hbulk : ∀ b, X.bulkPt b ∉ K) (hbdry : ∀ b, X.bdryPt b ∉ K) (hN' : N'.IsInRegion D)
    (hp : N'.IsPlanarIn S) (hagree : Network.AgreeOn D.height N' N Kᶜ)
    (hM : ∃ M, IsCarried D N M) : ∃ M', IsCarried D N' M' := by
  obtain ⟨M, hM⟩ := hM
  refine exists_isCarried_of_agreeOn hM hK hagree (fun r s hs => hN'.le hs)
    (fun r s hs hne => hN'.lt hs hne) (fun e he => ⟨fun h => ?_, hN'.free_end e he⟩)
    (fun m hm h => ?_) fun r s hs h => ?_
  · have h0 := hp.slice e.1 _ (by cases e.2 <;> simp [RibbonGraphB.level]) (hKS h)
    have h1 := hN'.free_end e he
    rw [h0, zero_pow two_ne_zero] at h1
    exact (hpos _ (hKS h)).ne h1
  · rcases D.marks_over m hm with ⟨b, hb⟩ | ⟨b, hb⟩
    · exact hbulk b (hb ▸ h)
    · exact hbdry b (hb ▸ h)
  · obtain ⟨U, hU, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
      (((N'.strand_contMDiffOn r).continuousOn s hs).fst.eventually_mem (hS.mem_nhds (hKS h)))
    exact HasSmoothFramingAt.of_vertical hU fun t ht => hp.framing r t ht.2 (hsub ht)

end

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} (Z : RTTheory k θ d)
  {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {F : ∀ b, BulkFrame X b} {m κ : X.Bulk → ℝ}

/-- **A loop around a fragment keeps the vectors.** -/
theorem haveEqualVectors_loopNetwork (hθ : TensorCat.IsModular k θ)
    (hd : d ^ 2 = TensorCat.premodularDim k θ) (hμΔ : Δ[A] ≫ μ[A] = 𝟙 A)
    (h₀ : IsColumnData D F m κ) (b : X.Bulk) {N K : Network X} (hN : N.IsInRegion D)
    (hK : K.IsInRegion D) {φ : SupportedIsotopy 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)} (hφ : IsLoopShear φ)
    (hin : Network.AgreeOn D.height N (fragmentModel isBend_slitBend h₀)
      ((F b).insertionDisc.shrink (29 / 10) (F b).insertionRadius_bound.1
        (F b).insertionRadius_bound.2.le).openPart)
    (hline : {z ∈ N.strandFigure D.height |
        z.1.1 ∈ (F b).insertionDisc.openRing (287 / 100) (47 / 10)} =
      ⋃ y ∈ {y : ℝ | 0 < y ∧ discSq (2, y) ∈ Ioo ((287 / 100) ^ 2) ((47 / 10) ^ 2)},
        (F b).planarClass ((2, y), 0))
    (hcoupon : ∀ c, Disjoint (N.plaque c '' RibbonGraphB.unitSquare)
      ((F b).insertionDisc.openRing (287 / 100) (47 / 10)))
    (hplanar : N.IsPlanarIn ((F b).insertionDisc.openRing (29 / 10) (47 / 10)))
    (hKp : K.IsPlanarIn ((F b).insertionDisc.openRing (291 / 100) (47 / 10)))
    (hKN : Network.AgreeOn D.height K N ((F b).insertionDisc.coord.symm ''
      (closedBall (F b).insertionDisc.centre (468 / 100) \
        ball (F b).insertionDisc.centre (292 / 100)))ᶜ)
    (hKL : Network.AgreeOn D.height K ((F b).loopNetwork hφ (X.bulkField b))
      ((F b).insertionDisc.openRing (291 / 100) (47 / 10))) :
    HaveEqualVectors Z.map Z.unit D N K := by
  set G := F b
  set W := G.insertionDisc
  obtain ⟨hcen, hrad, -⟩ := G.insertionDisc_spec
  have hoff : W.radius < W.centre 0 := by rw [hrad, hcen]; norm_num [discCentre]
  set Kc := W.coord.symm '' (closedBall W.centre (468 / 100) \ ball W.centre (292 / 100))
  set S := W.openRing (291 / 100) (47 / 10)
  have hSimg : S = G '' {q | (291 / 100) ^ 2 < discSq q ∧ discSq q < (47 / 10) ^ 2} :=
    G.openRing_insertionDisc_eq (by norm_num) (by norm_num) (by norm_num)
  have hball : closedBall W.centre (468 / 100) \ ball W.centre (292 / 100) ⊆
      closedBall W.centre W.radius ∩ Net.upper := fun z hz => by
    refine ⟨closedBall_subset_closedBall (hrad ▸ by norm_num) hz.1, ?_⟩
    have h1 := (abs_le.1 ((Real.dist_eq _ _).ge.trans
      (PiLp.dist_apply_le (p := 2) z W.centre 0))).1
    show (0 : ℝ) ≤ z 0
    linarith [mem_closedBall.1 hz.1, hrad ▸ hoff]
  have hKcl : IsClosed Kc := (((isCompact_closedBall _ _).diff isOpen_ball).image_of_continuousOn
    (W.continuousOn_coord_symm.mono hball)).isClosed
  have hKd : Kc ⊆ W.openRing (2919 / 1000) (47 / 10) := by
    rintro _ ⟨z, hz, rfl⟩
    have ht := W.subset_target (hball hz)
    refine ⟨W.coord_source ▸ W.coord.map_target ht, ?_⟩
    show dist (W.coord (W.coord.symm z)) W.centre ∈ Ioo _ _
    rw [W.coord.right_inv ht]
    exact ⟨lt_of_lt_of_le (by norm_num) (not_lt.1 fun h => hz.2 (mem_ball.2 h)),
      lt_of_le_of_lt (mem_closedBall.1 hz.1) (by norm_num)⟩
  have hKS : Kc ⊆ S := hKd.trans (Net.Disc.openRing_mono (by norm_num) le_rfl)
  have hSN : N.IsPlanarIn S :=
    have hsub : S ⊆ W.openRing (29 / 10) (47 / 10) := Net.Disc.openRing_mono (by norm_num) le_rfl
    have hsub' : S ⊆ W.openRing (287 / 100) (47 / 10) := Net.Disc.openRing_mono (by norm_num) le_rfl
    ⟨fun c q hq h => (disjoint_left.1 (hcoupon c) (mem_image_of_mem _ hq) (hsub' h)).elim,
      fun c q hq h => hplanar.coupon c q hq (hsub h),
      fun r s hs h => hplanar.slice r s hs (hsub h),
      fun r s hs h => hplanar.framing r s hs (hsub h),
      fun r s hs h => hplanar.colour r s hs (hsub h)⟩
  have hdom : ∀ {q : ℝ × ℝ}, discSq q ≤ 25 → q ∈ G.dom := fun h =>
    G.rect_subset (mem_frameRect_of_discSq h)
  have hSdom : S ⊆ G '' G.dom := hSimg.subset.trans
    (image_mono fun q hq => hdom (le_of_lt (lt_trans hq.2 (by norm_num))))
  have hSpos : ∀ x ∈ S, 0 < D.height x := fun x hx => by
    obtain ⟨q, hq, rfl⟩ := hSdom hx
    exact G.height_pos D hq
  have hKimg : Kc ⊆ G '' {q | (2919 / 1000) ^ 2 < discSq q ∧ discSq q < (47 / 10) ^ 2} :=
    hKd.trans (G.openRing_insertionDisc_eq (by norm_num) (by norm_num) (by norm_num)).subset
  have hbulk : ∀ b', X.bulkPt b' ∉ Kc := fun b' h => by
    obtain ⟨q, hq, he⟩ := hKimg h
    have hqd : q ∈ G.dom := hdom (le_of_lt (lt_trans hq.2 (by norm_num)))
    have h0 : ((0, 0) : ℝ × ℝ) ∈ (F b').dom :=
      (F b').rect_subset ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
    rcases eq_or_ne b' b with rfl | hne
    · rw [← (F b').map_zero] at he
      have h1 := hq.1
      rw [G.injOn hqd h0 he] at h1
      norm_num [discSq, lineShift, smoothStep_of_le] at h1
    · exact (h₀.disjoint b' b hne).ne_of_mem (mem_image_of_mem _ h0) (mem_image_of_mem _ hqd)
        ((F b').map_zero.trans he.symm)
  have hbdry : ∀ b', X.bdryPt b' ∉ Kc := fun b' h => by
    obtain ⟨q, hq, he⟩ := hSdom (hKS h)
    have h1 := G.mapsTo_interior hq
    rw [he] at h1
    exact ((𝓡∂ 2).disjoint_interior_boundary).ne_of_mem h1 (X.bdryPt_boundary b') rfl
  have hcarried : (∃ M, IsCarried D N M) ↔ ∃ M, IsCarried D K M :=
    ⟨exists_isCarried_ringChange (W.isOpen_openRing _ _) hKcl hKS hSpos hbulk hbdry hK hKp hKN,
      exists_isCarried_ringChange (W.isOpen_openRing _ _) hKcl hKS hSpos hbulk hbdry hN hSN
        hKN.symm⟩
  -- the moved network
  obtain ⟨ψ, hψs, hψ⟩ := G.exists_loopShear_push φ hφ.support
  obtain ⟨a, c, ha, hac, hc, hcol⟩ := G.exists_loopCutoff (D := D) (h₀.pos b) (h₀.below b) hψs
  set T := G '' {q | discSq q < 2209 / 100}
  set I := G '' {q | discSq q < (292 / 100) ^ 2}
  have hI : Network.AgreeOn D.height K N I := hKN.mono fun x hx hxK => by
    have hx' : x ∈ (W.shrink (292 / 100) (by norm_num) (by rw [hrad]; norm_num)).openPart := by
      rw [G.openPart_shrink_eq]
      exact hx
    obtain ⟨z, hz, rfl⟩ := hxK
    have h1 : dist (W.coord (W.coord.symm z)) W.centre < 292 / 100 := hx'.2
    rw [W.coord.right_inv (W.subset_target (hball hz))] at h1
    exact hz.2 (mem_ball.2 h1)
  have hO : Network.AgreeOn D.height K N Tᶜ := hKN.mono (compl_subset_compl.2
    (hKimg.trans (image_mono fun q hq => lt_of_lt_of_eq hq.2 (by norm_num))))
  rw [hSimg] at hKL
  have hle := G.insertionRadius_bound.2.le
  have hcN := coupons_loopBase h₀ b hle hin hcoupon
  have hfN := figure_loopBase h₀ b hle hin hline
  have hmoved := Network.haveEqualVectors_slabMotion (D := D) Z K ψ.symm ha hac hc
  refine ⟨hcarried, fun M M'' hM hM'' => ?_⟩
  obtain ⟨M', hM'⟩ := hmoved.carried_iff.1 ⟨M'', hM''⟩
  exact (fillingVector_eq_of_loopChart Z hθ hd hμΔ h₀ b hfN
    (figure_loopMoved b hφ hψs hψ ha hac hc hcol hfN hI hKL) hcN
    (coupons_loopMoved b hφ hψs hψ ha hac hcN hI hKL).1
    (agreeOn_loopMoved b hφ hψs hψ ha hac hc hcN hI hKL hO).symm hM hM').trans
    (hmoved.vector_eq M'' M' hM'' hM').symm

end DefectTQFT.FRS

end
