/-
Compact families of maps of discs shrink into one gap model.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.DeformationTransport
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.GapRegions
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedDescent

/-!
# Deformations into the gap models

The depths below the gaps exhaust the punctured surface, so a compact set of images of centres
away from the mark lies below one gap, and the mark is above every gap.  Shrinking every disc on a
square round its centre then moves a compact family of maps of discs into the model of that gap.

* `FactorizationHomology.Bridge.iUnion_belowGap`: the exhaustion.
* `gapCover`: the deformations, with their members.
-/

universe u

open CategoryTheory Set Topology InfinityCat InfinityCat.OperadicNerve
open scoped unitInterval ContDiff

noncomputable section

namespace FactorizationHomology.Bridge

open FactorizationHomology.Surface MarkedPointSurface IncreasingMap DiskFunctor

variable {S S' : Surface.{u} false} {e : Surface.plane.{u} false ⟶ S} {j : S' ⟶ S}
  (hr : range ((Surface.forget false).map j) =
    {(Surface.forget false).map e (ModelDisk.ofPlane 0)}ᶜ)

/-! ### The depths below the gaps -/

/-- The points below a gap. -/
def belowGap (n : ℕ) : Set S :=
  range (MarkedPointSurface.forget.map
    (muOuter hr (RadialDepth.ofRadial (outerAt n) (fixesNonpos_outerAt n))))

/-- The points above a gap. -/
def aboveGap (e : Surface.plane.{u} false ⟶ S) (n : ℕ) : Set S :=
  range (MarkedPointSurface.forget.map (muInner e
    (planeRadial.{u} (innerAt n) (extendsToOrigin_innerAt n)) (toContinuousMap_planeRadial_zero _)))

theorem isOpen_belowGap (n : ℕ) : IsOpen (belowGap hr n) :=
  (Surface.Hom.isOpenEmbedding
    (muOuter hr (RadialDepth.ofRadial (outerAt n) (fixesNonpos_outerAt n))).1).isOpen_range

theorem isOpen_aboveGap (n : ℕ) : IsOpen (aboveGap e n) :=
  (Surface.Hom.isOpenEmbedding (muInner e (planeRadial.{u} (innerAt n) (extendsToOrigin_innerAt n))
    (toContinuousMap_planeRadial_zero _)).1).isOpen_range

theorem monotone_belowGap : Monotone (belowGap hr) := monotone_nat_of_le_succ fun n => by
  rintro _ ⟨x, rfl⟩
  refine ⟨MarkedPointSurface.forget.map (unmarkedFunctor.map (radialPush hr
    (RadialDepth.ofRadial (outerStep n.lt_succ_self) (fixesNonpos_outerStep _)))) x, ?_⟩
  refine (MarkedPointSurface.forget.map_comp_apply _ _ x).symm.trans
    ((congrArg (fun φ => MarkedPointSurface.forget.map φ x)
      (radialPush_muOuter hr (fixesNonpos_outerStep _) (fixesNonpos_outerAt _))).trans
        (congrArg (fun d => MarkedPointSurface.forget.map (muOuter hr d) x) ?_))
  refine RadialDepth.ext ?_
  change (fun z : ℂ => ((outerStep n.lt_succ_self).comp (outerAt (n + 1))) (-Real.log ‖z‖)) =
    fun z => outerAt n (-Real.log ‖z‖)
  rw [outerStep_comp]

/-- **Every point but the mark is below a gap.** -/
theorem iUnion_belowGap :
    ({Hom.toContinuousMap e (ModelDisk.ofPlane 0)} : Set S)ᶜ ⊆ ⋃ n, belowGap hr n := by
  intro q hq
  obtain ⟨s, rfl⟩ := hr.symm.subset hq
  by_cases hs : s ∈ range (Hom.toContinuousMap (punctureChart hr))
  · obtain ⟨x, rfl⟩ := hs
    obtain ⟨n, hn⟩ := exists_nat_ge (-Real.log ‖puncturedCoord x‖)
    obtain ⟨w, hw, hwx⟩ := exists_radialScale_eq (a := outerAt n) (puncturedCoord_ne_zero x) (by
      rw [range_outerAt, mem_Iio]
      linarith [n.cast_nonneg (α := ℝ)])
    refine mem_iUnion.2 ⟨n, Hom.toContinuousMap (punctureChart hr) (puncturedPoint w hw),
      (forget_map_comp_apply _ j _).trans (congrArg _ ?_)⟩
    change Hom.toContinuousMap (radialPush hr _) (Hom.toContinuousMap (punctureChart hr)
      (puncturedPoint w hw)) = Hom.toContinuousMap (punctureChart hr) x
    rw [← ContinuousMap.comp_apply, ← Hom.toContinuousMap_comp, punctureChart_radialPush_ofRadial,
      Hom.toContinuousMap_comp, ContinuousMap.comp_apply]
    refine congrArg _ (puncturedCoord_injective ?_)
    exact (puncturedCoord_radialPunctured _ _).trans
      ((congrArg _ (puncturedCoord_puncturedPoint w hw)).trans hwx)
  · refine mem_iUnion.2 ⟨0, s, (forget_map_comp_apply _ j _).trans (congrArg _ ?_)⟩
    exact extend_of_notMem (punctureChart hr) _ chartDiscSet (isClosed_image_chartDiscSet hr)
      (hom_fixes _) fun h => hs (image_subset_range _ _ h)

theorem origin_mem_aboveGap (n : ℕ) :
    Hom.toContinuousMap e (ModelDisk.ofPlane 0) ∈ aboveGap e n :=
  hits_pairMu (extendsToOrigin_innerAt n) _ (Finset.mem_singleton_self _)

/-! ### Maps of discs -/

/-- A plane with or without mark is a union of planes with and without marks. -/
theorem isDiskUnion_of_eq_plane_or {X : MarkedPointSurface.{u}}
    (h : X = MarkedPointSurface.plane ∨ X = markedPlane) : X.IsDiskUnion :=
  ⟨1, fun _ => X, fun _ => 𝟙 X, fun _ => h,
    fun a b hab => absurd (Subsingleton.elim a b) hab,
    eq_univ_of_forall fun x => mem_iUnion.2 ⟨0, x, MarkedPointSurface.forget.map_id_apply X x⟩⟩

variable {D : coveringClass.{u}.Wide}

/-- A map whose values lie on the two sides of a gap factors through its model. -/
theorem exists_comp_gapIncl (hD : ∀ i, ConnectedSpace (D.fam.2 i).surface) (n : ℕ)
    (f : D ⟶ markedOne (ofChart e))
    (h : ∀ i (hi : Fam.Hom.index f.1 i = some (0 : Fin 1)) x,
      MarkedPointSurface.forget.map (slot f.1 hi) x ∈ belowGap hr n ∪ aboveGap e n) :
    ∃ d, d ≫ gapIncl hr n = f := by
  refine exists_wide_comp_eq _ f (exists_index_pairMu hr _ _ _ _ _) fun i l hl => ?_
  have := hD i
  obtain rfl : l = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  refine exists_range_subset_of_forall_mem f.1 hl _ fun x => ?_
  rcases h i hl x with hx | hx
  · exact ⟨(0 : Fin 2), rfl, (congrArg
      (fun g => MarkedPointSurface.forget.map (slot f.1 hl) x ∈
        range (MarkedPointSurface.forget.map g))
      (slot_eq (gapIncl hr n).1 (i := (0 : Fin 2)) (j := (0 : Fin 1)) rfl
        (f := muOuter hr (RadialDepth.ofRadial (outerAt n) (fixesNonpos_outerAt n))) rfl)).mpr hx⟩
  · exact ⟨(1 : Fin 2), rfl, (congrArg
      (fun g => MarkedPointSurface.forget.map (slot f.1 hl) x ∈
        range (MarkedPointSurface.forget.map g))
      (slot_eq (gapIncl hr n).1 (i := (1 : Fin 2)) (j := (0 : Fin 1)) rfl (f := muInner e
        (planeRadial.{u} (innerAt n) (extendsToOrigin_innerAt n))
          (toContinuousMap_planeRadial_zero _)) rfl)).mpr hx⟩

variable (hX : IsFirstMarkedFamily D)

/-- The cover of a member by one plane. -/
def markedMemberCover (i : Fin D.fam.1) : MarkedCover (D.fam.2 i) :=
  (nonempty_markedCover (isDiskUnion_of_eq_plane_or (by rw [hX.2 i]; split <;> simp))).some

/-- The centres of the planes of a compact family of maps lie on the sides of one gap. -/
theorem exists_gap_centres {T : Type} [TopologicalSpace T] [CompactSpace T]
    (g : C(T, D ⟶ markedOne (ofChart e))) :
    ∃ n, ∀ t i (hi : Fam.Hom.index (g t).1 i = some (0 : Fin 1)) a,
      MarkedPointSurface.forget.map (slot (g t).1 hi)
          (Hom.toContinuousMap ((markedMemberCover hX i).cover.emb a) (ModelDisk.ofPlane 0)) ∈
        belowGap hr n ∪ aboveGap e n := by
  have key : ∀ (p : Σ i, Fin (markedMemberCover hX i).cover.card), ∃ N, ∀ n, N ≤ n →
      ∀ t (hi : Fam.Hom.index (g t).1 p.1 = some (0 : Fin 1)),
        MarkedPointSurface.forget.map (slot (g t).1 hi)
            (Hom.toContinuousMap ((markedMemberCover hX p.1).cover.emb p.2) (ModelDisk.ofPlane 0)) ∈
          belowGap hr n ∪ aboveGap e n := by
    rintro ⟨i, a⟩
    set x := Hom.toContinuousMap ((markedMemberCover hX i).cover.emb a) (ModelDisk.ofPlane 0)
    by_cases hx : x ∈ (D.fam.2 i).marks
    · refine ⟨0, fun n _ t hi => Or.inr ?_⟩
      have h := Finset.mem_singleton.1 (((slot (g t).1 hi).2 x).2 hx)
      exact (congrArg (· ∈ aboveGap e n) h).mpr (origin_mem_aboveGap n)
    let Z : Set T := {t | Fam.Hom.index (g t).1 i = some (0 : Fin 1)}
    have hZ : IsClosed Z :=
      ((((Fam.isLocallyConstant_hom_index D.fam (markedOne (ofChart e)).fam).comp
        fun α => α i).comp_continuous continuous_induced_dom).comp_continuous
          g.continuous).isClosed_fiber _
    have : CompactSpace Z := isCompact_iff_compactSpace.1 hZ.isCompact
    have hc : Continuous fun t : Z =>
        Surface.Hom.toContinuousMap (slot (g t.1).1 t.2).1 x :=
      (continuous_eval_const x).comp (continuous_subtype_val.comp
        ((isInducing_markedVal _ _).continuous.comp (continuous_slot
          ((continuous_induced_dom.comp g.continuous).comp continuous_subtype_val)
            fun t : Z => t.2)))
    obtain ⟨N, hN⟩ := (isCompact_range hc).elim_directed_cover (belowGap hr) (isOpen_belowGap hr)
      (by
        rintro _ ⟨t, rfl⟩
        refine iUnion_belowGap hr fun h => hx (((slot (g t.1).1 t.2).2 x).1 ?_)
        exact Finset.mem_singleton.2 h)
      (monotone_belowGap hr).directed_le
    exact ⟨N, fun n hn t hi => Or.inl (monotone_belowGap hr hn (hN ⟨⟨t, hi⟩, rfl⟩))⟩
  choose N hN using key
  exact ⟨Finset.univ.sup N, fun t i hi a =>
    hN ⟨i, a⟩ _ (Finset.le_sup (f := N) (Finset.mem_univ _)) t hi⟩

theorem exists_squares_mapsTo {T : Type} [TopologicalSpace T] [CompactSpace T]
    (g : C(T, D ⟶ markedOne (ofChart e))) {U : Set S} (hU : IsOpen U) (i : Fin D.fam.1)
    (h : ∀ t (hi : Fam.Hom.index (g t).1 i = some (0 : Fin 1)) a,
      MarkedPointSurface.forget.map (slot (g t).1 hi)
        (Hom.toContinuousMap ((markedMemberCover hX i).cover.emb a) (ModelDisk.ofPlane 0)) ∈ U) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ t (hi : Fam.Hom.index (g t).1 i = some (0 : Fin 1)),
      MapsTo (MarkedPointSurface.forget.map (slot (g t).1 hi))
        ((markedMemberCover hX i).cover.squares ρ) U := by
  let c := markedMemberCover hX i
  let Z : Set T := {t | Fam.Hom.index (g t).1 i = some (0 : Fin 1)}
  have hZ : IsClosed Z :=
    ((((Fam.isLocallyConstant_hom_index D.fam (markedOne (ofChart e)).fam).comp
      fun α => α i).comp_continuous continuous_induced_dom).comp_continuous
        g.continuous).isClosed_fiber _
  have : CompactSpace Z := isCompact_iff_compactSpace.1 hZ.isCompact
  let W (n : ℕ) : Set Z := {t | MapsTo (Surface.Hom.toContinuousMap (slot (g t.1).1 t.2).1)
    (c.cover.squares (1 / ((n : ℝ) + 1))) U}
  have hW : ∀ n, IsOpen (W n) := fun n =>
    (ContinuousMap.isOpen_setOfPred_mapsTo (c.cover.isCompact_squares _) hU).preimage
      (continuous_subtype_val.comp ((isInducing_markedVal _ _).continuous.comp (continuous_slot
        ((continuous_induced_dom.comp g.continuous).comp continuous_subtype_val)
          fun t : Z => t.2)))
  have hmono : Monotone W := fun m n hmn t ht => ht.mono_left (c.cover.squares_mono
    (one_div_le_one_div_of_le (by positivity) (by simpa using hmn)))
  have hcover : (univ : Set Z) ⊆ ⋃ n, W n := fun t _ => by
    obtain ⟨ρ, hρ, hsub⟩ := c.cover.exists_squares_subset (ρ := 0)
      (U := Surface.Hom.toContinuousMap (slot (g t.1).1 t.2).1 ⁻¹' U)
      (hU.preimage (Surface.Hom.toContinuousMap _).continuous) fun x hx => by
        obtain ⟨a, p, rfl⟩ := c.cover.exists_eq x
        obtain rfl : p = ModelDisk.ofPlane 0 := (ModelDisk.ofPlane_toPlane p).symm.trans
          (congrArg _ (PiLp.ext fun k => abs_nonpos_iff.1 (c.cover.mem_squares.1 hx k)))
        exact h t.1 t.2 a
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hρ
    exact mem_iUnion.2 ⟨n, fun x hx => hsub (c.cover.squares_mono hn.le hx)⟩
  obtain ⟨n, hn⟩ := isCompact_univ.elim_directed_cover W hW hcover hmono.directed_le
  exact ⟨1 / ((n : ℝ) + 1), by positivity, fun t hi => hn (mem_univ (⟨t, hi⟩ : Z))⟩

/-- **Compact families of maps of discs deform into one gap model.** -/
def gapCover : DeformationCover fun n : ℕ =>
    range fun a : D ⟶ markedPair (unmarked S') markedPlane => a ≫ gapIncl hr n where
  Idx := ∀ _ : Fin D.fam.1, {r : ℝ // 0 < r}
  deform r :=
    let φ := (exists_shrinkFamily D (markedMemberCover hX) r).choose
    ⟨fun p : I × (D ⟶ markedOne (ofChart e)) => φ p.1 ≫ p.2,
      (coveringClass.continuous_comp _ _ _).comp
        ((φ.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  deform_zero r f := by
    change (exists_shrinkFamily D (markedMemberCover hX) r).choose 0 ≫ f = f
    rw [(exists_shrinkFamily D (markedMemberCover hX) r).choose_spec.1, Category.id_comp]
  mem r t n f := by
    rintro ⟨a, rfl⟩
    exact ⟨_, Category.assoc _ _ _⟩
  exists_deform T _ _ g := by
    obtain ⟨n, hn⟩ := exists_gap_centres hr hX g
    choose ρ hρ hmaps using fun i => exists_squares_mapsTo hX g
      ((isOpen_belowGap hr n).union (isOpen_aboveGap n)) i fun t hi a => hn t i hi a
    refine ⟨fun i => ⟨ρ i / (Real.pi / 2), div_pos (hρ i) Real.pi_div_two_pos⟩, n, fun t => ?_⟩
    obtain ⟨-, hφ, hslot⟩ := (exists_shrinkFamily D (markedMemberCover hX)
      fun i => ⟨ρ i / (Real.pi / 2), div_pos (hρ i) Real.pi_div_two_pos⟩).choose_spec
    refine exists_comp_gapIncl hr hX.connectedSpace n _ fun i hi x => ?_
    have hg : Fam.Hom.index (g t).1 i = some (0 : Fin 1) := by
      have h : Fam.Hom.index (_ ≫ (g t).1) i = some (0 : Fin 1) := hi
      rwa [Fam.Hom.index_comp, congrFun (hφ 1) i] at h
    have e₁ := congrArg (fun φ => MarkedPointSurface.forget.map φ x)
      (slot_comp _ (g t).1 (congrFun (hφ 1) i) hg hi)
    refine (congrArg (· ∈ _) (e₁.trans (MarkedPointSurface.forget.map_comp_apply _ _ x))).mpr
      (hmaps i t hg ?_)
    rw [hslot 1 i, Path.target]
    have hx := (markedMemberCover hX i).cover.range_shrinkHom_subset
      (div_pos (hρ i) Real.pi_div_two_pos) ⟨x, rfl⟩
    rw [div_mul_cancel₀ _ Real.pi_div_two_pos.ne'] at hx
    exact hx

end FactorizationHomology.Bridge

end
