/-
The turn of the summand in the model of a one-handle.
-/
import Canon.Lemmas.FloerAnalysis.OneHandle.Diagram
import Canon.Lemmas.FloerAnalysis.OneHandle.PairDiscs

/-!
# The turn of the summand

The half turn of the torus keeps the disc of the connected sum, so it acts on the band of the
model; with the identity of the old piece it is a turn of the product piece.  A holomorphic disc of
the band between the new circles is one of the torus.

## Main definitions

* `FloerAnalysis.OneHandle.summandTurn`: the turn.

## Main results

* `FloerAnalysis.OneHandle.isTurn_summandTurn`: it is a turn.
* `FloerAnalysis.OneHandle.summandDisc`: the discs of the band.
-/

open Set Metric Topology SymmetricProductSpace
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.OneHandle

open Stab BoundaryCoordinates HeegaardFloer

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  (c : BoundaryCoordinates X 1) (hc : (c.coord 0).target = ball 0 4)

/-- The half turn read on the band of the model. -/
def bandTurn : OpenPartialHomeomorph (ModelSurface c) (ModelSurface c) :=
  ((newMap c).symm.trans (halfTurn.toOpenPartialHomeomorph.trans (newMap c))).restrOpen
    (torusBand c) (isOpen_torusBand c)

include hc

omit [RiemannSurface X] in
/-- The half turn of a point of the band is in the band. -/
theorem halfTurn_mem_band {y : AngleTorus}
    (hy : y ∈ (newMap c).source \ (torusCoordinates.coord 0).symm '' closedBall 0 3) :
    halfTurn y ∈ (newMap c).source \ (torusCoordinates.coord 0).symm '' closedBall 0 3 := by
  rw [newMap_source c hc] at hy ⊢
  exact ⟨fun h => hy.1 ((halfTurn_mem_coordDisc_iff _ (by norm_num) _).1 h),
    fun h => hy.2 ((halfTurn_mem_coordDisc_iff _ (by norm_num) _).1 h)⟩

omit [RiemannSurface X] hc in
/-- The value of the half turn at a point of the band. -/
theorem bandTurn_newMap {y : AngleTorus} (hy : y ∈ (newMap c).source) :
    bandTurn c (newMap c y) = newMap c (halfTurn y) := by
  show newMap c (halfTurn ((newMap c).symm (newMap c y))) = _
  rw [(newMap c).left_inv hy]

omit [RiemannSurface X] in
/-- The half turn on the band is defined on it, onto it. -/
theorem bandTurn_source_target :
    (bandTurn c).source = torusBand c ∧ (bandTurn c).target = torusBand c := by
  have hsrc : (bandTurn c).source = torusBand c := by
    ext p
    simp only [bandTurn, OpenPartialHomeomorph.restrOpen_source, OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.symm_source, Homeomorph.toOpenPartialHomeomorph_source, mem_inter_iff,
      mem_preimage, mem_univ, true_and]
    refine ⟨fun h => h.2, fun hp => ⟨?_, hp⟩⟩
    obtain ⟨y, hy, rfl⟩ := hp
    rw [(newMap c).left_inv hy.1]
    exact ⟨(newMap c).map_source hy.1, (halfTurn_mem_band c hc hy).1⟩
  refine ⟨hsrc, ?_⟩
  rw [← (bandTurn c).image_source_eq_target, hsrc]
  ext p
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rw [bandTurn_newMap c hy.1]
    exact mem_image_of_mem _ (halfTurn_mem_band c hc hy)
  · rintro ⟨y, hy, rfl⟩
    exact ⟨newMap c (halfTurn y), mem_image_of_mem _ (halfTurn_mem_band c hc hy), by
      rw [bandTurn_newMap c (halfTurn_mem_band c hc hy).1, halfTurn_halfTurn]⟩

open scoped Classical in
/-- The turn of the product piece: the half turn on the band and the identity on the old piece. -/
def summandTurn : OpenPartialHomeomorph (ModelSurface c) (ModelSurface c) :=
  (OpenPartialHomeomorph.ofSet (oldPiece c).target (oldPiece c).open_target).disjointUnion
    (bandTurn c)
    (by rw [OpenPartialHomeomorph.ofSet_source, (bandTurn_source_target c hc).1]
        exact disjoint_oldPiece_torusBand c)
    (by rw [OpenPartialHomeomorph.ofSet_target, (bandTurn_source_target c hc).2]
        exact disjoint_oldPiece_torusBand c)

/-- The turn is defined on the two pieces. -/
theorem summandTurn_source :
    (summandTurn c hc).source = (oldPiece c).target ∪ torusBand c := by
  show (OpenPartialHomeomorph.ofSet (oldPiece c).target _).source ∪ (bandTurn c).source = _
  rw [OpenPartialHomeomorph.ofSet_source, (bandTurn_source_target c hc).1]

/-- The values of the turn on the old piece. -/
theorem summandTurn_apply_old {p : ModelSurface c} (hp : p ∈ (oldPiece c).target) :
    summandTurn c hc p = p := by
  classical
  show (if p ∈ (oldPiece c).target then p else bandTurn c p) = p
  rw [if_pos hp]

/-- The values of the turn on the band. -/
theorem summandTurn_apply_band {y : AngleTorus}
    (hy : y ∈ (newMap c).source \ (torusCoordinates.coord 0).symm '' closedBall 0 3) :
    summandTurn c hc (newMap c y) = newMap c (halfTurn y) := by
  classical
  show (if newMap c y ∈ (oldPiece c).target then newMap c y else bandTurn c (newMap c y)) = _
  rw [if_neg (fun h => Set.disjoint_left.1 (disjoint_oldPiece_torusBand c) h
    (mem_image_of_mem _ hy)), bandTurn_newMap c hy.1]

omit [RiemannSurface X] in
/-- A point of the torus outside the coordinate at the puncture gives a point of the band. -/
theorem core_mem_band {y : AngleTorus} (hy : y ∈ handleCore) :
    y ∈ (newMap c).source \ (torusCoordinates.coord 0).symm '' closedBall 0 3 :=
  ⟨handleCore_subset_source c hc hy,
    notMem_disc torusCoordinates_target (by norm_num) (notMem_torusCoord_source_of_mem_core hy)⟩

/-- The turn is holomorphic. -/
theorem contMDiffOn_summandTurn :
    ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (summandTurn c hc) (summandTurn c hc).source := by
  rw [summandTurn_source]
  rintro p (hp | hp)
  · refine ((contMDiffAt_id (I := 𝓘(ℂ))).congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [(oldPiece c).open_target.mem_nhds hp] with q hq
      using summandTurn_apply_old c hc hq
  · obtain ⟨y, hy, rfl⟩ := hp
    have h1 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (newMap c).symm (newMap c y) :=
      (contMDiffOn_newMap c).2.contMDiffAt
        ((newMap c).open_target.mem_nhds ((newMap c).map_source hy.1))
    have h2 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (newMap c) (halfTurn y) :=
      (contMDiffOn_newMap c).1.contMDiffAt
        ((newMap c).open_source.mem_nhds (halfTurn_mem_band c hc hy).1)
    have h12 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (newMap c ∘ halfTurn ∘ (newMap c).symm) (newMap c y) := by
      refine h2.comp_of_eq ((contMDiff_halfTurn _).comp _ h1) ?_
      simp only [Function.comp_apply, (newMap c).left_inv hy.1]
    refine (h12.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [(isOpen_torusBand c).mem_nhds (mem_image_of_mem _ hy)] with q hq
    obtain ⟨z, hz, rfl⟩ := hq
    simp only [Function.comp_apply, (newMap c).left_inv hz.1]
    exact summandTurn_apply_band c hc hz

/-- **The turn is a turn of the product piece.** -/
theorem isTurn_summandTurn :
    IsTurn (summandTurn c hc) (oldPiece c) (torusBand c) (range (newMap c ∘ torusLower))
      (range (newMap c ∘ handleUpper)) (summandCore c) (summandTop c) (summandBottom c) where
  source_eq := summandTurn_source c hc
  contMDiffOn := contMDiffOn_summandTurn c hc
  apply_old _ hp := summandTurn_apply_old c hc hp
  mapsTo_piece := by
    rintro _ ⟨y, hy, rfl⟩
    rw [summandTurn_apply_band c hc hy]
    exact mem_image_of_mem _ (halfTurn_mem_band c hc hy)
  mapsTo_lower := by
    rintro _ ⟨t, rfl⟩
    rw [Function.comp_apply, summandTurn_apply_band c hc (core_mem_band c hc (torusLower_mem_core t))]
    obtain ⟨s, hs⟩ := halfTurn_mem_lower ⟨t, rfl⟩
    exact ⟨s, congrArg (newMap c) hs⟩
  mapsTo_upper := by
    rintro _ ⟨t, rfl⟩
    rw [Function.comp_apply,
      summandTurn_apply_band c hc (core_mem_band c hc (handleUpper_mem_core t))]
    obtain ⟨s, hs⟩ := halfTurn_mem_upper ⟨t, rfl⟩
    exact ⟨s, congrArg (newMap c) hs⟩
  mapsTo_core := by
    rintro _ ⟨y, hy, rfl⟩
    rw [summandTurn_apply_band c hc (core_mem_band c hc hy)]
    exact mem_image_of_mem _ (halfTurn_mem_core hy)
  apply_apply := by
    rintro _ ⟨y, hy, rfl⟩
    rw [summandTurn_apply_band c hc hy,
      summandTurn_apply_band c hc (halfTurn_mem_band c hc hy), halfTurn_halfTurn]
  apply_top := by
    rw [summandTop, summandTurn_apply_band c hc
      (core_mem_band c hc (circles_subset_handleCore (Or.inl crossings_mem.1.1))),
      halfTurn_crossings.1]
  apply_bottom := by
    rw [summandBottom, summandTurn_apply_band c hc
      (core_mem_band c hc (circles_subset_handleCore (Or.inl crossings_mem.2.1))),
      halfTurn_crossings.2]
  finite_fixed := by
    refine (finite_halfTurn_fixed.image (newMap c)).subset ?_
    rintro _ ⟨⟨y, hy, rfl⟩, he⟩
    rw [summandTurn_apply_band c hc hy] at he
    exact ⟨y, (newMap c).injOn (halfTurn_mem_band c hc hy).1 hy.1 he, rfl⟩

/-- **The discs of the band**: a holomorphic disc of the band between the new circles stays in
the core, is constant when its corners are equal, and does not run from the bottom to the top. -/
theorem summandDisc {p q : ModelSurface c} {f : C(closedBall (0 : ℂ) 1, ModelSurface c)}
    (hf : ∀ z, f z ∈ torusBand c)
    (hw : IsWhitneyDisk (range (newMap c ∘ torusLower)) (range (newMap c ∘ handleUpper)) p q f)
    (hol : ∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (diskExtension f) z) :
    (∀ z, f z ∈ summandCore c) ∧ (p = q → ∀ z, f z = p) ∧
      (p ≠ q → p = summandTop c ∧ q = summandBottom c) := by
  have htgt : ∀ z, f z ∈ (newMap c).target := fun z => by
    obtain ⟨y, hy, he⟩ := hf z
    exact he ▸ (newMap c).map_source hy.1
  let g : C(closedBall (0 : ℂ) 1, AngleTorus) := ⟨fun z => (newMap c).symm (f z),
    (newMap c).continuousOn_symm.comp_continuous f.continuous htgt⟩
  have hg : ∀ z, newMap c (g z) = f z := fun z => (newMap c).right_inv (htgt z)
  have hpull : ∀ {δ : Circle → AngleTorus}, (∀ t, δ t ∈ handleCore) → ∀ z,
      f z ∈ range (newMap c ∘ δ) → g z ∈ range δ := by
    rintro δ hδ z ⟨t, ht⟩
    exact ⟨t, by
      show δ t = (newMap c).symm (f z)
      rw [← ht, Function.comp_apply, (newMap c).left_inv (handleCore_subset_source c hc (hδ t))]⟩
  have hgw : IsWhitneyDisk (range torusLower) (range handleUpper) ((newMap c).symm p)
      ((newMap c).symm q) g :=
    ⟨fun z hz => congrArg (newMap c).symm (hw.1 z hz),
      fun z hz => congrArg (newMap c).symm (hw.2.1 z hz),
      fun z hz hre => hpull torusLower_mem_core z (hw.2.2.1 z hz hre),
      fun z hz hre => hpull handleUpper_mem_core z (hw.2.2.2 z hz hre)⟩
  have hext : diskExtension g = fun z => (newMap c).symm (diskExtension f z) := by
    funext z
    simp only [diskExtension]
    split_ifs <;> rfl
  have hgol : ∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (diskExtension g) z := by
    intro z hz
    have hz' := ball_subset_closedBall hz
    rw [hext]
    refine MDifferentiableAt.comp z (((contMDiffOn_newMap c).2.contMDiffAt
      ((newMap c).open_target.mem_nhds ?_)).mdifferentiableAt (by simp)) (hol z hz)
    rw [diskExtension, dif_pos hz']
    exact htgt _
  obtain ⟨h1, h2, h3⟩ := handleDisc hgw hgol
  have hp : newMap c ((newMap c).symm p) = p := by
    let zm : closedBall (0 : ℂ) 1 := ⟨-Complex.I, by simp⟩
    rw [← hw.1 zm rfl, (newMap c).right_inv (htgt zm)]
  have hq : newMap c ((newMap c).symm q) = q := by
    let zp : closedBall (0 : ℂ) 1 := ⟨Complex.I, by simp⟩
    rw [← hw.2.1 zp rfl, (newMap c).right_inv (htgt zp)]
  refine ⟨fun z => ⟨g z, h1 z, hg z⟩, fun he z => ?_, fun hne => ?_⟩
  · rw [← hg z, h2 (congrArg _ he) z, hp]
  · obtain ⟨e1, e2⟩ := h3 fun he => hne (by rw [← hp, ← hq, he])
    exact ⟨by rw [← hp, e1]; rfl, by rw [← hq, e2]; rfl⟩

end FloerAnalysis.OneHandle
