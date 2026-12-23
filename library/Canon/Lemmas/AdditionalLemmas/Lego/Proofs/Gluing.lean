/-
Surfaces glued from closed pairs of pants by the mirror.
-/
import Canon.Lemmas.AdditionalLemmas.Lego.Crossings
import Canon.Lemmas.AdditionalLemmas.Lego.Neck
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.Transfer
import Canon.Lemmas.FurtherTheory.Markings.DistinguishedCircle
import Canon.Lemmas.FurtherTheory.TorusAction.SurfaceSign
import Canon.Lemmas.Jordan.TorusCoordinates
import Canon.Surface.LegoGraph.Witnesses.MirrorMarking

/-!
# Surfaces glued from pairs of pants

Closed charts of pairs of pants cover a surface, with the outer circles over different boundary
circles and the holes matched by the mirror.  Two such families of charts with the same pattern
differ by a homeomorphism, which preserves orientation if it does so in the open pairs of pants.

## Main definition

* `AdditionalLemmas.Lego.IsGluing`: the families of charts.

## Main results

* `AdditionalLemmas.Lego.IsGluing.exists_homeomorph`: the homeomorphism.
* `AdditionalLemmas.Lego.IsGluing.preservesInside`: orientation.
* `AdditionalLemmas.Lego.isImage_of_charts`: markings and marked points.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter Surface Surface.Planar
open BordismPresentation BordismPresentation.Markings BordismPresentation.GenusZero

noncomputable section

namespace AdditionalLemmas.Lego

/-! ### The holes -/

/-- A point of one of the two holes. -/
def IsHole (z : ℂ) : Prop := ‖z - 1‖ = 1 / 2 ∨ ‖z + 1‖ = 1 / 2

/-- The mirror exchanges the holes. -/
theorem norm_mirror (z : ℂ) : ‖mirror z - 1‖ = ‖z + 1‖ ∧ ‖mirror z + 1‖ = ‖z - 1‖ := by
  have h1 := FusionWitness.norm_mirror_sub z 1
  have h2 := FusionWitness.norm_mirror_sub z (-1)
  simp only [mirror, map_one, map_neg, neg_neg, sub_neg_eq_add] at h1 h2 ⊢
  exact ⟨h1, h2⟩

/-- The mirror keeps the points of the holes. -/
theorem IsHole.mirror {z : ℂ} (h : IsHole z) : IsHole (mirror z) := by
  rw [IsHole, (norm_mirror z).1, (norm_mirror z).2]
  exact h.symm

/-- The circles of the holes. -/
theorem IsHole.exists_circle {z : ℂ} (h : IsHole z) : ∃ C ∈ circles 2 pantsHoles, z ∈ C :=
  h.elim (fun h => ⟨_, right_mem_circles, mem_sphere_iff_norm.2 h⟩) fun h =>
    ⟨_, left_mem_circles, mem_sphere_iff_norm.2 (by rwa [sub_neg_eq_add])⟩

/-- A point of the closed pair of pants is open, on the outer circle or on a hole. -/
theorem open_or_outer_or_hole {z : ℂ} (hz : z ∈ holedDisc 2 pantsHoles) :
    z ∈ openHoledDisc 2 pantsHoles ∨ ‖z‖ = 2 ∨ IsHole z := by
  rcases mem_pants_iff.1 hz with h | ⟨C, hC, h⟩
  · exact Or.inl h
  · rcases mem_pantsCircles.1 hC with rfl | rfl | rfl
    · exact Or.inr (Or.inl (by simpa using h))
    · exact Or.inr (Or.inr (Or.inr (by simpa [mem_sphere_iff_norm] using h)))
    · exact Or.inr (Or.inr (Or.inl (by simpa [mem_sphere_iff_norm] using h)))

/-- The mirror carries the loop of the right hole to the reverse of that of the left one. -/
theorem mirror_rightLoop (t : unitInterval) :
    mirror (PantsPaths.rightLoop t) = PantsPaths.leftLoop.symm t := by
  have h : Complex.exp ((2 * Real.pi * (1 - t) : ℝ) * Complex.I) =
      (starRingEnd ℂ) (Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)) := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, mul_sub, mul_one,
      Complex.ofReal_sub, sub_mul, Complex.exp_sub, PantsPaths.exp_two_pi, one_div,
      ← Complex.exp_neg, mul_neg]
  rw [Path.symm_apply, Function.comp_apply, PantsPaths.leftLoop, PantsPaths.rightLoop,
    PantsPaths.arc_apply, PantsPaths.arc_apply, unitInterval.coe_symm_eq, h, PantsPaths.coe_left,
    PantsPaths.coe_right]
  simp only [mirror, map_add, map_one, map_mul, map_sub, map_div₀, Complex.conj_I, map_ofNat]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {D D' : Set (Set S)} {V V' : Set S} {ι : Type*} {σ : ι → ι} {f g : ι → ℂ → S}

/-- The closed charts cover the surface.  Their outer circles lie over different boundary circles,
and the holes, inside the surface, are matched by the mirror with those of the partner. -/
structure IsGluing (X : ESurface I S) (D : Set (Set S)) (V : Set S) (σ : ι → ι) (f : ι → ℂ → S) :
    Prop where
  isPieceChart : ∀ i, IsPieceChart X D V 2 pantsHoles (f i)
  pairwise_disjoint : Pairwise fun i j =>
    Disjoint (f i '' openHoledDisc 2 pantsHoles) (f j '' openHoledDisc 2 pantsHoles)
  exists_eq : ∀ x, ∃ i, ∃ z ∈ holedDisc 2 pantsHoles, f i z = x
  outer_mem : ∀ i z, ‖z‖ = 2 → f i z ∈ I.boundary S
  eq_of_outer : ∀ i j z w, ‖z‖ = 2 → ‖w‖ = 2 → f i z = f j w → i = j
  hole_notMem : ∀ i z, IsHole z → f i z ∉ I.boundary S
  eq_of_right : ∀ i j z w, ‖z - 1‖ = 1 / 2 → ‖w - 1‖ = 1 / 2 → f i z = f j w → i = j
  map_mirror : ∀ i z, IsHole z → f (σ i) (mirror z) = f i z

namespace IsGluing

variable (hf : IsGluing X D V σ f)
include hf

/-- The pattern is an involution. -/
theorem involutive : Function.Involutive σ := fun i => by
  have h : IsHole rightPoint := Or.inl (by simp [rightPoint])
  have h1 := hf.map_mirror (σ i) _ h.mirror
  rw [FusionWitness.mirror_mirror, hf.map_mirror _ _ h] at h1
  exact hf.eq_of_right _ _ _ _ (by simp [rightPoint]) (by simp [rightPoint]) h1

/-- The fibres of the charts. -/
theorem apply_eq_iff {i j : ι} {z w : ℂ} (hz : z ∈ holedDisc 2 pantsHoles)
    (hw : w ∈ holedDisc 2 pantsHoles) :
    f i z = f j w ↔ (i = j ∧ z = w) ∨ j = σ i ∧ IsHole z ∧ w = mirror z := by
  have hopen : ∀ {i z}, z ∈ openHoledDisc 2 pantsHoles → f i z ∈ region I D := fun {i z} h =>
    subset_region (hf.isPieceChart i).2.2.1 (mem_image_of_mem _ h)
  have hhole : ∀ {i z}, IsHole z → f i z ∉ region I D := fun {i z} h => by
    obtain ⟨C, hC, hzC⟩ := h.exists_circle
    exact apply_notMem_region (hf.isPieceChart i) hC hzC
  constructor
  swap
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, h, rfl⟩)
    exacts [rfl, (hf.map_mirror i z h).symm]
  intro e
  rcases open_or_outer_or_hole hz with h₁ | h₁ | h₁ <;>
    rcases open_or_outer_or_hole hw with h₂ | h₂ | h₂
  · obtain rfl : i = j := by_contra fun hne => disjoint_left.1 (hf.pairwise_disjoint hne)
      (mem_image_of_mem _ h₁) (e ▸ mem_image_of_mem _ h₂)
    exact Or.inl ⟨rfl, (hf.isPieceChart i).2.1 h₁ h₂ e⟩
  · exact absurd (e ▸ hf.outer_mem _ _ h₂) (mem_region.1 (hopen h₁)).1
  · exact absurd (e ▸ hopen h₁) (hhole h₂)
  · exact absurd (e ▸ hf.outer_mem _ _ h₁) (mem_region.1 (hopen h₂)).1
  · obtain rfl := hf.eq_of_outer _ _ _ _ h₁ h₂ e
    exact Or.inl ⟨rfl, ((hf.isPieceChart i).2.2.2.2.1 _ outer_mem_circles).1
      (mem_sphere_zero_iff_norm.2 h₁) (mem_sphere_zero_iff_norm.2 h₂) e⟩
  · exact absurd (e ▸ hf.outer_mem _ _ h₁) (hf.hole_notMem _ _ h₂)
  · exact absurd (e ▸ hopen h₂) (hhole h₁)
  · exact absurd (e ▸ hf.outer_mem _ _ h₂) (hf.hole_notMem _ _ h₁)
  · have hr : ∀ {i j z w}, ‖z - 1‖ = 1 / 2 → ‖w - 1‖ = 1 / 2 → f i z = f j w → i = j ∧ z = w :=
      fun {i j z w} hz hw e => by
        obtain rfl := hf.eq_of_right _ _ _ _ hz hw e
        exact ⟨rfl, ((hf.isPieceChart i).2.2.2.2.1 _ right_mem_circles).1
          (mem_sphere_iff_norm.2 hz) (mem_sphere_iff_norm.2 hw) e⟩
    have m₁ := hf.map_mirror i z h₁
    have m₂ := hf.map_mirror j w h₂
    rcases id h₁ with a | a <;> rcases id h₂ with b | b
    · exact Or.inl (hr a b e)
    · obtain ⟨rfl, rfl⟩ := hr a ((norm_mirror w).1.trans b) (e.trans m₂.symm)
      exact Or.inr ⟨(hf.involutive j).symm, h₁, (FusionWitness.mirror_mirror w).symm⟩
    · obtain ⟨rfl, rfl⟩ := hr ((norm_mirror z).1.trans a) b (m₁.trans e)
      exact Or.inr ⟨rfl, h₁, rfl⟩
    · obtain ⟨h, h'⟩ := hr ((norm_mirror z).1.trans a) ((norm_mirror w).1.trans b)
        (m₁.trans (e.trans m₂.symm))
      refine Or.inl ⟨hf.involutive.injective h, ?_⟩
      rw [← FusionWitness.mirror_mirror z, h', FusionWitness.mirror_mirror]

/-- A chart whose partner is another one is injective. -/
theorem injOn {i : ι} (hi : σ i ≠ i) : InjOn (f i) (holedDisc 2 pantsHoles) := fun _ hz _ hw e =>
  ((hf.apply_eq_iff hz hw).1 e).elim And.right fun h => absurd h.1.symm hi

/-- Each chart replaced by its partner. -/
theorem partner : IsGluing X D V σ fun i => f (σ i) where
  isPieceChart i := hf.isPieceChart _
  pairwise_disjoint _ _ h := hf.pairwise_disjoint (hf.involutive.injective.ne h)
  exists_eq x := by
    obtain ⟨i, z, hz, h⟩ := hf.exists_eq x
    exact ⟨σ i, z, hz, by rw [hf.involutive i, h]⟩
  outer_mem i := hf.outer_mem _
  eq_of_outer _ _ z w hz hw h := hf.involutive.injective (hf.eq_of_outer _ _ z w hz hw h)
  hole_notMem i := hf.hole_notMem _
  eq_of_right _ _ z w hz hw h := hf.involutive.injective (hf.eq_of_right _ _ z w hz hw h)
  map_mirror i := hf.map_mirror _

/-- Two families of charts give a homeomorphism of the surface. -/
theorem exists_homeomorph [T2Space S] [CompactSpace S] [TopologicalSpace ι] [DiscreteTopology ι]
    [Finite ι] (hg : IsGluing X D' V' σ g) {T : ℂ ≃ₜ ℂ}
    (hK : ∀ z, T z ∈ holedDisc 2 pantsHoles ↔ z ∈ holedDisc 2 pantsHoles)
    (hT : (∀ z, IsHole z → T z = z) ∨ ∀ z, IsHole z → T z = mirror z) :
    ∃ h : S ≃ₜ S, ∀ i, ∀ z ∈ holedDisc 2 pantsHoles, h (f i z) = g i (T z) := by
  have hTm : ∀ {z}, IsHole z → T (mirror z) = mirror (T z) := fun {z} h => by
    rcases hT with hT | hT <;> rw [hT _ h, hT _ h.mirror]
  have hH : ∀ {z}, IsHole (T z) ↔ IsHole z := fun {z} => by
    constructor
    · intro h
      rcases hT with hT | hT
      · rwa [T.injective (hT _ h)] at h
      · have := hT _ h.mirror
        rw [FusionWitness.mirror_mirror] at this
        exact T.injective this ▸ h.mirror
    · intro h
      rcases hT with hT | hT <;> rw [hT _ h]
      exacts [h, h.mirror]
  have hc : ∀ {k : ι → ℂ → S}, (∀ i, ContinuousOn (k i) (holedDisc 2 pantsHoles)) →
      ContinuousOn (fun p : ι × ℂ => k p.1 p.2) (univ ×ˢ holedDisc 2 pantsHoles) := fun h =>
    continuousOn_prod_of_discrete_left.2 fun i => (h i).mono fun _ hz => hz.2
  have hu : ∀ {k : ι → ℂ → S}, (∀ x, ∃ i, ∃ z ∈ holedDisc 2 pantsHoles, k i z = x) →
      (fun p : ι × ℂ => k p.1 p.2) '' (univ ×ˢ holedDisc 2 pantsHoles) = univ := fun h => by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨i, z, hz, hx⟩ := h x
    exact ⟨(i, z), ⟨mem_univ i, hz⟩, hx⟩
  obtain ⟨h, hh⟩ := Jordan.exists_homeomorph_of_fibers (isCompact_univ.prod isCompact_closedPants)
    (hc fun i => (hf.isPieceChart i).1)
    (hc (k := fun i => g i ∘ T) fun i =>
      (hg.isPieceChart i).1.comp T.continuous.continuousOn fun z hz => (hK z).2 hz)
    (hu hf.exists_eq) (hu (k := fun i => g i ∘ T) fun x => by
      obtain ⟨i, z, hz, h⟩ := hg.exists_eq x
      exact ⟨i, T.symm z, (hK _).1 (by rwa [T.apply_symm_apply]), by simpa using h⟩)
    fun p hp q hq => by
      rw [hf.apply_eq_iff hp.2 hq.2, Function.comp_apply, Function.comp_apply,
        hg.apply_eq_iff ((hK _).2 hp.2) ((hK _).2 hq.2), T.injective.eq_iff, hH]
      refine or_congr_right (and_congr_right fun _ => and_congr_right fun h => ?_)
      rw [← hTm h, T.injective.eq_iff]
  exact ⟨h, fun i z hz => hh (i, z) ⟨mem_univ i, hz⟩⟩

/-- A chart as a map of the closed pair of pants. -/
def map (i : ι) : C(PantsPaths.closedPants, S) :=
  ⟨fun z => f i z, (hf.isPieceChart i).1.comp_continuous continuous_subtype_val Subtype.prop⟩

/-- The right hole of a chart is the left hole of its partner, run through backwards. -/
theorem isNext (i : ι) : PantsPaths.IsNext (hf.map i) (hf.map (σ i)) := fun t => by
  have h : ‖(PantsPaths.rightLoop t : ℂ) - 1‖ = 1 / 2 := by
    rw [PantsPaths.rightLoop, PantsPaths.arc_apply, add_sub_cancel_left, norm_mul,
      Complex.norm_exp_ofReal_mul_I, mul_one, PantsPaths.norm_right]
  exact (congrArg (f (σ i)) (mirror_rightLoop t).symm).trans (hf.map_mirror i _ (Or.inl h))

/-- A homeomorphism preserves orientation if it does so in the open pairs of pants. -/
theorem preservesInside [FiniteDimensional ℝ E] {o : Manifold.Orientation I S} {h : S ≃ₜ S}
    (ho : ∀ i, ∀ z ∈ openHoledDisc 2 pantsHoles, PreservesOrientationAt o (h ∘ f i) z) :
    PreservesInside X.orientation o h := by
  intro x hx
  obtain ⟨i, z, hz, rfl⟩ := hf.exists_eq x
  have hneck : ∀ i, ∀ u : ℂ, ‖u - 1‖ = 1 / 2 → ∃ (k : ℂ → S) (v : ℂ) (W : Set ℂ), IsOpen W ∧
      v ∈ W ∧ ContinuousOn k W ∧ InjOn k W ∧ k v = f i u ∧
        PreservesOrientationAt X.orientation k v ∧ PreservesOrientationAt o (h ∘ k) v := by
    intro i u hu
    have hP := hf.isPieceChart i
    obtain ⟨k, hk, hki, hku, -, hko⟩ := exists_neckChart hP (hf.isPieceChart (σ i))
      ((eq_or_ne i (σ i)).imp (congrArg f) fun h => hf.pairwise_disjoint h)
      fun u hu => hf.map_mirror i (1 + u) (Or.inl (by rwa [add_sub_cancel_left]))
    have hun : u - 1 ∈ neck := by constructor <;> rw [hu] <;> norm_num
    exact ⟨k, u - 1, neck, isOpen_neck, hun, hk, hki, by rw [hku _ hu, add_sub_cancel],
      hko X.orientation (Homeomorph.refl S) hP.2.2.2.1 _ hun, hko o h (ho i) _ hun⟩
  rcases open_or_outer_or_hole hz with h₁ | h₁ | h₁ | h₁
  · have hP := hf.isPieceChart i
    exact ⟨f i, z, _, isOpen_openHoledDisc 2 pantsHoles, h₁,
      hP.1.mono (openHoledDisc_subset 2 _), hP.2.1, rfl, hP.2.2.2.1 z h₁, ho i z h₁⟩
  · exact absurd (hf.outer_mem i z h₁) hx
  · exact hneck i z h₁
  · rw [← hf.map_mirror i z (Or.inr h₁)]
    exact hneck _ _ ((norm_mirror z).1.trans h₁)

end IsGluing

/-- Homeomorphisms which preserve orientation inside do so in the sense of charts. -/
theorem PreservesInside.homeomorphPreserves [FiniteDimensional ℝ E]
    {o o' : Manifold.Orientation I S} {h : S ≃ₜ S} (hh : PreservesInside o o' h) :
    o.HomeomorphPreserves o' h :=
  homeomorphPreserves_of_preservesOrientationAt fun x hx => by
    obtain ⟨f, u, W, h⟩ := hh x fun h' => (I.isBoundaryPoint_iff_not_isInteriorPoint _).1 h' hx
    exact ⟨f, W, u, h⟩

/-! ### Markings -/

/-- On each circle there is a distinguished point. -/
theorem exists_vertex {C : Set ℂ} (hC : C ∈ circles 2 pantsHoles) :
    ∃ v ∈ vertices 2 pantsHoles, v ∈ C := by
  rw [PantsModel.vertices_eq]
  rcases mem_pantsCircles.1 hC with rfl | rfl | rfl
  · exact ⟨outerPoint, by simp, by simp [outerPoint]⟩
  · refine ⟨leftPoint, by simp, ?_⟩
    rw [mem_sphere_iff_norm, show leftPoint - -1 = -(Complex.I / 2) by rw [leftPoint]; ring]
    simp
  · exact ⟨rightPoint, by simp, by simp [rightPoint, mem_sphere_iff_norm]⟩

/-- One half of the next statement. -/
theorem mapsTo_of_charts {M N : Marking X} (hf : ∀ i, M.IsStandardChart (f i))
    (hg : ∀ i, N.IsStandardChart (g i)) (hx : ∀ x, ∃ i, ∃ z ∈ holedDisc 2 pantsHoles, f i z = x)
    {h : S ≃ₜ S} (hh : ∀ i, ∀ z ∈ holedDisc 2 pantsHoles, h (f i z) = g i z) :
    (∀ c ∈ M.curves, h '' c ∈ N.curves) ∧ (∀ p ∈ M.points, h p ∈ N.points) ∧
      (∀ p ∈ X.markedPoints, h p ∈ X.markedPoints) ∧ ∀ A ∈ M.seams, h '' A ∈ N.seams := by
  have hb : ∀ {x}, h x ∈ I.boundary S ↔ x ∈ I.boundary S := apply_mem_boundary_iff X X h
  have himg : ∀ {i s}, s ⊆ holedDisc 2 pantsHoles → h '' (f i '' s) = g i '' s := fun {i s} hs => by
    rw [image_image]
    exact image_congr fun z hz => hh i z (hs hz)
  -- points which do not lie in the open pairs of pants
  have hcirc : ∀ x ∉ region I M.curves, ∃ i, ∃ C ∈ circles 2 pantsHoles, x ∈ f i '' C := by
    intro x hx'
    obtain ⟨i, z, hz, rfl⟩ := hx x
    rcases mem_pants_iff.1 hz with h | ⟨C, hC, h⟩
    · exact absurd (subset_region (hf i).1.2.2.1 (mem_image_of_mem _ h)) hx'
    · exact ⟨i, C, hC, mem_image_of_mem _ h⟩
  have hpt : ∀ p ∈ M.points ∪ X.markedPoints, h p ∈ N.points ∪ X.markedPoints := fun p hp => by
    obtain ⟨i, C, hC, hpC⟩ := hcirc p fun hr => by
      obtain ⟨h₁, h₂⟩ := mem_region.1 hr
      rcases hp with hp | hp
      · obtain ⟨c, hc, hpc⟩ := M.points_subset hp
        exact h₂ c hc hpc
      · exact h₁ (X.markedPoints_subset hp)
    obtain ⟨v, hv, hvC⟩ := exists_vertex hC
    rw [FurtherTheory.DistinguishedCircle.eq_vertex_of_mem (hf i).1 hC hv hvC hp hpC,
      hh i v (circle_subset hC hvC)]
    exact (hg i).1.2.2.2.2.2 hv
  have hin : ∀ {R : Marking X} {p}, p ∈ R.points → p ∉ I.boundary S := fun {R p} hp h' => by
    obtain ⟨c, hc, hpc⟩ := R.points_subset hp
    exact disjoint_left.1 (R.disjoint_boundary c hc) hpc h'
  refine ⟨fun c hc => ?_, fun p hp => (hpt p (Or.inl hp)).resolve_right fun h' =>
    hin hp (hb.1 (X.markedPoints_subset h')), fun p hp => (hpt p (Or.inr hp)).resolve_left fun h' =>
      hin h' (hb.2 (X.markedPoints_subset hp)), fun A hA => ?_⟩
  · obtain ⟨x, hxc⟩ := (M.isSimpleClosedCurve c hc).isConnected.nonempty
    have hxb := disjoint_left.1 (M.disjoint_boundary c hc) hxc
    obtain ⟨i, C, hC, hxC⟩ := hcirc x fun hr => (mem_region.1 hr).2 c hc hxc
    obtain rfl : f i '' C = c := by
      rcases ((hf i).1.2.2.2.2.1 C hC).2 with h' | ⟨y, -, hy⟩
      · exact by_contra fun hne => disjoint_left.1 (M.pairwise_disjoint h' hc hne) hxC hxc
      · exact absurd (connectedComponentIn_subset _ _ (hy ▸ hxC)) hxb
    rw [himg (circle_subset hC)]
    refine ((hg i).1.2.2.2.2.1 C hC).2.resolve_right ?_
    rintro ⟨y, -, hy⟩
    exact hxb (hb.1 (connectedComponentIn_subset _ y
      (hy.subset (himg (circle_subset hC) ▸ mem_image_of_mem h hxC))))
  · obtain ⟨x, hxA, hxr⟩ := M.seam_meets A hA
    obtain ⟨i, z, hz, rfl⟩ := hx x
    have hz' : z ∈ openHoledDisc 2 pantsHoles := (mem_pants_iff.1 hz).resolve_right
      fun ⟨C, hC, h'⟩ => apply_notMem_region (hf i).1 hC h' hxr
    obtain ⟨s, hs, rfl⟩ := (hf i).2.subset ⟨hA, _, hxA, mem_image_of_mem _ hz'⟩
    rw [himg fun z hz => mem_closedPants.2 (standardSeam_subset hs hz)]
    exact ((hg i).2.symm.subset (mem_image_of_mem _ hs)).1

/-- A homeomorphism which carries standard charts that cover the surface to standard charts carries
one marking to the other, and marked points to marked points. -/
theorem isImage_of_charts {M N : Marking X} (hf : ∀ i, M.IsStandardChart (f i))
    (hg : ∀ i, N.IsStandardChart (g i)) (hx : ∀ x, ∃ i, ∃ z ∈ holedDisc 2 pantsHoles, f i z = x)
    {h : S ≃ₜ S} (hh : ∀ i, ∀ z ∈ holedDisc 2 pantsHoles, h (f i z) = g i z) :
    Marking.IsImage h M N ∧ h '' X.markedPoints = X.markedPoints := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := mapsTo_of_charts hf hg hx hh
  obtain ⟨k₁, k₂, k₃, k₄⟩ := mapsTo_of_charts (h := h.symm) hg hf (fun x => by
    obtain ⟨i, z, hz, e⟩ := hx (h.symm x)
    exact ⟨i, z, hz, by rw [← hh i z hz, e, h.apply_symm_apply]⟩)
    fun i z hz => by rw [← hh i z hz, h.symm_apply_apply]
  have hs : ∀ A : Set S, h '' (h.symm '' A) = A := fun A => by simp [image_image]
  have hp : ∀ {A B : Set S}, (∀ p ∈ A, h p ∈ B) → (∀ p ∈ B, h.symm p ∈ A) → h '' A = B :=
    fun hA hB => Subset.antisymm (image_subset_iff.2 hA) fun p hp =>
      ⟨h.symm p, hB p hp, h.apply_symm_apply p⟩
  exact ⟨⟨Subset.antisymm (fun c hc => ⟨_, k₁ c hc, hs c⟩) (image_subset_iff.2 h₁), (hp h₂ k₂).symm,
    Subset.antisymm (fun A hA => ⟨_, k₄ A hA, hs A⟩) (image_subset_iff.2 h₄)⟩, hp h₃ k₃⟩

/-- **The exchange.**  A homeomorphism carries each chart to its partner. -/
theorem IsGluing.exists_exchange [FiniteDimensional ℝ E] [TopologicalSpace ι] [DiscreteTopology ι]
    [Finite ι] {M : Marking X} (hf : IsGluing X M.curves (M.points ∪ X.markedPoints) σ f)
    (hs : ∀ i, M.IsStandardChart (f i)) :
    ∃ t : S ≃ₜ S, (∀ i, ∀ z ∈ holedDisc 2 pantsHoles, t (f i z) = f (σ i) z) ∧
      PreservesInside X.orientation X.orientation t ∧ t '' X.markedPoints = X.markedPoints ∧
        Marking.IsImage t M M := by
  have := X.t2Space
  have := X.compactSpace
  obtain ⟨t, ht⟩ := hf.exists_homeomorph hf.partner (T := Homeomorph.refl ℂ) (fun z => Iff.rfl)
    (Or.inl fun z _ => rfl)
  obtain ⟨h₁, h₂⟩ := isImage_of_charts hs (fun i => hs (σ i)) hf.exists_eq ht
  refine ⟨t, ht, hf.preservesInside fun i z hz => ((hs (σ i)).1.2.2.2.1 z hz).congr ?_, h₂, h₁⟩
  filter_upwards [(isOpen_openHoledDisc 2 pantsHoles).mem_nhds hz] with w hw
  exact (ht i w (openHoledDisc_subset 2 _ hw)).symm

/-- The lowest points of the outer circles go to marked points. -/
theorem outerPoint_mem {M : Marking X} {φ : ℂ → S} (hφ : M.IsStandardChart φ)
    (h : φ outerPoint ∈ I.boundary S) : φ outerPoint ∈ X.markedPoints :=
  (hφ.1.2.2.2.2.2 (by simp [PantsModel.vertices_eq])).resolve_left fun hp => by
    obtain ⟨c, hc, hpc⟩ := M.points_subset hp
    exact disjoint_left.1 (M.disjoint_boundary c hc) hpc h

end AdditionalLemmas.Lego
