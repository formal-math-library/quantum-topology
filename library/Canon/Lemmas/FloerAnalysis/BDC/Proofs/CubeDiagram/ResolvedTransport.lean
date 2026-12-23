/-
Resolved circles on the surface of an embedded diagram.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.CellModelExists
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.ResolvedCube

/-!
# Resolved circles of embedded diagrams

The resolutions of one code live on one surface, each a Heegaard diagram of another manifold by
an embedding of that surface.  Cells of a code and its circles may be read on the surface, and a
code read there is a code of the embedded diagram.

## Main results

* `FloerAnalysis.BDC.exists_cellModel_of_embedding`: cells on the surface of an embedded diagram.
* `FloerAnalysis.BDC.exists_isCarried_of_diagram`: lower circles with cells from a diagram.
* `FloerAnalysis.BDC.IsReadOff.isCellCode_of_embedding`: the code of the embedded diagram.
* `FloerAnalysis.BDC.IsResolution.image`: a resolution carried along an embedding.
-/

noncomputable section

open Set Function Metric Filter Topology HeegaardFloer
open scoped Topology

namespace FloerAnalysis.BDC

open Gadget
open CodeDarts (IsDartCode endColour)

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {m g : ℕ}
  {a b : Fin g × Circle → X} {w : X} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {circ : Fin m × Bool → Fin g} {P : Finset (Fin m × ZMod 4)} {pt : Fin m → X}
  {f : X → Y} {H₁ H₂ : Set Y} {a₀ b₀ : Fin g → Circle → Y}

omit [TopologicalSpace X] in
/-- Families of circles with the same circles cover the same set. -/
theorem range_eq_of_forall {q q' : Fin g × Circle → X}
    (h : ∀ i, range (fun u => q' (i, u)) = range fun u => q (i, u)) : range q' = range q := by
  ext x
  constructor <;> rintro ⟨⟨i, u⟩, rfl⟩
  · obtain ⟨v, hv⟩ := (h i).subset ⟨u, rfl⟩
    exact ⟨_, hv⟩
  · obtain ⟨v, hv⟩ := (h i).superset ⟨u, rfl⟩
    exact ⟨_, hv⟩

/-- A code read off circles is read off others with the same points. -/
theorem IsReadOff.congr {S : Set X} {c : Fin m → OpenPartialHomeomorph S ℂ}
    {a' b' : Fin g × Circle → X} (h : IsReadOff S a b w edge circ P pt c)
    (ha : ∀ i, range (fun u => a' (i, u)) = range fun u => a (i, u))
    (hb : ∀ i, range (fun u => b' (i, u)) = range fun u => b (i, u)) :
    IsReadOff S a' b' w edge circ P pt c := by
  have e₁ := range_eq_of_forall ha
  have e₂ := range_eq_of_forall hb
  refine ⟨?_, fun p => ?_, ?_, h.coherent, ?_, ?_, ?_, ?_⟩ <;> rw [e₁, e₂] at *
  · exact h.crossings
  · obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := h.circles p
    exact ⟨(ha _).superset ⟨u, hu⟩, (hb _).superset ⟨v, hv⟩⟩
  · exact h.chart
  · exact h.strips
  · exact h.base
  · exact h.disc
  · exact h.exists_corner

variable (hf : IsEmbedding f)

include hf

/-- The region of a corner in the image surface. -/
theorem cornerRegion_imageChart {S : Set X} (C : Set X)
    (c : Fin m → OpenPartialHomeomorph S ℂ) (d : Fin m × ZMod 4) :
    cornerRegion (f '' C) (fun p => Manifold3.imageChart hf (c p)) d =
      f '' cornerRegion C c d := by
  simp only [cornerRegion, Manifold3.imageChart_symm_apply]
  exact region_image hf S C _

/-- **A code read off a diagram is read off its image**, with the image charts. -/
theorem IsReadOff.image {S : Set X} {c : Fin m → OpenPartialHomeomorph S ℂ}
    (h : IsReadOff S a b w edge circ P pt c) :
    IsReadOff (f '' S) (f ∘ a) (f ∘ b) (f w) edge circ P (f ∘ pt)
      fun p => Manifold3.imageChart hf (c p) := by
  have eC : range (f ∘ a) ∪ range (f ∘ b) = f '' (range a ∪ range b) := by
    rw [range_comp, range_comp, image_union]
  have hoff : f '' S \ (range (f ∘ a) ∪ range (f ∘ b)) = f '' (S \ (range a ∪ range b)) := by
    rw [eC, image_sdiff hf.injective]
  have hreg : ∀ y, region (f '' S) (range (f ∘ a) ∪ range (f ∘ b)) (f y) =
      f '' region S (range a ∪ range b) y := fun y => by
    rw [eC]
    exact region_image hf S _ y
  refine ⟨⟨hf.injective.comp h.crossings.1, fun y => ?_⟩,
    fun p => ⟨(h.circles p).1.imp fun _ => congrArg f, (h.circles p).2.imp fun _ => congrArg f⟩,
    fun p => ?_, fun p q => ?_, fun d => ?_, ⟨?_, fun d => ?_⟩, fun d hd => ?_,
    fun y hy hw => ?_⟩
  · rw [range_comp, range_comp, range_comp, ← mem_inter_iff, ← image_inter hf.injective]
    exact iff_of_eq (congrArg (y ∈ f '' ·) (Set.ext h.crossings.2))
  · rw [range_comp, range_comp]
    exact (h.isCrossingChart p).imageChart hf
  · obtain ⟨k, hk, hmem, hends⟩ := h.coherent p q
    exact ⟨fun t z => f (k t z), hf.continuous.comp_continuousOn hk, fun t ht =>
      ⟨hf.injective.comp_injOn (hmem t ht).1, fun z hz => mem_image_of_mem f ((hmem t ht).2 hz)⟩,
      fun z hz => ⟨congrArg f (hends z hz).1, congrArg f (hends z hz).2⟩⟩
  · obtain ⟨h1, h2, H, hH, h00, h10, hmid, ⟨ε, hε, hst⟩, ⟨δ, hδ, hend⟩, hside⟩ := h.strips d
    refine ⟨h1, h2, fun t s => f (H t s), hf.continuous.comp_continuousOn hH, congrArg f h00,
      congrArg f h10, fun t ht => ⟨eC ▸ mem_image_of_mem f (hmid t ht).1, ?_⟩,
      ⟨ε, hε, fun t ht => (hst t ht).imp fun r hr => ⟨hr.1, congrArg f hr.2⟩⟩,
      ⟨δ, hδ, fun t ht => (hend t ht).imp fun r hr => ⟨hr.1, congrArg f hr.2⟩⟩,
      fun s hs => ⟨?_, ?_, fun t ht => hoff ▸ mem_image_of_mem f ((hside s hs).2.2 t ht)⟩⟩
    · rw [range_comp, hf.injective.mem_set_image]
      exact (hmid t ht).2
    all_goals rw [Manifold3.cornerSet_imageChart]
    exacts [mem_image_of_mem f (hside s hs).1, mem_image_of_mem f (hside s hs).2.1]
  · exact hoff ▸ mem_image_of_mem f h.base.1
  · rw [Manifold3.cornerSet_imageChart, hreg, image_subset_image_iff hf.injective]
    exact h.base.2 d
  · obtain ⟨y, hy, ⟨e⟩⟩ := h.disc d hd
    refine ⟨f y, ?_, ⟨?_⟩⟩
    · rw [Manifold3.cornerSet_imageChart, hreg]
      exact image_mono hy
    · rw [hreg]
      exact (hf.homeomorphImage _).symm.trans e
  · rw [hoff] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [hreg, hf.injective.mem_set_image] at hw
    obtain ⟨d, hd⟩ := h.exists_corner x hx hw
    exact ⟨d, by rw [Manifold3.cornerSet_imageChart, hreg]; exact image_mono hd⟩

/-- **The cells of the image.** -/
theorem CellModel.image {S : Set X} {c : Fin m → OpenPartialHomeomorph S ℂ}
    {arc : Fin m × ZMod 4 → ℝ → X} (C : CellModel S a b w edge circ P pt c arc) :
    CellModel (f '' S) (f ∘ a) (f ∘ b) (f w) edge circ P (f ∘ pt)
      (fun p => Manifold3.imageChart hf (c p)) fun d t => f (arc d t) := by
  have eC : range (f ∘ a) ∪ range (f ∘ b) = f '' (range a ∪ range b) := by
    rw [range_comp, range_comp, image_union]
  have hoff : f '' S \ (range (f ∘ a) ∪ range (f ∘ b)) = f '' (S \ (range a ∪ range b)) := by
    rw [eC, image_sdiff hf.injective]
  have hcorner : ∀ d, cornerRegion (range (f ∘ a) ∪ range (f ∘ b))
      (fun p => Manifold3.imageChart hf (c p)) d =
        f '' cornerRegion (range a ∪ range b) c d := fun d => by
    rw [eC]
    exact cornerRegion_imageChart hf _ c d
  have hnhds : ∀ {x : X} {p : Y → Prop}, (∀ᶠ y in 𝓝[S] x, p (f y)) →
      ∀ᶠ y in 𝓝[f '' S] f x, p y := fun {x p} hp => by
    rw [← hf.map_nhdsWithin_eq]
    exact eventually_map.2 hp
  refine
    { readOff := C.readOff.image hf
      subset := eC ▸ image_mono C.subset
      continuous_arc := fun d => hf.continuous.comp_continuousOn (C.continuous_arc d)
      arc_zero := fun d => congrArg f (C.arc_zero d)
      arc_edge := fun d t ht => congrArg f (C.arc_edge d t ht)
      injOn_arc := fun d => hf.injective.comp_injOn (C.injOn_arc d)
      disjoint_arc := fun d d' h1 h2 => ?_
      arc_mem := fun d t ht => ?_
      arc_notMem := fun d t ht => ?_
      cover := ?_
      start := fun d => ?_
      strip := fun d => ?_
      region_mem := fun y hy => ?_
      near_arc := fun d t ht => ?_
      face := fun d d' hd e => C.face d d' hd (hf.injective.image_injective ?_)
      cell := fun d hd hinj => ?_ }
  · rw [← image_image f (arc d), ← image_image f (arc d')]
    exact (disjoint_image_iff hf.injective).2 (C.disjoint_arc d d' h1 h2)
  · have := mem_image_of_mem f (C.arc_mem d t ht)
    cases hcol : endColour d <;> simpa [hcol, range_comp] using this
  · rw [range_comp, hf.injective.mem_set_image]
    exact C.arc_notMem d t ht
  · rw [eC, range_comp]
    refine (image_mono C.cover).trans ?_
    rw [image_union, image_iUnion]
    simp only [image_image, subset_rfl]
  · obtain ⟨ε, hε, h⟩ := C.start d
    exact ⟨ε, hε, fun t ht => (h t ht).imp fun r hr => ⟨hr.1, congrArg f hr.2⟩⟩
  · obtain ⟨H, hH, h0, hside⟩ := C.strip d
    refine ⟨fun t s => f (H t s), hf.continuous.comp_continuousOn hH,
      fun t ht => congrArg f (h0 t ht), fun s hs => ⟨?_, ?_, fun t ht =>
        hoff ▸ mem_image_of_mem f ((hside s hs).2.2 t ht)⟩⟩
    all_goals rw [Manifold3.cornerSet_imageChart]
    exacts [mem_image_of_mem f (hside s hs).1, mem_image_of_mem f (hside s hs).2.1]
  · rw [hoff] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [eC, region_image hf]
    refine hnhds ?_
    filter_upwards [C.region_mem x hx] with z hz using mem_image_of_mem f hz
  · refine hnhds ?_
    filter_upwards [C.near_arc d t ht] with z hz
    rw [hcorner, hcorner, eC]
    simpa only [hf.injective.mem_set_image] using hz
  · rwa [hcorner, hcorner] at e
  · obtain ⟨G, hG, hGi, hGb, hGr⟩ := C.cell d hd hinj
    refine ⟨f ∘ G, hf.continuous.comp_continuousOn hG, hf.injective.comp_injOn hGi, ?_,
      fun k hk t ht => congrArg f (hGr k hk t ht)⟩
    rw [image_comp, hGb, hcorner]

/-- **The resolution in the image.** -/
theorem IsResolution.image {S : Set X} {c : Fin m → OpenPartialHomeomorph S ℂ}
    {arc : Fin m × ZMod 4 → ℝ → X} {hc : IsDartCode edge circ} {o : Fin m × ZMod 4} {L k N : ℕ}
    {γ : ℝ → X} {t₀ t₁ : ℝ} (R : IsResolution S a b w P pt c arc hc o L k N γ t₀ t₁) :
    IsResolution (f '' S) (f ∘ a) (f ∘ b) (f w) P (f ∘ pt)
      (fun p => Manifold3.imageChart hf (c p)) (fun d t => f (arc d t)) hc o L k N
      (fun t => f (γ t)) t₀ t₁ := by
  refine
    { cells := R.cells.image hf, strip := R.strip, sat := R.sat
      continuousOn := hf.continuous.comp_continuousOn R.continuousOn
      injOn := hf.injective.comp_injOn R.injOn
      mem₀ := R.mem₀, mem₁ := R.mem₁
      zero := congrArg f R.zero, one := congrArg f R.one
      inner := fun t ht => ?_ }
  rw [show range (f ∘ a) ∪ range (f ∘ b) = f '' (range a ∪ range b) by
    rw [range_comp, range_comp, image_union], cornerRegion_imageChart hf]
  exact mem_image_of_mem f (R.inner t ht)

omit [TopologicalSpace X] [TopologicalSpace Y] hf in
/-- The part left out in the image. -/
theorem deletedPart_image {hc : IsDartCode edge circ} (o : Fin m × ZMod 4)
    (arc : Fin m × ZMod 4 → ℝ → X) (k : ℕ) (t₀ t₁ : ℝ) :
    deletedPart hc o (fun d t => f (arc d t)) k t₀ t₁ = f '' deletedPart hc o arc k t₀ t₁ := by
  simp only [deletedPart, image_union, image_iUnion, image_image]

variable (hrange : range f = H₁ ∩ H₂)

include hrange

/-- **Cells on the surface of an embedded diagram.** -/
theorem exists_cellModel_of_embedding [T2Space Y]
    (h : Manifold3.IsHeegaardDiagram g H₁ H₂ a₀ b₀)
    (ha : ∀ i, range (a₀ i) = f '' range fun u => a (i, u))
    (hb : ∀ i, range (b₀ i) = f '' range fun u => b (i, u))
    {c : Fin m → OpenPartialHomeomorph (univ : Set X) ℂ}
    (hR : IsReadOff (univ : Set X) a b w edge circ P pt c)
    (hmeet : ∀ e i, ∃ p, circ (p, e) = i) :
    ∃ arc, CellModel (univ : Set X) a b w edge circ P pt c arc := by
  have himage : ∀ {q : Fin g × Circle → X} {q₀ : Fin g → Circle → Y},
      (∀ i, range (q₀ i) = f '' range fun u => q (i, u)) → range (uncurry q₀) = f '' range q := by
    intro q q₀ hq
    ext y
    constructor
    · rintro ⟨⟨i, u⟩, rfl⟩
      obtain ⟨_, ⟨v, rfl⟩, hv⟩ := (hq i).subset ⟨u, rfl⟩
      exact ⟨_, ⟨_, rfl⟩, hv⟩
    · rintro ⟨_, ⟨⟨i, u⟩, rfl⟩, rfl⟩
      obtain ⟨v, hv⟩ := (hq i).superset ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨(i, v), hv⟩
  have eS : f '' (univ : Set X) = H₁ ∩ H₂ := image_univ.trans hrange
  obtain ⟨S, _, _, _, _, _, Q, j, hj, hjr, hcur, -⟩ := exists_curvePair h fun y hy => by
    rw [himage ha, himage hb, ← image_inter hf.injective] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨p, rfl⟩ := (hR.crossings.2 x).2 hx
    rw [himage ha, himage hb, ← eS]
    exact ⟨_, (hR.isCrossingChart p).imageChart hf⟩
  have hmem : ∀ s, j s ∈ range f := fun s => hrange ▸ hjr ▸ mem_range_self s
  choose j' hj' using hmem
  have hcomp : f ∘ j' = j := funext hj'
  have hj'e : IsEmbedding j' := by
    rw [← hf.of_comp_iff, hcomp]
    exact hj
  refine exists_cellModel_of_curvePair Q hj'e ?_ (fun e i => ?_) hR hmeet
  · refine image_injective.2 hf.injective ?_
    rw [← range_comp, hcomp, hjr, image_univ, hrange]
  · refine image_injective.2 hf.injective ?_
    rw [← range_comp, ← range_comp, show f ∘ j' ∘ Q.curve e i = j ∘ Q.curve e i by
      rw [← comp_assoc, hcomp], hcur]
    cases e
    exacts [ha i, hb i]

/-- **Lower circles with cells from a diagram**: their circles have the given ranges. -/
theorem exists_isCarried_of_diagram [T2Space Y]
    (h : Manifold3.IsHeegaardDiagram g H₁ H₂ a₀ b₀) {C : Fin g → Set X}
    (ha : ∀ i, range (a₀ i) = f '' C i)
    (hb : ∀ i, range (b₀ i) = f '' range fun u => b (i, u))
    {K : Set (Fin m)} (hK : ∀ p ∈ K, pt p ∈ C (circ (p, false))) :
    ∃ a' : Fin g × Circle → X, f ∘ a' = uncurry a₀ ∧
      IsCarried (univ : Set X) b w circ pt (⋃ i, C i) K a' := by
  choose a' ha' using fun q : Fin g × Circle =>
    image_subset_range f (C q.1) ((ha q.1).subset ⟨q.2, rfl⟩)
  have hC : ∀ i, range (fun u => a' (i, u)) = C i := fun i => by
    refine image_injective.2 hf.injective ?_
    rw [← range_comp, ← ha]
    exact congrArg range (funext fun u => ha' (i, u))
  refine ⟨a', funext ha', ?_, fun p hp => (hC _).superset (hK p hp), ?_⟩
  · ext x
    constructor
    · rintro ⟨⟨i, u⟩, rfl⟩
      exact mem_iUnion.2 ⟨i, (hC i).subset ⟨u, rfl⟩⟩
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      obtain ⟨u, hu⟩ := (hC i).superset hi
      exact ⟨(i, u), hu⟩
  · intro m' edge' circ' P' pt' c' hR hmeet
    exact exists_cellModel_of_embedding hf hrange h (fun i => by rw [hC i, ha i]) hb hR hmeet

/-- A code read on the surface is a code of the embedded diagram. -/
theorem IsReadOff.isCellCode_of_embedding {c : Fin m → OpenPartialHomeomorph (univ : Set X) ℂ}
    (hR : IsReadOff (univ : Set X) a b w edge circ P pt c)
    (ha : ∀ i, range (a₀ i) = f '' range fun u => a (i, u))
    (hb : ∀ i, range (b₀ i) = f '' range fun u => b (i, u)) :
    IsCellCode (H₁ ∩ H₂) (uncurry a₀) (uncurry b₀) (f w) edge circ P := by
  choose a' ha' using fun q : Fin g × Circle =>
    image_subset_range f _ ((ha q.1).subset ⟨q.2, rfl⟩)
  choose b' hb' using fun q : Fin g × Circle =>
    image_subset_range f _ ((hb q.1).subset ⟨q.2, rfl⟩)
  have h := ((hR.congr (a' := a') (b' := b') (fun i => ?_) fun i => ?_).isCellCode).image hf
  · rwa [image_univ, hrange, show f ∘ a' = uncurry a₀ from funext ha',
      show f ∘ b' = uncurry b₀ from funext hb'] at h
  all_goals refine image_injective.2 hf.injective ?_
  · rw [← range_comp, ← ha]
    exact congrArg range (funext fun u => ha' (i, u))
  · rw [← range_comp, ← hb]
    exact congrArg range (funext fun u => hb' (i, u))

end FloerAnalysis.BDC

end
