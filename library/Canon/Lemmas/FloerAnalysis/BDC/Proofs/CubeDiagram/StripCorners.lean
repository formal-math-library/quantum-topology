/-
Corners of the model of a layout read in sheets.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.KeepSquareEdges
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.StripGerms
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.StripModelled

/-!
# Corners read in sheets

Near a crossing off the upper arcs a sheet over a strip is a chart of the surface of the model.
In coordinates of the strip in which the two curves are the axes it names the four darts there
with their regions.

## Main results

* `FloerAnalysis.BDC.StripLayout.IsModel.mem_circleUnion_iff`.
* `FloerAnalysis.BDC.StripLayout.IsModel.exists_corner`.
-/

open Set Filter Topology Manifold Manifold3 BranchedCover BranchedCover.BridgeModel

noncomputable section

namespace FloerAnalysis.BDC.StripLayout

open StripModel Canon.Floer.Heegaard Canon.Floer.Heegaard.CurveSystem
open _root_.Canon.Floer.Heegaard.Examples (E2)

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

variable {g : ℕ} {X : Type} {L : StripLayout g X} {Y : Type*} [TopologicalSpace Y]
  {π : Y → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {s : Fin 2 → C(L.data.upperOff, Y)} {α β : Fin g → Circle → Y} {H : PointedHeegaardDiagram}
  {ι : H.surface → Y}

namespace IsModel

variable (hM : L.IsModel π s α β H ι)
include hM

theorem card_eq : H.genus + H.numBasepoints - 1 = g := by
  rw [hM.genus_eq, hM.numBasepoints_eq, Nat.add_sub_cancel]

/-- The families of the model are those over the layout. -/
theorem mem_circleUnion_iff (a : Bool) (u : H.surface) :
    u ∈ (ownSystem H H.curves).circleUnion a ↔
      ι u ∈ ⋃ i, range ((bif a then α else β) i) := by
  simp only [circleUnion, mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨Fin.cast hM.card_eq i, ?_⟩
    cases a
    · rw [cond_false, ← hM.beta_eq i _ rfl]
      exact mem_image_of_mem ι hi
    · rw [cond_true, ← hM.alpha_eq i _ rfl]
      exact mem_image_of_mem ι hi
  · rintro ⟨i, hi⟩
    refine ⟨Fin.cast hM.card_eq.symm i, ?_⟩
    cases a
    · rw [cond_false, ← hM.beta_eq (Fin.cast hM.card_eq.symm i) i rfl] at hi
      exact hM.isEmbedding.injective.mem_set_image.1 hi
    · rw [cond_true, ← hM.alpha_eq (Fin.cast hM.card_eq.symm i) i rfl] at hi
      exact hM.isEmbedding.injective.mem_set_image.1 hi

theorem mem_crossings_iff (u : H.surface) : u ∈ (ownSystem H H.curves).crossings ↔
    ι u ∈ ⋃ i, range (α i) ∧ ι u ∈ ⋃ i, range (β i) := by
  rw [CurveSystem.mem_crossings_iff true, hM.mem_circleUnion_iff, hM.mem_circleUnion_iff]
  rfl

theorem mem_complement_iff (u : H.surface) : u ∈ (ownSystem H H.curves).complement ↔
    ι u ∉ ⋃ i, range (α i) ∧ ι u ∉ ⋃ i, range (β i) := by
  show ¬ (u ∈ (ownSystem H H.curves).circleUnion true ∨
    u ∈ (ownSystem H H.curves).circleUnion false) ↔ _
  rw [hM.mem_circleUnion_iff, hM.mem_circleUnion_iff, not_or]
  rfl

variable (hs : ∀ i y, π (s i y) = (y : Metric.sphere _ _)) (hne : ∀ y, s 0 y ≠ s 1 y) {x : X} {i : Fin 2} {z : ℂ}

include hs in
/-- A point of a sheet is in the surface of the model. -/
theorem exists_eq_onSheet (hz : z ∈ strip (L.turn x) (L.num x))
    (hu : z ∉ upperSet (L.turn x) (L.num x)) : ∃ u, ι u = L.onSheet s i x z := by
  refine hM.range_eq.ge ?_
  show π _ ∈ equator
  rw [L.proj_onSheet hs hz hu]
  exact equatorPoint_mem_equator _

variable [T2Space Y]

include hs hne in
/-- A sheet is a chart of the model in coordinates in which the curves are the axes. -/
theorem exists_sheetChart (hπ : IsDoubleBranchedCover π L.data.carrier)
    (hall : ∀ y, ∀ hy : π y ∈ L.data.upperOff, ∃ k, s k ⟨π y, hy⟩ = y) (Φ : ℂ ≃ₜ E2)
    (hΦ : Φ z = 0) (hz : |z.re| + |z.im| < 5) (hu : z ∉ upperSet (L.turn x) (L.num x))
    (hA : ∀ᶠ w in 𝓝 z, L.onSheet s i x w ∈ ⋃ a, range (α a) ↔ Φ w 1 = 0)
    (hB : ∀ᶠ w in 𝓝 z, L.onSheet s i x w ∈ ⋃ b, range (β b) ↔ Φ w 0 = 0) :
    ∃ c : OpenPartialHomeomorph H.surface E2, ∃ p,
      (ownSystem H H.curves).IsAxesChart c p ∧ p ∈ (ownSystem H H.curves).crossings ∧
      ι p = L.onSheet s i x z ∧
      ∀ᶠ w in 𝓝 z, ∃ u ∈ c.source, ι u = L.onSheet s i x w ∧ c u = Φ w := by
  obtain ⟨A, hev, hA', hzA⟩ := eventually_nhds_iff.1 <| (hA.and hB).and <|
    ((isOpen_lt (Complex.continuous_re.abs.add Complex.continuous_im.abs)
      continuous_const).eventually_mem hz).and (isClosed_upperSet.isOpen_compl.eventually_mem hu)
  have hAs : A ⊆ strip (L.turn x) (L.num x) := fun w hw => mem_strip_of_lt (hev w hw).2.1
  have hAu : ∀ w ∈ A, w ∉ upperSet (L.turn x) (L.num x) := fun w hw => (hev w hw).2.2
  choose ψ hψ using fun w : A => hM.exists_eq_onSheet hs (i := i) (hAs w.2) (hAu w w.2)
  have hψc : Continuous ψ := by
    refine hM.isEmbedding.continuous_iff.2 ?_
    have : ι ∘ ψ = fun w : A => L.onSheet s i x w := funext hψ
    rw [this]
    exact continuousOn_iff_continuous_domRestrict.1
      (L.continuousOn_onSheet_sdiff.mono fun w hw => ⟨hAs hw, hAu w hw⟩)
  have hψi : Function.Injective ψ := fun w w' e => Subtype.ext <|
    (L.place x).injective <| equatorPoint_injective <| by
      show L.stripPoint x w = L.stripPoint x w'
      rw [← L.proj_onSheet hs (hAs w.2) (hAu w w.2) (i := i),
        ← L.proj_onSheet hs (hAs w'.2) (hAu w' w'.2) (i := i), ← hψ, ← hψ, e]
  have hψo : IsOpenMap ψ := fun U hU => by
    obtain ⟨W, hW, hWeq⟩ := L.exists_isOpen_onSheet hs hne hπ hall (i := i)
      (hA'.isOpenMap_subtype_val U hU) (fun w ⟨v, _, hv⟩ => hAs (hv ▸ v.2))
      (disjoint_left.2 fun w ⟨v, _, hv⟩ => hAu w (hv ▸ v.2))
    convert hW.preimage hM.isEmbedding.continuous using 1
    ext u
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact (hWeq.le ⟨v, ⟨v, hv, rfl⟩, (hψ v).symm⟩).1
    · intro hu'
      obtain ⟨_, ⟨v, hv, rfl⟩, e⟩ :=
        hWeq.ge ⟨hu', (hM.range_eq.le (mem_range_self u) : π (ι u) ∈ equator)⟩
      exact ⟨v, hv, hM.isEmbedding.injective ((hψ v).trans e)⟩
  have hψe : IsOpenEmbedding ψ := .of_continuous_injective_isOpenMap hψc hψi hψo
  have : Nonempty A := ⟨⟨z, hzA⟩⟩
  let e := hψe.toOpenPartialHomeomorph ψ
  let v := TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe ⟨A, hA'⟩ this
  let c : OpenPartialHomeomorph H.surface E2 :=
    (e.symm.trans v).trans Φ.toOpenPartialHomeomorph
  have hsrc : c.source = range ψ := by
    ext u
    simp [c, e, v, IsOpenEmbedding.toOpenPartialHomeomorph]
  have hcψ : ∀ w : A, c (ψ w) = Φ w := fun w => by
    show Φ ((e.symm (e w) : A) : ℂ) = Φ w
    rw [e.left_inv (by simp [e])]
  have hax : (ownSystem H H.curves).IsAxesChart c (ψ ⟨z, hzA⟩) := by
    refine ⟨hsrc ▸ mem_range_self _, (hcψ _).trans hΦ, fun u hu a => ?_⟩
    obtain ⟨w, rfl⟩ := hsrc.le hu
    rw [hM.mem_circleUnion_iff, hψ, hcψ]
    cases a
    · rw [cond_false, (hev w w.2).1.2, (axisMap_false_apply _).2, neg_eq_zero]
    · rw [cond_true, (hev w w.2).1.1]
      simp [axisMap]
  have hp : ψ ⟨z, hzA⟩ ∈ (ownSystem H H.curves).crossings := by
    rw [hM.mem_crossings_iff, hψ, (hev z hzA).1.1, (hev z hzA).1.2, hΦ]
    simp
  refine ⟨c, _, hax, hp, hψ _, ?_⟩
  filter_upwards [hA'.eventually_mem hzA] with w hw
  exact ⟨ψ ⟨w, hw⟩, hsrc ▸ mem_range_self _, hψ _, hcψ _⟩

include hs hne in
/-- **The darts at a corner read in a sheet.** -/
theorem exists_corner (hπ : IsDoubleBranchedCover π L.data.carrier)
    (hall : ∀ y, ∀ hy : π y ∈ L.data.upperOff, ∃ k, s k ⟨π y, hy⟩ = y)
    (F : (ownSystem H H.curves).CurveFrame H.orientation) (Φ : ℂ ≃ₜ E2) (hΦ : Φ z = 0)
    (hz : |z.re| + |z.im| < 5) (hu : z ∉ upperSet (L.turn x) (L.num x))
    (hA : ∀ᶠ w in 𝓝 z, L.onSheet s i x w ∈ ⋃ a, range (α a) ↔ Φ w 1 = 0)
    (hB : ∀ᶠ w in 𝓝 z, L.onSheet s i x w ∈ ⋃ b, range (β b) ↔ Φ w 0 = 0) :
    ∃ D : Fin 4 → (ownSystem H H.curves).Dart,
      (∀ q, ι (D q).1 = L.onSheet s i x z) ∧
      (∀ d : (ownSystem H H.curves).Dart, ι d.1 = L.onSheet s i x z → d ∈ range D) ∧
      (∀ a q, D (flipSide a q) = (ownSystem H H.curves).flipDart a (D q)) ∧
      ∀ q, ∀ᶠ w in 𝓝 z, Φ w ∈ openQuadrant q → L.onSheet s i x w ∈
        ι '' (ownSystem H H.curves).regionSet (dartRegion F.isTransverse (D q)) := by
  obtain ⟨c, p, hax, hp, hιp, hev⟩ := hM.exists_sheetChart hs hne hπ hall Φ hΦ hz hu hA hB
  obtain ⟨D, -, hD, hflip, hquad, -⟩ := F.exists_cornerDarts hax hp
  refine ⟨D, fun q => (congrArg ι ((hD (D q)).2 (mem_range_self q))).trans hιp,
    fun d hd => (hD d).1 (hM.isEmbedding.injective (hd.trans hιp.symm)), hflip, fun q => ?_⟩
  have ht : Tendsto (fun w => c.symm (Φ w)) (𝓝 z) (𝓝 p) := by
    have h := c.continuousAt_symm (hax.2.1 ▸ c.map_source hax.1)
    rw [ContinuousAt, ← hax.2.1, c.left_inv hax.1, hax.2.1] at h
    exact h.comp (Φ.continuous.tendsto' z 0 hΦ)
  filter_upwards [hev, ht.eventually (hquad q)] with w ⟨u, hu, hιu, hcu⟩ h hq
  rw [← hcu, c.left_inv hu] at h
  exact ⟨u, h (by rwa [hcu]), hιu⟩

end IsModel

end FloerAnalysis.BDC.StripLayout

end
