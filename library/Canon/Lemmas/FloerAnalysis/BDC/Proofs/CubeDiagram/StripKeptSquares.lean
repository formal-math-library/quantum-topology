/-
The kept squares of the model of a layout.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.BentCubeSystem
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.StripSquareCuts
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.StripSquareSites

/-!
# The kept squares of a layout

The sites of a layout make its squares squares to be kept, with crosscuts over the segments from
the bend of the smoothings to the inner ends of the gaps.

## Main results

* `FloerAnalysis.BDC.StripLayout.IsModel.exists_isBentCut`.
-/

open Set Filter Topology Manifold Manifold3 BranchedCover BranchedCover.BridgeModel Function

noncomputable section

namespace FloerAnalysis.BDC.StripLayout.IsModel

open StripModel Canon.Floer.Heegaard Canon.Floer.Heegaard.CurveSystem

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

attribute [local implicit_reducible] CurveFrame.toSquareMap

variable {g : ℕ} {X : Type} {L : StripLayout g X} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  {π : Y → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {root : X}
  {s : Fin 2 → C(L.data.upperOff, Y)} {α β : Fin g → Circle → Y} {H : PointedHeegaardDiagram}
  {ι : H.surface → Y}

omit [T2Space Y] in
/-- A circle which meets the other family has a crossing time. -/
theorem times_nonempty (hM : L.IsModel π s α β H ι)
    (hα : ∀ a, (range (α a) ∩ ⋃ b, range (β b)).Nonempty)
    (hβ : ∀ b, (range (β b) ∩ ⋃ a, range (α a)).Nonempty)
    (F : (ownSystem H H.curves).CurveFrame H.orientation) (b : Bool)
    (i : Fin (H.genus + H.numBasepoints - 1)) : (F.times b i).Nonempty := by
  obtain ⟨y, hy, hy'⟩ : ∃ y, y ∈ ι '' (ownSystem H H.curves).circle b i ∧
      y ∈ ⋃ c, range ((bif b then β else α) c) := by
    cases b
    · obtain ⟨y, h, h'⟩ := hβ (Fin.cast hM.card_eq i)
      exact ⟨y, (hM.beta_eq i _ rfl).ge h, h'⟩
    · obtain ⟨y, h, h'⟩ := hα (Fin.cast hM.card_eq i)
      exact ⟨y, (hM.alpha_eq i _ rfl).ge h, h'⟩
  obtain ⟨u, hu, rfl⟩ := hy
  rw [← F.range_core b i] at hu
  obtain ⟨t, rfl⟩ := hu
  refine ⟨t, (CurveSystem.mem_crossings_iff b).2 ⟨F.core_mem_circleUnion b i t, ?_⟩⟩
  rw [hM.mem_circleUnion_iff]
  cases b <;> exact hy'

/-- **The kept squares with bent cuts.** -/
theorem exists_isBentCut (hM : L.IsModel π s α β H ι)
    (hπ : IsDoubleBranchedCover π L.data.carrier)
    (hs : ∀ i y, π (s i y) = (y : Metric.sphere _ _)) (hne : ∀ y, s 0 y ≠ s 1 y)
    (hall : ∀ y, ∀ hy : π y ∈ L.data.upperOff, ∃ k, s k ⟨π y, hy⟩ = y)
    (hc : L.IsStripCircles π root s α β) (hover : L.IsOverLayout π root α β)
    (hα : ∀ a, (range (α a) ∩ ⋃ b, range (β b)).Nonempty)
    (hβ : ∀ b, (range (β b) ∩ ⋃ a, range (α a)).Nonempty)
    (hhand : ∀ (F : (ownSystem H H.curves).CurveFrame H.orientation) (x : X)
      (d : (ownSystem H H.curves).Dart),
      ι d.1 = L.onSheet s (parity (L.num x)) x ⟨0, -(2 / 5)⟩ →
      ι '' (ownSystem H H.curves).regionSet (dartRegion F.isTransverse d) ⊆ L.squareSet π s x →
      F.toSquareMap.parity d = true)
    {y : ℝ} (hy : y ∈ Ioo (-(2 / 5)) 0) : ∃ K : CutSquares H X, L.IsBentCut π ι K y := by
  obtain ⟨hαc, hβc, hαd, hβd, -⟩ := H.isCurveChange_self
  obtain ⟨F⟩ : Nonempty ((ownSystem H H.curves).CurveFrame H.orientation) :=
    exists_frame H.isTransverse hαc hβc hαd hβd
  obtain ⟨x, hx, h⟩ := hM.exists_hasSites hπ hs hne hall hc F
  choose a ha using L.exists_alpha_cross (π := π) (root := root) (α := α) (β := β) hover
  let circle : X → Fin (H.genus + H.numBasepoints - 1) := fun c => Fin.cast hM.card_eq.symm (a c)
  have hcirc : ∀ c, ι '' H.curves.alpha (circle c) = L.crossCircle π c := fun c =>
    (hM.alpha_eq _ (a c) rfl).trans (ha c)
  have hproj : ∀ c i, π (L.sitePoint π s c i) = L.stripPoint c (sitePlace i) :=
    L.proj_sitePoint hπ hs
  have hcross : ∀ c, L.sitePoint π s c 0 ∈ L.crossCircle π c := fun c => by
    rw [crossCircle, mem_preimage, hproj]
    exact mem_image_of_mem _ (mem_lowerArc_cross.2 (by simp [sitePlace]; norm_num))
  have hinj : Injective circle := fun c c' e => by
    have e' : L.sitePoint π s c 0 ∈ L.crossCircle π c' := by
      rw [← hcirc, ← e, hcirc]
      exact hcross c
    rw [crossCircle, mem_preimage, hproj] at e'
    obtain ⟨z, hz, he⟩ := e'
    exact (L.place_inj (mem_strip_of_lt (by simp [sitePlace]; norm_num))
      (lowerArc_subset_strip _ hz) (equatorPoint_injective he.symm)).1
  have hpos : ∀ c : X, 0 < H.genus + H.numBasepoints - 1 := fun c => (circle c).pos
  choose disc cut hdisc hopen hcutc hcuti hinner himage hcut₀ hcut₁ using fun c =>
    hM.exists_disc_cut hπ hs hne hall F (hx c).2 hy
  have hsB : ∀ c, ι (F.edgeStep false (x c)).1 = L.sitePoint π s c 2 := fun c => h.pt_sB c
  have hends := fun c => And.intro
    (hM.mem_edgeArc_first hπ hs hne hall hc F (hx c).1 (h.pt_sA c) hy (hcut₀ c))
    (hM.mem_edgeArc_second hπ hs hne hall hc F (hsB c) (h.pt_sA_sB c) hy (hcut₁ c))
  have hoff : ∀ c, (⟨0, y⟩ : ℂ) ∈ L.offSet c := fun c =>
    L.axisPoint_mem_offSet c ⟨by linarith [hy.1], by linarith [hy.2]⟩ hy.2.ne
  refine ⟨{
    frame := F
    times_nonempty := hM.times_nonempty hα hβ F
    pos := hpos root
    faces := {d | ∃ c, dartRegion F.isTransverse d = dartRegion F.isTransverse (x c) ∨
      dartRegion F.isTransverse d =
        dartRegion F.isTransverse (F.toSquareMap.fA (F.toSquareMap.sB (x c)))}
    faces_closed := fun b d hd => by
      obtain ⟨c, hc'⟩ := hd
      exact ⟨c, by rwa [CurveFrame.dartRegion_edgeStep]⟩
    canFingerAround := fun d d' hR hne' => by
      obtain ⟨h1, ⟨e, he, he'⟩, e₁, he₁, he₁'⟩ := h.canFingerAround hR
        fun e => hne' (CurveFrame.sameFace_toSquareMap_iff_sameFace.1 e)
      refine ⟨h1, fun b => ?_⟩
      cases b
      exacts [⟨e₁, CurveFrame.sameFace_toSquareMap_iff_sameFace.1 he₁, he₁'⟩,
        ⟨e, CurveFrame.sameFace_toSquareMap_iff_sameFace.1 he, he'⟩]
    corner := x
    corner_mem := fun c => ⟨c, Or.inl rfl⟩
    square := fun c => ⟨h.not_marked c, h.half_eq c⟩
    marked_rungs := fun c => ⟨h.marked_first c, h.marked_last c⟩
    sheltered := fun c w hw => (h.sheltered c hw).imp id fun hh => ⟨⟨c, Or.inr hh.1⟩, hh.2⟩
    rung_ends := fun c d hd => by
      have key : ∀ {e e' : (ownSystem H H.curves).Dart} {i i' : Fin 8},
          ι e.1 = L.sitePoint π s c i → ι e'.1 = L.sitePoint π s c i' → i ≠ i' → e.1 ≠ e'.1 :=
        fun e₁ e₂ hii e => h.p_ne c hii (e₁.symm.trans ((congrArg (fun u => ι u.1) e).trans e₂))
      rcases hd with rfl | rfl
      · exact ⟨key (hx c).1 (hsB c) (by decide), key (h.pt_sB_across c) (hsB c) (by decide)⟩
      · exact ⟨key (h.pt_sA c) (h.pt_sB_sA c) (by decide),
          key (h.pt_sB_across_last c) (h.pt_sB_sA c) (by decide)⟩
    corners_ne := fun c =>
      ⟨fun e => h.p_ne c (show (2 : Fin 8) ≠ 1 by decide)
          ((hsB c).symm.trans ((congrArg (fun u => ι u.1) e).trans (h.pt_sA c))),
        fun e => h.p_ne c (show (0 : Fin 8) ≠ 3 by decide)
          ((hx c).1.symm.trans ((congrArg (fun u => ι u.1) e).trans (h.pt_sB_sA c)))⟩
    parallel := fun c => by
      obtain ⟨i, t, τ, v, hd⟩ := F.exists_dartAt true (F.edgeStep false (x c))
      obtain ⟨t', hd'⟩ := CurveFrame.exists_dartAt_walk hd 3
      refine ⟨i, t', t, τ, v, ?_, hd⟩
      convert hd' using 1
      exact (h.walk_eq c).symm
    numBasepoints_eq := hM.numBasepoints_eq
    parity_corner := fun c => hhand F c (x c)
      ((hx c).1.trans ((L.sitePoint_of_ne π s (by decide)).trans rfl)) (hx c).2.le
    circle := circle
    circle_injective := hinj
    corner_mem_circle := fun c => by
      have := (hx c).1 ▸ hcross c
      rw [← hcirc] at this
      exact hM.isEmbedding.injective.mem_set_image.1 this
    disc := disc
    disc_isEmbedding := hdisc
    disc_open := hopen
    cut := cut
    cut_continuousOn := hcutc
    cut_injOn := hcuti
    cut_zero := fun c => (hends c).1
    cut_one := fun c => (hends c).2
    cut_inner := hinner }, ?_⟩
  exact
    { height := hy
      corner := fun c => ⟨-(2 / 5), ⟨by norm_num, hy.1⟩, by rw [(hx c).1, hproj]; rfl⟩
      across := fun c => ⟨7 / 20, ⟨by linarith [hy.2], by norm_num⟩, by
        rw [hsB c, hproj]; rfl⟩
      cut_zero := fun c => by rw [hcut₀, L.pi_onSheet hs _ (hoff c)]
      cut_one := fun c => by rw [hcut₁, L.pi_onSheet hs _ (hoff c)]
      cut_image := fun c => himage c }

end FloerAnalysis.BDC.StripLayout.IsModel

end
