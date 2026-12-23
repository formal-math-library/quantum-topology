/-
The map of the model of a layout has sites at the crossings.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.StripSquareCrossings
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.StripSquareEnds

/-!
# The sites of a layout

In the model of a layout the named crossings, the square at each crossing and the square across its
side form sites: the edges end where the pieces of circles say, the regions have no other corners,
and the quadrants beside the square are marked.

## Main results

* `FloerAnalysis.BDC.StripLayout.IsModel.exists_hasSites`.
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
  {ι : H.surface → Y} (hM : L.IsModel π s α β H ι)
  (hπ : IsDoubleBranchedCover π L.data.carrier)
  (hs : ∀ i y, π (s i y) = (y : Metric.sphere _ _)) (hne : ∀ y, s 0 y ≠ s 1 y)
  (hall : ∀ y, ∀ hy : π y ∈ L.data.upperOff, ∃ k, s k ⟨π y, hy⟩ = y)
  (hc : L.IsStripCircles π root s α β)
  (F : (ownSystem H H.curves).CurveFrame H.orientation)

omit [T2Space Y] in
include hM in
theorem mem_closure_image_regionSet (d : (ownSystem H H.curves).Dart) :
    ι d.1 ∈ closure (ι '' (ownSystem H H.curves).regionSet (dartRegion F.isTransverse d)) :=
  image_closure_subset_closure_image hM.isEmbedding.continuous
    (mem_image_of_mem ι (mem_closure_regionSet_dartRegion F.isTransverse d))

include hM hπ hs hne hall hc

/-- The dart across the side of the dart of the square at the third corner is in the square across
the side. -/
theorem image_regionSet_across (x : X) {d : (ownSystem H H.curves).Dart}
    (hd : ι d.1 = L.sitePoint π s x 2)
    (hreg : ι '' (ownSystem H H.curves).regionSet (dartRegion F.isTransverse d) =
      L.squareSet π s x) :
    ι '' (ownSystem H H.curves).regionSet
        (dartRegion F.isTransverse ((ownSystem H H.curves).flipDart true d)) =
      L.sideSet π s x := by
  obtain ⟨D, -, hflip, hquad, -, huniq⟩ :=
    hM.exists_squareDart hπ hs hne hall hc F x (k := 2) (by norm_num)
  obtain rfl := huniq d hd hreg
  rw [← hflip, show flipSide true (squareQuadrant 2) = sideQuadrant 2 by decide]
  obtain ⟨w, hq, hw, hwin⟩ := ((frequently_openQuadrant (cornerMap 2) (cornerMap_sitePlace 2)
    (sideQuadrant 2)).and_eventually ((hquad (sideQuadrant 2)).and
      (eventually_mem_set.2 (cornerWindow_mem_nhds 2)))).exists
  obtain ⟨u, hu, hue⟩ := hw hq
  exact hM.image_regionSet_eq (L.sideSet_subset_off hs hne hc)
    (L.isPreconnected_sideSet hs hne hall hπ x) (L.exists_isOpen_sideSet hs hne hall hπ x)
    (L.closure_sideSet_inter_subset hs hne hall hc hπ) hu
    (hue ▸ (L.sideSet_near_corner hs hne x (k := 2) (by norm_num) hwin).1 hq)

/-- **The sites.** -/
theorem exists_hasSites : ∃ x : X → (ownSystem H H.curves).Dart,
    (∀ c, ι (x c).1 = L.sitePoint π s c 0 ∧
      ι '' (ownSystem H H.curves).regionSet (dartRegion F.isTransverse (x c)) =
        L.squareSet π s c) ∧
    F.toSquareMap.HasSites (fun d => ι d.1) (fun d => dartRegion F.isTransverse d)
      (L.sitePoint π s) x := by
  have hex : ∀ c, ∃ d : (ownSystem H H.curves).Dart, ι d.1 = L.sitePoint π s c 0 ∧
      ι '' (ownSystem H H.curves).regionSet (dartRegion F.isTransverse d) =
        L.squareSet π s c := fun c => by
    obtain ⟨D, hD, -, -, hreg, -⟩ :=
      hM.exists_squareDart hπ hs hne hall hc F c (k := 0) (by norm_num)
    exact ⟨_, hD _, hreg⟩
  choose x hx hxR using hex
  refine ⟨x, fun c => ⟨hx c, hxR c⟩, ?_⟩
  have hinj := L.sitePoint_injective hπ hs
  have hsite : ∀ {c} {i j : Fin 8}, L.sitePoint π s c i = L.sitePoint π s c j → i = j :=
    fun {c i j} h => congrArg Prod.snd (hinj (a₁ := (c, i)) (a₂ := (c, j)) h)
  have hA : ∀ c (i j j' : Fin 8), j ≠ i → j' ≠ i → j ≠ j' →
      (∀ k, k = j ∨ k = j' →
        ((i, k) ∈ [((0 : Fin 8), (1 : Fin 8)), (0, 6), (2, 3), (2, 7), (3, 6), (1, 7)] ∨
          (k, i) ∈ [((0 : Fin 8), (1 : Fin 8)), (0, 6), (2, 3), (2, 7), (3, 6), (1, 7)])) →
      SquareMap.HasEnds (M := F.toSquareMap) (fun d => ι d.1) F.toSquareMap.sA F.toSquareMap.fB
        (L.sitePoint π s c i) (L.sitePoint π s c j) (L.sitePoint π s c j') :=
    fun c i j j' h1 h2 h3 hp d hd =>
    hM.hasEnds_of_pieces hπ hs hc F (a := true) h1 h2 h3 (fun k hk => by
      rcases hp k hk with h | h
      · exact L.exists_alphaPiece hπ hs hne hall hc c h
      · obtain ⟨P, q1, q2, q3, q4, q5⟩ := L.exists_alphaPiece hπ hs hne hall hc c h
        exact ⟨P, q1, q2, q3, q5, q4⟩) d hd
  have hB : ∀ c (i j j' : Fin 8), j ≠ i → j' ≠ i → j ≠ j' →
      (∀ k, k = j ∨ k = j' →
        ((i, k) ∈ [((0 : Fin 8), (2 : Fin 8)), (0, 4), (2, 4), (1, 3), (1, 7)] ∨
          (k, i) ∈ [((0 : Fin 8), (2 : Fin 8)), (0, 4), (2, 4), (1, 3), (1, 7)])) →
      SquareMap.HasEnds (M := F.toSquareMap) (fun d => ι d.1) F.toSquareMap.sB F.toSquareMap.fA
        (L.sitePoint π s c i) (L.sitePoint π s c j) (L.sitePoint π s c j') :=
    fun c i j j' h1 h2 h3 hp d hd =>
    hM.hasEnds_of_pieces hπ hs hc F (a := false) h1 h2 h3 (fun k hk => by
      rcases hp k hk with h | h
      · exact L.exists_betaPiece hs hc c h
      · obtain ⟨P, q1, q2, q3, q4, q5⟩ := L.exists_betaPiece hs hc c h
        exact ⟨P, q1, q2, q3, q5, q4⟩) d hd
  have hsquare : ∀ c (d : (ownSystem H H.curves).Dart),
      dartRegion F.isTransverse d = dartRegion F.isTransverse (x c) →
      ι '' (ownSystem H H.curves).regionSet (dartRegion F.isTransverse d) = L.squareSet π s c ∧
        ∃ i : Fin 8, i < 4 ∧ ι d.1 = L.sitePoint π s c i := fun c d hd => by
    have hR : ι '' (ownSystem H H.curves).regionSet (dartRegion F.isTransverse d) =
        L.squareSet π s c := hd ▸ hxR c
    obtain ⟨h1, h2⟩ := (hM.mem_crossings_iff d.1).1 d.1.2
    exact ⟨hR, L.exists_sitePoint_of_mem_closure_squareSet hc hπ hs
      (hR ▸ hM.mem_closure_image_regionSet F d) h1 h2⟩
  have hclose : ∀ c (d : (ownSystem H H.curves).Dart) (i j : Fin 8),
      dartRegion F.isTransverse d = dartRegion F.isTransverse (x c) → ¬ j < 4 →
      ι d.1 = L.sitePoint π s c i ∨ ι d.1 = L.sitePoint π s c j →
      ι d.1 = L.sitePoint π s c i := fun c d i j hd hj h => by
    refine h.resolve_right fun e => ?_
    obtain ⟨-, k, hk, hk'⟩ := hsquare c d hd
    exact hj (hsite (e.symm.trans hk') ▸ hk)
  have hsA : ∀ c, ι (F.edgeStep true (x c)).1 = L.sitePoint π s c 1 := fun c =>
    hclose c _ 1 6 (CurveFrame.dartRegion_edgeStep true _) (by decide)
      ((hA c 0 1 6 (by decide) (by decide) (by decide) (by decide) _ (hx c)).imp And.left And.left)
  have hsB : ∀ c, ι (F.edgeStep false (x c)).1 = L.sitePoint π s c 2 := fun c =>
    hclose c _ 2 4 (CurveFrame.dartRegion_edgeStep false _) (by decide)
      ((hB c 0 2 4 (by decide) (by decide) (by decide) (by decide) _ (hx c)).imp And.left And.left)
  have hY : ∀ c, ι '' (ownSystem H H.curves).regionSet (dartRegion F.isTransverse
      ((ownSystem H H.curves).flipDart true (F.edgeStep false (x c)))) = L.sideSet π s c :=
    fun c => hM.image_regionSet_across hπ hs hne hall hc F c (hsB c)
      (hsquare c _ (CurveFrame.dartRegion_edgeStep false _)).1
  have hside : ∀ c (d : (ownSystem H H.curves).Dart), dartRegion F.isTransverse d =
      dartRegion F.isTransverse
        ((ownSystem H H.curves).flipDart true (F.edgeStep false (x c))) →
      ι '' (ownSystem H H.curves).regionSet (dartRegion F.isTransverse d) = L.sideSet π s c ∧
        ∃ i : Fin 8, 2 ≤ i ∧ i < 6 ∧ ι d.1 = L.sitePoint π s c i := fun c d hd => by
    have hR : ι '' (ownSystem H H.curves).regionSet (dartRegion F.isTransverse d) =
        L.sideSet π s c := hd ▸ hY c
    obtain ⟨h1, h2⟩ := (hM.mem_crossings_iff d.1).1 d.1.2
    exact ⟨hR, L.exists_sitePoint_of_mem_closure_sideSet hc hπ hs hne hall
      (hR ▸ hM.mem_closure_image_regionSet F d) h1 h2⟩
  exact
    { pt_fA := fun d => rfl
      pt_fB := fun d => rfl
      pt_cases := fun d d' h => by
        have hj : ∀ q j : Fin 4, j = q ∨ j = flipSide true q ∨ j = flipSide false q ∨
            j = flipSide true (flipSide false q) := by decide
        obtain ⟨p', j⟩ := d'
        obtain rfl : p' = d.1 := Subtype.ext (hM.isEmbedding.injective h)
        rcases hj d.2 j with rfl | rfl | rfl | rfl
        exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)),
          Or.inr (Or.inr (Or.inr rfl))]
      reg_sA := fun d => CurveFrame.dartRegion_edgeStep true d
      reg_sB := fun d => CurveFrame.dartRegion_edgeStep false d
      inj := hinj
      pt_corner := hx
      alpha₀ := fun c => hA c 0 1 6 (by decide) (by decide) (by decide) (by decide)
      alpha₁ := fun c => hA c 1 0 7 (by decide) (by decide) (by decide) (by decide)
      alpha₂ := fun c => hA c 2 3 7 (by decide) (by decide) (by decide) (by decide)
      alpha₃ := fun c => hA c 3 2 6 (by decide) (by decide) (by decide) (by decide)
      beta₀ := fun c => hB c 0 2 4 (by decide) (by decide) (by decide) (by decide)
      beta₁ := fun c => hB c 1 3 7 (by decide) (by decide) (by decide) (by decide)
      beta₂ := fun c => hB c 2 0 4 (by decide) (by decide) (by decide) (by decide)
      square := fun c d hd => (hsquare c d hd).2
      square_unique := fun c d d' hd hd' e => by
        obtain ⟨hR, i, hi, he⟩ := hsquare c d hd
        obtain ⟨k, rfl⟩ : ∃ k : Fin 6, k.castLE (by norm_num) = i :=
          ⟨⟨i, by omega⟩, rfl⟩
        obtain ⟨D, -, -, -, -, huniq⟩ :=
          hM.exists_squareDart hπ hs hne hall hc F c (k := k) hi
        exact (huniq d he hR).trans (huniq d' (e.symm.trans he) (hsquare c d' hd').1).symm
      across := fun c d hd => (hside c d hd).2
      across_unique := fun c d d' hd hd' e => by
        obtain ⟨hR, i, hi, hi', he⟩ := hside c d hd
        obtain ⟨k, rfl⟩ : ∃ k : Fin 6, k.castLE (by norm_num) = i :=
          ⟨⟨i, by omega⟩, rfl⟩
        obtain ⟨D, -, -, -, -, huniq⟩ :=
          hM.exists_sideDart hπ hs hne hall hc F c (k := k) hi
        exact (huniq d he hR).trans (huniq d' (e.symm.trans he) (hside c d' hd').1).symm
      not_marked := fun c => by
        rintro ⟨l, hl⟩
        induction l using Fin.addCases with
        | left l =>
          simp only [ownSystem, CurveSystem.addBases, CurveSystem.base_triple,
            Fin.append_left] at hl
          exact L.pole_notMem_squareSet hs (hM.base_eq l ▸ hxR c ▸ mem_image_of_mem ι hl)
        | right l => exact l.elim0
      marked_first := fun c =>
        (hM.marked_beside_first hπ hs hne hall hc F (hxR c) (hx c)).2
      marked_last := fun c =>
        hM.marked_beside_last hπ hs hne hall hc F (hsquare c _ (CurveFrame.dartRegion_edgeStep true _)).1
          (hsA c)
      marked_side := fun c =>
        (hM.marked_beside_first hπ hs hne hall hc F (hxR c) (hx c)).1 }

end FloerAnalysis.BDC.StripLayout.IsModel

end
