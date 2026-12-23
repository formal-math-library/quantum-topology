/-
The standard marking of a bracketing in a parametrised surface.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.ChartMarking
import Canon.Lemmas.BordismPresentation.GenusZero.ModelBoundary
import Canon.Lemmas.BordismPresentation.GenusZero.ModelHomeo
import Canon.Lemmas.BordismPresentation.GenusZero.Param
import Canon.Lemmas.BordismPresentation.GenusZero.TreeGeometry
import Canon.Lemmas.Surface.PreservesOrientation

/-!
# The marking of a bracketing

In a parametrisation of an e-surface by the model disc every bracketing of the holes gives a
standard marking: its curves are the images of the circles of its nodes, and the charts are the
node maps followed by the parametrisation.

## Main results

* `BordismPresentation.GenusZero.exists_isTreeMarking`: the marking exists and is standard.
* `BordismPresentation.GenusZero.IsTreeMarking.isStandardChart_nodeMap`: its charts.
-/

open scoped Manifold ContDiff
open Metric Set Surface

noncomputable section

namespace BordismPresentation.GenusZero

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : ESurface I S} {k : ℕ} {Φ : ℂ → S} {t : Bracketing Unit} {x : ℕ × ℕ × ℕ}

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- The closed node goes into the surface continuously and injectively. -/
private theorem mapsTo_nodeMap (ht : size t = k) (hx : x ∈ pieces 0 t) :
    MapsTo (nodeMap k x.1 x.2.1 x.2.2) (Planar.holedDisc 2 Planar.pantsHoles) (modelDisc k) :=
  fun _ hz => nodeClosure_subset_modelDisc ht hx
    ((nodeMap_mem_nodeClosure (mem_pieces hx).1 (mem_pieces hx).2.1).2 hz)

omit [FiniteDimensional ℝ E] in
/-- A parametrisation carries open subsets of the closed model to open sets. -/
theorem IsParam.isOpen_image (hΦ : IsParam X k Φ) {U : Set ℂ} (hU : IsOpen U)
    (hsub : U ⊆ modelDisc k) : IsOpen (Φ '' U) := by
  have h : Φ '' U = (Φ '' (modelDisc k \ U))ᶜ := by
    rw [hΦ.injOn.image_sdiff, hΦ.image_eq, inter_eq_right.2 hsub, ← compl_eq_univ_sdiff,
      compl_compl]
  rw [h]
  exact ((isCompact_modelDisc.diff hU).image_of_continuousOn
    (hΦ.continuousOn.mono sdiff_subset)).isClosed.isOpen_compl

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- An image of a part of the model meets an image of another only over a common point. -/
private theorem exists_mem_of_apply_mem (hΦ : IsParam X k Φ) {A : Set ℂ} (hA : A ⊆ modelDisc k)
    {z : ℂ} (hz : z ∈ modelDisc k) (h : Φ z ∈ Φ '' A) : z ∈ A := by
  obtain ⟨w, hw, e⟩ := h
  exact hΦ.injOn (hA hw) hz e ▸ hw

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- Off the boundary and the curves of a bracketing are exactly the images of its open nodes. -/
theorem IsParam.region_eq (hΦ : IsParam X k Φ) (ht : size t = k) (hk : 2 ≤ k) :
    (I.boundary S ∪ ⋃₀ ((fun C => Φ '' C) '' treeCircles t))ᶜ =
      ⋃ x ∈ {x | x ∈ pieces 0 t}, Φ '' nodeRegion k x := by
  subst ht
  ext p
  obtain ⟨z, hz, rfl⟩ : p ∈ Φ '' modelDisc (size t) := hΦ.image_eq.symm ▸ mem_univ p
  simp only [mem_compl_iff, mem_union, mem_sUnion, mem_image, exists_exists_and_eq_and,
    mem_iUnion, mem_ofPred_eq, exists_prop, not_or, not_exists, not_and]
  rw [hΦ.apply_mem_boundary_iff hk hz, not_not]
  constructor
  · rintro ⟨hzr, hcirc⟩
    obtain ⟨y, hy, hzy⟩ := exists_mem_nodeRegion (t := t) (s := 0) (k := size t)
      (by simpa [nodeCentre_self] using hzr.1)
      (fun i _ hi h => hzr.2 (mem_iUnion₂.2 ⟨_, mem_holeCentres.2 ⟨i, by simpa using hi, rfl⟩, by
        rwa [holeCentre_eq_nodeCentre, ← nodeRadius_one]⟩))
      fun y hy h => hcirc _ (mem_image_of_mem _ hy) z h rfl
    exact ⟨y, hy, z, hzy, rfl⟩
  · rintro ⟨y, hy, h⟩
    have hzy := exists_mem_of_apply_mem hΦ
      ((nodeRegion_subset_modelRegion rfl hy).trans modelRegion_subset_modelDisc) hz h
    refine ⟨nodeRegion_subset_modelRegion rfl hy hzy, fun C hC w hw e => ?_⟩
    obtain ⟨y', hy', rfl⟩ := hC
    have hwz : w = z := hΦ.injOn (modelRegion_subset_modelDisc
      (nodeCircle_subset_modelRegion rfl hy' hw)) hz e
    exact disjoint_left.1 (disjoint_nodeCircle_nodeRegion (List.mem_of_mem_tail hy') hy) hw
      (hwz ▸ hzy)

omit [FiniteDimensional ℝ E] in
/-- The image of an open node is a piece of the surface cut along the curves of the
bracketing. -/
theorem IsParam.isCutComponent_node (hΦ : IsParam X k Φ) (ht : size t = k) (hk : 2 ≤ k)
    (hx : x ∈ pieces 0 t) :
    IsCutComponent I ((fun C => Φ '' C) '' treeCircles t) (Φ '' nodeRegion k x) := by
  obtain ⟨hp, hq, -, -⟩ := mem_pieces hx
  have hsub : ∀ y ∈ pieces 0 t, nodeRegion k y ⊆ modelDisc k := fun y hy =>
    (nodeRegion_subset_modelRegion ht hy).trans modelRegion_subset_modelDisc
  have hconn : IsPreconnected (Φ '' nodeRegion k x) := by
    refine IsPreconnected.image ?_ Φ (hΦ.continuousOn.mono (hsub x hx))
    rw [← image_nodeMap_open hp hq]
    exact (PantsModel.inner_eq ▸ PantsModel.isPreconnected_inner).image _
      (nodeMap k x.1 x.2.1 x.2.2).continuous.continuousOn
  have hne : (0 : ℂ) ∈ Planar.openHoledDisc 2 Planar.pantsHoles := by
    rw [Planar.mem_openHoledDisc_pants]
    norm_num
  set p := Φ (nodeMap k x.1 x.2.1 x.2.2 0) with hp'
  have hpU : p ∈ Φ '' nodeRegion k x :=
    mem_image_of_mem _ ((nodeMap_mem_nodeRegion hp hq).2 hne)
  have hUG : Φ '' nodeRegion k x ⊆ ⋃ y ∈ {y | y ∈ pieces 0 t}, Φ '' nodeRegion k y :=
    subset_biUnion_of_mem (u := fun y => Φ '' nodeRegion k y) hx
  refine ⟨p, (hΦ.region_eq ht hk).symm ▸ hUG hpU, ?_⟩
  rw [hΦ.region_eq ht hk]
  refine subset_antisymm (hconn.subset_connectedComponentIn hpU hUG) ?_
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union
    (v := ⋃ y ∈ {y | y ∈ pieces 0 t ∧ y ≠ x}, Φ '' nodeRegion k y)
    (hΦ.isOpen_image (isOpen_nodeRegion k x) (hsub x hx))
    (isOpen_biUnion fun y hy => hΦ.isOpen_image (isOpen_nodeRegion k y) (hsub y hy.1)) ?_ ?_
    ⟨p, mem_connectedComponentIn (hUG hpU), hpU⟩
  · simp only [disjoint_left, mem_iUnion₂, mem_ofPred_eq]
    rintro _ ⟨z, hz, rfl⟩ ⟨y, ⟨hy, hyx⟩, h⟩
    exact hyx (eq_of_mem_nodeRegion hy hx
      (exists_mem_of_apply_mem hΦ (hsub y hy) (hsub x hx hz) h) hz)
  · refine (connectedComponentIn_subset _ _).trans (iUnion₂_subset fun y hy => ?_)
    rcases eq_or_ne y x with rfl | hyx
    · exact subset_union_left
    · exact subset_union_of_subset_right (subset_biUnion_of_mem (u := fun y => Φ '' nodeRegion k y)
        (show y ∈ {y | y ∈ pieces 0 t ∧ y ≠ x} from ⟨hy, hyx⟩)) _

omit [FiniteDimensional ℝ E] in
/-- The node map of a node, read in the parametrisation, is a chart of its piece. -/
theorem IsParam.isPieceChart_node (hΦ : IsParam X k Φ) (ht : size t = k) (hk : 2 ≤ k)
    (hx : x ∈ pieces 0 t) :
    IsPieceChart X ((fun C => Φ '' C) '' treeCircles t) (Φ '' treePoints t ∪ X.markedPoints) 2
      Planar.pantsHoles (Φ ∘ nodeMap k x.1 x.2.1 x.2.2) := by
  obtain ⟨hp, hq, -, he⟩ := mem_pieces hx
  set n := nodeMap k x.1 x.2.1 x.2.2 with hn
  have hmaps := mapsTo_nodeMap ht hx
  have hcirc : ∀ C ∈ Planar.circles 2 Planar.pantsHoles,
      n '' C ⊆ modelDisc k ∧ (n '' C ∈ treeCircles t ∨ n '' C ∈ modelCircles k) := by
    intro C hC
    have hblock : ∀ s m, (m = 1 ∧ s < k ∨
          ∃ y ∈ (pieces 0 t).tail, y.1 = s ∧ y.2.1 + y.2.2 = m) →
        sphere (nodeCentre k s m) (nodeRadius m) ⊆ modelDisc k ∧
          (sphere (nodeCentre k s m) (nodeRadius m) ∈ treeCircles t ∨
            sphere (nodeCentre k s m) (nodeRadius m) ∈ modelCircles k) := by
      rintro s m (⟨rfl, hs⟩ | ⟨y, hy, rfl, rfl⟩)
      · rw [← holeCentre_eq_nodeCentre, nodeRadius_one]
        exact ⟨circle_subset_modelDisc hk (holeCircle_mem_modelCircles hs),
          Or.inr (holeCircle_mem_modelCircles hs)⟩
      · exact ⟨(nodeCircle_subset_modelRegion ht hy).trans modelRegion_subset_modelDisc,
          Or.inl ⟨y, hy, by rw [ht]; rfl⟩⟩
    obtain ⟨hl, hr⟩ := exists_child hx
    simp only [Planar.circles, Planar.pantsHoles, Finset.coe_insert, Finset.coe_singleton,
      image_insert_eq, image_singleton, mem_insert_iff, mem_singleton_iff] at hC
    rcases hC with rfl | rfl | rfl
    · rw [hn, image_nodeMap_outerCircle hp hq]
      rcases eq_root_or_mem_tail hx with ⟨h1, h2⟩ | h
      · rw [h1, h2, ht, nodeCentre_self]
        have hmem : sphere (0 : ℂ) (nodeRadius k) ∈ modelCircles k :=
          mem_modelCircles.2 (Or.inl rfl)
        exact ⟨circle_subset_modelDisc hk hmem, Or.inr hmem⟩
      · exact hblock _ _ (Or.inr ⟨x, h, rfl, rfl⟩)
    · rw [hn, image_nodeMap_leftCircle hp hq]
      exact hblock _ _ (hl.imp (fun h => ⟨h, by omega⟩) id)
    · rw [hn, image_nodeMap_rightCircle hp hq]
      exact hblock _ _ (hr.imp (fun h => ⟨h, by omega⟩) id)
  refine ⟨hΦ.continuousOn.comp n.continuous.continuousOn hmaps, ?_, ?_, ?_, fun C hC => ?_, ?_⟩
  · exact hΦ.injOn.comp n.injective.injOn fun z hz => hmaps (openHoledDisc_subset _ _ hz)
  · rw [image_comp, hn, image_nodeMap_open hp hq]
    exact hΦ.isCutComponent_node ht hk hx
  · intro z hz
    exact (hΦ.preserves _ (nodeRegion_subset_modelRegion ht hx
      ((nodeMap_mem_nodeRegion hp hq).2 hz))).comp_right
      (isOrientationPreservingAt_nodeMap hp hq z)
  · obtain ⟨hsub, hC'⟩ := hcirc C hC
    refine ⟨hΦ.injOn.comp n.injective.injOn fun z hz => hsub (mem_image_of_mem _ hz), ?_⟩
    rw [image_comp]
    exact hC'.imp (fun h => mem_image_of_mem _ h) fun h => hΦ.isBoundaryCircle hk h
  · have hblock : ∀ s m, (m = 1 ∧ s < k ∨
          ∃ y ∈ (pieces 0 t).tail, y.1 = s ∧ y.2.1 + y.2.2 = m) →
        Φ (nodeCentre k s m - nodeRadius m * Complex.I) ∈
          Φ '' treePoints t ∪ X.markedPoints := by
      rintro s m (⟨rfl, hs⟩ | ⟨y, hy, rfl, rfl⟩)
      · refine Or.inr (hΦ.mapsTo_vertices (Or.inr ⟨holeCentre k s,
          mem_holeCentres.2 ⟨s, hs, rfl⟩, ?_⟩))
        rw [← holeCentre_eq_nodeCentre, nodeRadius_one]
        push_cast
        ring
      · exact Or.inl (mem_image_of_mem _ ⟨y, hy, by rw [ht]; rfl⟩)
    obtain ⟨hl, hr⟩ := exists_child hx
    intro z hz
    simp only [Planar.vertices, Planar.pantsHoles, Finset.coe_insert, Finset.coe_singleton,
      image_insert_eq, image_singleton, mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · rw [show -((2 : ℝ) : ℂ) * Complex.I = Planar.outerPoint by simp [Planar.outerPoint],
        Function.comp_apply, hn, nodeMap_outerPoint hp hq]
      rcases eq_root_or_mem_tail hx with ⟨h1, h2⟩ | h
      · rw [h1, h2, ht, nodeCentre_self, zero_sub, ← neg_mul]
        exact Or.inr (hΦ.mapsTo_vertices (Or.inl rfl))
      · exact hblock _ _ (Or.inr ⟨x, h, rfl, rfl⟩)
    · rw [← Planar.leftPoint, Function.comp_apply, hn, nodeMap_leftPoint hp hq]
      exact hblock _ _ (hl.imp (fun h => ⟨h, by omega⟩) id)
    · rw [← Planar.rightPoint, Function.comp_apply, hn, nodeMap_rightPoint hp hq]
      exact hblock _ _ (hr.imp (fun h => ⟨h, by omega⟩) id)

/-- The curves, points and charts of a bracketing. -/
def treeData (hΦ : IsParam X k Φ) (ht : size t = k) (hk : 2 ≤ k) : PantsChartData X where
  curves := (fun C => Φ '' C) '' treeCircles t
  points := Φ '' treePoints t
  charts := (fun x => Φ ∘ nodeMap k x.1 x.2.1 x.2.2) '' {x | x ∈ pieces 0 t}
  finite_curves := ((List.finite_toSet _).image _).image _
  isSimpleClosedCurve := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨hp, -, -, -⟩ := mem_pieces (List.mem_of_mem_tail hx)
    rw [ht]
    have hsub := (nodeCircle_subset_modelRegion ht hx).trans modelRegion_subset_modelDisc
    obtain ⟨γ, hγ, hr⟩ : IsSimpleClosedCurve (nodeCircle k x) :=
      isSimpleClosedCurve_sphere _ (nodeRadius_pos (by omega))
    have hmem : ∀ c, γ c ∈ nodeCircle k x := fun c => hr ▸ mem_range_self c
    refine ⟨fun c => Φ (γ c), ((hΦ.continuousOn.comp_continuous hγ.continuous
      fun c => hsub (hmem c)).isClosedEmbedding fun c d h =>
        hγ.injective (hΦ.injOn (hsub (hmem c)) (hsub (hmem d)) h)).isEmbedding, ?_⟩
    rw [← hr]
    exact range_comp Φ γ
  pairwise_disjoint := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩ hne
    rw [ht] at hne ⊢
    have hxy : x ≠ y := fun e => hne (e ▸ rfl)
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ h
    exact disjoint_left.1 (disjoint_nodeCircle (List.mem_of_mem_tail hx) (List.mem_of_mem_tail hy)
      hxy) hz (exists_mem_of_apply_mem hΦ
        ((nodeCircle_subset_modelRegion ht hy).trans modelRegion_subset_modelDisc)
        (modelRegion_subset_modelDisc (nodeCircle_subset_modelRegion ht hx hz)) h)
  disjoint_boundary := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [ht, disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hb
    have hzr := nodeCircle_subset_modelRegion ht hx hz
    exact (hΦ.apply_mem_boundary_iff hk (modelRegion_subset_modelDisc hzr)).1 hb hzr
  points_subset := by
    rw [← image_sUnion]
    exact image_mono treePoints_subset
  existsUnique_point := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [ht]
    obtain ⟨hp, -, -, -⟩ := mem_pieces (List.mem_of_mem_tail hx)
    refine ⟨Φ (nodePoint k x), ⟨mem_image_of_mem _ ⟨x, hx, by rw [ht]⟩,
      mem_image_of_mem _ (nodePoint_mem_nodeCircle (by omega))⟩, ?_⟩
    rintro _ ⟨⟨_, ⟨y, hy, rfl⟩, rfl⟩, h⟩
    rw [ht] at h ⊢
    obtain ⟨hyp, -, -, -⟩ := mem_pieces (List.mem_of_mem_tail hy)
    have hy' : nodePoint k y ∈ nodeCircle k y := nodePoint_mem_nodeCircle (by omega)
    have hyx : nodePoint k y ∈ nodeCircle k x := exists_mem_of_apply_mem hΦ
      ((nodeCircle_subset_modelRegion ht hx).trans modelRegion_subset_modelDisc)
      (modelRegion_subset_modelDisc (nodeCircle_subset_modelRegion ht hy hy')) h
    rcases eq_or_ne y x with rfl | hne
    · rfl
    · exact absurd hyx (disjoint_left.1
        (disjoint_nodeCircle (List.mem_of_mem_tail hy) (List.mem_of_mem_tail hx) hne) hy')
  isPieceChart := by
    rintro _ ⟨x, hx, rfl⟩
    exact hΦ.isPieceChart_node ht hk hx
  eq_of_inter_nonempty := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ ⟨_, ⟨z, hz, rfl⟩, w, hw, e⟩
    obtain ⟨hxp, hxq, -, -⟩ := mem_pieces hx
    obtain ⟨hyp, hyq, -, -⟩ := mem_pieces hy
    have hzm := (nodeMap_mem_nodeRegion (k := k) (s := x.1) hxp hxq).2 hz
    have hwm := (nodeMap_mem_nodeRegion (k := k) (s := y.1) hyp hyq).2 hw
    have := hΦ.injOn (modelRegion_subset_modelDisc (nodeRegion_subset_modelRegion ht hy hwm))
      (modelRegion_subset_modelDisc (nodeRegion_subset_modelRegion ht hx hzm)) e
    rw [eq_of_mem_nodeRegion hx hy hzm (this ▸ hwm)]
  cover := by
    intro p hp
    rw [hΦ.region_eq ht hk] at hp
    obtain ⟨x, hx, hp⟩ := mem_iUnion₂.1 hp
    refine ⟨_, ⟨x, hx, rfl⟩, ?_⟩
    rwa [image_comp, image_nodeMap_open (mem_pieces hx).1 (mem_pieces hx).2.1]

omit [FiniteDimensional ℝ E] in
/-- The marking of the data of a bracketing is its marking. -/
theorem isTreeMarking_treeData (hΦ : IsParam X k Φ) (ht : size t = k) (hk : 2 ≤ k) :
    IsTreeMarking X Φ t (treeData hΦ ht hk).marking := by
  refine ⟨rfl, rfl, ?_⟩
  subst ht
  ext A
  simp only [PantsChartData.marking, PantsChartData.seams, treeData, treeSeams, nodeSeams,
    mem_iUnion, mem_image, exists_exists_and_eq_and, exists_prop, mem_ofPred_eq,
    Function.comp_def]
  constructor
  · rintro ⟨x, hx, s, hs, rfl⟩
    exact ⟨_, ⟨x, hx, s, hs, rfl⟩, image_image _ _ _⟩
  · rintro ⟨_, ⟨x, hx, s, hs, rfl⟩, rfl⟩
    exact ⟨x, hx, s, hs, (image_image _ _ _).symm⟩

omit [FiniteDimensional ℝ E] in
/-- **Every bracketing has a standard marking** in every parametrisation. -/
theorem exists_isTreeMarking (hΦ : IsParam X k Φ) (ht : size t = k) (hk : 2 ≤ k) :
    ∃ M, IsTreeMarking X Φ t M ∧ M.IsStandard :=
  ⟨_, isTreeMarking_treeData hΦ ht hk, (treeData hΦ ht hk).isStandard⟩

omit [FiniteDimensional ℝ E] in
/-- The node maps are standard charts of the marking of a bracketing. -/
theorem IsTreeMarking.isStandardChart_nodeMap {M : Marking X} (hM : IsTreeMarking X Φ t M)
    (hΦ : IsParam X k Φ) (ht : size t = k) (hk : 2 ≤ k) (hx : x ∈ pieces 0 t) :
    M.IsStandardChart (Φ ∘ nodeMap k x.1 x.2.1 x.2.2) := by
  rw [hM.unique (isTreeMarking_treeData hΦ ht hk)]
  exact (treeData hΦ ht hk).isStandardChart (mem_image_of_mem _ hx)

end BordismPresentation.GenusZero
