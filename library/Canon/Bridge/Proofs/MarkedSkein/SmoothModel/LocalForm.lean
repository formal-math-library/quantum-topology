/-
Charts in which a surface with finitely many transverse curves is straight, for the smooth
models of marked surfaces.
-/
import Canon.MarkedSurface.Skein
import Canon.Bridge.Proofs.MarkedSkein.SmoothModel.Ambient
import Canon.Bridge.Proofs.MarkedSkein.SmoothModel.Star

/-!
# The local forms of finitely many transverse curves and the boundary

In a surface with an open collar attached, the graph made of the boundary of the surface and
finitely many transverse curves has at each of its points a plane chart centred there in which
the graph is a star, each curve a part of it, and the surface either everything or the closed
upper half plane.

## Main definitions

* `Canon.GraphData`: the surface, its boundary, the marked points and the curves, as subsets;
* `Canon.GraphData.IsLocalForm`: such a chart;
* `Canon.collarGraph`: the data of a surface in its extension.

## Main results

* `Canon.exists_isLocalForm_collarGraph`: the charts exist.
* `Canon.finite_vertices_collarGraph`: the graph has finitely many special points.
-/

noncomputable section

open Set Metric Filter
open scoped Topology

namespace Canon

/-- A region of a surface, its rim, finitely many marked points and finitely many curves. -/
structure GraphData (X : Type*) (n : ℕ) where
  /-- The region. -/
  region : Set X
  /-- The rim of the region. -/
  rim : Set X
  /-- The marked points. -/
  marks : Set X
  /-- The curves. -/
  curve : Fin n → Set X

namespace GraphData

variable {X : Type*} {n : ℕ}

/-- The graph: the rim and the curves. -/
def graph (G : GraphData X n) : Set X := G.rim ∪ ⋃ i, G.curve i

/-- The special points of the graph: the marked points and the common points of two curves. -/
def special (G : GraphData X n) : Set X :=
  {x | x ∈ G.graph ∧ (x ∈ G.marks ∨ ∃ i j, i ≠ j ∧ x ∈ G.curve i ∧ x ∈ G.curve j)}

/-- A chart centred at a point of the graph in which the graph is a star, each curve a part of
the star, and the region everything or the closed upper half plane. -/
structure IsLocalForm [TopologicalSpace X] (G : GraphData X n) (x : X)
    (χ : OpenPartialHomeomorph X ℂ) (dirs : Finset ℂ) (D : Fin n → Finset ℂ) : Prop where
  mem_source : x ∈ χ.source
  apply_eq : χ x = 0
  dirs_nonempty : dirs.Nonempty
  norm_eq_one : ∀ u ∈ dirs, ‖u‖ = 1
  subset : ∀ i, D i ⊆ dirs
  graph_iff : ∀ y ∈ χ.source, y ∈ G.graph ↔ χ y ∈ _root_.MarkedSurface.star dirs
  curve_iff : ∀ i, ∀ y ∈ χ.source, y ≠ x →
    (y ∈ G.curve i ↔ χ y ∈ _root_.MarkedSurface.star (D i))
  interior_case : x ∉ G.rim → χ.source ⊆ G.region \ G.rim
  rim_case : x ∈ G.rim → ∀ y ∈ χ.source,
    (y ∈ G.region ↔ 0 ≤ (χ y).im) ∧ (y ∈ G.rim ↔ (χ y).im = 0)
  inward : x ∈ G.rim → ∀ i, ∀ u ∈ D i, 0 < u.im
  opposite : x ∉ G.marks → ∀ i, ∀ u ∈ D i, ∀ v ∈ D i, u ≠ v → v = -u
  dirs_eq_of_notMem : x ∉ G.special → dirs = {1, -1}

end GraphData

variable {S : Type*} [TopologicalSpace S] {M : Set S} {n : ℕ} {C : Fin n → Set S}

/-- The data of a surface with curves in its extension by a collar. -/
def collarGraph (M : Set S) (C : Fin n → Set S) : GraphData (OpenCollarExtension 2 S) n where
  region := range (OpenCollarExtension.incl 2 S)
  rim := OpenCollarExtension.incl 2 S '' manifoldBoundary 2 S
  marks := OpenCollarExtension.incl 2 S '' M
  curve i := OpenCollarExtension.incl 2 S '' C i

/-- Two different directions of a pair of opposite ones are opposite. -/
theorem eq_neg_of_mem_pair {w u v : ℂ} (hu : u ∈ ({w, -w} : Finset ℂ))
    (hv : v ∈ ({w, -w} : Finset ℂ)) (huv : u ≠ v) : v = -u := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> first | exact absurd rfl huv | simp

/-- Membership in the image of the surface in its extension. -/
theorem incl_mem_image_iff {A : Set S} {a : S} :
    OpenCollarExtension.incl 2 S a ∈ OpenCollarExtension.incl 2 S '' A ↔ a ∈ A :=
  isClosedEmbedding_collarIncl.injective.mem_set_image

/-- A point of the graph is the image of a boundary point or of a point of a curve. -/
theorem incl_mem_collarGraph_iff {a : S} :
    OpenCollarExtension.incl 2 S a ∈ (collarGraph M C).graph ↔
      a ∈ manifoldBoundary 2 S ∪ ⋃ i, C i := by
  simp only [GraphData.graph, collarGraph, mem_union, mem_iUnion, incl_mem_image_iff]

/-- An interior chart read on the surface. -/
theorem exists_eq_incl_of_mem_interiorChart {e : OpenPartialHomeomorph S ℂ}
    {p : OpenCollarExtension 2 S} (hp : p ∈ (collarInteriorChart e).source) :
    p = OpenCollarExtension.incl 2 S p.1.1 ∧ p.1.1 ∈ manifoldInterior 2 S := by
  obtain ⟨a, ha, hap⟩ := collarInteriorChart_source_subset e hp
  subst hap
  exact ⟨rfl, ha⟩

/-- The curves of a family which are curve diagrams are closed in the extension. -/
theorem isClosed_collarGraph_curve [T2Space S]
    (hC : ∀ i, _root_.MarkedSurface.IsCurveDiagram M (C i)) (i : Fin n) :
    IsClosed ((collarGraph M C).curve i) :=
  isClosedEmbedding_collarIncl.isClosedMap _ (hC i).isCompact.isClosed

/-- An interior point of the surface with a chart in which it is centred, the curves read in the
chart. -/
theorem isLocalForm_interior {e : OpenPartialHomeomorph S ℂ} {a : S} (ha : a ∈ e.source)
    (hea : e a = 0) {dirs : Finset ℂ} {D : Fin n → Finset ℂ} (hne : dirs.Nonempty)
    (hnorm : ∀ u ∈ dirs, ‖u‖ = 1) (hsub : ∀ i, D i ⊆ dirs)
    (hgraph : ∀ y ∈ e.source, y ∈ ⋃ i, C i ↔ e y ∈ _root_.MarkedSurface.star dirs)
    (hcurve : ∀ i, ∀ y ∈ e.source, y ≠ a → (y ∈ C i ↔ e y ∈ _root_.MarkedSurface.star (D i)))
    (hopp : a ∉ M → ∀ i, ∀ u ∈ D i, ∀ v ∈ D i, u ≠ v → v = -u)
    (hspec : OpenCollarExtension.incl 2 S a ∉ (collarGraph M C).special → dirs = {1, -1}) :
    (collarGraph M C).IsLocalForm (OpenCollarExtension.incl 2 S a) (collarInteriorChart e)
      dirs D where
  mem_source := ha
  apply_eq := hea
  dirs_nonempty := hne
  norm_eq_one := hnorm
  subset := hsub
  graph_iff p hp := by
    obtain ⟨hpe, hpi⟩ := exists_eq_incl_of_mem_interiorChart hp
    rw [hpe, incl_mem_collarGraph_iff]
    refine ((or_iff_right ?_).trans (hgraph _ hp) :)
    exact fun hb => hb hpi
  curve_iff i p hp hne' := by
    obtain ⟨hpe, hpi⟩ := exists_eq_incl_of_mem_interiorChart hp
    rw [hpe] at hne' ⊢
    exact incl_mem_image_iff.trans (hcurve i _ hp fun h => hne' (congrArg _ h))
  interior_case _ p hp := by
    obtain ⟨hpe, hpi⟩ := exists_eq_incl_of_mem_interiorChart hp
    rw [hpe]
    exact ⟨mem_range_self _, fun h => (incl_mem_image_iff.1 h) hpi⟩
  rim_case hr := absurd (mem_manifoldInterior_two_of_chart e ha) (incl_mem_image_iff.1 hr)
  inward hr := absurd (mem_manifoldInterior_two_of_chart e ha) (incl_mem_image_iff.1 hr)
  opposite hm := hopp fun h => hm (incl_mem_image_iff.2 h)
  dirs_eq_of_notMem := hspec

/-- **The local form at an interior point off the marked points.** -/
theorem exists_isLocalForm_interior_unmarked [T2Space S]
    (hC : ∀ i, _root_.MarkedSurface.IsCurveDiagram M (C i))
    (hline : ∀ i, ∀ p ∈ C i, p ∉ M → _root_.MarkedSurface.PlanarAt (C i) p {z | z.im = 0})
    (hT : Pairwise fun i j => _root_.MarkedSurface.Transverse M (C i) (C j))
    (hK : _root_.MarkedSurface.IsCurveDiagram M (⋃ i, C i)) {a : S} (haK : a ∈ ⋃ i, C i)
    (haM : a ∉ M) :
    ∃ χ dirs D, (collarGraph M C).IsLocalForm (OpenCollarExtension.incl 2 S a) χ dirs D := by
  classical
  obtain ⟨i, hi⟩ := mem_iUnion.1 haK
  by_cases hj : ∃ j, j ≠ i ∧ a ∈ C j
  · -- a crossing of two curves
    obtain ⟨j, hji, hj⟩ := hj
    obtain ⟨e, hea, he0, hei, hej⟩ := (hT (Ne.symm hji)).1 a ⟨hi, hj⟩ haM
    rw [_root_.MarkedSurface.image_inter_source_eq_iff] at hei hej
    have honly : ∀ k, a ∈ C k → k = i ∨ k = j := by
      intro k hk
      by_contra! hk'
      -- three lines through a point of the diagram
      obtain ⟨e₀, dirs₀, hd₀, hcard, he₀a, he₀0, hstar⟩ : ∃ (e₀ : OpenPartialHomeomorph S ℂ)
          (dirs₀ : Finset ℂ), (∀ u ∈ dirs₀, ‖u‖ = 1) ∧ dirs₀.card ≤ 4 ∧ a ∈ e₀.source ∧
            e₀ a = 0 ∧ ∀ y ∈ e₀.source, y ∈ ⋃ l, C l ↔ e₀ y ∈ _root_.MarkedSurface.star dirs₀ := by
        rcases hK.unmarked a haK haM with ⟨e₀, h1, h2, h3⟩ | ⟨e₀, h1, h2, h3⟩
        · refine ⟨e₀, {1, -1}, by simp, Finset.card_le_two.trans (by norm_num), h1, h2,
            fun y hy => ?_⟩
          rw [(_root_.MarkedSurface.image_inter_source_eq_iff e₀).1 h3 y hy, mem_star_axis_iff]
          rfl
        · refine ⟨e₀, {1, Complex.I, -1, -Complex.I}, by simp, Finset.card_le_four, h1, h2,
            fun y hy => ?_⟩
          rw [(_root_.MarkedSurface.image_inter_source_eq_iff e₀).1 h3 y hy]
          exact Set.ext_iff.1 _root_.MarkedSurface.cross_eq_rays _
      -- shrink the chart so that two curves meet only at the centre
      have hiso : ∀ l l', l ≠ l' → ∃ U : Set S, IsOpen U ∧ a ∈ U ∧ C l ∩ C l' ∩ U ⊆ {a} := by
        intro l l' hll'
        by_cases hmem : a ∈ C l ∩ C l'
        · obtain ⟨d, hda, hd0, hdl, hdl'⟩ := (hT hll').1 a hmem haM
          rw [_root_.MarkedSurface.image_inter_source_eq_iff] at hdl hdl'
          refine ⟨d.source, d.open_source, hda, fun y hy => ?_⟩
          have h1 : (d y).im = 0 := (hdl y hy.2).1 hy.1.1
          have h2 : (d y).re = 0 := (hdl' y hy.2).1 hy.1.2
          exact d.injOn hy.2 hda ((Complex.ext (by simp [h2]) (by simp [h1])).trans hd0.symm)
        · exact ⟨(C l ∩ C l')ᶜ, ((hC l).isCompact.isClosed.inter
            (hC l').isCompact.isClosed).isOpen_compl, hmem, fun y hy => absurd hy.1 hy.2⟩
      choose U hUo hUa hU using hiso
      let W : Set S := ⋂ l, ⋂ l', ⋂ h : l ≠ l', U l l' h
      have hW : IsOpen W := isOpen_iInter_of_finite fun l => isOpen_iInter_of_finite fun l' =>
        isOpen_iInter_of_finite fun h => hUo l l' h
      set e₁ := e₀.restrOpen W hW
      have he₁a : a ∈ e₁.source := ⟨he₀a, mem_iInter.2 fun l => mem_iInter.2 fun l' =>
        mem_iInter.2 fun h => hUa l l' h⟩
      obtain ⟨ρ, hρ, -, D, hDsub, hDdisj, hDiff⟩ := exists_substars
        (fun l => (hC l).isCompact.isClosed) he₁a he₀0 hd₀ (fun y hy => hstar y hy.1)
        (fun l l' hll' y hy => hU l l' hll' ⟨hy.1,
          mem_iInter.1 (mem_iInter.1 (mem_iInter.1 hy.2.2 l) l') hll'⟩)
      have htwo : ∀ l, a ∈ C l → (D l).card = 2 := fun l hl => by
        obtain ⟨ℓ, hℓa, hℓ0, hℓ⟩ := hline l a hl haM
        exact card_eq_two_of_substar_line he₁a he₀0 (fun u hu => hd₀ u (hDsub l hu)) hρ
          (hDiff l) hℓa hℓ0 ((_root_.MarkedSurface.image_inter_source_eq_iff ℓ).1 hℓ)
      have h6 : (D i ∪ D j ∪ D k).card = 6 := by
        rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint (hDdisj i j hji.symm),
          htwo i hi, htwo j hj, htwo k hk]
        exact Finset.disjoint_union_left.2 ⟨hDdisj i k hk'.1.symm, hDdisj j k hk'.2.symm⟩
      have h4 := Finset.card_le_card (Finset.union_subset (Finset.union_subset (hDsub i) (hDsub j))
        (hDsub k))
      omega
    set O : Set S := (⋃ k ∈ {k | a ∉ C k}, C k)ᶜ with hO
    have hOo : IsOpen O :=
      ((Set.toFinite _).isClosed_biUnion fun k _ => (hC k).isCompact.isClosed).isOpen_compl
    have haO : a ∈ O := by simp [hO]
    have hnotO : ∀ y ∈ O, ∀ k, y ∈ C k → k = i ∨ k = j := fun y hy k hk =>
      honly k (by_contra fun h => hy (mem_biUnion h hk))
    set D : Fin n → Finset ℂ := fun k =>
      if k = i then {1, -1} else if k = j then {Complex.I, -Complex.I} else ∅
    have hDi : D i = {1, -1} := if_pos rfl
    have hDj : D j = {Complex.I, -Complex.I} := (if_neg hji).trans (if_pos rfl)
    refine ⟨_, {1, -1} ∪ {Complex.I, -Complex.I}, D,
      isLocalForm_interior (e := e.restrOpen O hOo) ⟨hea, haO⟩ he0
      (by simp) (by simp) (fun k => ?_) (fun y hy => ?_) (fun k y hy _ => ?_) (fun _ k => ?_) ?_⟩
    · simp only [D]
      split_ifs
      exacts [Finset.subset_union_left, Finset.subset_union_right, Finset.empty_subset _]
    · rw [mem_star_union_iff, mem_star_axis_iff, mem_star_imaginaryAxis_iff, mem_iUnion]
      constructor
      · rintro ⟨k, hk⟩
        rcases hnotO y hy.2 k hk with rfl | rfl
        · exact Or.inl ((hei y hy.1).1 hk)
        · exact Or.inr ((hej y hy.1).1 hk)
      · rintro (h | h)
        · exact ⟨i, (hei y hy.1).2 h⟩
        · exact ⟨j, (hej y hy.1).2 h⟩
    · rcases eq_or_ne k i with rfl | hki
      · rw [hDi, mem_star_axis_iff]
        exact hei y hy.1
      · rcases eq_or_ne k j with rfl | hkj
        · rw [hDj, mem_star_imaginaryAxis_iff]
          exact hej y hy.1
        · simp only [D, if_neg hki, if_neg hkj]
          refine iff_of_false (fun hk => ?_) (by rintro ⟨u, hu, -⟩; simp at hu)
          exact (hnotO y hy.2 k hk).elim hki hkj
    · intro u hu v hv huv
      rcases eq_or_ne k i with rfl | hki
      · exact eq_neg_of_mem_pair (hDi ▸ hu) (hDi ▸ hv) huv
      · rcases eq_or_ne k j with rfl | hkj
        · exact eq_neg_of_mem_pair (hDj ▸ hu) (hDj ▸ hv) huv
        · simp [D, if_neg hki, if_neg hkj] at hu
    · exact fun h => absurd ⟨incl_mem_collarGraph_iff.2 (Or.inr haK), Or.inr
        ⟨i, j, hji.symm, incl_mem_image_iff.2 hi, incl_mem_image_iff.2 hj⟩⟩ h
  · -- one curve
    obtain ⟨e, hea, he0, hei⟩ := hline i a hi haM
    rw [_root_.MarkedSurface.image_inter_source_eq_iff] at hei
    set O : Set S := (⋃ k ∈ {k | k ≠ i}, C k)ᶜ with hO
    have hOo : IsOpen O :=
      ((Set.toFinite _).isClosed_biUnion fun k _ => (hC k).isCompact.isClosed).isOpen_compl
    have haO : a ∈ O := by
      simp only [hO, mem_compl_iff, mem_iUnion, not_exists]
      exact fun k hk hak => hj ⟨k, hk, hak⟩
    have hnotO : ∀ y ∈ O, ∀ k, y ∈ C k → k = i := fun y hy k hk =>
      by_contra fun h => hy (mem_biUnion h hk)
    set D : Fin n → Finset ℂ := fun k => if k = i then {1, -1} else ∅
    refine ⟨_, {1, -1}, D, isLocalForm_interior (e := e.restrOpen O hOo) ⟨hea, haO⟩ he0
      (by simp) (by simp) (fun k => ?_) (fun y hy => ?_) (fun k y hy _ => ?_) (fun _ k => ?_)
      fun _ => rfl⟩
    · simp only [D]
      split_ifs <;> simp
    · rw [mem_star_axis_iff, mem_iUnion]
      exact ⟨fun ⟨k, hk⟩ => (hei y hy.1).1 (hnotO y hy.2 k hk ▸ hk),
        fun h => ⟨i, (hei y hy.1).2 h⟩⟩
    · rcases eq_or_ne k i with rfl | hki
      · simp only [D, if_pos, mem_star_axis_iff]
        exact hei y hy.1
      · simp only [D, if_neg hki]
        exact iff_of_false (fun hk => hki (hnotO y hy.2 k hk))
          (by rintro ⟨u, hu, -⟩; simp at hu)
    · intro u hu v hv huv
      rcases eq_or_ne k i with rfl | hki
      · simp only [D, if_true] at hu hv
        exact eq_neg_of_mem_pair hu hv huv
      · simp [D, if_neg hki] at hu

/-- The points off two curves' transversal meetings: near a marked point two curves meet only
there. -/
theorem exists_isOpen_forall_inter_subset [T2Space S]
    (hC : ∀ i, _root_.MarkedSurface.IsCurveDiagram M (C i))
    (hT : Pairwise fun i j => _root_.MarkedSurface.Transverse M (C i) (C j)) {a : S} (ha : a ∈ M) :
    ∃ U : Set S, IsOpen U ∧ a ∈ U ∧ ∀ i j, i ≠ j → C i ∩ C j ∩ U ⊆ {a} := by
  have hiso : ∀ l l', ∃ U : Set S, IsOpen U ∧ a ∈ U ∧ (l ≠ l' → C l ∩ C l' ∩ U ⊆ {a}) := by
    intro l l'
    by_cases hll' : l ≠ l'
    · by_cases hmem : a ∈ C l ∩ C l'
      · obtain ⟨U, hU, hUeq⟩ := (hT hll').2 a hmem ha
        obtain ⟨V, hVU, hVo, hVa⟩ := mem_nhds_iff.1 hU
        exact ⟨V, hVo, hVa, fun _ y hy => hUeq.le ⟨hy.1, hVU hy.2⟩⟩
      · exact ⟨(C l ∩ C l')ᶜ, ((hC l).isCompact.isClosed.inter
          (hC l').isCompact.isClosed).isOpen_compl, hmem, fun _ y hy => absurd hy.1 hy.2⟩
    · exact ⟨univ, isOpen_univ, mem_univ a, fun h => absurd h hll'⟩
  choose U hUo hUa hU using hiso
  exact ⟨⋂ l, ⋂ l', U l l', isOpen_iInter_of_finite fun l => isOpen_iInter_of_finite fun l' =>
    hUo l l', mem_iInter.2 fun l => mem_iInter.2 fun l' => hUa l l', fun i j hij y hy =>
      hU i j hij ⟨hy.1, mem_iInter.1 (mem_iInter.1 hy.2 i) j⟩⟩

/-- **The local form at an interior marked point.** -/
theorem exists_isLocalForm_interior_marked [T2Space S]
    (hC : ∀ i, _root_.MarkedSurface.IsCurveDiagram M (C i))
    (hT : Pairwise fun i j => _root_.MarkedSurface.Transverse M (C i) (C j))
    (hK : _root_.MarkedSurface.IsCurveDiagram M (⋃ i, C i)) {a : S} (haK : a ∈ ⋃ i, C i)
    (haM : a ∈ M) (hai : a ∈ manifoldInterior 2 S) :
    ∃ χ dirs D, (collarGraph M C).IsLocalForm (OpenCollarExtension.incl 2 S a) χ dirs D := by
  obtain ⟨dirs, hne, hd, hplanar | ⟨-, f, hfa, hf0, -⟩⟩ := hK.marked a haK haM
  · obtain ⟨e₀, hea, he0, he⟩ := hplanar
    rw [_root_.MarkedSurface.image_inter_source_eq_iff] at he
    obtain ⟨U, hUo, hUa, hU⟩ := exists_isOpen_forall_inter_subset hC hT haM
    obtain ⟨ρ, hρ, -, D, hDsub, -, hDiff⟩ := exists_substars
      (e := e₀.restrOpen U hUo) (x := a) (fun l => (hC l).isCompact.isClosed) ⟨hea, hUa⟩ he0 hd
      (fun y hy => he y hy.1) (fun l l' hll' y hy => hU l l' hll' ⟨hy.1, hy.2.2⟩)
    refine ⟨_, dirs, D, isLocalForm_interior
      (e := chartWindow (e₀.restrOpen U hUo) (ball 0 ρ) isOpen_ball)
      ⟨⟨hea, hUa⟩, show e₀ a ∈ ball (0 : ℂ) ρ by simp [he0, hρ]⟩ he0 hne hd hDsub
      (fun y hy => he y hy.1.1) (fun i y hy hya => hDiff i y hy.1 hy.2 hya) (absurd haM) fun h =>
        absurd ⟨incl_mem_collarGraph_iff.2 (Or.inr haK), Or.inl (incl_mem_image_iff.2 haM)⟩ h⟩
  · exact absurd hai ((mem_manifoldBoundary_two_iff_im_eq_zero f hfa).2 (by simp [hf0]))

/-- **The local form at a boundary point.** -/
theorem exists_isLocalForm_boundary [T2Space S] (h : IsTopologicalManifoldWithBoundary 2 S)
    (hC : ∀ i, _root_.MarkedSurface.IsCurveDiagram M (C i))
    (hT : Pairwise fun i j => _root_.MarkedSurface.Transverse M (C i) (C j))
    (hK : _root_.MarkedSurface.IsCurveDiagram M (⋃ i, C i)) {a : S}
    (hab : a ∈ manifoldBoundary 2 S) :
    ∃ χ dirs D, (collarGraph M C).IsLocalForm (OpenCollarExtension.incl 2 S a) χ dirs D := by
  classical
  set x := OpenCollarExtension.incl 2 S a
  have hclK : IsClosed (⋃ i, C i) := hK.isCompact.isClosed
  by_cases haK : a ∈ ⋃ i, C i
  · have haM : a ∈ M := by
      by_contra haM
      rcases hK.unmarked a haK haM with ⟨e, he, -⟩ | ⟨e, he, -⟩ <;>
        exact hab (mem_manifoldInterior_two_of_chart e he)
    obtain ⟨dirs₀, hne, hd, ⟨e, he, -⟩ | ⟨him, f, hfa, hf0, hf⟩⟩ := hK.marked a haK haM
    · exact absurd (mem_manifoldInterior_two_of_chart e he) hab
    rw [_root_.MarkedSurface.image_inter_source_eq_iff] at hf
    obtain ⟨U, hUo, hUa, hU⟩ := exists_isOpen_forall_inter_subset hC hT haM
    set f' := f.restrOpen U hUo
    set e := collarHalfChart h f' x
    have hex : x ∈ e.source := ⟨hfa, hUa⟩
    have he0 : e x = 0 := (collarHalfChart_incl a).trans hf0
    -- the curves in the half chart
    have hcur : ∀ p ∈ e.source,
        p ∈ ⋃ i, (collarGraph M C).curve i ↔ e p ∈ _root_.MarkedSurface.star dirs₀ := by
      intro p hp
      constructor
      · intro hpC
        obtain ⟨i, b, hb, rfl⟩ := mem_iUnion.1 hpC
        rw [collarHalfChart_incl]
        exact (hf b hp.1).1 (mem_iUnion.2 ⟨i, hb⟩)
      · rintro ⟨u, hu, t, ht, heq⟩
        have hr : p ∈ range (OpenCollarExtension.incl 2 S) := by
          rw [mem_range_collarIncl_iff_im_nonneg hp, heq, Complex.im_ofReal_mul]
          exact mul_nonneg ht (him u hu).le
        obtain ⟨b, rfl⟩ := hr
        rw [collarHalfChart_incl] at heq
        obtain ⟨i, hb⟩ := mem_iUnion.1 ((hf b hp.1).2 ⟨u, hu, t, ht, heq⟩)
        exact mem_iUnion.2 ⟨i, mem_image_of_mem _ hb⟩
    obtain ⟨ρ, hρ, -, D, hDsub, -, hDiff⟩ := exists_substars (e := e) (x := x)
      (isClosed_collarGraph_curve hC) hex he0 hd hcur (fun l l' hll' p hp => by
        obtain ⟨⟨⟨b, hb, rfl⟩, hp'⟩, hps⟩ := hp
        exact congrArg _ (hU l l' hll' ⟨⟨hb, incl_mem_image_iff.1 hp'⟩, hps.2⟩))
    refine ⟨chartWindow e (ball 0 ρ) isOpen_ball, dirs₀ ∪ {1, -1}, D,
      ⟨hex, by simp [he0, hρ]⟩, he0, ⟨1, by simp⟩, fun u hu => ?_, fun i =>
        (hDsub i).trans Finset.subset_union_left, fun p hp => ?_,
      fun i p hp hne' => hDiff i p hp.1 hp.2 hne', fun hx => absurd (mem_image_of_mem _ hab) hx,
      fun _ p hp => ⟨mem_range_collarIncl_iff_im_nonneg hp.1,
        mem_image_boundary_iff_im_eq_zero hp.1⟩,
      fun _ i u hu => him u (hDsub i hu), fun hm => absurd (mem_image_of_mem _ haM) hm,
      fun hsp => absurd ⟨incl_mem_collarGraph_iff.2 (Or.inl hab),
        Or.inl (mem_image_of_mem _ haM)⟩ hsp⟩
    · rcases Finset.mem_union.1 hu with hu | hu
      · exact hd u hu
      · simp at hu
        rcases hu with rfl | rfl <;> simp
    · show p ∈ _ ↔ e p ∈ _
      rw [mem_star_union_iff, mem_star_axis_iff, ← mem_image_boundary_iff_im_eq_zero hp.1,
        ← hcur p hp.1]
      exact or_comm
  · -- a boundary point off the curves
    obtain ⟨f₀, hfa, hf0⟩ := h.exists_centred_halfPlane_chart hab
    set f := f₀.restrOpen (⋃ i, C i)ᶜ hclK.isOpen_compl
    set e := collarHalfChart h f x
    have hno : ∀ p ∈ e.source, ∀ i, p ∉ (collarGraph M C).curve i := by
      rintro _ hp i ⟨b, hb, rfl⟩
      exact hp.2 (mem_iUnion.2 ⟨i, hb⟩)
    refine ⟨e, {1, -1}, fun _ => ∅, ⟨hfa, haK⟩, (collarHalfChart_incl a).trans hf0, by simp,
      by simp, fun _ => by simp, fun p hp => ?_, fun i p hp _ => iff_of_false (hno p hp i)
        (by rintro ⟨u, hu, -⟩; simp at hu), fun hx => absurd (mem_image_of_mem _ hab) hx,
      fun _ p hp => ⟨mem_range_collarIncl_iff_im_nonneg hp, mem_image_boundary_iff_im_eq_zero hp⟩,
      by simp, by simp, fun _ => rfl⟩
    rw [mem_star_axis_iff, ← mem_image_boundary_iff_im_eq_zero hp]
    exact or_iff_left fun hc => (mem_iUnion.1 hc).elim fun i hi => hno p hp i hi

/-- **Every point of the graph has a local form.** -/
theorem exists_isLocalForm_collarGraph [T2Space S] (h : IsTopologicalManifoldWithBoundary 2 S)
    (hC : ∀ i, _root_.MarkedSurface.IsCurveDiagram M (C i))
    (hline : ∀ i, ∀ p ∈ C i, p ∉ M → _root_.MarkedSurface.PlanarAt (C i) p {z | z.im = 0})
    (hT : Pairwise fun i j => _root_.MarkedSurface.Transverse M (C i) (C j))
    (hK : _root_.MarkedSurface.IsCurveDiagram M (⋃ i, C i))
    {x : OpenCollarExtension 2 S} (hx : x ∈ (collarGraph M C).graph) :
    ∃ χ dirs D, (collarGraph M C).IsLocalForm x χ dirs D := by
  obtain ⟨a, rfl⟩ : x ∈ range (OpenCollarExtension.incl 2 S) := by
    rcases hx with ⟨a, -, rfl⟩ | hx
    · exact mem_range_self a
    · obtain ⟨i, a, -, rfl⟩ := mem_iUnion.1 hx
      exact mem_range_self a
  by_cases hab : a ∈ manifoldBoundary 2 S
  · exact exists_isLocalForm_boundary h hC hT hK hab
  have haK : a ∈ ⋃ i, C i := (incl_mem_collarGraph_iff.1 hx).resolve_left hab
  by_cases haM : a ∈ M
  · exact exists_isLocalForm_interior_marked hC hT hK haK haM (not_not.1 hab)
  · exact exists_isLocalForm_interior_unmarked hC hline hT hK haK haM

/-- The graph of a compact surface is compact. -/
theorem isCompact_collarGraph [T2Space S] [CompactSpace S]
    (hC : ∀ i, _root_.MarkedSurface.IsCurveDiagram M (C i)) :
    IsCompact (collarGraph M C).graph :=
  (isClosed_manifoldBoundary.isCompact.image (OpenCollarExtension.incl 2 S).continuous).union
    (isCompact_iUnion fun i => (hC i).isCompact.image (OpenCollarExtension.incl 2 S).continuous)

/-- The curves meet in finitely many points, so the graph has finitely many special points. -/
theorem finite_vertices_collarGraph [T2Space S] (hM : M.Finite)
    (hC : ∀ i, _root_.MarkedSurface.IsCurveDiagram M (C i))
    (hT : Pairwise fun i j => _root_.MarkedSurface.Transverse M (C i) (C j)) :
    (collarGraph M C).special.Finite := by
  have hfin : ∀ i j, i ≠ j → (C i ∩ C j).Finite := by
    intro i j hij
    have hiso : ∀ p ∈ C i ∩ C j, ∃ U : Set S, U ∈ 𝓝 p ∧ C i ∩ C j ∩ U ⊆ {p} := by
      intro p hp
      by_cases hpM : p ∈ M
      · obtain ⟨U, hU, heq⟩ := (hT hij).2 p hp hpM
        exact ⟨U, hU, heq.le⟩
      · obtain ⟨d, hdp, hd0, hdi, hdj⟩ := (hT hij).1 p hp hpM
        rw [_root_.MarkedSurface.image_inter_source_eq_iff] at hdi hdj
        refine ⟨d.source, d.open_source.mem_nhds hdp, fun y hy => ?_⟩
        have h1 : (d y).im = 0 := (hdi y hy.2).1 hy.1.1
        have h2 : (d y).re = 0 := (hdj y hy.2).1 hy.1.2
        exact d.injOn hy.2 hdp ((Complex.ext (by simp [h2]) (by simp [h1])).trans hd0.symm)
    choose! U hU hUs using hiso
    have hcpt := (hC i).isCompact.inter_right (hC j).isCompact.isClosed
    obtain ⟨t, ht, hcov⟩ := hcpt.elim_nhds_subcover U hU
    refine t.finite_toSet.subset fun y hy => ?_
    obtain ⟨p, hp, hyU⟩ := mem_iUnion₂.1 (hcov hy)
    obtain rfl := hUs p (ht p hp) ⟨hy, hyU⟩
    exact hp
  have hall : ((OpenCollarExtension.incl 2 S '' M) ∪
      ⋃ p : {p : Fin n × Fin n // p.1 ≠ p.2},
        OpenCollarExtension.incl 2 S '' (C p.1.1 ∩ C p.1.2)).Finite :=
    (hM.image _).union (Set.finite_iUnion fun p => (hfin _ _ p.2).image _)
  refine hall.subset ?_
  rintro x ⟨-, hx | ⟨i, j, hij, ⟨a, ha, rfl⟩, hj⟩⟩
  · exact Or.inl hx
  · exact Or.inr (mem_iUnion.2 ⟨⟨(i, j), hij⟩,
      mem_image_of_mem _ ⟨ha, incl_mem_image_iff.1 hj⟩⟩)

end Canon

end
