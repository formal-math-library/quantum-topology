import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Agree
import Canon.Lemmas.BordismPresentation.StringNet.Normal.DualFace
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Realise.FaceStar
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Realise.Map

/-!
# A graph with one vertex at every centre is the dual graph

Graphs with the same vertices and with the same edges up to increasing changes of parameter have
one class.  A graph with one vertex at every centre, straight legs and straight strands is the
central dual graph in this sense.

## Main results

* `BordismPresentation.StringNets.netClass_eq_of_reparam`: the parametrisation does not matter.
* `BordismPresentation.StringNets.IsCentred.netClass_eq`: the class of a centred graph.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous Set Filter Topology Function
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w s v u t

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s}

/-- The edges, the vertices and the half-edges of one graph are found in the other. -/
theorem occursOutside_of_reparam (G G' : GraphData C S) (K : Set S)
    (vv : Fin G.numVertices → Fin G'.numVertices) (ee : Fin G.numEdges → Fin G'.numEdges)
    (φ : Fin G.numEdges → ℝ → ℝ) (hc : ∀ j, G'.colour (ee j) = G.colour j)
    (hφ : ∀ j, StrictMonoOn (φ j) (Icc 0 1) ∧ ContinuousOn (φ j) (Icc 0 1) ∧ φ j 0 = 0 ∧
      φ j 1 = 1 ∧ ∀ t ∈ Icc (0 : ℝ) 1, G'.edge (ee j) (φ j t) = G.edge j t)
    (hv : ∀ v, G'.vertex (vv v) = G.vertex v ∧
      G'.halfEdges (vv v) = (G.halfEdges v).map (fun a => (ee a.1, a.2)) ∧
      ∃ he : G.ends v = G'.ends (vv v),
        G.vertexColour v ≫ eqToHom (congrArg lineObj he) = G'.vertexColour (vv v)) :
    G.OccursOutside G' K := by
  have hI : ∀ j, MapsTo (φ j) (Icc 0 1) (Icc 0 1) := fun j t ht => by
    obtain ⟨hm, -, h0, h1, -⟩ := hφ j
    exact ⟨h0 ▸ hm.monotoneOn (left_mem_Icc.2 zero_le_one) ht ht.1,
      h1 ▸ hm.monotoneOn ht (right_mem_Icc.2 zero_le_one) ht.2⟩
  refine ⟨fun j a ha b hb _ _ => ?_, fun v _ => ?_⟩
  · obtain ⟨hm, hk, -, -, he⟩ := hφ j
    have hs : Icc a b ⊆ Icc 0 1 := Icc_subset_Icc ha.1 hb.2
    exact ⟨ee j, φ j, hc j, hm.mono hs, hk.mono hs, (hI j).mono_left hs, fun t ht => he t (hs ht)⟩
  obtain ⟨hvx, hl, he, hcol⟩ := hv v
  refine ⟨vv v, hvx, he, hcol, fun i a hi => ⟨(ee a.1, a.2), ?_, 1, ⟨one_pos, le_rfl⟩, ?_⟩⟩
  · rw [hl, List.getElem?_map, hi]
    rfl
  obtain ⟨j, b⟩ := a
  obtain ⟨hm, hk, h0, h1, heq⟩ := hφ j
  cases b with
  | true => exact ⟨φ j, h0, hm, hk, hI j, fun t ht => heq t ht⟩
  | false =>
    have hr : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) := fun t ht =>
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    refine ⟨fun t => 1 - φ j (1 - t), by simp [h1], fun x hx y hy hxy => ?_,
      continuousOn_const.sub (hk.comp (continuousOn_const.sub continuousOn_id) hr),
      fun t ht => hr (hI j (hr ht)), fun t ht => ?_⟩
    · linarith [hm (hr hy) (hr hx) (by linarith)]
    · show G'.edge (ee j) (1 - (1 - φ j (1 - t))) = G.edge j (1 - t)
      rw [sub_sub_cancel]
      exact heq _ (hr ht)

variable [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U : Set S} {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [PivotalCategoryB C] [T2Space S]

omit [T2Space S] in
/-- **The parametrisations and the numberings do not matter.** -/
theorem netClass_eq_of_reparam (G G' : ColouredGraph C σ U)
    (vv : Fin G.numVertices ≃ Fin G'.numVertices) (ee : Fin G.numEdges ≃ Fin G'.numEdges)
    (φ : Fin G.numEdges → ℝ → ℝ) (hc : ∀ j, G'.colour (ee j) = G.colour j)
    (hφ : ∀ j, StrictMonoOn (φ j) (Icc 0 1) ∧ ContinuousOn (φ j) (Icc 0 1) ∧ φ j 0 = 0 ∧
      φ j 1 = 1 ∧ ∀ t ∈ Icc (0 : ℝ) 1, G'.edge (ee j) (φ j t) = G.edge j t)
    (hv : ∀ v, G'.vertex (vv v) = G.vertex v ∧
      G'.halfEdges (vv v) = (G.halfEdges v).map (fun a => (ee a.1, a.2)) ∧
      ∃ he : G.ends v = G'.ends (vv v),
        G.vertexColour v ≫ eqToHom (congrArg lineObj he) = G'.vertexColour (vv v)) :
    netClass k σ (Finsupp.single G 1) = netClass k σ (Finsupp.single G' 1) := by
  refine netClass_eq_of_agreeOutside_empty ⟨occursOutside_of_reparam _ _ _ vv ee φ hc hφ hv,
    occursOutside_of_reparam _ _ _ vv.symm ee.symm
      (fun j => invFunOn (φ (ee.symm j)) (Icc 0 1)) (fun j => ?_) (fun j => ?_) fun v => ?_⟩
  · rw [← hc, Equiv.apply_symm_apply]
  · obtain ⟨hm, hk, h0, h1, he⟩ := hφ (ee.symm j)
    set f := φ (ee.symm j)
    have hsub : Icc 0 1 ⊆ f '' Icc 0 1 := by
      simpa [h0, h1] using intermediate_value_Icc zero_le_one hk
    have hmem : ∀ t ∈ Icc (0 : ℝ) 1, invFunOn f (Icc 0 1) t ∈ Icc (0 : ℝ) 1 ∧
        f (invFunOn f (Icc 0 1) t) = t := fun t ht =>
      ⟨invFunOn_mem (hsub ht), invFunOn_eq (hsub ht)⟩
    refine ⟨fun x hx y hy hxy => (hm.lt_iff_lt (hmem x hx).1 (hmem y hy).1).1
        (by rwa [(hmem x hx).2, (hmem y hy).2]),
      (continuousOn_invFunOn_of_isCompact isCompact_Icc hk hm.injOn).mono hsub,
      hm.injOn (hmem 0 (left_mem_Icc.2 zero_le_one)).1 (left_mem_Icc.2 zero_le_one)
        ((hmem 0 (left_mem_Icc.2 zero_le_one)).2.trans h0.symm),
      hm.injOn (hmem 1 (right_mem_Icc.2 zero_le_one)).1 (right_mem_Icc.2 zero_le_one)
        ((hmem 1 (right_mem_Icc.2 zero_le_one)).2.trans h1.symm), fun t ht => ?_⟩
    have := he _ (hmem t ht).1
    rw [(hmem t ht).2, Equiv.apply_symm_apply] at this
    exact this.symm
  · obtain ⟨v, rfl⟩ := vv.surjective v
    obtain ⟨h1, h2, he, hcol⟩ := hv v
    rw [Equiv.symm_apply_apply]
    refine ⟨h1.symm, ?_, he.symm, ?_⟩
    · rw [h2, List.map_map]
      simp [Function.comp_def]
    · rw [← hcol, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {Δ : CellDecomposition σ M base}
  {o : _root_.StringNet.Orientation M} {η : ℝ} {A : E → C}
  {ψ : ∀ f : F, 𝟙_ C ⟶ _root_.StringNet.boundaryWord M o base.1 A f}

omit [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] [Preadditive C] [PivotalCategoryB C] [T2Space S] in
/-- The central crossing point of a dart is the middle of its side. -/
theorem centralPlaces_sidePoint (hη : η < 1 / 2) (d : D) :
    (centralPlaces M).sidePoint base d = sideLinePoint base η d (1 / 2) := by
  have h : (1 / 2 - η) / (1 - 2 * η) = 1 / 2 := by
    rw [div_eq_iff (by linarith)]
    ring
  rw [DualPlaces.sidePoint, sideLinePoint, h, sideStart, sideDuration,
    show (centralPlaces M).time d = 1 / 2 from rfl]
  congr 1
  ring

omit [Preadditive C] [PivotalCategoryB C] [T2Space S] in
/-- The legs of a shrunk polygon on the central path of a dart. -/
theorem crossPath_eq_faceDisc (hη : η ∈ Ico (0 : ℝ) (1 / 2)) (d : D) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (centralPlaces M).crossPath Δ d ((1 / 2 - η) * t) = faceDisc Δ η (M.face d)
      ((1 - t : ℝ) * squareCentre + (t : ℂ) * sideLinePoint base η d (1 / 2)) := by
  rw [DualPlaces.crossPath, if_pos (by nlinarith [hη.1, hη.2, ht.1, ht.2]), DualPlaces.halfPath,
    centralPlaces_sidePoint hη.2, faceDisc, Function.comp_apply, AffineMap.homothety_apply]
  congr 1
  show (1 - 2 * ((1 / 2 - η) * t)) • squareCentre + _ = _
  simp only [Complex.real_smul, vsub_eq_sub, vadd_eq_add]
  push_cast
  ring

omit [Preadditive C] [PivotalCategoryB C] [T2Space S] in
/-- The strand across an edge on the central path of a dart. -/
theorem crossPath_eq_edgeKite (d : D) {v : ℝ} (hv : v ∈ Ico (0 : ℝ) (1 / 2)) :
    (centralPlaces M).crossPath Δ d (1 / 2 - v) = edgeKite Δ d ⟨1 / 2, v⟩ := by
  rw [edgeKite_eq_faceDisc Δ d hv.1]
  have := crossPath_eq_faceDisc (Δ := Δ) hv d (right_mem_Icc.2 zero_le_one)
  rw [mul_one] at this
  rw [this]
  congr 1
  simp

omit [Preadditive C] [PivotalCategoryB C] [T2Space S] in
/-- The half-edge of a centred graph along a dart, with the leg it runs on. -/
theorem exists_halfEdge_crossPath {G : ColouredGraph C σ (range Δ.point)ᶜ}
    (hη : η ∈ Ioo (0 : ℝ) (1 / 4))
    (vf : F → Fin G.numVertices)
    (hs : ∀ f, G.IsStar (faceDisc Δ η f) unitSquare (vf f) squareCentre
      ((_root_.StringNet.walk M (base.1 f)).map fun d => sideLinePoint base η d (1 / 2)))
    (he : ∀ f, G.ends (vf f) =
      (_root_.StringNet.walk M (base.1 f)).map fun d => (A (M.edge d), o.1 d)) (d : D) :
    ∃ a, (G.halfEdges (vf (M.face d)))[(sideIndex base d : ℕ)]? = some a ∧
      G.colour a.1 = A (M.edge d) ∧ a.2 = o.1 d ∧
      ∃ p : ℝ → ℝ, p 0 = 0 ∧ ContinuousOn p (Icc 0 1) ∧ MapsTo p (Icc 0 1) (Icc 0 1) ∧
        ∀ t ∈ Icc (0 : ℝ) 1,
          G.germ a (p t) = (centralPlaces M).crossPath Δ d ((1 / 2 - η) * t) := by
  have hd := getElem?_sideIdx (base := base) d
  have hlt : (sideIndex base d : ℕ) < (G.halfEdges (vf (M.face d))).length := by
    rw [← (hs (M.face d)).2.2.1, List.length_map]
    exact (sideIndex base d).2
  set a := (G.halfEdges (vf (M.face d)))[(sideIndex base d : ℕ)]
  have ha : (G.halfEdges (vf (M.face d)))[(sideIndex base d : ℕ)]? = some a :=
    List.getElem?_eq_getElem hlt
  have hcol : (G.colour a.1, a.2) = (A (M.edge d), o.1 d) := by
    have := congrArg (fun l : List (C × Bool) => l[(sideIndex base d : ℕ)]?) (he (M.face d))
    simpa [GraphData.ends, List.getElem?_map, ha, hd] using this
  obtain ⟨p, p0, -, pc, pI, pg⟩ :=
    (hs (M.face d)).2.2.2.2.1 _ a (sideLinePoint base η d (1 / 2)) ha
      (by rw [List.getElem?_map, hd]; rfl)
  exact ⟨a, ha, congrArg Prod.fst hcol, congrArg Prod.snd hcol, p, p0, pc, pI, fun t ht =>
    (pg t ht).trans (crossPath_eq_faceDisc ⟨hη.1.le, by linarith [hη.2]⟩ d ht).symm⟩

variable (k) in
/-- **A centred graph has the class of the central dual graph.** -/
theorem IsCentred.netClass_eq {G : ColouredGraph C σ (range Δ.point)ᶜ}
    (H : IsCentred Δ o G.toGraphData η A ψ) (hη : η ∈ Ioo (0 : ℝ) (1 / 4)) :
    netClass k σ (Finsupp.single ((centralPlaces M).dualGraph Δ o A ψ) 1) = netClass k σ
        (Finsupp.single G 1) := by
  choose vf hs he hcol using H.star
  choose a ha hac hao p hp0 hpc hpI hpg using exists_halfEdge_crossPath hη vf hs he
  set γ := (centralPlaces M).crossPath Δ
  have hvx : ∀ f, G.vertex (vf f) = Δ.cell f squareCentre := fun f =>
    (hs f).2.2.2.1.trans (by simp [faceDisc])
  have hvinj : Injective vf := fun f g e => by
    by_contra hne
    exact Δ.cell_disjoint f g hne _ squareCentre_mem _ squareCentre_mem
      ((hvx f).symm.trans ((congrArg G.vertex e).trans (hvx g)))
  have hvsurj : Surjective vf := fun w => by
    obtain ⟨f, hf⟩ := H.vertex w
    exact ⟨f, G.vertex_injective ((hvx f).trans hf.symm)⟩
  -- the half-edges determine their darts
  have hainj : Injective a := fun d d' e => by
    have hmem : ∀ x, a x ∈ G.halfEdges (vf (M.face x)) := fun x => List.mem_of_getElem? (ha x)
    have h1 := (G.mem_halfEdges _ _).1 (hmem d)
    have h2 := (G.mem_halfEdges _ _).1 (hmem d')
    rw [← e] at h2
    have hf : M.face d = M.face d' := by
      refine hvinj ?_
      rcases hb : (a d).2 <;> rw [hb] at h1 h2
      · exact (h1 : G.target _ = _).symm.trans h2
      · exact (h1 : G.source _ = _).symm.trans h2
    have hlt : (sideIndex base d : ℕ) < (G.halfEdges (vf (M.face d))).length :=
      (List.getElem?_eq_some_iff.1 (ha d)).1
    have hi := (List.getElem?_inj hlt (G.nodup_halfEdges _)).1
      ((ha d).trans ((congrArg some e).trans ((ha d').symm.trans (by rw [hf]))))
    have h3 := getElem?_sideIdx (base := base) d
    rw [hi, hf, getElem?_sideIdx d', Option.some.injEq] at h3
    exact h3.symm
  -- the times
  have key : ∀ d, o.1 d = true → (a (M.flip d)).1 = (a d).1 ∧ ∃ Φ : ℝ → ℝ,
      StrictMonoOn Φ (Icc 0 1) ∧ ContinuousOn Φ (Icc 0 1) ∧ Φ 0 = 0 ∧ Φ 1 = 1 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, G.edge (a d).1 (Φ t) = γ d t := by
    intro d hod
    have hη2 : (0 : ℝ) < 1 / 2 - η := by linarith [hη.2]
    set l := 1 / 2 - η with hl0
    have hl : l < 1 / 2 := by linarith [hη.1, hl0]
    have hof : (a (M.flip d)).2 = false := by rw [hao, o.2, hod]; rfl
    have hot : (a d).2 = true := (hao d).trans hod
    have hoff : ∀ t ∈ Ioo (0 : ℝ) 1, γ d t ∉ range G.vertex := by
      rintro t ht ⟨w, hw⟩
      obtain ⟨f, hf⟩ := H.vertex w
      set D₀ := (centralPlaces M).dualGraph Δ o A ψ
      refine (D₀.edge_mem (edgeNumber M (M.edge d)) t ht).2 ⟨faceNumber M f, ?_⟩
      show Δ.cell _ _ = (centralPlaces M).crossPath Δ
        (positiveDart o ((edgeNumber M).symm (edgeNumber M (M.edge d)))) t
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, positiveDart_edge, if_pos hod]
      exact hf.symm.trans hw
    have hge : ∀ x t, G.germ (a x) t = G.edge (a x).1 (cond (a x).2 t (1 - t)) := fun _ _ => rfl
    have hleft : ∀ t ∈ Icc 0 l, p d (t / l) ∈ Icc (0 : ℝ) 1 ∧
        G.edge (a d).1 (p d (t / l)) = γ d t := by
      intro t ht
      have h1 : t / l ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hη2.le, (div_le_one hη2).2 ht.2⟩
      refine ⟨hpI d h1, ?_⟩
      have := hpg d _ h1
      rw [hge, hot, mul_div_cancel₀ _ hη2.ne'] at this
      exact this
    have hright : ∀ t ∈ Icc (1 - l) 1, 1 - p (M.flip d) ((1 - t) / l) ∈ Icc (0 : ℝ) 1 ∧
        G.edge (a (M.flip d)).1 (1 - p (M.flip d) ((1 - t) / l)) = γ d t := by
      intro t ht
      have h1 : (1 - t) / l ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith [ht.2]) hη2.le, (div_le_one hη2).2 (by linarith [ht.1])⟩
      refine ⟨⟨by linarith [(hpI (M.flip d) h1).2], by linarith [(hpI (M.flip d) h1).1]⟩, ?_⟩
      have := hpg (M.flip d) _ h1
      rw [hge, hof, mul_div_cancel₀ _ hη2.ne'] at this
      exact this.trans ((DualPlaces.crossPath_flip _ Δ d _).trans (by rw [sub_sub_cancel]))
    have hmid : ∀ t ∈ Icc l (1 - l), γ d t ∈ G.support := by
      intro t ht
      rcases le_total t (1 / 2) with h | h
      · have h1 := crossPath_eq_edgeKite (Δ := Δ) d (v := 1 / 2 - t)
          ⟨by linarith, by linarith [ht.1]⟩
        rw [sub_sub_cancel] at h1
        show γ d t ∈ _
        rw [show γ d t = _ from h1]
        exact H.strand d _ ⟨by linarith, by linarith [ht.1, hl0]⟩
      · have h1 := crossPath_eq_edgeKite (Δ := Δ) (M.flip d) (v := t - 1 / 2)
          ⟨by linarith, by linarith [ht.2]⟩
        rw [DualPlaces.crossPath_flip, show 1 - (1 / 2 - (t - 1 / 2)) = t by ring] at h1
        rw [show γ d t = _ from h1]
        exact H.strand _ _ ⟨by linarith, by linarith [ht.2, hl0]⟩
    have hIoo : Icc l (1 - l) ⊆ Ioo 0 1 := Icc_subset_Ioo hη2 (by linarith)
    have hγc : ContinuousOn (γ d) (Icc 0 1) :=
      continuousOn_iff_continuous_domRestrict.2 ((centralPlaces M).isPLPath_crossPath Δ d).1
    obtain ⟨e, m, hmc, hme⟩ := exists_edge_time G (by linarith : l ≤ 1 - l)
      (hγc.mono (hIoo.trans Ioo_subset_Icc_self))
      fun t ht => ⟨hmid t ht, hoff t (hIoo ht)⟩
    have hl1 : l ∈ Icc l (1 - l) := left_mem_Icc.2 (by linarith)
    have hl2 : 1 - l ∈ Icc l (1 - l) := right_mem_Icc.2 (by linarith)
    obtain ⟨e1, t1⟩ := eq_of_edge_eq G (hme l hl1).1 (hleft l (right_mem_Icc.2 hη2.le)).1
      ((hme l hl1).2.trans (hleft l (right_mem_Icc.2 hη2.le)).2.symm)
    obtain ⟨e2, t2⟩ := eq_of_edge_eq G (hme _ hl2).1 (hright _ (left_mem_Icc.2 (by linarith))).1
      ((hme _ hl2).2.trans (hright _ (left_mem_Icc.2 (by linarith))).2.symm)
    refine ⟨e2.trans e1.symm, ?_⟩
    let Φ : ℝ → ℝ := fun t =>
      if t ≤ l then p d (t / l) else if t ≤ 1 - l then m t else 1 - p (M.flip d) ((1 - t) / l)
    have hΦ1 : EqOn Φ (fun t => p d (t / l)) (Icc 0 l) := fun t ht => if_pos ht.2
    have hΦ2 : EqOn Φ m (Icc l (1 - l)) := fun t ht => by
      rcases ht.1.eq_or_lt with h | h
      · rw [← h]
        exact (if_pos le_rfl).trans t1
      · exact (if_neg h.not_ge).trans (if_pos ht.2)
    have hΦ3 : EqOn Φ (fun t => 1 - p (M.flip d) ((1 - t) / l)) (Icc (1 - l) 1) := fun t ht => by
      rcases ht.1.eq_or_lt with h | h
      · rw [← h]
        exact (hΦ2 hl2).trans t2.symm
      · exact (if_neg (by linarith : ¬ t ≤ l)).trans (if_neg h.not_ge)
    have hpt : ∀ t ∈ Icc (0 : ℝ) 1, Φ t ∈ Icc (0 : ℝ) 1 ∧ G.edge (a d).1 (Φ t) = γ d t := by
      intro t ht
      rcases le_total t l with h | h
      · rw [hΦ1 ⟨ht.1, h⟩]
        exact hleft t ⟨ht.1, h⟩
      rcases le_total t (1 - l) with h' | h'
      · rw [hΦ2 ⟨h, h'⟩, e1]
        exact ⟨Ioo_subset_Icc_self (hme t ⟨h, h'⟩).1, (hme t ⟨h, h'⟩).2⟩
      · rw [hΦ3 ⟨h', ht.2⟩, e1, ← e2]
        exact hright t ⟨h', ht.2⟩
    have h0 : Φ 0 = 0 := by
      rw [hΦ1 ⟨le_rfl, hη2.le⟩]
      simp [hp0]
    have h1 : Φ 1 = 1 := by
      rw [hΦ3 ⟨by linarith, le_rfl⟩]
      simp [hp0]
    have hcont : ContinuousOn Φ (Icc 0 1) := by
      have c1 : ContinuousOn Φ (Icc 0 l) := ((hpc d).comp (continuousOn_id.div_const l)
        fun t ht => ⟨div_nonneg ht.1 hη2.le, (div_le_one hη2).2 ht.2⟩).congr hΦ1
      have c3 : ContinuousOn Φ (Icc (1 - l) 1) := (continuousOn_const.sub
        ((hpc (M.flip d)).comp ((continuousOn_const.sub continuousOn_id).div_const l)
          fun t ht => ⟨div_nonneg (sub_nonneg.2 ht.2) hη2.le,
            (div_le_one hη2).2 (show 1 - t ≤ l by linarith [ht.1])⟩)).congr hΦ3
      have := (c1.union_of_isClosed (hmc.congr hΦ2) isClosed_Icc isClosed_Icc).union_of_isClosed
        c3 (isClosed_Icc.union isClosed_Icc) isClosed_Icc
      rwa [Icc_union_Icc_eq_Icc hη2.le (by linarith),
        Icc_union_Icc_eq_Icc (by linarith) (by linarith)] at this
    have hinner : ∀ t ∈ Ioo (0 : ℝ) 1, Φ t ∈ Ioo (0 : ℝ) 1 := by
      intro t ht
      obtain ⟨hI, he'⟩ := hpt t (Ioo_subset_Icc_self ht)
      refine ⟨hI.1.lt_of_ne' fun h => hoff t ht ?_, hI.2.lt_of_ne fun h => hoff t ht ?_⟩
      · exact ⟨G.source (a d).1, by rw [← G.edge_zero, ← h, he']⟩
      · exact ⟨G.target (a d).1, by rw [← G.edge_one, ← h, he']⟩
    have hinj : InjOn Φ (Icc 0 1) := by
      intro x hx y hy e
      have hb : ∀ z ∈ Icc (0 : ℝ) 1, z = 0 ∨ z = 1 ∨ z ∈ Ioo (0 : ℝ) 1 := fun z hz =>
        hz.1.eq_or_lt.imp Eq.symm fun h => hz.2.eq_or_lt.imp id fun h' => ⟨h, h'⟩
      rcases hb x hx with rfl | rfl | hx' <;> rcases hb y hy with rfl | rfl | hy'
      all_goals try rfl
      all_goals first
        | (rw [h0, h1] at e; linarith)
        | (rw [h0] at e; linarith [(hinner _ ‹_›).1])
        | (rw [h1] at e; linarith [(hinner _ ‹_›).2])
        | skip
      have hγe : γ d x = γ d y := by rw [← (hpt x hx).2, ← (hpt y hy).2, e]
      have hinjD := ((centralPlaces M).dualGraph Δ o A ψ).edge_injOn (edgeNumber M (M.edge d))
      refine hinjD hx' hy' ?_
      show (centralPlaces M).crossPath Δ
          (positiveDart o ((edgeNumber M).symm (edgeNumber M (M.edge d)))) x =
        (centralPlaces M).crossPath Δ
          (positiveDart o ((edgeNumber M).symm (edgeNumber M (M.edge d)))) y
      rwa [Equiv.symm_apply_apply, positiveDart_edge, if_pos hod]
    exact ⟨Φ, hcont.strictMonoOn_of_injOn_Icc zero_le_one (by rw [h0, h1]; exact zero_le_one)
      hinj, hcont, h0, h1, fun t ht => (hpt t ht).2⟩
  let pd : Fin (Nat.card E) → D := fun i => positiveDart o ((edgeNumber M).symm i)
  have hpd : ∀ i, M.edge (pd i) = (edgeNumber M).symm i ∧ o.1 (pd i) = true := fun i =>
    positiveDart_spec o _
  have heinj : Injective fun i => (a (pd i)).1 := fun i i' e => by
    have := hainj (Prod.ext (e : (a (pd i)).1 = (a (pd i')).1)
      (by rw [hao, hao, (hpd i).2, (hpd i').2]))
    exact (edgeNumber M).symm.injective (by rw [← (hpd i).1, ← (hpd i').1, this])
  have hesurj : Surjective fun i => (a (pd i)).1 := fun e => by
    obtain ⟨f, hf⟩ := hvsurj (G.source e)
    obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.1
      ((G.mem_halfEdges (vf f) (e, true)).2 hf.symm)
    have hi' : i < (_root_.StringNet.walk M (base.1 f)).length := by
      rw [← (hs f).2.2.1, List.length_map] at hi
      exact hi
    set d := (_root_.StringNet.walk M (base.1 f))[i]
    have hdf : M.face d = f :=
      (_root_.StringNet.mem_walk_base_iff M base.2 f d).1 (List.getElem_mem hi')
    have hid := sideIdx_eq hdf (List.getElem?_eq_getElem hi')
    have had : a d = (e, true) := by
      have h1 := ha d
      rw [hid, hdf, List.getElem?_eq_getElem hi, hie, Option.some.injEq] at h1
      exact h1.symm
    have hod : o.1 d = true := by rw [← hao, had]
    refine ⟨edgeNumber M (M.edge d), ?_⟩
    show (a (positiveDart o _)).1 = e
    rw [Equiv.symm_apply_apply, positiveDart_edge, if_pos hod, had]
  choose hflip Φ hΦm hΦc hΦ0 hΦ1 hΦe using key
  set vv := (faceNumber M).symm.trans (Equiv.ofBijective vf ⟨hvinj, hvsurj⟩)
  set ee := Equiv.ofBijective _ ⟨heinj, hesurj⟩
  refine netClass_eq_of_reparam ((centralPlaces M).dualGraph Δ o A ψ) G vv ee
    (fun i => Φ (pd i) (hpd i).2) (fun i => ?_) (fun i => ⟨hΦm _ _, hΦc _ _, hΦ0 _ _, hΦ1 _ _,
      fun t ht => hΦe _ _ t ht⟩) fun v => ?_
  · show G.colour (a (pd i)).1 = A ((edgeNumber M).symm i)
    rw [hac, (hpd i).1]
  set f := (faceNumber M).symm v
  refine ⟨hvx f, ?_, ?_⟩
  · suffices G.halfEdges (vf f) = (_root_.StringNet.walk M (base.1 f)).map fun d =>
        ((a (pd (edgeNumber M (M.edge d)))).1, o.1 d) by
      show _ = ((_root_.StringNet.walk M (base.1 f)).map (dualHalfEdge o)).map _
      erw [List.map_map]
      exact this
    refine List.ext_getElem? fun i => ?_
    rw [List.getElem?_map]
    rcases hi : (_root_.StringNet.walk M (base.1 f))[i]? with _ | d
    · have := List.getElem?_eq_none_iff.1 hi
      refine List.getElem?_eq_none_iff.2 ?_
      rw [← (hs f).2.2.1, List.length_map]
      exact this
    have hdf : M.face d = f :=
      (_root_.StringNet.mem_walk_base_iff M base.2 f d).1 (List.mem_of_getElem? hi)
    have h1 := ha d
    rw [sideIdx_eq hdf hi, hdf] at h1
    rw [h1, Option.map_some, Option.some.injEq]
    show a d = ((a (positiveDart o ((edgeNumber M).symm (edgeNumber M (M.edge d))))).1, o.1 d)
    rw [Equiv.symm_apply_apply, positiveDart_edge]
    refine Prod.ext ?_ (hao d)
    cases hod : o.1 d
    · have h2 := hflip (M.flip d) (by rw [o.2, hod]; rfl)
      rw [M.flip_flip] at h2
      simpa using h2
    · simp
  · obtain ⟨hc1, hc2⟩ := hcol f
    have hE : ((centralPlaces M).dualGraph Δ o A ψ).ends v = G.ends (vf f) := by
      rw [he f]
      show (((_root_.StringNet.walk M (base.1 f)).map (dualHalfEdge o)).map
        fun x => (A ((edgeNumber M).symm x.1), x.2)) = _
      simp [Function.comp_def]
    refine ⟨hE, ?_⟩
    show (ψ f ≫ eqToHom (dualWord_eq o A _).symm) ≫ eqToHom (congrArg lineObj hE) =
      G.vertexColour (vf f)
    simp only [← hc2, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

end BordismPresentation.StringNets
