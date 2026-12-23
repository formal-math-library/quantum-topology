import Canon.Lemmas.BordismPresentation.StringNet.Marked.RayExit
import Canon.Lemmas.BordismPresentation.StringNet.Marked.Recentred

/-!
# The discs at the centres of a marked dual graph

A graph that runs along straight strands across the edges and straight edges from the marked points
is one vertex with straight legs in every shrunk polygon, also in polygons with moved centres.

## Main results

* `BordismPresentation.StringNets.IsRecentred.isStar`: the star in a shrunk polygon.
* `BordismPresentation.StringNets.isStar_markedDualData`: the star round the centre.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u t

variable {C : Type u} {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {D V E F : Type t} [Finite D] {σ : SurfaceOrientation S}
  {M : CombinatorialMapB D V E F} {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {o : _root_.StringNet.Orientation M} {Φ : Set F} {η : ℝ} {A : E → C} {Y : Φ → C}
  {p : Option D → ℂ}

/-- The half-edges at a centre and their legs. -/
theorem rayLegs_cases {f : F} {i : ℕ} {b : (E ⊕ Φ) × Bool} {x : Leg C}
    (hb : (markedHalfEdges base o Φ (.inl f))[i]? = some b)
    (hx : (rayLegs base o A Y p f)[i]? = some x) :
    (∃ hf : f ∈ Φ, b = (.inr ⟨f, hf⟩, false) ∧ x.point = p none) ∨
      ∃ d, M.face d = f ∧ b = (.inl (M.edge d), o.1 d) ∧ x.point = p (some d) := by
  have hside : ∀ j : ℕ, ((_root_.StringNet.walk M (base.1 f)).map fun d =>
      ((.inl (M.edge d) : E ⊕ Φ), o.1 d))[j]? = some b →
      ((_root_.StringNet.walk M (base.1 f)).map fun d =>
        (⟨p (some d), (A (M.edge d), o.1 d)⟩ : Leg C))[j]? = some x →
      ∃ d, M.face d = f ∧ b = (.inl (M.edge d), o.1 d) ∧ x.point = p (some d) := by
    intro j h1 h2
    rw [List.getElem?_map, Option.map_eq_some_iff] at h1 h2
    obtain ⟨d, hd, rfl⟩ := h1
    obtain ⟨d', hd', rfl⟩ := h2
    obtain rfl := Option.some_injective _ (hd.symm.trans hd')
    exact ⟨d, (_root_.StringNet.mem_walk_base_iff M base.2 f d).1 (List.mem_of_getElem? hd), rfl,
      rfl⟩
  by_cases hf : f ∈ Φ <;> simp only [markedHalfEdges, rayLegs, markEnds, hf, dif_pos, dif_neg,
    not_false_eq_true, List.map_cons, List.map_nil, List.nil_append, List.cons_append] at hb hx
  · rcases i with _ | j
    · obtain rfl := Option.some_injective _ hb
      obtain rfl := Option.some_injective _ hx
      exact .inl ⟨hf, rfl, rfl⟩
    · exact .inr (hside j hb hx)
  · exact .inr (hside i hb hx)

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [Preadditive C]
  (Δ : CellDecomposition σ M base) (ψ : ∀ f, 𝟙_ C ⟶ lineObj (faceEnds base o Y A f))

/-- The half-edge across a dart runs along the crossing path of that dart. -/
theorem germ_markedDualData_inl (d : D) (t : ℝ) :
    (markedDualData Δ o A Y ψ).germ (markedEdgeNumber M Φ (.inl (M.edge d)), o.1 d) t =
      (centralPlaces M).crossPath Δ d t := by
  rw [GraphData.germ, markedDualData_edge, Sum.elim_inl, positiveDart_edge]
  cases h : o.1 d
  · simp [DualPlaces.crossPath_flip]
  · simp

/-- The edge from a marked point runs straight to the centre. -/
theorem germ_markedDualData_inr (f : Φ) (b : Bool) (t : ℝ) :
    (markedDualData Δ o A Y ψ).germ (markedEdgeNumber M Φ (.inr f), b) t =
      markedArc Δ f (cond b t (1 - t)) := by
  rw [GraphData.germ, markedDualData_edge, Sum.elim_inr]

/-- The points of the dual graph. -/
theorem support_markedDualData : (markedDualData Δ o A Y ψ).support = dualPoints Δ Φ := by
  have hd : ∀ d, ∀ t ∈ Icc (0 : ℝ) 1, (centralPlaces M).crossPath Δ d t ∈
      (markedDualData Δ o A Y ψ).support := fun d t ht => by
    rw [← germ_markedDualData_inl Δ ψ]
    refine edge_mem_support _ _ ?_
    cases o.1 d
    · exact ⟨sub_nonneg.2 ht.2, sub_le_self 1 ht.1⟩
    · exact ht
  refine Subset.antisymm (union_subset ?_ (iUnion_subset fun i => ?_))
    (union_subset (iUnion_subset fun d => ?_) (iUnion_subset fun f => ?_))
  · rintro _ ⟨i, rfl⟩
    obtain ⟨f | f, rfl⟩ := (markedVertexNumber M Φ).surjective i <;> rw [markedDualData_vertex]
    · refine .inl (mem_iUnion.2 ⟨base.1 f, 0, ⟨le_rfl, zero_le_one⟩, ?_⟩)
      rw [DualPlaces.crossPath, if_pos (by norm_num), mul_zero, DualPlaces.halfPath_zero, base.2]
      rfl
    · exact .inr (mem_iUnion.2 ⟨f, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
  · obtain ⟨e | f, rfl⟩ := (markedEdgeNumber M Φ).surjective i <;> rw [markedDualData_edge]
    · exact fun x hx => .inl (mem_iUnion.2 ⟨positiveDart o e, hx⟩)
    · exact fun x hx => .inr (mem_iUnion.2 ⟨f, hx⟩)
  · rintro _ ⟨t, ht, rfl⟩
    exact hd d t ht
  · rintro _ ⟨t, ht, rfl⟩
    rw [show markedArc Δ f t = _ from (germ_markedDualData_inr Δ ψ f true t).symm]
    exact edge_mem_support _ _ ht

variable {Δ}

/-- **The star in a shrunk polygon with moved centre**: if the ray of every half-edge leaves the
shrunk polygon at the point `p`, the graph is there one vertex with straight legs to these
points. -/
theorem IsRecentred.isStar {Δ' : CellDecomposition σ M base} {m : ℂ}
    (hη : η ∈ Ioo (0 : ℝ) (1 / 2)) (h : IsRecentred Δ Δ' (shrink η m)) (hm : m ∈ openUnitSquare)
    (hp : ∀ y, p y ∈ frontier unitSquare ∧ ∃ r ∈ Ioo (0 : ℝ) 1,
      shrink η (p y) = (1 - r) • shrink η m + r • rayEnd base y) (f : F) :
    (markedDualData Δ o A Y ψ).IsStar (faceDisc Δ' η f) unitSquare (markedVertexNumber M Φ (.inl f))
      m ((rayLegs base o A Y p f).map Leg.point) := by
  set v := markedVertexNumber M Φ (.inl f) with hv
  have hshr : ∀ w ∈ unitSquare, shrink η w ∈ openUnitSquare := fun w hw =>
    homothety_mem_openUnitSquare ⟨by linarith [hη.2], by linarith [hη.1]⟩ hw
  have ha := hshr m (openUnitSquare_subset hm)
  have hh : (markedDualData Δ o A Y ψ).halfEdges v =
      (markedHalfEdges base o Φ (.inl f)).map fun b => (markedEdgeNumber M Φ b.1, b.2) := by
    show List.map _ (markedHalfEdges base o Φ ((markedVertexNumber M Φ).symm v)) = _
    rw [hv, Equiv.symm_apply_apply]
  have hcell : ∀ g, Δ'.cell g (shrink η m) = Δ.cell g squareCentre := fun g => by
    have := h g 0 ⟨le_rfl, zero_le_one⟩ 0 zero_mem_rim
    simpa using this
  choose hfr r hr hpr using hp
  have hleg : ∀ y, ∀ t ∈ Icc (0 : ℝ) 1, faceDisc Δ' η f ((1 - t : ℝ) * m + (t : ℝ) * p y) =
      Δ'.cell f ((1 - r y * t) • shrink η m + (r y * t) • rayEnd base y) := fun y t _ => by
    rw [faceDisc, Function.comp_apply, shrink_segment_point, hpr]
    congr 1
    module
  have hmul : ∀ y, ∀ t ∈ Icc (0 : ℝ) 1, r y * t ∈ Icc (0 : ℝ) 1 := fun y t ht =>
    ⟨mul_nonneg (hr y).1.le ht.1, mul_le_one₀ (hr y).2.le ht.1 ht.2⟩
  refine ⟨interior_unitSquare.symm ▸ hm, fun z hz => ?_, ?_, ?_, fun i b z hb hz => ?_,
    fun w hw => ?_, fun e t ht he => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
    rcases List.mem_append.1 hx with hx | hx <;> obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exacts [hfr _, hfr _]
  · have := congrArg List.length ((map_colour_rayLegs (base := base) (o := o) (A := A) (Y := Y)
      p f).trans (map_markedHalfEdges o A Y f).symm)
    rw [List.length_map] at this ⊢
    exact this.trans (((List.length_map _).trans (List.length_map _).symm).trans
      (congrArg List.length hh).symm)
  · exact (markedDualData_vertex ..).trans (hcell f).symm
  · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 ((List.getElem?_map ..).symm.trans hz)
    obtain ⟨b, hb', rfl⟩ := Option.map_eq_some_iff.1
      ((List.getElem?_map ..).symm.trans ((congrArg (·[i]?) hh).symm.trans hb))
    rcases rayLegs_cases hb' hx with ⟨hf, rfl, hx0⟩ | ⟨d, rfl, rfl, hxd⟩
    · refine ⟨fun t => r none * t, mul_zero _, fun x _ y _ h => mul_lt_mul_of_pos_left h (hr _).1,
        by fun_prop, hmul none, fun t ht => (germ_markedDualData_inr ..).trans ?_⟩
      rw [hx0, hleg none t ht, cond_false, h.markedArc_eq (⟨f, hf⟩ : Φ)
        ⟨sub_nonneg.2 (hmul none t ht).2, sub_le_self 1 (hmul none t ht).1⟩]
      simp [rayEnd]
    · refine ⟨fun t => r (some d) * t / 2, by simp, fun x _ y _ h => by
        have := mul_lt_mul_of_pos_left h (hr (some d)).1
        simp only
        linarith, by fun_prop, fun t ht => ?_, fun t ht => (germ_markedDualData_inl ..).trans ?_⟩
      · have := hmul (some d) t ht
        exact ⟨by linarith [this.1], by linarith [this.2]⟩
      · have := hmul (some d) t ht
        rw [hxd, hleg (some d) t ht,
          h.crossPath_eq ha d ⟨by linarith [this.1], by linarith [this.2]⟩, DualPlaces.crossPath,
          if_pos (by linarith [this.2]), mul_div_cancel₀ _ two_ne_zero]
        rfl
  · obtain ⟨x, rfl⟩ := (markedVertexNumber M Φ).surjective w
    rw [markedDualData_vertex] at hw
    obtain ⟨z, hz, e⟩ := hw
    rcases x with g | g
    · refine congrArg _ (congrArg Sum.inl ?_)
      by_contra hne
      exact Δ'.cell_disjoint _ _ hne _ ha _ (hshr z hz) ((hcell g).trans e.symm)
    · refine absurd (.inl ⟨M.vert (base.1 g), ?_⟩) (Δ'.cell_notMem f _ (hshr z hz))
      have := (h.markedArc_eq g ⟨le_rfl, zero_le_one⟩).symm.trans e.symm
      rw [← markedArc_zero Δ' g, markedArc, zero_smul]
      rwa [zero_smul] at this
  · obtain ⟨w, hw, e'⟩ := he
    obtain ⟨y, hy, hyΦ, s, hs, hws⟩ := h.exists_ray (Φ := Φ) ha (hshr w hw)
      (by rw [← support_markedDualData Δ ψ]; exact e' ▸ edge_mem_support _ e ht)
    refine ⟨p y, ?_, w, mem_segment_of_rayExit hη hm (hfr y) (hr y).1 hs (hpr y) hw hws, e'⟩
    rcases y with _ | d
    · exact List.mem_map.2 ⟨⟨p none, (Y ⟨f, hyΦ rfl⟩, false)⟩, List.mem_append_left _
        (List.mem_map.2 ⟨_, by simp [markEnds, hyΦ], rfl⟩), rfl⟩
    · exact List.mem_map.2 ⟨_, List.mem_append_right _ (List.mem_map.2 ⟨d,
        (_root_.StringNet.mem_walk_base_iff M base.2 f d).2 (hy d rfl), rfl⟩), rfl⟩

/-- **The star at the centre of a face.** -/
theorem isStar_markedDualData (hη : η ∈ Ioo (0 : ℝ) (1 / 4)) (f : F) :
    (markedDualData Δ o A Y ψ).IsStar (faceDisc Δ η f) unitSquare (markedVertexNumber M Φ (.inl f))
      squareCentre ((faceLegs base o η A Y f).map Leg.point) := by
  have hη2 : η ∈ Ioo (0 : ℝ) (1 / 2) := ⟨hη.1, by linarith [hη.2]⟩
  have hc : shrink η squareCentre = squareCentre := AffineMap.homothety_apply_same _ _
  refine IsRecentred.isStar ψ hη2 (fun f t _ z _ => by rw [hc]) squareCentre_mem
    (fun y => ?_) f
  have hy : (y.elim 0 fun d => sideLinePoint base η d (1 / 2)) = rayEnd base y := by
    rcases y with _ | d
    · rfl
    · exact (centralPlaces_sidePoint hη2.2 d).symm
  obtain ⟨h1, h2⟩ := rayEnd_mem (base := base) y
  rw [hy, hc, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
  exact ⟨⟨subset_closure h1, fun h => h2 (interior_unitSquare ▸ h)⟩, 1 - 2 * η,
    ⟨by linarith [hη2.2], by linarith [hη.1]⟩, by module⟩

end BordismPresentation.StringNets
