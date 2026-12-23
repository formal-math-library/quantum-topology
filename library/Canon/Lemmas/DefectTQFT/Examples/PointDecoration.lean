import Canon.Lemmas.DefectTQFT.Examples.PointDual
import Canon.Lemmas.DefectTQFT.Orbifold.DualParts
import Canon.Lemmas.DefectTQFT.Orbifold.OneDimensional

/-!
# The decorated duals of triangulated bordisms of points

With the first label on lines the decorated dual of every triangulated bordism of manifolds of
dimension zero is a bordism between those of its ends: a barycentre of an edge separates two
lines, a vertex off the ends joins two, and a vertex of an end has one line.

## Main results

* `DefectTQFT.PointModel.exists_bordism_firstLabel`: these bordisms.
-/

noncomputable section

namespace DefectTQFT.PointModel

open StratifiedComplex Finset

variable {N : ℕ}

/-- Distinct sets have distinct numbers. -/
theorem barycentreNumber_injective : Function.Injective (barycentreNumber (N := N)) :=
  fun s s' h => by rw [← vertexSetOf_barycentreNumber s, h, vertexSetOf_barycentreNumber]

theorem endBarycentre_vertex {X : BordismB.ClosedOrientedManifold 0} {τ : OrderedTriangulation X}
    (f : Fin τ.toTriangulation.numVertices → Fin N) (i : Fin τ.toTriangulation.numVertices) :
    OrbifoldLabels.endBarycentre f (barycentreNumber {i}) = barycentreNumber {f i} := by
  rw [OrbifoldLabels.endBarycentre, vertexSetOf_barycentreNumber, image_singleton]

variable {c : ℕ} {K : PreAbstractSimplicialComplex (Fin N)} {σ : Finset (Fin N) → ℤˣ}

/-- The label of a barycentre. -/
theorem label_barycentre {s : Finset (Fin N)} (hs : s ∈ K.faces) (hc : s.card + c ≤ 2) :
    ((lineTuple true).dualComplex c K σ).label {barycentreNumber s} =
      some ((lineTuple true).stratum s.card (σ s)) := by
  have hch : chainOf N {barycentreNumber s} = {s} := by
    rw [chainOf, image_singleton, vertexSetOf_barycentreNumber]
  have hd : dualCell ({s} : Finset (Finset (Fin N))) = s := by simp [dualCell]
  show OrbifoldLabels.dualLabel _ c K σ _ = _
  rw [OrbifoldLabels.dualLabel, if_pos, hch, hd]
  refine ⟨⟨fun x hx => ?_, ?_⟩, fun r hr => ?_⟩
  · rw [mem_singleton.1 hx, vertexSetOf_barycentreNumber]
  · rw [hch]
    exact ⟨singleton_nonempty _, by simpa using hs, by simp [IsChain]⟩
  · rw [hch, mem_singleton] at hr
    exact hr ▸ hc

/-- The vertices of a decorated dual are the barycentres. -/
theorem exists_of_mem_vertices {v : ℕ} (hv : v ∈ ((lineTuple true).dualComplex c K σ).vertices) :
    ∃ s ∈ K.faces, s.card + c ≤ 2 ∧ barycentreNumber s = v := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hv
  change OrbifoldLabels.dualLabel (lineTuple true) c K σ {v} = some x at hx
  unfold OrbifoldLabels.dualLabel at hx
  split_ifs at hx with h
  exact ⟨_, h.1.2.2.1 _ (mem_image_of_mem _ (mem_singleton_self v)),
    h.2 _ (mem_image_of_mem _ (mem_singleton_self v)), h.1.1 v (mem_singleton_self v)⟩

/-- Two neighbours in a decorated dual are barycentres of comparable simplices. -/
theorem exists_of_isSome_pair {s : Finset (Fin N)} {w : ℕ}
    (h : (((lineTuple true).dualComplex c K σ).label {barycentreNumber s, w}).isSome)
    (hw : w ≠ barycentreNumber s) :
    ∃ r ∈ K.faces, r.card + c ≤ 2 ∧ barycentreNumber r = w ∧ (s ⊂ r ∨ r ⊂ s) := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h
  change OrbifoldLabels.dualLabel (lineTuple true) c K σ _ = some x at hx
  unfold OrbifoldLabels.dualLabel at hx
  split_ifs at hx with h
  have hwmem : w ∈ ({barycentreNumber s, w} : Finset ℕ) := by simp
  have e := h.1.1 w hwmem
  have hne : s ≠ vertexSetOf N w := fun hs => hw (by rw [← e, ← hs])
  refine ⟨_, h.1.2.2.1 _ (mem_image_of_mem _ hwmem), h.2 _ (mem_image_of_mem _ hwmem), e, ?_⟩
  have hs : s ∈ chainOf N {barycentreNumber s, w} :=
    mem_image.2 ⟨_, mem_insert_self _ _, vertexSetOf_barycentreNumber s⟩
  exact (h.1.2.2.2 hs (mem_image_of_mem _ hwmem) hne).imp (fun h => h.ssubset_of_ne hne)
    fun h => h.ssubset_of_ne (Ne.symm hne)

/-- The number of a vertex is below that of an edge at it. -/
theorem barycentreNumber_lt {a b : Fin N} (hab : a ≠ b) :
    barycentreNumber {a} < barycentreNumber {a, b} := by
  simp [barycentreNumber, sum_pair hab]

/-- A vertex and an edge at it carry a line, with the sign of the listing from the vertex on. -/
theorem pair_vertex_edge {a b : Fin N} (hab : a ≠ b) (he : {a, b} ∈ K.faces) :
    ((lineTuple true).dualComplex 0 K σ).label {barycentreNumber {a}, barycentreNumber {a, b}} =
        some lineLabel ∧
      ((lineTuple true).dualComplex 0 K σ).orient
          {barycentreNumber {a}, barycentreNumber {a, b}} =
        if a < b then σ {a, b} else -σ {a, b} := by
  have ha : ({a} : Finset (Fin N)) ∈ K.faces :=
    (K.isRelLowerSet_faces he).2 (by simp) (singleton_nonempty a)
  set u : Finset ℕ := {barycentreNumber {a}, barycentreNumber {a, b}}
  have hch : chainOf N u = {{a}, {a, b}} := by
    rw [chainOf, image_insert, image_singleton, vertexSetOf_barycentreNumber,
      vertexSetOf_barycentreNumber]
  have hd : dualCell (chainOf N u) = {a} := by
    rw [hch, dualCell, dif_pos (insert_nonempty _ _)]
    exact le_antisymm (inf'_le id (mem_insert_self _ _)) (le_inf' _ id fun r hr => by
      rcases mem_insert.1 hr with rfl | hr
      · exact le_rfl
      · simp [mem_singleton.1 hr])
  have hl : ((lineTuple true).dualComplex 0 K σ).label u = some lineLabel := by
    show OrbifoldLabels.dualLabel _ 0 K σ _ = _
    rw [OrbifoldLabels.dualLabel, if_pos, hd, card_singleton]
    · rfl
    refine ⟨⟨fun x hx => ?_, ?_⟩, fun r hr => ?_⟩
    · rcases mem_insert.1 hx with rfl | hx
      · rw [vertexSetOf_barycentreNumber]
      · rw [mem_singleton.1 hx, vertexSetOf_barycentreNumber]
    · rw [hch]
      refine ⟨insert_nonempty _ _, fun r hr => ?_, fun r hr r' hr' hne => ?_⟩
      · rcases mem_insert.1 hr with rfl | hr
        · exact ha
        · exact mem_singleton.1 hr ▸ he
      · simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hr hr'
        rcases hr with rfl | rfl <;> rcases hr' with rfl | rfl <;> simp at hne ⊢
    · rw [hch] at hr
      rcases mem_insert.1 hr with rfl | hr
      · simp
      · simp [mem_singleton.1 hr, card_pair hab]
  have htop : u.card + 0 = (lineLabel.1 : ℕ) + 1 := by
    rw [card_pair (barycentreNumber_lt hab).ne]
    rfl
  refine ⟨hl, (if_pos ⟨lineLabel, hl, htop⟩).trans ?_⟩
  have hsort : u.sort (· ≤ ·) = [barycentreNumber {a}, barycentreNumber {a, b}] := by
    rw [sort_insert (r := (· ≤ ·)) (fun x hx => by rw [mem_singleton.1 hx]; exact
      (barycentreNumber_lt hab).le) (by simp [(barycentreNumber_lt hab).ne]), sort_singleton]
  have hdiff : ({a, b} : Finset (Fin N)) \ {a} = {b} := by
    ext x
    simp only [mem_sdiff, mem_insert, mem_singleton]
    exact ⟨fun h => h.1.resolve_left h.2, fun h => ⟨Or.inr h, h ▸ hab.symm⟩⟩
  rw [hd, hsort, card_singleton]
  simp only [List.map_cons, List.map_nil, vertexSetOf_barycentreNumber, dualOrientation, flagSign,
    flagList,
    Finset.sdiff_empty, hdiff, sort_singleton, card_singleton, Nat.sub_self, zero_mul, pow_zero,
    one_mul, List.cons_append, List.nil_append, List.length_singleton, endFactor, listingSign,
    inversions, List.countP_cons, List.countP_nil, List.toFinset_cons, List.toFinset_nil,
    insert_empty_eq]
  rcases lt_trichotomy a b with h | h | h
  · simp [h, h.le]
  · exact absurd h hab
  · simp [h, not_lt.2 h.le]

variable {X Y : BordismB.ClosedOrientedManifold 0} {W : BordismB X Y}
  {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}
  (t : BordismTriangulation W τ₁ τ₂)

/-- The vertices of the dual of an end: one at each vertex, on a line, with its sign. -/
theorem end_vertices {S : BordismB.ClosedOrientedManifold 0} (τ : OrderedTriangulation S) :
    (∀ v ∈ ((lineTuple true).dualObjectComplex τ).vertices,
        ∃ i : Fin τ.toTriangulation.numVertices, barycentreNumber {i} = v) ∧
      ∀ i : Fin τ.toTriangulation.numVertices,
        ((lineTuple true).dualObjectComplex τ).label {barycentreNumber {i}} = some lineLabel ∧
        ((lineTuple true).dualObjectComplex τ).orient {barycentreNumber {i}} =
          τ.sign (vertexFace τ.toTriangulation i) := by
  refine ⟨fun v hv => ?_, fun i => ?_⟩
  · obtain ⟨s, hs, hc, rfl⟩ := exists_of_mem_vertices hv
    obtain ⟨i, rfl⟩ := card_eq_one.1 (le_antisymm (by omega : s.card ≤ 1)
      (τ.toTriangulation.nonempty_of_mem s hs).card_pos)
    exact ⟨i, rfl⟩
  · have hl : ((lineTuple true).dualObjectComplex τ).label {barycentreNumber {i}} =
        some lineLabel := by
      refine (label_barycentre (τ.toTriangulation.singleton_mem i) (by simp)).trans ?_
      rw [card_singleton]
      rfl
    refine ⟨hl, (if_pos ⟨lineLabel, hl, rfl⟩).trans ?_⟩
    have hd : dualCell (chainOf τ.toTriangulation.numVertices {barycentreNumber {i}}) = {i} := by
      rw [chainOf, image_singleton, vertexSetOf_barycentreNumber]
      simp [dualCell]
    rw [hd]
    simp only [card_singleton, sort_singleton, List.map_cons, List.map_nil,
      vertexSetOf_barycentreNumber, dualOrientation, flagSign, flagList, Finset.sdiff_empty,
      List.append_nil, List.length_nil, mul_zero, pow_zero, one_mul, endFactor, listingSign,
      inversions, List.countP_nil, add_zero, mul_one, List.toFinset_cons, List.toFinset_nil,
      insert_empty_eq]
    rw [extendSign, dif_pos ⟨τ.toTriangulation.singleton_mem i, card_singleton i⟩]
    exact (congrArg (· * _) (neg_one_sq (R := ℤˣ))).trans (one_mul _)

/-- An edge at a vertex and the other vertex, with the sign of their line. -/
theorem orient_edgeAt {a : Fin t.toTriangulation.numVertices} {e : t.toTriangulation.Simplex 1}
    (he : e ∈ t.edgesAt a) :
    barycentreNumber {a} < barycentreNumber e.1 ∧
      ((lineTuple true).dualBordismComplex t).label {barycentreNumber {a}, barycentreNumber e.1} =
        some lineLabel ∧
      (((lineTuple true).dualBordismComplex t).orient
        {barycentreNumber {a}, barycentreNumber e.1} : ℤ) = t.edgeSign a e := by
  have hcard : e.1.card = 2 := e.2.2
  obtain ⟨-, hae⟩ := mem_filter.1 he
  obtain ⟨b, hb⟩ := card_eq_one.1 (show (e.1.erase a).card = 1 by
    rw [card_erase_of_mem hae, hcard])
  have hbe : b ∈ e.1 ∧ b ≠ a := by
    have := mem_erase.1 (hb ▸ mem_singleton_self b : b ∈ e.1.erase a)
    exact ⟨this.2, this.1⟩
  have hab : a ≠ b := hbe.2.symm
  have hee : e.1 = {a, b} := by rw [← insert_erase hae, hb]
  have hface :
      ({a, b} : Finset _) ∈ t.toTriangulation.complex.toPreAbstractSimplicialComplex.faces :=
    hee ▸ e.2.1
  obtain ⟨hl, ho⟩ := pair_vertex_edge (σ := extendSign t.sign) hab hface
  rw [hee]
  refine ⟨barycentreNumber_lt hab, hl, ?_⟩
  show ((((lineTuple true).dualComplex 0 _ (extendSign t.sign)).orient _ : ℤˣ) : ℤ) = _
  rw [ho, ← hee, extendSign, dif_pos ⟨e.2.1, hcard⟩, Subtype.coe_eta]
  have hm : (e.vertex 0 = a ∨ e.vertex 0 = b) ∧ (e.vertex 1 = a ∨ e.vertex 1 = b) := by
    have h : ∀ i, e.vertex i = a ∨ e.vertex i = b := fun i => by
      have h := Finset.ext_iff.1 hee (e.vertex i)
      simpa using h.1 (orderEmbOfFin_mem _ _ _)
    exact ⟨h 0, h 1⟩
  have hlt : e.vertex 0 < e.vertex 1 := e.vertex.strictMono (by decide)
  rcases hm with ⟨h0 | h0, h1 | h1⟩ <;> rw [h0, h1] at hlt
  · exact absurd hlt (lt_irrefl a)
  · rw [if_pos hlt, BordismTriangulation.edgeSign, if_pos h0]
  · rw [if_neg (not_lt.2 hlt.le), BordismTriangulation.edgeSign, if_neg (h0 ▸ hab.symm),
      if_pos h1, Units.val_neg]
  · exact absurd hlt (lt_irrefl b)

/-- The shuffle sign of two vertices. -/
theorem shuffleSign_singletons (w v : ℕ) :
    shuffleSign {w} {v} = if v < w then -1 else 1 := by
  unfold shuffleSign
  rw [singleton_product_singleton, filter_singleton]
  split_ifs <;> simp

/-- The dual of a triangulated bordism of points is a bordism between the duals of its ends. -/
theorem exists_bordism_firstLabel :
    ∃ B : DefectBordism (objOf ((lineTuple true).dualObjectComplex τ₁))
        (objOf ((lineTuple true).dualObjectComplex τ₂)),
      B.complex = (lineTuple true).dualBordismComplex t ∧
        B.inMap = OrbifoldLabels.endBarycentre t.inVertex ∧
        B.outMap = OrbifoldLabels.endBarycentre t.outVertex := by
  classical
  set P := (lineTuple true).dualBordismComplex t with hP
  have hinj : ∀ {S : BordismB.ClosedOrientedManifold 0} {τ : OrderedTriangulation S}
      {f : Fin τ.toTriangulation.numVertices → Fin t.toTriangulation.numVertices},
      StrictMono f → Set.InjOn (OrbifoldLabels.endBarycentre f)
        ((lineTuple true).dualObjectComplex τ).vertices := by
    intro S τ f hf v hv v' hv' h
    obtain ⟨i, rfl⟩ := (end_vertices τ).1 v hv
    obtain ⟨i', rfl⟩ := (end_vertices τ).1 v' hv'
    rw [endBarycentre_vertex, endBarycentre_vertex] at h
    rw [hf.injective (singleton_injective (barycentreNumber_injective h))]
  have hlabel : ∀ {S : BordismB.ClosedOrientedManifold 0} {τ : OrderedTriangulation S}
      (f : Fin τ.toTriangulation.numVertices → Fin t.toTriangulation.numVertices),
      ∀ s ∈ ((lineTuple true).dualObjectComplex τ).faces,
        P.label (s.image (OrbifoldLabels.endBarycentre f)) =
          ((lineTuple true).dualObjectComplex τ).label s := by
    intro S τ f s hs
    obtain ⟨v, rfl⟩ := card_eq_one.1 (isDiscrete_of_le _ le_rfl s hs)
    obtain ⟨i, rfl⟩ := (end_vertices τ).1 v hs
    rw [image_singleton, endBarycentre_vertex, ((end_vertices τ).2 i).1]
    refine (label_barycentre (t.toTriangulation.singleton_mem _) (by simp)).trans ?_
    rw [card_singleton]
    rfl
  have hnb : ∀ a w, w ≠ barycentreNumber {a} →
      (P.label {barycentreNumber {a}, w}).isSome →
      ∃ e ∈ t.edgesAt a, barycentreNumber e.1 = w := by
    intro a w hw h
    obtain ⟨r, hr, hc, rfl, hsub | hsub⟩ := exists_of_isSome_pair h hw
    · have h2 := card_lt_card hsub
      rw [card_singleton] at h2
      exact ⟨⟨r, hr, by omega⟩, mem_filter.2 ⟨mem_univ _, singleton_subset_iff.1 hsub.1⟩, rfl⟩
    · have h2 := card_lt_card hsub
      rw [card_singleton, Nat.lt_one_iff, card_eq_zero] at h2
      exact absurd h2 (t.toTriangulation.nonempty_of_mem r hr).ne_empty
  have hcone : ∀ {S : BordismB.ClosedOrientedManifold 0} {τ : OrderedTriangulation S}
      (f : Fin τ.toTriangulation.numVertices → Fin t.toTriangulation.numVertices) (κ : ℤˣ),
      (∀ i, ∃ e, t.edgesAt (f i) = {e} ∧
        t.edgeSign (f i) e = -((κ * τ.sign (vertexFace τ.toTriangulation i) : ℤˣ) : ℤ)) →
      ∀ v ∈ ((lineTuple true).dualObjectComplex τ).vertices,
        EquivalentRel (((lineTuple true).dualObjectComplex τ).link v).faces
          (P.link (OrbifoldLabels.endBarycentre f v), OrbifoldLabels.endBarycentre f)
          (((lineTuple true).dualObjectComplex τ).endCone v κ, (· + 1)) := by
    intro S τ f κ hf v hv
    obtain ⟨i, rfl⟩ := (end_vertices τ).1 v hv
    obtain ⟨e, he, hes⟩ := hf i
    obtain ⟨hlt, hl, ho⟩ := orient_edgeAt t (he ▸ mem_singleton_self e : e ∈ t.edgesAt (f i))
    rw [endBarycentre_vertex]
    refine equivalentRel_link_endCone _ _ (a := barycentreNumber e.1) _
      ((end_vertices τ).2 i).1 hlt.ne' hl (fun w hw h => ?_) ?_
    · obtain ⟨e', he', rfl⟩ := hnb _ w hw h
      rw [he, mem_singleton] at he'
      rw [he']
    · rw [shuffleSign_singletons, if_pos hlt, ((end_vertices τ).2 i).2, ← Units.val_inj,
        Units.val_mul, hP, ho, hes, Units.val_neg, Units.val_one, neg_mul_neg, mul_one]
  refine ⟨{
    complex := P
    inMap := OrbifoldLabels.endBarycentre t.inVertex
    outMap := OrbifoldLabels.endBarycentre t.outVertex
    injOn_in := hinj t.strictMono_inVertex
    injOn_out := hinj t.strictMono_outVertex
    label_in := hlabel t.inVertex
    label_out := hlabel t.outVertex
    disjoint_ends := Set.disjoint_left.2 ?_
    isModelled := fun v hv hv₁ hv₂ => ?_
    cone_in := hcone t.inVertex (-1) fun i => ?_
    cone_out := hcone t.outVertex 1 fun i => ?_ }, rfl, rfl, rfl⟩
  · rintro _ ⟨v, hv, rfl⟩ ⟨v', hv', h⟩
    obtain ⟨i, rfl⟩ := (end_vertices τ₁).1 v hv
    obtain ⟨j, rfl⟩ := (end_vertices τ₂).1 v' hv'
    rw [endBarycentre_vertex, endBarycentre_vertex] at h
    exact t.inVertex_ne_outVertex_zero i j (singleton_injective (barycentreNumber_injective h)).symm
  · obtain ⟨s, hs, hc, rfl⟩ := exists_of_mem_vertices hv
    have hlab := label_barycentre (σ := extendSign t.sign) hs hc
    rcases (show s.card = 1 ∨ s.card = 2 from by
      have := (t.toTriangulation.nonempty_of_mem s hs).card_pos
      omega) with h1 | h2
    · obtain ⟨a, rfl⟩ := card_eq_one.1 h1
      have hi : ∀ i, t.inVertex i ≠ a := fun i hia => hv₁ ⟨barycentreNumber {i},
        (show (((lineTuple true).dualObjectComplex τ₁).label _).isSome = true by
          rw [((end_vertices τ₁).2 i).1]; rfl),
        by rw [endBarycentre_vertex, hia]⟩
      have ho : ∀ i, t.outVertex i ≠ a := fun i hia => hv₂ ⟨barycentreNumber {i},
        (show (((lineTuple true).dualObjectComplex τ₂).label _).isSome = true by
          rw [((end_vertices τ₂).2 i).1]; rfl),
        by rw [endBarycentre_vertex, hia]⟩
      obtain ⟨e, e', hne, he, hsg⟩ := t.exists_two_edges hi ho
      obtain ⟨hlt, hl, hor⟩ := orient_edgeAt t (he ▸ mem_insert_self e _ : e ∈ t.edgesAt a)
      obtain ⟨hlt', hl', hor'⟩ := orient_edgeAt t
        (he ▸ mem_insert_of_mem (mem_singleton_self e') : e' ∈ t.edgesAt a)
      refine isModelledAt_pair P hlab hlt.ne' hlt'.ne'
        (fun h => hne (Subtype.ext (barycentreNumber_injective h))) (fun _ => by rw [h1]; rfl)
        (fun w hw => ⟨fun h => ?_, ?_⟩) hl hl' ?_
      · obtain ⟨e'', he'', rfl⟩ := hnb a w hw h
        rw [he, mem_insert, mem_singleton] at he''
        exact he''.imp (fun h => by rw [h]) fun h => by rw [h]
      · rintro (rfl | rfl)
        · rw [hl]; rfl
        · rw [hl']; rfl
      · rw [shuffleSign_singletons, if_pos hlt', shuffleSign_singletons, if_pos hlt,
          ← neg_mul, mul_left_inj, ← Units.val_inj, Units.val_neg, hP, hor, hor', hsg]
    · obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 h2
      have hab' : ({a, b} : Finset (Fin t.toTriangulation.numVertices)) = {b, a} := pair_comm _ _
      obtain ⟨hl, hor⟩ := pair_vertex_edge (σ := extendSign t.sign) hab hs
      obtain ⟨hl', hor'⟩ := pair_vertex_edge (σ := extendSign t.sign) hab.symm (hab' ▸ hs)
      rw [← hab'] at hl' hor'
      have hlt := barycentreNumber_lt hab
      have hlt' : barycentreNumber {b} < barycentreNumber {a, b} :=
        hab' ▸ barycentreNumber_lt hab.symm
      rw [pair_comm] at hl hor hl' hor'
      refine isModelledAt_pair P hlab hlt.ne hlt'.ne
        (fun h => hab (singleton_injective (barycentreNumber_injective h)))
        (fun h => absurd (show ((lineTuple true).stratum _ _).1 = 0 by rw [h2]; rfl) h)
        (fun w hw => ⟨fun h => ?_, ?_⟩) hl hl' ?_
      · obtain ⟨r, hr, hcr, rfl, hsub | hsub⟩ := exists_of_isSome_pair h hw
        · have := card_lt_card hsub
          omega
        · have := card_lt_card hsub
          obtain ⟨x, rfl⟩ := card_eq_one.1 (le_antisymm (by omega : r.card ≤ 1)
            (t.toTriangulation.nonempty_of_mem r hr).card_pos)
          have hx := singleton_subset_iff.1 hsub.1
          rw [mem_insert, mem_singleton] at hx
          exact hx.imp (congrArg fun x => barycentreNumber {x})
            (congrArg fun x => barycentreNumber {x})
      · rintro (rfl | rfl)
        · exact Option.isSome_iff_exists.2 ⟨_, hl⟩
        · exact Option.isSome_iff_exists.2 ⟨_, hl'⟩
      · rw [shuffleSign_singletons, if_neg (not_lt.2 hlt'.le), shuffleSign_singletons,
          if_neg (not_lt.2 hlt.le), mul_one, mul_one]
        show ((lineTuple true).dualComplex 0 _ _).orient _ =
          -((lineTuple true).dualComplex 0 _ _).orient _
        rw [hor, hor']
        rcases lt_or_gt_of_ne hab with h | h
        · rw [if_pos h, if_neg (not_lt.2 h.le)]
        · rw [if_neg (not_lt.2 h.le), if_pos h, neg_neg]
  · obtain ⟨e, he, hs⟩ := t.exists_one_edge.1 i
    exact ⟨e, he, by rw [hs, Units.val_mul, Units.val_neg, Units.val_one]; ring⟩
  · obtain ⟨e, he, hs⟩ := t.exists_one_edge.2 i
    exact ⟨e, he, by rw [hs, one_mul]⟩

end DefectTQFT.PointModel

end
