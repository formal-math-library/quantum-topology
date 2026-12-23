/-
The positive charts of a connected part of an extended surface.
-/
import Canon.Lemmas.ComplementaryLemmas.PositiveCharts.Triangles

/-!
# The positive charts of a connected surface

The triangles of a connected surface can be reached from each other through common edges: the
triangles at a vertex through the edges at this vertex, as the link of the vertex is connected.
Since a chart can be rotated in its triangle and turned through the edges, any two positive charts
of a connected surface are isotopic.

## Main results

* `ComplementaryLemmas.PositiveCharts.isotopic_of_isPreconnected`: positive charts that meet a connected
  set are isotopic.
-/

open ExtendedSurface Geometry Set Topology

noncomputable section

namespace ComplementaryLemmas.PositiveCharts

/-- A relation that holds between the closed sets of a finite cover that meet holds between all of
them that meet a given connected set. -/
theorem rel_of_isPreconnected {X ι : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsPreconnected s) {I : Set ι} (hI : I.Finite) {F : ι → Set X}
    (hF : ∀ i ∈ I, IsClosed (F i)) (hcov : ∀ x ∈ s, ∃ i ∈ I, x ∈ F i) {r : ι → ι → Prop}
    (htrans : ∀ i, ∀ j ∈ I, ∀ k, r i j → r j k → r i k)
    (hr : ∀ i ∈ I, ∀ j ∈ I, (F i ∩ F j).Nonempty → r i j) {i j : ι} (hi : i ∈ I) (hj : j ∈ I)
    (hi' : (s ∩ F i).Nonempty) (hj' : (s ∩ F j).Nonempty) : r i j := by
  by_contra hij
  have hcl : ∀ p : ι → Prop, IsClosed (⋃ k ∈ {k ∈ I | p k}, F k) := fun p =>
    (hI.subset (sep_subset _ _)).isClosed_biUnion fun k hk => hF k hk.1
  obtain ⟨x, -, hA, hB⟩ := isPreconnected_closed_iff.1 hs _ _ (hcl fun k => r i k)
    (hcl fun k => ¬ r i k) (fun x hx => by
      obtain ⟨k, hk, hxk⟩ := hcov x hx
      by_cases h : r i k
      · exact .inl (mem_biUnion (show k ∈ {k ∈ I | r i k} from ⟨hk, h⟩) hxk)
      · exact .inr (mem_biUnion (show k ∈ {k ∈ I | ¬ r i k} from ⟨hk, h⟩) hxk))
    (hi'.mono (inter_subset_inter_right _ (subset_biUnion_of_mem (u := F)
      (show i ∈ {k ∈ I | r i k} from ⟨hi, hr i hi i hi ((hi'.mono inter_subset_right).mono
        (subset_inter subset_rfl subset_rfl))⟩))))
    (hj'.mono (inter_subset_inter_right _ (subset_biUnion_of_mem (u := F)
      (show j ∈ {k ∈ I | ¬ r i k} from ⟨hj, hij⟩))))
  obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 hA
  obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.1 hB
  exact hl.2 (htrans i k hk.1 l hk.2 (hr k hk.1 l hl.1 ⟨x, hxk, hxl⟩))

variable {Y : ExtendedSurface}

/-- Isotopies can be run backwards. -/
theorem isotopic_symm {X : Type} [TopologicalSpace X] {c c' : C(stdPLTriangle, X)}
    (h : Relation.ReflTransGen IsotopicThroughEmbeddings c c') :
    Relation.ReflTransGen IsotopicThroughEmbeddings c' c := by
  have key : ∀ c c' : C(stdPLTriangle, X), IsotopicThroughEmbeddings c c' →
      IsotopicThroughEmbeddings c' c := by
    rintro c c' ⟨H, h, h0, h1⟩
    exact ⟨H.comp ⟨fun q => (unitInterval.symm q.1, q.2), by fun_prop⟩,
      fun t => h (unitInterval.symm t), fun x => by simpa using h1 x, fun x => by simpa using h0 x⟩
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact .head (key _ _ h) ih

variable {v v' : Fin (2 + 1) → EuclideanSpace ℝ (Fin Y.pl.N)}

/-- Every listing of the vertices of a triangle gives a chart. -/
theorem exists_isChart (hv : Y.pl.complex.IsOrderedFace v) :
    ∃ c : C(stdPLTriangle, Y.carrier), IsChart v c := by
  have hmem : ∀ x : stdPLTriangle, ∑ i, x i • v i ∈ Y.pl.complex.space := fun x =>
    SimplicialComplex.mem_space_iff.2 ⟨_, hv.2, sum_mem_convexHull x.2.1 x.2.2 fun i _ =>
      Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  refine ⟨⟨fun x => Y.pl.homeo ⟨_, hmem x⟩, Y.pl.homeo.continuous.comp (Continuous.subtype_mk
    (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp
      continuous_subtype_val).smul continuous_const) _)⟩, fun x => ?_⟩
  rw [ContinuousMap.coe_mk, Homeomorph.symm_apply_apply]

/-- A positive listing lists the vertices of a triangle. -/
theorem isOrderedFace_of_pos (h : Y.orientation.toFun v = 1) : Y.pl.complex.IsOrderedFace v := by
  by_contra hv
  rw [Y.orientation.toFun_eq_zero v hv] at h
  exact zero_ne_one h

/-- The charts of the listings `v` and `v'` are isotopic. -/
def Joined (v v' : Fin (2 + 1) → EuclideanSpace ℝ (Fin Y.pl.N)) : Prop :=
  ∀ c c' : C(stdPLTriangle, Y.carrier), IsChart v c → IsChart v' c' →
    Relation.ReflTransGen IsotopicThroughEmbeddings c c'

/-- Joined listings can be composed. -/
theorem Joined.trans {v'' : Fin (2 + 1) → EuclideanSpace ℝ (Fin Y.pl.N)} (h : Joined v v')
    (hv : Y.pl.complex.IsOrderedFace v') (h' : Joined v' v'') : Joined v v'' := fun c c'' hc hc'' =>
  let ⟨c', hc'⟩ := exists_isChart hv
  (h c c' hc hc').trans (h' c' c'' hc' hc'')

/-- A listing is joined to itself. -/
theorem joined_refl (v : Fin (2 + 1) → EuclideanSpace ℝ (Fin Y.pl.N)) : Joined v v :=
  fun c c' hc hc' => by
    obtain rfl : c = c' := ContinuousMap.ext fun x =>
      Y.pl.homeo.symm.injective (Subtype.ext ((hc x).trans (hc' x).symm))
    exact .refl

/-- Positive listings of one triangle are joined. -/
theorem joined_of_image_eq (h : Y.orientation.toFun v = 1) (h' : Y.orientation.toFun v' = 1)
    (hvv' : range v = range v') : Joined v v' := by
  have hv := isOrderedFace_of_pos h
  have hv' := isOrderedFace_of_pos h'
  let π : Equiv.Perm (Fin (2 + 1)) := (Equiv.ofInjective v' hv'.1).trans
    ((Equiv.setCongr hvv'.symm).trans (Equiv.ofInjective v hv.1).symm)
  have hπ : v' = v ∘ π := funext fun i => by
    have := congrArg Subtype.val (Equiv.apply_symm_apply (Equiv.ofInjective v hv.1)
      (Equiv.setCongr hvv'.symm (Equiv.ofInjective v' hv'.1 i)))
    exact this.symm
  have h1 : (Equiv.Perm.sign π : ℤ) = 1 := by
    rw [hπ, Y.orientation.toFun_comp_perm, h, mul_one] at h'
    exact h'
  have hrot : ∀ {v : Fin (2 + 1) → EuclideanSpace ℝ (Fin Y.pl.N)},
      Y.pl.complex.IsOrderedFace v → Joined v ![v 1, v 2, v 0] := fun {v} hv c c' hc hc' => by
    have e : v = ![v 0, v 1, v 2] := funext fun i => by fin_cases i <;> rfl
    rw [e] at hv hc
    exact .single (isotopic_rotate hv hc hc')
  have h2 : ∀ π : Equiv.Perm (Fin (2 + 1)), (Equiv.Perm.sign π : ℤ) = 1 →
      (π 0 = 0 ∧ π 1 = 1 ∧ π 2 = 2) ∨ (π 0 = 1 ∧ π 1 = 2 ∧ π 2 = 0) ∨
        (π 0 = 2 ∧ π 1 = 0 ∧ π 2 = 1) := by decide
  have hr : Y.pl.complex.IsOrderedFace (n := 2) ![v 1, v 2, v 0] := by
    refine isOrderedFace_of_pos (v := ![v 1, v 2, v 0]) ?_
    have := Y.orientation.toFun_comp_perm v (finRotate 3)
    rw [h, mul_one, show Equiv.Perm.sign (finRotate 3) = 1 by decide, Units.val_one] at this
    refine Eq.trans (congrArg _ (funext fun i => ?_)) this
    fin_cases i <;> rfl
  rcases h2 π h1 with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · rw [show v' = v from hπ.trans (funext fun i => by fin_cases i <;> simp [h0, h1, h2])]
    exact joined_refl v
  · rw [show v' = ![v 1, v 2, v 0] from
      hπ.trans (funext fun i => by fin_cases i <;> simp [h0, h1, h2])]
    exact hrot hv
  · rw [show v' = ![v 2, v 0, v 1] from
      hπ.trans (funext fun i => by fin_cases i <;> simp [h0, h1, h2])]
    exact (hrot hv).trans hr (hrot hr)

/-- Some positive listing of a triangle starts with the vertex off a given edge. -/
theorem exists_listing {t : Finset (EuclideanSpace ℝ (Fin Y.pl.N))} (ht : t ∈ Y.pl.complex.faces)
    (h3 : t.card = 3) {p q : EuclideanSpace ℝ (Fin Y.pl.N)} (hp : p ∈ t) (hq : q ∈ t)
    (hpq : p ≠ q) : ∃ a, Y.pl.complex.IsOrderedFace (n := 2) ![a, p, q] ∧
      range ![a, p, q] = (t : Set (EuclideanSpace ℝ (Fin Y.pl.N))) := by
  obtain ⟨a, ha, ha'⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({p, q} : Finset _).card < t.card by rw [h3, Finset.card_pair hpq]; norm_num)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha'
  have e : ({a, p, q} : Finset _) = t := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    · rw [h3, Finset.card_insert_of_notMem (by simp [ha']), Finset.card_pair hpq]
  have hr : range ![a, p, q] = (t : Set (EuclideanSpace ℝ (Fin Y.pl.N))) := by
    rw [← e]
    ext z
    simp only [Matrix.range_cons, Matrix.range_empty, Finset.coe_insert, Finset.coe_singleton,
      union_empty, singleton_union]
  refine ⟨a, ⟨?_, ?_⟩, hr⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  · convert ht using 1
    refine Finset.coe_injective ?_
    rw [Finset.coe_image, Finset.coe_univ, image_univ, hr]

/-- Exchanging the last two vertices changes the sign of a listing. -/
theorem toFun_exchange (a p q : EuclideanSpace ℝ (Fin Y.pl.N)) :
    Y.orientation.toFun ![a, q, p] = -Y.orientation.toFun ![a, p, q] := by
  have := Y.orientation.toFun_comp_perm ![a, p, q] (Equiv.swap 1 2)
  rw [show Equiv.Perm.sign (Equiv.swap (1 : Fin (2 + 1)) 2) = -1 by decide, Units.val_neg,
    Units.val_one, neg_one_mul] at this
  refine Eq.trans (congrArg _ (funext fun i => ?_)) this
  fin_cases i <;> rfl

/-- Positive listings of triangles with a common edge are joined. -/
theorem joined_of_edge (h : Y.orientation.toFun v = 1) (h' : Y.orientation.toFun v' = 1)
    {p q : EuclideanSpace ℝ (Fin Y.pl.N)} (hpq : p ≠ q) (hp : p ∈ range v) (hq : q ∈ range v)
    (hp' : p ∈ range v') (hq' : q ∈ range v') : Joined v v' := by
  have hcard : ∀ {v : Fin (2 + 1) → EuclideanSpace ℝ (Fin Y.pl.N)},
      Y.pl.complex.IsOrderedFace v → (Finset.univ.image v).card = 3 := fun h => by
    rw [Finset.card_image_of_injective _ h.1, Finset.card_univ, Fintype.card_fin]
  have hv := isOrderedFace_of_pos h
  have hv' := isOrderedFace_of_pos h'
  obtain ⟨a, ha, hav⟩ := exists_listing hv.2 (hcard hv) (by simpa using hp) (by simpa using hq) hpq
  obtain ⟨b, hb, hbv⟩ := exists_listing hv'.2 (hcard hv') (by simpa using hp') (by simpa using hq')
    hpq
  rw [Finset.coe_image, Finset.coe_univ, image_univ] at hav hbv
  by_cases hab : a = b
  · subst hab
    exact joined_of_image_eq h h' (hav.symm.trans hbv)
  have key : ∀ {p q : EuclideanSpace ℝ (Fin Y.pl.N)}, Y.orientation.toFun ![a, p, q] = 1 →
      Y.orientation.toFun ![b, q, p] = 1 → range ![a, p, q] = range v →
      range ![b, q, p] = range v' → Joined v v' := fun ha hb hav hbv => by
    have ha' := isOrderedFace_of_pos ha
    have hb' := isOrderedFace_of_pos hb
    exact (joined_of_image_eq h ha hav.symm).trans ha' (Joined.trans (fun c c' hc hc' =>
      .single (isotopic_cross ha' hb' hab hc hc')) hb' (joined_of_image_eq hb h' hbv))
  have hopp : Y.orientation.toFun ![a, p, q] = -Y.orientation.toFun ![b, p, q] :=
    Y.orientation.opposite a b ![p, q] hab (Y.pl.complex.down_closed ha.2 (fun z hz => by
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hz ⊢
      exact ⟨hz.choose.succ, hz.choose_spec⟩) (Finset.univ_nonempty.image _)) ha hb
  have hswap : ∀ a p q : EuclideanSpace ℝ (Fin Y.pl.N), range ![a, q, p] = range ![a, p, q] :=
    fun a p q => by
      simp only [Matrix.range_cons, Matrix.range_empty, union_empty, singleton_union]
      rw [pair_comm]
  rcases Y.orientation.toFun_eq_one_or _ ha with h1 | h1
  · exact key h1 (by rw [toFun_exchange, ← hopp, h1]) hav ((hswap _ _ _).trans hbv)
  · refine key (p := q) (q := p) (by rw [toFun_exchange, h1, neg_neg]) ?_
      ((hswap _ _ _).trans hav) hbv
    rw [h1] at hopp
    exact (neg_injective hopp).symm

/-- The link of a vertex is connected. -/
theorem isConnected_link {w : EuclideanSpace ℝ (Fin Y.pl.N)} (hw : w ∈ Y.pl.complex.vertices) :
    IsConnected (Y.pl.complex.link {w}).space := by
  rcases Y.pl.isCombinatorialManifoldWithBoundary.2 w hw with ⟨⟨ψ⟩⟩ | ⟨⟨ψ⟩⟩
  · have := DijkgraafWitten.circTop'.2.2.1
    let H := DijkgraafWitten.Vertices.circHom DijkgraafWitten.plCont DijkgraafWitten.circTop' ψ
    have := H.symm.surjective.connectedSpace H.symm.continuous
    exact isConnected_iff_connectedSpace.2 this
  · have := isCompact_iff_compactSpace.1 (DijkgraafWitten.Vertices.space_compact _
      ψ.isPLMap_toFun.1)
    have h := (DijkgraafWitten.Vertices.psi_cont DijkgraafWitten.plCont ψ).isClosedEmbedding
      (DijkgraafWitten.Vertices.psi_inj ψ)
    have hr : range (DijkgraafWitten.Vertices.psi ψ) =
        {z | 0 ≤ z.re ∧ 0 ≤ z.im ∧ z.re + z.im = 1} := by
      ext z
      exact ⟨by rintro ⟨l, rfl⟩; exact DijkgraafWitten.Vertices.psi_prop ψ l, fun h =>
        DijkgraafWitten.Vertices.psi_surj ψ z h.1 h.2.1 h.2.2⟩
    obtain ⟨l, -⟩ := DijkgraafWitten.Vertices.psi_surj ψ 1 (by simp) (by simp) (by simp)
    refine ⟨⟨l, l.2⟩, isPreconnected_iff_preconnectedSpace.2 (preconnectedSpace_iff_univ.2 ?_)⟩
    rw [← h.isInducing.isPreconnected_image, image_univ, hr]
    refine Convex.isPreconnected fun a ha b hb p q hp hq hpq => ?_
    simp only [mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul] at *
    exact ⟨add_nonneg (mul_nonneg hp ha.1) (mul_nonneg hq hb.1),
      add_nonneg (mul_nonneg hp ha.2.1) (mul_nonneg hq hb.2.1), by
        linear_combination p * ha.2.2 + q * hb.2.2 + hpq⟩

/-- Every face lies in a triangle. -/
theorem exists_triangle {s : Finset (EuclideanSpace ℝ (Fin Y.pl.N))} (hs : s ∈ Y.pl.complex.faces) :
    ∃ t ∈ Y.pl.complex.faces, s ⊆ t ∧ t.card = 3 := by
  have h0 := (Y.pl.complex.nonempty_of_mem_faces hs).card_pos
  have h3 := DijkgraafWitten.faceCard Y s hs
  obtain h | h | h : s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := by omega
  · obtain ⟨w, rfl⟩ := Finset.card_eq_one.1 h
    obtain ⟨x, hx⟩ := (isConnected_link (Geometry.SimplicialComplex.mem_vertices.2 hs)).1
    obtain ⟨u, ⟨hu, hwu, hu'⟩, -⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hx
    obtain ⟨z, hz⟩ := Y.pl.complex.nonempty_of_mem_faces hu
    have hwz : w ≠ z := by
      rintro rfl
      exact Finset.disjoint_singleton_left.1 hwu hz
    obtain ⟨t, ht, hst, h3⟩ := DijkgraafWitten.edgeInTri Y {w, z} (Y.pl.complex.down_closed hu' (by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hy ⊢
      rcases hy with rfl | rfl
      exacts [.inl rfl, .inr hz]) (Finset.insert_nonempty _ _)) (Finset.card_pair hwz)
    exact ⟨t, ht, fun y hy => hst (by simp_all), h3⟩
  · exact DijkgraafWitten.edgeInTri Y s hs h
  · exact ⟨s, hs, subset_rfl, h⟩

/-- Every triangle has a positive listing. -/
theorem exists_pos {t : Finset (EuclideanSpace ℝ (Fin Y.pl.N))} (ht : t ∈ Y.pl.complex.faces)
    (h3 : t.card = 3) : ∃ v, Y.orientation.toFun v = 1 ∧
      range v = (t : Set (EuclideanSpace ℝ (Fin Y.pl.N))) := by
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 (by omega : 1 < t.card)
  obtain ⟨a, ha, hr⟩ := exists_listing ht h3 hp hq hpq
  rcases Y.orientation.toFun_eq_one_or _ ha with h | h
  · exact ⟨_, h, hr⟩
  · refine ⟨![a, q, p], by rw [toFun_exchange, h, neg_neg], ?_⟩
    rw [← hr]
    simp only [Matrix.range_cons, Matrix.range_empty, union_empty, singleton_union]
    rw [pair_comm]

/-- The positive listings of the triangles `s` and `t` are joined. -/
def TrianglesJoined (s t : Finset (EuclideanSpace ℝ (Fin Y.pl.N))) : Prop :=
  ∀ v v', Y.orientation.toFun v = 1 → Y.orientation.toFun v' = 1 →
    range v = (s : Set (EuclideanSpace ℝ (Fin Y.pl.N))) →
    range v' = (t : Set (EuclideanSpace ℝ (Fin Y.pl.N))) → Joined v v'

/-- Joined triangles can be composed. -/
theorem TrianglesJoined.trans {s t u : Finset (EuclideanSpace ℝ (Fin Y.pl.N))}
    (h : TrianglesJoined s t) (ht : t ∈ Y.pl.complex.faces) (h3 : t.card = 3)
    (h' : TrianglesJoined t u) : TrianglesJoined s u := fun v v' hv hv' hs hu => by
  obtain ⟨w, hw, hwt⟩ := exists_pos ht h3
  exact (h v w hv hw hs hwt).trans (isOrderedFace_of_pos hw) (h' w v' hw hv' hwt hu)

/-- Triangles with a common vertex are joined. -/
theorem trianglesJoined_of_mem {s t : Finset (EuclideanSpace ℝ (Fin Y.pl.N))}
    (hs : s ∈ Y.pl.complex.faces) (hs3 : s.card = 3) (ht : t ∈ Y.pl.complex.faces)
    (ht3 : t.card = 3) {w : EuclideanSpace ℝ (Fin Y.pl.N)} (hws : w ∈ s) (hwt : w ∈ t) :
    TrianglesJoined s t := by
  have hw : w ∈ Y.pl.complex.vertices := Y.pl.complex.down_closed hs
    (Finset.singleton_subset_iff.2 hws) (Finset.singleton_nonempty w)
  have hL : ∀ {t}, t ∈ Y.pl.complex.faces → t.card = 3 → w ∈ t →
      t.erase w ∈ {e ∈ (Y.pl.complex.link {w}).faces | e.card = 2} := fun {t} ht h3 hwt => by
    have h2 : (t.erase w).card = 2 := by rw [Finset.card_erase_of_mem hwt, h3]
    refine ⟨⟨Y.pl.complex.down_closed ht (Finset.erase_subset _ _)
      (Finset.card_pos.1 (by omega)), Finset.disjoint_singleton_left.2 (Finset.notMem_erase w t),
      ?_⟩, h2⟩
    rwa [← Finset.insert_eq, Finset.insert_erase hwt]
  have hI : ∀ e ∈ {e ∈ (Y.pl.complex.link {w}).faces | e.card = 2}, w ∉ e ∧
      insert w e ∈ Y.pl.complex.faces ∧ (insert w e).card = 3 := fun e he => by
    have h := Finset.disjoint_singleton_left.1 he.1.2.1
    exact ⟨h, by rw [Finset.insert_eq]; exact he.1.2.2,
      by rw [Finset.card_insert_of_notMem h, he.2]⟩
  have hne : ∀ e ∈ (Y.pl.complex.link {w}).faces, ((Y.pl.complex.link {w}).space ∩
      convexHull ℝ (e : Set (EuclideanSpace ℝ (Fin Y.pl.N)))).Nonempty := fun e he => by
    obtain ⟨z, hz⟩ := Y.pl.complex.nonempty_of_mem_faces he.1
    have hz := subset_convexHull ℝ (e : Set (EuclideanSpace ℝ (Fin Y.pl.N))) hz
    exact ⟨z, SimplicialComplex.convexHull_subset_space he hz, hz⟩
  have key := rel_of_isPreconnected (isConnected_link hw).isPreconnected
    (I := {e ∈ (Y.pl.complex.link {w}).faces | e.card = 2})
    (F := fun e => convexHull ℝ (e : Set (EuclideanSpace ℝ (Fin Y.pl.N))))
    (r := fun e e' => TrianglesJoined (insert w e) (insert w e'))
    ((Y.pl.isCombinatorialManifoldWithBoundary.1.subset fun e he => he.1.1))
    (fun e _ => (e.finite_toSet.isCompact_convexHull ℝ).isClosed)
    (fun x hx => by
      obtain ⟨u, hu, hxu⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hx
      obtain ⟨t, ht, hut, h3⟩ := exists_triangle hu.2.2
      have hwt : w ∈ t := hut (Finset.mem_union_left _ (Finset.mem_singleton_self w))
      refine ⟨_, hL ht h3 hwt, convexHull_mono (Finset.coe_subset.2 fun z hz => ?_) hxu⟩
      refine Finset.mem_erase.2 ⟨?_, hut (Finset.mem_union_right _ hz)⟩
      rintro rfl
      exact Finset.disjoint_singleton_left.1 hu.2.1 hz)
    (fun e e' he' e'' h h' => h.trans (hI e' he').2.1 (hI e' he').2.2 h')
    (fun e he e' he' hee' v v' hv hv' hve hve' => by
      rw [SimplicialComplex.convexHull_inter_convexHull he.1 he'.1, convexHull_nonempty_iff] at hee'
      obtain ⟨z, hz, hz'⟩ := hee'
      have hwz : w ≠ z := by
        rintro rfl
        exact (hI e he).1 hz
      exact joined_of_edge hv hv' hwz (by rw [hve]; simp) (by rw [hve]; simp [hz])
        (by rw [hve']; simp) (by rw [hve']; simp [hz']))
    (hL hs hs3 hws) (hL ht ht3 hwt) (hne _ (hL hs hs3 hws).1) (hne _ (hL ht ht3 hwt).1)
  rwa [Finset.insert_erase hws, Finset.insert_erase hwt] at key

/-- The positive charts that meet a given connected set are isotopic. -/
theorem isotopic_of_isPreconnected {c c' : C(stdPLTriangle, Y.carrier)} (hc : Y.IsPositiveChart c)
    (hc' : Y.IsPositiveChart c') {s : Set Y.carrier} (hs : IsPreconnected s)
    (h : (s ∩ range c).Nonempty) (h' : (s ∩ range c').Nonempty) :
    Relation.ReflTransGen IsotopicThroughEmbeddings c c' := by
  obtain ⟨v, hv, hcv⟩ := hc
  obtain ⟨v', hv', hcv'⟩ := hc'
  let F (t : Finset (EuclideanSpace ℝ (Fin Y.pl.N))) : Set Y.carrier :=
    {y | (Y.pl.homeo.symm y : EuclideanSpace ℝ (Fin Y.pl.N)) ∈
      convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin Y.pl.N)))}
  have hI : ∀ {v : Fin (2 + 1) → EuclideanSpace ℝ (Fin Y.pl.N)}, Y.orientation.toFun v = 1 →
      Finset.univ.image v ∈ {t ∈ Y.pl.complex.faces | t.card = 3} := fun h => by
    have h := isOrderedFace_of_pos h
    exact ⟨h.2, by rw [Finset.card_image_of_injective _ h.1, Finset.card_univ, Fintype.card_fin]⟩
  have hF : ∀ {v : Fin (2 + 1) → EuclideanSpace ℝ (Fin Y.pl.N)} {c : C(stdPLTriangle, Y.carrier)},
      IsChart v c → (s ∩ range c).Nonempty → (s ∩ F (Finset.univ.image v)).Nonempty := by
    rintro v c hc ⟨_, hx, x, rfl⟩
    refine ⟨_, hx, ?_⟩
    show (Y.pl.homeo.symm (c x) : EuclideanSpace ℝ (Fin Y.pl.N)) ∈ convexHull ℝ _
    rw [hc x]
    exact sum_mem_convexHull x.2.1 x.2.2 fun i _ => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  exact rel_of_isPreconnected hs (I := {t ∈ Y.pl.complex.faces | t.card = 3}) (F := F)
    (r := TrianglesJoined) (Y.pl.isCombinatorialManifoldWithBoundary.1.subset (sep_subset _ _))
    (fun t _ => (t.finite_toSet.isCompact_convexHull ℝ).isClosed.preimage
      (continuous_subtype_val.comp Y.pl.homeo.symm.continuous))
    (fun x _ => by
      obtain ⟨u, hu, hxu⟩ := Geometry.SimplicialComplex.mem_space_iff.1 (Y.pl.homeo.symm x).2
      obtain ⟨t, ht, hut, h3⟩ := exists_triangle hu
      exact ⟨t, ⟨ht, h3⟩, convexHull_mono (Finset.coe_subset.2 hut) hxu⟩)
    (fun t t' ht' t'' h h' => h.trans ht'.1 ht'.2 h')
    (fun t ht t' ht' h => by
      obtain ⟨x, hx, hx'⟩ := h
      have h : (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin Y.pl.N))) ∩
        convexHull ℝ (t' : Set (EuclideanSpace ℝ (Fin Y.pl.N)))).Nonempty := ⟨_, hx, hx'⟩
      rw [SimplicialComplex.convexHull_inter_convexHull ht.1 ht'.1, convexHull_nonempty_iff] at h
      obtain ⟨w, hw, hw'⟩ := h
      exact trianglesJoined_of_mem ht.1 ht.2 ht'.1 ht'.2 hw hw')
    (hI hv) (hI hv') (hF hcv h) (hF hcv' h') v v' hv hv' (by simp) (by simp) c c' hcv hcv'

end ComplementaryLemmas.PositiveCharts
