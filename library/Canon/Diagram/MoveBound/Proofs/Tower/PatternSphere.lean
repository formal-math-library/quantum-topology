/-
The triangles of a placed spherical pattern.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.LeastSphere.Layering
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Regions
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.StarConnected
import Canon.Other.Proofs.Lemmas.Manifold.PatternDisc.Fold
import Canon.Other.Proofs.Lemmas.Manifold.PatternDisc.Surface

/-!
# The triangles of a placed sphere pattern

The filled curves of a reduced pattern are embedded triangles in any placing of the complex.  When
the pattern is connected and acyclic and has no point on the boundary, they form a closed connected
acyclic set in which no edge lies in more than two triangles, hence a sphere: less one triangle it
is a disc.  It has two triangles a curve, and it misses every face without points of the pattern.

## Main results

* `LowDimensionalTopology.Tower.isSurface_of_isAcyclic`: a closed acyclic connected set of triangles.
* `LowDimensionalTopology.Tower.exists_patternSphere`: **the list of triangles of a pattern sphere**.
* `LowDimensionalTopology.Tower.disjoint_patternSpace_face`, `LowDimensionalTopology.Tower.patternSpace_inter_edge`:
  the sphere at the faces of the complex.
-/

open Set Canon Canon.TetraComplex Canon.TetraComplex.Pattern Canon.TriangleSurface

noncomputable section

namespace LowDimensionalTopology.Tower

section Surface

variable {α : Type*} [DecidableEq α] {T : Finset (Finset α)}

/-- A closed connected acyclic set of triangles, no edge in more than two, is a surface of Euler
characteristic two. -/
theorem isSurface_of_isAcyclic (h3 : ∀ t ∈ T, t.card = 3)
    (hd : ∀ e ∈ edges T, degree T e ≤ 2) (hb : boundary T = ∅) (hT : IsConnected T)
    (ha : IsAcyclic T) : IsSurface T ∧ eulerChar T = 2 := by
  classical
  have htwo : ∀ e ∈ edges T, degree T e = 2 := fun e he =>
    degree_eq_two hd (Finset.mem_sdiff.2 ⟨he, by simp [hb]⟩)
  obtain ⟨t, ht⟩ := hT.1
  set T' := T.erase t
  have hsub : T' ⊆ T := Finset.erase_subset t T
  have hother : ∀ e, e.card = 2 → e ⊆ t → ∃ u ∈ T', e ⊆ u := fun e hec het => by
    obtain ⟨u, hu, hut⟩ := Finset.exists_mem_ne (s := T.filter (e ⊆ ·))
      (by rw [← degree, htwo e (mem_edges_of_subset ht hec het)]; norm_num) t
    exact ⟨u, Finset.mem_erase.2 ⟨hut, (Finset.mem_filter.1 hu).1⟩, (Finset.mem_filter.1 hu).2⟩
  have hedges : edges T' = edges T := Finset.Subset.antisymm (edges_mono hsub) fun e he => by
    obtain ⟨hec, u, hu, heu⟩ := mem_edges.1 he
    rcases eq_or_ne u t with rfl | hne
    · obtain ⟨r, hr, her⟩ := hother e hec heu
      exact mem_edges.2 ⟨hec, r, hr, her⟩
    · exact mem_edges.2 ⟨hec, u, Finset.mem_erase.2 ⟨hne, hu⟩, heu⟩
  have hverts : vertices T' = vertices T :=
    Finset.Subset.antisymm (vertices_mono hsub) fun v hv => by
      obtain ⟨u, hu, hvu⟩ := mem_vertices.1 hv
      obtain ⟨w, hw, hwv⟩ := Finset.exists_mem_ne (s := u) (by rw [h3 u hu]; norm_num) v
      obtain ⟨-, r, hr, her⟩ := mem_edges.1 (hedges.symm ▸ mem_edges_of_subset hu
        (Finset.card_pair hwv.symm) (by simp [Finset.insert_subset_iff, hvu, hw]))
      exact mem_vertices.2 ⟨r, hr, her (Finset.mem_insert_self v _)⟩
  have h3' : ∀ u ∈ T', u.card = 3 := fun u hu => h3 u (hsub hu)
  have hd' : ∀ e ∈ edges T', degree T' e ≤ 2 := fun e he =>
    (Finset.card_le_card (Finset.filter_subset_filter _ hsub)).trans (hd e (hedges ▸ he))
  obtain ⟨e₀, he₀t, he₀⟩ := Finset.exists_subset_card_eq (s := t) (n := 2)
    (by rw [h3 t ht]; omega)
  have hdeg1 : ∀ e, e.card = 2 → e ⊆ t → degree T' e = 1 := fun e hec het => by
    rw [degree, Finset.filter_erase, Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨ht, het⟩),
      ← degree, htwo e (mem_edges_of_subset ht hec het)]
  have hb' : (boundary T').Nonempty := ⟨e₀, mem_boundary.2
    ⟨hedges ▸ mem_edges_of_subset ht he₀ he₀t, hdeg1 e₀ he₀ he₀t⟩⟩
  obtain ⟨u₀, hu₀, he₀u⟩ := hother e₀ he₀ he₀t
  -- a part of the rest closed under steps holds every neighbour of the removed triangle or none
  have hconn : IsConnected T' := by
    refine ⟨⟨u₀, hu₀⟩, fun a ha b hb => ?_⟩
    by_contra hab
    set A := T'.filter fun u => Relation.ReflTransGen (Adj T' fun _ => True) a u
    set R : Finset α → ZMod 2 := fun u => if u ∈ A then 1 else 0
    have hclosed : ∀ u ∈ T', ∀ w ∈ T', ∀ e ∈ edges T', e ⊆ u → e ⊆ w → (u ∈ A ↔ w ∈ A) :=
      fun u hu w hw e he heu hew =>
        ⟨fun h => Finset.mem_filter.2 ⟨hw, (Finset.mem_filter.1 h).2.tail
          ⟨hu, hw, e, he, trivial, heu, hew⟩⟩,
        fun h => Finset.mem_filter.2 ⟨hu, (Finset.mem_filter.1 h).2.tail
          ⟨hw, hu, e, he, trivial, hew, heu⟩⟩⟩
    have hcob : ∀ e ∈ edges T', ∀ u ∈ T', e ⊆ u →
        coboundary T' R e = if e ⊆ t then R u else 0 := by
      intro e he u hu heu
      have hec := (mem_edges.1 he).1
      have hall : ∀ w ∈ T'.filter (e ⊆ ·), R w = R u := fun w hw => by
        obtain ⟨hw, hew⟩ := Finset.mem_filter.1 hw
        simp only [R, hclosed w hw u hu e he hew heu]
      rw [coboundary, Finset.sum_congr rfl hall, Finset.sum_const]
      by_cases het : e ⊆ t
      · rw [← degree, hdeg1 e hec het, one_nsmul, if_pos het]
      · have : T'.filter (e ⊆ ·) = T.filter (e ⊆ ·) := by
          rw [Finset.filter_erase, Finset.erase_eq_of_notMem]
          exact fun h => het (Finset.mem_filter.1 h).2
        rw [this, ← degree, htwo e (hedges ▸ he), two_nsmul, CharTwo.add_self_eq_zero, if_neg het]
    have hsame : ∀ v ∈ t, ∀ e e' u u', e.card = 2 → e'.card = 2 → e ≠ e' → e ⊆ t → e' ⊆ t →
        v ∈ e → v ∈ e' → u ∈ T' → u' ∈ T' → e ⊆ u → e' ⊆ u' → R u = R u' := by
      intro v hv e e' u u' hec hec' hne het het' hve hve' hu hu' heu heu'
      have h0 := edgeSum_coboundary h3' R v
      have heT : ∀ f, f.card = 2 → f ⊆ t → f ∈ edges T' := fun f hf hft =>
        hedges ▸ mem_edges_of_subset ht hf hft
      rw [edgeSum, ← Finset.sum_subset (s₁ := {e, e'})
        (by simp [Finset.insert_subset_iff, heT e hec het, heT e' hec' het', hve, hve'])
        (fun f hf hne' => ?_), Finset.sum_pair hne, hcob e (heT e hec het) u hu heu, if_pos het,
        hcob e' (heT e' hec' het') u' hu' heu', if_pos het', CharTwo.add_eq_zero] at h0
      · exact h0
      obtain ⟨hfT, hvf⟩ := Finset.mem_filter.1 hf
      obtain ⟨hfc, r, hr, hfr⟩ := mem_edges.1 hfT
      rw [hcob f hfT r hr hfr, if_neg fun hft => hne' ?_]
      have hpairs : ({e, e'} : Finset (Finset α)) = (t.powersetCard 2).filter (v ∈ ·) :=
        Finset.eq_of_subset_of_card_le
          (by simp [Finset.insert_subset_iff, hec, hec', het, het', hve, hve'])
          (by rw [card_pairs_at (h3 t ht) hv, Finset.card_pair hne])
      rw [hpairs]
      exact Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨hft, hfc⟩, hvf⟩
    have hnb : ∀ e, e.card = 2 → e ⊆ t → ∀ u ∈ T', e ⊆ u → R u = R u₀ := by
      intro e hec het u hu heu
      rcases eq_or_ne e e₀ with rfl | hne
      · have := hcob e (hedges ▸ mem_edges_of_subset ht hec het) u hu heu
        rw [hcob e (hedges ▸ mem_edges_of_subset ht hec het) u₀ hu₀ he₀u, if_pos het] at this
        rw [if_pos het] at this
        exact this.symm
      · obtain ⟨v, hv⟩ : (e ∩ e₀).Nonempty := Finset.card_pos.1 (by
          have := Finset.card_union_add_card_inter e e₀
          have := Finset.card_le_card (Finset.union_subset het he₀t)
          have := h3 t ht
          omega)
        obtain ⟨hve, hve₀⟩ := Finset.mem_inter.1 hv
        exact hsame v (het hve) e e₀ u u₀ hec he₀ hne het he₀t hve hve₀ hu hu₀ heu he₀u
    -- so that part or the other one is closed under steps in the whole set
    have haA : a ∈ A := Finset.mem_filter.2 ⟨ha, .refl⟩
    have hbA : b ∉ A := fun h => hab (Finset.mem_filter.1 h).2
    have hstep : ∀ u ∈ T', ∀ w, Adj T (fun _ => True) u w → R u ≠ R u₀ → w ∈ T' ∧ R w = R u := by
      rintro u hu w ⟨-, hw, e, he, -, heu, hew⟩ hne
      have hwt : w ≠ t := by
        rintro rfl
        exact hne (hnb e (mem_edges.1 he).1 hew u hu heu)
      refine ⟨Finset.mem_erase.2 ⟨hwt, hw⟩, ?_⟩
      simp only [R, hclosed w (Finset.mem_erase.2 ⟨hwt, hw⟩) u hu e (hedges ▸ he) hew heu]
    obtain ⟨c, hc, hcne⟩ : ∃ c ∈ T', R c ≠ R u₀ := by
      by_contra! h
      have := (h a ha).trans (h b hb).symm
      simp [R, haA, hbA] at this
    have key : ∀ w, Relation.ReflTransGen (Adj T fun _ => True) c w → w ∈ T' ∧ R w = R c := by
      intro w hw
      induction hw with
      | refl => exact ⟨hc, rfl⟩
      | tail _ hstep' ih =>
        obtain ⟨h1, h2⟩ := hstep _ ih.1 _ hstep' (ih.2.symm ▸ hcne)
        exact ⟨h1, h2.trans ih.2⟩
    exact (Finset.mem_erase.1 (key t (hT.2 c (hsub hc) t ht)).1).1 rfl
  have hac : IsAcyclic T' := fun c hc => by
    obtain ⟨R, hR⟩ := ha c fun v => hedges ▸ hc v
    refine ⟨fun u => R u + R t, fun e he => ?_⟩
    have he' : e ∈ edges T := hedges ▸ he
    have hall : coboundary T (fun u => R u + R t) e = c e := by
      rw [← hR e he', coboundary, Finset.sum_add_distrib, Finset.sum_const, ← degree, htwo e he',
        two_nsmul, CharTwo.add_self_eq_zero, add_zero, coboundary]
    rw [← hall, coboundary, coboundary]
    refine Finset.sum_subset (Finset.filter_subset_filter _ hsub) fun u hu hu' => ?_
    obtain ⟨huT, heu⟩ := Finset.mem_filter.1 hu
    obtain rfl : u = t := by_contra fun hne =>
      hu' (Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hne, huT⟩, heu⟩)
    exact CharTwo.add_self_eq_zero _
  have hχ := (isAcyclic_iff_eulerChar_eq_one h3' hd' hconn hb').1 hac
  have hD := isDisc_of_eulerChar_eq_one h3' hd' hconn hb' hχ
  refine ⟨⟨h3, hd, fun v s hs hvs r hr hvr => ?_⟩, ?_⟩
  · have hlink : ∀ s ∈ T, v ∈ s → ∃ s' ∈ T', v ∈ s' ∧
        Relation.ReflTransGen (Adj T (v ∈ ·)) s s' ∧
        Relation.ReflTransGen (Adj T (v ∈ ·)) s' s := by
      intro s hs hvs
      rcases eq_or_ne s t with rfl | hne
      · obtain ⟨w, hw, hwv⟩ := Finset.exists_mem_ne (s := s) (by rw [h3 s hs]; norm_num) v
        have hpair : ({v, w} : Finset α) ⊆ s := by simp [Finset.insert_subset_iff, hvs, hw]
        obtain ⟨u, hu, hpu⟩ := hother _ (Finset.card_pair hwv.symm) hpair
        have he := mem_edges_of_subset hs (Finset.card_pair hwv.symm) hpair
        exact ⟨u, hu, hpu (by simp),
          .single ⟨hs, hsub hu, _, he, by simp, hpair, hpu⟩,
          .single ⟨hsub hu, hs, _, he, by simp, hpu, hpair⟩⟩
      · exact ⟨s, Finset.mem_erase.2 ⟨hne, hs⟩, hvs, .refl, .refl⟩
    obtain ⟨s', hs', hvs', h1, -⟩ := hlink s hs hvs
    obtain ⟨r', hr', hvr', -, h2⟩ := hlink r hr hvr
    exact h1.trans ((reflTransGen_adj_mono
      (hD.toIsSurface.star_connected v s' hs' hvs' r' hr' hvr') hsub).trans h2)
  · have hpos := Finset.card_pos.2 ⟨t, ht⟩
    rw [TriangleSurface.eulerChar, hverts, hedges, Finset.card_erase_of_mem ht] at hχ
    rw [TriangleSurface.eulerChar]
    omega

end Surface

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {P : K.Pattern}

/-- The surface of a pattern in a placing of its complex. -/
def patternSpace (x : V → EuclideanSpace ℝ (Fin 3)) (P : K.Pattern) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  K.realize x '' P.discSpace

variable {x : V → EuclideanSpace ℝ (Fin 3)}

/-- Placing is affine in the weights. -/
theorem realize_sum {ι : Type*} (t : Finset ι) (w : ι → ℝ) (f : ι → V → ℝ) :
    K.realize x (∑ y ∈ t, w y • f y) = ∑ y ∈ t, w y • K.realize x (f y) := by
  simp only [realize, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul,
    Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

/-- The surface in a placing is the union of the placed triangles. -/
theorem patternSpace_eq :
    patternSpace x P =
      ⋃ t ∈ P.disc, convexHull ℝ ((fun y => K.realize x (place y)) '' (t : Set _)) := by
  classical
  simp only [patternSpace, discSpace, image_iUnion]
  refine iUnion₂_congr fun t _ => ?_
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨w, hw, rfl⟩ := PLDisc.exists_weight_of_mem_convexHull hp
    rw [realize_sum]
    exact hw.sum_mem_convexHull _
  · intro hz
    obtain ⟨w, hw, rfl⟩ := PLDisc.exists_weight_of_mem_convexHull hz
    exact ⟨_, hw.sum_mem_convexHull place, realize_sum t w place⟩

/-- **The list of triangles of a pattern sphere.**  The surface of a connected acyclic reduced
pattern without points on the boundary, placed in space, is a closed connected triangle surface of
Euler characteristic two with at most two triangles for each of its curves. -/
theorem exists_patternSphere (hK : K.IsPseudoManifold) (hx : K.IsEmbeddedAt x) (hR : P.IsReduced)
    (ha : P.IsAcyclic) (hc : P.IsConnected)
    (hcl : ∀ e, K.IsBoundaryEdge e → P.count e = 0) :
    ∃ T : Finset (Finset (EuclideanSpace ℝ (Fin 3))),
      T.card ≤ 2 * ∑ s ∈ K.tets, (P.curvesIn s).card ∧
      (∀ t ∈ T, AffineIndependent ℝ ((↑) : t → EuclideanSpace ℝ (Fin 3))) ∧
      (∀ s ∈ T, ∀ t ∈ T, convexHull ℝ (s : Set _) ∩ convexHull ℝ (t : Set _) ⊆
        convexHull ℝ ((s : Set (EuclideanSpace ℝ (Fin 3))) ∩ t)) ∧
      IsSurface T ∧ boundary T = ∅ ∧ TriangleSurface.IsConnected T ∧ eulerChar T = 2 ∧
      patternSpace x P = ⋃ t ∈ T, convexHull ℝ (t : Set _) := by
  classical
  set g := K.realize x ∘ place
  have hE : PLDisc.IsEmbedded P.disc g := hR.isEmbedded_disc hx
  have hg : Set.InjOn g (vertices P.disc : Set _) := hE.injOn
  have hb : boundary P.disc = ∅ := Finset.eq_empty_of_forall_notMem fun e he => by
    obtain ⟨F, y, hi, hF, -⟩ := hR.mem_boundary_disc.1 he
    exact count_ne_zero hi.2.1 (hcl y.1 ⟨F, Finset.mem_filter.2 ⟨hi.1, hi.2.2⟩, hF⟩)
  have hconn := hR.isConnected_disc hK hc
  obtain ⟨hS, hχ⟩ := isSurface_of_isAcyclic hR.isEmbedded_disc_place.card_eq
    (fun e he => hR.degree_disc_le hK he) hb hconn (hR.isAcyclic_disc ha)
  refine ⟨P.disc.image (Finset.image g), ?_, fun t ht => ?_, fun s hs t ht => ?_, hS.image hg,
    by rw [boundary_image hg, hb, Finset.image_empty], hconn.image hg,
    (eulerChar_image hg).trans hχ, ?_⟩
  · refine Finset.card_image_le.trans (Finset.card_biUnion_le.trans ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s hs =>
      (Finset.card_biUnion_le_card_mul _ _ 2 fun C hC => ?_).trans (le_of_eq (mul_comm _ _))
    exact (hR.isTriangulation_cells hs hC).basic.2.2
  · obtain ⟨t, htd, rfl⟩ := Finset.mem_image.1 ht
    have h := (hE.affineIndependent t htd).range
    have hr : Set.range (fun y : t => g y) = (t.image g : Set _) := by
      rw [Finset.coe_image]
      exact (Set.image_eq_range g (t : Set _)).symm
    rw [hr] at h
    exact h
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ht
    rw [Finset.coe_image, Finset.coe_image]
    refine (hE.convexHull_inter a ha b hb).trans (convexHull_mono ?_)
    rw [Finset.coe_inter]
    exact image_inter_subset _ _ _
  · rw [patternSpace_eq, Finset.set_biUnion_finset_image]
    simp [g, Function.comp_def]

/-- A point of a placed triangle of the surface that lies in a face of the complex is carried by
the points of the triangle on that face. -/
theorem exists_weight_of_mem_face (hx : K.IsEmbeddedAt x) (hR : P.IsReduced) {s f : Finset V}
    (hs : s ∈ K.tets) (hf : f ⊆ s) {z : EuclideanSpace ℝ (Fin 3)} (hz : z ∈ patternSpace x P)
    (hzf : z ∈ convexHull ℝ (x '' (f : Set V))) :
    ∃ r ∈ K.tets, ∃ C ∈ P.curvesIn r, ∃ t ∈ cells r C, ∃ w, PLDisc.IsWeight t w ∧
      z = ∑ y ∈ t, w y • K.realize x (place y) ∧ ∀ y ∈ t, w y ≠ 0 → y.1 ⊆ f := by
  classical
  rw [patternSpace_eq] at hz
  obtain ⟨t, ht, hzt⟩ := mem_iUnion₂.1 hz
  obtain ⟨r, hr, C, hC, htC⟩ := mem_disc.1 ht
  obtain ⟨w, hw, rfl⟩ := PLDisc.exists_weight_of_mem_convexHull hzt
  obtain ⟨v, hv, hve⟩ := PLDisc.exists_weight_of_mem_convexHull hzf
  obtain ⟨hvs, hvs'⟩ := hv.mono (x := x) hf
  have hwr := hR.isWeight_sum hr hC htC hw
  have hsum : ∑ u ∈ r, (∑ y ∈ t, w y • place y) u • x u = ∑ y ∈ t, w y • K.realize x (place y) :=
    by rw [← realize_sum]
       exact ((hwr.mono (x := x) fun u hu => Finset.mem_biUnion.2 ⟨r, hr, hu⟩).2).symm
  have heq := hx r hr s hs _ v hwr hvs (hsum.trans (hve.symm.trans hvs'.symm))
  refine ⟨r, hr, C, hC, t, htC, w, hw, rfl, fun y hy hwy u hu => by_contra fun huf => ?_⟩
  have h0 : (∑ y ∈ t, w y • place y) u = 0 := (congrFun heq u).trans (hv.eq_zero u huf)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h0
  exact mul_ne_zero hwy (place_pos hu).ne' ((Finset.sum_eq_zero_iff_of_nonneg
    fun y' _ => mul_nonneg (hw.nonneg y') (place_nonneg y' u)).1 h0 y hy)

/-- The surface misses a face of the complex with no point of the pattern on its edges. -/
theorem disjoint_patternSpace_face (hx : K.IsEmbeddedAt x) (hR : P.IsReduced) {s f : Finset V}
    (hs : s ∈ K.tets) (hf : f ⊆ s) (h0 : ∀ y ∈ P.pts, ¬ y.1 ⊆ f) :
    Disjoint (patternSpace x P) (convexHull ℝ (x '' (f : Set V))) := by
  rw [Set.disjoint_left]
  intro z hz hzf
  obtain ⟨r, hr, C, hC, t, ht, w, hw, -, hsupp⟩ := exists_weight_of_mem_face hx hR hs hf hz hzf
  obtain ⟨y, hy, hwy⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hw.sum_eq ▸ one_ne_zero)
  exact h0 y ((hR.curve_edges hr hC).1 y
    (((hR.isTriangulation_cells hr hC).basic.1 t ht).1 hy)).1 (hsupp y hy hwy)

/-- On an edge of the complex the surface is the points of the pattern there. -/
theorem patternSpace_inter_edge (hx : K.IsEmbeddedAt x) (hR : P.IsReduced) {e : Finset V}
    (he : e ∈ K.edges) :
    patternSpace x P ∩ convexHull ℝ (x '' (e : Set V)) =
      (fun y => K.realize x (place y)) '' {y | y ∈ P.pts ∧ y.1 = e} := by
  classical
  obtain ⟨s, hs, hes, hec⟩ := K.mem_edges.1 he
  refine Subset.antisymm ?_ ?_
  · rintro z ⟨hz, hze⟩
    obtain ⟨r, hr, C, hC, t, ht, w, hw, rfl, hsupp⟩ :=
      exists_weight_of_mem_face hx hR hs hes hz hze
    obtain ⟨hmem, huniq, -, -⟩ := hR.curve_edges hr hC
    have hsub := ((hR.isTriangulation_cells hr hC).basic.1 t ht).1
    have hon : ∀ y ∈ t, w y ≠ 0 → y ∈ P.pts ∧ y.1 = e := fun y hy hwy =>
      ⟨(hmem y (hsub hy)).1, Finset.eq_of_subset_of_card_le (hsupp y hy hwy)
        (by rw [hec, P.card_fst (hmem y (hsub hy)).1])⟩
    obtain ⟨y, hy, hwy⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hw.sum_eq ▸ one_ne_zero)
    have hone : ∀ y' ∈ t, y' ≠ y → w y' = 0 := fun y' hy' hne => by_contra fun h =>
      hne (huniq y' (hsub hy') y (hsub hy) ((hon y' hy' h).2.trans (hon y hy hwy).2.symm))
    refine ⟨y, hon y hy hwy, ?_⟩
    have hw1 : w y = 1 := by
      rw [← hw.sum_eq, Finset.sum_eq_single_of_mem y hy hone]
    rw [Finset.sum_eq_single_of_mem y hy fun y' hy' hne => by rw [hone y' hy' hne, zero_smul],
      hw1, one_smul]
  · rintro _ ⟨y, ⟨hy, hye⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [patternSpace_eq]
      have hys : y ∈ P.ptsIn s := Finset.mem_filter.2 ⟨hy, hye.trans_subset hes⟩
      have hC : P.curve hs ⟨y, hys⟩ ∈ P.curvesIn s := (mem_curvesIn hs).2 ⟨_, rfl⟩
      obtain ⟨t, ht, hyt⟩ :=
        (hR.isTriangulation_cells hs hC).basic.2.1 y (self_mem_curve hs ⟨y, hys⟩)
      exact mem_iUnion₂.2 ⟨t, mem_disc.2 ⟨s, hs, _, hC, ht⟩,
        subset_convexHull ℝ _ ⟨y, hyt, rfl⟩⟩
    · have hw := hye ▸ isWeight_place (P.card_fst hy)
      show K.realize x (place y) ∈ _
      rw [show K.realize x (place y) = ∑ u ∈ e, place y u • x u from
        (hw.mono (x := x) fun u hu => Finset.mem_biUnion.2 ⟨s, hs, hes hu⟩).2]
      exact hw.sum_mem_convexHull x

end LowDimensionalTopology.Tower
