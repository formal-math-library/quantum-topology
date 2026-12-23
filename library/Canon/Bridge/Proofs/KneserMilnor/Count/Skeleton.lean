/-
Maps of a product over part of the skeleta of a complex, extended cell by cell.
-/
import Canon.Bridge.Proofs.KneserMilnor.Count.Arcs
import Canon.Bridge.Proofs.KneserMilnor.Count.Position
import Canon.Bridge.Proofs.KneserMilnor.Count.Spheres
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.PieceSides
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.StagePlain
import Mathlib.Topology.ContinuousOn

/-!
# Products over the zeros on the skeleta

Let `S` be a union of components of the zeros of a function on a complex.  A product on the
`k`-th skeleton is an injective map of the product of `S` there with the interval, which keeps
every face, starts at `S` and ends at zeros off `S`.  If over each component of `S` in each face of
the next size there is a cell with the given sides, the product extends: two cells never overlap,
since a connected part of the boundary of one which reaches the sides of the face away from the
other does not enter it.

* `KneserMilnor.skeleton`, `KneserMilnor.faceRim`.
* `KneserMilnor.IsProductOn`, `KneserMilnor.IsCellOver`.
* `KneserMilnor.exists_isProductOn_crossings`, `KneserMilnor.IsProductOn.extend`.
-/

open Set Metric Filter Topology Geometry Canon Canon.Chartwise

noncomputable section

namespace KneserMilnor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The union of the faces with at most `k` vertices. -/
def skeleton (K : SimplicialComplex ℝ E) (k : ℕ) : Set E :=
  {x | ∃ t ∈ K.faces, t.card ≤ k ∧ x ∈ convexHull ℝ (t : Set E)}

/-- The union of the facets of a face. -/
def faceRim [DecidableEq E] (t : Finset E) : Set E :=
  {x | ∃ v ∈ t, x ∈ convexHull ℝ (↑(t.erase v) : Set E)}

/-- An injective map of the product of `S` in the `k`-th skeleton with the interval, keeping the
faces, from `S` to zeros off `S`, positive inside over the crossings. -/
structure IsProductOn (K : SimplicialComplex ℝ E) (f : E → ℝ) (S : Set E) (k : ℕ)
    (F : E × ℝ → E) : Prop where
  continuousOn : ContinuousOn F ((S ∩ skeleton K k) ×ˢ Icc 0 1)
  injOn : InjOn F ((S ∩ skeleton K k) ×ˢ Icc 0 1)
  apply_zero : ∀ x ∈ S ∩ skeleton K k, F (x, 0) = x
  apply_one : ∀ x ∈ S ∩ skeleton K k, f (F (x, 1)) = 0 ∧ F (x, 1) ∉ S
  mem_face : ∀ t ∈ K.faces, t.card ≤ k → ∀ x ∈ S ∩ convexHull ℝ (t : Set E), ∀ τ ∈ Icc (0 : ℝ) 1,
    F (x, τ) ∈ convexHull ℝ (t : Set E)
  pos : ∀ x ∈ S ∩ skeleton K 2, ∀ τ ∈ Ioo (0 : ℝ) 1, 0 < f (F (x, τ))

/-- A cell in the face `t` over the component `A`, with the sides given by `F`, whose inside is
open in the face. -/
structure IsCellOver [DecidableEq E] (f : E → ℝ) (S : Set E) (t : Finset E)
    (A : Set E) (F G : E × ℝ → E) : Prop where
  continuousOn : ContinuousOn G (A ×ˢ Icc 0 1)
  injOn : InjOn G (A ×ˢ Icc 0 1)
  mapsTo : MapsTo G (A ×ˢ Icc 0 1) (convexHull ℝ (t : Set E))
  eq_rim : ∀ x ∈ A ∩ faceRim t, ∀ τ ∈ Icc (0 : ℝ) 1, G (x, τ) = F (x, τ)
  notMem_rim : ∀ x ∈ A \ faceRim t, ∀ τ ∈ Icc (0 : ℝ) 1, G (x, τ) ∉ faceRim t
  apply_zero : ∀ x ∈ A, G (x, 0) = x
  top : ∀ x ∈ A, f (G (x, 1)) = 0 ∧ G (x, 1) ∉ S ∧ (fun y => G (y, 1)) '' A =
    connectedComponentIn ({z | f z = 0} ∩ convexHull ℝ (t : Set E)) (G (x, 1))
  exists_isOpen : ∃ O, IsOpen O ∧
    O ∩ convexHull ℝ (t : Set E) = G '' ((A \ faceRim t) ×ˢ Ioo 0 1)
  isPreconnected : IsPreconnected (A \ faceRim t)
  nonempty_rim : (A ∩ faceRim t).Nonempty
  subset_closure : A ⊆ closure (A \ faceRim t)

variable {K : SimplicialComplex ℝ E} {f : E → ℝ} {S : Set E} {k : ℕ}

/-- A face with at most `k` vertices is in the skeleton. -/
theorem convexHull_subset_skeleton {t : Finset E} (ht : t ∈ K.faces) (hk : t.card ≤ k) :
    convexHull ℝ (t : Set E) ⊆ skeleton K k :=
  fun _ hx => ⟨t, ht, hk, hx⟩

/-- The skeleta grow. -/
theorem skeleton_mono {j : ℕ} (hjk : j ≤ k) : skeleton K j ⊆ skeleton K k :=
  fun _ ⟨t, ht, hk, hx⟩ => ⟨t, ht, hk.trans hjk, hx⟩

/-- The skeleta of a finite complex are closed. -/
theorem isClosed_skeleton (hK : K.faces.Finite) : IsClosed (skeleton K k) := by
  rw [show skeleton K k = ⋃ t ∈ {t ∈ K.faces | t.card ≤ k}, convexHull ℝ (t : Set E) from
    Set.ext fun x => by simp [skeleton, and_assoc]]
  exact (hK.sep _).isClosed_biUnion fun t _ =>
    (t.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed

variable [DecidableEq E] {t : Finset E}

/-- In a face the skeleton below it is its rim. -/
theorem mem_skeleton_iff (ht : t ∈ K.faces) (h : t.card = k + 1) (hk : 1 ≤ k) {x : E}
    (hx : x ∈ convexHull ℝ (t : Set E)) : x ∈ skeleton K k ↔ x ∈ faceRim t := by
  constructor
  · rintro ⟨u, hu, hle, hxu⟩
    obtain ⟨v, hvt, hvu⟩ := Finset.exists_mem_notMem_of_card_lt_card (show u.card < t.card by omega)
    refine ⟨v, hvt, convexHull_mono ?_ (K.inter_subset_convexHull ht hu ⟨hx, hxu⟩)⟩
    intro y hy
    exact Finset.mem_coe.2 (Finset.mem_erase.2 ⟨fun e => hvu (e ▸ hy.2), hy.1⟩)
  · rintro ⟨v, hv, hxv⟩
    have hc : (t.erase v).card = k := by rw [Finset.card_erase_of_mem hv, h, Nat.add_sub_cancel]
    exact ⟨_, K.down_closed ht (t.erase_subset v) (Finset.card_pos.1 (by omega)), hc.le, hxv⟩

/-- The rim of a face lies in it. -/
theorem faceRim_subset : faceRim t ⊆ convexHull ℝ (t : Set E) :=
  fun _ ⟨_, _, hx⟩ => convexHull_mono (Finset.coe_subset.2 (Finset.erase_subset _ _)) hx

/-- A point inside a gap is on no other edge. -/
theorem IsPosition.mem_openSegment_of_gap [FiniteDimensional ℝ E] {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {φ : E → N} {h : N → ℝ} (hp : IsPosition K φ h)
    {a b p q : E} (hg : IsGap K (h ∘ φ) a b) (hpq : p ≠ q) (hpqK : {p, q} ∈ K.faces)
    (ha : a ∈ segment ℝ p q) (hb : b ∈ segment ℝ p q) :
    segment ℝ a b ⊆ openSegment ℝ p q := by
  have hv : ∀ z, h (φ z) = 0 → z ∈ segment ℝ p q → z ∈ openSegment ℝ p q := by
    intro z h0 hz
    rw [← insert_endpoints_openSegment] at hz
    rcases hz with rfl | rfl | hz
    · exact absurd h0 (hp.apply_vertex_ne_zero (left_mem_faces hpqK))
    · exact absurd h0 (hp.apply_vertex_ne_zero (left_mem_faces (Finset.pair_comm p z ▸ hpqK)))
    · exact hz
  exact (convex_openSegment p q).segment_subset (hv a hg.2.2.1 ha) (hv b hg.2.2.2.1 hb)

/-- Two gaps with a common inner point are one gap. -/
theorem IsPosition.gap_eq_of_mem [FiniteDimensional ℝ E] {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {φ : E → N} {h : N → ℝ} (hp : IsPosition K φ h)
    {a b c d z : E} (hg : IsGap K (h ∘ φ) a b) (hg' : IsGap K (h ∘ φ) c d)
    (hz : z ∈ openSegment ℝ a b) (hz' : z ∈ openSegment ℝ c d) :
    a = c ∨ a = d ∨ b = c ∨ b = d := by
  obtain ⟨p, q, hpq, hpqK, ha, hb⟩ := hg.1
  obtain ⟨p', q', hpq', hpqK', hc, hd⟩ := hg'.1
  have hzo := hp.mem_openSegment_of_gap hg hpq hpqK ha hb (openSegment_subset_segment ℝ _ _ hz)
  have hzo' := hp.mem_openSegment_of_gap hg' hpq' hpqK' hc hd
    (openSegment_subset_segment ℝ _ _ hz')
  have hsame : ({p, q} : Finset E) = {p', q'} := by
    by_contra hne
    have hm := K.inter_subset_convexHull hpqK hpqK'
      (show z ∈ convexHull ℝ (({p, q} : Finset E) : Set E) ∩
          convexHull ℝ (({p', q'} : Finset E) : Set E) from
        ⟨by rw [Finset.coe_pair, convexHull_pair]; exact openSegment_subset_segment ℝ _ _ hzo,
          by rw [Finset.coe_pair, convexHull_pair]; exact openSegment_subset_segment ℝ _ _ hzo'⟩)
    rw [← Finset.coe_inter] at hm
    have hle : (({p, q} : Finset E) ∩ {p', q'}).card ≤ 1 := by
      by_contra hgt
      exact hne ((Finset.eq_of_subset_of_card_le Finset.inter_subset_left
        (by rw [Finset.card_pair hpq]; omega)).symm.trans
        (Finset.eq_of_subset_of_card_le Finset.inter_subset_right
          (by rw [Finset.card_pair hpq']; omega)))
    rcases Finset.card_le_one_iff_subset_singleton.1 hle with ⟨v, hv⟩
    rcases Finset.subset_singleton_iff.1 hv with e | e
    · simp [e] at hm
    rw [e, Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hm
    subst hm
    have hzp : z ∈ ({p, q} : Finset E) := Finset.inter_subset_left (e ▸ Finset.mem_singleton_self z)
    rcases Finset.mem_insert.1 hzp with rfl | hzq
    · exact hpq (left_mem_openSegment_iff.1 hzo)
    · rw [Finset.mem_singleton.1 hzq] at hzo
      exact hpq (right_mem_openSegment_iff.1 hzo)
  rw [show segment ℝ p' q' = segment ℝ p q by
    rw [← convexHull_pair, ← convexHull_pair, ← Finset.coe_pair, ← Finset.coe_pair, hsame]]
    at hc hd
  -- in the coordinate of the edge an end of one gap is on the other
  obtain ⟨r, hr, rfl⟩ := exists_lineMap_eq ha
  obtain ⟨u, hu, rfl⟩ := exists_lineMap_eq hb
  obtain ⟨r', hr', rfl⟩ := exists_lineMap_eq hc
  obtain ⟨u', hu', rfl⟩ := exists_lineMap_eq hd
  set L := AffineMap.lineMap p q (k := ℝ)
  have hLi : Function.Injective L := AffineMap.lineMap_injective ℝ hpq
  rw [← image_openSegment] at hz hz'
  obtain ⟨w, hw, rfl⟩ := hz
  obtain ⟨w', hw', hww⟩ := hz'
  rw [hLi hww] at hw'
  have hmem : ∀ {c d v : ℝ}, IsGap K (h ∘ φ) (L c) (L d) → h (φ (L v)) = 0 →
      v ∈ uIcc c d → L v = L c ∨ L v = L d := fun {c d v} hg h0 hv => by
    have hvs : L v ∈ segment ℝ (L c) (L d) := by
      rw [← image_segment, segment_eq_uIcc]; exact mem_image_of_mem L hv
    rw [← insert_endpoints_openSegment] at hvs
    rcases hvs with e | e | e
    exacts [.inl e, .inr e, absurd h0 (hg.2.2.2.2 _ e).ne']
  have hwI : w ∈ uIcc r u := segment_eq_uIcc r u ▸ openSegment_subset_segment ℝ _ _ hw
  have hwI' : w ∈ uIcc r' u' := segment_eq_uIcc r' u' ▸ openSegment_subset_segment ℝ _ _ hw'
  have hsome : r ∈ uIcc r' u' ∨ u ∈ uIcc r' u' ∨ r' ∈ uIcc r u ∨ u' ∈ uIcc r u := by
    rw [mem_uIcc] at hwI hwI'
    simp only [mem_uIcc]
    rcases hwI with h1 | h1 <;> rcases hwI' with h2 | h2
    · rcases le_total r' r with h3 | h3
      exacts [.inl (.inl ⟨h3, by linarith⟩), .inr (.inr (.inl (.inl ⟨h3, by linarith⟩)))]
    · rcases le_total u' r with h3 | h3
      exacts [.inl (.inr ⟨h3, by linarith⟩), .inr (.inr (.inr (.inl ⟨h3, by linarith⟩)))]
    · rcases le_total r' u with h3 | h3
      exacts [.inr (.inl (.inl ⟨h3, by linarith⟩)), .inr (.inr (.inl (.inr ⟨h3, by linarith⟩)))]
    · rcases le_total u' u with h3 | h3
      exacts [.inr (.inl (.inr ⟨h3, by linarith⟩)), .inr (.inr (.inr (.inr ⟨h3, by linarith⟩)))]
  rcases hsome with e | e | e | e
  · rcases hmem hg' hg.2.2.1 e with e' | e'
    exacts [.inl e', .inr (.inl e')]
  · rcases hmem hg' hg.2.2.2.1 e with e' | e'
    exacts [.inr (.inr (.inl e')), .inr (.inr (.inr e'))]
  · rcases hmem hg hg'.2.2.1 e with e' | e'
    exacts [.inl e'.symm, .inr (.inr (.inl e'.symm))]
  · rcases hmem hg hg'.2.2.2.1 e with e' | e'
    exacts [.inr (.inl e'.symm), .inr (.inr (.inr e'.symm))]

/-- The product over the crossings: each runs linearly along its gap. -/
theorem exists_isProductOn_crossings [FiniteDimensional ℝ E] {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {φ : E → N} {h : N → ℝ}
    (hp : IsPosition K φ h) (hS : ∀ x ∈ S, h (φ x) = 0)
    (hgap : ∀ c ∈ S, IsCrossing K (h ∘ φ) c → ∃ b, IsGap K (h ∘ φ) c b)
    (hret : ∀ c ∈ S, ∀ b, IsGap K (h ∘ φ) c b → b ∉ S) :
    ∃ F, IsProductOn K (h ∘ φ) S 2 F ∧ ∀ c b, c ∈ S → IsGap K (h ∘ φ) c b →
      ∀ τ, F (c, τ) = AffineMap.lineMap c b τ := by
  classical
  have hcross : ∀ x ∈ S ∩ skeleton K 2, IsCrossing K (h ∘ φ) x := by
    rintro x ⟨hxS, t, ht, hle, hxt⟩
    refine ⟨hS x hxS, t, ht, le_antisymm hle ?_, hxt⟩
    by_contra h2
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 (show t.card = 1 by
      have := Finset.card_pos.2 (K.nonempty_of_mem_faces ht); omega)
    rw [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hxt
    exact hp.apply_vertex_ne_zero ht (hxt ▸ hS x hxS)
  let μ : E → E := fun x => if hx : ∃ b, IsGap K (h ∘ φ) x b then hx.choose else x
  have hμ : ∀ x ∈ S ∩ skeleton K 2, IsGap K (h ∘ φ) x (μ x) := fun x hx => by
    have h1 := hgap x hx.1 (hcross x hx)
    simp only [μ, dif_pos h1]
    exact h1.choose_spec
  refine ⟨fun p => AffineMap.lineMap p.1 (μ p.1) p.2, ⟨?_, ?_, fun x _ => by simp,
    fun x hx => ?_, fun t ht hle x hx τ hτ => ?_, fun x hx τ hτ => ?_⟩, fun c b hc hcb τ => ?_⟩
  · have hfin : (S ∩ skeleton K 2).Finite := hp.finite_crossings.subset hcross
    refine LocallyFinite.continuousOn_iUnion (f := fun c : hfin.toFinset => ({(c : E)} : Set E) ×ˢ
      Icc (0 : ℝ) 1) (locallyFinite_of_finite _) (fun c => isClosed_singleton.prod isClosed_Icc)
      (fun c => ?_) |>.mono ?_
    · have hc : ContinuousOn (fun p : E × ℝ => AffineMap.lineMap (c : E) (μ c) p.2)
          (({(c : E)} : Set E) ×ˢ Icc (0 : ℝ) 1) :=
        (AffineMap.lineMap_continuous.comp continuous_snd).continuousOn
      exact hc.congr fun p hp' => by rw [show p.1 = c from hp'.1]
    · rintro ⟨x, τ⟩ ⟨hx, hτ⟩
      exact mem_iUnion.2 ⟨⟨x, hfin.mem_toFinset.2 hx⟩, rfl, hτ⟩
  · rintro ⟨x, τ⟩ ⟨hx, hτ⟩ ⟨y, σ⟩ ⟨hy, hσ⟩ (he : AffineMap.lineMap x (μ x) τ = _)
    have hgx := hμ x hx
    have hgy := hμ y hy
    -- a zero on the closed gap is an end
    have hzero : ∀ {c b : E}, IsGap K (h ∘ φ) c b → ∀ z ∈ segment ℝ c b,
        h (φ z) = 0 → z = c ∨ z = b := fun {c b} hg z hz h0 => by
      rw [← insert_endpoints_openSegment] at hz
      rcases hz with rfl | rfl | hz
      exacts [.inl rfl, .inr rfl, absurd h0 (hg.2.2.2.2 z hz).ne']
    have hsx : AffineMap.lineMap x (μ x) τ ∈ segment ℝ x (μ x) :=
      segment_eq_image_lineMap ℝ x (μ x) ▸ mem_image_of_mem _ hτ
    have hsy : AffineMap.lineMap x (μ x) τ ∈ segment ℝ y (μ y) :=
      he.symm ▸ segment_eq_image_lineMap ℝ y (μ y) ▸ mem_image_of_mem _ hσ
    have hends : x = y ∨ x = μ y ∨ μ x = y ∨ μ x = μ y := by
      by_cases hz0 : h (φ (AffineMap.lineMap x (μ x) τ)) = 0
      · rcases hzero hgx _ hsx hz0 with e | e <;> rcases hzero hgy _ hsy hz0 with e' | e' <;>
          have e'' := e.symm.trans e'
        exacts [.inl e'', .inr (.inl e''), .inr (.inr (.inl e'')), .inr (.inr (.inr e''))]
      · have hopen : ∀ {c b : E}, IsGap K (h ∘ φ) c b → ∀ z ∈ segment ℝ c b, h (φ z) ≠ 0 →
            z ∈ openSegment ℝ c b := fun {c b} hg z hz h0 => by
          rw [← insert_endpoints_openSegment] at hz
          rcases hz with rfl | rfl | hz
          exacts [absurd hg.2.2.1 h0, absurd hg.2.2.2.1 h0, hz]
        exact hp.gap_eq_of_mem hgx hgy (hopen hgx _ hsx hz0) (hopen hgy _ hsy hz0)
    obtain rfl : x = y := by
      rcases hends with e | e | e | e
      · exact e
      · exact absurd (e ▸ hx.1) (hret y hy.1 _ hgy)
      · exact absurd (e ▸ hy.1) (hret x hx.1 _ hgx)
      · exact hp.gap_unique hgx.symm (e ▸ hgy.symm)
    exact Prod.ext rfl (AffineMap.lineMap_injective ℝ hgx.2.1 he)
  · simp only [AffineMap.lineMap_apply_one]
    exact ⟨(hμ x hx).2.2.2.1, hret x hx.1 _ (hμ x hx)⟩
  · have hx2 : x ∈ S ∩ skeleton K 2 := ⟨hx.1, t, ht, hle, hx.2⟩
    obtain ⟨p, q, hpq, hpqK, hxp, hμp⟩ := (hμ x hx2).1
    have hsub : ({p, q} : Finset E) ⊆ t := edge_subset hp.isTransverseTo hpqK
      (Finset.card_pair hpq) ht (hS x hx.1) (by rwa [Finset.coe_pair, convexHull_pair]) hx.2
    have hseg : segment ℝ p q ⊆ convexHull ℝ (t : Set E) := by
      rw [← convexHull_pair, ← Finset.coe_pair]
      exact convexHull_mono (Finset.coe_subset.2 hsub)
    exact (convex_convexHull ℝ (t : Set E)).segment_subset (hseg hxp) (hseg hμp)
      (segment_eq_image_lineMap ℝ x (μ x) ▸ mem_image_of_mem _ hτ)
  · exact (hμ x hx).2.2.2.2 _ (openSegment_eq_image_lineMap ℝ x (μ x) ▸ mem_image_of_mem _ hτ)
  · have hc2 : c ∈ S ∩ skeleton K 2 := by
      obtain ⟨-, u, hu, h2, hcu⟩ := hcb.isCrossing
      exact ⟨hc, u, hu, h2.le, hcu⟩
    simp only [hp.gap_unique (hμ c hc2) hcb]

/-- Two cells over different components of one face have no common point. -/
theorem IsCellOver.eq_of_apply_eq {F G G' : E × ℝ → E} (hF : IsProductOn K f S k F)
    (ht : t ∈ K.faces) (hk : t.card = k + 1) (hk1 : 1 ≤ k) {A B : Set E}
    (hA : IsClosed A) (hB : IsClosed B) (hAS : A ⊆ S ∩ convexHull ℝ (t : Set E))
    (hBS : B ⊆ S ∩ convexHull ℝ (t : Set E)) (hdisj : Disjoint A B)
    (hG : IsCellOver f S t A F G) (hG' : IsCellOver f S t B F G') {x y : E} (hx : x ∈ A)
    (hy : y ∈ B) {τ σ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hσ : σ ∈ Icc (0 : ℝ) 1) :
    G (x, τ) ≠ G' (y, σ) := by
  -- the facts are symmetric in the two cells
  have hrim : ∀ {A B : Set E} {G G' : E × ℝ → E}, A ⊆ S ∩ convexHull ℝ (t : Set E) →
      B ⊆ S ∩ convexHull ℝ (t : Set E) → Disjoint A B → IsCellOver f S t A F G →
      IsCellOver f S t B F G' → ∀ x ∈ A, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y ∈ B ∩ faceRim t,
      ∀ σ ∈ Icc (0 : ℝ) 1, G (x, τ) ≠ G' (y, σ) := by
    intro A B G G' hAS hBS hdisj hG hG' x hx τ hτ y hy σ hσ he
    have hys : y ∈ S ∩ skeleton K k :=
      ⟨(hBS hy.1).1, (mem_skeleton_iff ht hk hk1 (hBS hy.1).2).2 hy.2⟩
    rw [hG'.eq_rim y hy σ hσ] at he
    by_cases hxr : x ∈ faceRim t
    · rw [hG.eq_rim x ⟨hx, hxr⟩ τ hτ] at he
      have hxs : x ∈ S ∩ skeleton K k :=
        ⟨(hAS hx).1, (mem_skeleton_iff ht hk hk1 (hAS hx).2).2 hxr⟩
      have e : x = y :=
        congrArg Prod.fst (hF.injOn (x₁ := (x, τ)) ⟨hxs, hτ⟩ (x₂ := (y, σ)) ⟨hys, hσ⟩ he)
      exact disjoint_left.1 hdisj hx (e.symm ▸ hy.1)
    · obtain ⟨u, hu, hle, hyu⟩ := hys.2
      refine hG.notMem_rim x ⟨hx, hxr⟩ τ hτ (he ▸ ?_)
      refine (mem_skeleton_iff ht hk hk1 ?_).1 ⟨u, hu, hle, hF.mem_face u hu hle y ⟨hys.1, hyu⟩ σ hσ⟩
      rw [← he]
      exact hG.mapsTo (mk_mem_prod hx hτ)
  -- a connected set off the sides of a cell which meets its inside is inside
  have hin : ∀ {A : Set E} {G : E × ℝ → E}, IsClosed A → A ⊆ S ∩ convexHull ℝ (t : Set E) →
      IsCellOver f S t A F G → ∀ R ⊆ convexHull ℝ (t : Set E), IsPreconnected R →
      (∀ x ∈ A, ∀ τ ∈ Icc (0 : ℝ) 1, G (x, τ) ∈ R → x ∉ faceRim t ∧ τ ∈ Ioo (0 : ℝ) 1) →
      (R ∩ G '' (A ×ˢ Icc 0 1)).Nonempty →
      R ⊆ G '' ((A \ faceRim t) ×ˢ Ioo 0 1) ∧ closure R ⊆ G '' (A ×ˢ Icc 0 1) := by
    intro A G hA hAS hG R hR hRc hoff hne
    have hAc : IsCompact A :=
      (t.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).of_isClosed_subset hA fun z hz => (hAS hz).2
    have hK : IsClosed (G '' (A ×ˢ Icc 0 1)) :=
      ((hAc.prod isCompact_Icc).image_of_continuousOn hG.continuousOn).isClosed
    obtain ⟨O, hO, hOU⟩ := hG.exists_isOpen
    have hRK : ∀ z ∈ R, z ∈ G '' (A ×ˢ Icc 0 1) → z ∈ O := by
      rintro z hz ⟨⟨x, τ⟩, ⟨hx, hτ⟩, rfl⟩
      exact (hOU.ge (mem_image_of_mem G (mk_mem_prod ⟨hx, (hoff x hx τ hτ hz).1⟩
        (hoff x hx τ hτ hz).2))).1
    have hsub : R ⊆ G '' ((A \ faceRim t) ×ˢ Ioo 0 1) := by
      intro z hz
      refine hOU.le ⟨?_, hR hz⟩
      by_contra hzO
      obtain ⟨w, hwR, hwO, hwK⟩ := hRc O (G '' (A ×ˢ Icc 0 1))ᶜ hO hK.isOpen_compl
        (fun w hw => (em (w ∈ G '' (A ×ˢ Icc 0 1))).imp (hRK w hw) id)
        (hne.imp fun w hw => ⟨hw.1, hRK w hw.1 hw.2⟩) ⟨z, hz, fun h => hzO (hRK z hz h)⟩
      exact hwK (image_mono (Set.prod_mono sdiff_subset Ioo_subset_Icc_self)
        (hOU.le ⟨hwO, hR hwR⟩))
    exact ⟨hsub, closure_minimal
      (hsub.trans (image_mono (Set.prod_mono sdiff_subset Ioo_subset_Icc_self))) hK⟩
  -- an end of one cell off the rim misses the other cell
  have hend : ∀ {A B : Set E} {G G' : E × ℝ → E}, IsClosed A → A ⊆ S ∩ convexHull ℝ (t : Set E) →
      B ⊆ S ∩ convexHull ℝ (t : Set E) → Disjoint A B → IsCellOver f S t A F G →
      IsCellOver f S t B F G' → ∀ e, e = (0 : ℝ) ∨ e = 1 → ∀ x ∈ A, ∀ τ ∈ Icc (0 : ℝ) 1,
      ∀ y ∈ B \ faceRim t, G (x, τ) ≠ G' (y, e) := by
    intro A B G G' hA hAS hBS hdisj hG hG' e he x hx τ hτ y hy heq
    have heI : e ∈ Icc (0 : ℝ) 1 := by rcases he with rfl | rfl <;> simp
    obtain ⟨y₀, hy₀⟩ := hG'.nonempty_rim
    set R := (fun z => G' (z, e)) '' (B \ faceRim t)
    have hc : ContinuousOn (fun z => G' (z, e)) B :=
      hG'.continuousOn.comp (by fun_prop) fun z hz => mk_mem_prod hz heI
    refine hrim hAS hBS hdisj hG hG' x hx τ hτ y₀ hy₀ e heI ?_ |>.elim
    have hR : closure R ⊆ G '' (A ×ˢ Icc 0 1) := by
      refine (hin hA hAS hG R ?_ (hG'.isPreconnected.image _ (hc.mono sdiff_subset)) ?_
        ⟨_, mem_image_of_mem _ hy, ⟨(x, τ), ⟨hx, hτ⟩, heq⟩⟩).2
      · rintro _ ⟨z, hz, rfl⟩
        exact hG'.mapsTo (mk_mem_prod hz.1 heI)
      rintro a ha α hα ⟨z, hz, hza⟩
      have haR : a ∉ faceRim t := fun har => by
        have h1 : G (a, α) ∈ faceRim t := by
          have hsk : a ∈ skeleton K k := (mem_skeleton_iff ht hk hk1 (hAS ha).2).2 har
          obtain ⟨u, hu, hle, hau⟩ := hsk
          refine (mem_skeleton_iff ht hk hk1 (hG.mapsTo (mk_mem_prod ha hα))).1 ⟨u, hu, hle, ?_⟩
          rw [hG.eq_rim a ⟨ha, har⟩ α hα]
          exact hF.mem_face u hu hle a ⟨(hAS ha).1, hau⟩ α hα
        exact hG'.notMem_rim z hz e heI (by rw [show G' (z, e) = G (a, α) from hza]; exact h1)
      refine ⟨haR, hα.1.lt_of_ne fun h0 => ?_, hα.2.lt_of_ne fun h1 => ?_⟩
      · subst h0
        simp only [hG.apply_zero a ha] at hza
        rcases he with rfl | rfl
        · rw [hG'.apply_zero z hz.1] at hza
          exact disjoint_left.1 hdisj ha (hza ▸ hz.1)
        · exact (hG'.top z hz.1).2.1 (by rw [hza]; exact (hAS ha).1)
      · subst h1
        simp only at hza
        rcases he with rfl | rfl
        · rw [hG'.apply_zero z hz.1] at hza
          exact (hG.top a ha).2.1 (hza ▸ (hBS hz.1).1)
        · have h2 : G' (y₀, 1) ∈ (fun w => G (w, 1)) '' A := by
            rw [(hG.top a ha).2.2, ← hza, ← (hG'.top z hz.1).2.2]
            exact mem_image_of_mem _ hy₀.1
          obtain ⟨w, hw, hwe⟩ := h2
          exact hrim hAS hBS hdisj hG hG' w hw 1 ⟨zero_le_one, le_rfl⟩ y₀ hy₀ 1
            ⟨zero_le_one, le_rfl⟩ hwe
    obtain ⟨⟨w, α⟩, ⟨hw, hα⟩, hwe⟩ := hR
      ((hc.continuousWithinAt hy₀.1 |>.mono sdiff_subset).mem_closure_image
        (hG'.subset_closure hy₀.1))
    exact absurd hwe (hrim hAS hBS hdisj hG hG' w hw α hα y₀ hy₀ e heI)
  intro heq
  by_cases hxr : x ∈ faceRim t
  · exact hrim hBS hAS hdisj.symm hG' hG y hy σ hσ x ⟨hx, hxr⟩ τ hτ heq.symm
  by_cases hyr : y ∈ faceRim t
  · exact hrim hAS hBS hdisj hG hG' x hx τ hτ y ⟨hy, hyr⟩ σ hσ heq
  by_cases hτ' : τ ∈ Ioo (0 : ℝ) 1
  swap
  · have : τ = 0 ∨ τ = 1 := by
      by_contra hne
      push Not at hne
      exact hτ' ⟨hτ.1.lt_of_ne' hne.1, hτ.2.lt_of_ne hne.2⟩
    exact hend hB hBS hAS hdisj.symm hG' hG τ this y hy σ hσ x ⟨hx, hxr⟩ heq.symm
  by_cases hσ' : σ ∈ Ioo (0 : ℝ) 1
  swap
  · have : σ = 0 ∨ σ = 1 := by
      by_contra hne
      push Not at hne
      exact hσ' ⟨hσ.1.lt_of_ne' hne.1, hσ.2.lt_of_ne hne.2⟩
    exact hend hA hAS hBS hdisj hG hG' σ this x hx τ hτ y ⟨hy, hyr⟩ heq
  -- the insides would be equal, and the start of one would be in the other cell
  set U := G '' ((A \ faceRim t) ×ˢ Ioo 0 1)
  have hUc : ContinuousOn G ((A \ faceRim t) ×ˢ Ioo 0 1) :=
    hG.continuousOn.mono (Set.prod_mono sdiff_subset Ioo_subset_Icc_self)
  have hUB := (hin hB hBS hG' U (image_subset_iff.2 fun p hp =>
    hG.mapsTo (Set.prod_mono sdiff_subset Ioo_subset_Icc_self hp))
    ((hG.isPreconnected.prod isPreconnected_Ioo).image G hUc) (by
      rintro b hb β hβ ⟨⟨a, α⟩, ⟨ha, hα⟩, hab⟩
      by_cases hbr : b ∈ faceRim t
      · exact absurd hab (hrim hAS hBS hdisj hG hG' a ha.1 α (Ioo_subset_Icc_self hα) b ⟨hb, hbr⟩
          β hβ)
      refine ⟨hbr, hβ.1.lt_of_ne fun h0 => ?_, hβ.2.lt_of_ne fun h1 => ?_⟩
      · exact hend hA hAS hBS hdisj hG hG' β (.inl h0.symm) a ha.1 α (Ioo_subset_Icc_self hα) b
          ⟨hb, hbr⟩ hab
      · exact hend hA hAS hBS hdisj hG hG' β (.inr h1) a ha.1 α (Ioo_subset_Icc_self hα) b
          ⟨hb, hbr⟩ hab)
    ⟨_, mem_image_of_mem G (mk_mem_prod ⟨hx, hxr⟩ hτ'),
      ⟨(y, σ), ⟨hy, hσ⟩, heq.symm⟩⟩).2
  have hmem : ((x, 0) : E × ℝ) ∈ closure ((A \ faceRim t) ×ˢ Ioo (0 : ℝ) 1) := by
    rw [closure_prod_eq, closure_Ioo zero_ne_one]
    exact ⟨_root_.subset_closure ⟨hx, hxr⟩, by simp⟩
  obtain ⟨⟨b, β⟩, ⟨hb, hβ⟩, hbe⟩ := hUB
    (((hG.continuousOn (x, 0) ⟨hx, by simp⟩).mono
      (Set.prod_mono sdiff_subset Ioo_subset_Icc_self)).mem_closure_image hmem)
  exact hend hB hBS hAS hdisj.symm hG' hG 0 (.inl rfl) b hb β hβ x ⟨hx, hxr⟩ hbe

/-- With a cell over each component in the faces of the next size the product extends. -/
theorem IsProductOn.extend [FiniteDimensional ℝ E] {F : E × ℝ → E} (hF : IsProductOn K f S k F)
    (hK : K.faces.Finite) (hf : IsTransverseTo K f) (hd : Canon.IsSmoothNear K f)
    (hSc : IsClosed S) (hS : ∀ x ∈ S, f x = 0) (hk : 2 ≤ k)
    (hcomp : ∀ t ∈ K.faces, ∀ x ∈ S ∩ convexHull ℝ (t : Set E),
      connectedComponentIn ({z | f z = 0} ∩ convexHull ℝ (t : Set E)) x ⊆ S)
    (hcell : ∀ t ∈ K.faces, t.card = k + 1 → ∀ x ∈ S ∩ convexHull ℝ (t : Set E),
      ∃ G, IsCellOver f S t
        (connectedComponentIn ({z | f z = 0} ∩ convexHull ℝ (t : Set E)) x) F G) :
    ∃ F', IsProductOn K f S (k + 1) F' ∧
      ∀ x ∈ S ∩ skeleton K k, ∀ τ ∈ Icc (0 : ℝ) 1, F' (x, τ) = F (x, τ) := by
  classical
  let C : Finset E → E → Set E := fun t x =>
    connectedComponentIn ({z | f z = 0} ∩ convexHull ℝ (t : Set E)) x
  let cell : Finset E → Set E → E × ℝ → E := fun t A =>
    if hA : ∃ G, IsCellOver f S t A F G then hA.choose else F
  let face : E → Finset E := fun x =>
    if hx : ∃ t ∈ K.faces, t.card = k + 1 ∧ x ∈ convexHull ℝ (t : Set E) then hx.choose else ∅
  let F' : E × ℝ → E := fun p =>
    if p.1 ∈ skeleton K k then F p else cell (face p.1) (C (face p.1) p.1) p
  have hspec : ∀ t ∈ K.faces, t.card = k + 1 → ∀ x ∈ S ∩ convexHull ℝ (t : Set E),
      IsCellOver f S t (C t x) F (cell t (C t x)) := fun t ht hc x hx => by
    have h1 := hcell t ht hc x hx
    simp only [cell, C] at h1 ⊢
    rw [dif_pos h1]
    exact h1.choose_spec
  have hmemC : ∀ t : Finset E, ∀ x ∈ S ∩ convexHull ℝ (t : Set E), x ∈ C t x := fun t x hx =>
    mem_connectedComponentIn ⟨hS x hx.1, hx.2⟩
  have hface : ∀ t ∈ K.faces, t.card = k + 1 → ∀ x ∈ convexHull ℝ (t : Set E), x ∉ skeleton K k →
      face x = t := by
    intro t ht hc x hx hxk
    have h1 : ∃ t ∈ K.faces, t.card = k + 1 ∧ x ∈ convexHull ℝ (t : Set E) := ⟨t, ht, hc, hx⟩
    simp only [face, dif_pos h1]
    obtain ⟨hu, huc, hxu⟩ := h1.choose_spec
    by_contra hne
    refine hxk ((mem_skeleton_iff ht hc (by omega) hx).2 ?_)
    obtain ⟨v, hvt, hvu⟩ : ∃ v ∈ t, v ∉ h1.choose := Finset.not_subset.1 fun hsub =>
      hne (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    exact ⟨v, hvt, convexHull_mono (fun y hy => Finset.mem_coe.2
      (Finset.mem_erase.2 ⟨fun (e : y = v) => hvu (e ▸ hy.2), hy.1⟩))
      (K.inter_subset_convexHull ht hu ⟨hx, hxu⟩)⟩
  have hold : ∀ x ∈ skeleton K k, ∀ τ, F' (x, τ) = F (x, τ) := fun x hx τ => if_pos hx
  -- on a component it is the cell over it
  have hnew : ∀ t ∈ K.faces, t.card = k + 1 → ∀ x ∈ S ∩ convexHull ℝ (t : Set E),
      ∀ y ∈ C t x, ∀ τ ∈ Icc (0 : ℝ) 1, F' (y, τ) = cell t (C t x) (y, τ) := by
    intro t ht hc x hx y hy τ hτ
    have hyt := connectedComponentIn_subset _ _ hy
    by_cases hyk : y ∈ skeleton K k
    · rw [hold y hyk]
      exact ((hspec t ht hc x hx).eq_rim y
        ⟨hy, (mem_skeleton_iff ht hc (by omega) hyt.2).1 hyk⟩ τ hτ).symm
    · simp only [F', if_neg hyk, hface t ht hc y hyt.2 hyk]
      rw [show C t y = C t x from (connectedComponentIn_eq hy).symm]
  have hsplit : ∀ x ∈ S ∩ skeleton K (k + 1), x ∉ skeleton K k → ∃ t ∈ K.faces, t.card = k + 1 ∧
      x ∈ S ∩ convexHull ℝ (t : Set E) := fun x ⟨hxS, t, ht, hle, hxt⟩ hxk =>
    ⟨t, ht, le_antisymm hle (by by_contra h'; exact hxk ⟨t, ht, by omega, hxt⟩),
      hxS, hxt⟩
  have hmem : ∀ t ∈ K.faces, t.card ≤ k + 1 → ∀ x ∈ S ∩ convexHull ℝ (t : Set E),
      ∀ τ ∈ Icc (0 : ℝ) 1, F' (x, τ) ∈ convexHull ℝ (t : Set E) := by
    intro t ht hle x hx τ hτ
    rcases hle.lt_or_eq with hlt | hc
    · rw [hold x (convexHull_subset_skeleton ht (Nat.le_of_lt_succ hlt) hx.2)]
      exact hF.mem_face t ht (Nat.le_of_lt_succ hlt) x hx τ hτ
    · rw [hnew t ht hc x hx x (hmemC t x hx) τ hτ]
      exact (hspec t ht hc x hx).mapsTo (mk_mem_prod (hmemC t x hx) hτ)
  -- new points go off the old skeleton
  have hnotMem : ∀ x ∈ S ∩ skeleton K (k + 1), x ∉ skeleton K k → ∀ τ ∈ Icc (0 : ℝ) 1,
      F' (x, τ) ∉ skeleton K k := by
    intro x hx hxk τ hτ hm
    obtain ⟨t, ht, hc, hxt⟩ := hsplit x hx hxk
    rw [hnew t ht hc x hxt x (hmemC t x hxt) τ hτ] at hm
    exact (hspec t ht hc x hxt).notMem_rim x
      ⟨hmemC t x hxt, fun h' => hxk ((mem_skeleton_iff ht hc (by omega) hxt.2).2 h')⟩ τ hτ
      ((mem_skeleton_iff ht hc (by omega)
        ((hspec t ht hc x hxt).mapsTo (mk_mem_prod (hmemC t x hxt) hτ))).1 hm)
  have holdMem : ∀ x ∈ S, x ∈ skeleton K k → ∀ τ ∈ Icc (0 : ℝ) 1, F' (x, τ) ∈ skeleton K k := by
    rintro x hxS ⟨u, hu, hle, hxu⟩ τ hτ
    rw [hold x ⟨u, hu, hle, hxu⟩]
    exact ⟨u, hu, hle, hF.mem_face u hu hle x ⟨hxS, hxu⟩ τ hτ⟩
  refine ⟨F', ⟨?_, ?_, fun x hx => ?_, fun x hx => ?_, hmem, fun x hx τ hτ => ?_⟩,
    fun x hx τ _ => hold x hx.2 τ⟩
  · have := (hK.sep fun t => t.card ≤ k + 1).to_subtype
    refine (LocallyFinite.continuousOn_iUnion
      (f := fun t : {t ∈ K.faces | t.card ≤ k + 1} =>
        (S ∩ convexHull ℝ ((t : Finset E) : Set E)) ×ˢ Icc (0 : ℝ) 1)
      (locallyFinite_of_finite _)
      (fun t => (hSc.inter (t.1.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed).prod
        isClosed_Icc) fun ⟨t, ht, hle⟩ => ?_).mono ?_
    · rcases hle.lt_or_eq with hlt | hc
      · have hsub : S ∩ convexHull ℝ (t : Set E) ⊆ S ∩ skeleton K k :=
          inter_subset_inter_right _ (convexHull_subset_skeleton ht (Nat.le_of_lt_succ hlt))
        exact (hF.continuousOn.mono (prod_mono_left hsub)).congr fun p hp =>
          hold p.1 (hsub hp.1).2 p.2
      rintro ⟨x, τ⟩ ⟨hx, hτ⟩
      set G := cell t (C t x)
      have hG := hspec t ht hc x hx
      have hev : ∀ᶠ p : E × ℝ in 𝓝[(S ∩ convexHull ℝ (t : Set E)) ×ˢ Icc 0 1] (x, τ),
          p.1 ∈ C t x ∧ p.2 ∈ Icc (0 : ℝ) 1 := by
        filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
          ((continuous_fst.tendsto (x, τ)).eventually
            (hf.eventually_mem_connectedComponentIn hd ht ⟨hS x hx.1, hx.2⟩))] with p hp hpC
        exact ⟨hpC ⟨hS p.1 hp.1.1, hp.1.2⟩, hp.2⟩
      refine ((hG.continuousOn (x, τ) ⟨hmemC t x hx, hτ⟩).mono_of_mem_nhdsWithin
        (hev.mono fun p hp => hp)).congr_of_eventuallyEq
        (hev.mono fun p hp => hnew t ht hc x hx p.1 hp.1 p.2 hp.2)
        (hnew t ht hc x hx x (hmemC t x hx) τ hτ)
    · rintro ⟨x, τ⟩ ⟨⟨hxS, t, ht, hle, hxt⟩, hτ⟩
      exact mem_iUnion.2 ⟨⟨t, ht, hle⟩, ⟨hxS, hxt⟩, hτ⟩
  · rintro ⟨x, τ⟩ ⟨hx, hτ⟩ ⟨y, σ⟩ ⟨hy, hσ⟩ he
    by_cases hxk : x ∈ skeleton K k
    · by_cases hyk : y ∈ skeleton K k
      · rw [hold x hxk, hold y hyk] at he
        exact hF.injOn ⟨⟨hx.1, hxk⟩, hτ⟩ ⟨⟨hy.1, hyk⟩, hσ⟩ he
      · exact absurd (he ▸ holdMem x hx.1 hxk τ hτ) (hnotMem y hy hyk σ hσ)
    by_cases hyk : y ∈ skeleton K k
    · exact absurd (he ▸ holdMem y hy.1 hyk σ hσ) (hnotMem x hx hxk τ hτ)
    obtain ⟨t, ht, hc, hxt⟩ := hsplit x hx hxk
    obtain ⟨u, hu, huc, hyu⟩ := hsplit y hy hyk
    obtain rfl : u = t := by
      by_contra hne
      refine hnotMem x hx hxk τ hτ ?_
      have h1 := hmem t ht hc.le x hxt τ hτ
      have h2 : F' (x, τ) ∈ convexHull ℝ (u : Set E) := he ▸ hmem u hu huc.le y hyu σ hσ
      obtain ⟨v, hvt, hvu⟩ : ∃ v ∈ t, v ∉ u := Finset.not_subset.1 fun hsub =>
        hne (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      exact (mem_skeleton_iff ht hc (by omega) h1).2 ⟨v, hvt, convexHull_mono (fun z hz =>
        Finset.mem_coe.2 (Finset.mem_erase.2 ⟨fun (e : z = v) => hvu (e ▸ hz.2), hz.1⟩))
        (K.inter_subset_convexHull ht hu ⟨h1, h2⟩)⟩
    rw [hnew u hu hc x hxt x (hmemC u x hxt) τ hτ, hnew u hu huc y hyu y (hmemC u y hyu) σ hσ] at he
    have hsub : ∀ {x}, x ∈ S ∩ convexHull ℝ (u : Set E) → C u x ⊆ S ∩ convexHull ℝ (u : Set E) :=
      fun {x} hx z hz => ⟨hcomp u hu x hx hz, (connectedComponentIn_subset _ _ hz).2⟩
    have hclosed : ∀ x, IsClosed (C u x) := fun x => by
      refine isClosed_componentIn ?_ x
      rw [inter_comm]
      exact (hd.continuousOn.mono (K.convexHull_subset_space hu)).preimage_isClosed_of_isClosed
        (u.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed isClosed_singleton
    by_cases hxy : C u x = C u y
    · rw [← hxy] at he
      exact (hspec u hu hc x hxt).injOn ⟨hmemC u x hxt, hτ⟩ ⟨hxy ▸ hmemC u y hyu, hσ⟩ he
    · refine absurd he (IsCellOver.eq_of_apply_eq hF hu hc (by omega) (hclosed x) (hclosed y)
        (hsub hxt) (hsub hyu) (disjoint_left.2 fun z hzx hzy => hxy ?_) (hspec u hu hc x hxt)
        (hspec u hu huc y hyu) (hmemC u x hxt) (hmemC u y hyu) hτ hσ)
      exact (connectedComponentIn_eq hzx).trans (connectedComponentIn_eq hzy).symm
  · by_cases hxk : x ∈ skeleton K k
    · rw [hold x hxk]; exact hF.apply_zero x ⟨hx.1, hxk⟩
    · obtain ⟨t, ht, hc, hxt⟩ := hsplit x hx hxk
      rw [hnew t ht hc x hxt x (hmemC t x hxt) 0 ⟨le_rfl, zero_le_one⟩]
      exact (hspec t ht hc x hxt).apply_zero x (hmemC t x hxt)
  · by_cases hxk : x ∈ skeleton K k
    · rw [hold x hxk]; exact hF.apply_one x ⟨hx.1, hxk⟩
    · obtain ⟨t, ht, hc, hxt⟩ := hsplit x hx hxk
      rw [hnew t ht hc x hxt x (hmemC t x hxt) 1 ⟨zero_le_one, le_rfl⟩]
      exact ⟨((hspec t ht hc x hxt).top x (hmemC t x hxt)).1,
        ((hspec t ht hc x hxt).top x (hmemC t x hxt)).2.1⟩
  · rw [hold x (skeleton_mono hk hx.2)]
    exact hF.pos x hx τ hτ

end KneserMilnor
