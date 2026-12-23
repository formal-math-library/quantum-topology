/-
Connected sets off a graph that cuts every triangle of a surface complex into corners.
-/
import Canon.Lemmas.Jordan.StripCrossing
import Canon.Lemmas.Triangulation.Realization

/-!
# Off a graph dual to the triangles

In the standard realisation of a complex of triangles let a closed set `Z` avoid the vertices,
meet every edge once and every triangle in a connected set.  In a triangle the three corners are
in three different components of the complement of `Z`, as a path between two of them crosses the
connected set that joins the edges.  So a connected set off `Z` lies in the open star of a vertex.

## Main results

* `FieldTheoryResults.RTDefect.DualFaces.single_notMem_connectedComponentIn`: corners are separated.
* `FieldTheoryResults.RTDefect.DualFaces.exists_forall_ne_zero`: connected sets off `Z` lie in open stars.
-/

open Set AbstractSimplicialComplex Filter
open scoped Topology

namespace FieldTheoryResults.RTDefect.DualFaces

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The coordinates of a point of a triangle sum to one. -/
theorem add_add_eq_one {u w c : ι} (huw : u ≠ w) (huc : u ≠ c) (hwc : w ≠ c) {z : ι → ℝ}
    (hz : z ∈ closedFace ({u, w, c} : Finset ι)) : z u + z w + z c = 1 := by
  rw [← hz.1.2, ← Finset.sum_subset (Finset.subset_univ ({u, w, c} : Finset ι))
    fun i _ hi => hz.2 i hi]
  simp [huw, huc, hwc, add_assoc]

/-- A point of a triangle is determined by one coordinate and the difference of the others. -/
theorem eq_of_diff_eq {u w c : ι} (huw : u ≠ w) (huc : u ≠ c) (hwc : w ≠ c) {z z' : ι → ℝ}
    (hz : z ∈ closedFace ({u, w, c} : Finset ι)) (hz' : z' ∈ closedFace ({u, w, c} : Finset ι))
    (h₁ : z w - z u = z' w - z' u) (h₂ : z c = z' c) : z = z' := by
  have h := add_add_eq_one huw huc hwc hz
  have h' := add_add_eq_one huw huc hwc hz'
  funext i
  by_cases hi : i ∈ ({u, w, c} : Finset ι)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> linarith
  · rw [hz.2 i hi, hz'.2 i hi]

omit [DecidableEq ι] in
/-- The points of a closed face near a point off a closed set are joined to it off that set. -/
theorem eventually_segment_subset {s : Finset ι} {Z : Set (ι → ℝ)} (hZ : IsClosed Z) {x : ι → ℝ}
    (hx : x ∈ closedFace s \ Z) :
    ∀ᶠ y in 𝓝[closedFace s \ Z] x, segment ℝ x y ⊆ closedFace s \ Z := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hZ.isOpen_compl x hx.2
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hε)]
    with y hy hyb z hz
  exact ⟨(convex_closedFace s).segment_subset hx.1 hy.1 hz,
    hball ((convex_ball x ε).segment_subset (Metric.mem_ball_self hε) hyb hz)⟩

omit [DecidableEq ι] in
/-- Two points in one component of a closed face off a closed set are joined there. -/
theorem joinedIn_of_mem_connectedComponentIn {s : Finset ι} {Z : Set (ι → ℝ)} (hZ : IsClosed Z)
    {x y : ι → ℝ} (h : y ∈ connectedComponentIn (closedFace s \ Z) x) :
    JoinedIn (closedFace s \ Z) x y := by
  have hx : x ∈ closedFace s \ Z := connectedComponentIn_nonempty_iff.1 ⟨y, h⟩
  refine isPreconnected_connectedComponentIn.induction₂'
    (fun a b => JoinedIn (closedFace s \ Z) a b) (fun a ha => ?_)
    (fun a b c _ _ _ => JoinedIn.trans) (mem_connectedComponentIn hx) h
  have hsub := connectedComponentIn_subset (closedFace s \ Z) x
  filter_upwards [nhdsWithin_mono a hsub (eventually_segment_subset hZ (hsub ha))] with b hb
  exact ⟨JoinedIn.of_segment_subset hb, (JoinedIn.of_segment_subset hb).symm⟩

/-- **Corners are separated.**  A closed set that avoids two vertices of a triangle, meets its
edge and one more edge and is connected there separates the two vertices. -/
theorem single_notMem_connectedComponentIn {u w c : ι} (huw : u ≠ w) (huc : u ≠ c) (hwc : w ≠ c)
    {Z : Set (ι → ℝ)} (hZ : IsClosed Z)
    (hconn : IsPreconnected (Z ∩ closedFace ({u, w, c} : Finset ι)))
    (hp : (Z ∩ closedFace ({u, w} : Finset ι)).Nonempty)
    (hq : (Z ∩ closedFace ({u, c} : Finset ι)).Nonempty)
    (hu : Pi.single u (1 : ℝ) ∉ Z) (hw : Pi.single w (1 : ℝ) ∉ Z) :
    Pi.single w (1 : ℝ) ∉
      connectedComponentIn (closedFace ({u, w, c} : Finset ι) \ Z) (Pi.single u 1) := by
  intro hmem
  obtain ⟨p, hpZ, hpe⟩ := hp
  obtain ⟨q, hqZ, hqe⟩ := hq
  set t : Finset ι := {u, w, c}
  have hpt : p ∈ closedFace t := closedFace_mono (by
    intro i
    simp only [t, Finset.mem_insert, Finset.mem_singleton]
    tauto) hpe
  have hqt : q ∈ closedFace t := closedFace_mono (by
    intro i
    simp only [t, Finset.mem_insert, Finset.mem_singleton]
    tauto) hqe
  have hpc : p c = 0 := hpe.2 c (by simp [huc.symm, hwc.symm])
  have hqw : q w = 0 := hqe.2 w (by simp [huw.symm, hwc])
  let φ : (ι → ℝ) → ℂ := fun z => ⟨z w - z u, z c⟩
  have hφ : Continuous φ := by
    have e : φ = Complex.equivRealProdCLM.symm ∘ fun z => (z w - z u, z c) :=
      funext fun z => Complex.ext (by simp [φ]) (by simp [φ])
    rw [e]
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (((continuous_apply w).sub (continuous_apply u)).prodMk (continuous_apply c))
  have hφu : φ (Pi.single u 1) = ⟨-1, 0⟩ := by simp [φ, huw.symm, huc.symm]
  have hφw : φ (Pi.single w 1) = ⟨1, 0⟩ := by simp [φ, huw, hwc.symm]
  -- the ends of the strip are the two corners
  have hside : ∀ z ∈ Z ∩ closedFace t, -1 < z w - z u ∧ z w - z u < 1 := by
    rintro z ⟨hzZ, hzt⟩
    have h := add_add_eq_one huw huc hwc hzt
    have := hzt.1.1 u
    have := hzt.1.1 w
    have := hzt.1.1 c
    refine ⟨lt_of_le_of_ne (by linarith) fun e => hu ?_,
      lt_of_le_of_ne (by linarith) fun e => hw ?_⟩
    · convert hzZ using 1
      exact eq_of_diff_eq huw huc hwc (single_mem_closedFace (by simp)) hzt
        (by simpa [huw.symm] using e) (by simp [huc.symm]; linarith)
    · convert hzZ using 1
      exact eq_of_diff_eq huw huc hwc (single_mem_closedFace (by simp)) hzt
        (by simpa [huw] using e.symm) (by simp [hwc.symm]; linarith)
  let down : Set ℂ := (fun y : ℝ => (⟨p w - p u, y⟩ : ℂ)) '' Icc (-1) 0
  let up : Set ℂ := (fun y : ℝ => (⟨q w - q u, y⟩ : ℂ)) '' Icc (q c) 2
  have hvert : ∀ a : ℝ, Continuous fun y : ℝ => (⟨a, y⟩ : ℂ) := fun a =>
    Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)
  have hq1 : q c ≤ 2 := by linarith [(mem_Icc_of_mem_stdSimplex hqt.1 c).2]
  have hKc : IsPreconnected (φ '' (Z ∩ closedFace t) ∪ down ∪ up) := by
    refine IsPreconnected.union (φ q) ?_ ?_ (IsPreconnected.union (φ p) ?_ ?_
      (hconn.image φ hφ.continuousOn) (isPreconnected_Icc.image _ (hvert _).continuousOn))
      (isPreconnected_Icc.image _ (hvert _).continuousOn)
    · exact Or.inl ⟨q, ⟨hqZ, hqt⟩, rfl⟩
    · exact ⟨q c, ⟨le_rfl, hq1⟩, rfl⟩
    · exact ⟨p, ⟨hpZ, hpt⟩, rfl⟩
    · exact ⟨0, by simp, by simp [φ, hpc]⟩
  have hK : IsCompact (φ '' (Z ∩ closedFace t) ∪ down ∪ up) :=
    ((((isCompact_closedFace t).inter_left hZ).image hφ).union
      (isCompact_Icc.image (hvert _))).union (isCompact_Icc.image (hvert _))
  obtain ⟨γ, hγ⟩ := joinedIn_of_mem_connectedComponentIn hZ hmem
  have hγmem : ∀ s ∈ Icc (0 : ℝ) 1, γ.extend s ∈ closedFace t \ Z := fun s hs => by
    rw [γ.extend_apply hs]
    exact hγ _
  have hre : ∀ z ∈ φ '' (Z ∩ closedFace t) ∪ down ∪ up, -1 < z.re ∧ z.re < 1 := by
    rintro z ((⟨y, hy, rfl⟩ | ⟨y, -, rfl⟩) | ⟨y, -, rfl⟩)
    exacts [hside y hy, hside p ⟨hpZ, hpt⟩, hside q ⟨hqZ, hqt⟩]
  have hlow : (⟨p w - p u, -1⟩ : ℂ) ∈ φ '' (Z ∩ closedFace t) ∪ down ∪ up :=
    Or.inl (Or.inr ⟨-1, by simp, rfl⟩)
  have hhigh : (⟨q w - q u, 2⟩ : ℂ) ∈ φ '' (Z ∩ closedFace t) ∪ down ∪ up :=
    Or.inr ⟨2, ⟨hq1, le_rfl⟩, rfl⟩
  obtain ⟨_, ⟨s, hs, rfl⟩, hsK⟩ := Jordan.inter_nonempty_of_crossing hK hKc
    (γ := φ ∘ γ.extend) (b := -1) (t := 2)
    (hφ.comp γ.continuous_extend).continuousOn
    hlow rfl hhigh rfl
    (fun s hs => by
      have h := mem_Icc_of_mem_stdSimplex (hγmem s hs).1.1 c
      exact ⟨by show -1 ≤ γ.extend s c; linarith [h.1],
        by show γ.extend s c ≤ 2; linarith [h.2]⟩)
    (fun z hz => by
      rw [Function.comp_apply, γ.extend_zero, hφu]
      exact (hre z hz).1)
    (fun z hz => by
      rw [Function.comp_apply, γ.extend_one, hφw]
      exact (hre z hz).2)
  obtain ⟨hzt, hzZ⟩ := hγmem s hs
  refine hzZ ?_
  rw [Function.comp_apply] at hsK
  set z := γ.extend s
  have hsum := add_add_eq_one huw huc hwc hzt
  have := hzt.1.1 w
  have := hzt.1.1 c
  rcases hsK with (⟨y, hy, he⟩ | ⟨y, hy, he⟩) | ⟨y, hy, he⟩ <;>
    obtain ⟨he₁, he₂⟩ := Complex.ext_iff.1 he <;> simp only [φ] at he₁ he₂
  · rw [← eq_of_diff_eq huw huc hwc hy.2 hzt he₁ he₂]
    exact hy.1
  · rw [← eq_of_diff_eq huw huc hwc hpt hzt he₁ (by linarith [hy.2])]
    exact hpZ
  · have hqs := add_add_eq_one huw huc hwc hqt
    rw [← eq_of_diff_eq huw huc hwc hqt hzt he₁ (by linarith [hy.1])]
    exact hqZ

variable {F : Set (Finset ι)} {Z : Set (ι → ℝ)}
  (hpure : ∀ s ∈ F, ∃ t ∈ F, s ⊆ t ∧ t.card = 3)
  (hdown : ∀ t ∈ F, ∀ s ⊆ t, s.Nonempty → s ∈ F)
  (hZ : IsClosed Z) (hvert : ∀ v : ι, Pi.single v (1 : ℝ) ∉ Z)
  (hedge : ∀ s ∈ F, s.card = 2 → ∃! z, z ∈ Z ∩ closedFace s)
  (hconn : ∀ t ∈ F, t.card = 3 → IsPreconnected (Z ∩ closedFace t))

include hedge in
/-- A point off `Z` of an edge is joined off `Z` along it to an end where it is not zero. -/
theorem exists_segment_off {a b : ι} (hab : a ≠ b) (he : ({a, b} : Finset ι) ∈ F) {x : ι → ℝ}
    (hx : x ∈ closedFace ({a, b} : Finset ι)) (hxZ : x ∉ Z) :
    ∃ u ∈ ({a, b} : Finset ι), x u ≠ 0 ∧ ∀ y ∈ segment ℝ x (Pi.single u 1), y ∉ Z := by
  have hsum : ∀ y ∈ closedFace ({a, b} : Finset ι), y a + y b = 1 := fun y hy => by
    rw [← hy.1.2, ← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset ι))
      fun i _ hi => hy.2 i hi, Finset.sum_pair hab]
  have hseg : ∀ u ∈ ({a, b} : Finset ι), segment ℝ x (Pi.single u 1) ⊆
      closedFace ({a, b} : Finset ι) := fun u hu =>
    (convex_closedFace _).segment_subset hx (single_mem_closedFace hu)
  obtain ⟨p, -, huniq⟩ := hedge _ he (Finset.card_pair hab)
  have hmono : ∀ u ∈ ({a, b} : Finset ι), ∀ y ∈ segment ℝ x (Pi.single u 1), x u ≤ y u := by
    rintro u hu y ⟨α, β, -, hβ, h1, rfl⟩
    have h2 := (mem_Icc_of_mem_stdSimplex hx.1 u).2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same]
    nlinarith
  -- one of the two halves avoids the set
  have key : (∀ y ∈ segment ℝ x (Pi.single a 1), y ∉ Z) ∨
      ∀ y ∈ segment ℝ x (Pi.single b 1), y ∉ Z := by
    by_contra! h
    obtain ⟨⟨y, hy, hyZ⟩, y', hy', hyZ'⟩ := h
    obtain rfl : y = y' := (huniq y ⟨hyZ, hseg a (by simp) hy⟩).trans
      (huniq y' ⟨hyZ', hseg b (by simp) hy'⟩).symm
    have h1 := hmono a (by simp) y hy
    have h2 := hmono b (by simp) y hy'
    have h3 := hsum y (hseg a (by simp) hy)
    have h4 := hsum x hx
    refine hxZ ?_
    convert hyZ using 1
    funext i
    by_cases hi : i ∈ ({a, b} : Finset ι)
    · rcases Finset.mem_insert.1 hi with rfl | hi'
      · linarith
      · rw [Finset.mem_singleton.1 hi']
        linarith
    · rw [hx.2 i hi, (hseg a (by simp) hy).2 i hi]
  -- at a vertex the half towards the other end is the whole edge
  have hne : ∀ u v : ι, u ≠ v → ({a, b} : Finset ι) = {u, v} →
      (∀ y ∈ segment ℝ x (Pi.single u 1), y ∉ Z) → x u ≠ 0 := by
    intro u v huv he' hu h0
    rw [he'] at hx hseg
    obtain ⟨z, hz, -⟩ := hedge _ he (Finset.card_pair hab)
    rw [he'] at hz
    have hxv : x v = 1 := by
      have h := hx.1.2
      rw [← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset ι))
        fun i _ hi => hx.2 i hi, Finset.sum_pair huv, h0, zero_add] at h
      exact h
    have hzs : z u + z v = 1 := by
      rw [← hz.2.1.2, ← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset ι))
        fun i _ hi => hz.2.2 i hi, Finset.sum_pair huv]
    refine hu z ⟨z v, z u, hz.2.1.1 v, hz.2.1.1 u, by linarith, funext fun i => ?_⟩ hz.1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hiu : i = u
    · subst hiu
      simp [h0]
    by_cases hiv : i = v
    · subst hiv
      simp [hiu, hxv]
    · simp [hiu, hx.2 i (by simp [hiu, hiv]), hz.2.2 i (by simp [hiu, hiv])]
  rcases key with h | h
  · exact ⟨a, by simp, hne a b hab rfl h, h⟩
  · exact ⟨b, by simp, hne b a hab.symm (Finset.pair_comm a b) h, h⟩

include hdown hedge in
/-- A point off `Z` with a zero coordinate in a triangle belongs to one corner in every triangle
that contains it. -/
theorem exists_corner {t : Finset ι} (ht : t ∈ F) (h3 : t.card = 3) {a : ι} (ha : a ∈ t)
    {x : ι → ℝ} (hx : x ∈ closedFace t) (hxZ : x ∉ Z) (hxa : x a = 0) :
    ∃ u ∈ t, x u ≠ 0 ∧ ∀ t', x ∈ closedFace t' →
      x ∈ connectedComponentIn (closedFace t' \ Z) (Pi.single u 1) := by
  obtain ⟨b, c, hbc, he⟩ := Finset.card_eq_two.1
    (show (t.erase a).card = 2 by rw [Finset.card_erase_of_mem ha, h3])
  have hsub : ({b, c} : Finset ι) ⊆ t := he ▸ Finset.erase_subset a t
  have hxe : x ∈ closedFace ({b, c} : Finset ι) := by
    rw [← he]
    refine ⟨hx.1, fun i hi => ?_⟩
    by_cases hia : i = a
    · rwa [hia]
    · exact hx.2 i fun h => hi (Finset.mem_erase.2 ⟨hia, h⟩)
  obtain ⟨u, hu, hu0, hseg⟩ := exists_segment_off hedge hbc
    (hdown t ht _ hsub (Finset.insert_nonempty _ _)) hxe hxZ
  refine ⟨u, hsub hu, hu0, fun t' hx' => ?_⟩
  have hu' : u ∈ t' := mem_of_mem_closedFace_of_ne_zero hx' hu0
  exact (convex_segment x (Pi.single u 1)).isPreconnected.subset_connectedComponentIn
    (right_mem_segment ℝ _ _)
    (show segment ℝ x (Pi.single u 1) ⊆ closedFace t' \ Z from fun y hy =>
      ⟨(convex_closedFace t').segment_subset hx' (single_mem_closedFace hu') hy, hseg y hy⟩)
    (left_mem_segment ℝ _ _)

include hdown hZ hvert hedge hconn in
/-- Two corners of a triangle are different. -/
theorem eq_of_mem_corner {t : Finset ι} (ht : t ∈ F) (h3 : t.card = 3) {u v : ι} (hu : u ∈ t)
    {x : ι → ℝ} (hxu : x ∈ connectedComponentIn (closedFace t \ Z) (Pi.single u 1))
    (hxv : x ∈ connectedComponentIn (closedFace t \ Z) (Pi.single v 1)) : u = v := by
  by_contra hne
  have hv : v ∈ t := by
    by_contra hv
    obtain ⟨⟨hf, -⟩, -⟩ := connectedComponentIn_nonempty_iff.1 ⟨x, hxv⟩
    have := (connectedComponentIn_nonempty_iff.1 ⟨x, hxv⟩).1.2 v hv
    simp at this
  obtain ⟨c, hc⟩ := Finset.card_eq_one.1 (show ((t.erase u).erase v).card = 1 by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm hne, hv⟩),
      Finset.card_erase_of_mem hu, h3])
  have hc' : c ∈ (t.erase u).erase v := hc ▸ Finset.mem_singleton_self c
  simp only [Finset.mem_erase] at hc'
  obtain ⟨hcv, hcu, hct⟩ := hc'
  have ht' : t = {u, v, c} := (Finset.eq_of_subset_of_card_le
    (by simp [Finset.insert_subset_iff, hu, hv, hct])
    (by rw [h3]; simp [hne, Ne.symm hcu, Ne.symm hcv])).symm
  have hed : ∀ e : Finset ι, e ⊆ t → e.card = 2 → (Z ∩ closedFace e).Nonempty := fun e he hc2 => by
    obtain ⟨z, hz, -⟩ := hedge e (hdown t ht e he (Finset.card_pos.1 (by omega))) hc2
    exact ⟨z, hz⟩
  refine single_notMem_connectedComponentIn hne (Ne.symm hcu) (Ne.symm hcv) hZ
    (ht' ▸ hconn t ht h3) (hed _ (by simp [Finset.insert_subset_iff, hu, hv])
      (Finset.card_pair hne)) (hed _ (by simp [Finset.insert_subset_iff, hu, hct])
      (Finset.card_pair (Ne.symm hcu))) (hvert u) (hvert v) ?_
  rw [← ht']
  have h := connectedComponentIn_eq hxu
  rw [← connectedComponentIn_eq hxv] at h
  rw [h]
  exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨x, hxv⟩)

omit [DecidableEq ι] in
/-- The closure of a component adds only points of `Z`. -/
theorem mem_of_mem_closure_component {t : Finset ι} {y x : ι → ℝ}
    (hx : x ∈ closure (connectedComponentIn (closedFace t \ Z) y)) (hxZ : x ∉ Z) :
    x ∈ connectedComponentIn (closedFace t \ Z) y := by
  obtain ⟨w, hw⟩ := closure_nonempty_iff.1 ⟨x, hx⟩
  have hy := connectedComponentIn_nonempty_iff.1 ⟨w, hw⟩
  have hxt : x ∈ closedFace t := closure_minimal
    (fun z hz => (connectedComponentIn_subset _ _ hz).1) (isClosed_closedFace t) hx
  exact (isPreconnected_connectedComponentIn.subset_closure (t := insert x
      (connectedComponentIn (closedFace t \ Z) y)) (subset_insert _ _)
      (insert_subset hx subset_closure)).subset_connectedComponentIn
    (mem_insert_of_mem _ (mem_connectedComponentIn hy))
    (insert_subset (show x ∈ closedFace t \ Z from ⟨hxt, hxZ⟩) (connectedComponentIn_subset _ _))
    (mem_insert _ _)

include hZ in
omit [DecidableEq ι] in
/-- The closure of the other components adds only points of `Z`. -/
theorem notMem_of_mem_closure_diff {t : Finset ι} {y x : ι → ℝ}
    (hx : x ∈ closure ((closedFace t \ Z) \ connectedComponentIn (closedFace t \ Z) y))
    (hxZ : x ∉ Z) :
    x ∈ closedFace t \ Z ∧ x ∉ connectedComponentIn (closedFace t \ Z) y := by
  have hxt : x ∈ closedFace t := closure_minimal (fun z hz => hz.1.1) (isClosed_closedFace t) hx
  refine ⟨⟨hxt, hxZ⟩, fun hc => ?_⟩
  obtain ⟨U, hU, hxU, hsub⟩ := mem_nhdsWithin.1 (eventually_segment_subset hZ ⟨hxt, hxZ⟩)
  obtain ⟨z, hzU, hz, hzc⟩ := mem_closure_iff.1 hx U hU hxU
  refine hzc ?_
  rw [connectedComponentIn_eq hc]
  exact (convex_segment x z).isPreconnected.subset_connectedComponentIn (left_mem_segment ℝ x z)
    (hsub ⟨hzU, hz⟩) (right_mem_segment ℝ x z)

include hpure hdown hZ hvert hedge hconn in
/-- **A connected set off `Z` lies in the open star of a vertex.** -/
theorem exists_forall_ne_zero {C : Set (ι → ℝ)} (hC : IsPreconnected C)
    (hsub : C ⊆ (⋃ s ∈ F, closedFace s) \ Z) (hne : C.Nonempty) :
    ∃ v, {v} ∈ F ∧ ∀ z ∈ C, z v ≠ 0 := by
  have htri : ∀ z ∈ C, ∃ t ∈ F, t.card = 3 ∧ z ∈ closedFace t := fun z hz => by
    obtain ⟨s, hs, hzs⟩ := mem_iUnion₂.1 (hsub hz).1
    obtain ⟨t, ht, hst, h3⟩ := hpure s hs
    exact ⟨t, ht, h3, closedFace_mono hst hzs⟩
  have hlift : ∀ {t t' : Finset ι}, t.card = 3 → t'.card = 3 → t ≠ t' → ∀ {z},
      z ∈ closedFace t' → ∃ a ∈ t, z a = 0 := fun {t t'} h h' hne z hz => by
    obtain ⟨a, ha, ha'⟩ : ∃ a ∈ t, a ∉ t' := Finset.not_subset.1 fun hs =>
      hne (Finset.eq_of_subset_of_card_le hs (by omega))
    exact ⟨a, ha, hz.2 a ha'⟩
  let G : Set (Finset ι) := {t ∈ F | t.card = 3}
  have hG : G.Finite := toFinite _
  obtain ⟨x, hx⟩ := hne
  obtain ⟨t₀, ht₀, h₀, hxt⟩ := htri x hx
  by_cases hcorner : ∃ v ∈ t₀, x ∈ connectedComponentIn (closedFace t₀ \ Z) (Pi.single v 1)
  · obtain ⟨v, hv, hxv⟩ := hcorner
    refine ⟨v, hdown t₀ ht₀ _ (by simpa) (Finset.singleton_nonempty v), ?_⟩
    let A := ⋃ t ∈ G, closure (connectedComponentIn (closedFace t \ Z) (Pi.single v 1))
    let B := ⋃ t ∈ G, closure ((closedFace t \ Z) \
      connectedComponentIn (closedFace t \ Z) (Pi.single v 1))
    have hmem : ∀ z ∈ C, z ∈ A → ∃ t ∈ G,
        z ∈ connectedComponentIn (closedFace t \ Z) (Pi.single v 1) := fun z hz h => by
      obtain ⟨t, ht, hzt⟩ := mem_iUnion₂.1 h
      exact ⟨t, ht, mem_of_mem_closure_component hzt (hsub hz).2⟩
    have hAB : ∀ z ∈ C, z ∈ A → z ∉ B := fun z hz hA hB => by
      obtain ⟨t, ht, hzt⟩ := hmem z hz hA
      obtain ⟨t', ht', hzt'⟩ := mem_iUnion₂.1 hB
      obtain ⟨⟨hz', -⟩, hn⟩ := notMem_of_mem_closure_diff hZ hzt' (hsub hz).2
      refine hn ?_
      by_cases hne : t = t'
      · exact hne ▸ hzt
      obtain ⟨a, ha, hza⟩ := hlift ht.2 ht'.2 hne hz'
      obtain ⟨u, hu, -, hall⟩ := exists_corner hdown hedge ht.1 ht.2 ha
        (connectedComponentIn_subset _ _ hzt).1 (hsub hz).2 hza
      obtain rfl := eq_of_mem_corner hdown hZ hvert hedge hconn ht.1 ht.2 hu
        (hall t (connectedComponentIn_subset _ _ hzt).1) hzt
      exact hall t' hz'
    have hcl : ∀ f : Finset ι → Set (ι → ℝ), IsClosed (⋃ t ∈ G, closure (f t)) := fun f =>
      hG.isClosed_biUnion fun t _ => isClosed_closure
    have hCA : C ⊆ A := by
      intro z hz
      by_contra hzA
      have hcov : C ⊆ A ∪ B := fun y hy => by
        obtain ⟨t, ht, h3, hyt⟩ := htri y hy
        by_cases h : y ∈ connectedComponentIn (closedFace t \ Z) (Pi.single v 1)
        · exact Or.inl (mem_iUnion₂.2 ⟨t, ⟨ht, h3⟩, subset_closure h⟩)
        · exact Or.inr (mem_iUnion₂.2 ⟨t, ⟨ht, h3⟩, subset_closure ⟨⟨hyt, (hsub hy).2⟩, h⟩⟩)
      obtain ⟨y, hy, hyA, hyB⟩ := isPreconnected_closed_iff.1 hC A B (hcl _) (hcl _) hcov
        ⟨x, hx, mem_iUnion₂.2 ⟨t₀, ⟨ht₀, h₀⟩, subset_closure hxv⟩⟩
        ⟨z, hz, (hcov hz).resolve_left hzA⟩
      exact hAB y hy hyA hyB
    intro z hz hzv
    obtain ⟨t, ht, hzt⟩ := hmem z hz (hCA hz)
    have hvt : v ∈ t := by
      by_contra h
      have := (connectedComponentIn_nonempty_iff.1 ⟨z, hzt⟩).1.2 v h
      simp at this
    obtain ⟨u, hu, hu0, hall⟩ := exists_corner hdown hedge ht.1 ht.2 hvt
      (connectedComponentIn_subset _ _ hzt).1 (hsub hz).2 hzv
    obtain rfl := eq_of_mem_corner hdown hZ hvert hedge hconn ht.1 ht.2 hu
      (hall t (connectedComponentIn_subset _ _ hzt).1) hzt
    exact hu0 hzv
  · -- a component inside an open triangle
    set K := connectedComponentIn (closedFace t₀ \ Z) x
    have hpos : ∀ z ∈ K, ∀ a ∈ t₀, z a ≠ 0 := fun z hz a ha h0 => by
      obtain ⟨u, hu, -, hall⟩ := exists_corner hdown hedge ht₀ h₀ ha
        (connectedComponentIn_subset _ _ hz).1 (connectedComponentIn_subset _ _ hz).2 h0
      refine hcorner ⟨u, hu, ?_⟩
      rw [connectedComponentIn_eq (hall t₀ (connectedComponentIn_subset _ _ hz).1),
        ← connectedComponentIn_eq hz]
      exact mem_connectedComponentIn ⟨hxt, (hsub hx).2⟩
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (show 0 < t₀.card by omega)
    refine ⟨v, hdown t₀ ht₀ _ (by simpa) (Finset.singleton_nonempty v), ?_⟩
    suffices hCK : C ⊆ K from fun z hz => hpos z (hCK hz) v hv
    intro z hz
    by_contra hzK
    let B := closure ((closedFace t₀ \ Z) \ K) ∪ ⋃ t ∈ G \ {t₀}, closedFace t
    have hcov : C ⊆ closure K ∪ B := fun y hy => by
      obtain ⟨t, ht, h3, hyt⟩ := htri y hy
      by_cases hne : t = t₀
      · subst hne
        by_cases h : y ∈ K
        · exact Or.inl (subset_closure h)
        · exact Or.inr (Or.inl (subset_closure ⟨⟨hyt, (hsub hy).2⟩, h⟩))
      · exact Or.inr (Or.inr (mem_iUnion₂.2 ⟨t, ⟨⟨ht, h3⟩, hne⟩, hyt⟩))
    obtain ⟨y, hy, hyK, hyB⟩ := isPreconnected_closed_iff.1 hC _ B isClosed_closure
      (isClosed_closure.union (hG.sdiff.isClosed_biUnion fun t _ => isClosed_closedFace t)) hcov
      ⟨x, hx, subset_closure (mem_connectedComponentIn ⟨hxt, (hsub hx).2⟩)⟩
      ⟨z, hz, (hcov hz).resolve_left fun h =>
        hzK (mem_of_mem_closure_component h (hsub hz).2)⟩
    replace hyK := mem_of_mem_closure_component hyK (hsub hy).2
    rcases hyB with h | h
    · exact (notMem_of_mem_closure_diff hZ h (hsub hy).2).2 hyK
    · obtain ⟨t, ⟨ht, hne⟩, hyt⟩ := mem_iUnion₂.1 h
      obtain ⟨a, ha, hya⟩ := hlift h₀ ht.2 (Ne.symm hne) hyt
      exact hpos y hyK a ha hya

end FieldTheoryResults.RTDefect.DualFaces
