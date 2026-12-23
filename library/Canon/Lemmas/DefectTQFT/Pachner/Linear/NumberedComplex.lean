/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.Pachner.Linear.FullBoundary
import Canon.Lemmas.DefectTQFT.Pachner.Linear.LinearImage
import Canon.Lemmas.DefectTQFT.Pachner.Linear.Pieces
import Canon.Lemmas.DefectTQFT.Pachner.Linear.Triangulate

/-!
# Embedded complexes in barycentric coordinates

The vertices of an embedded complex are numbered by a map `n`.

* `DefectTQFT.Linear.numberedFaces`: the simplices as sets of numbers.
* `DefectTQFT.Linear.isRelative_numberedFaces`: they are a complex with a full boundary.
* `DefectTQFT.Linear.stellar_of_divides`: a subdivision that does not divide the boundary is joined
  to the complex by starrings.
-/

open Finset Module

namespace DefectTQFT.Linear

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [AddCommGroup E] [Module ℝ E] [DecidableEq E]
  {n : V → E} {T : Chain E} {k : ℕ}

open Classical in
/-- The simplices of the complex `T` as sets of numbers of their vertices. -/
def numberedFaces (n : V → E) (T : Chain E) : Finset (Finset V) :=
  univ.filter fun c => ∃ F ∈ T.support, c.image n ⊆ F

omit [DecidableEq V] [AddCommGroup E] [Module ℝ E] in
theorem mem_numberedFaces {c : Finset V} :
    c ∈ numberedFaces n T ↔ ∃ F ∈ T.support, c.image n ⊆ F := by
  simp [numberedFaces]

omit [DecidableEq V] in
/-- The weights of numbered points as weights of points. -/
theorem exists_mem_weights (hn : Function.Injective n) {x : V → ℝ}
    (hx : x ∈ polyhedron (numberedFaces n T)) : ∃ y ∈ weights T,
      point y = Fintype.linearCombination ℝ n x ∧ ∀ v, y (n v) = x v := by
  obtain ⟨c, hc, h₀, h₁, h₂⟩ := Set.mem_iUnion₂.1 hx
  obtain ⟨F, hF, hcF⟩ := mem_numberedFaces.1 hc
  set u := (Finsupp.linearEquivFunOnFinite ℝ ℝ V).symm x with hu
  have hux : ∀ v, u v = x v := fun v => rfl
  have happ : ∀ v, u.mapDomain n (n v) = x v := fun v => Finsupp.mapDomain_apply hn u v
  refine ⟨u.mapDomain n, ⟨fun v => ?_, ?_, F, hF, fun v hv => ?_⟩, ?_, happ⟩
  · by_cases hv : v ∈ Set.range n
    · obtain ⟨v, rfl⟩ := hv
      exact (happ v).symm ▸ h₀ v
    · rw [Finsupp.mapDomain_of_notMem_range _ _ hv]
  · rw [mass, Finsupp.linearCombination_mapDomain, hu,
      Finsupp.linearCombination_eq_fintype_linearCombination_apply]
    exact (sum_congr rfl fun v _ => mul_one _).trans h₁
  · by_cases hv' : v ∈ Set.range n
    · obtain ⟨v, rfl⟩ := hv'
      rw [Finsupp.mem_support_iff, happ] at hv
      exact hcF (mem_image_of_mem n (by_contra fun h => hv (h₂ v h)))
    · rw [Finsupp.mem_support_iff, Finsupp.mapDomain_of_notMem_range _ _ hv'] at hv
      exact absurd rfl hv
  · rw [point, Finsupp.linearCombination_mapDomain, hu,
      Finsupp.linearCombination_eq_fintype_linearCombination_apply]
    rfl

omit [DecidableEq V] in
/-- Barycentric coordinates in an embedded complex are determined by the point. -/
theorem injOn_numberedFaces (hT : Set.InjOn point (weights T)) (hn : Function.Injective n) :
    Set.InjOn (Fintype.linearCombination ℝ n) (polyhedron (numberedFaces n T)) := by
  intro x hx y hy hxy
  obtain ⟨x', hx', hpx, hxx'⟩ := exists_mem_weights hn hx
  obtain ⟨y', hy', hpy, hyy'⟩ := exists_mem_weights hn hy
  obtain rfl := hT hx' hy' (by rw [hpx, hpy, hxy])
  exact funext fun v => (hxx' v).symm.trans (hyy' v)

omit [DecidableEq V] in
/-- The points of an embedded complex have barycentric coordinates. -/
theorem exists_mem_numberedFaces (hn : Function.Injective n)
    (hr : ∀ F ∈ T.support, (F : Set E) ⊆ Set.range n) {z : E} (hz : z ∈ point '' weights T) :
    ∃ x ∈ polyhedron (numberedFaces n T), Fintype.linearCombination ℝ n x = z := by
  obtain ⟨y, ⟨h₀, h₁, F, hF, hy⟩, rfl⟩ := hz
  have hy' : y.support ⊆ univ.image n := fun v hv => by
    obtain ⟨u, rfl⟩ := hr F hF (hy hv)
    exact mem_image_of_mem n (mem_univ u)
  refine ⟨fun v => y (n v), Set.mem_iUnion₂.2 ⟨univ.filter (n · ∈ F), mem_numberedFaces.2
    ⟨F, hF, fun v hv => ?_⟩, fun v => h₀ _, ?_, fun v hv => ?_⟩, ?_⟩
  · obtain ⟨u, hu, rfl⟩ := mem_image.1 hv
    exact (mem_filter.1 hu).2
  · rw [← h₁, mass_eq_sum hy', sum_image hn.injOn]
  · exact Finsupp.notMem_support_iff.1 fun h => hv (mem_filter.2 ⟨mem_univ v, hy h⟩)
  · rw [point_eq_sum hy', sum_image hn.injOn, Fintype.linearCombination_apply]

omit [DecidableEq V] [AddCommGroup E] [Module ℝ E] in
/-- A set of numbered points as an image. -/
theorem exists_image_eq {F : Finset E} (hF : (F : Set E) ⊆ Set.range n) :
    ∃ c : Finset V, c.image n = F := by
  have : F ⊆ univ.image n := fun v hv => by
    obtain ⟨u, rfl⟩ := hF hv
    exact mem_image_of_mem n (mem_univ u)
  obtain ⟨c, -, hc⟩ := subset_image_iff.1 this
  exact ⟨c, hc⟩

omit [DecidableEq V] [AddCommGroup E] [Module ℝ E] in
/-- The simplices of top dimension. -/
theorem mapDomain_numberedFaces (hn : Function.Injective n)
    (hr : ∀ F ∈ T.support, (F : Set E) ⊆ Set.range n) (hT : ∀ F ∈ T.support, F.card = k + 1) :
    (∑ c ∈ numberedFaces n T with c.card = k + 1, simplex c).mapDomain (image n) = T := by
  rw [Finsupp.mapDomain_finsetSum]
  simp only [Finsupp.mapDomain_single]
  conv_rhs => rw [← sum_support T]
  refine sum_nbij (image n) (fun c hc => ?_) (image_injective hn).injOn (fun F hF => ?_)
    fun _ _ => rfl
  · obtain ⟨hc, hck⟩ := mem_filter.1 hc
    obtain ⟨F, hF, hcF⟩ := mem_numberedFaces.1 hc
    rwa [eq_of_subset_of_card_le hcF
      (by rw [card_image_of_injective c hn, hck, hT F hF])]
  · obtain ⟨c, rfl⟩ := exists_image_eq (hr F hF)
    exact ⟨c, mem_coe.2 (mem_filter.2 ⟨mem_numberedFaces.2 ⟨_, hF, Subset.rfl⟩,
      (card_image_of_injective c hn).symm.trans (hT _ hF)⟩), rfl⟩

omit [AddCommGroup E] [Module ℝ E] in
/-- A complex with a full boundary. -/
theorem isRelative_numberedFaces (hn : Function.Injective n)
    (hr : ∀ F ∈ T.support, (F : Set E) ⊆ Set.range n) (hT : ∀ F ∈ T.support, F.card = k + 1)
    (hT₀ : T ≠ 0) (hfull : HasFullBoundary T) :
    IsRelative k (numberedFaces n T) (insert ∅ (numberedFaces n (bd T))) := by
  have hlow (T : Chain E) : IsLowerSet (numberedFaces n T : Set (Finset V)) := fun c c' hc hcT => by
    obtain ⟨F, hF, hcF⟩ := mem_numberedFaces.1 hcT
    exact mem_coe.2 (mem_numberedFaces.2 ⟨F, hF, (image_subset_image hc).trans hcF⟩)
  have hbd : ∀ {s}, s ∈ (bd T).support → ∃ F ∈ T.support, s ⊆ F := fun hs => by
    obtain ⟨F, hF, q, -, rfl⟩ := exists_of_mem_support_bd hs
    exact ⟨F, hF, erase_subset q F⟩
  refine ⟨hlow T, fun c c' hc hcT => ?_, fun c hc => ?_, mem_insert_self _ _, fun c hc => ?_,
    fun c hc hv => ?_, fun c hc => ?_⟩
  · rcases mem_insert.1 (mem_coe.1 hcT) with rfl | hcT
    · exact mem_coe.2 (mem_insert.2 (.inl (subset_empty.1 hc)))
    · exact mem_coe.2 (mem_insert_of_mem (hlow _ hc hcT))
  · rcases mem_insert.1 hc with rfl | hc
    · obtain ⟨F, hF⟩ := Finsupp.support_nonempty_iff.2 hT₀
      exact mem_numberedFaces.2 ⟨F, hF, by simp⟩
    · obtain ⟨s, hs, hcs⟩ := mem_numberedFaces.1 hc
      obtain ⟨F, hF, hsF⟩ := hbd hs
      exact mem_numberedFaces.2 ⟨F, hF, hcs.trans hsF⟩
  · obtain ⟨F, hF, hcF⟩ := mem_numberedFaces.1 hc
    obtain ⟨c', rfl⟩ := exists_image_eq (hr F hF)
    exact ⟨c', mem_numberedFaces.2 ⟨_, hF, Subset.rfl⟩, (image_subset_image_iff hn).1 hcF,
      (card_image_of_injective c' hn).symm.trans (hT _ hF)⟩
  · obtain rfl | hne := c.eq_empty_or_nonempty
    · exact mem_insert_self _ _
    obtain ⟨F, hF, hcF⟩ := mem_numberedFaces.1 hc
    obtain ⟨s, hs, hcs⟩ := hfull F hF _ hcF (hne.image n) fun u hu => by
      obtain ⟨v, hvc, rfl⟩ := mem_image.1 hu
      obtain ⟨s, hs, hvs⟩ := mem_numberedFaces.1 ((mem_insert.1 (hv v hvc)).resolve_left
        (singleton_ne_empty v))
      exact ⟨s, hs, hvs (mem_image_of_mem n (mem_singleton_self v))⟩
    exact mem_insert_of_mem (mem_numberedFaces.2 ⟨s, hs, hcs⟩)
  · refine mem_insert_of_mem (mem_numberedFaces.2 ⟨c.image n, ?_, Subset.rfl⟩)
    rw [← mapDomain_numberedFaces hn hr hT, bd_mapDomain fun s _ => hn.injOn,
      support_mapDomain (P := univ) hn.injOn fun s _ => subset_univ s]
    exact mem_image_of_mem _ hc

/-- The top simplices of a complex that divides `K`. -/
theorem Divides.total_pieces {K : Finset (Finset V)} {X : Finset (Finset (V → ℝ))}
    (h : Divides K X) (h₀ : ∅ ∈ X)
    (hX : ∀ F ∈ X, ∃ c ∈ K, c.card = k + 1 ∧ (F : Set (V → ℝ)) ⊆ closedFace c) :
    total k K (pieces X) = ∑ F ∈ X with F.card = k + 1, simplex F := by
  classical
  ext F
  rw [total, Finsupp.finsetSum_apply, sum_simplex_apply]
  split_ifs with hF
  · obtain ⟨hFX, hFk⟩ := mem_filter.1 hF
    obtain ⟨c, hc, hck, hFc⟩ := hX F hFX
    have hFc' : F ∈ (pieces X c).support := mem_support_pieces.2 ⟨hFX, hFk.trans hck.symm, hFc⟩
    rw [sum_eq_single_of_mem c (mem_filter.2 ⟨hc, hck⟩) fun c' hc' hne => ?_, pieces_apply,
      if_pos (mem_support_pieces.1 hFc')]
    refine Finsupp.notMem_support_iff.1 fun hF' => hne (eq_of_subset_of_card_le ?_ ?_).symm
    · exact (h.isSubdivision h₀).subset_of_subset hc hFc' (mem_support_pieces.1 hF').2.2
    · exact ((mem_filter.1 hc').2.trans hck.symm).le
  · refine sum_eq_zero fun c hc => Finsupp.notMem_support_iff.1 fun hF' => hF ?_
    obtain ⟨h₁, h₂, -⟩ := mem_support_pieces.1 hF'
    exact mem_filter.2 ⟨h₁, h₂.trans (mem_filter.1 hc).2⟩

/-- **A subdivision of an embedded complex** that does not divide the boundary is joined to it by
starrings. -/
theorem stellar_of_divides (hn : Function.Injective n)
    (hr : ∀ F ∈ T.support, (F : Set E) ⊆ Set.range n) (hT : ∀ F ∈ T.support, F.card = k + 1)
    (hT₀ : T ≠ 0) (hfull : HasFullBoundary T) (hi : Set.InjOn point (weights T))
    {X : Finset (Finset (V → ℝ))} (h : Divides (numberedFaces n T) X)
    (hX : ∀ F ∈ X, ∃ c ∈ numberedFaces n T, (F : Set (V → ℝ)) ⊆ closedFace c)
    (h₀ : ∅ ∈ X) (hB : ∀ c ∈ numberedFaces n (bd T), corners c ∈ X) :
    Stellar ∅ T (∑ F ∈ X with F.card = k + 1,
      simplex (F.image (Fintype.linearCombination ℝ n))) := by
  set P := Fintype.linearCombination ℝ n with hP
  have hK := isRelative_numberedFaces hn hr hT hT₀ hfull
  have hs := Stellar.map (h.stellar hK fun c hc => (mem_insert.1 hc).elim
    (fun h => by simpa [h, corners]) (hB c)).symm P ((injOn_numberedFaces hi hn).mono ?_)
  · convert hs using 1
    · rw [total, Finsupp.mapDomain_finsetSum]
      conv_lhs => rw [← mapDomain_numberedFaces hn hr hT, Finsupp.mapDomain_finsetSum]
      refine sum_congr rfl fun c _ => ?_
      rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single, corners, image_image]
      congr 1
      exact image_congr fun v _ => by simp [hP]
    · rw [h.total_pieces h₀ fun F hF => ?_, Finsupp.mapDomain_finsetSum]
      · exact sum_congr rfl fun F _ => by rw [Finsupp.mapDomain_single]
      · obtain ⟨c, hc, hFc⟩ := hX F hF
        obtain ⟨c', hc', hcc', hk⟩ := hK.pure c hc
        exact ⟨c', hc', hk, fun x hx => ⟨(hFc hx).1, (hFc hx).2.1, fun v hv =>
          (hFc hx).2.2 v fun h => hv (hcc' h)⟩⟩
  · rintro _ ⟨u, ⟨h₀, h₁, F, hF, hFu⟩, rfl⟩
    obtain ⟨c, hc, hF⟩ := mem_biUnion.1 (Finsupp.support_finsetSum hF)
    obtain ⟨hc, -⟩ := mem_filter.1 hc
    exact Set.mem_biUnion hc (convexHull_min
      ((isSubdivision_corners (numberedFaces n T)).subset c hc F hF) (convex_closedFace c)
      (mem_convexHull_iff.2 ⟨u, h₀, h₁, hFu, rfl⟩))

end

end DefectTQFT.Linear
