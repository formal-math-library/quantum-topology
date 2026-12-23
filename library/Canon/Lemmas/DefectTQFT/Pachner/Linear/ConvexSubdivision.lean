/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.Pachner.Linear.FanRegular
import Canon.Lemmas.DefectTQFT.Pachner.Linear.Flags

/-!
# Linear subdivisions are joined to the complex

Inside a simplex, every wall of a subdivision is bent by one of finitely many functions
`max 0 (p + |h|)`, with functionals `p` and `h`, that vanish on `B`.  Starrings of inner edges cut
the subdivision until all of them are linear on its simplices.  Then their sum, with a small
multiple of a function that is convex at the new walls, is convex.

* `DefectTQFT.Linear.IsStage`: subdivisions whose new walls are convex.
* `DefectTQFT.Linear.exists_isConvexOn`: starrings of inner edges make the pieces convex.
* `DefectTQFT.Linear.stellar_subdivision`: a subdivision that does not change the boundary is joined
  to the complex by starrings of inner simplices and their inverses.
-/

open Finset Module Filter Topology

namespace DefectTQFT.Linear

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For a pair `(p, h)` in `G` the wall `W` lies in the zeros of `h`, where `p + |h|` is positive
and bends. -/
def IsBent (G : Set (Dual ℝ (V → ℝ) × Dual ℝ (V → ℝ))) (W : Finset (V → ℝ)) (v v' : V → ℝ) :
    Prop :=
  ∃ g ∈ G, (∀ x ∈ W, g.2 x = 0 ∧ 0 ≤ g.1 x) ∧ (∃ x ∈ W, 0 < g.1 x) ∧ g.2 v ≠ 0 ∧ g.2 v' ≠ 0

/-- A subdivision with a function that is convex at all walls that are not bent by `G`. -/
structure IsStage (n : ℕ) (K B : Finset (Finset V))
    (G : Set (Dual ℝ (V → ℝ) × Dual ℝ (V → ℝ))) (C : Finset V → Chain (V → ℝ)) : Prop where
  isSubdivision : IsSubdivision K C
  eq_simplex : ∀ c ∈ B, C c = simplex (corners c)
  injOn : Set.InjOn point (weights (total n K C))
  exists_isConvexFor : ∃ H : (V → ℝ) → ℝ, ∀ c ∈ K, ∀ s s' v v', IsWall (C c) s s' v v' →
    IsConvexFor (IsBent G) id H s s' v v'

variable {n : ℕ} {K B : Finset (Finset V)} {G : Set (Dual ℝ (V → ℝ) × Dual ℝ (V → ℝ))}
  {C : Finset V → Chain (V → ℝ)} {e : Finset (V → ℝ)} {t : V → ℝ}

omit [DecidableEq V] in
theorem total_starAt : total n K (fun c => starAt e t (C c)) = starAt e t (total n K C) :=
  (map_sum _ _ _).symm

/-- A point inside an edge is no vertex of an embedded complex. -/
theorem IsInner.notMem {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {T : Chain E}
    (hT : Set.InjOn point (weights T)) {e F : Finset E} {t : E} (ht : IsInner e t)
    (he : 1 < e.card) (heF : ∃ F ∈ T.support, e ⊆ F) (hF : F ∈ T.support) : t ∉ F := by
  intro htF
  obtain ⟨a, ha, ha₁, hat⟩ := ht
  obtain ⟨F', hF', heF'⟩ := heF
  have hw : weigh e a ∈ weights T := by
    refine ⟨fun v => ?_, (mass_weigh e a).trans ha₁, F', hF', (support_weigh e a).trans heF'⟩
    by_cases hv : v ∈ e
    · exact weigh_apply_of_mem a hv ▸ (ha v hv).le
    · exact (weigh_apply_of_notMem a hv).ge
  have hs : Finsupp.single t 1 ∈ weights T := by
    refine ⟨fun v => ?_, by simp [mass], F, hF, Finsupp.support_single_subset.trans
      (singleton_subset_iff.2 htF)⟩
    rw [Finsupp.single_apply]
    split_ifs
    exacts [zero_le_one, le_rfl]
  have h := hT hw hs (by rw [point_weigh, hat]; simp [point])
  refine he.not_ge (card_le_one_iff_subset_singleton.2 ⟨t, fun v hv => mem_singleton.2 ?_⟩)
  by_contra hvt
  have := DFunLike.congr_fun h v
  rw [weigh_apply_of_mem a hv, Finsupp.single_eq_of_ne hvt] at this
  exact (ha v hv).ne' this

omit [DecidableEq V] in
theorem mem_closedFace_of_isInner {c : Finset V} (ht : IsInner e t)
    (he : (e : Set (V → ℝ)) ⊆ closedFace c) : t ∈ closedFace c := by
  obtain ⟨a, ha, ha₁, rfl⟩ := ht
  refine ⟨fun v => ?_, ?_, fun v hv => ?_⟩
  · rw [Finset.sum_apply]
    exact sum_nonneg fun x hx => mul_nonneg (ha x hx).le ((he hx).1 v)
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [sum_comm, ← ha₁]
    exact sum_congr rfl fun x hx => by rw [← mul_sum, (he hx).2.1, mul_one]
  · rw [Finset.sum_apply]
    exact sum_eq_zero fun x hx => by rw [Pi.smul_apply, (he hx).2.2 v hv, smul_zero]

/-- The simplices of a starred subdivision. -/
theorem isSubdivision_starAt (hC : IsSubdivision K C) (ht : IsInner e t) (hte : t ∉ e)
    (hne : e.Nonempty) (htC : ∀ c ∈ K, ∀ F ∈ (C c).support, t ∉ F) :
    IsSubdivision K fun c => starAt e t (C c) where
  empty := by
    rw [hC.empty, starAt_simplex (notMem_empty t), if_neg fun h => hne.ne_empty (subset_empty.1 h)]
  bd_eq c hc := by rw [bd_starAt, hC.bd_eq c hc, map_sum]
  card_eq c hc F hF := card_of_mem_support_starAt (htC c hc) (hC.card_eq c hc) hF
  subset c hc F hF := by
    rcases mem_support_starAt (htC c hc) hF with ⟨hF, -⟩ | ⟨u, hu, heu, x, hx, rfl⟩
    · exact hC.subset c hc F hF
    · have h := hC.subset c hc u hu
      rw [coe_insert, Set.insert_subset_iff]
      exact ⟨mem_closedFace_of_isInner ht ((coe_subset.2 heu).trans h),
        (coe_subset.2 (erase_subset x u)).trans h⟩
  affineIndependent c hc F hF := by
    obtain ⟨a, ha, -, hat⟩ := ht
    have hw : (weigh e a).support = e := (support_weigh e a).antisymm fun v hv =>
      Finsupp.mem_support_iff.2 (weigh_apply_of_mem a hv ▸ (ha v hv).ne')
    have := linearIndependent_of_mem_support_starAt (ρ := fun x : V → ℝ => x) (htC c hc) hte hw
      ((point_weigh e a).trans hat) (fun s hs => hC.linearIndependent hc hs) hF
    exact affineIndependent_iff_weights.2 fun c _ h => linearIndependent_iff_weights.1 this c h

/-- A face that is not in `B` is not in the boundary. -/
theorem link_bd_total (hK : IsRelative n K B) (hC : IsSubdivision K C)
    (hB : ∀ c ∈ B, C c = simplex (corners c)) (he : ∀ c ∈ B, ¬e ⊆ corners c) :
    link e (bd (total n K C)) = 0 := by
  let Φ : Chain V →ₗ[ZMod 2] Chain (V → ℝ) := Finsupp.linearCombination (ZMod 2) C
  have hΦ (s : Finset V) : Φ (simplex s) = C s := by simp [Φ]
  have h : bd (total n K C) = Φ (bd (∑ c ∈ K with c.card = n + 1, simplex c)) := by
    rw [total, map_sum, map_sum, map_sum]
    refine sum_congr rfl fun c hc => ?_
    rw [hC.bd_eq c (mem_filter.1 hc).1, bd_simplex, map_sum]
    exact sum_congr rfl fun v _ => (hΦ _).symm
  rw [h, ← sum_support (bd _), map_sum, map_sum]
  refine sum_eq_zero fun s hs => ?_
  rw [hΦ, hB s (hK.boundary s hs)]
  simp [link, he s (hK.boundary s hs)]

/-- Weights on simplices of an embedded complex are determined by their sum and their moment. -/
theorem eq_of_point_eq {E : Type*} [AddCommGroup E] [Module ℝ E] {T : Chain E}
    (hT : Set.InjOn point (weights T)) {F F' : Finset E} (hF : F ∈ T.support) (hF' : F' ∈ T.support)
    {x y : E →₀ ℝ} (hx : ∀ v, 0 ≤ x v) (hy : ∀ v, 0 ≤ y v) (hxF : x.support ⊆ F)
    (hyF : y.support ⊆ F') (hm : mass x = mass y) (hm₀ : 0 < mass x) (hp : point x = point y) :
    x = y := by
  have key {z : E →₀ ℝ} {F : Finset E} (hF : F ∈ T.support) (hz : ∀ v, 0 ≤ z v)
      (hzF : z.support ⊆ F) (hm : mass z = mass x) : (mass x)⁻¹ • z ∈ weights T :=
    ⟨fun v => mul_nonneg (inv_nonneg.2 hm₀.le) (hz v), by
      rw [map_smul, hm, smul_eq_mul, inv_mul_cancel₀ hm₀.ne'], F, hF,
      Finsupp.support_smul.trans hzF⟩
  have := hT (key hF hx hxF rfl) (key hF' hy hyF hm.symm) (by rw [map_smul, map_smul, hp])
  exact smul_right_injective _ (inv_ne_zero hm₀.ne') this

/-- The vertices of the subdivision in `B` are those of `B`. -/
theorem IsSubdivision.exists_eq_single (hK : IsRelative n K B) (hC : IsSubdivision K C)
    (hB : ∀ c ∈ B, C c = simplex (corners c)) (hi : Set.InjOn point (weights (total n K C)))
    {c : Finset V} (hc : c ∈ K) {s : Finset (V → ℝ)} (hs : s ∈ (C c).support) {x : V → ℝ}
    (hx : x ∈ s) (h : ∀ u, {u} ∉ B → x u = 0) : ∃ u, {u} ∈ B ∧ x = Pi.single u 1 := by
  classical
  obtain ⟨hx₀, hx₁, hxc⟩ := hC.subset c hc s hs hx
  set b := c.filter fun u => {u} ∈ B with hb
  have hbK : b ∈ K := hK.isLowerSet (filter_subset _ c) hc
  have hxb : ∀ u ∉ b, x u = 0 := fun u hu => by
    by_cases huc : u ∈ c
    · exact h u fun huB => hu (mem_filter.2 ⟨huc, huB⟩)
    · exact hxc u huc
  obtain ⟨F, hF, hsF⟩ := hC.exists_subset hK hc hs
  obtain ⟨F', hF', hbF'⟩ := hC.exists_subset hK hbK (F := corners b) (by
    simp [hB b (hK.full b hbK fun u hu => (mem_filter.1 hu).2)])
  let y : (V → ℝ) →₀ ℝ := ∑ u ∈ b, Finsupp.single (Pi.single u 1) (x u)
  have hys : y.support ⊆ corners b := fun z hz => by
    obtain ⟨u, hu, hz⟩ := mem_biUnion.1 (Finsupp.support_finsetSum hz)
    exact mem_image.2 ⟨u, hu, (mem_singleton.1 (Finsupp.support_single_subset hz)).symm⟩
  have hm : mass (Finsupp.single x 1) = 1 := by simp [mass]
  have := eq_of_point_eq hi hF hF' (x := Finsupp.single x 1) (y := y)
    (fun v => by
      rw [Finsupp.single_apply]
      split_ifs
      exacts [zero_le_one, le_rfl])
    (fun v => by
      rw [Finsupp.finsetSum_apply]
      refine sum_nonneg fun u _ => ?_
      rw [Finsupp.single_apply]
      split_ifs
      exacts [hx₀ u, le_rfl])
    (Finsupp.support_single_subset.trans (singleton_subset_iff.2 (hsF hx))) (hys.trans hbF')
    (by
      rw [hm, map_sum, ← hx₁, ← sum_subset (subset_univ b) fun u _ hu => hxb u hu]
      exact sum_congr rfl fun u _ => by simp [mass])
    (hm.symm ▸ one_pos)
    (by
      rw [map_sum]
      funext u
      simp only [point, Finsupp.linearCombination_single, id, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq, one_mul]
      split_ifs with hu
      exacts [rfl, hxb u hu])
  have hxy : x ∈ y.support := by
    rw [← this, Finsupp.mem_support_iff, Finsupp.single_eq_same]
    exact one_ne_zero
  obtain ⟨u, hu, hux⟩ := mem_image.1 (hys hxy)
  exact ⟨u, (mem_filter.1 hu).2, hux.symm⟩

/-- An inner point of a face that is not in `B` is not in `B`. -/
theorem IsInner.notMem_polyhedron (ht : IsInner e t) (hK : IsRelative n K B)
    (hC : IsSubdivision K C) (hB : ∀ c ∈ B, C c = simplex (corners c))
    (hi : Set.InjOn point (weights (total n K C))) (he : ∃ F ∈ (total n K C).support, e ⊆ F)
    (heB : ∀ c ∈ B, ¬e ⊆ corners c) : t ∉ polyhedron B := by
  intro h
  obtain ⟨c, hc, htc⟩ := Set.mem_iUnion₂.1 h
  obtain ⟨a, ha, -, rfl⟩ := ht
  obtain ⟨F, hF, heF⟩ := he
  obtain ⟨c', hc', hF⟩ := mem_biUnion.1 (Finsupp.support_finsetSum hF)
  have hc'K := (mem_filter.1 hc').1
  refine heB c hc fun x hx => ?_
  have h₀ : ∀ u ∉ c, x u = 0 := fun u hu => by
    have := (sum_eq_zero_iff_of_nonneg fun y hy => mul_nonneg (ha y hy).le
      ((hC.subset c' hc'K F hF (heF hy)).1 u)).1 ((Finset.sum_apply _ _ _).symm.trans
        (htc.2.2 u hu)) x hx
    exact (mul_eq_zero.1 this).resolve_left (ha x hx).ne'
  obtain ⟨u, hu, rfl⟩ := hC.exists_eq_single hK hB hi hc'K hF (heF hx) fun u hu =>
    h₀ u fun huc => hu (hK.isLowerSet' (singleton_subset_iff.2 huc) hc)
  refine mem_image.2 ⟨u, by_contra fun huc => ?_, rfl⟩
  have := h₀ u huc
  rw [Pi.single_eq_same] at this
  exact one_ne_zero this

/-- Starring an inner face keeps a function convex that is lowered a little at the new vertex. -/
theorem isStage_starAt (hK : IsRelative n K B) (h : IsStage n K B G C) (ht : IsInner e t)
    (he : 1 < e.card) (heT : ∃ F ∈ (total n K C).support, e ⊆ F)
    (heB : ∀ c ∈ B, ¬e ⊆ corners c) :
    IsStage n K B G (fun c => starAt e t (C c)) ∧
      IsStarring (polyhedron B) (total n K C) (total n K fun c => starAt e t (C c)) := by
  have htT : ∀ F ∈ (total n K C).support, t ∉ F := fun F hF => ht.notMem h.injOn he heT hF
  have htC : ∀ c ∈ K, ∀ F ∈ (C c).support, t ∉ F := fun c hc F hF hFt => by
    obtain ⟨F', hF', hFF'⟩ := h.isSubdivision.exists_subset hK hc hF
    exact htT F' hF' (hFF' hFt)
  have hte : t ∉ e := fun hte => by
    obtain ⟨F, hF, heF⟩ := heT
    exact htT F hF (heF hte)
  have hs : IsStarring (polyhedron B) (total n K C)
      (total n K fun c => starAt e t (C c)) :=
    ⟨e, t, ht, ht.notMem_polyhedron hK h.isSubdivision h.eq_simplex h.injOn heT heB, heT, htT,
      link_bd_total hK h.isSubdivision h.eq_simplex heB, total_starAt⟩
  refine ⟨⟨isSubdivision_starAt h.isSubdivision ht hte (card_pos.1 (zero_lt_one.trans he)) htC,
    fun c hc => ?_, hs.injOn_iff.2 h.injOn, ?_⟩, hs⟩
  · have hc' := h.eq_simplex c hc
    have htc : t ∉ corners c := htC c (hK.subset hc) _ (by simp [hc'])
    rw [hc', starAt_simplex htc, if_neg (heB c hc)]
  obtain ⟨H, hH⟩ := h.exists_isConvexFor
  obtain ⟨a, ha, -, hat⟩ := ht
  have hw : (weigh e a).support = e := (support_weigh e a).antisymm fun v hv =>
    Finsupp.mem_support_iff.2 (weigh_apply_of_mem a hv ▸ (ha v hv).ne')
  have hat' (φ : Dual ℝ (V → ℝ)) : φ t = ∑ x ∈ e, a x * φ x := by
    rw [← hat, map_sum]
    exact sum_congr rfl fun x _ => by rw [map_smul, smul_eq_mul]
  have hε : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ c ∈ K, ∀ s s' v v', IsWall (starAt e t (C c)) s s' v v' →
      IsConvexFor (IsBent G) id (Function.update H t
        (Finsupp.linearCombination ℝ H (weigh e a) - ε)) s s' v v' := by
    refine (eventually_all_finset K).2 fun c hc => eventually_isConvexFor (hH c hc) (htC c hc) hte
      hw (fun x hx => (ha x hx).trans_eq (weigh_apply_of_mem a hx).symm)
      ((point_weigh e a).trans hat) ?_ ?_ ?_
    · rintro W v v' ⟨g, hg, h₀, h₁, hv, hv'⟩
      exact ⟨g, hg, h₀, h₁, hv', hv⟩
    · rintro W x v' hx hW ⟨g, hg, h₀, h₁, hgx, hv'⟩
      refine ⟨g, hg, h₀, h₁, ?_, hv'⟩
      rw [hat', sum_eq_single_of_mem x hx fun z hz hzx => by
        rw [(h₀ z (hW (mem_erase.2 ⟨hzx, hz⟩))).1, mul_zero]]
      exact mul_ne_zero (ha x hx).ne' hgx
    · rintro W x v v' hx hW ⟨g, hg, h₀, ⟨y, hy, hgy⟩, hv⟩
      refine ⟨g, hg, fun z hz => ?_, ?_, hv⟩
      · rcases mem_insert.1 hz with rfl | hz
        · rw [hat', hat', sum_eq_zero fun y hy => by rw [(h₀ y (hW hy)).1, mul_zero]]
          exact ⟨rfl, sum_nonneg fun y hy => mul_nonneg (ha y hy).le (h₀ y (hW hy)).2⟩
        · exact h₀ z (mem_of_mem_erase hz)
      · rcases eq_or_ne y x with rfl | hyx
        · refine ⟨t, mem_insert_self _ _, ?_⟩
          rw [hat']
          exact sum_pos' (fun z hz => mul_nonneg (ha z hz).le (h₀ z (hW hz)).2)
            ⟨y, hx, mul_pos (ha y hx) hgy⟩
        · exact ⟨y, mem_insert_of_mem (mem_erase.2 ⟨hyx, hy⟩), hgy⟩
  obtain ⟨ε, hε⟩ := hε.exists
  exact ⟨_, hε⟩

/-- Every simplex of `T'` lies in one of `T`. -/
def Refines {E : Type*} [AddCommGroup E] [Module ℝ E] (T T' : Chain E) : Prop :=
  ∀ F' ∈ T'.support, ∃ F ∈ T.support, (F' : Set E) ⊆ convexHull ℝ F

theorem Refines.refl {E : Type*} [AddCommGroup E] [Module ℝ E] (T : Chain E) : Refines T T :=
  fun F hF => ⟨F, hF, subset_convexHull ℝ _⟩

theorem Refines.trans {E : Type*} [AddCommGroup E] [Module ℝ E] {T T' T'' : Chain E}
    (h : Refines T T') (h' : Refines T' T'') : Refines T T'' := fun F hF => by
  obtain ⟨F', hF', h₁⟩ := h' F hF
  obtain ⟨F'', hF'', h₂⟩ := h F' hF'
  exact ⟨F'', hF'', h₁.trans (convexHull_min h₂ (convex_convexHull ℝ _))⟩

theorem IsStarring.refines {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    {T T' : Chain E} {Z : Set E} (h : IsStarring Z T T') : Refines T T' := by
  obtain ⟨A, x, ⟨a, ha, ha₁, rfl⟩, -, -, hx, -, rfl⟩ := h
  intro F hF
  rcases mem_support_starAt hx hF with ⟨hF, -⟩ | ⟨u, hu, hAu, y, -, rfl⟩
  · exact ⟨F, hF, subset_convexHull ℝ _⟩
  · refine ⟨u, hu, ?_⟩
    rw [coe_insert, Set.insert_subset_iff]
    refine ⟨(convex_convexHull ℝ _).sum_mem (fun v hv => (ha v hv).le) ha₁ fun v hv =>
      subset_convexHull ℝ _ (hAu hv), ?_⟩
    exact (coe_subset.2 (erase_subset y u)).trans (subset_convexHull ℝ _)

/-- A functional that is not negative on a simplex is not negative on the simplices in it. -/
theorem nonneg_of_subset_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E] {F F' : Finset E}
    (h : (F' : Set E) ⊆ convexHull ℝ F) (φ : Dual ℝ E) (hφ : ∀ x ∈ F, 0 ≤ φ x) :
    ∀ x ∈ F', 0 ≤ φ x :=
  h.trans (convexHull_min hφ (convex_halfSpace_ge φ.isLinear 0))

open Classical in
/-- Starrings of edges cut a subdivision along the zeros of a functional `φ`, in a set `D`, if no
edge of `B` has to be cut. -/
theorem IsStage.exists_cut (hK : IsRelative n K B) (h : IsStage n K B G C) (φ : Dual ℝ (V → ℝ))
    (D : Set (V → ℝ)) (hB : ∀ v, {v} ∈ B → Pi.single v 1 ∈ D → φ (Pi.single v 1) ≤ 0) :
    ∃ C', IsStage n K B G C' ∧ Stellar (polyhedron B) (total n K C) (total n K C') ∧
      Refines (total n K C) (total n K C') ∧ ∀ F ∈ (total n K C').support, ∀ x ∈ F, ∀ y ∈ F,
        x ∈ D → y ∈ D → 0 < φ x → 0 ≤ φ y := by
  let bad (T : Chain (V → ℝ)) : Finset ((V → ℝ) × (V → ℝ)) :=
    (T.support.biUnion fun F => F ×ˢ F).filter fun q =>
      q.1 ∈ D ∧ q.2 ∈ D ∧ 0 < φ q.1 ∧ φ q.2 < 0
  induction hk : (bad (total n K C)).card using Nat.strong_induction_on generalizing C with
  | h k ih =>
    by_cases hb : ∃ F ∈ (total n K C).support, ∃ x ∈ F, ∃ y ∈ F, x ∈ D ∧ y ∈ D ∧ 0 < φ x ∧ φ y < 0
    swap
    · push Not at hb
      exact ⟨C, h, .refl _, .refl _, hb⟩
    obtain ⟨F, hF, x, hx, y, hy, hxD, hyD, hφx, hφy⟩ := hb
    have hxy : x ≠ y := by
      rintro rfl
      exact hφx.not_gt hφy
    have hd : 0 < φ x - φ y := by linarith
    -- the edge is cut at the zero `t` of `φ`
    let t : V → ℝ := (-φ y / (φ x - φ y)) • x + (φ x / (φ x - φ y)) • y
    have ht : IsInner {x, y} t := by
      refine ⟨fun z => if z = x then -φ y / (φ x - φ y) else φ x / (φ x - φ y), fun z _ => ?_, ?_,
        ?_⟩
      · dsimp only
        split_ifs
        exacts [div_pos (neg_pos.2 hφy) hd, div_pos hφx hd]
      · rw [sum_pair hxy, if_pos rfl, if_neg hxy.symm, ← add_div, neg_add_eq_sub, div_self hd.ne']
      · rw [sum_pair hxy]
        dsimp only
        rw [if_pos rfl, if_neg hxy.symm]
    have hφt : φ t = 0 := by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      ring
    have heB : ∀ c ∈ B, ¬{x, y} ⊆ corners c := fun c hc hs => by
      obtain ⟨v, hv, rfl⟩ := mem_image.1 (hs (mem_insert_self x {y}))
      exact hφx.not_ge (hB v (hK.isLowerSet' (singleton_subset_iff.2 hv) hc) hxD)
    have heF : {x, y} ⊆ F := insert_subset hx (singleton_subset_iff.2 hy)
    obtain ⟨h', hs⟩ := isStage_starAt hK h ht (by rw [card_pair hxy]; exact one_lt_two)
      ⟨F, hF, heF⟩ heB
    have htT : ∀ F ∈ (total n K C).support, t ∉ F := fun F' hF' =>
      ht.notMem h.injOn (by rw [card_pair hxy]; exact one_lt_two) ⟨F, hF, heF⟩ hF'
    have hbad : ∀ q ∈ bad (total n K fun c => starAt {x, y} t (C c)),
        q ∈ bad (total n K C) ∧ q ≠ (x, y) := by
      rintro ⟨a, b⟩ hq
      obtain ⟨hq, haD, hbD, ha, hb⟩ := mem_filter.1 hq
      obtain ⟨F', hF', hq⟩ := mem_biUnion.1 hq
      obtain ⟨haF, hbF⟩ := mem_product.1 hq
      rw [total_starAt] at hF'
      rcases mem_support_starAt htT hF' with ⟨hF', he⟩ | ⟨u, hu, -, z, hz, rfl⟩
      · refine ⟨mem_filter.2 ⟨mem_biUnion.2 ⟨F', hF', hq⟩, haD, hbD, ha, hb⟩, fun h => he ?_⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact insert_subset haF (singleton_subset_iff.2 hbF)
      · have hau := mem_of_mem_insert_of_ne haF fun h => ha.ne' (h ▸ hφt)
        have hbu := mem_of_mem_insert_of_ne hbF fun h => hb.ne (h ▸ hφt)
        refine ⟨mem_filter.2 ⟨mem_biUnion.2 ⟨u, hu, mem_product.2 ⟨mem_of_mem_erase hau,
          mem_of_mem_erase hbu⟩⟩, haD, hbD, ha, hb⟩, fun h => ?_⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        rcases mem_insert.1 hz with rfl | hz
        · exact notMem_erase _ _ hau
        · obtain rfl := mem_singleton.1 hz
          exact notMem_erase _ _ hbu
    have hlt : (bad (total n K fun c => starAt {x, y} t (C c))).card < k := by
      rw [← hk]
      refine card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun q hq => (hbad q hq).1, fun h => ?_⟩)
      exact (hbad (x, y) (h ▸ mem_filter.2 ⟨mem_biUnion.2 ⟨F, hF, mem_product.2 ⟨hx, hy⟩⟩, hxD, hyD,
        hφx, hφy⟩)).2 rfl
    obtain ⟨C', hC', hst, hr, hc⟩ := ih _ hlt h' rfl
    exact ⟨C', hC', (Relation.EqvGen.rel _ _ hs).trans _ _ _ hst, hs.refines.trans hr, hc⟩

/-- The function `max 0 (p + |h|)` is linear on the simplex `F`. -/
def IsLinearOn {E : Type*} [AddCommGroup E] [Module ℝ E] (g : Dual ℝ E × Dual ℝ E)
    (F : Finset E) : Prop :=
  (∀ x ∈ F, 0 ≤ (-(g.1 + g.2)) x ∧ 0 ≤ (-(g.1 - g.2)) x) ∨
    (∀ x ∈ F, 0 ≤ g.2 x ∧ 0 ≤ (g.1 + g.2) x) ∨ ∀ x ∈ F, 0 ≤ (-g.2) x ∧ 0 ≤ (g.1 - g.2) x

theorem IsLinearOn.of_subset_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E]
    {g : Dual ℝ E × Dual ℝ E} {F F' : Finset E} (h : IsLinearOn g F)
    (hF : (F' : Set E) ⊆ convexHull ℝ F) : IsLinearOn g F' := by
  have key (φ ψ : Dual ℝ E) (h : ∀ x ∈ F, 0 ≤ φ x ∧ 0 ≤ ψ x) : ∀ x ∈ F', 0 ≤ φ x ∧ 0 ≤ ψ x :=
    fun x hx => ⟨nonneg_of_subset_convexHull hF φ (fun x hx => (h x hx).1) x hx,
      nonneg_of_subset_convexHull hF ψ (fun x hx => (h x hx).2) x hx⟩
  exact h.imp (key _ _) (Or.imp (key _ _) (key _ _))

/-- After finitely many starrings `max 0 (p + |h|)` is linear on all simplices. -/
theorem IsStage.exists_isLinearOn (hK : IsRelative n K B) (h : IsStage n K B G C)
    (g : Dual ℝ (V → ℝ) × Dual ℝ (V → ℝ))
    (hg : ∀ v, {v} ∈ B → (g.1 + g.2) (Pi.single v 1) ≤ 0 ∧ (g.1 - g.2) (Pi.single v 1) ≤ 0) :
    ∃ C', IsStage n K B G C' ∧ Stellar (polyhedron B) (total n K C) (total n K C') ∧
      Refines (total n K C) (total n K C') ∧ ∀ F ∈ (total n K C').support, IsLinearOn g F := by
  have sign {φ : Dual ℝ (V → ℝ)} {F F' : Finset (V → ℝ)}
      (h : ∀ x ∈ F, ∀ y ∈ F, x ∈ Set.univ → y ∈ Set.univ → 0 < φ x → 0 ≤ φ y)
      (hF : (F' : Set (V → ℝ)) ⊆ convexHull ℝ F) :
      (∀ x ∈ F', 0 ≤ φ x) ∨ ∀ x ∈ F', 0 ≤ (-φ) x := by
    by_cases h' : ∃ x ∈ F, 0 < φ x
    · obtain ⟨x, hx, hφ⟩ := h'
      exact .inl (nonneg_of_subset_convexHull hF _ fun y hy => h x hx y hy trivial trivial hφ)
    · push Not at h'
      exact .inr (nonneg_of_subset_convexHull hF _ fun y hy => neg_nonneg.2 (h' y hy))
  obtain ⟨C₁, h₁, hs₁, hr₁, hc₁⟩ := h.exists_cut hK (g.1 + g.2) Set.univ fun v hv _ => (hg v hv).1
  obtain ⟨C₂, h₂, hs₂, hr₂, hc₂⟩ := h₁.exists_cut hK (g.1 - g.2) Set.univ fun v hv _ => (hg v hv).2
  obtain ⟨C₃, h₃, hs₃, hr₃, hc₃⟩ := h₂.exists_cut hK g.2
    {x | 0 ≤ (g.1 + g.2) x ∧ 0 ≤ (g.1 - g.2) x} fun v hv hD => by
      have := hg v hv
      obtain ⟨hD₁, hD₂⟩ := hD
      simp only [LinearMap.add_apply, LinearMap.sub_apply] at this hD₁ hD₂
      linarith
  refine ⟨C₃, h₃, (hs₁.trans _ _ _ hs₂).trans _ _ _ hs₃, (hr₁.trans hr₂).trans hr₃, fun F hF => ?_⟩
  obtain ⟨F₂, hF₂, hFF₂⟩ := hr₃ F hF
  obtain ⟨F₁, hF₁, hFF₁⟩ := (hr₂.trans hr₃) F hF
  rcases sign (hc₁ F₁ hF₁) hFF₁ with h₁ | h₁ <;> rcases sign (hc₂ F₂ hF₂) hFF₂ with h₂ | h₂
  · by_cases h' : ∃ x ∈ F, 0 < g.2 x
    · obtain ⟨x, hx, hg⟩ := h'
      exact .inr (.inl fun y hy => ⟨hc₃ F hF x hx y hy ⟨h₁ x hx, h₂ x hx⟩ ⟨h₁ y hy, h₂ y hy⟩ hg,
        h₁ y hy⟩)
    · push Not at h'
      exact .inr (.inr fun y hy => ⟨neg_nonneg.2 (h' y hy), h₂ y hy⟩)
  · refine .inr (.inl fun x hx => ⟨?_, h₁ x hx⟩)
    have := h₁ x hx
    have := h₂ x hx
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply] at *
    linarith
  · refine .inr (.inr fun x hx => ⟨?_, h₂ x hx⟩)
    have := h₁ x hx
    have := h₂ x hx
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply] at *
    linarith
  · exact .inl fun x hx => ⟨h₁ x hx, h₂ x hx⟩

/-- The same for finitely many functions at once. -/
theorem IsStage.exists_forall_isLinearOn (hK : IsRelative n K B) (h : IsStage n K B G C)
    {G' : Set (Dual ℝ (V → ℝ) × Dual ℝ (V → ℝ))} (hG' : G'.Finite)
    (hg : ∀ g ∈ G', ∀ v, {v} ∈ B →
      (g.1 + g.2) (Pi.single v 1) ≤ 0 ∧ (g.1 - g.2) (Pi.single v 1) ≤ 0) :
    ∃ C', IsStage n K B G C' ∧ Stellar (polyhedron B) (total n K C) (total n K C') ∧
      ∀ g ∈ G', ∀ F ∈ (total n K C').support, IsLinearOn g F := by
  induction G', hG' using Set.Finite.induction_on with
  | empty => exact ⟨C, h, .refl _, fun g hg => hg.elim⟩
  | insert _ _ ih =>
    obtain ⟨C₁, h₁, hs₁, hl₁⟩ := ih fun g hg' => hg g (.inr hg')
    obtain ⟨C₂, h₂, hs₂, hr₂, hl₂⟩ := h₁.exists_isLinearOn hK _ (hg _ (.inl rfl))
    refine ⟨C₂, h₂, hs₁.trans _ _ _ hs₂, ?_⟩
    rintro g (rfl | hg) F hF
    · exact hl₂ F hF
    · obtain ⟨F', hF', hFF'⟩ := hr₂ F hF
      exact (hl₁ g hg F' hF').of_subset_convexHull hFF'

/-- The function `max 0 (p + |h|)` of the pair `(p, h)`. -/
def bend {E : Type*} [AddCommGroup E] [Module ℝ E] (g : Dual ℝ E × Dual ℝ E) (x : E) : ℝ :=
  max 0 (g.1 x + |g.2 x|)

/-- At a wall of a simplex where it is linear this function is convex, and it bends the wall if the
pair does. -/
theorem IsWall.linearCombination_bend {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    {L : Chain E} {s s' : Finset E} {v v' : E} (hw : IsWall L s s' v v') {g : Dual ℝ E × Dual ℝ E}
    (hg : IsLinearOn g s) {c : E →₀ ℝ} (hc : c.support ⊆ s ∪ s') (hcv : 0 < c v) (hcv' : 0 < c v')
    (hc₀ : Finsupp.linearCombination ℝ id c = 0) :
    0 ≤ Finsupp.linearCombination ℝ (bend g) c ∧
      ((∀ x ∈ s.erase v, g.2 x = 0 ∧ 0 ≤ g.1 x) → (∃ x ∈ s.erase v, 0 < g.1 x) → g.2 v ≠ 0 →
        0 < Finsupp.linearCombination ℝ (bend g) c) := by
  have hrel (φ : Dual ℝ E) : c v' * φ v' + ∑ z ∈ s, c z * φ z = 0 := by
    have := congrArg φ hc₀
    rw [hw.linearCombination_eq hc, map_zero, map_add, map_sum, map_smul, smul_eq_mul] at this
    rw [← this]
    exact congrArg _ (sum_congr rfl fun z _ => (φ.map_smul _ _).symm)
  have key (φ : Dual ℝ E) (hφ : ∀ z ∈ s, bend g z = φ z) :
      Finsupp.linearCombination ℝ (bend g) c = c v' * (bend g v' - φ v') := by
    rw [hw.linearCombination_eq hc, smul_eq_mul,
      sum_congr rfl fun z hz => by rw [hφ z hz, smul_eq_mul]]
    linarith [hrel φ]
  have hle (z : E) : g.1 z + |g.2 z| ≤ bend g z := le_max_right _ _
  have hrel' (h : ∀ x ∈ s.erase v, g.2 x = 0 ∧ 0 ≤ g.1 x) : c v' * g.2 v' + c v * g.2 v = 0 := by
    rw [← hrel g.2, sum_eq_single_of_mem v hw.left fun z hz hzv => by
      rw [(h z (mem_erase.2 ⟨hzv, hz⟩)).1, mul_zero]]
  rcases hg with hg | hg | hg
  · rw [key 0 fun z hz => max_eq_left ?_, LinearMap.zero_apply, sub_zero]
    · refine ⟨mul_nonneg hcv'.le (le_max_left _ _), fun h ⟨x, hx, hgx⟩ _ => ?_⟩
      have := (hg x (mem_of_mem_erase hx)).1
      simp only [LinearMap.neg_apply, LinearMap.add_apply, (h x hx).1] at this
      linarith
    · obtain ⟨h₁, h₂⟩ := hg z hz
      simp only [LinearMap.neg_apply, LinearMap.add_apply, LinearMap.sub_apply] at h₁ h₂
      rcases abs_cases (g.2 z) with h | h <;> linarith
  · rw [key (g.1 + g.2) fun z hz => ?_, LinearMap.add_apply]
    · refine ⟨mul_nonneg hcv'.le ?_, fun h _ hv => mul_pos hcv' ?_⟩
      · linarith [hle v', le_abs_self (g.2 v')]
      · have hv₀ := (hg v hw.left).1.lt_of_ne hv.symm
        have : g.2 v' < 0 := by
          by_contra! h'
          linarith [hrel' h, mul_nonneg hcv'.le h', mul_pos hcv hv₀]
        linarith [hle v', neg_le_abs (g.2 v')]
    · obtain ⟨h₁, h₂⟩ := hg z hz
      rw [bend, abs_of_nonneg h₁]
      exact max_eq_right h₂
  · rw [key (g.1 - g.2) fun z hz => ?_, LinearMap.sub_apply]
    · refine ⟨mul_nonneg hcv'.le ?_, fun h _ hv => mul_pos hcv' ?_⟩
      · linarith [hle v', neg_le_abs (g.2 v')]
      · have hv₀ := (neg_nonneg.1 (hg v hw.left).1).lt_of_ne hv
        have : 0 < g.2 v' := by
          by_contra! h'
          linarith [hrel' h, mul_nonneg hcv'.le (neg_nonneg.2 h'), mul_pos hcv (neg_pos.2 hv₀)]
        linarith [hle v', le_abs_self (g.2 v')]
    · obtain ⟨h₁, h₂⟩ := hg z hz
      rw [bend, abs_of_nonpos (neg_nonneg.1 h₁), ← sub_eq_add_neg]
      exact max_eq_right h₂

/-- On simplices where they are linear, the functions of `G` make a subdivision convex. -/
theorem IsStage.isConvexOn (hK : IsRelative n K B) (h : IsStage n K B G C) (hG : G.Finite)
    (hl : ∀ g ∈ G, ∀ F ∈ (total n K C).support, IsLinearOn g F) : IsConvexOn K B C := by
  intro c hc _
  have hlc : ∀ g ∈ hG.toFinset, ∀ s ∈ (C c).support, IsLinearOn g s := fun g hg s hs => by
    obtain ⟨F, hF, hsF⟩ := h.isSubdivision.exists_subset hK hc hs
    exact (hl g (hG.mem_toFinset.1 hg) F hF).of_subset_convexHull
      ((coe_subset.2 hsF).trans (subset_convexHull ℝ _))
  obtain ⟨H, hH⟩ := h.exists_isConvexFor
  obtain ⟨H', hH'⟩ := exists_isConvexFor_false hG.toFinset bend (hH c hc)
    fun s s' v v' hw a ha hav hav' ha₀ =>
      ⟨fun g hg => (hw.linearCombination_bend (hlc g hg s hw.mem_left) ha hav hav' ha₀).1,
        fun ⟨g, hg, h₀, h₁, hv, _⟩ => ⟨g, hG.mem_toFinset.2 hg, (hw.linearCombination_bend
          (hlc g (hG.mem_toFinset.2 hg) s hw.mem_left) ha hav hav' ha₀).2 h₀ h₁ hv⟩⟩
  obtain ⟨H'', m, hm, hm'⟩ : IsRegular id (C c) := .of_isConvexAt (H := H')
    (fun s hs => h.isSubdivision.linearIndependent hc hs) fun s s' v v' hw => by
      obtain ⟨a, ha, hav, hav', ha₀, h⟩ := hH' s s' v v' hw
      exact ⟨a, ha, hav, hav', ha₀, h.imp_right False.elim⟩
  refine ⟨fun s => (m s).toAffineMap, fun F hF F' hF' q hq q' hq' he hne => ⟨fun x hx => ?_, ?_⟩⟩
  · exact (hm F hF x (mem_of_mem_erase hx)).trans (hm F' hF' x (mem_of_mem_erase (he ▸ hx))).symm
  · exact (hm' F hF F' hF' q hq q' hq' he hne).trans_eq (hm F' hF' q' hq').symm

/-- The vertices of a simplex into which `c` is divided span the plane of `c`. -/
theorem IsSubdivision.exists_point_eq (hC : IsSubdivision K C) {c : Finset V} (hc : c ∈ K)
    {s : Finset (V → ℝ)} (hs : s ∈ (C c).support) {x : V → ℝ} (hx : x ∈ closedFace c) :
    ∃ d : (V → ℝ) →₀ ℝ, d.support ⊆ s ∧ mass d = 1 ∧ point d = x := by
  let r : (V → ℝ) →ₗ[ℝ] c → ℝ := LinearMap.funLeft ℝ ℝ (↑)
  have hr {y z : V → ℝ} (hy : ∀ u ∉ c, y u = 0) (hz : ∀ u ∉ c, z u = 0) (h : r y = r z) :
      y = z := by
    funext u
    by_cases hu : u ∈ c
    · exact congrFun h ⟨u, hu⟩
    · rw [hy u hu, hz u hu]
  have h₀ {d : (V → ℝ) →₀ ℝ} (hd : d.support ⊆ s) : ∀ u ∉ c, point d u = 0 := fun u hu => by
    rw [point_eq_sum hd, Finset.sum_apply]
    exact sum_eq_zero fun y hy => by
      rw [Pi.smul_apply, (hC.subset c hc s hs hy).2.2 u hu, smul_zero]
  have hi : LinearIndependent ℝ fun y : s => r y := by
    refine linearIndependent_iff_weights.2 fun a ha => (linearIndependent_iff_weights
      (r := fun x : V → ℝ => x)).1 (hC.linearIndependent hc hs) a ?_
    rw [← point_weigh]
    refine hr (h₀ (support_weigh s a)) (fun _ _ => rfl) ?_
    rw [point_weigh, map_sum, map_zero, ← ha]
    exact sum_congr rfl fun y _ => map_smul _ _ _
  have hspan : Submodule.span ℝ (r '' s) = ⊤ := by
    rw [Set.image_eq_range]
    exact hi.span_eq_top_of_card_eq_finrank' (by
      rw [Fintype.card_coe, finrank_fintype_fun_eq_card, Fintype.card_coe, hC.card_eq c hc s hs])
  obtain ⟨d, hds, hd⟩ := (Finsupp.mem_span_image_iff_linearCombination ℝ).1
    (hspan ▸ Submodule.mem_top : r x ∈ Submodule.span ℝ (r '' s))
  have hds' : d.support ⊆ s := hds
  have hdx : point d = x := hr (h₀ hds') hx.2.2 (by
    rw [← hd, point_eq_sum hds', map_sum, Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset _ hds' _ (by simp)]
    exact sum_congr rfl fun y _ => map_smul _ _ _)
  refine ⟨d, hds', ?_, hdx⟩
  rw [← hx.2.1, ← hdx, point_eq_sum hds', mass_eq_sum hds']
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [sum_comm]
  exact sum_congr rfl fun y hy => by rw [← mul_sum, (hC.subset c hc s hs hy).2.1, mul_one]

/-- The vertices on both sides of a wall have a relation that is positive on both sides. -/
theorem IsWall.exists_relation (hK : IsRelative n K B) (hC : IsSubdivision K C)
    (hi : Set.InjOn point (weights (total n K C))) {c : Finset V} (hc : c ∈ K)
    {s s' : Finset (V → ℝ)} {v v' : V → ℝ} (hw : IsWall (C c) s s' v v') :
    ∃ a : (V → ℝ) →₀ ℝ, a.support ⊆ s ∪ s' ∧ 0 < a v ∧ 0 < a v' ∧ point a = 0 := by
  obtain ⟨d, hds, hd₁, hd⟩ := hC.exists_point_eq hc hw.mem_left
    (hC.subset c hc s' hw.mem_right hw.right)
  have hdv' : d v' = 0 := Finsupp.notMem_support_iff.1 fun h => hw.notMem (hds h)
  have hdv : d v < 0 := by
    by_contra! hdv
    obtain ⟨F, hF, hsF⟩ := hC.exists_subset hK hc hw.mem_left
    obtain ⟨F', hF', hsF'⟩ := hC.exists_subset hK hc hw.mem_right
    -- the point `v'` and a large multiple of the vertices of the wall
    let w : (V → ℝ) →₀ ℝ := weigh (s.erase v) fun _ => ∑ z ∈ s, |d z|
    have hws : w.support ⊆ s.erase v := support_weigh _ _
    have hw₀ : ∀ z, 0 ≤ w z := fun z => by
      by_cases hz : z ∈ s.erase v
      · exact weigh_apply_of_mem (fun _ => ∑ z ∈ s, |d z|) hz ▸ sum_nonneg fun _ _ => abs_nonneg _
      · exact (weigh_apply_of_notMem _ hz).ge
    have h₁ : ∀ z, 0 ≤ (w + d) z := fun z => by
      rw [Finsupp.add_apply]
      by_cases hz : z ∈ s.erase v
      · have h₂ : w z = ∑ z ∈ s, |d z| := weigh_apply_of_mem _ hz
        have h₃ := single_le_sum (f := fun z => |d z|) (fun _ _ => abs_nonneg _)
          (mem_of_mem_erase hz)
        linarith [neg_abs_le (d z)]
      · refine add_nonneg (hw₀ z) ?_
        rcases eq_or_ne z v with rfl | hzv
        · exact hdv
        · exact (Finsupp.notMem_support_iff.1 fun h => hz (mem_erase.2 ⟨hzv, hds h⟩)).ge
    have h₂ : ∀ z, 0 ≤ (w + Finsupp.single v' (1 : ℝ)) z := fun z => by
      refine add_nonneg (hw₀ z) ?_
      rw [Finsupp.single_apply]
      split_ifs
      exacts [zero_le_one, le_rfl]
    have hm : mass (Finsupp.single v' 1) = 1 := by simp [mass]
    have hmw : 0 ≤ mass w := by
      rw [mass_eq_sum hws]
      exact sum_nonneg fun z _ => hw₀ z
    have := eq_of_point_eq hi hF hF' h₁ h₂
      (Finsupp.support_add.trans (union_subset (hws.trans ((erase_subset v s).trans hsF))
        (hds.trans hsF)))
      (Finsupp.support_add.trans (union_subset (hws.trans (hw.erase_eq ▸
        (erase_subset v' s').trans hsF')) (Finsupp.support_single_subset.trans
          (singleton_subset_iff.2 (hsF' hw.right)))))
      (by rw [map_add, map_add, hd₁, hm]) (by rw [map_add, hd₁]; linarith)
      (by rw [map_add, map_add, hd]; simp [point])
    have := DFunLike.congr_fun (add_left_cancel this) v'
    rw [hdv', Finsupp.single_eq_same] at this
    exact zero_ne_one this
  refine ⟨Finsupp.single v' 1 - d, Finsupp.support_sub.trans (union_subset
    (Finsupp.support_single_subset.trans (singleton_subset_iff.2 (mem_union_right _ hw.right)))
    (hds.trans subset_union_left)), ?_, ?_, ?_⟩
  · rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne hw.ne, zero_sub]
    exact neg_pos.2 hdv
  · rw [Finsupp.sub_apply, Finsupp.single_eq_same, hdv', sub_zero]
    exact one_pos
  · rw [map_sub, hd]
    simp [point]

/-- Every wall inside a simplex is bent by a function that vanishes on `B`. -/
theorem IsWall.exists_isBent (hK : IsRelative n K B) (hC : IsSubdivision K C)
    (hB : ∀ c ∈ B, C c = simplex (corners c)) (hi : Set.InjOn point (weights (total n K C)))
    {c : Finset V} (hc : c ∈ K) {s s' : Finset (V → ℝ)} {v v' : V → ℝ}
    (hw : IsWall (C c) s s' v v') : ∃ g : Dual ℝ (V → ℝ) × Dual ℝ (V → ℝ),
      (∀ u, {u} ∈ B → (g.1 + g.2) (Pi.single u 1) ≤ 0 ∧ (g.1 - g.2) (Pi.single u 1) ≤ 0) ∧
        IsBent {g} (s.erase v) v v' := by
  classical
  have hcB : c ∉ B := fun h => by
    have hs : ∀ s ∈ (C c).support, s = corners c := fun s hs => by
      rw [hB c h] at hs
      exact mem_singleton.1 (Finsupp.support_single_subset hs)
    exact hw.notMem (hs s hw.mem_left ▸ hs s' hw.mem_right ▸ hw.right)
  obtain ⟨v₀, hv₀, hv₀B⟩ : ∃ u ∈ c, {u} ∉ B := by
    by_contra! h
    exact hcB (hK.full c hc h)
  obtain ⟨a, ha, hav, hav', ha₀⟩ := hw.exists_relation hK hC hi hc
  obtain ⟨h, hh⟩ := exists_dual_eq (r := fun x : V → ℝ => x)
    (hC.linearIndependent hc hw.mem_left) fun x => if x = v then 1 else 0
  have hhv : h v = 1 := (hh v hw.left).trans (if_pos rfl)
  have hhW : ∀ x ∈ s.erase v, h x = 0 := fun x hx =>
    (hh x (mem_of_mem_erase hx)).trans (if_neg (ne_of_mem_erase hx))
  have hrel (φ : Dual ℝ (V → ℝ)) (hφ : ∀ x ∈ s.erase v, φ x = 0) :
      a v' * φ v' + a v * φ v = 0 := by
    have := congrArg φ ha₀
    rw [point, hw.linearCombination_eq ha, map_zero, map_add, map_sum, map_smul,
      sum_eq_single_of_mem v hw.left fun z hz hzv => by
        rw [map_smul, id, hφ z (mem_erase.2 ⟨hzv, hz⟩), smul_zero], map_smul] at this
    exact this
  have hhv' : h v' ≠ 0 := fun h' => by
    have := hrel h hhW
    rw [h', hhv, mul_zero, zero_add, mul_one] at this
    exact hav.ne' this
  -- sums of coordinates outside `B`, and of those in `B` outside the wall
  let σ : Dual ℝ (V → ℝ) := ∑ u with {u} ∉ B, LinearMap.proj u
  let υ : Dual ℝ (V → ℝ) := ∑ u with {u} ∈ B ∧ Pi.single u 1 ∉ s.erase v, LinearMap.proj u
  let N : ℝ := ∑ u, |h (Pi.single u 1)|
  have hσ (x : V → ℝ) : σ x = ∑ u with {u} ∉ B, x u := LinearMap.sum_apply _ _ _
  have hυ (x : V → ℝ) : υ x = ∑ u with {u} ∈ B ∧ Pi.single u 1 ∉ s.erase v, x u :=
    LinearMap.sum_apply _ _ _
  have hσB (u : V) (hu : {u} ∈ B) : σ (Pi.single u 1) = 0 := by
    rw [hσ]
    refine sum_eq_zero fun u' hu' => Pi.single_eq_of_ne ?_ _
    rintro rfl
    exact (mem_filter.1 hu').2 hu
  have hσ₀ (x : V → ℝ) (hx : x ∈ s.erase v) : ∀ u, 0 ≤ x u :=
    (hC.subset c hc s hw.mem_left (mem_of_mem_erase hx)).1
  obtain ⟨A, hA⟩ : ∃ A : ℝ, ∀ x ∈ s.erase v, 0 < σ x → N * υ x < A * σ x :=
    ((eventually_all_finset _).2 fun x _ => eventually_all.2 fun hx =>
      (tendsto_id.atTop_mul_const hx).eventually_gt_atTop (N * υ x)).exists
  obtain ⟨p, hp, hpB⟩ : ∃ p : Dual ℝ (V → ℝ), (∀ x ∈ s.erase v, 0 < σ x → 0 < p x) ∧
      ∀ u, {u} ∈ B → p (Pi.single u 1) = if Pi.single u 1 ∈ s.erase v then 0 else -N := by
    refine ⟨A • σ - N • υ, fun x hx h₀ => sub_pos.2 (hA x hx h₀), fun u hu => ?_⟩
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, hσB u hu, smul_zero,
      zero_sub, hυ]
    split_ifs with h
    · rw [sum_eq_zero, smul_zero, neg_zero]
      refine fun u' hu' => Pi.single_eq_of_ne ?_ _
      rintro rfl
      exact (mem_filter.1 hu').2.2 h
    · rw [sum_eq_single_of_mem u (mem_filter.2 ⟨mem_univ u, hu, h⟩) fun u' _ hu' =>
        Pi.single_eq_of_ne hu' _, Pi.single_eq_same, smul_eq_mul, mul_one]
  refine ⟨(p, h), fun u hu => ?_, _, rfl, fun x hx => ⟨hhW x hx, ?_⟩, ?_, hhv ▸ one_ne_zero, hhv'⟩
  · have hN : |h (Pi.single u 1)| ≤ N :=
      single_le_sum (f := fun u => |h (Pi.single u 1)|) (fun _ _ => abs_nonneg _) (mem_univ u)
    change p _ + h _ ≤ 0 ∧ p _ - h _ ≤ 0
    rw [hpB u hu]
    split_ifs with h'
    · rw [hhW _ h']
      norm_num
    · have := le_abs_self (h (Pi.single u 1))
      have := neg_abs_le (h (Pi.single u 1))
      constructor <;> linarith
  · rcases (sum_nonneg fun u _ => hσ₀ x hx u : 0 ≤ ∑ u with {u} ∉ B, x u).eq_or_lt with h₀ | h₀
    · obtain ⟨u, hu, rfl⟩ := hC.exists_eq_single hK hB hi hc hw.mem_left (mem_of_mem_erase hx)
        fun u hu => (sum_eq_zero_iff_of_nonneg fun u _ => hσ₀ x hx u).1 h₀.symm u
          (mem_filter.2 ⟨mem_univ u, hu⟩)
      exact ((hpB u hu).trans (if_pos hx)).ge
    · exact (hp x hx (hσ x ▸ h₀)).le
  · by_contra! hp₀
    have h₀ : ∀ x ∈ s.erase v, x v₀ = 0 := fun x hx => by
      by_contra hx₀
      refine (hp₀ x hx).not_gt (hp x hx ?_)
      rw [hσ]
      exact sum_pos' (fun u _ => hσ₀ x hx u) ⟨v₀, mem_filter.2 ⟨mem_univ _, hv₀B⟩,
        (hσ₀ x hx v₀).lt_of_ne' hx₀⟩
    have h₁ := hrel (LinearMap.proj v₀) h₀
    have h₂ := (hC.subset c hc s hw.mem_left hw.left).1 v₀
    have h₃ := (hC.subset c hc s' hw.mem_right hw.right).1 v₀
    obtain ⟨x, hx, hxv₀⟩ := hC.exists_pos hc hw.mem_left hv₀
    rcases eq_or_ne x v with rfl | hxv
    · have h₄ := mul_pos hav hxv₀
      have h₅ := mul_nonneg hav'.le h₃
      simp only [LinearMap.proj_apply] at h₁
      linarith
    · exact hxv₀.ne' (h₀ x (mem_erase.2 ⟨hxv, hx⟩))

/-- Finitely many functions that vanish on `B` bend all walls of a subdivision. -/
theorem exists_isStage (hK : IsRelative n K B) (hC : IsSubdivision K C)
    (hB : ∀ c ∈ B, C c = simplex (corners c)) (hi : Set.InjOn point (weights (total n K C))) :
    ∃ G : Set (Dual ℝ (V → ℝ) × Dual ℝ (V → ℝ)), G.Finite ∧ (∀ g ∈ G, ∀ u, {u} ∈ B →
      (g.1 + g.2) (Pi.single u 1) ≤ 0 ∧ (g.1 - g.2) (Pi.single u 1) ≤ 0) ∧ IsStage n K B G C := by
  have (c : Finset V) (hc : c ∈ K) (s s' : Finset (V → ℝ)) (v v' : V → ℝ)
      (hw : IsWall (C c) s s' v v') := hw.exists_isBent hK hC hB hi hc
  choose! g hg hgb using this
  refine ⟨⋃ c ∈ K, ⋃ s ∈ (C c).support, ⋃ s' ∈ (C c).support, ⋃ v ∈ s, ⋃ v' ∈ s',
    {g' | g' = g c s s' v v' ∧ IsWall (C c) s s' v v'}, ?_, fun g' hg' => ?_, hC, hB, hi, 0,
    fun c hc s s' v v' hw => ?_⟩
  · exact K.finite_toSet.biUnion fun c _ => (C c).support.finite_toSet.biUnion fun s _ =>
      (C c).support.finite_toSet.biUnion fun s' _ => s.finite_toSet.biUnion fun v _ =>
        s'.finite_toSet.biUnion fun v' _ => (Set.finite_singleton _).subset fun _ h => h.1
  · simp only [Set.mem_iUnion] at hg'
    obtain ⟨c, hc, s, -, s', -, v, -, v', -, rfl, hw⟩ := hg'
    exact hg c hc s s' v v' hw
  · obtain ⟨a, ha, hav, hav', ha₀⟩ := hw.exists_relation hK hC hi hc
    obtain ⟨_, rfl, h⟩ := hgb c hc s s' v v' hw
    refine ⟨a, ha, hav, hav', ha₀, .inr ⟨g c s s' v v', ?_, h⟩⟩
    simp only [Set.mem_iUnion]
    exact ⟨c, hc, s, hw.mem_left, s', hw.mem_right, v, hw.left, v', hw.right, rfl, hw⟩

/-- **Starrings of inner edges make the pieces of a subdivision convex.** -/
theorem exists_isConvexOn (hK : IsRelative n K B) (hC : IsSubdivision K C)
    (hB : ∀ c ∈ B, C c = simplex (corners c)) (hi : Set.InjOn point (weights (total n K C))) :
    ∃ C', IsSubdivision K C' ∧ (∀ c ∈ B, C' c = simplex (corners c)) ∧ IsConvexOn K B C' ∧
      Stellar (polyhedron B) (total n K C) (total n K C') := by
  obtain ⟨G, hG, hG', h⟩ := exists_isStage hK hC hB hi
  obtain ⟨C', h', hs, hl⟩ := h.exists_forall_isLinearOn hK hG hG'
  exact ⟨C', h'.isSubdivision, h'.eq_simplex, h'.isConvexOn hK hG hl, hs⟩

/-- **A linear subdivision that does not change the boundary is joined to the complex by starrings
of inner simplices and their inverses.** -/
theorem stellar_subdivision (hK : IsRelative n K B) (hC : IsSubdivision K C)
    (hB : ∀ c ∈ B, C c = simplex (corners c)) (hi : Set.InjOn point (weights (total n K C))) :
    Stellar (polyhedron B) (total n K C) (total n K fun c => simplex (corners c)) := by
  obtain ⟨C', hC', hB', hc, hs⟩ := exists_isConvexOn hK hC hB hi
  exact hs.trans _ _ _ (stellar_of_isConvexOn hK hC' hB' (hs.injOn_iff.2 hi) hc)

end

end DefectTQFT.Linear
