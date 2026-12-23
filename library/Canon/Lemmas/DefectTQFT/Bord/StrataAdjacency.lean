/-
Near a vertex modelled on defect data all strata reach the stratum of the vertex.
-/
import Canon.Lemmas.FurtherTheory.PointDefects.Invariance
import Canon.Lemmas.Topology.AdjacentPieces

/-!
# Adjacency of strata

Where a labelled complex is modelled on defect data, every stratum near a point reaches all points
of the stratum of that point: the complex is there the product of the stratum and a cone.

## Main definitions and results

* `DefectTQFT.StratifiedComplex.indexAt`: the index of the stratum of a point.
* `DefectTQFT.StratifiedComplex.isAdjacentAt_of_isModelledAt`: the adjacency in the open star of a
  modelled vertex.
-/

open Set Topology

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P : StratifiedComplex L c} {v : ℕ}

variable (P) in
/-- The index of the stratum of a point. -/
def indexAt (x : P.Space) : Option (Fin (n + 1)) := (P.labelAt x).map Sigma.fst

/-- The point at a vertex lies in this vertex alone. -/
theorem support_eq_singleton {x : P.Space} (hx : x.1 = Pi.single v 1) : P.support x.1 = {v} := by
  ext w
  rw [← ne_zero_iff_mem_support, hx, Finset.mem_singleton]
  by_cases h : w = v <;> simp [h]

/-- The segment between two points of a simplex. -/
theorem exists_segment {s : Finset ℕ} (hs : s ∈ P.faces) {a b : P.Space}
    (ha : P.support a.1 ⊆ s) (hb : P.support b.1 ⊆ s) :
    ∃ γ : C(unitInterval, P.Space), ∀ t, (γ t).1 = (1 - (t : ℝ)) • a.1 + (t : ℝ) • b.1 := by
  have h : ∀ t : unitInterval, (1 - (t : ℝ)) • a.1 + (t : ℝ) • b.1 ∈ P.points := fun t => by
    have h0 := t.2.1
    have h1 := t.2.2
    refine mem_points_of_mem_faces hs (fun v => ?_) (fun v hv => ?_) ?_
    · exact add_nonneg (mul_nonneg (by linarith) (a.2.1 v)) (mul_nonneg h0 (b.2.1 v))
    · simp [eq_zero_of_support_subset a ha hv, eq_zero_of_support_subset b hb hv]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        sum_eq_one P a (subset_vertexFinset hs) ha, sum_eq_one P b (subset_vertexFinset hs) hb]
      ring
  exact ⟨⟨fun t => ⟨_, h t⟩, by fun_prop⟩, fun _ => rfl⟩

/-- The points inside a segment have the coordinates of both ends. -/
theorem support_segment {a b y : P.Space} {t : ℝ} (h0 : 0 < t) (h1 : t < 1)
    (hy : y.1 = (1 - t) • a.1 + t • b.1) : P.support y.1 = P.support a.1 ∪ P.support b.1 := by
  ext v
  rw [Finset.mem_union, ← ne_zero_iff_mem_support, ← ne_zero_iff_mem_support,
    ← ne_zero_iff_mem_support, hy, ← not_and_or, not_iff_not]
  have ha := a.2.1 v
  have hb := b.2.1 v
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨fun h => ?_, fun h => by simp [h.1, h.2]⟩
  have h2 := mul_nonneg (sub_nonneg.2 h1.le) ha
  have h3 := mul_nonneg h0.le hb
  exact ⟨(mul_eq_zero.1 (by linarith : (1 - t) * a.1 v = 0)).resolve_left (by linarith),
    (mul_eq_zero.1 (by linarith : t * b.1 v = 0)).resolve_left h0.ne'⟩

/-- A point of the open star of a vertex is joined to the vertex within its stratum. -/
theorem exists_isPreconnected_vertex {x₀ : P.Space} (hx₀ : x₀.1 = Pi.single v 1) {b : P.Space}
    (hb : 0 < b.1 v) : ∃ K : Set P.Space, IsPreconnected K ∧ b ∈ K ∧ x₀ ∈ closure K ∧
      (∀ k ∈ K, P.labelAt k = P.labelAt b) ∧ ∀ k ∈ K, b.1 v ≤ k.1 v := by
  have hv : v ∈ P.support b.1 := (ne_zero_iff_mem_support b v).1 hb.ne'
  have hsup : P.support x₀.1 ⊆ P.support b.1 := by
    rwa [support_eq_singleton hx₀, Finset.singleton_subset_iff]
  obtain ⟨γ, hγ⟩ := exists_segment b.2.2.2.1 hsup (Finset.Subset.refl _)
  have hle : b.1 v ≤ 1 := IsConeAt.apex_weight_le_one b
  refine ⟨γ '' Ioc 0 1, isPreconnected_Ioc.image γ γ.continuous.continuousOn, ⟨1, by simp,
    Subtype.ext (by simp [hγ])⟩, ?_, ?_, ?_⟩
  · have h0 : γ 0 = x₀ := Subtype.ext (by simp [hγ])
    rw [← h0]
    refine image_closure_subset_closure_image γ.continuous (mem_image_of_mem γ ?_)
    rw [closure_Ioc (by simp)]
    simp
  · rintro _ ⟨t, ht, rfl⟩
    rw [labelAt, labelAt]
    rcases ht.2.eq_or_lt with rfl | h1
    · rw [show (γ 1).1 = b.1 by simp [hγ]]
    · rw [support_segment ht.1 h1 (hγ t), Finset.union_eq_right.2 hsup]
  · rintro _ ⟨t, ht, rfl⟩
    have h0 := t.2.1
    have h1 := t.2.2
    simp only [hγ, hx₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same]
    nlinarith

/-- All strata at a vertex reach its stratum if those in the link reach the stratum in the link. -/
theorem isAdjacentAt_vertex {x₀ : P.Space} (hx₀ : x₀.1 = Pi.single v 1)
    (h : ∀ b q : (P.link v).Space, (P.link v).indexAt q = P.indexAt x₀ →
      (P.link v).indexAt b ≠ P.indexAt x₀ → ∃ K, IsPreconnected K ∧ b ∈ K ∧ q ∈ closure K ∧
        ∀ k ∈ K, (P.link v).indexAt k = (P.link v).indexAt b) :
    IsAdjacentAt P.indexAt univ x₀ := by
  intro O hO
  rw [nhdsWithin_univ] at hO
  obtain ⟨δ, hδ, hδO⟩ := exists_forall_mem_of_mem_nhds x₀ hx₀ hO
  wlog hδ1 : δ ≤ 1 generalizing δ
  · exact this 1 one_pos (fun y hy => hδO y (by linarith)) le_rfl
  have hidx : ∀ {k b : P.Space}, P.labelAt k = P.labelAt b → P.indexAt k = P.indexAt b :=
    fun h => congrArg (Option.map Sigma.fst) h
  refine ⟨{y | 1 - δ < y.1 v}, ?_, fun b hb y hy hyx => ?_⟩
  · rw [nhdsWithin_univ]
    refine (isOpen_lt continuous_const ((continuous_apply v).comp continuous_subtype_val)).mem_nhds
      ?_
    simpa [hx₀] using hδ
  have hU : ∀ w : P.Space, 1 - δ < w.1 v → 0 < w.1 v := fun w hw => by linarith
  obtain ⟨Kb, hKb, hbK, hxb, hlb, hb'⟩ := exists_isPreconnected_vertex hx₀ (hU b hb)
  have hKbO : Kb ⊆ O := fun k hk => hδO k (hb.trans_le (hb' k hk))
  by_cases hbx : P.indexAt b = P.indexAt x₀
  · obtain ⟨Ky, hKy, hyK, hxy, hly, hy'⟩ := exists_isPreconnected_vertex hx₀ (hU y hy)
    have h1 : IsPreconnected (insert x₀ Kb) := hKb.subset_closure (subset_insert _ _)
      (insert_subset hxb subset_closure)
    have h2 : IsPreconnected (insert x₀ Ky) := hKy.subset_closure (subset_insert _ _)
      (insert_subset hxy subset_closure)
    have hx₀O : x₀ ∈ O := mem_of_mem_nhds hO
    refine ⟨insert x₀ Kb ∪ insert x₀ Ky, union_subset (insert_subset hx₀O hKbO)
      (insert_subset hx₀O fun k hk => hδO k (hy.trans_le (hy' k hk))),
      h1.union x₀ (mem_insert _ _) (mem_insert _ _) h2, .inl (mem_insert_of_mem _ hbK),
      subset_closure (.inr (mem_insert_of_mem _ hyK)), ?_⟩
    rintro k ((rfl | hk) | (rfl | hk))
    · exact hbx.symm
    · exact hidx (hlb k hk)
    · exact hbx.symm
    · exact (hidx (hly k hk)).trans (hyx.trans hbx.symm)
  by_cases hy0 : y.1 = Pi.single v 1
  · obtain rfl : y = x₀ := Subtype.ext (hy0.trans hx₀.symm)
    exact ⟨Kb, hKbO, hKb, hbK, hxb, fun k hk => hidx (hlb k hk)⟩
  have hb0 : b.1 ≠ Pi.single v 1 := fun h => hbx (congrArg _ (Subtype.ext (h.trans hx₀.symm)))
  obtain ⟨zb, rb, hrb0, hrb1, hrb, hzb⟩ := exists_eq_ray b (hU b hb) hb0
  obtain ⟨zy, ry, hry0, hry1, hry, hzy⟩ := exists_eq_ray y (hU y hy) hy0
  have hib : P.indexAt b = (P.link v).indexAt zb :=
    congrArg (Option.map Sigma.fst) (labelAt_ray zb hrb0 hrb1 b hzb)
  have hiy : P.indexAt y = (P.link v).indexAt zy :=
    congrArg (Option.map Sigma.fst) (labelAt_ray zy hry0 hry1 y hzy)
  obtain ⟨K, hK, hzK, hyK, hKi⟩ := h zb zy (hiy.symm.trans hyx) fun h => hbx (hib.trans h)
  let ρ : Ioo 0 δ × (P.link v).Space → P.Space := fun p =>
    ⟨ray v p.1 p.2.1, ray_mem_points p.2 p.1.2.1.le (p.1.2.2.le.trans hδ1)⟩
  have hρ : Continuous ρ := by
    refine Continuous.subtype_mk ?_ _
    unfold ray
    fun_prop
  have : PreconnectedSpace (Ioo 0 δ) := Subtype.preconnectedSpace isPreconnected_Ioo
  refine ⟨ρ '' univ ×ˢ K, ?_, (isPreconnected_univ.prod hK).image ρ hρ.continuousOn,
    ⟨(⟨rb, hrb0, by linarith [hb.out]⟩, zb), ⟨mem_univ _, hzK⟩, Subtype.ext hzb.symm⟩, ?_, ?_⟩
  · rintro _ ⟨p, -, rfl⟩
    refine hδO _ ?_
    show 1 - δ < ray v p.1 p.2.1 v
    rw [ray_self (apply_eq_zero_of_link p.2)]
    linarith [p.1.2.2]
  · refine image_closure_subset_closure_image hρ
      ⟨(⟨ry, hry0, by linarith [hy.out]⟩, zy), ?_, Subtype.ext hzy.symm⟩
    rw [closure_prod_eq, closure_univ]
    exact ⟨mem_univ _, hyK⟩
  · rintro _ ⟨p, ⟨-, hp⟩, rfl⟩
    rw [hib, ← hKi p.2 hp]
    exact congrArg (Option.map Sigma.fst)
      (labelAt_ray p.2 p.1.2.1 (p.1.2.2.trans_le hδ1) (ρ p) rfl)

section Join

variable {x : Σ i, L i} {o : ℤˣ} {S : StratifiedComplex L (x.1 + 1)} {u : Finset ℕ}

/-- The simplices of a join. -/
theorem mem_faces_joinSphere_iff : u ∈ (joinSphere c x o S).faces ↔ u.Nonempty ∧
    (evenPart u ⊂ Finset.range (x.1 + 1 - c + 1) ∧ c ≤ x.1 + 1) ∧
      (oddPart u = ∅ ∨ oddPart u ∈ S.faces) := by
  change (joinLabel c x S u).isSome ↔ _
  rw [joinLabel, Finset.nonempty_iff_ne_empty]
  split_ifs with h h'
  · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    rintro ⟨h1, ⟨h2, h3⟩, -⟩
    exact h.elim h1 fun h => h.elim (fun h => h h2) fun h => h.not_ge h3
  · simp only [not_or, not_not, not_lt] at h
    simp [h, h']
  · simp only [not_or, not_not, not_lt] at h
    simp [h, h', mem_faces]

/-- The labels of a join. -/
theorem label_joinSphere_of_mem (hu : u ∈ (joinSphere c x o S).faces) :
    (joinSphere c x o S).label u = if oddPart u = ∅ then some x else S.label (oddPart u) := by
  obtain ⟨h1, ⟨h2, h3⟩, -⟩ := mem_faces_joinSphere_iff.1 hu
  exact if_neg (by simp [h1.ne_empty, h2, h3])

/-- The points of a join in the stratum of the plain sphere are those of this sphere. -/
theorem indexAt_joinSphere_eq_iff {q : (joinSphere c x o S).Space} :
    (joinSphere c x o S).indexAt q = some x.1 ↔
      oddPart ((joinSphere c x o S).support q.1) = ∅ := by
  rw [indexAt, labelAt, label_joinSphere_of_mem q.2.2.2.1]
  split_ifs with h
  · simp [h]
  · refine iff_of_false (fun h' => ?_) h
    obtain ⟨y, hy, hyx⟩ := Option.map_eq_some_iff.1 h'
    have h1 := S.card_le hy
    have h2 := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 h)
    rw [hyx] at h1
    omega

/-- In the join of a plain sphere with another one every stratum reaches all points of the plain
sphere. -/
theorem exists_isPreconnected_joinSphere {b q : (joinSphere c x o S).Space}
    (hq : (joinSphere c x o S).indexAt q = some x.1)
    (hb : (joinSphere c x o S).indexAt b ≠ some x.1) :
    ∃ K, IsPreconnected K ∧ b ∈ K ∧ q ∈ closure K ∧
      ∀ k ∈ K, (joinSphere c x o S).labelAt k = (joinSphere c x o S).labelAt b := by
  rw [indexAt_joinSphere_eq_iff] at hq
  rw [Ne, indexAt_joinSphere_eq_iff] at hb
  -- the projection of `b` to the second sphere
  set s := ((joinSphere c x o S).support b.1).filter (· % 2 = 1) with hs
  have hbS : oddPart ((joinSphere c x o S).support b.1) ∈ S.faces :=
    (mem_faces_joinSphere_iff.1 b.2.2.2.1).2.2.resolve_left hb
  have hsne : s.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    exact fun h => hb (by rw [oddPart, ← hs, h, Finset.image_empty])
  have hsb : s ⊆ (joinSphere c x o S).support b.1 := Finset.filter_subset _ _
  have hsf : s ∈ (joinSphere c x o S).faces :=
    (joinSphere c x o S).isSome_of_subset b.2.2.2.1 hsb hsne
  have hpos : ∀ m ∈ s, 0 < b.1 m := fun m hm =>
    (b.2.1 m).lt_of_ne' ((ne_zero_iff_mem_support b m).2 (hsb hm))
  set σ := ∑ m ∈ s, b.1 m with hσ
  have hσ0 : 0 < σ := Finset.sum_pos hpos hsne
  let w : (joinSphere c x o S).Space := ⟨fun m => if m % 2 = 1 then b.1 m / σ else 0,
    mem_points_of_mem_faces hsf (fun m => by
      split_ifs
      exacts [div_nonneg (b.2.1 m) hσ0.le, le_rfl]) (fun m hm => by
      split_ifs with h
      · rw [eq_zero_of_support_subset b (Finset.Subset.refl _) fun hm' =>
          hm (Finset.mem_filter.2 ⟨hm', h⟩), zero_div]
      · rfl) (by
      rw [Finset.sum_congr rfl fun m hm => if_pos (Finset.mem_filter.1 hm).2, ← Finset.sum_div,
        ← hσ, div_self hσ0.ne'])⟩
  have hw : ∀ m, m % 2 = 1 → w.1 m = σ⁻¹ * b.1 m := fun m hm => by
    show (if m % 2 = 1 then b.1 m / σ else 0) = _
    rw [if_pos hm, div_eq_inv_mul]
  have hws : (joinSphere c x o S).support w.1 ⊆ s := fun m hm => by
    have h1 := (ne_zero_iff_mem_support w m).2 hm
    by_cases hm2 : m % 2 = 1
    · rw [hw m hm2] at h1
      exact Finset.mem_filter.2
        ⟨(ne_zero_iff_mem_support b m).1 (right_ne_zero_of_mul h1), hm2⟩
    · exact (h1 (if_neg hm2)).elim
  -- the points that project there
  let K : Set (joinSphere c x o S).Space := {k | ∃ r > 0, ∀ m, m % 2 = 1 → k.1 m = r * b.1 m}
  have hK : ∀ k ∈ K, s ⊆ (joinSphere c x o S).support k.1 := fun k ⟨r, hr, hkr⟩ m hm => by
    rw [← ne_zero_iff_mem_support, hkr m (Finset.mem_filter.1 hm).2]
    exact (mul_pos hr (hpos m hm)).ne'
  refine ⟨K, isPreconnected_of_forall w fun k hk => ?_, ⟨1, one_pos, fun m _ => (one_mul _).symm⟩,
    ?_, fun k hk => ?_⟩
  · obtain ⟨γ, hγ⟩ := exists_segment k.2.2.2.1 (hws.trans (hK k hk)) (Finset.Subset.refl _)
    obtain ⟨r, hr, hkr⟩ := hk
    refine ⟨range γ, ?_, ⟨0, Subtype.ext (by simp [hγ])⟩, ⟨1, Subtype.ext (by simp [hγ])⟩,
      isPreconnected_range γ.continuous⟩
    rintro _ ⟨t, rfl⟩
    refine ⟨(1 - t) * σ⁻¹ + t * r, ?_, fun m hm => ?_⟩
    · have h0 := inv_pos.2 hσ0
      rcases t.2.1.eq_or_lt with ht | ht
      · rw [← ht]
        linarith
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 t.2.2) h0.le) (mul_pos ht hr)
    · simp only [hγ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hw m hm, hkr m hm]
      ring
  · have hqo : ∀ a, 2 * a + 1 ∉ (joinSphere c x o S).support q.1 := fun a ha =>
      Finset.notMem_empty a (hq ▸ mem_oddPart.2 ha)
    have hu : (joinSphere c x o S).support q.1 ∪ s ∈ (joinSphere c x o S).faces := by
      obtain ⟨h1, h2, -⟩ := mem_faces_joinSphere_iff.1 q.2.2.2.1
      refine mem_faces_joinSphere_iff.2 ⟨hsne.mono Finset.subset_union_right, ?_, .inr ?_⟩
      · convert h2 using 2
        ext a
        simp only [mem_evenPart, Finset.mem_union, hs, Finset.mem_filter, Nat.mul_mod_right,
          zero_ne_one, and_false, or_false]
      · convert hbS using 1
        ext a
        simp only [mem_oddPart, Finset.mem_union, hs, Finset.mem_filter, hqo, false_or,
          Nat.mul_add_mod, and_iff_left_iff_imp]
        exact fun _ => trivial
    obtain ⟨γ, hγ⟩ := exists_segment hu Finset.subset_union_left
      (hws.trans Finset.subset_union_right)
    have h0 : γ 0 = q := Subtype.ext (by simp [hγ])
    have h1 : γ '' Ioc 0 1 ⊆ K := by
      rintro _ ⟨t, ht, rfl⟩
      refine ⟨t * σ⁻¹, mul_pos ht.1 (inv_pos.2 hσ0), fun m hm => ?_⟩
      have hqm : q.1 m = 0 := eq_zero_of_support_subset q (Finset.Subset.refl _) (by
        rw [← Nat.div_add_mod m 2, hm]
        exact hqo _)
      simp only [hγ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hw m hm, hqm]
      ring
    refine closure_mono h1 ?_
    rw [← h0]
    refine image_closure_subset_closure_image γ.continuous (mem_image_of_mem γ ?_)
    rw [closure_Ioc (by simp)]
    simp
  · obtain ⟨r, hr, hkr⟩ := hk
    have h1 : oddPart ((joinSphere c x o S).support k.1) =
        oddPart ((joinSphere c x o S).support b.1) := by
      ext a
      rw [mem_oddPart, mem_oddPart, ← ne_zero_iff_mem_support, ← ne_zero_iff_mem_support,
        hkr _ (by omega), mul_ne_zero_iff, and_iff_right hr.ne']
    rw [labelAt, labelAt, label_joinSphere_of_mem k.2.2.2.1, label_joinSphere_of_mem b.2.2.2.1, h1]

end Join

/-- At a vertex modelled on adjacency maps all strata reach the stratum of the vertex. -/
theorem isAdjacentAt_single {adj : ∀ i : Fin n, L i.castSucc → ℤˣ → Class L (i + 1)}
    (hv : IsModelledAt adj P v) {x₀ : P.Space} (hx₀ : x₀.1 = Pi.single v 1) :
    IsAdjacentAt P.indexAt univ x₀ := by
  obtain ⟨x, o, hx, -, hl⟩ := hv
  obtain ⟨S, ⟨e⟩⟩ : ∃ S, Equivalent (P.link v) (joinSphere (c + 1) x o S) := by
    obtain ⟨-, -, h⟩ | ⟨i, y, ε, S, rfl, -, -, -, -, h⟩ := hl
    exacts [⟨_, h⟩, ⟨S, h⟩]
  have h0 : P.indexAt x₀ = some x.1 := by
    rw [indexAt, labelAt, support_eq_singleton hx₀, hx]
    rfl
  have he : ∀ k, (joinSphere (c + 1) x o S).indexAt (e.toHomeomorph k) = (P.link v).indexAt k :=
    fun k => congrArg (Option.map Sigma.fst) (e.labelAt_eq k)
  refine isAdjacentAt_vertex hx₀ fun b q hq hb => ?_
  obtain ⟨K, hK, hbK, hqK, hKb⟩ := exists_isPreconnected_joinSphere (b := e.toHomeomorph b)
    (q := e.toHomeomorph q) ((he q).trans (hq.trans h0)) (by rwa [he, ← h0])
  refine ⟨e.toHomeomorph ⁻¹' K, ?_, hbK, ?_, fun k hk => ?_⟩
  · exact e.toHomeomorph.isPreconnected_preimage.2 hK
  · rw [← e.toHomeomorph.preimage_closure]
    exact hqK
  · rw [← he, ← he]
    exact congrArg (Option.map Sigma.fst) (hKb _ hk)

/-- **Adjacency of strata.**  In the open star of a vertex modelled on defect data all strata near a
point reach the stratum of the point. -/
theorem isAdjacentAt_of_isModelledAt {D : DefectData.{u} n} {P : StratifiedComplex D.Label c}
    (hv : IsModelledAt D.adjacency P v) {x : P.Space} (hx : 0 < x.1 v) :
    IsAdjacentAt P.indexAt univ x := by
  obtain ⟨R, E, m, x', -, hx', rfl⟩ := FurtherTheory.PointDefects.exists_vertex_at x
  have h := isAdjacentAt_single
    (FurtherTheory.PointDefects.isModelledAt_of_iso E hv x' hx' hx) hx'
  refine IsAdjacentAt.map E.toHomeomorph.continuous (W := univ) ?_ ?_
  · convert h using 1
    exact funext fun k => congrArg (Option.map Sigma.fst) (E.labelAt_eq k)
  · rw [nhdsWithin_univ, nhdsWithin_univ, E.toHomeomorph.map_nhds_eq]

end DefectTQFT.StratifiedComplex
