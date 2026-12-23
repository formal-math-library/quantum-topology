/-
The corners of a PLCW decomposition at one vertex.
-/
import Canon.Lemmas.BordismPresentation.StringNet.PLCW.Matched
import Canon.Lemmas.Manifold.MovePoints

/-!
# The corners at a vertex

The corners of the polygons of a PLCW decomposition that lie at one vertex follow each other around
it: a small neighbourhood of the vertex stays connected without the vertex.

## Main definitions

* `BordismPresentation.StringNets.Polygons.next`: the next side of a polygon.
* `BordismPresentation.StringNets.Polygons.rot`: the next side at the same vertex.

## Main results

* `BordismPresentation.StringNets.Polygons.path_zero_eq_iff`: the sides that start at one vertex
  form one cycle.
-/

namespace BordismPresentation.StringNets

open Set Filter Topology BordismPresentation.StringNet
open scoped Manifold

universe s

theorem val_finRotate {n : ℕ} (j : Fin n) : (finRotate n j : ℕ) = (j + 1) % n := by
  cases n with
  | zero => exact j.elim0
  | succ n => rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] [T2Space S] {σ : SurfaceOrientation S} {P : Set S}
  {𝒜 𝒞 : Set (Set S)}

namespace Polygons

variable (K : Polygons σ P 𝒜 𝒞)

/-- The next side of a polygon. -/
def next : Equiv.Perm K.Side := Equiv.sigmaCongrRight fun c => finRotate (K.sides c)

omit [T2Space S] in
/-- A side ends where the next one starts. -/
theorem rim_time_next (s : K.Side) : rim (K.time (K.next s) 0) = rim (K.time s 1) := by
  obtain ⟨c, j⟩ := s
  have h0 := K.sides_pos c
  change rim (((finRotate (K.sides c) j : ℕ) + 0) / K.sides c) = rim ((j + 1) / K.sides c)
  rw [val_finRotate, add_zero]
  rcases Nat.lt_or_ge (j + 1) (K.sides c) with h1 | h1
  · rw [Nat.mod_eq_of_lt h1]
    push_cast
    rfl
  · have h2 : (j : ℕ) + 1 = K.sides c := le_antisymm j.2 h1
    rw [h2, Nat.mod_self, show (j : ℝ) + 1 = K.sides c by exact_mod_cast h2, div_self h0.ne']
    norm_num [rim]

/-- The corner at which a side starts. -/
noncomputable def corner (s : K.Side) : ℂ := rim (K.time s 0)

/-- Within `3 * δ` of a corner the rim has only the two sides at that corner. -/
structure IsCornerRadius (δ : ℝ) : Prop where
  pos : 0 < δ
  side_eq : ∀ s : K.Side, ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
    dist (rim (K.time ⟨s.1, j⟩ t)) (K.corner s) < 3 * δ →
      ((⟨s.1, j⟩ : K.Side) = s ∧ t < 1 / 2) ∨ (K.next ⟨s.1, j⟩ = s ∧ 1 / 2 < t)

omit [T2Space S] in
theorem exists_isCornerRadius : ∃ δ, K.IsCornerRadius δ := by
  -- the other points of the rim are a compact set without the corner
  let R : K.Side → Set ℂ := fun s => ⋃ j, (fun t => rim (K.time ⟨s.1, j⟩ t)) ''
    {t ∈ Icc (0 : ℝ) 1 | ((⟨s.1, j⟩ : K.Side) = s → 1 / 2 ≤ t) ∧
      (K.next ⟨s.1, j⟩ = s → t ≤ 1 / 2)}
  have hR : ∀ s, IsClosed (R s) := fun s => isClosed_iUnion_of_finite fun j =>
    ((isCompact_Icc.inter_right (t := {t | ((⟨s.1, j⟩ : K.Side) = s → 1 / 2 ≤ t) ∧
      (K.next ⟨s.1, j⟩ = s → t ≤ 1 / 2)})
      ((isClosed_imp isOpen_const (isClosed_le continuous_const continuous_id)).and
        (isClosed_imp isOpen_const (isClosed_le continuous_id continuous_const)))).image
      (continuous_rim.comp (K.continuous_time _))).isClosed
  have hs : ∀ s, K.corner s ∉ R s := fun s h => by
    obtain ⟨j, t, ⟨ht, h1, h2⟩, e⟩ := mem_iUnion.1 h
    have h0 : ∀ x : K.Side, K.time x 0 ∈ Ico (0 : ℝ) 1 := fun x =>
      ⟨(K.time_mem x ⟨le_rfl, zero_le_one⟩).1, K.time_lt_one x one_pos⟩
    rcases ht.2.eq_or_lt with rfl | ht1
    · dsimp only at e
      rw [← K.rim_time_next] at e
      have := K.eq_of_time_eq (c := s.1) (i := finRotate _ j) (j := s.2) ⟨le_rfl, one_pos⟩
        ⟨le_rfl, one_pos⟩ (rim_injOn (h0 _) (h0 _) e)
      have := h2 (Sigma.ext rfl (heq_of_eq this.1))
      linarith
    · have := K.eq_of_time_eq (c := s.1) (i := j) (j := s.2) ⟨ht.1, ht1⟩ ⟨le_rfl, one_pos⟩
        (rim_injOn ⟨(K.time_mem _ ht).1, K.time_lt_one _ ht1⟩ (h0 _) e)
      have h3 := h1 (Sigma.ext rfl (heq_of_eq this.1))
      linarith [this.2]
  have h : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ s, Metric.ball (K.corner s) (3 * δ) ⊆ (R s)ᶜ := by
    refine eventually_all.2 fun s => ?_
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 ((hR s).isOpen_compl.mem_nhds (hs s))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show 0 < r / 3 by positivity))]
      with δ hδ
    exact (Metric.ball_subset_ball (by linarith [mem_Iio.1 hδ])).trans hball
  obtain ⟨δ, hδ, hδ0⟩ := (h.and self_mem_nhdsWithin).exists
  refine ⟨δ, hδ0, fun s j t ht hd => ?_⟩
  by_contra! hc
  exact hδ s hd (mem_iUnion.2 ⟨j, mem_image_of_mem _ ⟨ht, hc⟩⟩)

/-- The part of a polygon close to a corner. -/
def cornerPart (δ : ℝ) (s : K.Side) : Set S :=
  K.map s.1 '' (Metric.closedBall (K.corner s) δ ∩ unitSquare)

theorem isClosed_cornerPart (δ : ℝ) (s : K.Side) : IsClosed (K.cornerPart δ s) :=
  (((isCompact_closedBall _ _).inter_right isCompact_unitSquare.isClosed).image_of_continuousOn
    ((K.continuousOn_map s.1).mono inter_subset_right)).isClosed

/-- The corners at a vertex make a neighbourhood of it. -/
theorem iUnion_cornerPart_mem_nhds {δ : ℝ} (hδ : 0 < δ) {p : S} (hp : p ∈ P) :
    (⋃ s ∈ {s : K.Side | K.path s 0 = p}, K.cornerPart δ s) ∈ 𝓝 p := by
  refine mem_of_superset (K.iUnion_image_mem_nhds (W := fun c =>
    ⋃ x ∈ {x : K.Side | x.1 = c ∧ K.path x 0 = p}, Metric.closedBall (K.corner x) δ)
    fun c z hz e => ?_) fun y hy => ?_
  · obtain ⟨j, rfl⟩ := K.exists_corner_of_map_mem hz (e ▸ hp)
    exact mem_of_superset (Metric.closedBall_mem_nhds _ hδ)
      (subset_biUnion_of_mem (u := fun x : K.Side => Metric.closedBall (K.corner x) δ)
        (show (⟨c, j⟩ : K.Side) ∈ {x : K.Side | x.1 = c ∧ K.path x 0 = p} from ⟨rfl, e⟩))
  · obtain ⟨c, z, ⟨hzW, hz⟩, rfl⟩ := mem_iUnion.1 hy
    obtain ⟨x, ⟨rfl, hx⟩, hzx⟩ := mem_iUnion₂.1 hzW
    exact mem_biUnion (show x ∈ {x | K.path x 0 = p} from hx) (mem_image_of_mem _ ⟨hzx, hz⟩)

variable {K}

omit [T2Space S] in
/-- Different corners do not meet in the open 2-cells. -/
theorem eq_of_mem_cornerPart {δ : ℝ} (hδ : K.IsCornerRadius δ) {s s' : K.Side} {c : 𝒞} {y : S}
    (hy : y ∈ c.1) (hs : y ∈ K.cornerPart δ s) (hs' : y ∈ K.cornerPart δ s') : s' = s := by
  obtain ⟨z, hz, rfl⟩ := hs
  obtain ⟨z', hz', e⟩ := hs'
  obtain ⟨c', j⟩ := s
  obtain ⟨c'', j'⟩ := s'
  obtain ⟨rfl, hzo⟩ := K.mem_of_map_mem hz.2 hy
  obtain ⟨rfl, hzo'⟩ := K.mem_of_map_mem hz'.2 (e ▸ hy)
  obtain rfl := (K.isCellMap c'').injOn hzo hzo' e.symm
  rcases hδ.side_eq ⟨c'', j⟩ j' 0 ⟨le_rfl, zero_le_one⟩ ((dist_triangle_left _ _ z).trans_lt (by
    have h1 := Metric.mem_closedBall.1 hz.1
    have h2 := Metric.mem_closedBall.1 hz'.1
    change dist z (rim (K.time ⟨c'', j'⟩ 0)) ≤ δ at h2
    linarith [hδ.pos])) with h1 | h1
  · exact h1.1
  · linarith [h1.2]

omit [T2Space S] in
theorem path_next (s : K.Side) : K.path (K.next s) 0 = K.path s 1 :=
  congrArg (K.map s.1) (K.rim_time_next s)

variable (hK : K.IsMatched)

/-- The exchange of the two sides of the edges. -/
noncomputable def flipPerm : Equiv.Perm K.Side :=
  ⟨K.flip, K.flip, K.flip_flip hK, K.flip_flip hK⟩

/-- The next side at the same vertex. -/
noncomputable def rot : Equiv.Perm K.Side := flipPerm hK * K.next⁻¹

theorem rot_next (s : K.Side) : rot hK (K.next s) = K.flip s := by
  simp [rot, flipPerm]

theorem path_rot (s : K.Side) : K.path (rot hK s) 0 = K.path s 0 := by
  obtain ⟨s, rfl⟩ := K.next.surjective s
  rw [rot_next, K.path_flip hK s ⟨le_rfl, zero_le_one⟩, sub_zero, path_next]

theorem path_eq_of_sameCycle {s s' : K.Side} (h : (rot hK).SameCycle s s') :
    K.path s' 0 = K.path s 0 := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, path_rot]
    exact ih ⟨n, by rw [zpow_natCast]⟩

/-- Two corners at a vertex meet elsewhere only if they are neighbours. -/
theorem sameCycle_of_mem_cornerPart {δ : ℝ} (hδ : K.IsCornerRadius δ) {s s' : K.Side} {y : S}
    (hs : y ∈ K.cornerPart δ s) (hs' : y ∈ K.cornerPart δ s') (hne : y ≠ K.path s 0) :
    (rot hK).SameCycle s s' := by
  by_cases hy : ∃ c : 𝒞, y ∈ c.1
  · obtain ⟨c, hy⟩ := hy
    exact ⟨0, (eq_of_mem_cornerPart hδ hy hs hs').symm⟩
  obtain ⟨z, hz, rfl⟩ := hs
  obtain ⟨z', hz', h⟩ := hs'
  have hd : ∀ x : K.Side, ∀ w ∈ Metric.closedBall (K.corner x) δ, dist w (K.corner x) < 3 * δ :=
    fun x w hw => (Metric.mem_closedBall.1 hw).trans_lt (by linarith [hδ.pos])
  obtain ⟨j, t, ht, rfl⟩ := K.exists_time s.1 hz.2 fun hzo => hy ⟨s.1, K.map_mem hzo⟩
  have h1 := hδ.side_eq s j t (Ico_subset_Icc_self ht) (hd s _ hz.1)
  have ht0 : t ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨ht.1.lt_of_ne ?_, ht.2⟩
    rintro rfl
    rcases h1 with h1 | h1
    · exact hne (congrArg (fun x => K.path x 0) h1.1)
    · linarith [h1.2]
  have hy : K.map s'.1 z' ∈ (K.edge ⟨s.1, j⟩).1 := by
    rw [h]
    exact (K.map_rim_mem ⟨s.1, j⟩ (Ioo_subset_Icc_self ht0)).2 ht0
  obtain ⟨j', hj', t', ht', rfl⟩ := K.exists_side_of_map_mem hz'.2 hy
  have h2 := hδ.side_eq s' j' t' (Ioo_subset_Icc_self ht') (hd s' _ hz'.1)
  replace h : K.path ⟨s.1, j⟩ t = K.path ⟨s'.1, j'⟩ t' := h.symm
  rcases (edge_eq_iff hK).1 hj' with e | e
  · rw [e] at h h2
    obtain rfl := (K.isEdgePath ⟨s.1, j⟩).injOn ht0 ht' h
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact ⟨0, h1.1.symm.trans h2.1⟩
    · linarith [h1.2, h2.2]
    · linarith [h1.2, h2.2]
    · exact ⟨0, h1.1.symm.trans h2.1⟩
  · rw [e] at h h2
    rw [K.path_flip hK _ (Ioo_subset_Icc_self ht')] at h
    have := (K.isEdgePath ⟨s.1, j⟩).injOn ht0 ⟨by linarith [ht'.2], by linarith [ht'.1]⟩ h
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · linarith [h1.2, h2.2]
    · refine Equiv.Perm.SameCycle.symm ⟨1, ?_⟩
      rw [zpow_one, ← h2.1, rot_next, K.flip_flip hK, h1.1]
    · refine ⟨1, ?_⟩
      rw [zpow_one, ← h1.1, rot_next, h2.1]
    · linarith [h1.2, h2.2]

/-- **The sides that start at one vertex** form one cycle. -/
theorem path_zero_eq_iff {s s' : K.Side} :
    K.path s 0 = K.path s' 0 ↔ (rot hK).SameCycle s s' := by
  refine ⟨fun h => ?_, fun h => (path_eq_of_sameCycle hK h).symm⟩
  by_contra hn
  obtain ⟨δ, hδ⟩ := K.exists_isCornerRadius
  -- the corners of the cycle and the other ones make a neighbourhood of the vertex
  let X : Set K.Side → Set S := fun T => ⋃ x ∈ T, K.cornerPart δ x
  have hX : ∀ T, IsClosed (X T) := fun T =>
    (toFinite T).isClosed_biUnion fun x _ => K.isClosed_cornerPart δ x
  have hP : K.path s 0 ∈ P := (K.isEdgePath s).zero_mem
  let A : Set K.Side := {x | (rot hK).SameCycle s x}
  let B : Set K.Side := {x | K.path x 0 = K.path s 0 ∧ ¬ (rot hK).SameCycle s x}
  have hN : X A ∪ X B ∈ 𝓝 (K.path s 0) := by
    refine mem_of_superset (K.iUnion_cornerPart_mem_nhds hδ.pos hP) fun y hy => ?_
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 hy
    by_cases hc : (rot hK).SameCycle s x
    · exact .inl (mem_biUnion (show x ∈ A from hc) hyx)
    · exact .inr (mem_biUnion (show x ∈ B from ⟨hx, hc⟩) hyx)
  obtain ⟨N, hNo, hpN, hNX, hNc⟩ := Manifold.exists_isOpen_isPreconnected_diff_singleton
    (I := 𝓘(ℝ, ℂ)) (by rw [Complex.rank_real_complex]; norm_num)
    BoundarylessManifold.isInteriorPoint hN
  have hne : ∀ (T : Set K.Side) (x : K.Side), x ∈ T → K.path x 0 = K.path s 0 →
      ((N \ {K.path s 0}) ∩ X T).Nonempty := fun T x hxT hx => by
    have h1 : ∀ᶠ t in 𝓝[>] 0, K.path x t ∈ N :=
      ((K.isEdgePath x).continuousOn 0 ⟨le_rfl, zero_le_one⟩).mono_left
        (nhdsWithin_le_of_mem (Icc_mem_nhdsGT one_pos)) (hNo.mem_nhds (hx ▸ hpN))
    have h2 : ∀ᶠ t in 𝓝[>] 0, rim (K.time x t) ∈ Metric.closedBall (K.corner x) δ :=
      mem_nhdsWithin_of_mem_nhds ((continuous_rim.comp (K.continuous_time x)).continuousAt
        (Metric.closedBall_mem_nhds _ hδ.pos))
    obtain ⟨t, ⟨h1, h2⟩, ht⟩ := ((h1.and h2).and (Ioo_mem_nhdsGT one_pos)).exists
    have ht' := Ioo_subset_Icc_self ht
    refine ⟨K.path x t, ⟨h1, fun e => ?_⟩, mem_biUnion hxT (mem_image_of_mem (K.map x.1)
      ⟨h2, (rim_mem (K.time_mem x ht')).1⟩)⟩
    rcases (K.map_rim_mem x ht').1.1 (e ▸ hP) with rfl | rfl
    · exact lt_irrefl _ ht.1
    · exact lt_irrefl _ ht.2
  obtain ⟨y, ⟨-, hyp⟩, hyA, hyB⟩ := isPreconnected_closed_iff.1 hNc (X A) (X B) (hX A) (hX B)
    (sdiff_subset.trans hNX) (hne A s (.refl _ _) rfl) (hne B s' ⟨h.symm, hn⟩ h.symm)
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 hyA
  obtain ⟨x', hx', hyx'⟩ := mem_iUnion₂.1 hyB
  exact hx'.2 (.trans hx (sameCycle_of_mem_cornerPart hK hδ hyx hyx' fun e => hyp (by
    rw [mem_singleton_iff, e, path_eq_of_sameCycle hK hx])))

end Polygons

end BordismPresentation.StringNets
