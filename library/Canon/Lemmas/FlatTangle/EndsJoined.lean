/-
End points of a flat tangle that are joined by an arc.
-/
import Canon.Lemmas.FlatTangle.ArcPart

/-!
# End points of a flat tangle that are joined by an arc

The arcs of a flat tangle join its end points in pairs.  Which pairs are joined does not change
along a path in the space of flat tangles, and it is not changed when the circles of the tangle
are discarded.

## Main statements

* `FlatTangleEmbedding.connectedComponentIn_image_arc_subset`: in the picture of a parametrised
  flat tangle, the connected component of a point of an arc is contained in this arc.
* `FlatTangleEmbedding.mem_connectedComponentIn_image_iff`: two different points of the boundary
  lines lie in one connected component of the picture exactly when they are the two ends of one
  arc.
* `FlatTangle.isClopen_setOf_mem_connectedComponentIn`: for two different marked points, the
  flat tangles in which they lie in one connected component form an open and closed subset of
  the space of flat tangles.
* `FlatTangle.mem_connectedComponentIn_iff_of_mem_connectedComponent`: flat tangles in one
  connected component of the space join the same marked points.
* `FlatTangle.connectedComponentIn_sep_boundary`: in a subset of the plane, the connected
  component of a point whose component reaches a boundary line is not changed when the
  components that reach no boundary line are discarded.
-/

open Set Topology

namespace FlatTangle

/-- Two different marked points are at distance at least `1`: they differ in height by `1`, or
they lie on one line over different integers. -/
theorem one_le_dist_of_mem_markedPoints {m n : ℕ} {P Q : ℝ × ℝ} (hP : P ∈ markedPoints m n)
    (hQ : Q ∈ markedPoints m n) (hPQ : P ≠ Q) : 1 ≤ dist P Q := by
  obtain ⟨k, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := hP <;> obtain ⟨l, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := hQ
  · have hkl : k ≠ l := fun h => hPQ (by rw [h])
    have h1 : (1 : ℝ) ≤ |(k : ℝ) - l| := by
      rcases Nat.lt_or_gt_of_ne hkl with h | h
      · have : (k : ℝ) + 1 ≤ l := by exact_mod_cast h
        rw [abs_of_nonpos (by linarith)]
        linarith
      · have : (l : ℝ) + 1 ≤ k := by exact_mod_cast h
        rw [abs_of_nonneg (by linarith)]
        linarith
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    refine le_max_of_le_left ?_
    rwa [show (k : ℝ) + 1 - (l + 1) = k - l by ring]
  · rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact le_max_of_le_right (by norm_num)
  · rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact le_max_of_le_right (by norm_num)
  · have hkl : k ≠ l := fun h => hPQ (by rw [h])
    have h1 : (1 : ℝ) ≤ |(k : ℝ) - l| := by
      rcases Nat.lt_or_gt_of_ne hkl with h | h
      · have : (k : ℝ) + 1 ≤ l := by exact_mod_cast h
        rw [abs_of_nonpos (by linarith)]
        linarith
      · have : (l : ℝ) + 1 ≤ k := by exact_mod_cast h
        rw [abs_of_nonneg (by linarith)]
        linarith
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    refine le_max_of_le_left ?_
    rwa [show (k : ℝ) + 1 - (l + 1) = k - l by ring]

/-- Marked points at distance less than `1 / 2` are equal. -/
theorem eq_of_dist_lt_of_mem_markedPoints {m n : ℕ} {P Q : ℝ × ℝ} (hP : P ∈ markedPoints m n)
    (hQ : Q ∈ markedPoints m n) (h : dist P Q < 1 / 2) : P = Q := by
  by_contra hPQ
  linarith [one_le_dist_of_mem_markedPoints hP hQ hPQ]

/-- A marked point lies on the bottom line `y = 0` or on the top line `y = 1`. -/
theorem snd_eq_of_mem_markedPoints {m n : ℕ} {P : ℝ × ℝ} (hP : P ∈ markedPoints m n) :
    P.2 = 0 ∨ P.2 = 1 := by
  obtain ⟨k, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := hP
  exacts [Or.inl rfl, Or.inr rfl]

end FlatTangle

namespace FlatTangleEmbedding

variable {m n : ℕ}

/-- In the picture of a parametrised flat tangle, the connected component of a point of an arc is
contained in this arc: the arc is closed, and so is the union of the other arcs and of the loops,
which does not meet it. -/
theorem connectedComponentIn_image_arc_subset (p : FlatTangleEmbedding m n) (i : Fin p.nA)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    connectedComponentIn p.image (p.arc i s) ⊆ p.arc i '' Icc 0 1 := by
  have hx : p.arc i s ∈ p.image := mem_union_left _ (mem_iUnion.2 ⟨i, s, hs, rfl⟩)
  set v : Set (ℝ × ℝ) :=
    (⋃ i' ∈ ({i}ᶜ : Set (Fin p.nA)), p.arc i' '' Icc 0 1) ∪ ⋃ j, range (p.loop j)
  have hv : IsClosed v :=
    (((toFinite _).isCompact_biUnion fun i' _ =>
      isCompact_Icc.image (p.smooth_arc i').continuous).union
        (isCompact_iUnion fun j => p.isCompact_range_loop j)).isClosed
  have hnv : ∀ z ∈ p.arc i '' Icc 0 1, z ∉ v := by
    rintro _ ⟨t, ht, rfl⟩ (hz | hz)
    · obtain ⟨i', hi', t', ht', he⟩ := mem_iUnion₂.1 hz
      exact hi' (p.arc_inj i' i t' ht' t ht he).1
    · obtain ⟨j, t', he⟩ := mem_iUnion.1 hz
      exact p.arc_ne_loop i j t ht t' he.symm
  have hcover : connectedComponentIn p.image (p.arc i s) ⊆ p.arc i '' Icc 0 1 ∪ v := by
    intro z hz
    rcases connectedComponentIn_subset _ _ hz with hz | hz
    · obtain ⟨i', hi'⟩ := mem_iUnion.1 hz
      by_cases hii : i' = i
      · rw [hii] at hi'
        exact Or.inl hi'
      · exact Or.inr (Or.inl (mem_biUnion (mem_compl_singleton_iff.2 hii) hi'))
    · exact Or.inr (Or.inr hz)
  have hdisj : connectedComponentIn p.image (p.arc i s) ∩ (p.arc i '' Icc 0 1 ∩ v) = ∅ :=
    eq_empty_of_forall_notMem fun z ⟨_, hz, hzv⟩ => hnv z hz hzv
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn
    _ _ (isCompact_Icc.image (p.smooth_arc i).continuous).isClosed hv hcover hdisj with h' | h'
  · exact h'
  · exact absurd (h' (mem_connectedComponentIn hx)) (hnv _ ⟨s, hs, rfl⟩)

/-- A point of the picture of a parametrised flat tangle that lies on the bottom line `y = 0` or
on the top line `y = 1` is an end of an arc. -/
theorem exists_arc_eq_of_mem_image (p : FlatTangleEmbedding m n) {P : ℝ × ℝ} (hP : P ∈ p.image)
    (hP01 : P.2 = 0 ∨ P.2 = 1) : ∃ i, p.arc i 0 = P ∨ p.arc i 1 = P := by
  rcases hP with hP | hP
  · obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hP
    refine ⟨i, ?_⟩
    rcases eq_or_lt_of_le hs.1 with h0 | h0
    · exact Or.inl (by rw [h0])
    rcases eq_or_lt_of_le hs.2 with h1 | h1
    · exact Or.inr (by rw [h1])
    have := p.arc_mem i s ⟨h0, h1⟩
    rcases hP01 with h' | h' <;> rw [h'] at this <;> simp at this
  · obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hP
    have := p.loop_mem j s
    rcases hP01 with h' | h' <;> rw [h'] at this <;> simp at this

/-- Two different points of the bottom and top lines lie in one connected component of the
picture of a parametrised flat tangle exactly when they are the two ends of one of its arcs. -/
theorem mem_connectedComponentIn_image_iff (p : FlatTangleEmbedding m n) {P Q : ℝ × ℝ}
    (hPQ : P ≠ Q) (hP01 : P.2 = 0 ∨ P.2 = 1) (hQ01 : Q.2 = 0 ∨ Q.2 = 1) :
    Q ∈ connectedComponentIn p.image P ↔
      ∃ i, (p.arc i 0 = P ∧ p.arc i 1 = Q) ∨ (p.arc i 0 = Q ∧ p.arc i 1 = P) := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  constructor
  · intro hQ
    have hP : P ∈ p.image := by
      by_contra hP
      rw [connectedComponentIn_eq_empty hP] at hQ
      exact hQ
    have key : ∀ (i : Fin p.nA) (s : ℝ), s ∈ Icc (0 : ℝ) 1 → p.arc i s = P →
        p.arc i 0 = Q ∨ p.arc i 1 = Q := by
      intro i s hs hPs
      rw [← hPs] at hQ
      obtain ⟨t, ht, rfl⟩ := p.connectedComponentIn_image_arc_subset i hs hQ
      rcases eq_or_lt_of_le ht.1 with h0 | h0
      · exact Or.inl (by rw [h0])
      rcases eq_or_lt_of_le ht.2 with h1 | h1
      · exact Or.inr (by rw [h1])
      have := p.arc_mem i t ⟨h0, h1⟩
      rcases hQ01 with h' | h' <;> rw [h'] at this <;> simp at this
    obtain ⟨i, hi | hi⟩ := p.exists_arc_eq_of_mem_image hP hP01
    · rcases key i 0 h01 hi with h | h
      · exact absurd (hi.symm.trans h) hPQ
      · exact ⟨i, Or.inl ⟨hi, h⟩⟩
    · rcases key i 1 h11 hi with h | h
      · exact ⟨i, Or.inr ⟨h, hi⟩⟩
      · exact absurd (hi.symm.trans h) hPQ
  · rintro ⟨i, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩
    · have hconn : IsPreconnected (p.arc i '' Icc 0 1) :=
        isPreconnected_Icc.image _ (p.smooth_arc i).continuous.continuousOn
      exact hconn.subset_connectedComponentIn ⟨0, h01, h0⟩
        (fun z hz => mem_union_left _ (mem_iUnion.2 ⟨i, hz⟩)) ⟨1, h11, h1⟩
    · have hconn : IsPreconnected (p.arc i '' Icc 0 1) :=
        isPreconnected_Icc.image _ (p.smooth_arc i).continuous.continuousOn
      exact hconn.subset_connectedComponentIn ⟨1, h11, h1⟩
        (fun z hz => mem_union_left _ (mem_iUnion.2 ⟨i, hz⟩)) ⟨0, h01, h0⟩

end FlatTangleEmbedding

namespace FlatTangle

variable {m n : ℕ}

/-- For two different marked points `P` and `Q`, the flat tangles in which `P` and `Q` lie in
one connected component, that is, are joined by an arc, form a subset of the space of flat
tangles that is both open and closed: the ends of the arcs of a parametrisation are marked
points, which are at distance at least `1` from each other, so they are locally constant. -/
theorem isClopen_setOf_mem_connectedComponentIn {P Q : ℝ × ℝ} (hP : P ∈ markedPoints m n)
    (hQ : Q ∈ markedPoints m n) (hPQ : P ≠ Q) :
    IsClopen {T : FlatTangle m n | Q ∈ connectedComponentIn T.carrier P} := by
  -- the two open sets of families of curves
  set U₁ : Set (Σ k : ℕ × ℕ,
      (Fin k.1 → C(unitInterval, ℝ × ℝ)) × (Fin k.2 → C(unitInterval, ℝ × ℝ))) :=
    {x | ∃ i : Fin x.1.1, (dist (x.2.1 i 0) P < 1 / 2 ∧ dist (x.2.1 i 1) Q < 1 / 2) ∨
      (dist (x.2.1 i 0) Q < 1 / 2 ∧ dist (x.2.1 i 1) P < 1 / 2)} with hU₁
  set U₂ : Set (Σ k : ℕ × ℕ,
      (Fin k.1 → C(unitInterval, ℝ × ℝ)) × (Fin k.2 → C(unitInterval, ℝ × ℝ))) :=
    {x | ∀ i : Fin x.1.1, (1 / 2 < dist (x.2.1 i 0) P ∨ 1 / 2 < dist (x.2.1 i 1) Q) ∧
      (1 / 2 < dist (x.2.1 i 0) Q ∨ 1 / 2 < dist (x.2.1 i 1) P)} with hU₂
  have hev : ∀ (k : ℕ × ℕ) (i : Fin k.1) (t : unitInterval) (R : ℝ × ℝ),
      Continuous fun y : (Fin k.1 → C(unitInterval, ℝ × ℝ)) ×
        (Fin k.2 → C(unitInterval, ℝ × ℝ)) => dist (y.1 i t) R := fun k i t R =>
    ((continuous_eval_const t).comp ((continuous_apply i).comp continuous_fst)).dist
      continuous_const
  have hU₁o : IsOpen U₁ := by
    refine isOpen_sigma_iff.2 fun k => ?_
    have : Sigma.mk k ⁻¹' U₁ = ⋃ i : Fin k.1,
        ({y | dist (y.1 i 0) P < 1 / 2} ∩ {y | dist (y.1 i 1) Q < 1 / 2}) ∪
          ({y | dist (y.1 i 0) Q < 1 / 2} ∩ {y | dist (y.1 i 1) P < 1 / 2}) := by
      ext y
      simp only [hU₁, mem_preimage, mem_ofPred_eq, mem_iUnion, mem_union, mem_inter_iff]
    rw [this]
    exact isOpen_iUnion fun i =>
      ((isOpen_lt (hev k i 0 P) continuous_const).inter
        (isOpen_lt (hev k i 1 Q) continuous_const)).union
      ((isOpen_lt (hev k i 0 Q) continuous_const).inter
        (isOpen_lt (hev k i 1 P) continuous_const))
  have hU₂o : IsOpen U₂ := by
    refine isOpen_sigma_iff.2 fun k => ?_
    have : Sigma.mk k ⁻¹' U₂ = ⋂ i : Fin k.1,
        ({y | 1 / 2 < dist (y.1 i 0) P} ∪ {y | 1 / 2 < dist (y.1 i 1) Q}) ∩
          ({y | 1 / 2 < dist (y.1 i 0) Q} ∪ {y | 1 / 2 < dist (y.1 i 1) P}) := by
      ext y
      simp only [hU₂, mem_preimage, mem_ofPred_eq, mem_iInter, mem_union, mem_inter_iff]
    rw [this]
    exact isOpen_iInter_of_finite fun i =>
      ((isOpen_lt continuous_const (hev k i 0 P)).union
        (isOpen_lt continuous_const (hev k i 1 Q))).inter
      ((isOpen_lt continuous_const (hev k i 0 Q)).union
        (isOpen_lt continuous_const (hev k i 1 P)))
  have hcont : Continuous (FlatTangleEmbedding.toMaps : FlatTangleEmbedding m n → _) :=
    continuous_induced_dom
  -- the ends of the arcs are marked points
  have hend0 : ∀ (p : FlatTangleEmbedding m n) (i : Fin p.nA), p.arc i 0 ∈ markedPoints m n :=
    fun p i => (p.ends _).2 ⟨i, Or.inl rfl⟩
  have hend1 : ∀ (p : FlatTangleEmbedding m n) (i : Fin p.nA), p.arc i 1 ∈ markedPoints m n :=
    fun p i => (p.ends _).2 ⟨i, Or.inr rfl⟩
  have hlt : ∀ {A B : ℝ × ℝ}, A ∈ markedPoints m n → B ∈ markedPoints m n →
      (dist A B < 1 / 2 ↔ A = B) := fun hA hB =>
    ⟨eq_of_dist_lt_of_mem_markedPoints hA hB, fun h => by rw [h, dist_self]; norm_num⟩
  have hgt : ∀ {A B : ℝ × ℝ}, A ∈ markedPoints m n → B ∈ markedPoints m n →
      (1 / 2 < dist A B ↔ A ≠ B) := fun hA hB =>
    ⟨fun h hAB => by rw [hAB, dist_self] at h; norm_num at h,
      fun h => by linarith [one_le_dist_of_mem_markedPoints hA hB h]⟩
  have key₁ : (fun p : FlatTangleEmbedding m n => (⟨p.image, p, rfl⟩ : FlatTangle m n)) ⁻¹'
      {T | Q ∈ connectedComponentIn T.carrier P} = FlatTangleEmbedding.toMaps ⁻¹' U₁ := by
    ext p
    rw [mem_preimage, mem_ofPred_eq, p.mem_connectedComponentIn_image_iff hPQ
      (snd_eq_of_mem_markedPoints hP) (snd_eq_of_mem_markedPoints hQ)]
    show _ ↔ ∃ i : Fin p.nA, (dist (p.arc i 0) P < 1 / 2 ∧ dist (p.arc i 1) Q < 1 / 2) ∨
      (dist (p.arc i 0) Q < 1 / 2 ∧ dist (p.arc i 1) P < 1 / 2)
    refine exists_congr fun i => ?_
    rw [hlt (hend0 p i) hP, hlt (hend1 p i) hQ, hlt (hend0 p i) hQ, hlt (hend1 p i) hP]
  have key₂ : (fun p : FlatTangleEmbedding m n => (⟨p.image, p, rfl⟩ : FlatTangle m n)) ⁻¹'
      {T | Q ∈ connectedComponentIn T.carrier P}ᶜ = FlatTangleEmbedding.toMaps ⁻¹' U₂ := by
    ext p
    rw [mem_preimage, mem_compl_iff, mem_ofPred_eq, p.mem_connectedComponentIn_image_iff hPQ
      (snd_eq_of_mem_markedPoints hP) (snd_eq_of_mem_markedPoints hQ)]
    show _ ↔ ∀ i : Fin p.nA, (1 / 2 < dist (p.arc i 0) P ∨ 1 / 2 < dist (p.arc i 1) Q) ∧
      (1 / 2 < dist (p.arc i 0) Q ∨ 1 / 2 < dist (p.arc i 1) P)
    rw [not_exists]
    refine forall_congr' fun i => ?_
    rw [hgt (hend0 p i) hP, hgt (hend1 p i) hQ, hgt (hend0 p i) hQ, hgt (hend1 p i) hP]
    tauto
  refine ⟨isClosed_coinduced.2 ?_, isOpen_coinduced.2 ?_⟩
  · rw [← isOpen_compl_iff, ← preimage_compl, key₂]
    exact hU₂o.preimage hcont
  · rw [key₁]
    exact hU₁o.preimage hcont

/-- Two flat tangles in one connected component of the space of flat tangles join the same
marked points: two different marked points lie in one connected component of the one exactly
when they lie in one connected component of the other. -/
theorem mem_connectedComponentIn_iff_of_mem_connectedComponent {P Q : ℝ × ℝ}
    (hP : P ∈ markedPoints m n) (hQ : Q ∈ markedPoints m n) (hPQ : P ≠ Q) {T T' : FlatTangle m n}
    (h : T' ∈ connectedComponent T) :
    Q ∈ connectedComponentIn T'.carrier P ↔ Q ∈ connectedComponentIn T.carrier P := by
  have hc := isClopen_setOf_mem_connectedComponentIn hP hQ hPQ
  constructor
  · intro h'
    by_contra hT
    exact hc.compl.connectedComponent_subset hT h h'
  · intro hT
    exact hc.connectedComponent_subset hT h

/-- In a subset `T` of the plane, let the connected component of the point `x` reach the bottom
line `y = 0` or the top line `y = 1`.  When the connected components of `T` that reach neither
line are discarded, the connected component of `x` stays the same. -/
theorem connectedComponentIn_sep_boundary (T : Set (ℝ × ℝ)) {x : ℝ × ℝ}
    (hx : x ∈ {x ∈ T | ∃ y ∈ connectedComponentIn T x, y.2 = 0 ∨ y.2 = 1}) :
    connectedComponentIn {x ∈ T | ∃ y ∈ connectedComponentIn T x, y.2 = 0 ∨ y.2 = 1} x =
      connectedComponentIn T x := by
  refine Subset.antisymm (connectedComponentIn_mono x (sep_subset _ _)) ?_
  obtain ⟨hxT, y, hy, hy01⟩ := hx
  have hsub : connectedComponentIn T x ⊆
      {x ∈ T | ∃ y ∈ connectedComponentIn T x, y.2 = 0 ∨ y.2 = 1} := fun z hz =>
    ⟨connectedComponentIn_subset _ _ hz, y, by rwa [← connectedComponentIn_eq hz], hy01⟩
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn hxT) hsub

end FlatTangle
