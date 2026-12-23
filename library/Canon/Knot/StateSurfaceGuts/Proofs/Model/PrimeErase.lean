/-
A disc whose one side is alone in its ball, left out of a disc system.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Chords
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Compression.Join

/-!
# Leaving out a bump

When one side of a disc is the only side in its ball, the disc can be left out: this ball, the
slab and the ball on the other side make one ball, and the other balls are kept.  Two edges of
the other discs outside the bump have one face in the smaller system exactly when they have one
face in the larger, as long as the edges of the bump have different faces.

## Main definitions

* `SkeinStructure.Guts.DiscSystem.sideBall`: the ball beside a side.
* `SkeinStructure.Guts.DiscSystem.IsBump`: a side alone in its ball.
* `SkeinStructure.Guts.DiscSystem.erase`: the system without the disc of a bump.

## Main results

* `SkeinStructure.Guts.DiscSystem.IsBump.sideBall_erase_of_notMem`,
  `SkeinStructure.Guts.DiscSystem.IsBump.sideBall_erase_eq_of_eq`: the balls of the smaller system.
* `SkeinStructure.Guts.DiscSystem.IsBump.face_erase_eq_iff`: its faces.
-/

open Set Metric Topology Filter TopManifold

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ}

section Balls

variable (D : DiscSystem P m)

/-- The ball beside a side of a disc. -/
def sideBall (i : Fin m) (b : Bool) : Set X :=
  connectedComponentIn D.cut (D.side i b 0)

/-- The disc `i` is a bump on its side `c`: no other side lies in the ball there. -/
def IsBump (i : Fin m) (c : Bool) : Prop :=
  ∀ l b z, D.side l b z ∈ D.sideBall i c → (l, b) = (i, c)

/-- The closed slab of a disc. -/
def closedSlab (i : Fin m) : Set X :=
  D.slab i '' (univ ×ˢ Icc (-1 : ℝ) 1)

variable {D}

/-- The ball of any point of a side is the ball of the side. -/
theorem connectedComponentIn_side (i : Fin m) (b : Bool) (z : closedBall (0 : ℂ) 1) :
    connectedComponentIn D.cut (D.side i b z) = D.sideBall i b :=
  connectedComponentIn_side_eq i b z 0

/-- A side lies in its ball. -/
theorem side_mem_sideBall (i : Fin m) (b : Bool) (z : closedBall (0 : ℂ) 1) :
    D.side i b z ∈ D.sideBall i b :=
  connectedComponentIn_side (D := D) i b z ▸
    mem_connectedComponentIn (range_side_subset_cut (D := D) i b ⟨z, rfl⟩)

/-- The open slab lies in the closed one. -/
theorem image_Ioo_subset_closedSlab (i : Fin m) :
    D.slab i '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} ⊆ D.closedSlab i :=
  image_mono fun _ hp => ⟨mem_univ _, Ioo_subset_Icc_self hp⟩

/-- A side lies in its slab. -/
theorem side_mem_closedSlab (i : Fin m) (b : Bool) (z : closedBall (0 : ℂ) 1) :
    D.side i b z ∈ D.closedSlab i :=
  ⟨(z, height b), ⟨mem_univ _, by cases b <;> simp [height]⟩, rfl⟩

end Balls

variable {D : DiscSystem P (m + 1)} {i : Fin (m + 1)} {c : Bool}

/-- Without the disc `i` the cut grows by its slab. -/
theorem setOf_forall_succAbove_eq (D : DiscSystem P (m + 1)) (i : Fin (m + 1)) :
    {y | ∀ l : Fin m, y ∉ D.slab (i.succAbove l) '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}} =
      D.cut ∪ D.closedSlab i := by
  refine Subset.antisymm (fun y hy => ?_) ?_
  · refine or_iff_not_imp_right.2 fun hyi l hl => ?_
    rcases Fin.eq_self_or_eq_succAbove i l with rfl | ⟨l, rfl⟩
    · exact hyi (image_Ioo_subset_closedSlab _ hl)
    · exact hy l hl
  · rintro y (hy | ⟨p, -, rfl⟩) l hl
    · exact hy _ hl
    · exact disjoint_left.1 (D.disjoint_range (Fin.succAbove_ne i l))
        (image_subset_range _ _ hl) ⟨p, rfl⟩

/-- The ball that the two balls beside a bump and its slab make. -/
def mergedBall (D : DiscSystem P (m + 1)) (i : Fin (m + 1)) : Set X :=
  D.sideBall i true ∪ D.closedSlab i ∪ D.sideBall i false

/-- A ball beside the disc lies in the merged ball. -/
theorem sideBall_subset_mergedBall (b : Bool) : D.sideBall i b ⊆ D.mergedBall i := by
  cases b
  exacts [fun _ h => Or.inr h, fun _ h => Or.inl (Or.inl h)]

/-- The merged ball lies in the larger cut. -/
theorem mergedBall_subset : D.mergedBall i ⊆ D.cut ∪ D.closedSlab i := by
  rintro x ((hx | hx) | hx)
  exacts [Or.inl (connectedComponentIn_subset _ _ hx), Or.inr hx,
    Or.inl (connectedComponentIn_subset _ _ hx)]

/-- The merged ball is connected. -/
theorem isPreconnected_mergedBall : IsPreconnected (D.mergedBall i) := by
  have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
    Subtype.preconnectedSpace (convex_closedBall 0 1).isPreconnected
  have hK : IsPreconnected (D.closedSlab i) :=
    (isPreconnected_univ.prod isPreconnected_Icc).image _
      (D.isOpenEmbedding_slab i).continuous.continuousOn
  exact (isPreconnected_connectedComponentIn.union _ (side_mem_sideBall i true 0)
    (side_mem_closedSlab i true 0) hK).union _ (Or.inr (side_mem_closedSlab i false 0))
    (side_mem_sideBall i false 0) isPreconnected_connectedComponentIn

/-- On a bump the two sides of the disc lie in different balls. -/
theorem IsBump.side_notMem_sideBall (hi : D.IsBump i c) (z : closedBall (0 : ℂ) 1) :
    D.side i (!c) z ∉ D.sideBall i c := fun h => by
  have := congrArg Prod.snd (hi i (!c) z h)
  cases c <;> simp at this

/-- On a bump the ball and the ball beyond are disjoint. -/
theorem IsBump.disjoint_sideBall (hi : D.IsBump i c) :
    Disjoint (D.sideBall i c) (D.sideBall i (!c)) :=
  disjoint_left.2 fun _ hx hx' => hi.side_notMem_sideBall 0
    ((show D.sideBall i (!c) = D.sideBall i c from
      (connectedComponentIn_eq hx').trans (connectedComponentIn_eq hx).symm) ▸
      side_mem_sideBall i (!c) 0)

/-- Along the slab a point of `P` joins the two faces beside it. -/
theorem connectedComponentIn_slab {z : closedBall (0 : ℂ) 1} (hz : z ∈ D.edges i) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) (b : Bool) :
    connectedComponentIn (P ∩ (D.cut ∪ D.closedSlab i)) (D.slab i (z, t)) =
      connectedComponentIn (P ∩ (D.cut ∪ D.closedSlab i)) (D.side i b z) := by
  refine connectedComponentIn_eq ?_
  refine (((isPreconnected_singleton (x := z)).prod isPreconnected_Icc).image _
    (D.isOpenEmbedding_slab i).continuous.continuousOn).subset_connectedComponentIn
      ⟨(z, t), ⟨rfl, ht⟩, rfl⟩ ?_
      ⟨(z, height b), ⟨rfl, by cases b <;> simp [height]⟩, rfl⟩
  rintro _ ⟨⟨w, s⟩, ⟨rfl, hs⟩, rfl⟩
  exact ⟨(D.slab_mem_iff i (w, s)).2 hz, Or.inr ⟨(w, s), ⟨mem_univ _, hs⟩, rfl⟩⟩

section

variable [T2Space X] (hM : IsTopologicalManifold 3 X)
include hM

/-- The merged ball is a ball. -/
theorem IsBump.nonempty_homeomorph_mergedBall (hi : D.IsBump i c) :
    Nonempty (D.mergedBall i ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have hB : ∀ b, Nonempty (D.sideBall i b ≃ₜ closedBall (0 : ℂ × ℝ) 1) := fun b =>
    nonempty_homeomorph_cylinder (D.nonempty_homeomorph_ball _ (range_side_subset_cut i b ⟨0, rfl⟩))
  have hd : Disjoint (D.sideBall i true) (D.sideBall i false) := by
    have := hi.disjoint_sideBall
    cases c
    exacts [this.symm, this]
  have hs : ∀ b, D.sideBall i b ∩ D.closedSlab i = range (D.side i b) := fun b => by
    refine Subset.antisymm (fun x hx => ?_)
      (range_subset_iff.2 fun z => ⟨side_mem_sideBall i b z, side_mem_closedSlab i b z⟩)
    obtain ⟨b', z, rfl⟩ := exists_side_eq_of_mem (connectedComponentIn_subset _ _ hx.1) hx.2
    rcases Bool.eq_or_eq_not b' b with rfl | rfl
    · exact mem_range_self z
    · have h := side_mem_sideBall (D := D) i (!b) z
      cases b
      exacts [absurd hx.1 (disjoint_left.1 hd h), absurd h (disjoint_left.1 hd hx.1)]
  obtain ⟨H⟩ := nonempty_homeomorph_join hM i (hB true) (hB false) hd (hs true) (hs false)
  obtain ⟨e⟩ := nonempty_homeomorph_cylinder
    ⟨Homeomorph.refl (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)⟩
  exact ⟨H.trans e.symm⟩

/-- The merged ball is open in the larger cut. -/
theorem mergedBall_mem_nhdsWithin {x : X} (hx : x ∈ D.mergedBall i) :
    D.mergedBall i ∈ 𝓝[D.cut ∪ D.closedSlab i] x := by
  refine mem_nhdsWithin_iff_eventually.2 ?_
  by_cases hc : x ∈ D.cut
  · obtain ⟨b, hb⟩ : ∃ b, connectedComponentIn D.cut x = D.sideBall i b := by
      rcases hx with (hx | hx) | hx
      · exact ⟨true, (connectedComponentIn_eq hx).symm⟩
      · obtain ⟨b, z, rfl⟩ := exists_side_eq_of_mem hc hx
        exact ⟨b, connectedComponentIn_side i b z⟩
      · exact ⟨false, (connectedComponentIn_eq hx).symm⟩
    filter_upwards [mem_nhdsWithin_iff_eventually.1
      (connectedComponentIn_cut_mem_nhdsWithin hM hc)] with y hy hyU
    rcases hyU with hyc | hyK
    · exact sideBall_subset_mergedBall b (hb ▸ hy hyc)
    · exact Or.inl (Or.inr hyK)
  · simp only [cut, mem_ofPred_eq, not_forall, not_not] at hc
    obtain ⟨l, p, hp, rfl⟩ := hc
    obtain rfl : l = i := by
      rcases mergedBall_subset hx with h | h
      · exact absurd hp ((slab_mem_cut_iff l p).1 h)
      · by_contra hne
        exact disjoint_left.1 (D.disjoint_range hne) ⟨p, rfl⟩ (image_subset_range _ _ h)
    rw [← (D.isOpenEmbedding_slab l).map_nhds_eq, eventually_map]
    filter_upwards [continuous_snd.continuousAt.eventually (isOpen_Ioo.mem_nhds hp)] with q hq _
    exact Or.inl (Or.inr ⟨q, ⟨mem_univ _, Ioo_subset_Icc_self hq⟩, rfl⟩)

/-- The merged ball is a component of the larger cut. -/
theorem connectedComponentIn_eq_mergedBall {x : X} (hx : x ∈ D.mergedBall i) :
    connectedComponentIn (D.cut ∪ D.closedSlab i) x = D.mergedBall i := by
  refine connectedComponentIn_eq_piece mergedBall_subset isPreconnected_mergedBall ?_
    (fun y hy => mergedBall_mem_nhdsWithin hM hy) hx
  have hball : ∀ b, IsClosed (D.sideBall i b) := fun b =>
    (isBallPair_component hM (range_side_subset_cut (D := D) i b ⟨0, rfl⟩)).isClosed
  exact ((hball true).union (isCompact_image_slab i isCompact_Icc).isClosed).union (hball false)

/-- A ball off the merged ball is kept. -/
theorem connectedComponentIn_eq_of_notMem {x : X} (hx : x ∈ D.cut)
    (hx' : x ∉ D.mergedBall i) :
    connectedComponentIn (D.cut ∪ D.closedSlab i) x = connectedComponentIn D.cut x := by
  refine Subset.antisymm ?_ (connectedComponentIn_mono x subset_union_left)
  refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn (Or.inl hx)) fun y hy => ?_
  refine (connectedComponentIn_subset _ _ hy).resolve_right fun hyK => hx' ?_
  rw [← connectedComponentIn_eq_mergedBall hM (Or.inl (Or.inr hyK)),
    ← connectedComponentIn_eq hy]
  exact mem_connectedComponentIn (Or.inl hx)

omit hM in
/-- Near a point the faces of the larger cut are the same. -/
theorem mem_nhdsWithin_erase {x : X} (hx : x ∈ P ∩ (D.cut ∪ D.closedSlab i)) :
    connectedComponentIn (P ∩ (D.cut ∪ D.closedSlab i)) x ∈
      𝓝[P ∩ (D.cut ∪ D.closedSlab i)] x := by
  set Q := P ∩ (D.cut ∪ D.closedSlab i)
  suffices h : ∀ᶠ y in 𝓝 x, y ∈ Q → connectedComponentIn Q y = connectedComponentIn Q x by
    refine mem_nhdsWithin_iff_eventually.2 ?_
    filter_upwards [h] with y hy hyQ
    exact hy hyQ ▸ mem_connectedComponentIn hyQ
  have hface : ∀ u v, u ∈ P ∩ D.cut → v ∈ P ∩ D.cut → D.face u = D.face v →
      connectedComponentIn Q u = connectedComponentIn Q v := fun u v hu hv e =>
    (connectedComponentIn_eq (connectedComponentIn_mono v
      (inter_subset_inter_right _ subset_union_left)
      (show u ∈ D.face v from e ▸ mem_connectedComponentIn hu))).symm
  by_cases hc : x ∈ D.cut
  · filter_upwards [eventually_meets_iff ⟨hx.1, hc⟩] with y hy hyQ
    rcases (hy hyQ.1 _).2 rfl with ⟨hyc, e⟩ | ⟨l, z, t, ht, rfl, e⟩
    · exact hface y x ⟨hyQ.1, hyc⟩ ⟨hx.1, hc⟩ e
    · obtain rfl : l = i := by
        by_contra hne
        exact disjoint_left.1 (D.disjoint_range hne) ⟨(z, t), rfl⟩
          (image_subset_range _ _ (hyQ.2.resolve_left fun h => (slab_mem_cut_iff l _).1 h ht))
      have hz : z ∈ D.edges l := (D.slab_mem_iff l (z, t)).1 hyQ.1
      rw [connectedComponentIn_slab hz (Ioo_subset_Icc_self ht) (decide (0 ≤ t))]
      exact hface _ x (side_mem _ hz) ⟨hx.1, hc⟩ e
  · obtain ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩ := hx.2.resolve_left hc
    have hz : z ∈ D.edges i := (D.slab_mem_iff i (z, t)).1 hx.1
    have ht' : t ∈ Ioo (-1 : ℝ) 1 := by
      by_contra h
      exact hc ((slab_mem_cut_iff i _).2 h)
    rw [← (D.isOpenEmbedding_slab i).map_nhds_eq, eventually_map]
    filter_upwards [continuous_snd.continuousAt.eventually (isOpen_Ioo.mem_nhds ht'),
      continuous_fst.continuousAt.eventually (eventually_face_side_eq true hz)] with q hq hqf hqQ
    have hw : q.1 ∈ D.edges i := (D.slab_mem_iff i q).1 hqQ.1
    rw [connectedComponentIn_slab hw (Ioo_subset_Icc_self hq) true,
      connectedComponentIn_slab hz ht true]
    exact hface _ _ (side_mem _ hw) (side_mem _ hz) (hqf hw)

/-- The system without the disc of a bump. -/
def erase (D : DiscSystem P (m + 1)) (hM : IsTopologicalManifold 3 X) {i : Fin (m + 1)} {c : Bool}
    (hi : D.IsBump i c) :
    DiscSystem P m where
  slab l := D.slab (i.succAbove l)
  sides l := D.sides (i.succAbove l)
  isOpenEmbedding_slab l := D.isOpenEmbedding_slab _
  disjoint_range := fun l l' h =>
    D.disjoint_range fun e => h (Fin.succAbove_right_injective e)
  slab_mem_boundary_iff l := D.slab_mem_boundary_iff _
  slab_mem_iff l := D.slab_mem_iff _
  nonempty_homeomorph_ball x hx := by
    rw [setOf_forall_succAbove_eq]
    have hx' : x ∈ D.cut ∪ D.closedSlab i := (setOf_forall_succAbove_eq D i).subset hx
    by_cases h : x ∈ D.mergedBall i
    · rw [connectedComponentIn_eq_mergedBall hM h]
      exact hi.nonempty_homeomorph_mergedBall hM
    · have hc : x ∈ D.cut := hx'.resolve_right fun hK => h (Or.inl (Or.inr hK))
      rw [connectedComponentIn_eq_of_notMem hM hc h]
      exact D.nonempty_homeomorph_ball x hc
  face_mem_nhdsWithin x hx hx' := by
    rw [setOf_forall_succAbove_eq]
    exact mem_nhdsWithin_erase ⟨hx, (setOf_forall_succAbove_eq D i).subset hx'⟩

/-- The cut of the smaller system. -/
theorem cut_erase (hi : D.IsBump i c) : (D.erase hM hi).cut = D.cut ∪ D.closedSlab i :=
  setOf_forall_succAbove_eq D i

/-- A ball beside another disc that is not the ball beyond the bump is kept. -/
theorem IsBump.sideBall_erase_of_notMem (hi : D.IsBump i c) {l : Fin m} {b : Bool}
    (h : D.sideBall (i.succAbove l) b ≠ D.sideBall i (!c)) :
    (D.erase hM hi).sideBall l b = D.sideBall (i.succAbove l) b := by
  refine Eq.trans ?_ (connectedComponentIn_eq_of_notMem hM (i := i)
    (range_side_subset_cut (i.succAbove l) b ⟨0, rfl⟩) ?_)
  · rw [sideBall, cut_erase]
    rfl
  have hball : ∀ b', D.side (i.succAbove l) b 0 ∉ D.sideBall i b' := fun b' h' => by
    rcases Bool.eq_or_eq_not b' c with rfl | rfl
    exacts [Fin.succAbove_ne i l (congrArg Prod.fst (hi _ _ _ h')),
      h (connectedComponentIn_eq h').symm]
  rintro ((h' | ⟨p, -, hp⟩) | h')
  · exact hball true h'
  · exact disjoint_left.1 (D.disjoint_range (Fin.succAbove_ne i l)) ⟨_, rfl⟩ ⟨p, hp⟩
  · exact hball false h'

/-- Sides in one ball stay in one ball. -/
theorem IsBump.sideBall_erase_eq_of_eq (hi : D.IsBump i c) {l l' : Fin m} {b b' : Bool}
    (h : D.sideBall (i.succAbove l) b = D.sideBall (i.succAbove l') b') :
    (D.erase hM hi).sideBall l b = (D.erase hM hi).sideBall l' b' := by
  refine (connectedComponentIn_eq ?_).symm
  rw [cut_erase]
  refine connectedComponentIn_mono _ subset_union_left ?_
  show D.side (i.succAbove l) b 0 ∈ D.sideBall (i.succAbove l') b'
  rw [← h]
  exact side_mem_sideBall _ b 0

open scoped Classical in
/-- The faces of the smaller system outside the bump are those of the larger, when the edges of
the bump have different faces. -/
theorem IsBump.face_erase_eq_iff (hi : D.IsBump i c)
    (hinj : ∀ z ∈ D.edges i, ∀ z' ∈ D.edges i,
      D.face (D.side i c z) = D.face (D.side i c z') → z' ∈ connectedComponentIn (D.edges i) z)
    {x y : X} (hx : x ∈ P ∩ D.cut) (hy : y ∈ P ∩ D.cut) (hxB : x ∉ D.sideBall i c)
    (hyB : y ∉ D.sideBall i c) :
    (D.erase hM hi).face x = (D.erase hM hi).face y ↔ D.face x = D.face y := by
  set Q := P ∩ (D.cut ∪ D.closedSlab i)
  have hQ : P ∩ D.cut ⊆ Q := inter_subset_inter_right _ subset_union_left
  rw [face, face, cut_erase]
  refine ⟨fun e => ?_, fun e => (connectedComponentIn_eq (connectedComponentIn_mono y hQ
    (show x ∈ D.face y from e ▸ mem_connectedComponentIn hx))).symm⟩
  -- the faces counted as the face of `x`
  let R : Set X → Prop := fun F => F = D.face x ∨
    ∃ w ∈ D.edges i, D.face (D.side i c w) = F ∧ D.face (D.side i (!c) w) = D.face x
  have hbump : ∀ {u w}, u ∈ P ∩ D.cut → D.face (D.side i c w) = D.face u → w ∈ D.edges i →
      u ∈ D.sideBall i c := fun {u w} hu e' hw => by
    rw [← connectedComponentIn_side i c w]
    exact connectedComponentIn_mono _ inter_subset_right
      (show u ∈ D.face (D.side i c w) from e' ▸ mem_connectedComponentIn hu)
  have hR : ∀ {u}, u ∈ P ∩ D.cut → u ∉ D.sideBall i c → (R (D.face u) ↔ D.face u = D.face x) :=
    fun {u} hu huB => ⟨fun h => h.resolve_right fun ⟨w, hw, e', _⟩ => huB (hbump hu e' hw),
      Or.inl⟩
  have hcross : ∀ w ∈ D.edges i, ∀ b, R (D.face (D.side i b w)) ↔
      D.face (D.side i (!c) w) = D.face x := by
    intro w hw b
    rcases Bool.eq_or_eq_not b c with rfl | rfl
    · refine ⟨?_, fun h => Or.inr ⟨w, hw, rfl, h⟩⟩
      rintro (h | ⟨w', hw', h, h'⟩)
      · exact absurd (hbump hx h hw) hxB
      · rw [← h']
        exact face_side_eq _ hw' (hinj w' hw' w hw h)
    · exact hR (side_mem _ hw) (hi.side_notMem_sideBall w)
  let p : X → Prop := fun u => ∃ F, D.Meets u F ∧ R F
  have hp : ∀ {u}, u ∈ D.cut → (p u ↔ R (D.face u)) := fun {u} hu =>
    ⟨fun ⟨F, h, hF⟩ => (meets_iff_of_mem_cut hu).1 h ▸ hF,
      fun h => ⟨_, (meets_iff_of_mem_cut hu).2 rfl, h⟩⟩
  have hloc : IsLocallyConstant fun u : Q => p u := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun ⟨u, hu⟩ => ?_
    suffices h : ∀ᶠ v in 𝓝 u, v ∈ Q → (p v ↔ p u) by
      filter_upwards [continuous_subtype_val.continuousAt.eventually h] with v hv
      exact propext (hv v.2)
    by_cases hc : u ∈ D.cut
    · filter_upwards [eventually_meets_iff ⟨hu.1, hc⟩] with v hv hvQ
      rw [hp hc]
      exact ⟨fun ⟨F, h, hF⟩ => ((hv hvQ.1 F).1 h).symm ▸ hF,
        fun h => ⟨_, (hv hvQ.1 _).2 rfl, h⟩⟩
    · obtain ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩ := hu.2.resolve_left hc
      have hz : z ∈ D.edges i := (D.slab_mem_iff i (z, t)).1 hu.1
      have ht' : t ∈ Ioo (-1 : ℝ) 1 := by
        by_contra h
        exact hc ((slab_mem_cut_iff i _).2 h)
      have hslab : ∀ w ∈ D.edges i, ∀ s ∈ Ioo (-1 : ℝ) 1,
          (p (D.slab i (w, s)) ↔ D.face (D.side i (!c) w) = D.face x) := fun w hw s hs =>
        ⟨fun ⟨F, h, hF⟩ => (hcross w hw _).1 ((meets_slab_iff hs).1 h ▸ hF),
          fun h => ⟨_, (meets_slab_iff hs).2 rfl, (hcross w hw _).2 h⟩⟩
      rw [← (D.isOpenEmbedding_slab i).map_nhds_eq, eventually_map]
      filter_upwards [continuous_snd.continuousAt.eventually (isOpen_Ioo.mem_nhds ht'),
        continuous_fst.continuousAt.eventually (eventually_face_side_eq (!c) hz)]
        with q hq hqf hqQ
      have hw : q.1 ∈ D.edges i := (D.slab_mem_iff i q).1 hqQ.1
      rw [hslab q.1 hw q.2 hq, hslab z hz t ht', hqf hw]
  have : PreconnectedSpace (connectedComponentIn Q y) :=
    Subtype.preconnectedSpace isPreconnected_connectedComponentIn
  have hconst := (hloc.comp_continuous (continuous_inclusion
    (connectedComponentIn_subset Q y))).apply_eq_of_isPreconnected isPreconnected_univ
    (mem_univ ⟨y, mem_connectedComponentIn (hQ hy)⟩)
    (mem_univ ⟨x, e ▸ mem_connectedComponentIn (hQ hx)⟩)
  exact ((hR hy hyB).1 ((hp hy.2).1 (hconst.mpr ((hp hx.2).2 (Or.inl rfl))))).symm

end

end SkeinStructure.Guts.DiscSystem

end
