/-
Thinner slabs keep two sides in every ball and the realisation of the chords.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Crossing
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realises
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.TwoSides
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Vertical.Thin

/-!
# Thin slabs and realisation

The homeomorphism that stretches thin slabs carries the faces beside the edges of the thin system
to those of the system, so that the two systems have the same chords, partners and cylinders.  The
balls only grow, by the shells of the slabs, where a normal fibred submanifold is a product.

## Main results

* `SkeinStructure.Guts.DiscSystem.HasTwoSides.thin`.
* `SkeinStructure.Guts.Realises.thin`.
-/

open Set Topology Metric

noncomputable section

namespace SkeinStructure.Guts

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X] {P : Set X} {m : ℕ}
  {D : DiscSystem P m} {ε : ℝ}

namespace DiscSystem

/-- The stretching homeomorphism carries the thin sides to the sides and the thin balls to the
balls, keeping `P`. -/
theorem exists_homeomorph_thin_side (D : DiscSystem P m) (h0 : 0 < ε) (h1 : ε < 1) :
    ∃ h : X ≃ₜ X, h '' P = P ∧ h '' (D.thin h0 h1).cut = D.cut ∧
      ∀ i b z, h ((D.thin h0 h1).side i b z) = D.side i b z := by
  obtain ⟨h, hP, hkey, hcut⟩ := D.exists_homeomorph_thin h0 h1
  refine ⟨h, hP, by rw [D.thin_cut h0 h1, hcut], fun i b z => ?_⟩
  rw [thin_side, hkey]
  refine congrArg (D.slab i) (Prod.ext rfl ?_)
  obtain ⟨he1, he2⟩ := stretch_width h0 h1
  cases b <;> simp [height, he1, he2]

/-- Thinner slabs keep two sides in every ball. -/
theorem HasTwoSides.thin (h2 : D.HasTwoSides) (h0 : 0 < ε) (h1 : ε < 1) :
    (D.thin h0 h1).HasTwoSides := by
  intro i b
  obtain ⟨i', b', hne, hz⟩ := h2 i b
  refine ⟨i', b', hne, fun z z' => ?_⟩
  obtain ⟨h, -, hcut, hside⟩ := D.exists_homeomorph_thin_side h0 h1
  rw [← h.injective.mem_set_image, h.image_connectedComponentIn (side_mem_cut _ _ _), hcut, hside,
    hside]
  exact hz z z'

/-- Edges have one face in the thin system exactly when they have one in the system. -/
theorem thin_edgeFace_eq_iff (h0 : 0 < ε) (h1 : ε < 1) {i i' : Fin m} {b b' : Bool}
    {j : Fin (D.sides i)} {j' : Fin (D.sides i')} :
    (D.thin h0 h1).edgeFace i b j = (D.thin h0 h1).edgeFace i' b' j' ↔
      D.edgeFace i b j = D.edgeFace i' b' j' := by
  obtain ⟨h, hP, hcut, hside⟩ := D.exists_homeomorph_thin_side h0 h1
  have key : ∀ (i : Fin m) (b : Bool) (j : Fin (D.sides i)),
      h '' (D.thin h0 h1).edgeFace i b j = D.edgeFace i b j := fun i b j => by
    have hmem : (D.thin h0 h1).side i b (D.edgePoint i j) ∈ P ∩ (D.thin h0 h1).cut :=
      (D.thin h0 h1).side_mem b (edgePoint_mem_edges D i j)
    show h '' connectedComponentIn _ ((D.thin h0 h1).side i b (D.edgePoint i j)) = _
    rw [h.image_connectedComponentIn hmem, image_inter h.injective, hP, hcut, hside]
    rfl
  rw [← key, ← key, h.injective.image_injective.eq_iff]

/-- A chord of the system as one of the thin system. -/
def Chord.thin (c : D.Chord) (h0 : 0 < ε) (h1 : ε < 1) : (D.thin h0 h1).Chord :=
  ⟨c.disc, c.fst, c.snd, c.ne⟩

/-- The chords of the thin system are those of the system. -/
theorem Chord.surjective_thin (h0 : 0 < ε) (h1 : ε < 1) :
    Function.Surjective fun c : D.Chord => c.thin h0 h1 :=
  fun c => ⟨⟨c.disc, c.fst, c.snd, c.ne⟩, rfl⟩

/-- Chords are partners in the thin system exactly when they are in the system. -/
theorem partner_thin_iff (h0 : 0 < ε) (h1 : ε < 1) {c d : D.Chord} {b b' : Bool} :
    Partner (c.thin h0 h1) b (d.thin h0 h1) b' ↔ Partner c b d b' :=
  and_congr Iff.rfl (and_congr (thin_edgeFace_eq_iff h0 h1) (thin_edgeFace_eq_iff h0 h1))

/-- The greatest sets of chords agree. -/
theorem thin_mem_chords_iff (h0 : 0 < ε) (h1 : ε < 1) {c : D.Chord} :
    c.thin h0 h1 ∈ (D.thin h0 h1).chords ↔ c ∈ D.chords := by
  constructor
  · intro hc
    refine IsPartnerClosed.subset_chords
      (S := {d : D.Chord | d.thin h0 h1 ∈ (D.thin h0 h1).chords}) (fun d hd b => ?_) hc
    obtain ⟨d', hd', b', h⟩ := isPartnerClosed_chords _ hd b
    obtain ⟨e, rfl⟩ := Chord.surjective_thin h0 h1 d'
    exact ⟨e, hd', b', (partner_thin_iff h0 h1).1 h⟩
  · intro hc
    refine IsPartnerClosed.subset_chords ?_
      (mem_image_of_mem (fun d : D.Chord => d.thin h0 h1) hc)
    rintro _ ⟨d, hd, rfl⟩ b
    obtain ⟨e, he, b', h⟩ := isPartnerClosed_chords d hd b
    exact ⟨_, mem_image_of_mem _ he, b', (partner_thin_iff h0 h1).2 h⟩

/-- Joined chords are joined in the thin system. -/
theorem Joined.thin {c d : D.Chord} (h : D.Joined c d) (h0 : 0 < ε) (h1 : ε < 1) :
    (D.thin h0 h1).Joined (c.thin h0 h1) (d.thin h0 h1) := by
  induction h with
  | rel x y h =>
    refine Relation.EqvGen.rel _ _
      ⟨(thin_mem_chords_iff h0 h1).2 h.1, (thin_mem_chords_iff h0 h1).2 h.2.1, ?_⟩
    rcases h.2.2 with rfl | ⟨b, b', hp⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨b, b', (partner_thin_iff h0 h1).2 hp⟩
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'

/-- The sides of partners agree. -/
theorem thin_partners (h0 : 0 < ε) (h1 : ε < 1) (c : D.Chord) (b : Bool) :
    partners (c.thin h0 h1) b = partners c b := by
  ext w
  constructor
  · rintro ⟨d, hd, hp, hw⟩
    obtain ⟨e, rfl⟩ := Chord.surjective_thin h0 h1 d
    exact ⟨e, (thin_mem_chords_iff h0 h1).1 hd, (partner_thin_iff h0 h1).1 hp, hw⟩
  · rintro ⟨d, hd, hp, hw⟩
    exact ⟨_, (thin_mem_chords_iff h0 h1).2 hd, (partner_thin_iff h0 h1).2 hp, hw⟩

/-- The lifts agree, so the polygons do. -/
theorem thin_polygon (h0 : 0 < ε) (h1 : ε < 1) (γ : ℤ → Fin m × Bool) (n : ℤ) :
    (D.thin h0 h1).polygon γ n = D.polygon γ n := by
  ext j
  exact exists_congr fun e => and_congr_left' (forall_congr' fun k => thin_edgeFace_eq_iff h0 h1)

/-- The sections on the middle discs agree. -/
theorem thin_middleTrace (h0 : 0 < ε) (h1 : ε < 1) (C : Set X) (i : Fin m) :
    (D.thin h0 h1).middleTrace C i = D.middleTrace C i := by
  ext z
  simp [middleTrace, DiscSystem.thin]

/-- The edges met by the sections agree. -/
theorem thin_meetingEdges (h0 : 0 < ε) (h1 : ε < 1) (C : Set X) (i : Fin m)
    (z : closedBall (0 : ℂ) 1) : (D.thin h0 h1).meetingEdges C i z = D.meetingEdges C i z := by
  ext j
  simp only [meetingEdges, mem_ofPred_eq, thin_middleTrace]
  rfl

/-- A thin side over the section is in the thin region of the side. -/
theorem IsNormalFibred.thin_region_side_eq {C : Set X} (hC : D.IsNormalFibred C) (h0 : 0 < ε)
    (h1 : ε < 1) (i : Fin m) (b : Bool) {z : closedBall (0 : ℂ) 1}
    (hz : z ∈ D.middleTrace C i) :
    (D.thin h0 h1).region C ((D.thin h0 h1).side i b z) =
      (D.thin h0 h1).region C (D.side i b z) := by
  have hseg : IsPreconnected ((fun s : ℝ => D.slab i (z, s * height b)) '' Icc ε 1) :=
    isPreconnected_Icc.image _
      ((D.isOpenEmbedding_slab i).continuous.comp (by fun_prop)).continuousOn
  have hone : D.side i b z ∈ (fun s : ℝ => D.slab i (z, s * height b)) '' Icc ε 1 :=
    ⟨1, ⟨h1.le, le_rfl⟩, by simp [side]⟩
  refine (connectedComponentIn_eq
    (hseg.subset_connectedComponentIn ⟨ε, ⟨le_rfl, h1.le⟩, rfl⟩ ?_ hone) :)
  rintro _ ⟨s, hs, rfl⟩
  have hb : |height b| = 1 := by cases b <;> simp [height]
  refine ⟨(hC.slab_mem_iff i z _ ?_).2 hz, ?_⟩
  · rw [abs_mul, hb, mul_one, abs_of_pos (h0.trans_le hs.1)]
    exact hs.2
  · rw [D.thin_cut h0 h1]
    rintro i' ⟨⟨z', t⟩, ht, e⟩
    obtain rfl : i' = i := by
      by_contra hne
      exact disjoint_left.1 (D.disjoint_range hne) ⟨_, e⟩ ⟨_, rfl⟩
    have : t = s * height b := congrArg Prod.snd ((D.isOpenEmbedding_slab i').injective e)
    cases b <;> simp only [height, Bool.false_eq_true, if_false, if_true, mem_ofPred_eq,
      mem_Ioo] at this ht <;> linarith [hs.1]

end DiscSystem

open DiscSystem

/-- **Thinner slabs keep the realisation of the chords.** -/
theorem Realises.thin {C : Set X} (hC : D.IsNormalFibred C) (hr : Realises D C) (h0 : 0 < ε)
    (h1 : ε < 1) : Realises (D.thin h0 h1) C := by
  obtain ⟨a, ha, hswap, hgap, hpart, hcyl⟩ := hr
  have hmem : ∀ c ∈ D.chords, a c ∈ D.middleTrace C c.disc := fun c hc =>
    connectedComponentIn_nonempty_iff.1 ((ha c hc).1.mono inter_subset_left)
  have hsub : D.cut ⊆ (D.thin h0 h1).cut := by
    rw [D.thin_cut h0 h1]
    intro y hy i hi
    obtain ⟨p, hp, rfl⟩ := hi
    exact hy i ⟨p, Ioo_subset_Ioo (by linarith : (-1 : ℝ) ≤ -ε) h1.le hp, rfl⟩
  have hregion : ∀ (i i' : Fin m) (b b' : Bool) (z z' : closedBall (0 : ℂ) 1),
      z ∈ D.middleTrace C i → z' ∈ D.middleTrace C i' →
      D.side i' b' z' ∈ D.region C (D.side i b z) →
      (D.thin h0 h1).side i' b' z' ∈ (D.thin h0 h1).region C ((D.thin h0 h1).side i b z) := by
    intro i i' b b' z z' hz hz' h
    rw [hC.thin_region_side_eq h0 h1 i b hz, region, connectedComponentIn_eq
      (connectedComponentIn_mono _ (inter_subset_inter_right _ hsub) h)]
    change _ ∈ (D.thin h0 h1).region C (D.side i' b' z')
    rw [← hC.thin_region_side_eq h0 h1 i' b' hz']
    refine mem_connectedComponentIn ⟨(hC.slab_mem_iff i' z' _ ?_).2 hz', side_mem_cut _ _ _⟩
    cases b' <;> simp [height, abs_of_pos h0, h1.le]
  let a' : (D.thin h0 h1).Chord → closedBall (0 : ℂ) 1 := fun c => a ⟨c.disc, c.fst, c.snd, c.ne⟩
  refine ⟨a', fun c hc => ?_, fun c hc => ?_, fun c hc he => ?_, fun c hc d hd b b' hp => ?_,
    fun γ hγ => ?_⟩
  · obtain ⟨c, rfl⟩ := Chord.surjective_thin h0 h1 c
    simp only [thin_meetingEdges]
    exact ha c ((thin_mem_chords_iff h0 h1).1 hc)
  · obtain ⟨c, rfl⟩ := Chord.surjective_thin h0 h1 c
    rw [thin_middleTrace]
    exact hswap c ((thin_mem_chords_iff h0 h1).1 hc)
  · obtain ⟨c, rfl⟩ := Chord.surjective_thin h0 h1 c
    rw [thin_middleTrace]
    exact hgap c ((thin_mem_chords_iff h0 h1).1 hc) he
  · obtain ⟨c, rfl⟩ := Chord.surjective_thin h0 h1 c
    obtain ⟨d, rfl⟩ := Chord.surjective_thin h0 h1 d
    have hc' := (thin_mem_chords_iff h0 h1).1 hc
    have hd' := (thin_mem_chords_iff h0 h1).1 hd
    exact hregion _ _ _ _ _ _ (hmem c hc') (hmem d hd')
      (hpart c hc' d hd' b b' ((partner_thin_iff h0 h1).1 hp))
  have hγ' : D.IsCylinder γ := ⟨hγ.1, thin_polygon (D := D) h0 h1 γ 0 ▸ hγ.2⟩
  obtain ⟨z, hz, hzr, hzc⟩ := hcyl γ hγ'
  have hne : (D.polygon γ 0).Nonempty := nonempty_of_ncard_ne_zero (by linarith [hγ'.2])
  obtain ⟨j, e, he, -⟩ := hne
  have hzmem : ∀ n, z n ∈ D.middleTrace C (γ n).1 := fun n =>
    connectedComponentIn_nonempty_iff.1 ((hz n ⟨e, he, rfl⟩).mono inter_subset_left)
  refine ⟨z, fun n => ?_, fun n => hregion _ _ _ _ _ _ (hzmem n) (hzmem (n + 1)) (hzr n),
    fun n j hj k hk hjk hc hsing => ?_⟩
  · rw [thin_meetingEdges, thin_polygon]
    exact hz n
  · rw [thin_polygon] at hj hk
    rw [thin_middleTrace]
    refine hzc n j hj k hk hjk ((thin_mem_chords_iff h0 h1).1 hc) fun d hd b => ?_
    rw [← thin_partners h0 h1]
    exact hsing (d.thin h0 h1) (DiscSystem.Joined.thin hd h0 h1) b

end SkeinStructure.Guts

end
