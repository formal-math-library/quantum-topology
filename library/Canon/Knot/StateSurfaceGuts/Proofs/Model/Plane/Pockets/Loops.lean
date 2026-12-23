/-
Loops whose excursions below a planar split stay under one white face.
-/
import Canon.Knot.StateSurface.Proofs.FibrePushCore

/-!
# Loops with a label below the white points

In a planar split a loop which crosses only where the points below carry the label of the white
face, with a label that is locally constant along the loop, is null-homotopic: each excursion to
the lower side comes back through the face by which it left, and both sides are simply connected.

## Main results

* `SkeinStructure.StateSurface.PlanarSplit.mk_eq_refl_of_label`
-/

open Set Filter Topology
open Path.Homotopic.Quotient renaming mk → pathClass
open FramedCover (between mk_eq_of_range_subset)

noncomputable section

namespace SkeinStructure.StateSurface.PlanarSplit

variable {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X] {T : PlanarSplit X} {u : X}
  {κ : Type*} {Z : Set X} {ℓ ν : X → κ}

/-- A point of the lower side below a white point of `Z` with its label. -/
def IsLabelled (T : PlanarSplit X) (Z : Set X) (ℓ ν : X → κ) (x : X) : Prop :=
  ∃ q : T.white, (q : X) ∈ Z ∧ ν q = ℓ x ∧ x ∈ below q.2

/-- A loop in an open set `Z`, on whose lower part a label is locally constant and near each white
point of which it is that of the point, is null-homotopic, when white points with one label lie in
one face. -/
theorem mk_eq_refl_of_label (hu : u ∈ T.upper) (hZ : IsOpen Z)
    (hℓ : ∀ x ∈ Z ∩ T.lower, ∀ᶠ y in 𝓝 x, ℓ y = ℓ x)
    (hnear : ∀ q ∈ Z ∩ T.white, ∀ᶠ y in 𝓝 q, y ∈ T.lower → ℓ y = ν q)
    (hν : ∀ q ∈ Z ∩ T.white, ∀ q' ∈ Z ∩ T.white, ν q = ν q' →
      q' ∈ connectedComponentIn T.white q)
    {z : X} (γ : Path z z) (hγ : ∀ t, γ t ∈ Z) :
    pathClass γ = Path.Homotopic.Quotient.refl z := by
  classical
  -- a lower neighbour in the same piece with the same label is labelled with it
  have hsame : ∀ x ∈ Z ∩ T.lower, ∀ᶠ y in 𝓝 x,
      y ∈ Z ∩ T.lower ∧ (T.IsLabelled Z ℓ ν y ↔ T.IsLabelled Z ℓ ν x) := fun x hx => by
    filter_upwards [hℓ x hx, (hZ.inter T.isOpen_lower).mem_nhds hx,
      T.isOpen_lower.connectedComponentIn.mem_nhds (mem_connectedComponentIn hx.2)] with y hy hZy hc
    refine ⟨hZy, ⟨fun ⟨q, h1, h2, h3⟩ => ⟨q, h1, h2.trans hy, ?_⟩,
      fun ⟨q, h1, h2, h3⟩ => ⟨q, h1, h2.trans hy.symm, ?_⟩⟩⟩
    · rw [← component_eq q.2 h3, ← connectedComponentIn_eq hc]
      exact mem_connectedComponentIn hx.2
    · rw [← component_eq q.2 h3]
      exact hc
  -- the neighbourhoods of the white points
  have hN : ∀ q (hq : q ∈ Z ∩ T.white), ∃ V, IsOpen V ∧ q ∈ V ∧ V ⊆ Z ∧ V ⊆ box hq.2 ∧
      ∀ y ∈ V ∩ T.lower, ℓ y = ν q ∧ T.IsLabelled Z ℓ ν y := fun q hq => by
    obtain ⟨V, hV, hVo, hqV⟩ := mem_nhds_iff.1 (Filter.inter_mem (hnear q hq)
      ((hZ.inter (box_spec hq.2).1).mem_nhds ⟨hq.1, (box_spec hq.2).2.1⟩))
    refine ⟨V, hVo, hqV, fun y hy => (hV hy).2.1, fun y hy => (hV hy).2.2, fun y hy => ?_⟩
    have he : ℓ y = ν q := (hV hy.1).1 hy.2
    exact ⟨he, ⟨q, hq.2⟩, hq.1, he.symm, box_inter_lower_subset hq.2 ⟨(hV hy.1).2.2, hy.2⟩⟩
  choose V hVo hVmem hVZ hVbox hVlab using hN
  set S : Set X := {x | x ∈ Z ∩ T.lower ∧ T.IsLabelled Z ℓ ν x}
  set S' : Set X := {x | x ∈ Z ∩ T.lower ∧ ¬ T.IsLabelled Z ℓ ν x}
  have hSo : IsOpen S := isOpen_iff_mem_nhds.2 fun x hx => by
    filter_upwards [hsame x hx.1] with y hy
    exact ⟨hy.1, hy.2.2 hx.2⟩
  have hS'o : IsOpen S' := isOpen_iff_mem_nhds.2 fun x hx => by
    filter_upwards [hsame x hx.1] with y hy
    exact ⟨hy.1, mt hy.2.1 hx.2⟩
  by_cases hbad : ∃ t, γ t ∈ S'
  · -- an unlabelled point: the loop stays in its piece
    obtain ⟨t₀, ht₀⟩ := hbad
    have hAc : IsClosed (γ ⁻¹' S') := isOpen_compl_iff.1 <| isOpen_iff_mem_nhds.2 fun t ht => by
      by_cases hup : γ t ∈ T.upper
      · filter_upwards [(T.isOpen_upper.preimage γ.continuous).mem_nhds hup] with t' ht' h'
        exact disjoint_left.1 T.disjoint ht' h'.1.2
      by_cases hlo : γ t ∈ T.lower
      · filter_upwards [(hSo.preimage γ.continuous).mem_nhds
          (show γ t ∈ S from ⟨⟨hγ t, hlo⟩, not_not.1 fun h => ht ⟨⟨hγ t, hlo⟩, h⟩⟩)] with t' ht' h'
        exact h'.2 ht'.2
      have hw : γ t ∈ Z ∩ T.white := ⟨hγ t, fun h => h.elim hup hlo⟩
      filter_upwards [((hVo _ hw).preimage γ.continuous).mem_nhds (hVmem _ hw)] with t' ht' h'
      exact h'.2 (hVlab _ hw _ ⟨ht', h'.1.2⟩).2
    have hlow : range γ ⊆ T.lower := by
      rintro _ ⟨t, rfl⟩
      exact (eq_univ_iff_forall.1
        (IsClopen.eq_univ ⟨hAc, hS'o.preimage γ.continuous⟩ ⟨t₀, ht₀⟩) t).1.2
    have hz : z ∈ T.lower := hlow ⟨0, γ.source⟩
    rw [← Path.Homotopic.Quotient.mk_refl]
    exact mk_eq_of_range_subset (T.isSimplyConnected_lower z hz)
      ((isPreconnected_range γ.continuous).subset_connectedComponentIn ⟨0, γ.source⟩ hlow)
      (by simpa using mem_connectedComponentIn hz)
  -- classes to the labelled points
  have hface : ∀ {q q'} (hq : q ∈ Z ∩ T.white) (hq' : q' ∈ Z ∩ T.white), ν q = ν q' →
      below hq'.2 = below hq.2 ∧ ∀ v (c : Path.Homotopic.Quotient u v),
        IsCrossing hq'.2 c ↔ IsCrossing hq.2 c := fun {q q'} hq hq' h =>
    below_eq_and_isCrossing_iff_of_mem_component hu hq.2 hq'.2 (hν q hq q' hq' h)
  have hcr : ∀ x, x ∈ S → ∃ c : Path.Homotopic.Quotient u x,
      ∀ q (hq : q ∈ Z ∩ T.white), ν q = ℓ x → IsCrossing hq.2 c := fun x hx => by
    obtain ⟨q, hqZ, hql, hqb⟩ := hx.2
    obtain ⟨c, hc⟩ := exists_isCrossing q.2 hu hqb
    exact ⟨c, fun q' hq' h => ((hface ⟨hqZ, q.2⟩ hq' (hql.trans h.symm)).2 x c).2 hc⟩
  choose cr hcr using hcr
  have hup : ∀ x ∈ T.upper, ∃ α : Path u x, ∀ t, α t ∈ T.upper := fun x hx =>
    ⟨_, (T.isSimplyConnected_upper.isPathConnected.joinedIn u hu x hx).somePath_mem⟩
  choose up hup using hup
  let P := {q : X // q ∈ Z ∩ T.white}
  have hcorner : ∀ q : P, ∃ a, a ∈ box q.2.2 ∩ T.upper := fun q =>
    (box_spec q.2.2).2.2.2.1.nonempty
  choose corner hcorner using hcorner
  have hbx : ∀ (q : P), ∀ x ∈ box q.2.2, ∃ β : Path (corner q) x, ∀ t, β t ∈ box q.2.2 :=
    fun q x hx => ⟨_, ((box_spec q.2.2).2.2.1.isPathConnected.joinedIn _ (hcorner q).1 x
      hx).somePath_mem⟩
  choose bx hbx using hbx
  let W : Bool ⊕ P → Set X
    | .inl true => T.upper
    | .inl false => S
    | .inr q => V q.1 q.2
  let L : ∀ i x, x ∈ W i → Path.Homotopic.Quotient u x := fun
    | .inl true, x, hx => pathClass (up x hx)
    | .inl false, x, hx => cr x hx
    | .inr q, x, hx =>
      (pathClass (up _ (hcorner q).2)).trans (pathClass (bx q x (hVbox _ q.2 hx)))
  have hWo : ∀ i, IsOpen (W i) := by
    rintro ((_ | _) | q)
    exacts [hSo, T.isOpen_upper, hVo _ q.2]
  have hℓγ : ∀ {a b : X} (p : Path a b), range p ⊆ S → ℓ a = ℓ b := fun {a b} p hp => by
    have hS : IsPreconnected (range p) := isPreconnected_range p.continuous
    refine hS.induction₂' (fun x y => ℓ x = ℓ y) (fun x hx => ?_)
      (fun x y w _ _ _ h h' => h.trans h') ⟨0, p.source⟩ ⟨1, p.target⟩
    filter_upwards [nhdsWithin_le_nhds (hℓ x (hp hx).1)] with y hy
    exact ⟨hy.symm, hy⟩
  have hL : FramedCover.IsFrame W L := by
    rintro ((_ | _) | q) a b ha hb p hp
    · obtain ⟨q, hqZ, hql, hqb⟩ := (show a ∈ S from ha).2
      have hrange : range p ⊆ below q.2 := by
        rw [← component_eq q.2 hqb]
        exact (isPreconnected_range p.continuous).subset_connectedComponentIn ⟨0, p.source⟩
          fun y hy => (hp hy).1.2
      exact ((hcr a ha q ⟨hqZ, q.2⟩ hql).trans p hrange).eq
        (hcr b hb q ⟨hqZ, q.2⟩ (hql.trans (hℓγ p hp)))
    · show (pathClass _).trans _ = pathClass _
      rw [← Path.Homotopic.Quotient.mk_trans]
      refine mk_eq_of_range_subset T.isSimplyConnected_upper ?_ (range_subset_iff.2 (hup b hb))
      rw [Path.trans_range]
      exact union_subset (range_subset_iff.2 (hup a ha)) hp
    · show ((pathClass _).trans _).trans _ = (pathClass _).trans _
      rw [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.mk_trans]
      refine congrArg _ (mk_eq_of_range_subset (box_spec q.2.2).2.2.1 ?_
        (range_subset_iff.2 (hbx q b _)))
      rw [Path.trans_range]
      exact union_subset (range_subset_iff.2 (hbx q a _)) (hp.trans (hVbox _ q.2))
  have hboxUp : ∀ q x (hx : x ∈ W (.inr q)) (hxu : x ∈ T.upper),
      L (.inr q) x hx = L (.inl true) x hxu := fun q x hx hxu => by
    show (pathClass _).trans (pathClass _) = pathClass (up x hxu)
    rw [entry_eq q.2.2 (β' := Path.refl x) (hup _ _) (hbx q x _) (hup x hxu)
      fun t => hVbox _ q.2 hx, Path.Homotopic.Quotient.mk_refl,
      Path.Homotopic.Quotient.trans_refl]
  have hboxLow : ∀ q x (hx : x ∈ W (.inr q)) (hxl : x ∈ S),
      L (.inr q) x hx = L (.inl false) x hxl := fun q x hx hxl => by
    refine IsCrossing.eq (hp := q.2.2) ⟨_, x, up _ (hcorner q).2, bx q x (hVbox _ q.2 hx),
      Path.refl x, hup _ _, hbx q x _,
      fun t => box_inter_lower_subset q.2.2 ⟨hVbox _ q.2 hx, hxl.1.2⟩, ?_⟩
      (hcr x hxl q.1 q.2 (hVlab _ q.2 x ⟨hx, hxl.1.2⟩).1.symm)
    show (pathClass _).trans (pathClass _) = _
    rw [Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl]
  have heq : ∀ i j x (hi : x ∈ W i) (hj : x ∈ W j), L i x hi = L j x hj := by
    rintro ((_ | _) | q) ((_ | _) | q') x hi hj
    · rfl
    · exact (disjoint_left.1 T.disjoint hj (show x ∈ S from hi).1.2).elim
    · exact (hboxLow q' x hj hi).symm
    · exact (disjoint_left.1 T.disjoint hi (show x ∈ S from hj).1.2).elim
    · rfl
    · exact (hboxUp q' x hj hi).symm
    · exact hboxLow q x hi hj
    · exact hboxUp q x hi hj
    by_cases hxu : x ∈ T.upper
    · exact (hboxUp q x hi hxu).trans (hboxUp q' x hj hxu).symm
    by_cases hxl : x ∈ T.lower
    · have hxS : x ∈ S := ⟨⟨hVZ _ q.2 hi, hxl⟩, (hVlab _ q.2 x ⟨hi, hxl⟩).2⟩
      exact (hboxLow q x hi hxS).trans (hboxLow q' x hj hxS).symm
    obtain ⟨B, hBW, -, hxB, hBs, hBu, -⟩ := T.exists_box x (fun h => h.elim hxu hxl) _
      (((hVo _ q.2).inter (hVo _ q'.2)).mem_nhds ⟨hi, hj⟩)
    obtain ⟨a, ha⟩ := hBu.nonempty
    obtain ⟨p, hp⟩ := hBs.isPathConnected.joinedIn a ha.1 x hxB
    rw [← hL (.inr q) a x (hBW ha.1).1 hi p (range_subset_iff.2 fun t => (hBW (hp t)).1),
      ← hL (.inr q') a x (hBW ha.1).2 hj p (range_subset_iff.2 fun t => (hBW (hp t)).2)]
    exact congrArg (fun c => Path.Homotopic.Quotient.trans c (pathClass p))
      ((hboxUp q a (hBW ha.1).1 ha.2).trans (hboxUp q' a (hBW ha.1).2 ha.2).symm)
  push Not at hbad
  have hcov : ∀ t, ∃ i, γ t ∈ W i := fun t => by
    by_cases hxu : γ t ∈ T.upper
    · exact ⟨.inl true, hxu⟩
    by_cases hxl : γ t ∈ T.lower
    · exact ⟨.inl false, ⟨hγ t, hxl⟩, not_not.1 fun h => hbad t ⟨⟨hγ t, hxl⟩, h⟩⟩
    have hw : γ t ∈ Z ∩ T.white := ⟨hγ t, fun h => h.elim hxu hxl⟩
    exact ⟨.inr ⟨_, hw⟩, hVmem _ hw⟩
  obtain ⟨i, hi⟩ := hcov 0
  rw [γ.source] at hi
  have h1 := hL.between_mem hWo ⊥ (fun i j x hi hj => by
    rw [heq i j x hi hj, FramedCover.between_self]
    exact one_mem _) γ hcov hi hi
  rw [Subgroup.mem_bot] at h1
  have h2 := FramedCover.toPath_between_trans ((L i z hi).trans (pathClass γ)) (L i z hi)
  rw [h1] at h2
  have h3 : (L i z hi).trans (pathClass γ) = L i z hi := by
    rw [← h2]
    exact Path.Homotopic.Quotient.refl_trans _
  calc pathClass γ = (L i z hi).symm.trans ((L i z hi).trans (pathClass γ)) :=
        (Path.Homotopic.Quotient.symm_trans_trans _ _).symm
    _ = _ := by rw [h3, Path.Homotopic.Quotient.symm_trans]

end SkeinStructure.StateSurface.PlanarSplit
