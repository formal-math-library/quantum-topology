/-
Partners of the ends of gaps: strips and switches.
-/
import Canon.Bridge.Proofs.KneserMilnor.Count.Arcs
import Canon.Bridge.Proofs.KneserMilnor.Count.Position
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.StagePlain

/-!
# Strips and switches

Partners lie in one piece and on one sphere.  At a corner the crossings before two partners
correspond, and so the partners of the ends of a gap which turn at one corner end a gap.  A gap
whose ends turn at two different corners is a switch, and a side of a triangle has one at most.

* `KneserMilnor.IsSwitch`.
* `KneserMilnor.ncard_corner`, `KneserMilnor.gap_of_corner`, for one function.
* `KneserMilnor.isGap_or_isSwitch`: strips and switches.
* `KneserMilnor.notMem_segment_of_corners`, `KneserMilnor.switch_unique`.
-/

open Set Metric Filter Topology Geometry Canon Canon.Chartwise
open scoped Manifold ContDiff

noncomputable section

namespace KneserMilnor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {K : SimplicialComplex ℝ E} {φ : E → N} {h : N → ℝ} {a b a' b' p q r : E}

/-- A gap from `a` to `b` on the side from `p` to `q` of the triangle `s`, in this order, whose
ends have their partners on the two other sides. -/
def IsSwitch (K : SimplicialComplex ℝ E) (f : E → ℝ) (s : Finset E) (p q a b : E) : Prop :=
  p ≠ q ∧ ∃ r a' b', p ≠ r ∧ q ≠ r ∧ s = {p, q, r} ∧ IsGap K f a b ∧ a ∈ segment ℝ p q ∧
    b ∈ segment ℝ p q ∧ a ∈ segment ℝ p b ∧ ArePartners (fun _ => f) 1 s a a' ∧
    ArePartners (fun _ => f) 1 s b b' ∧ a' ∈ segment ℝ p r ∧ b' ∈ segment ℝ q r

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- A vertex set of three points written from another corner. -/
theorem triple_swap (p q r : E) : ({p, r, q} : Finset E) = {p, q, r} := by
  rw [Finset.pair_comm r q]

namespace IsPosition

omit [DecidableEq E] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- Partners are crossings. -/
theorem isCrossing_of_partners {s : Finset E} (hs : s ∈ K.faces)
    (hab : ArePartners (fun _ => h ∘ φ) 1 s a b) : IsCrossing K (h ∘ φ) b := by
  classical
  obtain ⟨p, hp', q, hq', hpq, hb⟩ := hab.2.2.2
  exact ⟨hab.eq_zero.2, {p, q}, K.down_closed hs (Finset.insert_subset hp'
    (Finset.singleton_subset_iff.2 hq')) (Finset.insert_nonempty _ _), Finset.card_pair hpq,
    by rwa [Finset.coe_pair, convexHull_pair]⟩

omit [DecidableEq E] in
/-- Partners are on one sphere. -/
theorem mem_sphere_of_partners (hp : IsPosition K φ h) {s : Finset E} (hs : s ∈ K.faces)
    (hab : ArePartners (fun _ => h ∘ φ) 1 s a b) :
    φ b ∈ connectedComponentIn {u | h u = 0} (φ a) := by
  have hsub := connectedComponentIn_subset
    ({z | (h ∘ φ) z = 0} ∩ convexHull ℝ (s : Set E)) a
  refine (isPreconnected_connectedComponentIn.image φ (hp.continuousOn_map.mono
    ((hsub.trans inter_subset_right).trans (K.convexHull_subset_space hs)))
    ).subset_connectedComponentIn (mem_image_of_mem φ
      (mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨b, hab.2.1⟩)))
    (by rintro _ ⟨z, hz, rfl⟩; exact (hsub hz).1) (mem_image_of_mem φ hab.2.1)

omit [DecidableEq E] in
/-- Partners are in one piece. -/
theorem piece_eq_of_partners (hp : IsPosition K φ h) {s : Finset E} (hs : s ∈ K.faces)
    (hab : ArePartners (fun _ => h ∘ φ) 1 s a b) : piece h (φ b) = piece h (φ a) :=
  (connectedComponentIn_eq (connectedComponentIn_mono (φ a)
    (fun u (hu : h u = 0) => hu.ge) (hp.mem_sphere_of_partners hs hab))).symm

end IsPosition

variable [FiniteDimensional ℝ E] {f : E → ℝ}

/-- Partners at a corner have before them as many zeros with a property kept by partners. -/
theorem ncard_corner (hf : IsTransverseTo K f) (hd : IsSmoothNear K f)
    (hN : HasNormalTrace K f) {Q : E → Prop}
    (hQ : ∀ x y, ArePartners (fun _ => f) 1 {p, q, r} x y → Q x → Q y)
    (hs : {p, q, r} ∈ K.faces) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (ha : a ∈ segment ℝ p q) (ha' : a' ∈ segment ℝ p r)
    (haa : ArePartners (fun _ => f) 1 {p, q, r} a a') :
    {z ∈ segment ℝ p a | f z = 0 ∧ Q z}.ncard =
      {z ∈ segment ℝ p a' | f z = 0 ∧ Q z}.ncard := by
  have hperm := triple_swap p q r
  have key : ∀ {q r a a' : E}, ({p, q, r} : Finset _) ∈ K.faces → p ≠ q → p ≠ r → q ≠ r →
      (∀ x y, ArePartners (fun _ => f) 1 {p, q, r} x y → Q x → Q y) →
      a ∈ segment ℝ p q → a' ∈ segment ℝ p r →
      ArePartners (fun _ => f) 1 {p, q, r} a a' →
      ∀ z ∈ {z ∈ segment ℝ p a | f z = 0 ∧ Q z},
      ∃ z' ∈ {z ∈ segment ℝ p a' | f z = 0 ∧ Q z},
        ArePartners (fun _ => f) 1 {p, q, r} z z' := by
    intro q r a a' hs hpq hpr hqr hQ ha ha' haa z hz
    rcases eq_or_ne z a with rfl | hne
    · exact ⟨a', ⟨right_mem_segment ℝ p a', haa.eq_zero.2, hQ _ _ haa hz.2.2⟩, haa⟩
    obtain ⟨z', hz', -⟩ := existsUnique_partner hf hd hs
      (Finset.card_eq_three.2 ⟨p, q, r, hpq, hpr, hqr, rfl⟩) (by simp) (by simp) hpq
      ⟨hz.2.1, (convex_segment p q).segment_subset (left_mem_segment ℝ p q) ha hz.1⟩
    exact ⟨z', ⟨(partner_between hf hd hN hs hpq hpr hqr ha hz.1 hne hz' haa
      ha').2.1, hz'.eq_zero.2, hQ _ _ hz' hz.2.2⟩, hz'⟩
  have hs' : {p, r, q} ∈ K.faces := hperm.symm ▸ hs
  choose f hf' using key hs hpq hpr hqr hQ ha ha' haa
  refine Set.ncard_congr f (fun z hz => (hf' z hz).1) (fun z w hz hw he => ?_) fun z' hz' => ?_
  · have hzr : f z hz ∈ segment ℝ p r :=
      (convex_segment p r).segment_subset (left_mem_segment ℝ p r) ha' (hf' z hz).1.1
    have := existsUnique_partner hf hd hs'
      (Finset.card_eq_three.2 ⟨p, r, q, hpr, hpq, hqr.symm, rfl⟩) (by simp) (by simp) hpr
      ⟨(hf' z hz).1.2.1, hzr⟩
    exact this.unique (hperm.symm ▸ (hf' z hz).2.symm) (he ▸ hperm.symm ▸ (hf' w hw).2.symm)
  · obtain ⟨z, hz, hzz⟩ := key hs' hpr hpq hqr.symm (hperm.symm ▸ hQ) ha' ha
      (hperm.symm ▸ haa.symm) z' hz'
    exact ⟨z, hz, (existsUnique_partner hf hd hs
      (Finset.card_eq_three.2 ⟨p, q, r, hpq, hpr, hqr, rfl⟩) (by simp) (by simp) hpq
      ⟨hz.2.1, (convex_segment p q).segment_subset (left_mem_segment ℝ p q) ha hz.1⟩).unique
      (hf' z hz).2 (hperm ▸ hzz.symm)⟩

/-- A gap whose later end turns at the first corner leads to a gap beside that corner. -/
theorem gap_of_corner (hf : IsTransverseTo K f) (hd : IsSmoothNear K f)
    (hN : HasNormalTrace K f) (hs : {p, q, r} ∈ K.faces) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) (hg : IsGap K f a b) (ha : a ∈ segment ℝ p q)
    (hb : b ∈ segment ℝ p q) (hab : a ∈ segment ℝ p b)
    (haa : ArePartners (fun _ => f) 1 {p, q, r} a a')
    (hbb : ArePartners (fun _ => f) 1 {p, q, r} b b') (hb' : b' ∈ segment ℝ p r) :
    IsGap K f a' b' := by
  have hperm := triple_swap p q r
  have hs' : {p, r, q} ∈ K.faces := hperm.symm ▸ hs
  have hpqf : {p, q} ∈ K.faces :=
    K.down_closed hs (by simp [Finset.insert_subset_iff]) (Finset.insert_nonempty _ _)
  have hprf : {p, r} ∈ K.faces :=
    K.down_closed hs (by simp [Finset.insert_subset_iff]) (Finset.insert_nonempty _ _)
  obtain ⟨ha'r, ha'b', hne'⟩ :=
    partner_between hf hd hN hs hpq hpr hqr hb hab hg.2.1 haa hbb hb'
  obtain ⟨ta, hta, rfl⟩ := exists_lineMap_eq ha
  obtain ⟨tb, htb, rfl⟩ := exists_lineMap_eq hb
  obtain ⟨sa, hsa, rfl⟩ := exists_lineMap_eq ha'r
  obtain ⟨sb, hsb, rfl⟩ := exists_lineMap_eq hb'
  rw [lineMap_mem_segment_iff hpq hta.1 htb.1] at hab
  rw [lineMap_mem_segment_iff hpr hsa.1 hsb.1] at ha'b'
  have hab₁ : ta < tb := hab.lt_of_ne fun e => hg.2.1 (by rw [e])
  have hab₂ : sa < sb := ha'b'.lt_of_ne fun e => hne' (by rw [e])
  have hpos : ∀ w ∈ Ioo ta tb, 0 < f (AffineMap.lineMap p q w) := fun w hw =>
    hg.2.2.2.2 _ (openSegment_lineMap p q hab₁ ▸ mem_image_of_mem _ hw)
  -- no zero lies between the partners
  have hfree : ∀ u ∈ Ioo sa sb, f (AffineMap.lineMap p r u) ≠ 0 := by
    intro u hu h0
    have hu0 : 0 ≤ u := hsa.1.trans hu.1.le
    have hur : AffineMap.lineMap p r u ∈ segment ℝ p r :=
      segment_eq_image_lineMap ℝ p r ▸ mem_image_of_mem _ ⟨hu0, hu.2.le.trans hsb.2⟩
    obtain ⟨c', hcc', -⟩ := existsUnique_partner hf hd hs'
      (Finset.card_eq_three.2 ⟨p, r, q, hpr, hpq, hqr.symm, rfl⟩) (by simp) (by simp) hpr
      ⟨h0, hur⟩
    obtain ⟨hc'q, hc'b, hne₁⟩ := partner_between hf hd hN hs' hpr hpq hqr.symm hb'
      ((lineMap_mem_segment_iff hpr hu0 hsb.1).2 hu.2.le)
      (fun e => hu.2.ne (AffineMap.lineMap_injective ℝ hpr e)) hcc'
      (hperm.symm ▸ hbb.symm) (segment_eq_image_lineMap ℝ p q ▸ mem_image_of_mem _ htb)
    obtain ⟨w, hw, rfl⟩ := exists_lineMap_eq hc'q
    obtain ⟨-, hac, hne₂⟩ := partner_between hf hd hN hs' hpr hpq hqr.symm hur
      ((lineMap_mem_segment_iff hpr hsa.1 hu0).2 hu.1.le)
      (fun e => hu.1.ne (AffineMap.lineMap_injective ℝ hpr e)) (hperm.symm ▸ haa.symm) hcc' hc'q
    rw [lineMap_mem_segment_iff hpq hw.1 htb.1] at hc'b
    rw [lineMap_mem_segment_iff hpq hta.1 hw.1] at hac
    exact (hpos w ⟨hac.lt_of_ne fun e => hne₂ (by rw [e]),
      hc'b.lt_of_ne fun e => hne₁ (by rw [e])⟩).ne' hcc'.eq_zero.2
  refine ⟨⟨p, r, hpr, hprf, segment_eq_image_lineMap ℝ p r ▸ mem_image_of_mem _ hsa,
    segment_eq_image_lineMap ℝ p r ▸ mem_image_of_mem _ hsb⟩, hne', haa.eq_zero.2,
    hbb.eq_zero.2, fun x hx => ?_⟩
  rw [openSegment_lineMap p r hab₂] at hx
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨w, hw⟩ : (Ioo ta tb).Nonempty := nonempty_Ioo.2 hab₁
  -- cutting the zeros before a point between two neighbours
  have hcut : ∀ {e : E}, ∀ {t₀ t₁ t : ℝ}, 0 ≤ t₀ →
      t ∈ Ioo t₀ t₁ → (∀ v ∈ Ioo t₀ t₁, f (AffineMap.lineMap p e v) ≠ 0) →
      {z ∈ segment ℝ p (AffineMap.lineMap p e t) | f z = 0} =
        {z ∈ segment ℝ p (AffineMap.lineMap p e t₀) | f z = 0 ∧ True} := by
    intro e t₀ t₁ t ht₀ ht hzero
    ext z
    simp only [segment_lineMap_zero p e ht₀, segment_lineMap_zero p e (ht₀.trans ht.1.le),
      mem_ofPred_eq, and_true]
    constructor
    · rintro ⟨⟨v, hv, rfl⟩, hz⟩
      exact ⟨mem_image_of_mem _ ⟨hv.1, not_lt.1 fun hlt => hzero v ⟨hlt, hv.2.trans_lt ht.2⟩ hz⟩,
        hz⟩
    · rintro ⟨⟨v, hv, rfl⟩, hz⟩
      exact ⟨mem_image_of_mem _ ⟨hv.1, hv.2.trans ht.1.le⟩, hz⟩
  have e1 := hf.pos_iff_even hd hpq hpqf (segment_eq_image_lineMap ℝ p q ▸ mem_image_of_mem _
    ⟨hta.1.trans hw.1.le, hw.2.le.trans htb.2⟩) (hpos w hw).ne'
  have e2 := hf.pos_iff_even hd hpr hprf (segment_eq_image_lineMap ℝ p r ▸ mem_image_of_mem _
    ⟨hsa.1.trans hu.1.le, hu.2.le.trans hsb.2⟩) (hfree u hu)
  rw [hcut hta.1 hw (fun v hv => (hpos v hv).ne'),
    ncard_corner hf hd hN (fun _ _ _ _ => trivial) hs hpq hpr hqr
      (segment_eq_image_lineMap ℝ p q ▸ mem_image_of_mem _ hta)
      (segment_eq_image_lineMap ℝ p r ▸ mem_image_of_mem _ hsa) haa] at e1
  rw [hcut hsa.1 hu hfree, ← e1] at e2
  have hiff := e2
  simp only [hpos w hw, true_iff] at hiff
  tauto

/-- On a triangle the partners of the ends of a gap end a gap, or there is a switch. -/
theorem isGap_or_isSwitch (hf : IsTransverseTo K f) (hd : IsSmoothNear K f)
    (hN : HasNormalTrace K f) {s : Finset E} (hs : s ∈ K.faces)
    (h3 : s.card = 3) (hg : IsGap K f a b)
    (haa : ArePartners (fun _ => f) 1 s a a') (hbb : ArePartners (fun _ => f) 1 s b b') :
    IsGap K f a' b' ∨
      ∃ p ∈ s, ∃ q ∈ s, ∃ c d, (c = a ∨ c = b) ∧ IsSwitch K f s p q c d := by
  obtain ⟨p, q, hpq, hpqf, ha, hb⟩ := hg.1
  -- the edge of the gap is a side of the triangle
  have hsub : ({p, q} : Finset E) ⊆ s := by
    refine edge_subset hf hpqf (Finset.card_pair hpq) hs haa.eq_zero.1
      (by rwa [Finset.coe_pair, convexHull_pair]) ?_
    exact (connectedComponentIn_subset _ _ (mem_connectedComponentIn
      (connectedComponentIn_nonempty_iff.1 ⟨a', haa.2.1⟩))).2
  obtain ⟨r, hr⟩ : ∃ r, s \ {p, q} = {r} := Finset.card_eq_one.1 (by
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair hpq, h3])
  have hrs : r ∈ s ∧ r ≠ p ∧ r ≠ q := by
    have := hr ▸ Finset.mem_singleton_self r
    simpa using this
  obtain rfl : s = {p, q, r} := by
    rw [← Finset.sdiff_union_of_subset hsub, hr]
    ext z
    simp [or_comm]
  -- put the gap in order from the first vertex
  wlog hab : a ∈ segment ℝ p b generalizing a b a' b'
  · rcases this hg.symm hb ha hbb haa ((mem_segment_or_mem_segment hpq ha hb).resolve_left hab)
      with h' | ⟨u, hu, v, hv, c, d, hc, h'⟩
    exacts [.inl h'.symm, .inr ⟨u, hu, v, hv, c, d, hc.symm, h'⟩]
  obtain ⟨hpr, hqr⟩ : p ≠ r ∧ q ≠ r := ⟨hrs.2.1.symm, hrs.2.2.symm⟩
  rcases partner_mem_side hf hN hs hpq hpr hqr hb hbb with ⟨hb', -⟩ | ⟨hb', -⟩
  · exact .inl (gap_of_corner hf hd hN hs hpq hpr hqr hg ha hb hab haa hbb hb')
  rcases partner_mem_side hf hN hs hpq hpr hqr ha haa with ⟨ha', -⟩ | ⟨ha', -⟩
  · exact .inr ⟨p, by simp, q, by simp, a, b, .inl rfl, hpq, r, a', b', hpr, hqr, rfl, hg, ha, hb,
      hab, haa, hbb, ha', hb'⟩
  · have he : ({q, p, r} : Finset E) = {p, q, r} := Finset.insert_comm q p {r}
    refine .inl (gap_of_corner hf hd hN (he.symm ▸ hs) hpq.symm hqr hpr hg.symm ?_ ?_
      (mem_segment_reverse hpq ha hb hab) (he.symm ▸ hbb) (he.symm ▸ haa) ha').symm
    · rwa [segment_symm]
    · rwa [segment_symm]

/-- No point turning at the far corner is before one turning at the first. -/
theorem notMem_segment_of_corners (hf : IsTransverseTo K f) (hd : IsSmoothNear K f)
    (hN : HasNormalTrace K f) (hs : {p, q, r} ∈ K.faces) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {x y x' y' : E} (hx : x ∈ segment ℝ p q) (hy : y ∈ segment ℝ p q)
    (hxx : ArePartners (fun _ => f) 1 {p, q, r} x x')
    (hyy : ArePartners (fun _ => f) 1 {p, q, r} y y') (hx' : x' ∈ segment ℝ p r)
    (hy' : y' ∈ segment ℝ q r) : y ∉ segment ℝ p x := by
  intro hyx
  obtain ⟨z, hzz, huniq⟩ := existsUnique_partner hf hd hs
    (Finset.card_eq_three.2 ⟨p, q, r, hpq, hpr, hqr, rfl⟩) (by simp) (by simp) hpq
    ⟨hyy.eq_zero.1, hy⟩
  rcases eq_or_ne y x with rfl | hne
  · obtain rfl := (huniq x' hxx).trans (huniq y' hyy).symm
    rcases partner_mem_side hf hN hs hpq hpr hqr hx hxx with ⟨-, h'⟩ | ⟨-, h'⟩
    exacts [h' hy', h' hx']
  · have hyr := (partner_between hf hd hN hs hpq hpr hqr hx hyx hne
      hyy hxx hx').1
    rcases partner_mem_side hf hN hs hpq hpr hqr hy hyy with ⟨-, h'⟩ | ⟨-, h'⟩
    exacts [h' hy', h' hyr]

/-- A side of a triangle has at most one switch. -/
theorem switch_unique (hf : IsTransverseTo K f) (hd : IsSmoothNear K f)
    (hN : HasNormalTrace K f) {s : Finset E} (hs : s ∈ K.faces) {c d : E}
    (h₁ : IsSwitch K f s p q a b) (h₂ : IsSwitch K f s p q c d) : a = c := by
  obtain ⟨hpq, r, a', b', hpr, hqr, rfl, hg, ha, hb, hab, haa, hbb, ha', hb'⟩ := h₁
  obtain ⟨-, r', c', d', hpr', hqr', heq, hg', hc, hd₁, hcd, hcc, hdd, hc', hd'⟩ := h₂
  obtain rfl : r = r' := by
    have h1 : r ∈ ({p, q, r'} : Finset E) := heq ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with h1 | h1 | h1
    exacts [absurd h1.symm hpr, absurd h1.symm hqr, h1]
  have had := notMem_segment_of_corners hf hd hN hs hpq hpr hqr ha hd₁ haa hdd ha' hd'
  have hcb := notMem_segment_of_corners hf hd hN hs hpq hpr hqr hc hb hcc hbb hc' hb'
  obtain ⟨ta, hta, rfl⟩ := exists_lineMap_eq ha
  obtain ⟨tb, htb, rfl⟩ := exists_lineMap_eq hb
  obtain ⟨tc, htc, rfl⟩ := exists_lineMap_eq hc
  obtain ⟨td, htd, rfl⟩ := exists_lineMap_eq hd₁
  rw [lineMap_mem_segment_iff hpq hta.1 htb.1] at hab
  rw [lineMap_mem_segment_iff hpq htc.1 htd.1] at hcd
  rw [lineMap_mem_segment_iff hpq htd.1 hta.1, not_le] at had
  rw [lineMap_mem_segment_iff hpq htb.1 htc.1, not_le] at hcb
  have hab₁ : ta < tb := hab.lt_of_ne fun e => hg.2.1 (by rw [e])
  have hcd₁ : tc < td := hcd.lt_of_ne fun e => hg'.2.1 (by rw [e])
  congr 1
  by_contra hne
  rcases Ne.lt_or_gt hne with hlt | hlt
  · exact (hg.2.2.2.2 (AffineMap.lineMap p q tc) (openSegment_lineMap p q hab₁ ▸
      mem_image_of_mem _ ⟨hlt, hcb⟩)).ne' hg'.2.2.1
  · exact (hg'.2.2.2.2 (AffineMap.lineMap p q ta) (openSegment_lineMap p q hcd₁ ▸
      mem_image_of_mem _ ⟨hlt, had⟩)).ne' hg.2.2.1

end KneserMilnor
