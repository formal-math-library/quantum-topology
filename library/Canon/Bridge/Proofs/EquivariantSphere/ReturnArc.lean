/-
A bad pattern with a returning arc has a lighter one.
-/
import Canon.Bridge.Proofs.EquivariantSphere.CollarPattern
import Canon.Bridge.Proofs.EquivariantSphere.Compression
import Canon.Bridge.Proofs.EquivariantSphere.EdgeChart
import Canon.Bridge.Proofs.EquivariantSphere.PushedTrace
import Canon.Bridge.Proofs.EquivariantSphere.ReturnFinger
import Canon.Bridge.Proofs.EquivariantSphere.TracePattern

/-!
# Returning arcs

Straighten a realisation of a bad pattern to collared chords and take a return with no place
between its ends.  It is a finger of the fill, which is pushed across the edge.  The pushed sphere
is radial near the rims over a trace without the two places, and compression gives a part of that
trace with a bad fill, hence a lighter bad pattern.

## Main results

* `EquivariantSphere.exists_lighter_of_return`
-/

open Set Topology

noncomputable section

namespace EquivariantSphere

open Canon Canon.TetraComplex SmithConjecture.Engine

variable {V : Type*} {T : Set (Finset V)}

/-- A closed set of a union of pieces, with closed rest, is removed by omitting pieces. -/
theorem exists_pieces_sdiff {F : Finset V} {S : Set (Set (V → ℝ))} (hS : S.Finite)
    (hpc : ∀ A ∈ S, IsArcPiece F A ∨ IsCirclePiece F A) (hdis : S.PairwiseDisjoint id)
    {H R : Set (V → ℝ)} (hH : IsClosed H) (hR : IsClosed R) (hHR : Disjoint H R)
    (hun : ⋃₀ S = H ∪ R) :
    ∃ S' : Set (Set (V → ℝ)), S'.Finite ∧ (∀ A ∈ S', IsArcPiece F A ∨ IsCirclePiece F A) ∧
      S'.PairwiseDisjoint id ∧ ⋃₀ S' = R := by
  refine ⟨{A ∈ S | A ⊆ R}, hS.subset fun _ h => h.1, fun A h => hpc A h.1,
    hdis.subset fun _ h => h.1, ?_⟩
  refine Subset.antisymm (sUnion_subset fun A h => h.2) fun p hp => ?_
  obtain ⟨A, hA, hpA⟩ := hun.ge (Or.inr hp)
  refine ⟨A, ⟨hA, ?_⟩, hpA⟩
  rcases isPreconnected_iff_subset_of_disjoint_closed.1
    (IsTrace.isPreconnected_piece (hpc A hA)) H R hH hR
    ((subset_sUnion_of_mem hA).trans hun.le) (by rw [hHR.inter_eq, inter_empty]) with h | h
  · exact absurd hp (disjoint_left.1 hHR (h hpA))
  · exact h

variable [LinearOrder V] {K : TetraComplex V} {P : K.Pattern} {u : Finset V × ℤ → ℝ}
  {τ : Set (V → ℝ)}

/-- The points of a realised pattern are the points of the trace on the edges. -/
theorem Realises.weight_eq (hR : Realises T P u τ) (hu : IsPlacing P u) :
    P.weight = (τ ∩ skeleton T 2).ncard := by
  rw [hR.edge_points, (injOn_place hu).ncard_image, ncard_coe_finset]
  rfl

/-- **A bad pattern with a returning arc has a lighter one.** -/
theorem exists_lighter_of_return (hT : IsManifoldComplex T) (hP : IsBadPattern T K P)
    (hret : ¬ HasNoReturn P) :
    ∃ (L : TetraComplex V) (Q : L.Pattern), IsBadPattern T L Q ∧ Q.weight < P.weight := by
  classical
  obtain ⟨hfull, -, u, τ, hu, hτ, hR, hb⟩ := hP
  set r : ℝ := 1 / 2 with hr'
  have hr : 0 < r := by norm_num [hr']
  have hr1 : r < 1 := by norm_num [hr']
  obtain ⟨τ', hτ', hR', hb', hF⟩ := exists_collaring hT hfull hu hτ hR hb hr hr1
  have hsT : ∀ {F}, F ∈ K.triangles → F.card = 3 ∧ ∃ s ∈ T, F ⊆ s := fun {F} hF => by
    obtain ⟨s, hs, hFs, hc⟩ := K.mem_triangles.1 hF
    exact ⟨hc, s, hfull.subset s hs, hFs⟩
  obtain ⟨F, x, hi, hye, hlt, hbet, -⟩ := exists_innermost_return hu hret fun F x z hx hz =>
    (hF F (hsT hx.1).1 (hsT hx.1).2).2 x z hx hz
  set y := P.partner F x with hy
  obtain ⟨A, B, hAB, hxe⟩ := exists_lt_of_card_two (P.card_fst hi.2.1)
  obtain ⟨hF3, hFT⟩ := hsT hi.1
  obtain ⟨f, hfF, hfe⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := x.1) (t := F)
    (by rw [P.card_fst hi.2.1, hF3]; norm_num)
  rw [hxe] at hfe
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hfe
  obtain rfl : F = {A, B, f} := (Finset.eq_of_subset_of_card_le
    (by
      have hsub := hxe ▸ hi.2.2
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      exacts [hsub (by simp), hsub (by simp), hfF])
    (by rw [card_triangle hAB.ne hfe.1 hfe.2, hF3])).symm
  -- places on the edge
  have hpl : ∀ w ∈ P.pts, w.1 = {A, B} → place u w = edgePoint A B (u w) := fun w hw he => by
    rw [eq_location hAB (edgePoint_mem_cell hAB.ne ⟨(hu.pos w hw).le, (hu.lt_one w hw).le⟩),
      edgePoint_right hAB.ne, place, he]
  have hyp : y ∈ P.pts := hi.partner.2.1
  have hye' : y.1 = {A, B} := hye.trans hxe
  have hxτ : edgePoint A B (u x) ∈ τ' :=
    hpl x hi.2.1 hxe ▸ (hR'.edge_points.ge (mem_image_of_mem _ hi.2.1)).1
  have hyτ : edgePoint A B (u y) ∈ τ' :=
    hpl y hyp hye' ▸ (hR'.edge_points.ge (mem_image_of_mem _ hyp)).1
  -- the cycle at the edge
  have hedge : ∀ g, g ≠ A → g ≠ B → (∃ s ∈ T, ({A, B, g} : Finset V) ⊆ s) →
      {s ∈ T | ({A, B, g} : Finset V) ⊆ s}.ncard = 2 := fun g hgA hgB hg =>
    ncard_eq_two_of_mem_interiorPart hT (hτ'.subset_interior hxτ)
      (edgePoint_mem_cell hAB.ne ⟨(hu.pos x hi.2.1).le, (hu.lt_one x hi.2.1).le⟩) hAB.ne hgA hgB hg
  obtain ⟨n, v, hv, rfl⟩ := exists_isEdgeCycle hT hAB.ne hedge hfe.1 hfe.2 hFT
  have hall : ∀ s ∈ T, ({A, B} : Finset V) ⊆ s → ∃ j < n, s = {A, B, v j, v (j + 1)} :=
    fun s hs h => hv.exists_tetra_eq hT hedge hs (h (by simp)) (h (by simp))
  have hn : 0 < n := by linarith [hv.three_le]
  have htri : ∀ i < n, ({A, B, v i} : Finset V).card = 3 ∧ ∃ s ∈ T, {A, B, v i} ⊆ s :=
    fun i h => ⟨card_triangle hAB.ne (hv.ne_left i h) (hv.ne_right i h), _, hv.mem i h, by
      intro w
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto⟩
  -- the chords
  let C : Finset V → Set ((V → ℝ) × (V → ℝ)) := fun G =>
    (fun z => (place u z, place u (P.partner G z))) '' {z | P.IsIncidence G z}
  have hCfin : ∀ G, (C G).Finite := fun G =>
    (P.pts.finite_toSet.subset fun z hz => hz.2.1).image _
  have hCend : ∀ i < n, ∀ c ∈ C {A, B, v i},
      c.1 ∈ rim ({A, B, v i} : Finset V) ∧ c.2 ∈ rim ({A, B, v i} : Finset V) ∧ c.1 ≠ c.2 := by
    rintro i h _ ⟨z, hz, rfl⟩
    refine ⟨place_mem_rim hu hz.2.1 hz.2.2 (by rw [(htri i h).1]; norm_num),
      place_mem_rim hu hz.partner.2.1 hz.partner.2.2 (by rw [(htri i h).1]; norm_num), fun e => ?_⟩
    exact hz.partner_ne (injOn_place hu hz.partner.2.1 hz.2.1 e.symm)
  have hτC : ∀ i < n, ∀ p ∈ cell ({A, B, v i} : Finset V), p ∈ τ' ↔ ∃ c ∈ C {A, B, v i},
      discMap {A, B, v i} p ∈ Jordan.collaredChord r (discMap {A, B, v i} c.1)
        (discMap {A, B, v i} c.2) := fun i h p hp => by
    have he := Set.ext_iff.1 (hF _ (htri i h).1 (htri i h).2).1 p
    simp only [mem_inter_iff, hp, and_true, true_and, mem_preimage, mem_iUnion₂,
      mem_ofPred_eq, exists_prop] at he
    rw [he]
    simp only [C, mem_image, exists_exists_and_eq_and, mem_ofPred_eq]
  have hinj : InjOn (edgePoint A B) univ := fun s _ t _ h => by
    simpa only [edgePoint_right hAB.ne] using congrFun h B
  have hsk : ∀ t ∈ Icc (0 : ℝ) 1, edgePoint A B t ∈ skeleton T 2 := fun t ht =>
    ⟨{A, B}, by rw [Finset.card_pair hAB.ne], ⟨_, hv.mem 0 hn, by
      intro w
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto⟩, edgePoint_mem_cell hAB.ne ht⟩
  have hmarks : {t ∈ Icc (0 : ℝ) 1 | edgePoint A B t ∈ τ'}.Finite :=
    Finite.of_finite_image (hτ'.finite_edge_points.subset
      (image_subset_iff.2 fun t ht => ⟨ht.2, hsk t ht.1⟩)) (hinj.mono (subset_univ _))
  have hbetween : ∀ t ∈ Ioo (u x) (u y), edgePoint A B t ∉ τ' := fun t ht hmem => by
    have ht01 : t ∈ Icc (0 : ℝ) 1 :=
      ⟨((hu.pos x hi.2.1).trans ht.1).le, (ht.2.trans (hu.lt_one y hyp)).le⟩
    obtain ⟨w, hw, hwe⟩ := hR'.edge_points.le ⟨hmem, hsk t ht01⟩
    have hwA : w.1 = {A, B} := Finset.eq_of_subset_of_card_le
      (subset_of_place_mem_cell hu hw (hwe ▸ edgePoint_mem_cell hAB.ne ht01))
      (by rw [Finset.card_pair hAB.ne, P.card_fst hw])
    rw [hpl w hw hwA] at hwe
    exact hbet w hw (hwA.trans hxe.symm) (hinj (mem_univ _) (mem_univ _) hwe ▸ ht)
  have hmain : (edgePoint A B (u x), edgePoint A B (u y)) ∈ C {A, B, v 0} :=
    ⟨x, hi, Prod.ext (hpl x hi.2.1 hxe) (hpl y hyp hye')⟩
  have hpx := hpl x hi.2.1 hxe
  have hpy := hpl y hyp hye'
  have hyx : P.partner {A, B, v 0} y = x := P.partner_partner _ hi.1 _ hi.2.1 hi.2.2
  have hne : ∀ z, P.IsIncidence {A, B, v 0} z → z ≠ x → z ≠ y →
      place u z ∉ ({edgePoint A B (u x), edgePoint A B (u y)} : Set (V → ℝ)) := by
    intro z hz hzx hzy
    rw [← hpx, ← hpy]
    rintro (e | e)
    exacts [hzx (injOn_place hu hz.2.1 hi.2.1 e), hzy (injOn_place hu hz.2.1 hyp e)]
  have hother : ∀ c ∈ C {A, B, v 0}, c = (edgePoint A B (u x), edgePoint A B (u y)) ∨
      c = (edgePoint A B (u y), edgePoint A B (u x)) ∨
      (c.1 ∉ ({edgePoint A B (u x), edgePoint A B (u y)} : Set (V → ℝ)) ∧
        c.2 ∉ ({edgePoint A B (u x), edgePoint A B (u y)} : Set (V → ℝ))) := by
    rintro _ ⟨z, hz, rfl⟩
    by_cases hzx : z = x
    · subst hzx
      exact Or.inl (Prod.ext hpx hpy)
    by_cases hzy : z = y
    · subst hzy
      exact Or.inr (Or.inl (Prod.ext hpy ((congrArg (place u) hyx).trans hpx)))
    have hzz : P.partner {A, B, v 0} (P.partner {A, B, v 0} z) = z :=
      P.partner_partner _ hz.1 _ hz.2.1 hz.2.2
    exact Or.inr (Or.inr ⟨hne z hz hzx hzy, hne _ hz.partner
      (fun e => hzy (by rw [← hzz, e])) fun e => hzx (by rw [← hzz, e, hyx])⟩)
  -- the push
  obtain ⟨q, ρ, hd, hS⟩ := hb'
  obtain ⟨d, hda, hdb, hrad, hside, hfinger, hH⟩ := exists_finger hlt hv
    (hτ'.isRadialNear_fill hT hd) hr hr1 C (hCfin _) hCend hτC hmarks (hu.pos x hi.2.1)
    (hu.lt_one y hyp) hxτ hyτ hbetween hmain hother
  obtain ⟨h, S', hS', hnear', hout, hwin⟩ := exists_push hT hv
    (hv.isOpenEmbedding_edgeMap hT hedge) hall (hτ'.isRadialNear_fill hT hd) d hrad hside hfinger
  have hbad' : IsBadSphere T S' := hS' ▸ isBadSphere_image h hS
  -- the other chords of the first triangle
  set G : Finset V := {A, B, v 0} with hG
  set H : Set (V → ℝ) := cell G ∩ discMap G ⁻¹'
    Jordan.collaredChord r (discMap G (place u x)) (discMap G (place u y)) with hHd
  set R : Set (V → ℝ) := ⋃ z ∈ {z | P.IsIncidence G z ∧ z ≠ x ∧ z ≠ y}, cell G ∩ discMap G ⁻¹'
    Jordan.collaredChord r (discMap G (place u z)) (discMap G (place u (P.partner G z))) with hRd
  have hcl : ∀ p q : ℂ, IsClosed (cell G ∩ discMap G ⁻¹' Jordan.collaredChord r p q) :=
      fun p q => by
    have hseg : ∀ s t : ℂ, IsClosed (segment ℝ s t) := fun s t => by
      rw [segment_eq_image]
      exact (isCompact_Icc.image (by fun_prop)).isClosed
    exact (continuousOn_discMap (htri 0 hn).1).preimage_isClosed_of_isClosed (isClosed_cell G)
      (((hseg _ _).union (hseg _ _)).union (hseg _ _))
  have hFG := hF G (htri 0 hn).1 (htri 0 hn).2
  have hsplit : τ' ∩ cell G = H ∪ R := by
    rw [hFG.1]
    ext p
    simp only [hHd, hRd, mem_inter_iff, mem_preimage, mem_union, mem_iUnion, exists_prop,
      mem_ofPred_eq]
    constructor
    · rintro ⟨hp, z, hz, hpz⟩
      by_cases hzx : z = x
      · subst hzx
        exact Or.inl ⟨hp, hpz⟩
      by_cases hzy : z = y
      · rw [hzy, hyx] at hpz
        exact Or.inl ⟨hp, collaredChord_comm r _ _ ▸ hpz⟩
      exact Or.inr ⟨z, ⟨hz, hzx, hzy⟩, hp, hpz⟩
    · rintro (⟨hp, hpx'⟩ | ⟨z, hz, hp, hpz⟩)
      exacts [⟨hp, x, hi, hpx'⟩, ⟨hp, z, hz.1, hpz⟩]
  have hHR : Disjoint H R := by
    rw [hRd, disjoint_iUnion₂_right]
    rintro z ⟨hz, hzx, hzy⟩
    have hne' : ∀ w, P.IsIncidence G w →
        discMap G (place u w) ≠ discMap G (place u (P.partner G w)) := fun w hw e =>
      (hCend 0 hn _ ⟨w, hw, rfl⟩).2.2 (injOn_discMap_rim (htri 0 hn).1
        (hCend 0 hn _ ⟨w, hw, rfl⟩).1 (hCend 0 hn _ ⟨w, hw, rfl⟩).2.1 e)
    have hnorm : ∀ w, P.IsIncidence G w → ‖discMap G (place u w)‖ = 1 := fun w hw =>
      norm_discMap_rim (htri 0 hn).1 (hCend 0 hn _ ⟨w, hw, rfl⟩).1
    exact ((Jordan.disjoint_collaredChord hr hr1.le (hnorm x hi) (hnorm y hi.partner) (hne' x hi)
      (hnorm z hz) (hnorm _ hz.partner) (hne' z hz) (hFG.2 x z hi hz hzx hzy)).preimage _).mono
        inter_subset_right inter_subset_right
  have hF0 : ∃ S : Set (Set (V → ℝ)), S.Finite ∧
      (∀ X ∈ S, IsArcPiece G X ∨ IsCirclePiece G X) ∧ S.PairwiseDisjoint id ∧
      ⋃₀ S = (τ' ∩ cell G) \ {p | ∃ t ∈ Ioo (d.a - d.ε) (d.b + d.ε),
        ∃ w ∈ Icc 0 (d.φ t + d.δ), d.Hairpin t w ∧ p = collarPoint A B (v 0) t w} := by
    obtain ⟨S, hSf, hSp, hSd, hSu⟩ := hτ'.exists_pieces G (htri 0 hn).1 (htri 0 hn).2
    obtain ⟨S₁, h₁, h₂, h₃, h₄⟩ := exists_pieces_sdiff hSf hSp hSd (hcl _ _)
      ((P.pts.finite_toSet.subset fun z hz => hz.1.2.1).isClosed_biUnion fun z _ => hcl _ _)
      hHR (hSu.trans hsplit)
    refine ⟨S₁, h₁, h₂, h₃, h₄.trans ?_⟩
    ext p
    constructor
    · intro hp
      have hpG : p ∈ τ' ∩ cell G := hsplit.ge (Or.inr hp)
      refine ⟨hpG, fun ⟨t, ht, w, hw, hHp, he⟩ => disjoint_left.1 hHR ⟨hpG.2, ?_⟩ hp⟩
      rw [mem_preimage, hpx, hpy]
      exact (hH p hpG.2).1 ⟨t, ht, w, hw, hHp, he.symm⟩
    · rintro ⟨hp, hnot⟩
      refine (hsplit.le hp).resolve_left fun hpH => hnot ?_
      have hpH' := hpH.2
      rw [mem_preimage, hpx, hpy] at hpH'
      obtain ⟨t, ht, w, hw, hHp, he⟩ := (hH p hp.2).2 hpH'
      exact ⟨t, ht, w, hw, hHp, he.symm⟩
  obtain ⟨hτ'', hcount⟩ := isTrace_push hT hv hedge hτ' d hside hfinger hF0 hbad'.isCompact hout
    hwin
  -- compression
  obtain ⟨q', ρ', hd', -⟩ := exists_fillData_translate (G := ⊥) hT hτ''
    (fun g hg s hs => by rwa [Subgroup.mem_bot.1 hg, finsetCongr_one])
    (fun g hg hne => absurd (Subgroup.mem_bot.1 hg) hne)
    (fun g hg => Or.inl (by simp [Subgroup.mem_bot.1 hg, translate_one]))
  obtain ⟨σ, hsub, -, hσ, hσ', hbad⟩ :=
    exists_isBadSphere_fill_of_isRadialNear hT hbad' hnear' hτ'' hd'
  have hτσ := hτ''.isTrace_part hsub hσ hσ'
  have hbσ : HasBadFill T σ := ⟨q', ρ', IsTrace.isFillData_part hd' hsub hσ hσ', hbad⟩
  obtain ⟨L, Q, w, hQ, -, -, hQw⟩ := exists_isBadPattern_of_hasBadFill hT hτσ hbσ
  refine ⟨L, Q, hQ, ?_⟩
  rw [hQw, hR'.weight_eq hu]
  exact (ncard_le_ncard (inter_subset_inter_left _ hsub) hτ''.finite_edge_points).trans_lt hcount

end EquivariantSphere

end
