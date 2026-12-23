/-
Traces made of atoms, and the pattern of a radial bad sphere over one.
-/
import Canon.Bridge.Proofs.EquivariantSphere.ChordAtoms
import Canon.Bridge.Proofs.EquivariantSphere.TracePattern
import Canon.Lemmas.Jordan.ArcPaths
import Canon.Lemmas.Manifold3.EquivariantSphere.EquivariantFill
import Canon.Lemmas.Topology.FiniteClosedPieces

/-!
# Traces of atoms

Finitely many segments in the triangles, meeting only at ends, with one end on each triangle at a
point of an edge and two at a point inside a triangle, make a trace: in each triangle they join
to paths and circles.  A bad sphere radial over it compresses to the fill of a part, whose pattern
has at most the barriers and the lengths of the segments, less the corner at a joint.

## Main definitions

* `EquivariantSphere.IsAtomTrace`: the segments.

## Main results

* `EquivariantSphere.IsAtomTrace.isTrace`: their union is a trace.
* `EquivariantSphere.IsAtomTrace.exists_isBadPattern`: the pattern and its energy.
-/

open Set Topology

noncomputable section

namespace EquivariantSphere

open Canon Canon.TetraComplex SmithConjecture.Engine

variable {V : Type*}

/-- The union of atoms. -/
def atomUnion (I : Finset (Atom V)) : Set (V → ℝ) :=
  ⋃ i ∈ I, segment ℝ i.2.1 i.2.2

/-- Segments in triangles meeting only at ends, continued on the edges and inside the triangles
as those of a trace are. -/
structure IsAtomTrace (T : Set (Finset V)) (I : Finset (Atom V)) : Prop where
  ne : ∀ i ∈ I, i.2.1 ≠ i.2.2
  card : ∀ i ∈ I, i.1.card = 3
  triangle : ∀ i ∈ I, ∃ s ∈ T, i.1 ⊆ s
  subset_cell : ∀ i ∈ I, segment ℝ i.2.1 i.2.2 ⊆ cell i.1
  inner : ∀ i ∈ I, ∀ p ∈ openSegment ℝ i.2.1 i.2.2, p ∉ skeleton T 2
  interior : ∀ i ∈ I, segment ℝ i.2.1 i.2.2 ⊆ interiorPart T
  avoids_vertices : ∀ i ∈ I, ∀ p ∈ segment ℝ i.2.1 i.2.2, ∀ v, p v ≠ 1
  meet : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
    ∀ p ∈ segment ℝ i.2.1 i.2.2 ∩ segment ℝ j.2.1 j.2.2, p = i.2.1 ∨ p = i.2.2
  edge_unique : ∀ p ∈ atomUnion I ∩ skeleton T 2, ∀ F : Finset V, F.card = 3 →
    (∃ s ∈ T, F ⊆ s) → p ∈ cell F → ∃! i, i ∈ I ∧ i.1 = F ∧ (p = i.2.1 ∨ p = i.2.2)
  inner_two : ∀ i ∈ I, ∀ p, (p = i.2.1 ∨ p = i.2.2) → p ∉ skeleton T 2 →
    ∃! j, j ∈ I ∧ j ≠ i ∧ (p = j.2.1 ∨ p = j.2.2)

variable {T : Set (Finset V)} {I : Finset (Atom V)} {F : Finset V} {p : V → ℝ}

/-- A segment of two points is an arc, in any topological vector space. -/
private theorem isArc_segment' {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {x y : E} (h : x ≠ y) :
    Jordan.IsArc (segment ℝ x y) x y :=
  ⟨AffineMap.lineMap x y, AffineMap.lineMap_continuous.continuousOn,
    (AffineMap.lineMap_injective ℝ h).injOn, (segment_eq_image_lineMap ℝ x y).symm,
    AffineMap.lineMap_apply_zero x y, AffineMap.lineMap_apply_one x y⟩

/-- The rim of a triangle lies in the edges. -/
private theorem mem_skeleton_two_of_mem_rim (hF : F.card = 3) (hFT : ∃ s ∈ T, F ⊆ s)
    (hp : p ∈ rim F) : p ∈ skeleton T 2 := by
  classical
  obtain ⟨hpc, v, hv, h0⟩ := hp
  obtain ⟨s, hs, hFs⟩ := hFT
  exact ⟨F.erase v, by rw [Finset.card_erase_of_mem hv, hF],
    ⟨s, hs, (Finset.erase_subset v F).trans hFs⟩, (mem_cell_erase_iff hpc).2 h0⟩

/-- A point of a triangle off its rim is off the edges. -/
private theorem notMem_skeleton_two (hF : F.card = 3) (hp : p ∈ cell F) (hr : p ∉ rim F) :
    p ∉ skeleton T 2 := by
  rintro ⟨G, hG, -, hpG⟩
  have := Finset.card_le_card (carrier_subset hpG)
  rw [carrier_eq_of_notMem_rim hp hr, hF] at this
  omega

/-- Finite unions of paths and circles: the component of a point of a path lies in the path. -/
private theorem connectedComponentIn_subset_path {X : Type*} [TopologicalSpace X] [T2Space X]
    {S : Set (Set X)} (hfin : S.Finite) (hS : ∀ A ∈ S, IsCompact A ∧ IsPreconnected A)
    (hdis : S.PairwiseDisjoint id) {A U : Set X} (hA : A ∈ S) (hU : U ⊆ ⋃₀ S) {x : X}
    (hx : x ∈ A) : connectedComponentIn U x ⊆ A := fun _ hy =>
  (hfin.connectedComponentIn_sUnion (fun B hB => (hS B hB).1.isClosed) (fun B hB => (hS B hB).2)
    hdis hA hx).le (connectedComponentIn_mono x hU hy)

variable [LinearOrder V]

namespace IsAtomTrace

/-- In a triangle the trace consists of the atoms of the triangle. -/
theorem inter_cell (h : IsAtomTrace T I) (hF : F.card = 3) (hFT : ∃ s ∈ T, F ⊆ s) :
    atomUnion I ∩ cell F = ⋃ i ∈ I.filter (·.1 = F), segment ℝ i.2.1 i.2.2 := by
  ext p
  simp only [atomUnion, mem_inter_iff, mem_iUnion₂, Finset.mem_filter]
  constructor
  · rintro ⟨⟨j, hj, hp⟩, hpF⟩
    by_cases hjF : j.1 = F
    · exact ⟨j, ⟨hj, hjF⟩, hp⟩
    have h2 : p ∈ skeleton T 2 := by
      obtain ⟨s, hs, hFs⟩ := hFT
      have hpj := h.subset_cell j hj hp
      have hsub : carrier p ⊆ F ∩ j.1 :=
        Finset.subset_inter (carrier_subset hpF) (carrier_subset hpj)
      refine ⟨carrier p, ?_, ⟨s, hs, (carrier_subset hpF).trans hFs⟩, mem_cell_carrier hpF⟩
      have := (Finset.card_le_card hsub).trans_lt (Finset.card_lt_card
        (Finset.inter_subset_left.ssubset_of_ne fun he => hjF (Finset.eq_of_subset_of_card_le
          (he ▸ Finset.inter_subset_right : F ⊆ j.1) (by rw [h.card j hj, hF])).symm))
      omega
    obtain ⟨i, ⟨hi, hiF, hpi⟩, -⟩ :=
      h.edge_unique p ⟨mem_iUnion₂.2 ⟨j, hj, hp⟩, h2⟩ F hF hFT hpF
    refine ⟨i, ⟨hi, hiF⟩, ?_⟩
    rcases hpi with rfl | rfl
    exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
  · rintro ⟨i, ⟨hi, rfl⟩, hp⟩
    exact ⟨⟨i, hi, hp⟩, h.subset_cell i hi hp⟩

omit [LinearOrder V] in
/-- A point of an atom on an edge is an end of it. -/
theorem eq_end_of_mem_skeleton (h : IsAtomTrace T I) {i : Atom V} (hi : i ∈ I)
    (hp : p ∈ segment ℝ i.2.1 i.2.2) (h2 : p ∈ skeleton T 2) : p = i.2.1 ∨ p = i.2.2 := by
  rw [← insert_endpoints_openSegment ℝ i.2.1 i.2.2] at hp
  rcases hp with hp | hp | hp
  exacts [Or.inl hp, Or.inr hp, absurd h2 (h.inner i hi p hp)]

/-- The hypotheses of the paths theorem in one triangle. -/
theorem arc_hypotheses (h : IsAtomTrace T I) (hF : F.card = 3) (hFT : ∃ s ∈ T, F ⊆ s) :
    (∀ i ∈ I.filter (·.1 = F), Jordan.IsArc (segment ℝ i.2.1 i.2.2) i.2.1 i.2.2) ∧
    (∀ i ∈ I.filter (·.1 = F), ∀ j ∈ I.filter (·.1 = F), i ≠ j →
      ∀ p ∈ segment ℝ i.2.1 i.2.2 ∩ segment ℝ j.2.1 j.2.2, p = i.2.1 ∨ p = i.2.2) ∧
    (∀ i ∈ I.filter (·.1 = F), ∀ p ∈ segment ℝ i.2.1 i.2.2 ∩ rim F, p = i.2.1 ∨ p = i.2.2) ∧
    ∀ i ∈ I.filter (·.1 = F), ∀ p, (p = i.2.1 ∨ p = i.2.2) →
      (p ∈ rim F ∧ ∀ j ∈ I.filter (·.1 = F), p ∈ segment ℝ j.2.1 j.2.2 → j = i) ∨
      (p ∉ rim F ∧ ∃! j, j ∈ I.filter (·.1 = F) ∧ j ≠ i ∧ (p = j.2.1 ∨ p = j.2.2)) := by
  simp only [Finset.mem_filter]
  refine ⟨fun i hi => isArc_segment' (h.ne i hi.1), fun i hi j hj => h.meet i hi.1 j hj.1,
    fun i hi p hp => h.eq_end_of_mem_skeleton hi.1 hp.1
      (mem_skeleton_two_of_mem_rim hF hFT hp.2), ?_⟩
  rintro i ⟨hi, rfl⟩ p hpi
  have hmem : ∀ {j : Atom V}, p = j.2.1 ∨ p = j.2.2 → p ∈ segment ℝ j.2.1 j.2.2 := fun {j} hj => by
    rcases hj with rfl | rfl
    exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
  have hpc := h.subset_cell i hi (hmem hpi)
  by_cases hr : p ∈ rim i.1
  · have h2 := mem_skeleton_two_of_mem_rim hF hFT hr
    refine Or.inl ⟨hr, fun j hj hpj => ?_⟩
    exact (h.edge_unique p ⟨mem_iUnion₂.2 ⟨i, hi, hmem hpi⟩, h2⟩ i.1 hF hFT hpc).unique
      ⟨hj.1, hj.2, h.eq_end_of_mem_skeleton hj.1 hpj h2⟩ ⟨hi, rfl, hpi⟩
  · obtain ⟨j, ⟨hj, hji, hpj⟩, hu⟩ :=
      h.inner_two i hi p hpi (notMem_skeleton_two hF hpc hr)
    have hjF : j.1 = i.1 := by
      have hsub : i.1 ⊆ j.1 :=
        carrier_eq_of_notMem_rim hpc hr ▸ carrier_subset (h.subset_cell j hj (hmem hpj))
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [h.card j hj, h.card i hi])).symm
    exact Or.inr ⟨hr, j, ⟨⟨hj, hjF⟩, hji, hpj⟩, fun k hk => hu k ⟨hk.1.1, hk.2⟩⟩

/-- **Atoms make a trace.** -/
theorem isTrace (h : IsAtomTrace T I) : IsTrace T (atomUnion I) := by
  refine ⟨I.finite_toSet.isCompact_biUnion fun i hi => (isArc_segment' (h.ne i hi)).isCompact,
    iUnion₂_subset fun i hi p hp => ⟨i.1, (h.card i hi).le, h.triangle i hi, h.subset_cell i hi hp⟩,
    iUnion₂_subset h.interior, fun p hp => ?_, ?_, fun F hF hFT => ?_⟩
  · obtain ⟨i, hi, hp⟩ := mem_iUnion₂.1 hp
    exact h.avoids_vertices i hi p hp
  · refine (I.finite_toSet.biUnion fun i _ => ((finite_singleton i.2.2).insert i.2.1)).subset ?_
    rintro p ⟨hp, h2⟩
    obtain ⟨i, hi, hp⟩ := mem_iUnion₂.1 hp
    exact mem_iUnion₂.2 ⟨i, hi, h.eq_end_of_mem_skeleton hi hp h2⟩
  obtain ⟨harc, hmeet, hE, hend⟩ := h.arc_hypotheses hF hFT
  obtain ⟨J, -, B, p, q, 𝒞, hfin, hcur, hB, -, hdis, hun, -⟩ :=
    Jordan.exists_paths_of_arcs (δ := fun _ _ => 0) (w := 0) harc hmeet hE hend (fun _ _ => rfl)
      (fun _ _ _ => by norm_num) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  refine ⟨B '' J ∪ 𝒞, (J.finite_toSet.image B).union hfin, ?_, hdis,
    hun.trans (h.inter_cell hF hFT).symm⟩
  have hsub : ∀ A ∈ B '' (J : Set (Atom V)) ∪ 𝒞, A ⊆ cell F := fun A hA =>
    (subset_sUnion_of_mem hA).trans
      ((hun.trans (h.inter_cell hF hFT).symm).le.trans inter_subset_right)
  rintro A (⟨k, hk, rfl⟩ | hA)
  · obtain ⟨hkarc, hkE⟩ := hB k hk
    obtain ⟨γ, hγ, hinj, himg, h0, h1⟩ := hkarc
    refine Or.inl ⟨γ, hγ, hinj, himg, hsub _ (Or.inl ⟨k, hk, rfl⟩), fun t ht => ⟨fun hr => ?_, ?_⟩⟩
    · rcases hkE.le ⟨himg.le (mem_image_of_mem γ ht), hr⟩ with he | he
      exacts [Or.inl (hinj ht (left_mem_Icc.2 zero_le_one) (he.trans h0.symm)),
        Or.inr (hinj ht (right_mem_Icc.2 zero_le_one) (he.trans h1.symm))]
    · rintro (rfl | rfl)
      exacts [(hkE.ge (Or.inl h0)).2, (hkE.ge (Or.inr h1)).2]
  · obtain ⟨⟨f, hf, hfi, hfA⟩, hdE⟩ := hcur A hA
    exact Or.inr ⟨f, (hf.isClosedEmbedding hfi).isEmbedding, hfA,
      subset_sdiff.2 ⟨hsub A (Or.inr hA), hdE⟩⟩

/-- In a triangle the chords of a pattern realised in the trace are at most the atoms less the
gain of a joint. -/
theorem sum_chordAt_le (h : IsAtomTrace T I) {σ : Set (V → ℝ)}
    (hσ : σ ⊆ atomUnion I) {M : TetraComplex V} {R : M.Pattern} {w : Finset V × ℤ → ℝ}
    (hw : IsPlacing R w) (hR : Realises T R w σ) (hF : F.card = 3) (hFT : ∃ s ∈ T, F ⊆ s) {g : ℝ}
    (hg : g = 0 ∨ ∃ i ∈ I, ∃ j ∈ I, ∃ x y z, i.1 = F ∧ j.1 = F ∧ i ≠ j ∧
      (x = i.2.1 ∧ y = i.2.2 ∨ x = i.2.2 ∧ y = i.2.1) ∧
      (y = j.2.1 ∧ z = j.2.2 ∨ y = j.2.2 ∧ z = j.2.1) ∧ x ≠ z ∧ g ≤ cornerCost F x y z) :
    (∑ q ∈ R.incidences.filter (·.1 = F), chordAt w q.1 q.2 (R.partner q.1 q.2)) / 2 + g ≤
      ∑ i ∈ I.filter (·.1 = F), chordLength i.1 i.2.1 i.2.2 := by
  classical
  obtain ⟨harc, hmeet, hE, hend⟩ := h.arc_hypotheses hF hFT
  have htri : ∀ a b c : V → ℝ, chordLength F a c ≤ chordLength F a b + chordLength F b c := by
    intro a b c
    simp only [chordLength_eq_norm]
    rw [← add_div]
    exact div_le_div_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub _ _ _) (Real.sqrt_nonneg 2)
  have hweight : ∀ i ∈ I.filter (·.1 = F),
      chordLength F i.2.1 i.2.2 ≤ chordLength i.1 i.2.1 i.2.2 := fun i hi => by
    rw [(Finset.mem_filter.1 hi).2]
  obtain ⟨J, B, p, q, 𝒞, hfin, hcur, hB, hdis, hun, hs⟩ : ∃ (J : Finset (Atom V))
      (B : Atom V → Set (V → ℝ)) (p q : Atom V → V → ℝ) (𝒞 : Set (Set (V → ℝ))), 𝒞.Finite ∧
      (∀ C ∈ 𝒞, Jordan.IsJordanCurve C ∧ Disjoint C (rim F)) ∧
      (∀ k ∈ J, Jordan.IsArc (B k) (p k) (q k) ∧ B k ∩ rim F = {p k, q k}) ∧
      (B '' J ∪ 𝒞).PairwiseDisjoint id ∧
      ⋃₀ (B '' J ∪ 𝒞) = (⋃ i ∈ I.filter (·.1 = F), segment ℝ i.2.1 i.2.2) ∧
      ∑ k ∈ J, chordLength F (p k) (q k) + g ≤
        ∑ i ∈ I.filter (·.1 = F), chordLength i.1 i.2.1 i.2.2 := by
    rcases hg with rfl | ⟨i, hi, j, hj, x, y, z, hiF, hjF, hij, hxy, hyz, hxz, hg⟩
    · obtain ⟨J, -, B, p, q, 𝒞, hfin, hcur, hB, -, hdis, hun, hs⟩ :=
        Jordan.exists_paths_of_arcs (δ := chordLength F) (w := fun i => chordLength i.1 i.2.1 i.2.2)
          harc hmeet hE hend (chordLength_comm F) htri (chordLength_nonneg F) hweight
      exact ⟨J, B, p, q, 𝒞, hfin, hcur, hB, hdis, hun, by rwa [add_zero]⟩
    · obtain ⟨J, -, B, p, q, 𝒞, hfin, hcur, hB, -, hdis, hun, hs⟩ :=
        Jordan.exists_paths_of_arcs_saving (δ := chordLength F)
          (w := fun i => chordLength i.1 i.2.1 i.2.2) harc hmeet hE hend (chordLength_comm F) htri
          (chordLength_nonneg F) hweight (Finset.mem_filter.2 ⟨hi, hiF⟩)
          (Finset.mem_filter.2 ⟨hj, hjF⟩) hij hxy hyz hxz (g := g) (by
            have hi' : chordLength i.1 i.2.1 i.2.2 = chordLength F x y := by
              rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              exacts [hiF ▸ rfl, hiF ▸ chordLength_comm _ _ _]
            have hj' : chordLength j.1 j.2.1 j.2.2 = chordLength F y z := by
              rcases hyz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              exacts [hjF ▸ rfl, hjF ▸ chordLength_comm _ _ _]
            rw [cornerCost] at hg
            linarith)
      exact ⟨J, B, p, q, 𝒞, hfin, hcur, hB, hdis, hun, hs⟩
  -- every incidence is at the ends of one path
  have hkey : ∀ x, R.IsIncidence F x → ∃ k, k ∈ J ∧ (place w x = p k ∨ place w x = q k) ∧
      chordAt w F x (R.partner F x) = chordLength F (p k) (q k) := by
    intro x hx
    have hon : ∀ {y}, R.IsIncidence F y → place w y ∈ σ ∩ cell F ∧ place w y ∈ rim F :=
      fun {y} hy => by
        have hr := place_mem_rim hw hy.2.1 hy.2.2 (by rw [hF]; norm_num)
        exact ⟨⟨(hR.edge_points.ge (mem_image_of_mem _ hy.2.1)).1, hr.1⟩, hr⟩
    have hsub : σ ∩ cell F ⊆ ⋃₀ (B '' J ∪ 𝒞) := by
      rw [hun, ← h.inter_cell hF hFT]
      exact inter_subset_inter_left _ hσ
    obtain ⟨hxm, hxr⟩ := hon hx
    obtain ⟨A, hA | hA, hxA⟩ := hsub hxm
    swap
    · exact absurd hxr (disjoint_left.1 (hcur A hA).2 hxA)
    obtain ⟨k, hk, rfl⟩ := hA
    have hpr : place w (R.partner F x) ∈ B k := by
      refine connectedComponentIn_subset_path (S := B '' J ∪ 𝒞)
        ((J.finite_toSet.image B).union hfin) ?_ hdis (Or.inl ⟨k, hk, rfl⟩) hsub hxA
        (hR.partner_mem F x hx)
      rintro C (⟨l, hl, rfl⟩ | hC)
      · exact ⟨(hB l hl).1.isCompact, (hB l hl).1.isPreconnected⟩
      · obtain ⟨f, hf, -, rfl⟩ := (hcur C hC).1
        exact ⟨isCompact_range hf, isPreconnected_range hf⟩
    have h₁ := (hB k hk).2.le ⟨hxA, hxr⟩
    have h₂ := (hB k hk).2.le ⟨hpr, (hon hx.partner).2⟩
    refine ⟨k, hk, h₁, ?_⟩
    have hne := place_partner_ne hw hx
    change chordLength F (place w x) (place w (R.partner F x)) = _
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> rw [h₁, h₂] at hne ⊢
    exacts [absurd rfl hne, chordLength_comm F _ _, absurd rfl hne]
  choose! κ hκJ hκend hκlen using hkey
  set Q := R.incidences.filter (·.1 = F)
  have hQ : ∀ a ∈ Q, R.IsIncidence F a.2 ∧ a.1 = F := fun a ha => by
    obtain ⟨ha, haF⟩ := Finset.mem_filter.1 ha
    exact ⟨haF ▸ Pattern.mem_incidences.1 ha, haF⟩
  have hle : ∑ a ∈ Q, chordAt w a.1 a.2 (R.partner a.1 a.2) ≤
      2 * ∑ k ∈ J, chordLength F (p k) (q k) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun a => κ a.2)
      (fun a ha => hκJ _ (hQ a ha).1), Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [Finset.sum_congr rfl fun a ha => show chordAt w a.1 a.2 (R.partner a.1 a.2) =
      chordLength F (p k) (q k) from by
        obtain ⟨ha, hak⟩ := Finset.mem_filter.1 ha
        rw [(hQ a ha).2, hκlen _ (hQ a ha).1, hak],
      Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (chordLength_nonneg _ _ _)
    have hcard : (Q.filter fun a => κ a.2 = k).card ≤ ({p k, q k} : Finset (V → ℝ)).card := by
      refine Finset.card_le_card_of_injOn (fun a => place w a.2) (fun a ha => ?_) ?_
      · obtain ⟨haQ, rfl⟩ := Finset.mem_filter.1 ha
        simpa using hκend _ (hQ a haQ).1
      · intro a ha b hb he
        obtain ⟨ha', haF⟩ := hQ a (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).1
        obtain ⟨hb', hbF⟩ := hQ b (Finset.mem_filter.1 (Finset.mem_coe.1 hb)).1
        exact Prod.ext (haF.trans hbF.symm) (injOn_place hw ha'.2.1 hb'.2.1 he)
    exact_mod_cast hcard.trans (Finset.card_insert_le _ _)
  linarith

/-- **The pattern of a radial bad sphere over atoms**: its weight is at most the points on the
edges and its energy at most their barriers and the lengths of the atoms, less a corner. -/
theorem exists_isBadPattern (hT : IsManifoldComplex T) (h : IsAtomTrace T I)
    {S : Set (V → ℝ)} (hS : IsBadSphere T S) (hrad : IsRadialNear T S (atomUnion I))
    {i j : Atom V} (hi : i ∈ I) (hj : j ∈ I) (hF : i.1 = j.1) {x y z : V → ℝ}
    (hxy : x = i.2.1 ∧ y = i.2.2 ∨ x = i.2.2 ∧ y = i.2.1)
    (hyz : y = j.2.1 ∧ z = j.2.2 ∨ y = j.2.2 ∧ z = j.2.1) (hij : i ≠ j) (hxz : x ≠ z) {g : ℝ}
    (hg : g ≤ cornerCost i.1 x y z) :
    ∃ (M : TetraComplex V) (R : M.Pattern) (w : Finset V × ℤ → ℝ), IsBadPattern T M R ∧
      IsPlacing R w ∧ R.weight ≤ (atomUnion I ∩ skeleton T 2).ncard ∧
      energy R w + g ≤ (∑ᶠ p ∈ atomUnion I ∩ skeleton T 2, placeBarrier p) +
        ∑ k ∈ I, chordLength k.1 k.2.1 k.2.2 := by
  classical
  have hτ := h.isTrace
  obtain ⟨q, r, hd, -⟩ := exists_fillData_translate (G := ⊥) hT hτ
    (fun g hg s hs => by rwa [Subgroup.mem_bot.1 hg, finsetCongr_one])
    (fun g hg hne => absurd (Subgroup.mem_bot.1 hg) hne)
    (fun g hg => Or.inl (by simp [Subgroup.mem_bot.1 hg, translate_one]))
  obtain ⟨σ, hsub, -, hσ, hσ', hbad⟩ :=
    exists_isBadSphere_fill_of_isRadialNear hT hS hrad hτ hd
  obtain ⟨M, R, w, hP, hw, hR, hweight⟩ := exists_isBadPattern_of_hasBadFill hT
    (hτ.isTrace_part hsub hσ hσ') ⟨q, r, IsTrace.isFillData_part hd hsub hσ hσ', hbad⟩
  have hsub2 : σ ∩ skeleton T 2 ⊆ atomUnion I ∩ skeleton T 2 := inter_subset_inter_left _ hsub
  refine ⟨M, R, w, hP, hw, hweight ▸ ncard_le_ncard hsub2 hτ.finite_edge_points, ?_⟩
  have hbar : ∑ a ∈ R.pts, barrier (w a) ≤ ∑ᶠ p ∈ atomUnion I ∩ skeleton T 2, placeBarrier p := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hτ.finite_edge_points,
      ← Finset.sum_congr rfl fun a ha => placeBarrier_place hw ha,
      ← Finset.sum_image (g := place w) (injOn_place hw)]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p hp _ => ?_
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp
      exact (Set.Finite.mem_toFinset _).2 (hsub2 (hR.edge_points.ge (mem_image_of_mem _ ha)))
    · obtain ⟨G, -, -, hG⟩ := hτ.subset_skeleton ((Set.Finite.mem_toFinset _).1 hp).1
      exact placeBarrier_nonneg hG.2.1
  let 𝔽 := R.incidences.image (·.1) ∪ I.image (·.1)
  have h𝔽 : ∀ F ∈ 𝔽, F.card = 3 ∧ ∃ s ∈ T, F ⊆ s := fun F hF => by
    rcases Finset.mem_union.1 hF with hF | hF <;> obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hF
    · obtain ⟨s, hs, hFs, hc⟩ := M.mem_triangles.1 (Pattern.mem_incidences.1 ha).1
      exact ⟨hc, s, hP.1.subset s hs, hFs⟩
    · exact ⟨h.card a ha, h.triangle a ha⟩
  have hlen : (∑ a ∈ R.incidences, chordAt w a.1 a.2 (R.partner a.1 a.2)) / 2 + g ≤
      ∑ k ∈ I, chordLength k.1 k.2.1 k.2.2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := R.incidences) (t := 𝔽) (g := (·.1))
        (fun a ha => Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha)),
      ← Finset.sum_fiberwise_of_maps_to (s := I) (t := 𝔽) (g := (·.1))
        (fun a ha => Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha)),
      Finset.sum_div,
      ← Finset.sum_ite_eq' 𝔽 i.1 (fun _ => g) |>.trans
        (if_pos (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi))),
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun F hF' => h.sum_chordAt_le hsub hw hR (h𝔽 F hF').1 (h𝔽 F hF').2 ?_
    split_ifs with he
    · subst he
      exact Or.inr ⟨i, hi, j, hj, x, y, z, rfl, hF.symm, hij, hxy, hyz, hxz, hg⟩
    · exact Or.inl rfl
  rw [energy]
  linarith

end IsAtomTrace

end EquivariantSphere

end
