/-
The exchange of two bad patterns in general position.
-/
import Canon.Bridge.Proofs.EquivariantSphere.AtomTrace
import Canon.Bridge.Proofs.EquivariantSphere.CommonDepths
import Canon.Bridge.Proofs.EquivariantSphere.ExchangedTrace
import Canon.Bridge.Proofs.EquivariantSphere.TransverseSpheres

/-!
# The exchange

Two bad patterns in general position whose chords cross have bad fills which meet transversally.
A disc of one, of least weight and length, replaces the disc of the other with the same rim.  The
new bad sphere is radial over a trace of atoms of both traces which turns a corner at a crossing,
so it carries a bad pattern of less weight, or of no more weight and less energy by the gain.

## Main results

* `EquivariantSphere.hasExchange_isBadPattern`: bad patterns have exchanges.
-/

open Set Topology

noncomputable section

namespace EquivariantSphere

open Canon Canon.TetraComplex SmithConjecture.Engine

variable {V : Type*}

/-- The weight and length that a set holds of given points and atoms. -/
private def discCost (E : Finset (V → ℝ)) (I : Finset (Atom V)) (D : Set (V → ℝ)) : ℕ ×ₗ ℝ :=
  open Classical in
  toLex ((E.filter (· ∈ D)).card, (∑ p ∈ E.filter (· ∈ D), placeBarrier p) +
    ∑ i ∈ I.filter (fun i => segment ℝ i.2.1 i.2.2 ⊆ D), chordLength i.1 i.2.1 i.2.2)

/-- A bigger set costs no less. -/
private theorem discCost_mono {E : Finset (V → ℝ)} (hE : ∀ p ∈ E, ∀ v, 0 ≤ p v)
    (I : Finset (Atom V)) {D D' : Set (V → ℝ)} (h : D ⊆ D') :
    discCost E I D ≤ discCost E I D' := by
  classical
  rw [discCost, discCost, Prod.Lex.toLex_le_toLex]
  have h₁ : E.filter (· ∈ D) ⊆ E.filter (· ∈ D') :=
    Finset.monotone_filter_right _ fun _ _ hp => h hp
  rcases (Finset.card_le_card h₁).lt_or_eq with hlt | heq
  · exact Or.inl hlt
  refine Or.inr ⟨heq, add_le_add
    (Finset.sum_le_sum_of_subset_of_nonneg h₁ fun p hp _ =>
      placeBarrier_nonneg (hE p (Finset.mem_filter.1 hp).1))
    (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.monotone_filter_right _ fun _ _ hi => hi.trans h)
      fun _ _ _ => chordLength_nonneg _ _ _)⟩

/-- The costs take finitely many values. -/
private theorem finite_range_discCost (E : Finset (V → ℝ)) (I : Finset (Atom V)) :
    (range (discCost E I)).Finite := by
  classical
  refine ((E.powerset ×ˢ I.powerset).finite_toSet.image fun x => toLex (x.1.card,
    (∑ p ∈ x.1, placeBarrier p) + ∑ i ∈ x.2, chordLength i.1 i.2.1 i.2.2)).subset ?_
  rintro _ ⟨D, rfl⟩
  exact ⟨(E.filter (· ∈ D), I.filter fun i => segment ℝ i.2.1 i.2.2 ⊆ D),
    Finset.mem_product.2 ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _),
      Finset.mem_powerset.2 (Finset.filter_subset _ _)⟩, rfl⟩

/-- A point inside a segment splits it. -/
private theorem openSegment_subset_split {a b p : V → ℝ} (hp : p ∈ openSegment ℝ a b) :
    openSegment ℝ a b ⊆ openSegment ℝ a p ∪ {p} ∪ openSegment ℝ p b := by
  rw [openSegment_eq_image_lineMap] at hp
  obtain ⟨t, ht, rfl⟩ := hp
  rw [openSegment_eq_image_lineMap ℝ a b]
  rintro _ ⟨r, hr, rfl⟩
  rcases lt_trichotomy r t with h | rfl | h
  · refine Or.inl (Or.inl ?_)
    have e := image_openSegment ℝ (AffineMap.lineMap a b) 0 t
    rw [openSegment_eq_Ioo ht.1, AffineMap.lineMap_apply_zero] at e
    rw [← e]
    exact mem_image_of_mem _ ⟨hr.1, h⟩
  · exact Or.inl (Or.inr rfl)
  · refine Or.inr ?_
    have e := image_openSegment ℝ (AffineMap.lineMap a b) t 1
    rw [openSegment_eq_Ioo ht.2, AffineMap.lineMap_apply_one] at e
    rw [← e]
    exact mem_image_of_mem _ ⟨h, hr.2⟩

variable [LinearOrder V] {T : Set (Finset V)} {K L : TetraComplex V} {P : K.Pattern}
  {Q : L.Pattern} {u v : Finset V × ℤ → ℝ} {F G : Finset V} {x z : Finset V × ℤ}
  {p : V → ℝ} {I : Finset (Atom V)} {τ τ' A B C D D' : Set (V → ℝ)}

/-- A gain bound does not prefer one of the patterns. -/
theorem IsGainBound.symm {g : ℝ} (hg : IsGainBound P u Q v g) : IsGainBound Q v P u g := by
  intro F x z p hX a ha hap b hb hbp
  rw [cornerCost, chordLength_comm F a p, chordLength_comm F p b, chordLength_comm F a b,
    add_comm, ← cornerCost]
  exact hg F z x p ⟨hX.2.1, hX.1, hX.2.2.mem_snd, hX.2.2.mem_fst⟩ b hb hbp a ha hap

/-- Chords with a common point off the edges cross there. -/
private theorem isCrossing_of_mem (hu : IsPlacing P u) (hv : IsPlacing Q v) (hnP : HasNoReturn P)
    (hnQ : HasNoReturn Q) (hPT : IsFull T P) (hQT : IsFull T Q) (hx : P.IsIncidence F x)
    (hz : Q.IsIncidence G z) (hp : p ∈ segment ℝ (place u x) (place u (P.partner F x)))
    (hp' : p ∈ segment ℝ (place v z) (place v (Q.partner G z))) (hp2 : p ∉ skeleton T 2) :
    F = G ∧ IsCrossing F (place u x) (place u (P.partner F x)) (place v z)
      (place v (Q.partner G z)) p := by
  have hin : ∀ {M : TetraComplex V} {R : M.Pattern} {w : Finset V × ℤ → ℝ} {H : Finset V}
      {y : Finset V × ℤ}, IsPlacing R w → IsFull T R → R.IsIncidence H y → p ≠ place w y := by
    rintro M R w H y hw hR hy rfl
    obtain ⟨s, hs, hHs, -⟩ := M.mem_triangles.1 hy.1
    exact hp2 ⟨y.1, (R.card_fst hy.2.1).le, ⟨s, hR.subset s hs, hy.2.2.trans hHs⟩,
      place_mem_cell hw hy.2.1⟩
  obtain ⟨hs, a, ha₀, ha₁, ha⟩ := (mem_chord_cases hu hnP hx hp).resolve_left fun h =>
    h.elim (hin hu hPT hx) (hin hu hPT hx.partner)
  obtain ⟨hs', b, hb₀, hb₁, hb⟩ := (mem_chord_cases hv hnQ hz hp').resolve_left fun h =>
    h.elim (hin hv hQT hz) (hin hv hQT hz.partner)
  exact ⟨Finset.ext fun w => (hs w).symm.trans (hs' w),
    ⟨a, ha₀, ha₁, fun w _ => ha w⟩, b, hb₀, hb₁, fun w _ => hb w⟩

omit [LinearOrder V] in
/-- An atom has an inner point. -/
private theorem openSegment_nonempty (i : Atom V) : (openSegment ℝ i.2.1 i.2.2).Nonempty :=
  ⟨(2⁻¹ : ℝ) • i.2.1 + (2⁻¹ : ℝ) • i.2.2, 2⁻¹, 2⁻¹, by norm_num, by norm_num, by norm_num, rfl⟩

omit [LinearOrder V] in
/-- An end of an atom is on it. -/
private theorem end_mem_segment {i : Atom V} (h : p = i.2.1 ∨ p = i.2.2) :
    p ∈ segment ℝ i.2.1 i.2.2 :=
  h.elim (· ▸ left_mem_segment ℝ _ _) (· ▸ right_mem_segment ℝ _ _)

/-- An atom lies in the trace of chords. -/
private theorem IsChordCut.segment_subset (hI : IsChordCut T P u τ' I) {i : Atom V} (hi : i ∈ I) :
    segment ℝ i.2.1 i.2.2 ⊆ chordSet P u := by
  rw [hI.cover]
  exact subset_biUnion_of_mem (u := fun i : Atom V => segment ℝ i.2.1 i.2.2) hi

/-- The atoms of a trace lie each in one of the two discs `D`, `D'` of its sphere, and at a
crossing on their common rim `C` one in each. -/
private structure IsHalved (I : Finset (Atom V)) (τ τ' C D D' : Set (V → ℝ)) : Prop where
  subset_or : ∀ i ∈ I, segment ℝ i.2.1 i.2.2 ⊆ D ∨ segment ℝ i.2.1 i.2.2 ⊆ D'
  not_both : ∀ i ∈ I, segment ℝ i.2.1 i.2.2 ⊆ D → ¬ segment ℝ i.2.1 i.2.2 ⊆ D'
  rim : ∀ p ∈ τ, p ∈ D → p ∈ D' → p ∈ τ' ∩ C
  crossing : ∀ p ∈ τ ∩ τ' ∩ C,
    ∃! i, (i ∈ I ∧ segment ℝ i.2.1 i.2.2 ⊆ D) ∧ (p = i.2.1 ∨ p = i.2.2)

/-- The atoms are halved. -/
private theorem isHalved (hI : IsChordCut T P u τ' I) (hτ : τ = chordSet P u)
    (hD : IsClosed D) (hD' : IsClosed D') (hτA : τ ⊆ D ∪ D') (hint : D ∩ D' = C)
    (hτC : τ ∩ C ⊆ τ')
    (hside : ∀ p ∈ C ∩ (τ ∩ τ'), ∀ a b, a ≠ b → p ∈ openSegment ℝ a b → segment ℝ a b ⊆ τ →
      openSegment ℝ a b ∩ τ' = {p} →
      openSegment ℝ a p ⊆ D \ C ∧ openSegment ℝ p b ⊆ D' \ C ∨
        openSegment ℝ a p ⊆ D' \ C ∧ openSegment ℝ p b ⊆ D \ C) :
    IsHalved I τ τ' C D D' := by
  have hseg : ∀ i ∈ I, segment ℝ i.2.1 i.2.2 ⊆ τ := fun i hi => hτ ▸ hI.segment_subset hi
  have hoff : ∀ i ∈ I, Disjoint (openSegment ℝ i.2.1 i.2.2) C := fun i hi =>
    disjoint_left.2 fun q hq hqC =>
      (hI.inner i hi q hq).1 (hτC ⟨hseg i hi (openSegment_subset_segment ℝ _ _ hq), hqC⟩)
  have hcl : ∀ {W : Set (V → ℝ)}, IsClosed W → ∀ i : Atom V,
      openSegment ℝ i.2.1 i.2.2 ⊆ W → segment ℝ i.2.1 i.2.2 ⊆ W := fun hW i h => by
    rw [← closure_openSegment]
    exact hW.closure_subset_iff.2 h
  refine ⟨fun i hi => ?_, fun i hi h h' => ?_, fun p hp h h' => ⟨hτC ⟨hp, hint.subset ⟨h, h'⟩⟩,
    hint.subset ⟨h, h'⟩⟩, fun p hp => ?_⟩
  · rcases NormalSurfaces.subset_or_subset_of_sides (convex_openSegment _ _).isPreconnected hD hD'
      ((openSegment_subset_segment ℝ _ _).trans ((hseg i hi).trans hτA)) hint.subset (hoff i hi)
      with ⟨h, -⟩ | ⟨h, -⟩
    exacts [Or.inl (hcl hD i h), Or.inr (hcl hD' i h)]
  · obtain ⟨q, hq⟩ := openSegment_nonempty i
    have hq' := openSegment_subset_segment ℝ _ _ hq
    exact disjoint_left.1 (hoff i hi) hq (hint.subset ⟨h hq', h' hq'⟩)
  obtain ⟨i, hi, j, hj, -, hip, hjp, hab, honly⟩ := hI.cut_two p ⟨hτ ▸ hp.1.1, hp.1.2⟩
  have hsub : segment ℝ i.2.1 j.2.2 ⊆ τ := by
    rw [← insert_endpoints_openSegment]
    refine insert_subset (hseg i hi (left_mem_segment ℝ _ _)) (insert_subset
      (hseg j hj (right_mem_segment ℝ _ _)) ((openSegment_subset_split hab).trans ?_))
    refine union_subset (union_subset ?_ ?_) ?_
    · rw [← hip]; exact (openSegment_subset_segment ℝ _ _).trans (hseg i hi)
    · exact singleton_subset_iff.2 hp.1.1
    · rw [← hjp]; exact (openSegment_subset_segment ℝ _ _).trans (hseg j hj)
  have honce : openSegment ℝ i.2.1 j.2.2 ∩ τ' = {p} := by
    refine Subset.antisymm (fun q hq => ?_) (singleton_subset_iff.2 ⟨hab, hp.1.2⟩)
    rcases openSegment_subset_split hab hq.1 with (h | h) | h
    · exact absurd hq.2 (hI.inner i hi q (hip.symm ▸ h)).1
    · exact h
    · exact absurd hq.2 (hI.inner j hj q (hjp.symm ▸ h)).1
  have hnot : ∀ k : Atom V, openSegment ℝ k.2.1 k.2.2 ⊆ D' \ C →
      ¬ segment ℝ k.2.1 k.2.2 ⊆ D := by
    intro k hk h
    obtain ⟨q, hq⟩ := openSegment_nonempty k
    exact (hk hq).2 (hint.subset ⟨h (openSegment_subset_segment ℝ _ _ hq), (hk hq).1⟩)
  have hne : i.2.1 ≠ j.2.2 := fun e => hI.ne i hi <| by
    rw [← e, openSegment_same, mem_singleton_iff] at hab
    exact hab.symm.trans hip.symm
  rcases hside p ⟨hp.2, hp.1⟩ _ _ hne hab hsub honce with ⟨h, h'⟩ | ⟨h', h⟩
  · rw [← hip] at h
    rw [← hjp] at h'
    refine ⟨i, ⟨⟨hi, hcl hD i (h.trans sdiff_subset)⟩, Or.inr hip.symm⟩, ?_⟩
    rintro k ⟨⟨hk, hkD⟩, he⟩
    exact (honly k hk he).resolve_right fun e => hnot j h' (e ▸ hkD)
  · rw [← hjp] at h
    rw [← hip] at h'
    refine ⟨j, ⟨⟨hj, hcl hD j (h.trans sdiff_subset)⟩, Or.inl hjp.symm⟩, ?_⟩
    rintro k ⟨⟨hk, hkD⟩, he⟩
    exact (honly k hk he).resolve_left fun e => hnot i h' (e ▸ hkD)

/-- An end of an atom off the edges is a cut. -/
private theorem IsChordCut.end_mem (hI : IsChordCut T P u τ' I) (hu : IsPlacing P u)
    (hPT : IsFull T P) {i : Atom V} (hi : i ∈ I) (hp : p = i.2.1 ∨ p = i.2.2)
    (hp2 : p ∉ skeleton T 2) : p ∈ τ' := by
  obtain ⟨x, hx, -, h₁, h₂⟩ := hI.exists_chord i hi
  have hpl : ∀ {y}, P.IsIncidence i.1 y → p ≠ place u y := by
    rintro y hy rfl
    obtain ⟨s, hs, hFs, -⟩ := K.mem_triangles.1 hy.1
    exact hp2 ⟨y.1, (P.card_fst hy.2.1).le, ⟨s, hPT.subset s hs, hy.2.2.trans hFs⟩,
      place_mem_cell hu hy.2.1⟩
  rcases hp with rfl | rfl
  exacts [((h₁.resolve_left (hpl hx))).resolve_left (hpl hx.partner),
    ((h₂.resolve_left (hpl hx))).resolve_left (hpl hx.partner)]

/-- The atom at an edge point of a triangle. -/
private theorem IsChordCut.exists_at (hI : IsChordCut T P u τ' I) (hu : IsPlacing P u)
    (hPT : IsFull T P) (hR : Realises T P u (chordSet P u))
    (hp : p ∈ chordSet P u ∩ skeleton T 2) (hF : F.card = 3) (hFT : ∃ s ∈ T, F ⊆ s)
    (hpF : p ∈ cell F) : ∃! i, i ∈ I ∧ i.1 = F ∧ (p = i.2.1 ∨ p = i.2.2) := by
  obtain ⟨x, hx, rfl⟩ := hR.edge_points.subset hp
  have hxF := subset_of_place_mem_cell hu hx hpF
  obtain ⟨s, hs, hFs⟩ := hFT
  exact hI.edge_unique F x
    ⟨K.mem_triangles.2 ⟨s, hPT.complete x hx s hs (hxF.trans hFs), hFs, hF⟩, hx, hxF⟩

/-- The weight and energy of a pattern in its atoms, split by the discs. -/
private theorem cost_split (hu : IsPlacing P u) (hI : IsChordCut T P u τ' I)
    (hh : IsHalved I τ τ' C D D') (hτA : τ ⊆ D ∪ D') (hτ : τ = chordSet P u)
    (hR : Realises T P u (chordSet P u)) (hin : Disjoint (τ ∩ τ') (skeleton T 2))
    [DecidableEq (V → ℝ)] [DecidablePred (· ∈ D)] [DecidablePred (· ∈ D')]
    [DecidablePred fun i : Atom V => segment ℝ i.2.1 i.2.2 ⊆ D]
    [DecidablePred fun i : Atom V => segment ℝ i.2.1 i.2.2 ⊆ D'] :
    P.weight = ((P.pts.image (place u)).filter (· ∈ D)).card +
        ((P.pts.image (place u)).filter (· ∈ D')).card ∧
      energy P u = ((∑ p ∈ (P.pts.image (place u)).filter (· ∈ D), placeBarrier p) +
          ∑ i ∈ I.filter (fun i => segment ℝ i.2.1 i.2.2 ⊆ D), chordLength i.1 i.2.1 i.2.2) +
        ((∑ p ∈ (P.pts.image (place u)).filter (· ∈ D'), placeBarrier p) +
          ∑ i ∈ I.filter (fun i => segment ℝ i.2.1 i.2.2 ⊆ D'), chordLength i.1 i.2.1 i.2.2) := by
  classical
  set E := P.pts.image (place u)
  have hE : ∀ p ∈ E, p ∈ τ ∧ p ∈ skeleton T 2 := fun p hp => by
    rw [← Finset.mem_coe, Finset.coe_image, ← hR.edge_points] at hp
    exact ⟨hτ ▸ hp.1, hp.2⟩
  have e₁ : E.filter (fun p => ¬ p ∈ D) = E.filter (· ∈ D') := Finset.filter_congr fun p hp =>
    ⟨fun h => ((hτA (hE p hp).1).resolve_left h), fun h' h => disjoint_left.1 hin
      ⟨(hE p hp).1, (hh.rim p (hE p hp).1 h h').1⟩ (hE p hp).2⟩
  have e₂ : I.filter (fun i => ¬ segment ℝ i.2.1 i.2.2 ⊆ D) =
      I.filter (fun i => segment ℝ i.2.1 i.2.2 ⊆ D') := Finset.filter_congr fun i hi =>
    ⟨fun h => (hh.subset_or i hi).resolve_left h, fun h' h => hh.not_both i hi h h'⟩
  constructor
  · rw [← e₁, Finset.card_filter_add_card_filter_not,
      Finset.card_image_of_injOn (injOn_place hu)]
    rfl
  · rw [← e₁, ← e₂, add_add_add_comm, Finset.sum_filter_add_sum_filter_not,
      Finset.sum_filter_add_sum_filter_not, hI.length_sum,
      Finset.sum_image (injOn_place hu), energy, add_comm]
    exact congrArg (· + _) (Finset.sum_congr rfl fun x hx => (placeBarrier_place hu hx).symm)

/-- The atoms of the first trace in `D` and of the second in `E`. -/
private def chosenAtoms (I J : Finset (Atom V)) (D E : Set (V → ℝ)) : Finset (Atom V) :=
  open Classical in
  I.filter (fun i => segment ℝ i.2.1 i.2.2 ⊆ D) ∪ J.filter (fun i => segment ℝ i.2.1 i.2.2 ⊆ E)

/-- The chosen atoms. -/
private theorem mem_chosenAtoms {I J : Finset (Atom V)} {D E : Set (V → ℝ)} {i : Atom V} :
    i ∈ chosenAtoms I J D E ↔
      i ∈ I ∧ segment ℝ i.2.1 i.2.2 ⊆ D ∨ i ∈ J ∧ segment ℝ i.2.1 i.2.2 ⊆ E := by
  classical simp [chosenAtoms]

variable {J : Finset (Atom V)} {E E' : Set (V → ℝ)}

/-- An atom of one pattern is none of the other. -/
private theorem notMem_of_isChordCut (hI : IsChordCut T P u (chordSet Q v) I)
    (hJ : IsChordCut T Q v (chordSet P u) J) {i : Atom V} (hi : i ∈ I) : i ∉ J := fun hi' => by
  obtain ⟨z, hz⟩ := openSegment_nonempty i
  exact (hI.inner i hi z hz).1 (hJ.segment_subset hi' (openSegment_subset_segment ℝ _ _ hz))

/-- The union of the chosen atoms. -/
private theorem atomUnion_chosenAtoms (hI : IsChordCut T P u (chordSet Q v) I)
    (hJ : IsChordCut T Q v (chordSet P u) J)
    (hhI : IsHalved I (chordSet P u) (chordSet Q v) C D D')
    (hhJ : IsHalved J (chordSet Q v) (chordSet P u) C E E') :
    atomUnion (chosenAtoms I J D E) = chordSet P u ∩ D ∪ chordSet Q v ∩ E := by
  refine Subset.antisymm (iUnion₂_subset fun i hi => ?_) ?_
  · rcases mem_chosenAtoms.1 hi with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    exacts [subset_union_of_subset_left (subset_inter (hI.segment_subset h₁) h₂) _,
      subset_union_of_subset_right (subset_inter (hJ.segment_subset h₁) h₂) _]
  rintro z (⟨hz, hzD⟩ | ⟨hz, hzE⟩)
  · obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 (hI.cover.subset hz)
    rcases hhI.subset_or i hi with hd | hd
    · exact mem_iUnion₂.2 ⟨i, mem_chosenAtoms.2 (Or.inl ⟨hi, hd⟩), hzi⟩
    obtain ⟨hzτ', hzC⟩ := hhI.rim z hz hzD (hd hzi)
    obtain ⟨j, ⟨hj, he⟩, -⟩ := hhI.crossing z ⟨⟨hz, hzτ'⟩, hzC⟩
    exact mem_iUnion₂.2 ⟨j, mem_chosenAtoms.2 (Or.inl hj),
      he.elim (· ▸ left_mem_segment ℝ _ _) (· ▸ right_mem_segment ℝ _ _)⟩
  · obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 (hJ.cover.subset hz)
    rcases hhJ.subset_or i hi with hd | hd
    · exact mem_iUnion₂.2 ⟨i, mem_chosenAtoms.2 (Or.inr ⟨hi, hd⟩), hzi⟩
    obtain ⟨hzτ, hzC⟩ := hhJ.rim z hz hzE (hd hzi)
    obtain ⟨j, ⟨hj, he⟩, -⟩ := hhJ.crossing z ⟨⟨hz, hzτ⟩, hzC⟩
    exact mem_iUnion₂.2 ⟨j, mem_chosenAtoms.2 (Or.inr hj),
      he.elim (· ▸ left_mem_segment ℝ _ _) (· ▸ right_mem_segment ℝ _ _)⟩

/-- **The chosen atoms are a trace of atoms.** -/
private theorem isAtomTrace_chosenAtoms (hP : IsBadPattern T K P) (hQ : IsBadPattern T L Q)
    (hu : IsPlacing P u) (hv : IsPlacing Q v) (hτt : IsTrace T (chordSet P u))
    (hτt' : IsTrace T (chordSet Q v)) (hRP : Realises T P u (chordSet P u))
    (hRQ : Realises T Q v (chordSet Q v))
    (hin : Disjoint (chordSet P u ∩ chordSet Q v) (skeleton T 2))
    (hI : IsChordCut T P u (chordSet Q v) I) (hJ : IsChordCut T Q v (chordSet P u) J)
    (hhI : IsHalved I (chordSet P u) (chordSet Q v) C D D')
    (hhJ : IsHalved J (chordSet Q v) (chordSet P u) C E E')
    (hdisc : ∀ {w}, w ∈ chordSet Q v → w ∈ D → w ∈ C) :
    IsAtomTrace T (chosenAtoms I J D E) := by
  have hτ₁ := atomUnion_chosenAtoms hI hJ hhI hhJ
  have hmix : ∀ i ∈ I, ∀ z ∈ segment ℝ i.2.1 i.2.2, z ∈ chordSet Q v → z = i.2.1 ∨ z = i.2.2 := by
    intro i hi z hz hz'
    rw [← insert_endpoints_openSegment] at hz
    exact hz.imp_right fun h => h.resolve_right fun h => (hI.inner i hi z h).1 hz'
  have hmix' : ∀ i ∈ J, ∀ z ∈ segment ℝ i.2.1 i.2.2, z ∈ chordSet P u →
      z = i.2.1 ∨ z = i.2.2 := by
    intro i hi z hz hz'
    rw [← insert_endpoints_openSegment] at hz
    exact hz.imp_right fun h => h.resolve_right fun h => (hJ.inner i hi z h).1 hz'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i hi => (mem_chosenAtoms.1 hi).elim (fun h => hI.ne i h.1) fun h => hJ.ne i h.1
  · exact fun i hi => (mem_chosenAtoms.1 hi).elim
      (fun h => card_of_mem_triangles (hI.exists_chord i h.1).choose_spec.1.1)
      fun h => card_of_mem_triangles (hJ.exists_chord i h.1).choose_spec.1.1
  · intro i hi
    rcases mem_chosenAtoms.1 hi with ⟨hi, -⟩ | ⟨hi, -⟩
    · obtain ⟨x, hx, -⟩ := hI.exists_chord i hi
      obtain ⟨s, hs, hFs, -⟩ := K.mem_triangles.1 hx.1
      exact ⟨s, hP.1.subset s hs, hFs⟩
    · obtain ⟨x, hx, -⟩ := hJ.exists_chord i hi
      obtain ⟨s, hs, hFs, -⟩ := L.mem_triangles.1 hx.1
      exact ⟨s, hQ.1.subset s hs, hFs⟩
  · intro i hi
    rcases mem_chosenAtoms.1 hi with ⟨hi, -⟩ | ⟨hi, -⟩
    · obtain ⟨x, hx, hsub, -⟩ := hI.exists_chord i hi
      exact hsub.trans ((convex_cell _).segment_subset (cell_mono hx.2.2
        (place_mem_cell hu hx.2.1)) (cell_mono hx.partner.2.2 (place_mem_cell hu hx.partner.2.1)))
    · obtain ⟨x, hx, hsub, -⟩ := hJ.exists_chord i hi
      exact hsub.trans ((convex_cell _).segment_subset (cell_mono hx.2.2
        (place_mem_cell hv hx.2.1)) (cell_mono hx.partner.2.2 (place_mem_cell hv hx.partner.2.1)))
  · exact fun i hi z hz => (mem_chosenAtoms.1 hi).elim (fun h => (hI.inner i h.1 z hz).2)
      fun h => (hJ.inner i h.1 z hz).2
  · exact fun i hi => (mem_chosenAtoms.1 hi).elim
      (fun h => (hI.segment_subset h.1).trans hτt.subset_interior)
      fun h => (hJ.segment_subset h.1).trans hτt'.subset_interior
  · exact fun i hi z hz => (mem_chosenAtoms.1 hi).elim
      (fun h => hτt.avoids_vertices z (hI.segment_subset h.1 hz))
      fun h => hτt'.avoids_vertices z (hJ.segment_subset h.1 hz)
  · intro i hi j hj hij z hz
    rcases mem_chosenAtoms.1 hi with ⟨hi, -⟩ | ⟨hi, -⟩ <;>
      rcases mem_chosenAtoms.1 hj with ⟨hj, -⟩ | ⟨hj, -⟩
    exacts [hI.meet i hi j hj hij z hz, hmix i hi z hz.1 (hJ.segment_subset hj hz.2),
      hmix' i hi z hz.1 (hI.segment_subset hj hz.2), hJ.meet i hi j hj hij z hz]
  · -- one at each edge point of a triangle
    intro z hz F hF hFT hzF
    rw [hτ₁] at hz
    rcases hz with ⟨⟨hzτ, hzD⟩ | ⟨hzτ, hzE⟩, hz2⟩
    · have hzτ' : z ∉ chordSet Q v := fun h => disjoint_left.1 hin ⟨hzτ, h⟩ hz2
      obtain ⟨i, ⟨hi, hiF, hie⟩, hu'⟩ := hI.exists_at hu hP.1 hRP ⟨hzτ, hz2⟩ hF hFT hzF
      have hid : segment ℝ i.2.1 i.2.2 ⊆ D := (hhI.subset_or i hi).resolve_right fun hd =>
        hzτ' (hhI.rim z hzτ hzD (hd (end_mem_segment hie))).1
      refine ⟨i, ⟨mem_chosenAtoms.2 (Or.inl ⟨hi, hid⟩), hiF, hie⟩, fun k ⟨hk, hkF, hke⟩ => ?_⟩
      rcases mem_chosenAtoms.1 hk with ⟨hk, -⟩ | ⟨hk, -⟩
      exacts [hu' k ⟨hk, hkF, hke⟩, absurd (hJ.segment_subset hk (end_mem_segment hke)) hzτ']
    · have hzτ' : z ∉ chordSet P u := fun h => disjoint_left.1 hin ⟨h, hzτ⟩ hz2
      obtain ⟨i, ⟨hi, hiF, hie⟩, hu'⟩ := hJ.exists_at hv hQ.1 hRQ ⟨hzτ, hz2⟩ hF hFT hzF
      have hid : segment ℝ i.2.1 i.2.2 ⊆ E := (hhJ.subset_or i hi).resolve_right fun hd =>
        hzτ' (hhJ.rim z hzτ hzE (hd (end_mem_segment hie))).1
      refine ⟨i, ⟨mem_chosenAtoms.2 (Or.inr ⟨hi, hid⟩), hiF, hie⟩, fun k ⟨hk, hkF, hke⟩ => ?_⟩
      rcases mem_chosenAtoms.1 hk with ⟨hk, -⟩ | ⟨hk, -⟩
      exacts [absurd (hI.segment_subset hk (end_mem_segment hke)) hzτ', hu' k ⟨hk, hkF, hke⟩]
  · -- two at the others
    intro i hi z hzi hz2
    rcases mem_chosenAtoms.1 hi with ⟨hi', hid⟩ | ⟨hi', hid⟩
    · -- turn to the second trace
      have hzτ : z ∈ chordSet P u := hI.segment_subset hi' (end_mem_segment hzi)
      have hzτ' : z ∈ chordSet Q v := hI.end_mem hu hP.1 hi' hzi hz2
      have hzC := hdisc hzτ' (hid (end_mem_segment hzi))
      obtain ⟨j, ⟨⟨hj, hjd⟩, hje⟩, hju⟩ := hhJ.crossing z ⟨⟨hzτ', hzτ⟩, hzC⟩
      obtain ⟨i₁, -, hiu⟩ := hhI.crossing z ⟨⟨hzτ, hzτ'⟩, hzC⟩
      refine ⟨j, ⟨mem_chosenAtoms.2 (Or.inr ⟨hj, hjd⟩),
          fun e => notMem_of_isChordCut hI hJ hi' (e ▸ hj), hje⟩,
        fun k ⟨hk, hki, hke⟩ => ?_⟩
      rcases mem_chosenAtoms.1 hk with hk | hk
      exacts [absurd ((hiu k ⟨hk, hke⟩).trans (hiu i ⟨⟨hi', hid⟩, hzi⟩).symm) hki,
        hju k ⟨hk, hke⟩]
    · have hzτ' : z ∈ chordSet Q v := hJ.segment_subset hi' (end_mem_segment hzi)
      have hzτ : z ∈ chordSet P u := hJ.end_mem hv hQ.1 hi' hzi hz2
      by_cases hzC : z ∈ C
      · obtain ⟨j, ⟨⟨hj, hjd⟩, hje⟩, hju⟩ := hhI.crossing z ⟨⟨hzτ, hzτ'⟩, hzC⟩
        obtain ⟨i₁, -, hiu⟩ := hhJ.crossing z ⟨⟨hzτ', hzτ⟩, hzC⟩
        refine ⟨j, ⟨mem_chosenAtoms.2 (Or.inl ⟨hj, hjd⟩),
            fun e => notMem_of_isChordCut hI hJ hj (e ▸ hi'), hje⟩,
          fun k ⟨hk, hki, hke⟩ => ?_⟩
        rcases mem_chosenAtoms.1 hk with hk | hk
        exacts [hju k ⟨hk, hke⟩,
          absurd ((hiu k ⟨hk, hke⟩).trans (hiu i ⟨⟨hi', hid⟩, hzi⟩).symm) hki]
      -- straight on
      obtain ⟨a, ha, b, hb, -, hae, hbe, -, honly⟩ := hJ.cut_two z ⟨hzτ', hzτ⟩
      have hE : ∀ k ∈ J, (z = k.2.1 ∨ z = k.2.2) → k ∈ chosenAtoms I J D E := fun k hk hke =>
        mem_chosenAtoms.2 (Or.inr ⟨hk,
        (hhJ.subset_or k hk).resolve_right fun hd =>
          hzC (hhJ.rim z hzτ' (hid (end_mem_segment hzi)) (hd (end_mem_segment hke))).2⟩)
      have hab : a ≠ b := fun e => hJ.ne a ha (by subst e; exact hbe.trans hae.symm)
      have honlyN : ∀ k ∈ chosenAtoms I J D E, (z = k.2.1 ∨ z = k.2.2) → k = a ∨ k = b :=
          fun k hk hke => by
        rcases mem_chosenAtoms.1 hk with ⟨hk, hkd⟩ | ⟨hk, -⟩
        exacts [absurd (hdisc hzτ' (hkd (end_mem_segment hke))) hzC, honly k hk hke]
      rcases honly i hi' hzi with rfl | rfl
      · exact ⟨b, ⟨hE b hb (Or.inl hbe.symm), hab.symm, Or.inl hbe.symm⟩,
          fun k ⟨hk, hki, hke⟩ => (honlyN k hk hke).resolve_left hki⟩
      · exact ⟨a, ⟨hE a ha (Or.inr hae.symm), hab, Or.inr hae.symm⟩,
          fun k ⟨hk, hki, hke⟩ => (honlyN k hk hke).resolve_right hki⟩

/-- **The gain of a corner** at a crossing between atoms of the two patterns. -/
private theorem le_cornerCost (hu : IsPlacing P u) (hv : IsPlacing Q v) (hnP : HasNoReturn P)
    (hnQ : HasNoReturn Q) (hP : IsFull T P) (hQ : IsFull T Q)
    (hin : Disjoint (chordSet P u ∩ chordSet Q v) (skeleton T 2))
    (hI : IsChordCut T P u (chordSet Q v) I) (hJ : IsChordCut T Q v (chordSet P u) J)
    {i j : Atom V} (hi : i ∈ I) (hj : j ∈ J) {a y b : V → ℝ}
    (ha : a = i.2.1 ∧ y = i.2.2 ∨ a = i.2.2 ∧ y = i.2.1)
    (hb : y = j.2.1 ∧ b = j.2.2 ∨ y = j.2.2 ∧ b = j.2.1) {g : ℝ} (hg : IsGainBound P u Q v g) :
    i.1 = j.1 ∧ a ≠ b ∧ g ≤ cornerCost i.1 a y b := by
  obtain ⟨hai, hiy⟩ : (a = i.2.1 ∨ a = i.2.2) ∧ (y = i.2.1 ∨ y = i.2.2) :=
    ha.elim (fun h => ⟨Or.inl h.1, Or.inr h.2⟩) fun h => ⟨Or.inr h.1, Or.inl h.2⟩
  obtain ⟨hjy, hbj⟩ : (y = j.2.1 ∨ y = j.2.2) ∧ (b = j.2.1 ∨ b = j.2.2) :=
    hb.elim (fun h => ⟨Or.inl h.1, Or.inr h.2⟩) fun h => ⟨Or.inr h.1, Or.inl h.2⟩
  obtain ⟨xi, hxi, hsi, hi₁, hi₂⟩ := hI.exists_chord i hi
  obtain ⟨xj, hxj, hsj, hj₁, hj₂⟩ := hJ.exists_chord j hj
  have hy : y ∈ chordSet P u ∩ chordSet Q v :=
    ⟨hI.segment_subset hi (end_mem_segment hiy), hJ.segment_subset hj (end_mem_segment hjy)⟩
  obtain ⟨hF, hcr⟩ := isCrossing_of_mem hu hv hnP hnQ hP hQ hxi hxj (hsi (end_mem_segment hiy))
    (hsj (end_mem_segment hjy)) (disjoint_left.1 hin hy)
  refine ⟨hF, fun e => ?_, ?_⟩
  · obtain ⟨w, hw⟩ := openSegment_nonempty i
    refine (hI.inner i hi w hw).1 (hJ.segment_subset hj ?_)
    have h₁ : openSegment ℝ i.2.1 i.2.2 = openSegment ℝ a y := by
      rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [rfl, openSegment_symm ℝ _ _]
    have h₂ : segment ℝ j.2.1 j.2.2 = segment ℝ y b := by
      rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [rfl, segment_symm ℝ _ _]
    rw [h₂, segment_symm, ← e]
    exact openSegment_subset_segment ℝ _ _ (h₁ ▸ hw)
  have hmk : ∀ {M : TetraComplex V} {R : M.Pattern} {w : Finset V × ℤ → ℝ}
      {M' : TetraComplex V} {R' : M'.Pattern} {w' : Finset V × ℤ → ℝ} {H : Finset V} {y₀}
      {c : V → ℝ}, IsPlacing R w → IsPlacing R' w' → HasNoReturn R → HasNoReturn R' →
      IsFull T R → IsFull T R' → R.IsIncidence H y₀ →
      c ∈ segment ℝ (place w y₀) (place w (R.partner H y₀)) →
      (c = place w y₀ ∨ c = place w (R.partner H y₀) ∨
        c ∈ chordSet R' w' ∧ c ∉ skeleton T 2) →
      IsMark R' w' H (place w y₀) (place w (R.partner H y₀)) c := by
    intro M R w M' R' w' H y₀ c hw hw' hn hn' hR hR' hy₀ hc hor
    refine hor.imp id (Or.imp id fun ⟨hc', hc2⟩ => ?_)
    obtain ⟨⟨G, z⟩, hz, hcz⟩ := mem_iUnion₂.1 hc'
    obtain ⟨rfl, hX⟩ := isCrossing_of_mem hw hw' hn hn' hR hR' hy₀
      (Pattern.mem_incidences.1 hz) hc hcz hc2
    exact ⟨z, Pattern.mem_incidences.1 hz, hX⟩
  have hne : ∀ {H : Finset V} {c : V → ℝ}, c ∈ cell H → y ∈ cell H → c ≠ y →
      ∃ w ∈ H, c w ≠ y w := fun {H c} hc hy hcy => by
    by_contra hall
    push Not at hall
    exact hcy (funext fun w => if hw : w ∈ H then hall w hw else by rw [hc.1 w hw, hy.1 w hw])
  have hcell : ∀ {M : TetraComplex V} {R : M.Pattern} {w : Finset V × ℤ → ℝ} {H : Finset V} {y₀},
      IsPlacing R w → R.IsIncidence H y₀ →
        segment ℝ (place w y₀) (place w (R.partner H y₀)) ⊆ cell H := fun hw hy₀ =>
    (convex_cell _).segment_subset (cell_mono hy₀.2.2 (place_mem_cell hw hy₀.2.1))
      (cell_mono hy₀.partner.2.2 (place_mem_cell hw hy₀.partner.2.1))
  have hay : a ≠ y := by
    rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hI.ne i hi, (hI.ne i hi).symm]
  have hby : b ≠ y := by
    rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [(hJ.ne j hj).symm, hJ.ne j hj]
  have hci := hcell hu hxi
  have hcj := hcell hv hxj
  refine hg i.1 xi xj y ⟨hxi, hF ▸ hxj, hF ▸ hcr⟩ a
    (hmk hu hv hnP hnQ hP hQ hxi (hsi (end_mem_segment hai)) ?_)
    (hne (hci (hsi (end_mem_segment hai))) (hci (hsi (end_mem_segment hiy))) hay) b ?_
    (hne (hF ▸ hcj (hsj (end_mem_segment hbj))) (hF ▸ hcj (hsj (end_mem_segment hjy))) hby)
  · have hor : a = place u xi ∨ a = place u (P.partner i.1 xi) ∨ a ∈ chordSet Q v := by
      rcases hai with rfl | rfl
      exacts [hi₁, hi₂]
    exact hor.imp id (Or.imp id fun ha' =>
      ⟨ha', disjoint_left.1 hin ⟨hI.segment_subset hi (end_mem_segment hai), ha'⟩⟩)
  · rw [hF]
    refine hmk hv hu hnQ hnP hQ hP hxj (hsj (end_mem_segment hbj)) ?_
    have hor : b = place v xj ∨ b = place v (Q.partner j.1 xj) ∨ b ∈ chordSet P u := by
      rcases hbj with rfl | rfl
      exacts [hj₁, hj₂]
    exact hor.imp id (Or.imp id fun hb' =>
      ⟨hb', disjoint_left.1 hin ⟨hb', hJ.segment_subset hj (end_mem_segment hbj)⟩⟩)

open Classical in
/-- **The bookkeeping**: the chosen atoms weigh no more and are no longer than the second trace. -/
private theorem lighter_or_shorter (hv : IsPlacing Q v)
    (hRP : Realises T P u (chordSet P u)) (hRQ : Realises T Q v (chordSet Q v))
    (hin : Disjoint (chordSet P u ∩ chordSet Q v) (skeleton T 2))
    (hI : IsChordCut T P u (chordSet Q v) I) (hJ : IsChordCut T Q v (chordSet P u) J)
    (hhI : IsHalved I (chordSet P u) (chordSet Q v) C D D')
    (hhJ : IsHalved J (chordSet Q v) (chordSet P u) C E E')
    (hτB : chordSet Q v ⊆ E ∪ E')
    (hDQ : D ∩ chordSet Q v ⊆ chordSet P u) (hEP : E' ∩ chordSet P u ⊆ chordSet Q v)
    (hcost : discCost (P.pts.image (place u) ∪ Q.pts.image (place v)) (I ∪ J) D ≤
      discCost (P.pts.image (place u) ∪ Q.pts.image (place v)) (I ∪ J) E')
    {n : ℕ} {e g : ℝ} (hn : n ≤ (atomUnion (chosenAtoms I J D E) ∩ skeleton T 2).ncard)
    (he : e + g ≤ (∑ᶠ p ∈ atomUnion (chosenAtoms I J D E) ∩ skeleton T 2, placeBarrier p) +
      ∑ k ∈ chosenAtoms I J D E, chordLength k.1 k.2.1 k.2.2) :
    n < max P.weight Q.weight ∨
      n ≤ max P.weight Q.weight ∧ e + g ≤ max (energy P u) (energy Q v) := by
  have hin' : Disjoint (chordSet Q v ∩ chordSet P u) (skeleton T 2) :=
    inter_comm (chordSet P u) _ ▸ hin
  obtain ⟨hNQ, hLQ⟩ := cost_split hv hJ hhJ hτB rfl hRQ hin'
  set EP := P.pts.image (place u)
  set EQ := Q.pts.image (place v)
  have hEP₂ : (↑EP : Set (V → ℝ)) = chordSet P u ∩ skeleton T 2 := by
    rw [Finset.coe_image, hRP.edge_points]
  have hEQ₂ : (↑EQ : Set (V → ℝ)) = chordSet Q v ∩ skeleton T 2 := by
    rw [Finset.coe_image, hRQ.edge_points]
  have e₁ : (EP ∪ EQ).filter (· ∈ D) = EP.filter (· ∈ D) := by
    rw [Finset.filter_union, Finset.union_eq_left]
    intro z hz
    obtain ⟨hz, hzD⟩ := Finset.mem_filter.1 hz
    obtain ⟨hzτ', hz2⟩ := hEQ₂.subset hz
    exact absurd hz2 (disjoint_left.1 hin ⟨hDQ ⟨hzD, hzτ'⟩, hzτ'⟩)
  have e₂ : (EP ∪ EQ).filter (· ∈ E') = EQ.filter (· ∈ E') := by
    rw [Finset.filter_union, Finset.union_eq_right]
    intro z hz
    obtain ⟨hz, hzE⟩ := Finset.mem_filter.1 hz
    obtain ⟨hzτ, hz2⟩ := hEP₂.subset hz
    exact absurd hz2 (disjoint_left.1 hin ⟨hzτ, hEP ⟨hzE, hzτ⟩⟩)
  have e₃ : (I ∪ J).filter (fun i => segment ℝ i.2.1 i.2.2 ⊆ D) =
      I.filter fun i => segment ℝ i.2.1 i.2.2 ⊆ D := by
    rw [Finset.filter_union, Finset.union_eq_left]
    intro k hk
    obtain ⟨hk, hkD⟩ := Finset.mem_filter.1 hk
    obtain ⟨w, hw⟩ := openSegment_nonempty k
    have hw' := openSegment_subset_segment ℝ _ _ hw
    exact absurd (hDQ ⟨hkD hw', hJ.segment_subset hk hw'⟩) (hJ.inner k hk w hw).1
  have e₄ : (I ∪ J).filter (fun i => segment ℝ i.2.1 i.2.2 ⊆ E') =
      J.filter fun i => segment ℝ i.2.1 i.2.2 ⊆ E' := by
    rw [Finset.filter_union, Finset.union_eq_right]
    intro k hk
    obtain ⟨hk, hkE⟩ := Finset.mem_filter.1 hk
    obtain ⟨w, hw⟩ := openSegment_nonempty k
    have hw' := openSegment_subset_segment ℝ _ _ hw
    exact absurd (hEP ⟨hkE hw', hI.segment_subset hk hw'⟩) (hI.inner k hk w hw).1
  have e₅ : atomUnion (chosenAtoms I J D E) ∩ skeleton T 2 =
      ↑(EP.filter (· ∈ D) ∪ EQ.filter (· ∈ E)) := by
    rw [atomUnion_chosenAtoms hI hJ hhI hhJ, Finset.coe_union, Finset.coe_filter,
      Finset.coe_filter]
    ext z
    simp only [mem_inter_iff, mem_union, mem_ofPred_eq, ← Finset.mem_coe, hEP₂, hEQ₂]
    tauto
  have hdd : Disjoint (EP.filter (· ∈ D)) (EQ.filter (· ∈ E)) := Finset.disjoint_left.2
    fun z hz hz' => disjoint_left.1 hin ⟨(hEP₂.subset (Finset.mem_filter.1 hz).1).1,
      (hEQ₂.subset (Finset.mem_filter.1 hz').1).1⟩ (hEP₂.subset (Finset.mem_filter.1 hz).1).2
  rw [e₅, Set.ncard_coe_finset, Finset.card_union_of_disjoint hdd] at hn
  rw [e₅, finsum_mem_coe_finset, Finset.sum_union hdd, chosenAtoms,
    Finset.sum_union (Finset.disjoint_left.2 fun k hk hk' => notMem_of_isChordCut hI hJ
      (Finset.mem_filter.1 hk).1 (Finset.mem_filter.1 hk').1)] at he
  simp only [discCost, e₁, e₂, e₃, e₄, Prod.Lex.toLex_le_toLex] at hcost
  have := le_max_right P.weight Q.weight
  rcases hcost with hlt | ⟨heq, hle⟩
  · exact Or.inl (by omega)
  · exact Or.inr ⟨by omega, by linarith [le_max_right (energy P u) (energy Q v)]⟩

open Classical in
/-- **One exchange**: a disc of the first sphere that costs no more than the one it replaces. -/
private theorem exists_better (hT : IsManifoldComplex T) (hP : IsBadPattern T K P)
    (hQ : IsBadPattern T L Q) (hu : IsPlacing P u) (hv : IsPlacing Q v) (hnP : HasNoReturn P)
    (hnQ : HasNoReturn Q) {q : Finset V → V → ℝ} {r r' : Finset V → Set (V → ℝ) → ℝ}
    (h : IsCrossingPair T (chordSet P u) (chordSet Q v) q r r')
    (hI : IsChordCut T P u (chordSet Q v) I) (hJ : IsChordCut T Q v (chordSet P u) J)
    (hx : IsDiscExchange (fill T (chordSet P u) q r) (fill T (chordSet Q v) q r') C D D' E E')
    (hS : IsBadSphere T (D ∪ E)) {g : ℝ} (hg : IsGainBound P u Q v g)
    (hcost : discCost (P.pts.image (place u) ∪ Q.pts.image (place v)) (I ∪ J) D ≤
      discCost (P.pts.image (place u) ∪ Q.pts.image (place v)) (I ∪ J) E') :
    ∃ (M : TetraComplex V) (R : M.Pattern) (w : Finset V × ℤ → ℝ), IsBadPattern T M R ∧
      IsPlacing R w ∧ (R.weight < max P.weight Q.weight ∨ R.weight ≤ max P.weight Q.weight ∧
        energy R w + g ≤ max (energy P u) (energy Q v)) := by
  obtain ⟨hτt, hRP, -⟩ := hP.hasBadFill_chordSet hT hnP hu
  obtain ⟨hτt', hRQ, -⟩ := hQ.hasBadFill_chordSet hT hnQ hv
  have hτA := hτt.subset_fill hT h.data
  have hτB := hτt'.subset_fill hT h.data'
  have hskA := (hτt.isRadialNear_fill hT h.data).1
  have hskB := (hτt'.isRadialNear_fill hT h.data').1
  have hDQ : D ∩ chordSet Q v ⊆ chordSet P u := fun z hz =>
    hskA.subset ⟨hx.union_left.subset (Or.inl hz.1), hτt'.subset_skeleton hz.2⟩
  have hEP : E' ∩ chordSet P u ⊆ chordSet Q v := fun z hz =>
    hskB.subset ⟨hx.union_right.subset (Or.inr hz.1), hτt.subset_skeleton hz.2⟩
  have hhI : IsHalved I (chordSet P u) (chordSet Q v) C D D' := isHalved hI rfl hx.isClosed_left
    hx.isClosed_left' (hx.union_left ▸ hτA) hx.inter_left
    (fun z hz => hskB.subset ⟨(hx.subset_inter hz.2).2, hτt.subset_skeleton hz.1⟩)
    fun p hp a b => hx.crossing_side hT h hp.1 hp.2.1 hp.2.2
  have hhJ : IsHalved J (chordSet Q v) (chordSet P u) C E E' := isHalved hJ rfl hx.isClosed_right
    hx.isClosed_right' (hx.union_right ▸ hτB) hx.inter_right
    (fun z hz => hskA.subset ⟨(hx.subset_inter hz.2).1, hτt'.subset_skeleton hz.1⟩)
    fun p hp a b => hx.crossing_side' hT h hp.1 hp.2.1 hp.2.2
  have hA := isAtomTrace_chosenAtoms hP hQ hu hv hτt hτt' hRP hRQ h.avoid_edges hI hJ hhI hhJ
    fun hw hwD => hx.disc_inter.subset ⟨hwD, hτB hw⟩
  -- a corner on the rim
  obtain ⟨y, hyC, hyτ, hyτ'⟩ := hx.exists_crossing hT h
  obtain ⟨i, ⟨⟨hi, hid⟩, hiy⟩, -⟩ := hhI.crossing y ⟨⟨hyτ, hyτ'⟩, hyC⟩
  obtain ⟨j, ⟨⟨hj, hjd⟩, hjy⟩, -⟩ := hhJ.crossing y ⟨⟨hyτ', hyτ⟩, hyC⟩
  obtain ⟨a, ha⟩ : ∃ a, a = i.2.1 ∧ y = i.2.2 ∨ a = i.2.2 ∧ y = i.2.1 :=
    hiy.elim (fun e => ⟨_, Or.inr ⟨rfl, e⟩⟩) fun e => ⟨_, Or.inl ⟨rfl, e⟩⟩
  obtain ⟨b, hb⟩ : ∃ b, y = j.2.1 ∧ b = j.2.2 ∨ y = j.2.2 ∧ b = j.2.1 :=
    hjy.elim (fun e => ⟨_, Or.inl ⟨e, rfl⟩⟩) fun e => ⟨_, Or.inr ⟨e, rfl⟩⟩
  obtain ⟨hF, hab, hgain⟩ :=
    le_cornerCost hu hv hnP hnQ hP.1 hQ.1 h.avoid_edges hI hJ hi hj ha hb hg
  obtain ⟨M, R, w, hR, hw, hweight, hener⟩ := hA.exists_isBadPattern hT hS
    ((atomUnion_chosenAtoms hI hJ hhI hhJ).symm ▸ hx.isRadialNear hT h)
    (mem_chosenAtoms.2 (Or.inl ⟨hi, hid⟩)) (mem_chosenAtoms.2 (Or.inr ⟨hj, hjd⟩)) hF ha hb
    (fun e => notMem_of_isChordCut hI hJ hi (e ▸ hj)) hab hgain
  exact ⟨M, R, w, hR, hw, lighter_or_shorter hv hRP hRQ h.avoid_edges hI hJ hhI hhJ
    (hx.union_right ▸ hτB) hDQ hEP hcost hweight hener⟩

/-- **Bad patterns have exchanges.** -/
theorem hasExchange_isBadPattern (hT : IsManifoldComplex T) : HasExchange (IsBadPattern T) := by
  classical
  intro K L P u Q v hP hQ hu hv hnP hnQ hno ⟨F, x, z, p, hxz⟩ g hg
  obtain ⟨hfin, q, r, r', h⟩ := exists_isCrossingPair hT hP hQ hu hv hnP hnQ hno
  obtain ⟨hτ, hRP, hb⟩ := hP.hasBadFill_chordSet hT hnP hu
  obtain ⟨hτ', hRQ, hb'⟩ := hQ.hasBadFill_chordSet hT hnQ hv
  obtain ⟨I, hI⟩ := exists_isChordCut (X := chordSet Q v) hT hP hnP hu hfin h.avoid_edges
  obtain ⟨J, hJ⟩ := exists_isChordCut (X := chordSet P u) hT hQ hnQ hv (inter_comm _ _ ▸ hfin)
    (inter_comm (chordSet P u) _ ▸ h.avoid_edges)
  obtain ⟨c, hc, hcS, hcb⟩ := isBadSphere_fill hT hτ hb h.data
  obtain ⟨c', hc', hcS', hcb'⟩ := isBadSphere_fill hT hτ' hb' h.data'
  -- the crossing is a common point
  obtain ⟨y, hy, hy'⟩ : (chordSet P u ∩ chordSet Q v).Nonempty := by
    obtain ⟨hx, hz, ⟨a, ha₀, ha₁, ea⟩, b, hb₀, hb₁, eb⟩ := hxz
    refine ⟨fun w => if w ∈ F then p w else 0, mem_iUnion₂.2 ⟨(F, x),
      Pattern.mem_incidences.2 hx, ?_⟩, mem_iUnion₂.2 ⟨(F, z), Pattern.mem_incidences.2 hz, ?_⟩⟩
    · refine ⟨1 - a, a, by linarith, ha₀.le, by ring, funext fun w => ?_⟩
      by_cases hw : w ∈ F
      · simp [hw, ea w hw]
      · simp [hw, (cell_mono hx.2.2 (place_mem_cell hu hx.2.1)).1 w hw,
          (cell_mono hx.partner.2.2 (place_mem_cell hu hx.partner.2.1)).1 w hw]
    · refine ⟨1 - b, b, by linarith, hb₀.le, by ring, funext fun w => ?_⟩
      by_cases hw : w ∈ F
      · simp [hw, eb w hw]
      · simp [hw, (cell_mono hz.2.2 (place_mem_cell hv hz.2.1)).1 w hw,
          (cell_mono hz.partner.2.2 (place_mem_cell hv hz.partner.2.1)).1 w hw]
  have hval : ∀ {S : Set (polyhedron T)} {a : polyhedron T},
      (a : V → ℝ) ∈ Subtype.val '' S ↔ a ∈ S := Subtype.val_injective.mem_set_image
  have hmemA : ∀ a : polyhedron T, a ∈ (range fun s => c (s, 0)) ↔
      (a : V → ℝ) ∈ fill T (chordSet P u) q r := fun a => by rw [← hcS, hval]
  have hmemB : ∀ a : polyhedron T, a ∈ (range fun s => c' (s, 0)) ↔
      (a : V → ℝ) ∈ fill T (chordSet Q v) q r' := fun a => by rw [← hcS', hval]
  have hyA := hτ.subset_fill hT h.data hy
  have hyB := hτ'.subset_fill hT h.data' hy'
  set cost : Set (polyhedron T) → ℕ ×ₗ ℝ := fun D =>
    discCost (P.pts.image (place u) ∪ Q.pts.image (place v)) (I ∪ J) (Subtype.val '' D)
  obtain ⟨A, B, hAB, C, D, D', E, E', hCne, hC, hcomp, hD, hD', hE, hE', hAun, hAint, hBun,
      hBint, hDB, hle, hchart, c₃, hc₃, hc₃S, hc₃b⟩ :=
    exists_disc_exchange hc hc' rfl rfl hcb hcb'
      ⟨⟨y, ((isBadSphere_fill hT hτ hb h.data).subset_polyhedron hyA)⟩, (hmemA _).2 hyA,
        (hmemB _).2 hyB⟩
      (fun a ha => by
        obtain ⟨ψ, hψ, h0, h₁, h₂⟩ :=
          h.exists_pair_chart hT ((hmemA a).1 ha.1) ((hmemB a).1 ha.2)
        exact ⟨ψ, hψ, Subtype.ext h0, fun w => (hmemA _).trans (h₁ w),
          fun w => (hmemB _).trans (h₂ w)⟩)
      cost
      (fun D₁ D₂ hD => discCost_mono (fun w hw w' => by
        rcases Finset.mem_union.1 hw with hw | hw <;>
          obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.1 hw
        exacts [(place_mem_cell hu hx₀).2.1 w', (place_mem_cell hv hx₀).2.1 w'])
        _ (image_mono hD))
      ((finite_range_discCost _ _).subset (range_subset_iff.2 fun D => mem_range_self _))
  have hx' : IsDiscExchange (Subtype.val '' A) (Subtype.val '' B) (Subtype.val '' C)
      (Subtype.val '' D) (Subtype.val '' D') (Subtype.val '' E) (Subtype.val '' E') :=
    isDiscExchange_image hCne hC hcomp hD hD' hE hE'
      (by rcases hAB with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact isCompact_range (by fun_prop))
      (by rcases hAB with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact isCompact_range (by fun_prop))
      hAun hAint hBun hBint hDB hchart
  have hS : IsBadSphere T (Subtype.val '' D ∪ Subtype.val '' E) :=
    ⟨c₃, hc₃, by rw [hc₃S, image_union], hc₃b⟩
  rcases hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [hcS, hcS'] at hx'
    exact exists_better hT hP hQ hu hv hnP hnQ h hI hJ hx' hS hg hle
  · rw [hcS, hcS'] at hx'
    obtain ⟨M, R, w, hR, hw, hh⟩ := exists_better hT hQ hP hv hu hnQ hnP h.symm hJ hI hx' hS
      hg.symm (by simpa only [cost, Finset.union_comm] using hle)
    exact ⟨M, R, w, hR, hw, by rwa [max_comm Q.weight, max_comm (energy Q v)] at hh⟩

end EquivariantSphere

end
