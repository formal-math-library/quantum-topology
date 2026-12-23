/-
The bottoms of the zones of a pushed pattern.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.CuspSides
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.NewZones
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.RimCircles

/-!
# The bottoms of zones

The bottom of the band is the lifted rim, with the marks at corners.  Along the bottom of the zone
of an edge lies one place: a corner or a lifted new side.  The bottom of the zone at a change of
label runs between the places of two parent faces without marks inside; either it is their link,
or they are not adjacent and it is a crossing arc between two sides.

## Main definitions and results

* `Manifold3.Pattern.Cut.Triangulation.Pushed.bottom`: the bottom of a line of squares.
* `Manifold3.Pattern.Cut.Triangulation.Pushed.subset_bottom_image`: no way out between two marks.
* `Manifold3.Pattern.Cut.Triangulation.Pushed.join_bottom`: **under the zone of an edge**.
* `Manifold3.Pattern.Cut.Triangulation.Pushed.change_bottom`: **under the zone of a change**.
-/

noncomputable section

open Set Topology TopManifold FinePattern
open AbstractSimplicialComplex (closedFace)
open scoped Pointwise

namespace Manifold3.Pattern

attribute [local instance] Region.decEq Region.decEqColour Region.finite
  Cut.Triangulation.Pushed.decEq

variable {X X' W : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace W]
  {m : Marking X} {m' : Marking X'} {p : W → X} {G F : Type} [Group G] [DecidableEq G]
  [MulAction G F] {D : SimpleGraph F} {c : Cut m m'} {st : Stage m p G D}

namespace Cut.Triangulation.Pushed

variable {τ : c.Triangulation st.placeMarks} {S : LiftedSurface c.C st.deck τ.K τ.e} {Pos : Type}
  {b : Pos → τ.Vertex} {next : Equiv.Perm Pos} {hb : IsBoundary (smallFaces τ.K) b next}
  {hp : Canon.IsUniversalCover p} (P : Pushed τ S hb hp) [T2Space W]

/-- The bottom along the line of a corner. -/
def bottom (C : P.Corner) (r : ℝ) : W := P.chart C (r, 0)

omit [T2Space W] in
theorem bottom_shift (C : P.Corner) (n : ℤ) (r : ℝ) :
    P.bottom ((P.succ ^ n) C) r = P.bottom C (r + n) :=
  P.base.bandChart_shift P.collar C n r 0

omit [T2Space W] in
theorem continuous_bottom (C : P.Corner) : Continuous (P.bottom C) :=
  continuousOn_univ.1 ((P.base.continuousOn_bandChart P.collar C).comp
    (Continuous.continuousOn (by fun_prop)) fun _ _ => ⟨mem_univ _, le_rfl, zero_le_one⟩)

omit [T2Space W] in
/-- The points at positions on the bottom. -/
theorem rimPoint_eq_bottom {C : P.Corner} {n : ℤ} {y : G × Pos}
    (h : (P.succ ^ n) C = P.foot y) : S.rimPoint b y = P.bottom C (P.time y + n) := by
  rw [← P.bottom_shift, h]
  exact P.rimPoint_eq y

variable [Fintype Pos]
  (hrim : {x : τ.K.stdRealization | ∃ y, (x : τ.Vertex → ℝ) ∈ closedFace {b y, b (next y)}} =
    complexPart τ.R)
  (hrv : ∀ a, τ.K.vertex a ∈ complexPart τ.R → ∃ y, b y = a)
  (hbd : IsClosed (boundary 3 X)) [T2Space X] [LocallyPathConnectedSpace W]
  [LocallyCompactSpace W]

include hrim hrv hbd in
theorem bottom_image_subset (C : P.Corner) (I : Set ℝ) :
    P.bottom C '' I ⊆ p ⁻¹' (c.C.surface ∩ boundary 3 X) :=
  image_subset_iff.2 fun r _ => P.bottom_mem_rim hrim hrv hbd C r

include hrim hrv hbd in
/-- **A place reaches the bottom at corners only.** -/
theorem exists_intCast_of_place {C : P.Corner} {r : ℝ} {u : F} (h : P.bottom C r ∈ st.place u) :
    ∃ n : ℤ, r = n := by
  obtain ⟨y, hy⟩ := (τ.liftedRim S hb hrim hrv hp hbd).place_mem u
    ⟨h, (P.bottom_mem_rim hrim hrv hbd C r).1⟩
  have hy' : S.rimPoint b y = P.bottom C r := hy
  have ht : P.time y = 0 := P.time_place y u (hy'.symm ▸ h)
  rw [P.rimPoint_eq] at hy'
  obtain ⟨n, -, h₁, -⟩ := (P.base.bandChart_eq_iff P.collar (z := (P.time y, (0 : ℝ)))
    (z' := (r, (0 : ℝ))) ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩).1 hy'
  refine ⟨-n, ?_⟩
  dsimp only at h₁
  push_cast
  linarith

variable (hX : IsTopologicalManifold 3 X)

include hrim hrv hbd hX in
/-- A line through a point of the bottom holds all of it. -/
theorem bottom_mem_line {C : P.Corner} {r r' : ℝ} (h : p (P.bottom C r) ∈ c.newSides) :
    P.bottom C r' ∈ connectedComponentIn (p ⁻¹' c.newSides) (P.bottom C r) :=
  LiftedRim.subset_line hp hX (isPreconnected_univ.image _ (P.continuous_bottom C).continuousOn)
    (P.bottom_image_subset hrim hrv hbd C univ) (mem_image_of_mem _ (mem_univ r)) h
    (mem_image_of_mem _ (mem_univ r'))

include hrim hrv hbd hX in
/-- **Between two corners with no mark between there is none.** -/
theorem unmarked_between {C : P.Corner} {a b' : ℤ}
    (hgap : ∀ j : ℤ, a < j → j < b' →
      P.bottom C j ∉ (⋃ u, st.place u) ∪ p ⁻¹' c.newSides)
    (hend : p (P.bottom C b') ∉ c.newSides) {r : ℝ} (hr : r ∈ Ioo (a : ℝ) b') :
    P.bottom C r ∉ (⋃ u, st.place u) ∪ p ⁻¹' c.newSides := by
  rintro (h | h)
  · obtain ⟨u, hu⟩ := mem_iUnion.1 h
    obtain ⟨n, rfl⟩ := P.exists_intCast_of_place hrim hrv hbd hu
    exact hgap n (by exact_mod_cast hr.1) (by exact_mod_cast hr.2) (.inl h)
  · exact hend (connectedComponentIn_subset (p ⁻¹' c.newSides) _
      (P.bottom_mem_line hrim hrv hbd hX h))

include hrim hrv hbd in
/-- **A connected set in the rim without marks does not leave the part between two marks.** -/
theorem subset_bottom_image {C : P.Corner} {a b' : ℤ}
    (ha : P.bottom C a ∈ (⋃ u, st.place u) ∪ p ⁻¹' c.newSides)
    (hb' : P.bottom C b' ∈ (⋃ u, st.place u) ∪ p ⁻¹' c.newSides) {Z : Set W}
    (hZ : IsPreconnected Z) (hZR : Z ⊆ p ⁻¹' (c.C.surface ∩ boundary 3 X))
    (hZm : Disjoint Z ((⋃ u, st.place u) ∪ p ⁻¹' c.newSides)) {r : ℝ}
    (hr : r ∈ Ioo (a : ℝ) b') (hrZ : P.bottom C r ∈ Z) :
    closure Z ⊆ P.bottom C '' Icc (a : ℝ) b' := by
  set Q := τ.liftedRim S hb hrim hrv hp hbd
  let f : G × Pos → Prop := fun y =>
    ∃ n : ℤ, (P.succ ^ n) C = P.foot y ∧ P.time y + n ∈ Ico (a : ℝ) b'
  have hint : ∀ {k : ℤ} {x : ℝ}, x < 1 → (a : ℝ) ≤ x + k → a ≤ k := fun {k x} h₁ h₂ => by
    have : (a : ℝ) < ((k + 1 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_lt.1 this
    omega
  have step : ∀ y, S.rimPoint b (liftNext hb S.isCocycle y) ∈ Z →
      (f y ↔ f (liftNext hb S.isCocycle y)) := by
    intro y hyZ
    have hend : ∀ {n : ℤ}, (P.succ ^ n) C = P.foot (liftNext hb S.isCocycle y) →
        ∀ {k : ℤ}, P.time (liftNext hb S.isCocycle y) + n = k →
          P.bottom C k ∉ (⋃ u, st.place u) ∪ p ⁻¹' c.newSides := fun hn k hk => by
      rw [← hk, ← P.rimPoint_eq_bottom hn]
      exact hZm.notMem_of_mem_left hyZ
    rcases (P.next_cases y).2 with ⟨ef, et⟩ | ⟨hs, ef, et⟩
    · have hs1 : P.stop y < 1 := et ▸ (P.time_mem _).2
      constructor
      · rintro ⟨n, hn, h₁, h₂⟩
        refine ⟨n, ef.symm ▸ hn, by rw [et]; linarith [P.time_lt_stop y], ?_⟩
        have hnb : (n : ℝ) + 1 ≤ b' := by
          have : (n : ℝ) < b' := by linarith [(P.time_mem y).1]
          exact_mod_cast (Int.cast_lt.1 this : n < b')
        rw [et]
        linarith
      · rintro ⟨n, hn, h₁, h₂⟩
        rw [et] at h₁ h₂
        have := Int.cast_le (R := ℝ).2 (hint hs1 h₁)
        exact ⟨n, ef ▸ hn, by linarith [(P.time_mem y).1], by linarith [P.time_lt_stop y]⟩
    · constructor
      · rintro ⟨n, hn, h₁, h₂⟩
        have hn1 : (P.succ ^ (n + 1)) C = P.foot (liftNext hb S.isCocycle y) := by
          rw [ef, ← hn, add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
        have hnb : n < b' := Int.cast_lt.1
          (show (n : ℝ) < b' by linarith [(P.time_mem y).1])
        rcases (Int.add_one_le_iff.2 hnb).lt_or_eq with hlt | heq
        · refine ⟨n + 1, hn1, ?_, ?_⟩ <;> rw [et]
          · push_cast
            linarith [(P.time_mem y).2]
          · have : ((n + 1 : ℤ) : ℝ) < b' := Int.cast_lt.2 hlt
            linarith
        · exact absurd hb' (hend hn1 (by rw [et, zero_add, heq]))
      · rintro ⟨n, hn, h₁, h₂⟩
        rw [et, zero_add] at h₁ h₂
        rcases (Int.cast_le.1 h₁).lt_or_eq with hlt | heq
        · refine ⟨n - 1, ?_, ?_, ?_⟩
          · apply P.succ.injective
            rw [← ef, ← hn, ← Equiv.Perm.mul_apply, ← zpow_one_add, add_sub_cancel]
          · have : ((a + 1 : ℤ) : ℝ) ≤ n := Int.cast_le.2 hlt
            push_cast at this ⊢
            linarith [(P.time_mem y).1]
          · push_cast
            linarith [(P.time_mem y).2]
        · exact absurd ha (hend hn (by rw [et, zero_add, heq]))
  have hf : ∀ x, Q.pt x ∈ Z → ∀ y, Q.pt x ∈ Q.arc y → f y = f x := fun x hx y hy => by
    rcases Q.eq_or_eq x y hy with rfl | rfl
    · rfl
    · exact propext (step y hx)
  obtain ⟨y, r', hr', he⟩ := P.exists_rimArc hrim hrv hbd (hZR hrZ)
  obtain ⟨n, hn, h₁, -⟩ := (P.base.bandChart_eq_iff P.collar (z := (r, (0 : ℝ)))
    (z' := (r', (0 : ℝ))) ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩).1 he.symm
  dsimp only at h₁
  have hfy : f y := by
    refine ⟨n, hn, ?_, by linarith [hr.2, hr'.1]⟩
    have : (a : ℝ) < ((n + 1 : ℤ) : ℝ) := by
      push_cast
      linarith [hr.1, hr'.2, P.stop_le_one y]
    have han : a ≤ n := by
      have := Int.cast_lt.1 this
      omega
    have := Int.cast_le (R := ℝ).2 han
    linarith [(P.time_mem y).1]
  refine (Q.subset_class f hZ hZR hf hrZ (show P.bottom C r ∈ Q.arc y from ?_)).trans
    (iUnion_subset fun ⟨y', hy'⟩ => ?_)
  · show P.chart C (r, 0) ∈ S.rimArc hb y
    rw [P.rimArc_eq]
    exact ⟨(r', 0), ⟨hr', rfl⟩, he⟩
  · obtain ⟨k, hk, hk₁, hk₂⟩ := hy'.symm ▸ hfy
    show S.rimArc hb y' ⊆ _
    rw [P.rimArc_eq]
    rintro _ ⟨⟨q, w⟩, ⟨hq, rfl⟩, rfl⟩
    refine ⟨q + k, ⟨?_, ?_⟩, ?_⟩
    · linarith [hq.1]
    · have : k < b' := Int.cast_lt.1 (show (k : ℝ) < b' by linarith [(P.time_mem y').1])
      have : ((k + 1 : ℤ) : ℝ) ≤ b' := Int.cast_le.2 this
      push_cast at this
      linarith [hq.2, P.stop_le_one y']
    · rw [← P.bottom_shift, hk]
      rfl

variable [ConnectedSpace X]

/-- **Under the zone of a change** is the link of its two faces, or a crossing arc between two
sides. -/
theorem change_bottom {z : (liftedRegion τ S hb).fineRegion.Pos × Bool}
    (hne : τ.fineLabel S hb hrim hrv hp hbd hX z ≠
      τ.fineLabel S hb hrim hrv hp hbd hX (τ.fineNext S hb z)) :
    let C := P.foot (coarse (τ.fineNext S hb z))
    let lo : ℝ := -(P.back C : ℝ)
    ∃ u u', τ.fineLabel S hb hrim hrv hp hbd hX z = .inl u ∧
      τ.fineLabel S hb hrim hrv hp hbd hX (τ.fineNext S hb z) = .inl u' ∧ u ≠ u' ∧
      P.bottom C lo ∈ st.place u ∧ P.bottom C 1 ∈ st.place u' ∧
      (∀ r ∈ Ioo lo 1, P.bottom C r ∉ (⋃ u, st.place u) ∪ p ⁻¹' c.newSides) ∧
      ((D.Adj u u' ∧ P.bottom C '' Icc lo 1 = st.link u u') ∨
        (¬ D.Adj u u' ∧ ∀ r ∈ Ioo lo 1, p (P.bottom C r) ∉ m.patterned ∧
          p (P.bottom C r) ∈ m.cusp ∧
          connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) (P.bottom C r) =
            P.bottom C '' Icc lo 1 ∧
          p (P.bottom C lo) ∈ m.sides ∧ p (P.bottom C 1) ∈ m.sides)) := by
  intro C lo
  set y := coarse z
  obtain ⟨hy, h₁, h₂, -, he₁, he₂⟩ := P.change_facts hrim hrv hbd hX hne
  set Q := τ.liftedRim S hb hrim hrv hp hbd
  have hC : C = P.foot y := congrArg P.foot hy
  have hpl₁ := P.lowEnd_mem_labelPlace hrim hrv hbd hX
    (τ.rimTouch_fineLabel S hb hrim hrv hp hbd hX z).2
  have hpl₂ := P.lowEnd_mem_labelPlace hrim hrv hbd hX
    (τ.rimTouch_fineLabel S hb hrim hrv hp hbd hX (τ.fineNext S hb z)).1
  rw [he₁] at hpl₁
  rw [he₂] at hpl₂
  obtain ⟨u, hu⟩ : ∃ u, τ.fineLabel S hb hrim hrv hp hbd hX z = .inl u := by
    rcases h : τ.fineLabel S hb hrim hrv hp hbd hX z with u | l
    · exact ⟨u, rfl⟩
    · refine absurd ?_ hne
      rw [h] at h₁ ⊢
      rw [← h₂]
      exact ((Q.label_next_eq_inr_iff hp hX hbd y l).2 h₁).symm
  obtain ⟨u', hu'⟩ : ∃ u', τ.fineLabel S hb hrim hrv hp hbd hX (τ.fineNext S hb z) = .inl u' := by
    rcases h : τ.fineLabel S hb hrim hrv hp hbd hX (τ.fineNext S hb z) with u | l
    · exact ⟨u, rfl⟩
    · refine absurd ?_ hne
      rw [h] at h₂ ⊢
      rw [← h₁]
      exact (Q.label_next_eq_inr_iff hp hX hbd y l).1 h₂
  have hlo : P.bottom C lo ∈ st.place u := by
    rw [hu] at hpl₁
    show P.chart C (lo, 0) ∈ _
    rw [show coarse (τ.fineNext S hb z) = y from hy] at hpl₁
    simp only [lo, hC]
    exact hpl₁
  have hhi : P.bottom C 1 ∈ st.place u' := by
    rw [hu'] at hpl₂
    exact hpl₂
  have huu : u ≠ u' := fun e => hne (by rw [hu, hu', e])
  have hloI : lo = ((-(P.back C : ℤ) : ℤ) : ℝ) := by simp [lo]
  have hlt : lo < 1 := by
    have : (0 : ℝ) ≤ P.back C := Nat.cast_nonneg _
    simp only [lo]
    linarith
  have hgap : ∀ r ∈ Ioo lo 1, P.bottom C r ∉ (⋃ u, st.place u) ∪ p ⁻¹' c.newSides := by
    intro r hr
    refine P.unmarked_between hrim hrv hbd hX (a := -(P.back C : ℤ)) (b' := 1) (fun j hj hj1 => ?_)
      ?_ (by rw [← hloI]; simpa using hr)
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = -(k : ℤ) := ⟨(-j).toNat, by omega⟩
      have := P.notMem_of_lt_back (x := C) (k := k) (by omega)
      simpa [bottom] using this
    · rw [Int.cast_one]
      exact c.notMem_newSides hp (st.place_subset u' hhi)
  have hseg : ∀ {Z : Set W}, IsPreconnected Z → Z ⊆ p ⁻¹' (c.C.surface ∩ boundary 3 X) →
      Disjoint Z ((⋃ u, st.place u) ∪ p ⁻¹' c.newSides) → ∀ {r}, r ∈ Ioo lo 1 →
        P.bottom C r ∈ Z → closure Z ⊆ P.bottom C '' Icc lo 1 := by
    intro Z hZ hZR hZm r hr hrZ
    have := P.subset_bottom_image hrim hrv hbd (C := C) (a := -(P.back C : ℤ)) (b' := 1)
      (.inl (mem_iUnion.2 ⟨u, by rw [← hloI]; exact hlo⟩))
      (.inl (mem_iUnion.2 ⟨u', by rw [Int.cast_one]; exact hhi⟩)) hZ hZR hZm
      (by rw [← hloI, Int.cast_one]; exact hr) hrZ
    rwa [← hloI, Int.cast_one] at this
  have hends : ∀ {r v}, r ∈ Icc lo 1 → P.bottom C r ∈ st.place v → v = u ∨ v = u' := by
    intro r v hr hv
    have eq : ∀ {w t}, t ∈ st.place v → t ∈ st.place w → v = w := fun h h' =>
      by_contra fun e => (st.disjoint_place _ _ e).notMem_of_mem_left h h'
    rcases hr.1.eq_or_lt with rfl | h
    · exact .inl (eq hv hlo)
    rcases hr.2.eq_or_lt with rfl | h'
    · exact .inr (eq hv hhi)
    exact absurd (.inl (mem_iUnion.2 ⟨v, hv⟩)) (hgap r ⟨h, h'⟩)
  have hclosure : ∀ {T : Set W}, IsClosed T → P.bottom C '' Ioo lo 1 ⊆ T →
      P.bottom C '' Icc lo 1 ⊆ T := fun hT h => by
    rw [← closure_Ioo hlt.ne]
    exact (image_closure_subset_closure_image (P.continuous_bottom C)).trans
      (closure_minimal h hT)
  refine ⟨u, u', hu, hu', huu, hlo, hhi, hgap, ?_⟩
  -- the open part is all patterned or all in the cusps
  have hnotboth : ∀ r ∈ Ioo lo 1, ¬ (p (P.bottom C r) ∈ m.patterned ∧
      p (P.bottom C r) ∈ m.cusp) := fun r hr h => by
    obtain ⟨v, hv⟩ := st.exists_side (P.bottom C r)
      (c.rim_frontier ⟨⟨(P.bottom_mem_rim hrim hrv hbd C r).1, h.2⟩, h.1⟩)
    exact hgap r hr (.inl (mem_iUnion.2 ⟨v, hv ▸ mem_connectedComponentIn
      (c.rim_frontier ⟨⟨(P.bottom_mem_rim hrim hrv hbd C r).1, h.2⟩, h.1⟩)⟩))
  rcases isPreconnected_iff_subset_of_disjoint_closed.1
      (isPreconnected_Ioo.image _ (P.continuous_bottom C).continuousOn)
      (p ⁻¹' m.patterned) (p ⁻¹' m.cusp)
      (isClosed_closure.preimage hp.isCoveringMap.continuous)
      (c.isClosed_cusp.preimage hp.isCoveringMap.continuous)
      (fun w hw => by
        by_cases h : p w ∈ m.cusp
        · exact .inr h
        · exact .inl (subset_closure ⟨(P.bottom_image_subset hrim hrv hbd C _ hw).2, h⟩))
      (eq_empty_iff_forall_notMem.2 fun w ⟨⟨r, hr, e⟩, h⟩ => hnotboth r hr (e ▸ h)) with
    hpat | hcusp
  · left
    have hlink : ∀ r ∈ Ioo lo 1, D.Adj u u' ∧ P.bottom C r ∈ st.link u u' ∧
        st.link u u' ⊆ P.bottom C '' Icc lo 1 := by
      intro r hr
      have hrR := P.bottom_mem_rim hrim hrv hbd C r
      rcases st.trace_cover _ ⟨c.rim_subset hrR, hpat (mem_image_of_mem _ hr)⟩ with
        ⟨v, hv⟩ | ⟨v, v', h, -, hl⟩
      · exact absurd (.inl (mem_iUnion.2 ⟨v, hv⟩)) (hgap r hr)
      have hzd : P.bottom C r ∈ st.link v v' \ (st.place v ∪ st.place v') :=
        ⟨hl, fun hn => hn.elim (fun hn => hgap r hr (.inl (mem_iUnion.2 ⟨v, hn⟩)))
          fun hn => hgap r hr (.inl (mem_iUnion.2 ⟨v', hn⟩))⟩
      have hS := (st.link_side c hp hbd h).resolve_right fun hd =>
        disjoint_left.1 hd hzd hrR.1
      have hR : st.link v v' ⊆ p ⁻¹' (c.C.surface ∩ boundary 3 X) := fun x hx =>
        ⟨((st.link_subset_closure_diff h).trans (closure_minimal hS
          (c.C.isCompact.isClosed.preimage hp.isCoveringMap.continuous))) hx,
          closure_minimal sdiff_subset hbd (st.link_subset v v' h hx)⟩
      have hsub : st.link v v' ⊆ P.bottom C '' Icc lo 1 :=
        (st.link_subset_closure_diff h).trans <| hseg (st.isPreconnected_link_diff v v' h)
          (sdiff_subset.trans hR) (disjoint_left.2 fun x hx hn => hn.elim
            (fun hn => by
              obtain ⟨w, hw⟩ := mem_iUnion.1 hn
              exact (st.disjoint_link_place v v' w h).notMem_of_mem_left hx hw)
            fun hn => c.notMem_newSides hp (st.link_subset v v' h hx.1) hn) hr hzd
      have hmeet : ∀ w, (st.link v v' ∩ st.place w).Nonempty → w = u ∨ w = u' := by
        rintro w ⟨t, ht, htw⟩
        obtain ⟨r', hr', rfl⟩ := hsub ht
        exact hends hr' htw
      rcases hmeet v (st.link_meets v v' h) with rfl | rfl <;>
        rcases hmeet v' (st.link_comm v v' ▸ st.link_meets v' v h.symm) with rfl | rfl
      · exact absurd rfl h.ne
      · exact ⟨h, hl, hsub⟩
      · rw [st.link_comm] at hl hsub
        exact ⟨h.symm, hl, hsub⟩
      · exact absurd rfl h.ne
    obtain ⟨r, hr⟩ := nonempty_Ioo.2 hlt
    obtain ⟨hadj, -, hsub⟩ := hlink r hr
    refine ⟨hadj, Subset.antisymm (hclosure ?_ ?_) hsub⟩
    · obtain ⟨f, hf, -, hfr, -, -⟩ := st.link_arc u u' hadj
      exact hfr ▸ (isCompact_range hf).isClosed
    · exact image_subset_iff.2 fun r hr => (hlink r hr).2.1
  · right
    set J := P.bottom C '' Icc lo 1
    have hJ : J ⊆ p ⁻¹' (c.C.surface ∩ m.cusp) := hclosure
      ((c.C.isCompact.isClosed.inter c.isClosed_cusp).preimage hp.isCoveringMap.continuous)
      fun w hw => ⟨(P.bottom_image_subset hrim hrv hbd C _ hw).1, hcusp hw⟩
    have hside : ∀ {r v}, r ∈ Icc lo 1 → P.bottom C r ∈ st.place v →
        p (P.bottom C r) ∈ m.sides := fun hr hv =>
      c.rim_frontier ⟨hJ (mem_image_of_mem _ hr), st.place_subset _ hv⟩
    have hloI' := left_mem_Icc.2 hlt.le
    have hhiI' := right_mem_Icc.2 hlt.le
    obtain ⟨r₀, hr₀⟩ := nonempty_Ioo.2 hlt
    have hJc : IsPreconnected J := isPreconnected_Icc.image _ (P.continuous_bottom C).continuousOn
    refine ⟨?_, fun r hr => ?_⟩
    · -- two sides of one lifted cusp component are not adjacent
      have w₀ : W := P.bottom C lo
      have hJP : J ⊆ connectedComponentIn (p ⁻¹' m.cusp) (P.bottom C lo) :=
        hJc.subset_connectedComponentIn (mem_image_of_mem _ hloI')
          (hJ.trans (preimage_mono inter_subset_right))
      have h₂' := st.place_subset_sides c hhi (hside hhiI' hhi)
      rw [← connectedComponentIn_eq (hJP (mem_image_of_mem _ hhiI'))] at h₂'
      exact (st.crossed_cusp c hp hX w₀ huu (st.place_subset_sides c hlo (hside hloI' hlo)) h₂'
        ⟨_, hlo, (P.bottom_mem_rim hrim hrv hbd C lo).1, rfl⟩).1
    set Z := connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) (P.bottom C r)
    have hrI := Ioo_subset_Icc_self hr
    have hJZ : J ⊆ Z := hJc.subset_connectedComponentIn (mem_image_of_mem _ hrI) hJ
    have hZm : Disjoint (Z \ p ⁻¹' m.sides) ((⋃ u, st.place u) ∪ p ⁻¹' c.newSides) :=
      disjoint_left.2 fun w hw hn => by
        have hwc := connectedComponentIn_subset (p ⁻¹' (c.C.surface ∩ m.cusp)) _ hw.1
        rcases hn with hn | hn
        · obtain ⟨v, hv⟩ := mem_iUnion.1 hn
          exact hw.2 (c.rim_frontier ⟨hwc, st.place_subset v hv⟩)
        · refine hn.2.notMem_of_mem_left ?_ (hside hloI' hlo)
          exact (isPreconnected_connectedComponentIn.image p
            hp.isCoveringMap.continuous.continuousOn).subset_connectedComponentIn ⟨w, hw.1, rfl⟩
              (image_subset_iff.2 (connectedComponentIn_subset _ _))
              ⟨_, hJZ (mem_image_of_mem _ hloI'), rfl⟩
    have hpn : p (P.bottom C r) ∉ m.sides := fun h => by
      obtain ⟨v, hv⟩ := st.exists_side (P.bottom C r) h
      exact hgap r hr (.inl (mem_iUnion.2 ⟨v, hv ▸ mem_connectedComponentIn h⟩))
    have hrim' : Z ⊆ p ⁻¹' (c.C.surface ∩ boundary 3 X) :=
      (connectedComponentIn_subset _ _).trans
        (preimage_mono (inter_subset_inter_right _ c.cusp_subset))
    have hin : Z \ p ⁻¹' m.sides ⊆ J := subset_closure.trans <|
      hseg (c.rim_arc W p hp _ (hJ (mem_image_of_mem _ hrI))).1 (sdiff_subset.trans hrim') hZm hr
        ⟨mem_connectedComponentIn (hJ (mem_image_of_mem _ hrI)), hpn⟩
    refine ⟨fun h => hnotboth r hr ⟨h, hcusp (mem_image_of_mem _ hr)⟩,
      hcusp (mem_image_of_mem _ hr), Subset.antisymm (fun w hw => ?_) hJZ,
      hside hloI' hlo, hside hhiI' hhi⟩
    by_cases hws : p w ∈ m.sides
    swap
    · exact hin ⟨hw, hws⟩
    rcases c.span W p hp _ (hJ (mem_image_of_mem _ hrI)) with hd | ⟨α, β, hab, -⟩
    · exact absurd (.inl hws) (disjoint_left.1 hd hw)
    have hw' := hab.subset ⟨hw, hws⟩
    have h₁ := hab.subset ⟨hJZ (mem_image_of_mem _ hloI'), hside hloI' hlo⟩
    have h₂ := hab.subset ⟨hJZ (mem_image_of_mem _ hhiI'), hside hhiI' hhi⟩
    have hne' : P.bottom C lo ≠ P.bottom C 1 := fun e =>
      (st.disjoint_place _ _ huu).notMem_of_mem_left hlo (e ▸ hhi)
    simp only [mem_insert_iff, mem_singleton_iff] at hw' h₁ h₂
    have : w = P.bottom C lo ∨ w = P.bottom C 1 := by
      rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> rw [h₁, h₂] at hne' ⊢
      exacts [absurd rfl hne', hw', hw'.symm, absurd rfl hne']
    rcases this with rfl | rfl
    exacts [mem_image_of_mem _ hloI', mem_image_of_mem _ hhiI']

omit [ConnectedSpace X] in
/-- **Under the zone of an edge** lies the place of its label. -/
theorem join_bottom {x : (liftedRegion τ S hb).fineRegion.Pos × Bool} {d : ℤ}
    (he : P.height (τ.fineNext S hb x) + d = P.rise x)
    (hd : (P.succ ^ d) (P.foot (coarse x)) = P.foot (coarse (τ.fineNext S hb x))) :
    let lab := τ.rimLabel S hb hrim hrv hp hbd hX
    let t := τ.fineLabel S hb hrim hrv hp hbd hX x
    ∀ r ∈ Icc (P.rungEnds lab t x 0).1 (P.rungEnds lab t (τ.fineNext S hb x) d).1,
      P.bottom (P.foot (coarse x)) r ∈ c.labelPlace st t := by
  intro lab t r hr
  obtain ⟨h₁, h₂⟩ := τ.rimTouch_fineLabel S hb hrim hrv hp hbd hX x
  have hlo := P.lowEnd_mem_labelPlace hrim hrv hbd hX h₁
  rcases ht : t with u | l
  swap
  · change τ.fineLabel S hb hrim hrv hp hbd hX x = _ at ht
    rw [ht] at hlo
    obtain ⟨w, hw, hwl⟩ := l.2
    change P.bottom (P.foot (coarse x)) _ ∈ l.1 at hlo
    rw [← hwl] at hlo
    show _ ∈ l.1
    rw [← hwl, connectedComponentIn_eq hlo]
    exact P.bottom_mem_line hrim hrv hbd hX (connectedComponentIn_subset (p ⁻¹' _) _ hlo)
  suffices heq : (P.rungEnds lab t x 0).1 = (P.rungEnds lab t (τ.fineNext S hb x) d).1 by
    rw [← heq] at hr
    obtain rfl : r = (P.rungEnds lab t x 0).1 := le_antisymm hr.2 hr.1
    rw [show (P.rungEnds lab t x 0).1 = P.lowEnd lab t x by simp [rungEnds]]
    exact ht ▸ hlo
  simp only [rungEnds, Int.cast_zero, add_zero]
  set y := coarse x
  set y' := coarse (τ.fineNext S hb x)
  set Q := τ.liftedRim S hb hrim hrv hp hbd
  have hlow : ∀ {q}, P.lowEnd lab t q = -(P.back (P.foot (coarse q)) : ℝ) ∧ lab (coarse q) = t ∨
      P.lowEnd lab t q = 1 ∧ lab (coarse q) ≠ t := fun {q} => by
    by_cases h : lab (coarse q) = t
    · exact .inl ⟨if_pos h, h⟩
    · exact .inr ⟨if_neg h, h⟩
  rcases subTime_next x with ⟨ey, et⟩ | ⟨ey, -, e1, e0⟩
  · -- on one coarse edge
    have hd0 : d = 0 := by
      have hh : P.height (τ.fineNext S hb x) = P.rise x := by
        rw [P.height_eq, rise, ey, et]
      have : (d : ℝ) = 0 := by linarith
      exact_mod_cast this
    subst hd0
    have ey' : y' = y := ey
    rw [Int.cast_zero, add_zero]
    rcases hlow (q := x) with ⟨a₁, a₂⟩ | ⟨a₁, a₂⟩ <;>
      rcases hlow (q := τ.fineNext S hb x) with ⟨b₁, b₂⟩ | ⟨b₁, b₂⟩ <;> rw [a₁, b₁]
    · rw [show coarse (τ.fineNext S hb x) = y from ey']
    · exact absurd ((congrArg lab ey').trans a₂) b₂
    · exact absurd ((congrArg lab ey'.symm).trans b₂) a₂
  have ey' : y' = liftNext hb S.isCocycle y := ey
  have hrise : P.rise x = P.stop y := by rw [rise, e1, P.rimTime_one]
  have hheight : P.height (τ.fineNext S hb x) = P.time y' := by
    rw [P.height_eq, e0, P.rimTime_zero]
  have htlab : t = lab y' := by
    rcases τ.fineLabel_cases S hb hrim hrv hp hbd hX x with ⟨-, -, h⟩ | ⟨h, -, -⟩
    · linarith
    · exact h.trans (congrArg lab ey'.symm)
  have b₁ : P.lowEnd lab t (τ.fineNext S hb x) = -(P.back (P.foot y') : ℝ) := if_pos htlab.symm
  rw [b₁]
  rw [hheight, hrise] at he
  by_cases hlab : lab y = t
  swap
  · -- the label changes at the corner at the end
    have a₁ : P.lowEnd lab t x = 1 := if_neg hlab
    obtain ⟨hs, hm⟩ := P.label_change hrim hrv hbd hX (y := y)
      (fun e => hlab (e.trans ((congrArg lab ey'.symm).trans htlab.symm)))
    have hy0 : P.time y' = 0 := by
      rcases (P.next_cases y).2 with ⟨-, e⟩ | ⟨-, -, e⟩
      · linarith [(P.time_mem (liftNext hb S.isCocycle y)).2, hs]
      · rw [ey']; exact e
    have hd1 : d = 1 := by
      have : (d : ℝ) = 1 := by linarith
      exact_mod_cast this
    subst hd1
    have hb0 : P.back (P.foot y') = 0 := by
      refine P.back_eq_zero ?_
      rw [← hd, chart, Drawing.bandChart_shift]
      push_cast
      rw [zero_add]
      exact c.labelPlace_subset st _ hm
    rw [a₁, hb0]
    simp
  have a₁ : P.lowEnd lab t x = -(P.back (P.foot y) : ℝ) := if_pos hlab
  rw [a₁]
  rcases (P.next_cases y).2 with ⟨ef, e⟩ | ⟨hs, ef, e⟩ <;> rw [← ey'] at ef e
  · have : (d : ℝ) = 0 := by linarith
    rw [this, ef, add_zero]
  · have hd1 : (d : ℝ) = 1 := by linarith
    rw [hd1, ef]
    have hback : P.chart (P.foot y) (-(P.back (P.foot y) : ℝ), 0) ∈
        (⋃ u, st.place u) ∪ p ⁻¹' c.newSides :=
      c.labelPlace_subset st _ (P.back_mem_labelPlace hrim hrv hbd hX y)
    rw [P.back_succ hback fun hmark => ?_]
    · push_cast
      ring
    -- a circle with one mark is impossible
    have hpt : S.rimPoint b y' = P.chart (P.succ (P.foot y)) (0, 0) := by
      rw [P.rimPoint_eq, ef, e]
    have hm' : Q.Marked (Q.next y) := by
      show Q.Marked (liftNext hb S.isCocycle y)
      rw [← ey']
      rcases hmark with h | h
      · obtain ⟨v, hv⟩ := mem_iUnion.1 h
        exact .inl ⟨v, show S.rimPoint b y' ∈ _ from hpt ▸ hv⟩
      · exact .inr (show p (S.rimPoint b y') ∈ _ from hpt ▸ h)
    have hyu : lab y = .inl u := hlab.trans ht
    have hy'u : Q.label hp hX hbd (Q.next y) = .inl u := by
      show lab (liftNext hb S.isCocycle y) = _
      rw [← ey', ← htlab]
      exact ht
    have w₀ : W := S.rimPoint b y
    have hroot : Q.root hp hX hbd y = Q.next y := by
      rw [Q.root_eq hp hX hbd w₀ hyu hy'u (Q.piece_next hp w₀ y).symm]
      exact lastMarked_of_marked Q.next Q.Marked (Q.exists_back_marked hp hX hbd) hm'
    have h3 := Q.three_le_encard_of_runs hp hX hbd w₀
      (τ.sameCycle_of_piece_eq S hb hrim hrv hp hbd w₀ hX) (M := {Q.next y})
      (Set.finite_singleton _) (Set.singleton_nonempty _)
      fun r' hr' => ⟨y, hroot.trans hr'.symm, hm', rfl⟩
    exact absurd (h3.trans ((Set.encard_le_encard (sep_subset _ _)).trans
      (Set.encard_singleton _).le)) (by norm_num)

end Cut.Triangulation.Pushed

end Manifold3.Pattern

end
