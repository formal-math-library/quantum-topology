/-
The tour of the lake arcs of a cut piece along a connected rim.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.Boundary
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.Exact
import Canon.Lemmas.NormalSurfaces.Knottedness.Bordered

/-!
# The tour along the rim

A point on a lake has one mate there at the same crossed edge.  Going along an arc and over to the
mate runs round the rim, and when the rim is connected it passes every arc on a lake once.

## Main definitions

* `LowDimensionalTopology.Tower.IsPlacedCut.mate`, `LowDimensionalTopology.Tower.IsPlacedCut.tour`.

## Main results

* `LowDimensionalTopology.Tower.IsPlacedCut.exists_tour_mem_arcLinks`: every rim link is passed.
-/

open Set Canon NormalSurfaces.Knottedness PatternedComplex StateCircles

noncomputable section

namespace LowDimensionalTopology.Tower.IsPlacedCut

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : PatternedComplex} {pos : Fin Q.size → E} {K : Geometry.SimplicialComplex ℝ E}
  {h : E → ℝ} {D : Set E} (C : IsPlacedCut Q pos K h D) {τ : Finset E} {d : Fin Q.size}
  {p q r : Point C.count} (hcap : ∀ d, Q.kind d = .cap → C.count d = 0)

include C

omit [FiniteDimensional ℝ E] in
include hcap in
/-- A point that is fixed by the gluing is on a lake. -/
theorem kind_eq_lake (hq : Q.kind q.1 ≠ .glued) : Q.kind q.1 = .lake := by
  rcases hk : Q.kind q.1 with - | - | -
  · exact absurd hk hq
  · rfl
  · exact absurd (hcap _ hk) (by have := q.2.2; omega)

omit [FiniteDimensional ℝ E] in
/-- A point off the glued regions is seen from one region only. -/
theorem reversePoint_glue_eq_self (hq : Q.kind q.1 ≠ .glued) :
    reversePoint Q.glue Q.glue_glue C.count_glue q = q :=
  if_pos (Q.glue_eq_self hq)

/-- The arc at a point of a lake stays on it. -/
theorem kind_arcFun (p : Point C.count) : Q.kind (C.arcFun p).1 = Q.kind p.1 :=
  Q.kind_eq_of_sameRegion (C.arcFun_spec p).1

/-- The links of an arc on a lake are rim links. -/
theorem arcLinks_subset_rimLinks (hp : Q.kind p.1 = .lake) (hτ : τ ∈ C.arcLinks p) :
    τ ∈ C.rimLinks :=
  C.mem_rimLinks_of_facet (C.mem_arcLinks.1 hτ).1 (by rw [hp]; decide)

/-- Two points of lakes at one crossed edge are all that are there. -/
theorem eq_or_eq_of_node_eq (hp : Q.kind p.1 = .lake) (hq : Q.kind q.1 = .lake)
    (hr : Q.kind r.1 = .lake) (hpq : C.node q = C.node p) (hpr : C.node r = C.node p)
    (hne : q ≠ p) : r = p ∨ r = q := by
  classical
  have hlink : ∀ {a b : Point C.count}, Q.kind a.1 = .lake → C.node a = C.node b →
      ∀ τ, τ ∈ C.links (Tower.facet Q pos a.1) → τ ∈ C.links (Tower.facet Q pos b.1) →
        a = b := by
    intro a b ha hab τ h1 h2
    obtain ⟨hP, h3, hA⟩ := C.mem_links.1 h1
    rcases C.sameRegion_or_glue (C.piece.mem_faces.1 hP).1 h3 hA (C.mem_links.1 h2).2.2 with
      hs | ⟨hg, -⟩
    · exact C.eq_of_node_eq hs hab
    · rw [ha] at hg
      exact absurd hg (by decide)
  obtain ⟨σp, hσp, hpp, -⟩ := C.exists_link_at p
  obtain ⟨σq, hσq, hqq, -⟩ := C.exists_link_at q
  obtain ⟨σr, hσr, hrr, -⟩ := C.exists_link_at r
  rw [hpq] at hqq
  rw [hpr] at hrr
  obtain ⟨haP, ha₂, -⟩ := C.mem_nodes.1 (C.node_spec p).1
  have htwo := C.card_rimLinks_at (C.arcLinks_subset_rimLinks hp hσp) hpp ha₂
    (C.piece.mem_faces.1 haP).2.1
  have hl : ∀ {a : Point C.count} {σ}, σ ∈ C.arcLinks a → σ ∈ C.links (Tower.facet Q pos a.1) :=
    fun h => (C.mem_arcLinks.1 h).1
  have h12 : σp ≠ σq := fun e =>
    hne (hlink hq hpq σq (hl hσq) (e ▸ hl hσp))
  have hset : C.rimLinks.filter (C.node p ⊆ ·) = {σp, σq} :=
    (Finset.eq_of_subset_of_card_le (by
      simp [Finset.insert_subset_iff, C.arcLinks_subset_rimLinks hp hσp,
        C.arcLinks_subset_rimLinks hq hσq, hpp, hqq]) (by rw [htwo, Finset.card_pair h12])).symm
  have hmem : σr ∈ ({σp, σq} : Finset (Finset E)) :=
    hset ▸ Finset.mem_filter.2 ⟨C.arcLinks_subset_rimLinks hr hσr, hrr⟩
  rcases Finset.mem_insert.1 hmem with e | e
  · exact .inl (hlink hr hpr σr (hl hσr) (e ▸ hl hσp))
  · exact .inr (hlink hr (hpr.trans hpq.symm) σr (hl hσr) (Finset.mem_singleton.1 e ▸ hl hσq))

include hcap in
/-- A point of a lake has a mate at its crossed edge, on the same point of the surface. -/
theorem exists_mate (hp : Q.kind p.1 = .lake) : ∃ q : Point C.count, Q.kind q.1 = .lake ∧
    q ≠ p ∧ C.node q = C.node p ∧
      circleSetoid (C.pattern hcap).flipPoint (C.pattern hcap).gluePoint p q := by
  obtain ⟨y, ⟨hyp, hy, hc⟩, -⟩ := existsUnique_other_fixed (C.pattern hcap).flipPoint_flipPoint
    (C.pattern hcap).flipPoint_ne (C.pattern hcap).gluePoint_gluePoint (x := p)
    ((C.pattern hcap).gluePoint_eq_self (by rw [hp]; decide))
  refine ⟨y, C.kind_eq_lake hcap fun hk => (Q.glue_ne_iff y.1).2 hk ?_, hyp, ?_, hc⟩
  · exact (fst_reversePoint _ _ _).symm.trans (congrArg Sigma.fst hy)
  · exact (circleSetoid_le (r := Setoid.ker C.node) (fun z => (C.node_flip z).symm)
      (fun z => (C.node_glue z).symm) hc).symm

open scoped Classical in
/-- The mate of a point of a lake at its crossed edge. -/
def mate (p : Point C.count) : Point C.count :=
  if h : ∃ q : Point C.count, Q.kind p.1 = .lake ∧ Q.kind q.1 = .lake ∧ q ≠ p ∧
      C.node q = C.node p then h.choose else p

include hcap in
/-- The mate of a point of a lake. -/
theorem mate_spec (hp : Q.kind p.1 = .lake) : Q.kind (C.mate p).1 = .lake ∧ C.mate p ≠ p ∧
    C.node (C.mate p) = C.node p ∧
      circleSetoid (C.pattern hcap).flipPoint (C.pattern hcap).gluePoint p (C.mate p) := by
  classical
  obtain ⟨q, hq, hne, hn, hc⟩ := C.exists_mate hcap hp
  have hex : ∃ q : Point C.count, Q.kind p.1 = .lake ∧ Q.kind q.1 = .lake ∧ q ≠ p ∧
      C.node q = C.node p := ⟨q, hp, hq, hne, hn⟩
  obtain ⟨-, h2, h3, h4⟩ := hex.choose_spec
  have he : C.mate p = hex.choose := dif_pos hex
  rw [he]
  refine ⟨h2, h3, h4, ?_⟩
  rcases C.eq_or_eq_of_node_eq hp hq h2 hn h4 hne with e | e
  · exact absurd e h3
  · rw [e]; exact hc

include hcap in
/-- The mate of the mate is the point. -/
theorem mate_involutive : Function.Involutive C.mate := fun p => by
  classical
  by_cases hp : Q.kind p.1 = .lake
  · obtain ⟨h1, h2, h3, -⟩ := C.mate_spec hcap hp
    obtain ⟨g1, g2, g3, -⟩ := C.mate_spec hcap h1
    rcases C.eq_or_eq_of_node_eq hp h1 g1 h3 (g3.trans h3) h2 with e | e
    · exact e
    · exact absurd e g2
  · have he : C.mate p = p := dif_neg fun ⟨_, hl, _⟩ => hp hl
    rw [he, he]

include hcap in
/-- The mate is told by lake and crossed edge. -/
theorem eq_or_eq_mate (hp : Q.kind p.1 = .lake) (hr : Q.kind r.1 = .lake)
    (hpr : C.node r = C.node p) : r = p ∨ r = C.mate p := by
  obtain ⟨h1, h2, h3, -⟩ := C.mate_spec hcap hp
  exact C.eq_or_eq_of_node_eq hp h1 hr h3 hpr h2

/-- Along the arc and over to the mate. -/
def tour (p : Point C.count) : Point C.count :=
  C.mate (C.arcFun p)

include hcap in
/-- The tour is one to one. -/
theorem tour_injective : Function.Injective C.tour :=
  (C.mate_involutive hcap).injective.comp C.arcFun_involutive.injective

include hcap in
/-- The tour stays on the lakes. -/
theorem kind_iterate_tour (hp : Q.kind p.1 = .lake) (i : ℕ) :
    Q.kind ((C.tour^[i]) p).1 = .lake := by
  induction i with
  | zero => exact hp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (C.mate_spec hcap (p := C.arcFun (C.tour^[i] p)) ((C.kind_arcFun _).trans ih)).1

include hcap in
/-- The tour does not come back along an arc. -/
theorem iterate_tour_ne_arcFun : ∀ (k : ℕ) (p : Point C.count), Q.kind p.1 = .lake →
    C.tour^[k] p ≠ C.arcFun p
  | 0, p, _ => fun e => (C.arcFun_spec p).2.1 e.symm
  | 1, p, hp => (C.mate_spec hcap ((C.kind_arcFun p).trans hp)).2.1
  | k + 2, p, hp => fun e => by
    rw [Function.iterate_succ_apply'] at e
    have h1 : C.arcFun (C.tour^[k + 1] p) = C.tour p :=
      (C.mate_involutive hcap).injective (e.trans (C.mate_involutive hcap _).symm)
    have h2 := congrArg C.arcFun h1
    rw [C.arcFun_involutive, Function.iterate_succ_apply] at h2
    exact iterate_tour_ne_arcFun k (C.tour p) (C.kind_iterate_tour hcap hp 1) h2

include hcap in
/-- No arc is passed both ways. -/
theorem iterate_tour_ne_arcFun_iterate (hp : Q.kind p.1 = .lake) (i j : ℕ) :
    C.tour^[i] p ≠ C.arcFun (C.tour^[j] p) := by
  intro e
  rcases le_total j i with hle | hle <;> obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
  · rw [Nat.add_comm, Function.iterate_add_apply] at e
    exact C.iterate_tour_ne_arcFun hcap m _ (C.kind_iterate_tour hcap hp j) e
  · have h2 := congrArg C.arcFun e
    rw [C.arcFun_involutive, Nat.add_comm, Function.iterate_add_apply] at h2
    exact C.iterate_tour_ne_arcFun hcap m _ (C.kind_iterate_tour hcap hp i) h2.symm

include hcap in
/-- The tour comes back. -/
theorem minimalPeriod_tour_pos (p : Point C.count) : 0 < Function.minimalPeriod C.tour p :=
  Function.minimalPeriod_pos_of_mem_periodicPts ((C.tour_injective hcap).mem_periodicPts p)

include hcap in
/-- **On a connected rim the tour passes every rim link.** -/
theorem exists_tour_mem_arcLinks (hconn : IsPreconnected (D ∩ plBoundary 3 K.space))
    {p₀ : Point C.count} (hp₀ : Q.kind p₀.1 = .lake) :
    ∀ τ ∈ C.rimLinks, ∃ i, τ ∈ C.arcLinks (C.tour^[i] p₀) := by
  classical
  have hk : ∀ i, Q.kind (C.tour^[i] p₀).1 = .lake := C.kind_iterate_tour hcap hp₀
  refine C.rimLinks_induction hconn (P := fun τ => ∃ i, τ ∈ C.arcLinks (C.tour^[i] p₀))
    (fun τ hτ u hu a ha ha₂ haτ hau => ?_)
    (C.arcLinks_subset_rimLinks hp₀ (C.chosenLink_mem p₀)) ⟨0, C.chosenLink_mem p₀⟩
  rintro ⟨i, hi⟩
  obtain ⟨hτA, b, hb, hbτ, hj⟩ := C.mem_arcLinks.1 hi
  set p := C.tour^[i] p₀ with hpdef
  set A := Tower.facet Q pos p.1
  have hac := (C.piece.mem_faces.1 ha).2.1
  have haA : a ∈ C.nodes A := C.mem_nodes_of_link hτA haτ ha₂ hac
  have hpa : C.Joined A (C.node p) a := hj.trans (C.joined_of_link hτA hbτ haτ hb haA)
  have htwo := C.card_rimLinks_at hτ haτ ha₂ hac
  have hp : Q.kind p.1 = .lake := hk i
  by_cases hr : IsRimNode Q pos p.1 a
  · obtain ⟨z, hpz, rfl⟩ := C.exists_point haA hr
    have hz : Q.kind z.1 = .lake := (Q.kind_eq_of_sameRegion hpz).trans hp
    have hzp : z = p ∨ z = C.arcFun p := or_iff_not_imp_left.2 fun hne => C.eq_arcFun hpz hne hpa
    obtain ⟨hm, hmne, hmn, -⟩ := C.mate_spec hcap hz
    obtain ⟨σ, hσ, hzσ, -⟩ := C.exists_link_at z
    obtain ⟨σ', hσ', hzσ', -⟩ := C.exists_link_at (C.mate z)
    rw [hmn] at hzσ'
    have hne : σ ≠ σ' := fun e => by
      obtain ⟨hP, h3, hA⟩ := C.mem_links.1 (C.mem_arcLinks.1 hσ).1
      rcases C.sameRegion_or_glue (C.piece.mem_faces.1 hP).1 h3 hA
        (e ▸ (C.mem_links.1 (C.mem_arcLinks.1 hσ').1).2.2) with hs | ⟨hg, -⟩
      · exact hmne (C.eq_of_node_eq hs hmn.symm).symm
      · rw [hz] at hg
        exact absurd hg (by decide)
    have hset : C.rimLinks.filter (C.node z ⊆ ·) = {σ, σ'} :=
      (Finset.eq_of_subset_of_card_le (by
        simp [Finset.insert_subset_iff, C.arcLinks_subset_rimLinks hz hσ,
          C.arcLinks_subset_rimLinks hm hσ', hzσ, hzσ']) (by rw [htwo, Finset.card_pair hne])).symm
    rcases Finset.mem_insert.1 (hset ▸ Finset.mem_filter.2 ⟨hu, hau⟩ : u ∈ {σ, σ'}) with e | e
    · refine ⟨i, e ▸ ?_⟩
      rcases hzp with rfl | rfl
      exacts [hσ, C.arcLinks_arcFun p ▸ hσ]
    · rw [Finset.mem_singleton.1 e]
      rcases hzp with rfl | rfl
      · -- back over to the arc before
        set N := Function.minimalPeriod C.tour p₀
        have hN : 0 < N := C.minimalPeriod_tour_pos hcap p₀
        refine ⟨i + (N - 1), ?_⟩
        have h1 : C.tour (C.tour^[i + (N - 1)] p₀) = p := by
          rw [← Function.iterate_succ_apply' C.tour, Nat.succ_eq_add_one,
            show i + (N - 1) + 1 = i + N by omega, Function.iterate_add_apply,
            Function.iterate_minimalPeriod, hpdef]
        have h2 : C.mate p = C.arcFun (C.tour^[i + (N - 1)] p₀) := by
          rw [← h1]
          exact C.mate_involutive hcap _
        rw [← C.arcLinks_arcFun, ← h2]
        exact hσ'
      · refine ⟨i + 1, ?_⟩
        rw [Function.iterate_succ_apply', ← hpdef]
        exact hσ'
  · have hlA : ∀ σ ∈ (C.links A).filter (a ⊆ ·), σ ∈ C.rimLinks.filter (a ⊆ ·) := fun σ hσ =>
      Finset.mem_filter.2 ⟨C.mem_rimLinks_of_facet (Finset.mem_filter.1 hσ).1
        (by rw [hp]; decide), (Finset.mem_filter.1 hσ).2⟩
    have heq := Finset.eq_of_subset_of_card_le hlA
      (by rw [C.card_linksAt_inner haA hr, htwo])
    exact ⟨i, C.mem_arcLinks.2 ⟨(Finset.mem_filter.1 (heq ▸ Finset.mem_filter.2 ⟨hu, hau⟩ :
      u ∈ (C.links A).filter (a ⊆ ·))).1, a, haA, hau, hpa⟩⟩

include hcap in
/-- On a connected rim the tour passes every point of a lake. -/
theorem exists_tour_eq (hconn : IsPreconnected (D ∩ plBoundary 3 K.space))
    {p₀ : Point C.count} (hp₀ : Q.kind p₀.1 = .lake) (hq : Q.kind q.1 = .lake) :
    ∃ i, q = C.tour^[i] p₀ ∨ q = C.arcFun (C.tour^[i] p₀) := by
  obtain ⟨i, hi⟩ := C.exists_tour_mem_arcLinks hcap hconn hp₀ _
    (C.arcLinks_subset_rimLinks hq (C.chosenLink_mem q))
  refine ⟨i, ?_⟩
  have hk : Q.kind (C.tour^[i] p₀).1 = .lake := C.kind_iterate_tour hcap hp₀ i
  rcases (C.eq_cases_of_mem_arcLinks hi (C.chosenLink_mem q)).2 with e | e | e
  · exact e
  · rw [C.reversePoint_glue_eq_self (by rw [hk]; decide)] at e
    exact .inl e
  · rw [C.reversePoint_glue_eq_self (by rw [C.kind_arcFun, hk]; decide)] at e
    exact .inr e

end LowDimensionalTopology.Tower.IsPlacedCut
