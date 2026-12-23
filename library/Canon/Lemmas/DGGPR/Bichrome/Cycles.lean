import Canon.DGGPR.StateSpace.BichromeGraph
import Canon.Lemmas.RibbonGraph.LegDirection

/-!
# The red cycles of a bichrome graph

A bichrome graph has finitely many red cycles. Each red edge is on one of them, and functions of the
red edges that do not change across coupons are constant on each of them.

## Main results

* `DGGPR.exists_areCycles`: the cycles have numbers.
* `DGGPR.AreCycles.exists_number`: each red edge is on one cycle.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set

universe v u

noncomputable section

namespace DGGPR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  {A B : Boundary (BichromeColour C)} (D : Diagram A B)

/-- The red edges. -/
abbrev RedEdge : Type :=
  {r : Fin D.graph.ribbons // D.colouring.ribbon r = BichromeColour.red C}

variable {D}

/-- A red edge with the coupons at its ends. -/
def redPiece (r : RedEdge D) : Set (ℝ × ℝ × ℝ) :=
  D.strand r '' Icc 0 1 ∪
    ⋃ c : {c : Fin D.graph.coupons // ∃ top e, (r.1, e) ∈ D.graph.legs c top},
      D.plaque c '' unitSquare

theorem redPart_eq_iUnion : redPart D.figure = ⋃ r : RedEdge D, redPiece r := by
  ext p
  rw [mem_iUnion]
  constructor
  · rintro ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, hr, rfl | ⟨_, ⟨c, rfl⟩, ⟨q, hq⟩, q', rfl⟩⟩
    · exact ⟨⟨r, hr⟩, .inl ⟨s, hs, rfl⟩⟩
    · obtain ⟨e, top, hl, -⟩ := D.strand_plaque r c s q hs q.2 hq.symm
      exact ⟨⟨r, hr⟩, .inr (mem_iUnion.2 ⟨⟨c, top, e, hl⟩, _, q'.2, rfl⟩)⟩
  · rintro ⟨⟨r, hr⟩, ⟨s, hs, rfl⟩ | h⟩
    · exact ⟨_, ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, hr, .inl rfl⟩
    · obtain ⟨⟨c, top, e, hl⟩, q, hq, rfl⟩ := mem_iUnion.1 h
      obtain ⟨x, hx, hleg, -⟩ := D.exists_isLegAt hl
      exact ⟨_, ⟨r, level e, Diagram.level_mem e, 1, one_pos, 1, one_pos, 0, rfl⟩, hr,
        .inr ⟨_, ⟨c, rfl⟩, ⟨⟨_, Diagram.mem_unitSquare_level hx top⟩, hleg.symm⟩, ⟨q, hq⟩, rfl⟩⟩

theorem redPiece_subset (r : RedEdge D) : redPiece r ⊆ redPart D.figure :=
  redPart_eq_iUnion.superset.trans' (subset_iUnion _ r)

theorem isPreconnected_redPiece (r : RedEdge D) : _root_.IsPreconnected (redPiece r) := by
  have hs : _root_.IsPreconnected (D.strand r '' Icc 0 1) :=
    isPreconnected_Icc.image _ (D.strand_contDiff r).continuous.continuousOn
  refine isPreconnected_of_forall (D.strand r 0) ?_
  rintro y (hy | hy)
  · exact ⟨_, subset_union_left, ⟨0, by simp, rfl⟩, hy, hs⟩
  · obtain ⟨⟨c, top, e, hl⟩, hy⟩ := mem_iUnion.1 hy
    obtain ⟨x, hx, hleg, -⟩ := D.exists_isLegAt hl
    have hc : _root_.IsPreconnected (D.plaque c '' unitSquare) :=
      (isPreconnected_Icc.prod isPreconnected_Icc).image _
        (D.plaque_contDiff c).continuous.continuousOn
    exact ⟨_, union_subset_union_right _ (subset_iUnion_of_subset ⟨c, top, e, hl⟩ le_rfl),
      .inl ⟨0, by simp, rfl⟩, .inr hy, hs.union (D.strand r (level e))
        ⟨_, Diagram.level_mem e, rfl⟩ ⟨_, Diagram.mem_unitSquare_level hx top, hleg.symm⟩ hc⟩

theorem isClosed_redPiece (r : RedEdge D) : IsClosed (redPiece r) :=
  (isCompact_Icc.image (D.strand_contDiff r).continuous).isClosed.union <|
    isClosed_iUnion_of_finite fun c =>
      ((isCompact_Icc.prod isCompact_Icc).image (D.plaque_contDiff c).continuous).isClosed

theorem strand_mem_redPiece (r : RedEdge D) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    D.strand r s ∈ redPiece r :=
  .inl ⟨s, hs, rfl⟩

/-- **A bichrome graph has finitely many red cycles.** -/
theorem exists_areCycles (D : Diagram A B) :
    ∃ (n : ℕ) (Z : Fin n → Set (ℝ × ℝ × ℝ)), AreCycles D.figure Z := by
  have hfin : (connectedComponentIn (redPart D.figure) '' redPart D.figure).Finite := by
    refine (finite_range fun r : RedEdge D =>
      connectedComponentIn (redPart D.figure) (D.strand r 0)).subset ?_
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨r, hr⟩ := mem_iUnion.1 (redPart_eq_iUnion.subset hp)
    exact ⟨r, connectedComponentIn_eq ((isPreconnected_redPiece r).subset_connectedComponentIn
      (strand_mem_redPiece r ⟨le_rfl, zero_le_one⟩) (redPiece_subset r) hr)⟩
  have := hfin.to_subtype
  let e := (Finite.equivFin (connectedComponentIn (redPart D.figure) '' redPart D.figure)).symm
  exact ⟨_, fun j => (e j).1, Subtype.val_injective.comp e.injective, by
    rw [← Function.comp_def Subtype.val e, e.surjective.range_comp, Subtype.range_coe]⟩

namespace AreCycles

variable {n : ℕ} {Z : Fin n → Set (ℝ × ℝ × ℝ)} (hZ : AreCycles D.figure Z)

include hZ

theorem eq_connectedComponentIn {j : Fin n} {p : ℝ × ℝ × ℝ} (hp : p ∈ Z j) :
    p ∈ redPart D.figure ∧ Z j = connectedComponentIn (redPart D.figure) p := by
  obtain ⟨q, hq, h⟩ := hZ.2.subset (mem_range_self j)
  rw [← h] at hp ⊢
  exact ⟨connectedComponentIn_subset _ _ hp, connectedComponentIn_eq hp⟩

/-- Each red edge is on one cycle. -/
theorem existsUnique (r : RedEdge D) : ∃! j, redPiece r ⊆ Z j := by
  have h0 : D.strand r 0 ∈ redPiece r := strand_mem_redPiece r ⟨le_rfl, zero_le_one⟩
  obtain ⟨j, hj⟩ := hZ.2.superset (mem_image_of_mem _ (redPiece_subset r h0))
  refine ⟨j, ?_, fun l hl => hZ.1 ?_⟩
  · show redPiece r ⊆ Z j
    rw [hj]
    exact (isPreconnected_redPiece r).subset_connectedComponentIn h0 (redPiece_subset r)
  · rw [hj, (hZ.eq_connectedComponentIn (hl h0)).2]

/-- The cycles have no point in common. -/
theorem eq_of_mem {j l : Fin n} {p : ℝ × ℝ × ℝ} (hj : p ∈ Z j) (hl : p ∈ Z l) : j = l :=
  hZ.1 ((hZ.eq_connectedComponentIn hj).2.trans (hZ.eq_connectedComponentIn hl).2.symm)

/-- The number of the cycle of a red edge. -/
def number (r : RedEdge D) : Fin n :=
  (hZ.existsUnique r).choose

theorem redPiece_subset_iff {r : RedEdge D} {j : Fin n} : redPiece r ⊆ Z j ↔ hZ.number r = j :=
  ⟨fun h => ((hZ.existsUnique r).choose_spec.2 j h).symm,
    fun h => h ▸ (hZ.existsUnique r).choose_spec.1⟩

/-- The red edges at a coupon are on one cycle. -/
theorem number_eq_of_legs {c : Fin D.graph.coupons} {top top' e e' : Bool} {r r' : RedEdge D}
    (h : (r.1, e) ∈ D.graph.legs c top) (h' : (r'.1, e') ∈ D.graph.legs c top') :
    hZ.number r = hZ.number r' :=
  have key : ∀ {a : RedEdge D} {t e : Bool}, (a.1, e) ∈ D.graph.legs c t →
      D.plaque c (0, 0) ∈ redPiece a := fun hl =>
    .inr (mem_iUnion.2 ⟨⟨c, _, _, hl⟩, (0, 0), by simp [unitSquare], rfl⟩)
  hZ.eq_of_mem (hZ.redPiece_subset_iff.2 rfl (key h)) (hZ.redPiece_subset_iff.2 rfl (key h'))

/-- Each cycle has a red edge. -/
theorem exists_redPiece_subset (j : Fin n) : ∃ r : RedEdge D, redPiece r ⊆ Z j := by
  obtain ⟨p, hp, h⟩ := hZ.2.subset (mem_range_self j)
  obtain ⟨r, hr⟩ := mem_iUnion.1 (redPart_eq_iUnion.subset hp)
  exact ⟨r, h ▸ (isPreconnected_redPiece r).subset_connectedComponentIn hr (redPiece_subset r)⟩

/-- A function of the red edges that is equal at each coupon is constant on each cycle. -/
theorem eq_of_forall_legs {β : RedEdge D → Bool} (hβ : ∀ c top top' e e' (r r' : RedEdge D),
      (r.1, e) ∈ D.graph.legs c top → (r'.1, e') ∈ D.graph.legs c top' → β r = β r')
    {j : Fin n} {r r' : RedEdge D} (h : redPiece r ⊆ Z j) (h' : redPiece r' ⊆ Z j) :
    β r = β r' := by
  -- edges whose pieces meet have the same value
  have key : ∀ (a b : RedEdge D) y, y ∈ redPiece a → y ∈ redPiece b → β a = β b := by
    rintro a b y (⟨s, hs, rfl⟩ | ha) (⟨s', hs', e⟩ | hb)
    · rw [Subtype.ext (D.strand_injective _ _ _ _ hs' hs e).1]
    · obtain ⟨⟨c, top, e, hl⟩, q, hq, e'⟩ := mem_iUnion.1 hb
      obtain ⟨e₁, top₁, hl₁, -⟩ := D.strand_plaque a c s q hs hq e'.symm
      exact hβ c _ _ _ _ _ _ hl₁ hl
    · obtain ⟨⟨c, top, e₀, hl⟩, q, hq, e'⟩ := mem_iUnion.1 ha
      obtain ⟨e₁, top₁, hl₁, -⟩ := D.strand_plaque b c s' q hs' hq (e.trans e'.symm)
      exact hβ c _ _ _ _ _ _ hl hl₁
    · obtain ⟨⟨c, top, e₀, hl⟩, q, hq, rfl⟩ := mem_iUnion.1 ha
      obtain ⟨⟨c', top', e₁, hl'⟩, q', hq', e'⟩ := mem_iUnion.1 hb
      obtain rfl : c' = c := (D.plaque_injective _ _ _ _ hq' hq e').1
      exact hβ _ _ _ _ _ _ _ hl hl'
  let P : Bool → Set (ℝ × ℝ × ℝ) := fun b => ⋃ a : {a : RedEdge D // β a = b}, redPiece a.1
  have hP : ∀ b, IsClosed (P b) := fun b => isClosed_iUnion_of_finite fun a => isClosed_redPiece _
  have hmem : ∀ a : RedEdge D, redPiece a ⊆ Z j → (Z j ∩ P (β a)).Nonempty := fun a ha =>
    have h0 := strand_mem_redPiece a (s := 0) ⟨le_rfl, zero_le_one⟩
    ⟨_, ha h0, mem_iUnion.2 ⟨⟨a, rfl⟩, h0⟩⟩
  have hcov : Z j ⊆ P true ∪ P false := fun y hy => by
    obtain ⟨a, ha⟩ := mem_iUnion.1 (redPart_eq_iUnion.subset (hZ.eq_connectedComponentIn hy).1)
    have hy : y ∈ P (β a) := mem_iUnion.2 ⟨⟨a, rfl⟩, ha⟩
    cases e : β a
    · exact .inr (e ▸ hy)
    · exact .inl (e ▸ hy)
  have hconn : _root_.IsPreconnected (Z j) := by
    obtain ⟨p, -, h⟩ := hZ.2.subset (mem_range_self j)
    exact h ▸ isPreconnected_connectedComponentIn
  by_contra hne
  obtain ⟨y, -, h₁, h₂⟩ : (Z j ∩ (P true ∩ P false)).Nonempty := by
    refine isPreconnected_closed_iff.1 hconn _ _ (hP _) (hP _) hcov ?_ ?_
    · cases e : β r
      · have e' : β r' = true := by simpa [e] using Ne.symm hne
        exact e' ▸ hmem r' h'
      · exact e ▸ hmem r h
    · cases e : β r
      · exact e ▸ hmem r h
      · have e' : β r' = false := by simpa [e] using Ne.symm hne
        exact e' ▸ hmem r' h'
  obtain ⟨⟨a, ha⟩, hya⟩ := mem_iUnion.1 h₁
  obtain ⟨⟨b, hb⟩, hyb⟩ := mem_iUnion.1 h₂
  exact Bool.noConfusion (ha.symm.trans ((key a b y hya hyb).trans hb))

end AreCycles

end DGGPR
