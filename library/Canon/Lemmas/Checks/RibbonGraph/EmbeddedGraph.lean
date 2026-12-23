import Canon.Lemmas.Checks.RibbonGraph.Assembly

/-!
# Ribbon diagrams are embeddings of ribbon graphs in the cube

A ribbon diagram over the square is defined in the source as an embedding of a ribbon graph in the
cube which sends the unattached bases of ribbons to the bottom and top faces and all the rest to
the inside.  The structure `RibbonGraphB.Diagram` lists conditions on curves and squares in space
instead.  Here it is shown that they give such an embedding of every space put together as the
ribbon graph of the diagram says, and that a diagram meets the two faces in its two boundaries.

## Main results

* `Checks.RibbonGraph.records_diagramAssembly`: the points of a diagram form a ribbon graph with the
  attachments that the diagram records.
* `Checks.RibbonGraph.exists_isEmbedding`: a diagram is an embedding of its ribbon graph.
* `Checks.RibbonGraph.mem_support_face_iff`: the intersection of a diagram with a face of the cube.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped unitInterval

universe v u

namespace Checks.RibbonGraph

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The unattached bases of the ribbons of a ribbon graph: the bases that are not the other base of
the same ribbon and do not lie on a coupon. -/
def Assembly.looseEnds (G : Assembly X) : Set X :=
  {p | ∃ r e, p = G.strand r (strandEnd e) ∧ G.strand r 0 ≠ G.strand r 1 ∧
    ∀ c q, p ≠ G.square c q}

/-- The unattached bases are the free bases of the record. -/
theorem Records.mem_looseEnds_iff {Γ : RibbonGraphB} {G : Assembly X} (h : Records Γ G) {p : X} :
    p ∈ G.looseEnds ↔
      ∃ b, Γ.IsFree b ∧ p = G.strand (b.1.cast h.ribbons_eq) (strandEnd b.2) := by
  constructor
  · rintro ⟨r, e, rfl, h0, hq⟩
    refine ⟨(r.cast h.ribbons_eq.symm, e), ⟨?_, fun c top hb => ?_⟩, rfl⟩
    · rw [← Bool.not_eq_true, h.annular_iff]
      exact h0
    · obtain ⟨xs, -, hl⟩ := h.legs_eq c top
      obtain ⟨x, -, hx⟩ := exists_of_mem hl hb
      exact hq _ _ hx
  · rintro ⟨b, ⟨ha, hb⟩, rfl⟩
    refine ⟨_, _, rfl, ?_, fun c q hq => ?_⟩
    · rw [Ne, ← h.annular_iff, ha]
      exact Bool.false_ne_true
    · obtain ⟨-, -, top, x, -, rfl, -⟩ := G.eq_base_of_eq hq
      exact hb (c.cast h.coupons_eq.symm) top (h.mem_legs b _ top x hq)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- The attached bases of the ribbons of a diagram lie inside the bases of the coupons, in their
order from left to right. -/
theorem exists_positions (D : Diagram A B) (c : Fin D.graph.coupons) (top : Bool) :
    ∃ xs : List I, xs.SortedLT ∧ (∀ x ∈ xs, 0 < x ∧ x < 1) ∧
      List.Forall₂ (fun b x => D.strand b.1 (strandEnd b.2) = D.plaque c (basePoint top x))
        (D.graph.legs c top) xs := by
  obtain ⟨xs, hxs, hx, hl⟩ := D.legs_attached c top
  lift xs to List I using fun x h => Ioo_subset_Icc_self (hx x h)
  rw [List.sortedLT_iff_pairwise, List.pairwise_map] at hxs
  exact ⟨xs, List.sortedLT_iff_pairwise.2 hxs, fun x h => hx x (List.mem_map_of_mem h),
    (List.forall₂_map_right_iff.1 hl).imp fun b x h => h.1⟩

/-- The strand of a ribbon among the points of a diagram. -/
def supportStrand (D : Diagram A B) (r : Fin D.graph.ribbons) (t : I) : D.support :=
  ⟨D.strand r t, .inl (mem_iUnion.2 ⟨r, t, t.2, rfl⟩)⟩

/-- The square of a coupon among the points of a diagram. -/
def supportSquare (D : Diagram A B) (c : Fin D.graph.coupons) (q : unitSquare) : D.support :=
  ⟨D.plaque c q, .inr (mem_iUnion.2 ⟨c, q, q.2, rfl⟩)⟩

/-- The strands of a diagram are continuous. -/
theorem continuous_supportStrand (D : Diagram A B) (r : Fin D.graph.ribbons) :
    Continuous (supportStrand D r) :=
  ((D.strand_contDiff r).continuous.comp continuous_subtype_val).subtype_mk _

/-- The squares of a diagram are continuous. -/
theorem continuous_supportSquare (D : Diagram A B) (c : Fin D.graph.coupons) :
    Continuous (supportSquare D c) :=
  ((D.plaque_contDiff c).continuous.comp continuous_subtype_val).subtype_mk _

/-- The points of a diagram are those of its strands and squares. -/
theorem exists_eq_supportStrand_or (D : Diagram A B) (p : D.support) :
    (∃ r t, supportStrand D r t = p) ∨ ∃ c q, supportSquare D c q = p := by
  obtain ⟨p, hp | hp⟩ := p
  · obtain ⟨r, t, ht, rfl⟩ := mem_iUnion.1 hp
    exact .inl ⟨r, ⟨t, ht⟩, rfl⟩
  · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hp
    exact .inr ⟨c, ⟨q, hq⟩, rfl⟩

/-- The ribbon graph formed by the points of a ribbon diagram in the cube. -/
def diagramAssembly (D : Diagram A B) : Assembly D.support where
  ribbons := D.graph.ribbons
  coupons := D.graph.coupons
  dir := D.graph.dir
  strand := supportStrand D
  square := supportSquare D
  continuous_strand := continuous_supportStrand D
  continuous_square := continuous_supportSquare D
  covers := exists_eq_supportStrand_or D
  isOpen_of_preimage := isOpen_of_preimage (continuous_supportStrand D)
    (continuous_supportSquare D) (exists_eq_supportStrand_or D)
  eq_of_strand {r r' t t'} h := by
    obtain ⟨rfl, h1⟩ := D.strand_injective r r' t t' t.2 t'.2 (congrArg Subtype.val h)
    refine ⟨rfl, h1.imp Subtype.ext ?_⟩
    rintro ⟨-, h2⟩
    rcases abs_eq one_pos.le |>.1 h2 with h2 | h2
    · exact ⟨true, Subtype.ext (by linarith [t.2.2, t'.2.1, level_true] : (t : ℝ) = level true),
        Subtype.ext (by linarith [t.2.2, t'.2.1, level_false] : (t' : ℝ) = level false)⟩
    · exact ⟨false, Subtype.ext (by linarith [t.2.1, t'.2.2, level_false] : (t : ℝ) = level false),
        Subtype.ext (by linarith [t.2.1, t'.2.2, level_true] : (t' : ℝ) = level true)⟩
  eq_of_square {c c' q q'} h := by
    obtain ⟨h1, h2⟩ := D.plaque_injective c c' q q' q.2 q'.2 (congrArg Subtype.val h)
    exact ⟨h1, Subtype.ext h2⟩
  eq_base_of_eq {r c t q} h := by
    have h0 : D.strand r t = D.plaque c q := congrArg Subtype.val h
    obtain ⟨e, top, hb, ht, hq⟩ := D.strand_plaque r c t q t.2 q.2 h0
    obtain ⟨xs, -, hx, hl⟩ := exists_positions D c top
    obtain ⟨x, hxs, hbx⟩ := exists_of_mem hl hb
    obtain rfl : t = strandEnd e := Subtype.ext ht
    obtain rfl : q = basePoint top x :=
      Subtype.ext (D.plaque_injective c c _ _ q.2 (basePoint top x).2 (h0.symm.trans hbx)).2
    refine ⟨fun h1 => ?_, e, top, x, rfl, rfl, hx x hxs⟩
    obtain ⟨-, h2 | h2⟩ := D.strand_injective r r 0 1 (by simp) (by simp) (congrArg Subtype.val h1)
    · exact zero_ne_one h2
    · exact D.graph.annular_not_leg r e c top h2.1 hb

/-- The record of attachments of a diagram is that of the ribbon graph formed by its points. -/
theorem records_diagramAssembly (D : Diagram A B) : Records D.graph (diagramAssembly D) where
  ribbons_eq := rfl
  coupons_eq := rfl
  dir_eq _ := rfl
  annular_iff r := by
    constructor
    · intro h
      have h1 := (D.annular_periodic r h).1 0
      rw [zero_add] at h1
      exact Subtype.ext h1.symm
    · intro h
      obtain ⟨-, h2 | h2⟩ := D.strand_injective r r 0 1 (by simp) (by simp) (congrArg Subtype.val h)
      · exact (zero_ne_one h2).elim
      · exact h2.1
  legs_eq c top := by
    obtain ⟨xs, hxs, -, hl⟩ := exists_positions D c top
    exact ⟨xs, hxs, hl.imp fun b x h => Subtype.ext h⟩
  mem_legs b c top x h := by
    obtain ⟨e, top', hb, h1, h2⟩ := D.strand_plaque b.1 c _ _ (strandEnd b.2).2 (basePoint top x).2
      (congrArg Subtype.val h)
    obtain rfl := level_injective h1
    obtain rfl := level_injective h2
    exact hb

/-- A ribbon diagram is an embedding in the cube of any space put together as its record of
attachments says: strands and coupons go to those of the diagram, with their bases, the unattached
bases of ribbons go to the bottom and top faces, and all the rest goes to the open cube. -/
theorem exists_isEmbedding (D : Diagram A B) {G : Assembly X}
    (h : Records D.graph G) : ∃ ι : X → ℝ × ℝ × ℝ, Topology.IsEmbedding ι ∧ range ι = D.support ∧
      (∀ r, ∃ ρ : I ≃o I, ∀ t, ι (G.strand (r.cast h.ribbons_eq) t) = D.strand r (ρ t)) ∧
      (∀ c, IsSameCoupon (ι ∘ G.square (c.cast h.coupons_eq)) fun q => D.plaque c q) ∧
      (∀ p ∈ G.looseEnds, ((ι p).1, (ι p).2.1) ∈ openSquare ∧
        ((ι p).2.2 = 0 ∨ (ι p).2.2 = 1)) ∧
      ∀ p ∉ G.looseEnds, ι p ∈ openCube := by
  obtain ⟨hr, hc, e, -, hs, hq⟩ := h.isIso (records_diagramAssembly D)
  have hs' : ∀ r, ∃ ρ : I ≃o I, ∀ t,
      (e (G.strand (r.cast h.ribbons_eq) t) : ℝ × ℝ × ℝ) = D.strand r (ρ t) := by
    intro r
    obtain ⟨ρ, hρ⟩ := hs (r.cast h.ribbons_eq)
    exact ⟨ρ, fun t => congrArg Subtype.val (hρ t)⟩
  refine ⟨fun p => e p, Topology.IsEmbedding.subtypeVal.comp e.isEmbedding, ?_, hs', fun c => ?_,
    fun p hp => ?_, fun p hp => ?_⟩
  · rw [show (fun p => (e p : ℝ × ℝ × ℝ)) = Subtype.val ∘ e from rfl, e.surjective.range_comp,
      Subtype.range_coe]
  · obtain ⟨ρ, hρ, h1⟩ := hq (c.cast h.coupons_eq)
    exact ⟨ρ, fun q => congrArg Subtype.val (hρ q), h1⟩
  · obtain ⟨b, hb, rfl⟩ := h.mem_looseEnds_iff.1 hp
    obtain ⟨ρ, hρ⟩ := hs' b.1
    obtain ⟨top, a, ha, -, -, hv, -⟩ := D.free_end b hb
    have h1 : (e (G.strand (b.1.cast h.ribbons_eq) (strandEnd b.2)) : ℝ × ℝ × ℝ) =
        (a.1.1, a.1.2, level top) := by
      rw [hρ, map_strandEnd]
      exact hv
    beta_reduce
    rw [h1]
    refine ⟨?_, by cases top <;> simp [level]⟩
    cases top
    · exact A.mem_openSquare a ha
    · exact B.mem_openSquare a ha
  · rcases G.covers p with ⟨r, t, rfl⟩ | ⟨c, q, rfl⟩
    · obtain ⟨ρ, hρ⟩ := hs' (r.cast h.ribbons_eq.symm)
      have h1 := hρ t
      rw [Fin.cast_cast, Fin.cast_eq_self] at h1
      beta_reduce
      rw [h1]
      refine D.strand_mem_openCube _ _ (ρ t).2 fun b hb ht => hp ?_
      refine h.mem_looseEnds_iff.2 ⟨_, hb, congrArg (G.strand r) (ρ.injective ?_)⟩
      exact (Subtype.ext ht).trans (map_strandEnd ρ b).symm
    · obtain ⟨ρ, hρ, -⟩ := hq c
      have h1 := congrArg Subtype.val (hρ (ρ.symm q))
      rw [Function.comp_apply, ρ.apply_symm_apply] at h1
      beta_reduce
      rw [← h1]
      exact D.plaque_mem_openCube _ _ (ρ.symm q).2

/-- A ribbon diagram meets the bottom face of the cube in the points of its bottom boundary, and the
top face in those of its top boundary. -/
theorem mem_support_face_iff (D : Diagram A B) (top : Bool) (x y : ℝ) :
    (x, y, level top) ∈ D.support ↔ ∃ a ∈ (if top then B else A).pts, a.1 = (x, y) := by
  have hl : level top ∉ Ioo (0 : ℝ) 1 := by cases top <;> simp [level]
  constructor
  · rintro (hp | hp)
    · obtain ⟨r, t, ht, hr⟩ := mem_iUnion.1 hp
      by_cases hf : ∃ e, D.graph.IsFree (r, e) ∧ t = level e
      · obtain ⟨e, hb, rfl⟩ := hf
        obtain ⟨top', a, ha, -, -, hv, -⟩ := D.free_end (r, e) hb
        have h1 := hr.symm.trans hv
        obtain rfl := level_injective (congrArg (fun p => p.2.2) h1)
        exact ⟨a, ha, Prod.ext (congrArg Prod.fst h1).symm (congrArg (fun p => p.2.1) h1).symm⟩
      · have := D.strand_mem_openCube r t ht fun e he ht => hf ⟨e, he, ht⟩
        rw [hr] at this
        exact (hl this.2).elim
    · obtain ⟨c, q, hq, hc⟩ := mem_iUnion.1 hp
      have := D.plaque_mem_openCube c q hq
      rw [hc] at this
      exact (hl this.2).elim
  · rintro ⟨a, ha, h⟩
    obtain ⟨b, -, hb⟩ := D.boundary_covered top a ha
    rw [h] at hb
    exact .inl (mem_iUnion.2 ⟨b.1, _, level_mem_Icc b.2, hb⟩)

end Checks.RibbonGraph
