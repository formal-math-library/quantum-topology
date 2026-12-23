/-
The five families of the surgery triangle with the auxiliary one.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Plus.AuxSmall

/-!
# The five families

For a small width of a frame in general position the lower circles, the auxiliary family and the
three upper families form a multi-diagram of five families with the basepoint of the frame.  Its
quadruples without the auxiliary family and without the lower circles are those used before.

## Main definitions

* `FloerAnalysis.Surgery.TriangleFrame.pentagonFamilies`: the five families, in this order.
* `FloerAnalysis.Surgery.TriangleFrame.auxPentagon`: the multi-diagram.

## Main results

* `FloerAnalysis.Surgery.TriangleFrame.IsAuxSmall.no_triple_lower`: no point of a lower circle is
  on two of the other families.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Function Manifold Manifold3 HeegaardFloer HeegaardFloer.CurveFamily

noncomputable section

namespace FloerAnalysis.Surgery.TriangleFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} {F : TriangleFrame S t}
  {Q K : Set S} {circ : S → Fin (t + 1)} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S} {ε : ℝ} {hε : 0 < ε}
  {hε' : ε ≤ 1}

/-- The lower circles, the auxiliary family and the three upper families. -/
def pentagonFamilies (F : TriangleFrame S t) (hε : 0 < ε) (hε' : ε ≤ 1) :
    Fin 5 → Fin (t + 1) → Circle → S :=
  ![F.lower, F.auxSystem hε hε', F.meridianSystem, F.middleSystem hε hε', F.longitudeSystem ε]

variable [RiemannSurface S]

/-- Any two of the five families cross. -/
theorem IsAuxSmall.crosses [CompactSpace S] (h : F.IsAuxSmall Q K circ lo hi ch q hε hε')
    {i j : Fin 5} (hij : i ≠ j) :
    Crosses (F.pentagonFamilies hε hε' i) (F.pentagonFamilies hε hε' j) := by
  obtain ⟨h12, h13, h23⟩ := F.crosses_upper hε h.isSmall.lt_half h.isSmall.le_radius
  obtain ⟨hd1, hd2, hd3⟩ := F.crosses_auxSystem hε h.isSmall.lt_half h.isSmall.le_radius
  obtain ⟨h02, h03⟩ := h.isSmall.crosses_lower
  have h0d := h.crosses_lower
  have h01 := F.crosses_lower_axes.1
  have symm : ∀ {d : ℕ} {a b : Fin d → Circle → S}, Crosses a b → Crosses b a :=
    fun hab i j s u e hne => hab j i u s e.symm (by
      rw [im_conj_mul_eq_signedArea] at hne ⊢
      simp only [signedArea] at hne ⊢
      linarith)
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl hij
    | exact h01
    | exact h02
    | exact h03
    | exact h0d
    | exact h12
    | exact h13
    | exact h23
    | exact hd1
    | exact hd2
    | exact hd3
    | exact symm h01
    | exact symm h02
    | exact symm h03
    | exact symm h0d
    | exact symm h12
    | exact symm h13
    | exact symm h23
    | exact symm hd1
    | exact symm hd2
    | exact symm hd3

omit [RiemannSurface S] in
/-- No point of a lower circle is on two of the other families. -/
theorem IsAuxSmall.no_triple_lower (h : F.IsAuxSmall Q K circ lo hi ch q hε hε') :
    circleSet F.lower ∩ (circleSet (F.auxSystem hε hε') ∩ circleSet F.meridianSystem) = ∅ ∧
    circleSet F.lower ∩
      (circleSet (F.auxSystem hε hε') ∩ circleSet (F.middleSystem hε hε')) = ∅ ∧
    circleSet F.lower ∩
      (circleSet (F.auxSystem hε hε') ∩ circleSet (F.longitudeSystem ε)) = ∅ :=
  ⟨disjoint_iff_inter_eq_empty.1 (h.aux_upper.mono_right (inter_subset_inter_right _
      (subset_union_left.trans subset_union_left))),
    disjoint_iff_inter_eq_empty.1 (h.aux_upper.mono_right (inter_subset_inter_right _
      (subset_union_right.trans subset_union_left))),
    disjoint_iff_inter_eq_empty.1 (h.aux_upper.mono_right (inter_subset_inter_right _
      subset_union_right))⟩

variable [Nonempty S]

/-- **The five families**, when the upper families do not disconnect. -/
def auxPentagon (h : F.IsAuxSmall Q K circ lo hi ch q hε hε')
    (hS : _root_.Surface.IsOfType S (t + 1) 0 0)
    (hconn : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ) : MultiDiagram 5 where
  two_le := by norm_num
  genus := t + 1
  k := 1
  d := t + 1
  d_add_one := rfl
  d_pos := Nat.succ_pos t
  Surface := S
  isOfType := hS
  curve := F.pentagonFamilies hε hε'
  w := fun _ => F.base
  curve_isSmoothEmbedding := fun i => by
    have h2 := h.isSmall.lt_half
    fin_cases i
    exacts [F.lower_isSmoothEmbedding,
      F.isSmoothEmbedding_auxSystem hε (by linarith) h.isSmall.le_radius,
      F.isSmoothEmbedding_meridianSystem,
      F.isSmoothEmbedding_middleSystem hε (by linarith) h.isSmall.le_radius,
      F.isSmoothEmbedding_longitudeSystem hε h2]
  curve_disjoint := fun i => by
    have h2 := h.isSmall.lt_half
    fin_cases i
    exacts [F.lower_disjoint, F.disjoint_auxSystem hε (by linarith) h.isSmall.le_radius,
      F.disjoint_meridianSystem, F.disjoint_middleSystem hε (by linarith) h.isSmall.le_radius,
      F.disjoint_longitudeSystem hε h2]
  transverse := fun i j hij =>
    have : CompactSpace S := hS.compactSpace
    h.crosses hij
  no_triple_point := fun i j l hij hjl hil m m' m'' => by
    have : CompactSpace S := hS.compactSpace
    obtain ⟨e₁, e₂, e₃, e₄⟩ := h.isSmall.no_triple
    obtain ⟨a₁, a₂, a₃⟩ := F.auxSystem_no_triple hε h.isSmall.lt_half h.isSmall.le_radius
    obtain ⟨b₁, b₂, b₃⟩ := h.no_triple_lower
    refine eq_empty_of_forall_notMem fun p hp => ?_
    obtain ⟨⟨h1, h2⟩, h3⟩ := hp
    have hi : p ∈ circleSet (F.pentagonFamilies hε hε' i) := mem_iUnion.2 ⟨m, h1⟩
    have hj : p ∈ circleSet (F.pentagonFamilies hε hε' j) := mem_iUnion.2 ⟨m', h2⟩
    have hl : p ∈ circleSet (F.pentagonFamilies hε hε' l) := mem_iUnion.2 ⟨m'', h3⟩
    have key : ∀ a b c : Fin 5, a < b → b < c → p ∈ circleSet (F.pentagonFamilies hε hε' a) →
        p ∈ circleSet (F.pentagonFamilies hε hε' b) →
        p ∈ circleSet (F.pentagonFamilies hε hε' c) → False := by
      intro a b c hab hbc ha hb hc
      fin_cases a <;> fin_cases b <;>
        first | exact absurd hab (by decide) | (fin_cases c <;> first
          | exact absurd hbc (by decide)
          | exact notMem_empty p (b₁.subset ⟨ha, hb, hc⟩)
          | exact notMem_empty p (b₂.subset ⟨ha, hb, hc⟩)
          | exact notMem_empty p (b₃.subset ⟨ha, hb, hc⟩)
          | exact notMem_empty p (e₁.subset ⟨ha, hb, hc⟩)
          | exact notMem_empty p (e₂.subset ⟨ha, hb, hc⟩)
          | exact notMem_empty p (e₃.subset ⟨ha, hb, hc⟩)
          | exact notMem_empty p (e₄.subset ⟨ha, hb, hc⟩)
          | exact notMem_empty p (a₁.subset ⟨ha, hb, hc⟩)
          | exact notMem_empty p (a₂.subset ⟨ha, hb, hc⟩)
          | exact notMem_empty p (a₃.subset ⟨ha, hb, hc⟩))
    rcases hij.lt_or_gt with a | a <;> rcases hjl.lt_or_gt with b | b <;>
      rcases hil.lt_or_gt with c | c
    exacts [key i j l a b hi hj hl, (lt_asymm (a.trans b) c).elim, key i l j c b hi hl hj,
      key l i j c a hl hi hj, key j i l a c hj hi hl, key j l i b c hj hl hi,
      (lt_asymm c (b.trans a)).elim, key l j i b a hl hj hi]
  w_injective := fun a b _ => Subsingleton.elim a b
  w_notMem := fun m i => by
    have : CompactSpace S := hS.compactSpace
    obtain ⟨n₀, n₁, n₂, n₃⟩ := h.isSmall.base_notMem
    fin_cases i
    exacts [n₀, fun e => F.base_outside (F.auxSystem_subset_inner hε hε' h.isSmall.lt_half
      h.isSmall.le_radius e), n₁, n₂, n₃]
  component := fun i p hp => by
    have : CompactSpace S := hS.compactSpace
    obtain ⟨n₀, n₁, n₂, n₃⟩ := h.isSmall.base_notMem
    have nd : F.base ∉ circleSet (F.auxSystem hε hε') := fun e => F.base_outside
      (F.auxSystem_subset_inner hε hε' h.isSmall.lt_half h.isSmall.le_radius e)
    have hpre : IsPreconnected (circleSet (F.pentagonFamilies hε hε' i))ᶜ := by
      fin_cases i
      exacts [F.lower_isPreconnected,
        F.isPreconnected_compl_auxSystem hε h.isSmall.lt_half h.isSmall.le_radius,
        hconn 1 (by decide), hconn 2 (by decide), hconn 3 (by decide)]
    refine ⟨0, hpre.subset_connectedComponentIn hp Subset.rfl ?_, fun m _ => Subsingleton.elim m 0⟩
    fin_cases i
    exacts [n₀, nd, n₁, n₂, n₃]

end FloerAnalysis.Surgery.TriangleFrame
