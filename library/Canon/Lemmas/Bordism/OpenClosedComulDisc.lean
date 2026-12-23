import Canon.Lemmas.Bordism.OpenClosedHexagonDisc

/-!
# The hexagon as a morphism from one interval to two intervals

The reversed disc of the multiplication: with the orientation reversed and the intervals
renumbered by translations, the target of the multiplication becomes the source and its two
sources become the targets.

* `OpenClosedHexagon.renumber`: the translations of the intervals.
* `OpenClosedHexagon.comulDisc`: the representative.
-/

open Set Topology Manifold ChartedSpace Filter Module
open scoped ContDiff Pointwise

noncomputable section

namespace OpenClosedHexagon

/-- The translation of the new interval of index `i` onto the old one. -/
def renumberShift : Fin 3 → ℝ := ![2, -1, -1]

/-- The old index of an interval. -/
def oldIndex : Fin 3 → Fin 3 := ![2, 0, 1]

/-- The renumbering of the three intervals. -/
def renumber (q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  q + !₂[renumberShift (pieceIdx q), 0]

/-- The inverse renumbering. -/
def renumberInv (q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if q 0 < 5 / 2 then q + !₂[1, 0] else q + !₂[-2, 0]

/-- On an interval the renumbering moves by the translation of that interval. -/
theorem renumber_spec {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ threeIntervals) :
    ∃ i : Fin 3, pieceIdx q = i ∧ pieceIdx (renumber q) = oldIndex i ∧
      renumber q = q + !₂[renumberShift i, 0] ∧ renumber q ∈ threeIntervals ∧
      renumberInv (renumber q) = q := by
  obtain ⟨h0, i, h, h'⟩ := mem_threeIntervals.1 hq
  have e : renumber q = q + !₂[renumberShift i, 0] := by
    rw [renumber, pieceIdx_eq (i := i) (by linarith) (by linarith)]
  have c0 : renumber q 0 = q 0 + renumberShift i := by rw [e]; simp
  have c1 : renumber q 1 = 0 := by rw [e]; simp [h0]
  refine ⟨i, pieceIdx_eq (by linarith) (by linarith), ?_, e,
    mem_threeIntervals.2 ⟨c1, oldIndex i, ?_, ?_⟩, ?_⟩
  · refine pieceIdx_eq ?_ ?_ <;> rw [c0] <;> fin_cases i <;>
      simp [renumberShift, oldIndex] at h h' ⊢ <;> linarith
  · rw [c0]; fin_cases i <;> simp [renumberShift, oldIndex] at h ⊢ <;> linarith
  · rw [c0]; fin_cases i <;> simp [renumberShift, oldIndex] at h' ⊢ <;> linarith
  · unfold renumberInv
    ext j
    fin_cases i <;> simp [renumberShift] at h h' c0 ⊢ <;> split_ifs <;>
      first | (exfalso; linarith) | (rw [e]; fin_cases j <;> simp [renumberShift])

/-- The renumbering is onto the three intervals. -/
theorem exists_renumber_eq {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ threeIntervals) :
    renumberInv q ∈ threeIntervals ∧ renumber (renumberInv q) = q := by
  obtain ⟨h0, i, h, h'⟩ := mem_threeIntervals.1 hq
  obtain ⟨n, hn⟩ : ∃ n : Fin 3, renumberInv q = q + !₂[-renumberShift n, 0] ∧
      ((n : ℕ) : ℝ) + 3 / 4 ≤ q 0 - renumberShift n ∧
      q 0 - renumberShift n ≤ ((n : ℕ) : ℝ) + 5 / 4 := by
    fin_cases i <;> simp at h h'
    · refine ⟨1, ?_, ?_, ?_⟩ <;> simp [renumberInv, renumberShift] <;>
        first | linarith | (intro; linarith)
    · refine ⟨2, ?_, ?_, ?_⟩ <;> simp [renumberInv, renumberShift] <;>
        first | linarith | (intro; linarith)
    · refine ⟨0, ?_, ?_, ?_⟩ <;> simp [renumberInv, renumberShift] <;>
        first | linarith | (intro; linarith)
  obtain ⟨hn, g, g'⟩ := hn
  have c0 : renumberInv q 0 = q 0 - renumberShift n := by rw [hn]; simp [sub_eq_add_neg]
  have hm : renumberInv q ∈ threeIntervals :=
    mem_threeIntervals.2 ⟨by rw [hn]; simp [h0], n, by linarith, by linarith⟩
  refine ⟨hm, ?_⟩
  rw [renumber, pieceIdx_eq (i := n) (by linarith) (by linarith), hn]
  ext j
  fin_cases j <;> simp

/-- The chart of the three intervals of the comultiplication. -/
def comulChart (p : threeIntervals) : Hex :=
  sidesChart false ⟨renumber p.1, (renumber_spec p.2).choose_spec.2.2.2.1⟩

/-- The chart is onto the black sides. -/
theorem range_comulChart : range comulChart = faces.face 0 := by
  rw [← range_sidesChart false]
  refine Subset.antisymm (range_subset_iff.2 fun p => mem_range_self _) ?_
  rintro _ ⟨⟨q, hq⟩, rfl⟩
  obtain ⟨hm, e⟩ := exists_renumber_eq hq
  exact ⟨⟨_, hm⟩, congrArg (sidesChart false) (Subtype.ext e)⟩

/-- The derivative within a set of a map to the hexagon does not change under a translation. -/
theorem mfderivWithin_comp_add_right' {F : EuclideanSpace ℝ (Fin 2) → Hex}
    {B : Set (EuclideanSpace ℝ (Fin 2))} {p : EuclideanSpace ℝ (Fin 2)}
    (a : EuclideanSpace ℝ (Fin 2))
    (h1 : MDifferentiableWithinAt (𝓡 2) (modelWithCornersEuclideanQuadrant 2) F B (p + a))
    (h2 : MDifferentiableWithinAt (𝓡 2) (modelWithCornersEuclideanQuadrant 2)
      (fun q => F (q + a)) {q | q + a ∈ B} p) (v : EuclideanSpace ℝ (Fin 2)) :
    mfderivWithin (𝓡 2) (modelWithCornersEuclideanQuadrant 2) (fun q => F (q + a))
      {q | q + a ∈ B} p v =
    (mfderivWithin (𝓡 2) (modelWithCornersEuclideanQuadrant 2) F B (p + a) v :
      EuclideanSpace ℝ (Fin 2)) := by
  have hset : a +ᵥ {q : EuclideanSpace ℝ (Fin 2) | q + a ∈ B} = B := by
    ext y
    rw [Set.mem_vadd_set]
    constructor
    · rintro ⟨q, hq, rfl⟩
      rw [vadd_eq_add, add_comm]
      exact hq
    · intro hy
      exact ⟨y - a, by simpa using hy, by simp⟩
  have key := fderivWithin_comp_add_right (𝕜 := ℝ)
    (f := extChartAt (modelWithCornersEuclideanQuadrant 2) (F (p + a)) ∘ F)
    (s := {q : EuclideanSpace ℝ (Fin 2) | q + a ∈ B}) (x := p) a
  rw [hset] at key
  have e1 := h1.mfderivWithin
  have e2 := h2.mfderivWithin
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, Function.comp_id, modelWithCornersSelf_coe, range_id, inter_univ,
    preimage_id, id_eq] at e1 e2
  rw [e1, e2]
  exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L v) key

/-- The chart is smooth, and with the reversed orientation it carries the reversed directions of
the multiplication to positive tangents. -/
theorem comulChart_clauses (τ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hτ : ∀ q ∈ threeIntervals, τ q = -direction (pieceIdx (renumber q))) (p : threeIntervals) :
    ContMDiffWithinAt (𝓡 2) (modelWithCornersEuclideanQuadrant 2) ∞
        (Function.extend Subtype.val comulChart fun _ => comulChart p) threeIntervals p ∧
      (cornerIndex (m := 2) (comulChart p) = 1 →
        ∀ b : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)),
          b 1 = mfderivWithin (𝓡 2) (modelWithCornersEuclideanQuadrant 2)
            (Function.extend Subtype.val comulChart fun _ => comulChart p)
            threeIntervals p (τ p) →
          EuclideanQuadrant.IsOutward
            (extChartAt (modelWithCornersEuclideanQuadrant 2) (comulChart p) (comulChart p))
            (b 0) →
          b.orientation = -ColouredUnitSquare.stdBasis.orientation) := by
  obtain ⟨p, hp⟩ := p
  obtain ⟨h0, i, h, h'⟩ := mem_threeIntervals.1 hp
  have hr : (renumber p) ∈ threeIntervals := (renumber_spec hp).choose_spec.2.2.2.1
  obtain ⟨hsm, hor⟩ :=
    sidesChart_clauses false (fun q => direction (pieceIdx q)) (fun _ _ => rfl) ⟨_, hr⟩
  set G := Function.extend Subtype.val (sidesChart false)
    fun _ => sidesChart false ⟨renumber p, hr⟩
  set F := Function.extend Subtype.val comulChart fun _ => comulChart ⟨p, hp⟩
  set a : EuclideanSpace ℝ (Fin 2) := !₂[renumberShift i, 0] with ha
  have hi : pieceIdx p = i := pieceIdx_eq (by linarith) (by linarith)
  have hra : renumber p = p + a := by rw [renumber, hi]
  set U : Set (EuclideanSpace ℝ (Fin 2)) :=
    {q | ((i : ℕ) : ℝ) + 1 / 2 < q 0 ∧ q 0 < ((i : ℕ) : ℝ) + 3 / 2}
  have hU : U ∈ 𝓝 p := ((isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).inter
    (isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const)).mem_nhds
      ⟨show _ < p 0 by linarith, show p 0 < _ by linarith⟩
  set V : Set (EuclideanSpace ℝ (Fin 2)) :=
    {q | ((oldIndex i : ℕ) : ℝ) + 1 / 2 < q 0 ∧ q 0 < ((oldIndex i : ℕ) : ℝ) + 3 / 2}
  have hV : V ∈ 𝓝 (p + a) := ((isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).inter
    (isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const)).mem_nhds
      (by constructor <;> fin_cases i <;>
        simp [ha, renumberShift, oldIndex] at h h' ⊢ <;> linarith)
  have hset : {q | q + a ∈ threeIntervals ∩ V} = threeIntervals ∩ U := by
    ext q
    constructor
    · rintro ⟨hq, g, g'⟩
      obtain ⟨c1, j, k, k'⟩ := mem_threeIntervals.1 hq
      refine ⟨mem_threeIntervals.2 ⟨by simpa [ha] using c1, i, ?_, ?_⟩, ?_, ?_⟩ <;>
        fin_cases i <;> fin_cases j <;>
        simp [ha, renumberShift, oldIndex] at g g' k k' ⊢ <;> linarith
    · rintro ⟨hq, g, g'⟩
      obtain ⟨c1, j, k, k'⟩ := mem_threeIntervals.1 hq
      refine ⟨mem_threeIntervals.2 ⟨by simp [ha, c1], oldIndex i, ?_, ?_⟩, ?_, ?_⟩ <;>
        fin_cases i <;> fin_cases j <;>
        simp [ha, renumberShift, oldIndex] at g g' k k' ⊢ <;> linarith
  have hFG : ∀ q ∈ threeIntervals ∩ U, F q = G (q + a) := fun q hq => by
    have e : renumber q = q + a := by
      rw [renumber, pieceIdx_eq (i := i) hq.2.1.le hq.2.2]
    show Function.extend Subtype.val comulChart _ q = _
    rw [Subtype.val_injective.extend_apply comulChart _ ⟨q, hq.1⟩, ← e]
    exact (Subtype.val_injective.extend_apply (sidesChart false) _
      ⟨renumber q, (renumber_spec hq.1).choose_spec.2.2.2.1⟩).symm
  have hpU : p ∈ threeIntervals ∩ U := ⟨hp, mem_of_mem_nhds hU⟩
  have hG : ContMDiffWithinAt (𝓡 2) (modelWithCornersEuclideanQuadrant 2) ∞ G
      (threeIntervals ∩ V) (p + a) := by
    rw [← hra]
    exact hsm.mono inter_subset_left
  have ht : ContMDiffWithinAt (𝓡 2) (modelWithCornersEuclideanQuadrant 2) ∞
      (fun q => G (q + a)) (threeIntervals ∩ U) p := by
    have hadd : ContMDiffWithinAt (𝓡 2) (𝓡 2) ∞ (fun q : EuclideanSpace ℝ (Fin 2) => q + a)
        (threeIntervals ∩ U) p :=
      (show ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 2) => q + a by fun_prop).contMDiff
        |>.contMDiffAt.contMDiffWithinAt
    exact hG.comp p hadd (fun q hq => (hset ▸ hq : q ∈ {q | q + a ∈ threeIntervals ∩ V}))
  have hF : ContMDiffWithinAt (𝓡 2) (modelWithCornersEuclideanQuadrant 2) ∞ F
      (threeIntervals ∩ U) p := ht.congr hFG (hFG p hpU)
  refine ⟨(contMDiffWithinAt_inter hU).1 hF, fun hc b hb hout => ?_⟩
  have hd : ∀ v : EuclideanSpace ℝ (Fin 2),
      (mfderivWithin (𝓡 2) (modelWithCornersEuclideanQuadrant 2) F threeIntervals p v :
        EuclideanSpace ℝ (Fin 2)) =
      (mfderivWithin (𝓡 2) (modelWithCornersEuclideanQuadrant 2) G threeIntervals (renumber p) v :
        EuclideanSpace ℝ (Fin 2)) := fun v => by
    rw [← mfderivWithin_inter hU, mfderivWithin_congr hFG (hFG p hpU), ← hset]
    refine (mfderivWithin_comp_add_right' a (hG.mdifferentiableWithinAt (by simp))
      (hset ▸ ht.mdifferentiableWithinAt (by simp)) v).trans ?_
    rw [hra, mfderivWithin_inter hV]
  set b' := b.unitsSMul (Function.update 1 1 (-1))
  have hb0 : b' 0 = b 0 := by simp [b', Module.Basis.unitsSMul_apply]
  have hb1 : b' 1 = -b 1 := by simp [b', Module.Basis.unitsSMul_apply, Units.smul_def]
  have key : ∀ (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (v : EuclideanSpace ℝ (Fin 2)), -L (-v) = L v := fun L v => by rw [map_neg, neg_neg]
  have h1 := hor hc b' (by
      rw [hb1, hb, hd, hτ p hp]
      exact key (mfderivWithin (𝓡 2) (modelWithCornersEuclideanQuadrant 2) G threeIntervals
        (renumber p)) _) (hb0 ▸ hout)
  rw [Module.Basis.orientation_neg_single] at h1
  exact (neg_neg b.orientation).symm.trans (congrArg Neg.neg h1)

/-- The source of the comultiplication. -/
abbrev comulSource : OpenClosedObject Unit :=
  OpenClosedObject.ofSeq ([1] : List (Fin 2)).get

/-- The target of the comultiplication. -/
abbrev comulTarget : OpenClosedObject Unit :=
  OpenClosedObject.ofSeq ([1, 1] : List (Fin 2)).get

/-- The black boundary of the comultiplication is the three intervals. -/
theorem comul_blackBoundary : comulSource.blackBoundary comulTarget = threeIntervals := by
  ext q
  simp [OpenClosedObject.blackBoundary, comulSource, comulTarget, OpenClosedObject.ofSeq,
    threeIntervals, stdOneManifold, Fin.exists_fin_succ]
  norm_num
  tauto

/-- The ends of the intervals go to the coloured boundary. -/
theorem comulChart_end (i : Fin 3) (t : Bool) {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ threeIntervals) (e : q = !₂[((i : ℕ) : ℝ) + cond t (5 / 4) (3 / 4), 0]) :
    comulChart ⟨q, hq⟩ ∈ faces.face 1 := by
  have hp : pieceIdx q = i := by
    refine pieceIdx_eq ?_ ?_ <;> rw [e] <;> cases t <;> simp <;> linarith
  have er : renumber q = !₂[((oldIndex i : ℕ) : ℝ) + cond t (5 / 4) (3 / 4), 0] := by
    rw [renumber, hp, e]
    ext j
    fin_cases i <;> fin_cases j <;> simp [renumberShift, oldIndex] <;> ring
  exact (end_colour false () () () (oldIndex i) t _ er).1

/-- The tangents of the comultiplication are the reversed directions of the multiplication. -/
theorem comul_blackTangent (q : EuclideanSpace ℝ (Fin 2)) (hq : q ∈ threeIntervals) :
    comulSource.blackTangent comulTarget q = -direction (pieceIdx (renumber q)) := by
  obtain ⟨i, hi, hr, -, -, -⟩ := renumber_spec hq
  obtain ⟨h0, k, h, h'⟩ := mem_threeIntervals.1 hq
  obtain rfl : k = i := (pieceIdx_eq (by linarith) (by linarith)).symm.trans hi
  rw [hr, OpenClosedObject.blackTangent]
  have hmem : q ∈ stdOneManifold 0 comulSource.seq ↔ k = 0 := by
    simp [comulSource, OpenClosedObject.ofSeq, stdOneManifold, h0]
    fin_cases k <;> simp at h h' ⊢ <;> first
      | (constructor <;> linarith) | (intros; linarith)
  have hs : stdTangent 0 comulSource.seq q = !₂[1, 0] :=
    if_neg fun ⟨j, hj, _⟩ => by fin_cases j; simp [comulSource, OpenClosedObject.ofSeq] at hj
  have ht : stdTangent comulSource.length comulTarget.seq q = !₂[1, 0] :=
    if_neg fun ⟨j, hj, _⟩ => by
      fin_cases j <;> simp [comulTarget, OpenClosedObject.ofSeq] at hj
  fin_cases k
  · rw [if_pos (hmem.2 rfl), hs]
    simp [direction, oldIndex]
  · rw [if_neg fun g => absurd (hmem.1 g) (by decide), ht]
    ext j; fin_cases j <;> simp [direction, oldIndex]
  · rw [if_neg fun g => absurd (hmem.1 g) (by decide), ht]
    ext j; fin_cases j <;> simp [direction, oldIndex]

/-- The left inverse of the chart is smooth on the black sides. -/
theorem contMDiffOn_renumberInv_sidesInv :
    ContMDiffOn (modelWithCornersEuclideanQuadrant 2) (𝓡 2) ∞ (renumberInv ∘ sidesInv false)
      (faces.face 0) := by
  intro x hx
  have hs := contMDiffOn_sidesInv false x hx
  rw [← range_sidesChart false] at hx
  obtain ⟨⟨q, hq⟩, rfl⟩ := hx
  have hne : sidesInv false (sidesChart false ⟨q, hq⟩) 0 ≠ 5 / 2 := by
    rw [sidesInv_sidesChart]
    obtain ⟨-, k, h, h'⟩ := mem_threeIntervals.1 hq
    intro e
    change q 0 = 5 / 2 at e
    fin_cases k <;> simp at h h' <;> linarith
  refine ContMDiffAt.comp_contMDiffWithinAt _ (ContDiffAt.contMDiffAt ?_) hs
  rcases lt_or_gt_of_ne hne with g | g
  · exact (contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq (by
      filter_upwards [(isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const).mem_nhds g]
        with y hy using if_pos hy)
  · exact (contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq (by
      filter_upwards [(isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).mem_nhds g]
        with y hy using if_neg (not_lt.2 (le_of_lt hy)))

/-- The reversed hexagon as a cobordism. -/
def comulCobordism : OpenClosedCobordism.{0} Unit :=
  { cobordism () () () with orientation := orientation.neg }

/-- The chart is a chart of the black boundary of the reversed hexagon. -/
theorem isBoundaryChart_comulChart :
    comulCobordism.IsBoundaryChart (comulSource.blackBoundary comulTarget)
      (comulSource.blackTangent comulTarget)
      (fun p => comulChart ⟨p.1, comul_blackBoundary ▸ p.2⟩) (comulCobordism.faces.face 0) := by
  have key : ∀ (B : Set (EuclideanSpace ℝ (Fin 2))) (hB : B = threeIntervals),
      comulCobordism.IsBoundaryChart B (comulSource.blackTangent comulTarget)
        (fun p => comulChart ⟨p.1, hB ▸ p.2⟩) (comulCobordism.faces.face 0) := by
    rintro B rfl
    refine ⟨subset_rfl, ?_, range_comulChart,
      ⟨renumberInv ∘ sidesInv false, contMDiffOn_renumberInv_sidesInv, fun p => ?_⟩,
      comulChart_clauses _ comul_blackTangent⟩
    · simpa using isClopen_univ
    · obtain ⟨i, -, -, -, -, e⟩ := renumber_spec p.2
      show renumberInv (sidesInv false (sidesChart false _)) = p.1
      rw [sidesInv_sidesChart]
      exact e
  exact key _ comul_blackBoundary

/-- With a single colour: the reversed hexagon between the objects that carry the source and the
targets of the comultiplication. -/
def comulDisc : OpenClosedObject.HomRep.{0} comulSource comulTarget where
  cob := comulCobordism
  chart p := comulChart ⟨p.1, comul_blackBoundary ▸ p.2⟩
  isBoundaryChart := isBoundaryChart_comulChart
  equips_source j hj := by
    have hj0 : (j : ℕ) = 0 := Nat.lt_one_iff.1 j.2
    have hq : ∀ t : unitInterval,
        !₂[((j : ℕ) : ℝ) + 5 / 4 - (t : ℝ) / 2, 0] ∈ threeIntervals := fun t =>
      mem_threeIntervals.2 ⟨rfl, 0, by simp [hj0]; linarith [t.2.2],
        by simp [hj0]; linarith [t.2.1]⟩
    exact ⟨(), (), if_pos hj, if_pos hj, fun t => comulChart ⟨_, hq t⟩,
      ⟨comulChart_end 0 false (hq 1) (by norm_num [hj0]),
        comulChart_end 0 true (hq 0) (by norm_num [hj0]), Subsingleton.elim _ _,
        Subsingleton.elim _ _⟩, fun t _ => rfl⟩
  equips_target j hj := by
    let k : Fin 3 := ⟨(j : ℕ) + 1, Nat.succ_lt_succ j.2⟩
    have hk : ((k : ℕ) : ℝ) = (j : ℕ) + 1 := by simp [k]
    have hl : (comulSource.length : ℝ) = 1 := by simp [comulSource, OpenClosedObject.ofSeq]
    have hq : ∀ t : unitInterval,
        !₂[(comulSource.length : ℝ) + (j : ℕ) + 3 / 4 + (t : ℝ) / 2, 0] ∈ threeIntervals :=
      fun t => mem_threeIntervals.2 ⟨rfl, k, by simp [hl, k]; linarith [t.2.1],
        by simp [hl, k]; linarith [t.2.2]⟩
    exact ⟨(), (), if_pos hj, if_pos hj, fun t => comulChart ⟨_, hq t⟩,
      ⟨comulChart_end k true (hq 1) (by norm_num [hl, hk]; ring_nf),
        comulChart_end k false (hq 0) (by norm_num [hl, hk]; ring_nf), Subsingleton.elim _ _,
        Subsingleton.elim _ _⟩, fun t _ => rfl⟩

end OpenClosedHexagon
