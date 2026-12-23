import Canon.Geometry.Manifold.Bordism.PlanarDiagram.Framed
import Canon.Geometry.Manifold.Bordism.PlanarDiagram.Framed.Widening.FurtherChecks
import Canon.Lemmas.Geometry.Manifold.PlanarDiagramExamples

/-!
# Tests for oriented planar diagrams

The tests of `GenericMap.OrientedPlanarDiagram`, a planar diagram with a sign on every sheet.

* The example is the fold: the planar diagram `FoldLine.diagram S` of the square whose graphic is
  the segment `x = 1/2`, with the sheets `S` over the left half of the square and, over the right
  half, the sheets `S` and a pair of sheets folded together along the segment. With any signs on
  the sheets `S` and opposite signs on the folded pair it is an oriented planar diagram
  (`exists_sign_eq_fold`), of the printed kind: a diagram in the square `I²` adapted to its
  boundary (`exists_isBoundaryAdapted_fold`). With equal signs on the folded pair, or with a
  sheet of `S` that changes its sign across the segment, it is not an oriented planar diagram
  (`not_exists_sign_eq_fold`, `not_exists_sign_eq_fold_of_ne`). These are all its orientations:
  the signs of the sheets on the left and of one folded sheet determine the rest
  (`exists_sign_eq_of_fold`).
* The fold has one chart. On two charts that name two sheets in opposite orders, the signs
  follow the gluing: the sheet `b` of the first chart and the sheet `!b` of the second one have
  the same sign (`exists_sign_eq_swap`, `not_exists_sign_eq_swap`).
* In every oriented planar diagram a sign is `+` or `-` (`sign_eq_one_or`), the gluing keeps the
  signs in both directions (`sign_glue_symm`), and at every wall of a chart of fold or cusp type
  exactly two sheets above the wall continue no sheet below it, with opposite signs
  (`exists_folded_pair_sign_neg`), so that the signed number of sheets is the same on the two
  sides of the wall (`finsum_sign_upper`).
-/

namespace GenericMap.OrientedPlanarDiagramSanity

open Set

variable {X : Set (Fin 2 → ℝ)}

/-- Every sheet of an oriented planar diagram carries one of the two signs `+` and `-`. -/
theorem sign_eq_one_or (O : OrientedPlanarDiagram X) (i : O.ι) (r : (O.sheetData.loc i).Region)
    (s : (O.sheetData.loc i).Sheets r) : O.sign i r s = 1 ∨ O.sign i r s = -1 :=
  Int.units_eq_one_or _

/-- The gluing bijections keep the signs in both directions: a sheet of the chart `j` over an
overlap has the sign of the sheet of the chart `i` glued to it. -/
theorem sign_glue_symm (O : OrientedPlanarDiagram X) (i j : O.ι)
    (c : ConnectedComponents ↥((O.cover i ∩ O.cover j) \ O.graphic.locus))
    (s : (O.sheetData.loc j).Sheets (O.sheetData.region j
      (componentsIncl (sdiff_subset_sdiff_left inter_subset_right) c))) :
    O.sign i _ ((O.sheetData.glue i j c).symm s) = O.sign j _ s := by
  rw [← O.sign_glue i j c ((O.sheetData.glue i j c).symm s), Equiv.apply_symm_apply]

/-- In an oriented planar diagram, at every wall `w` of a chart whose local model is not a
swallowtail, exactly two sheets `t ≠ t'` above the wall lie outside the range of the wall
inclusion, and they carry opposite signs. -/
theorem exists_folded_pair_sign_neg (O : OrientedPlanarDiagram X) (i : O.ι)
    (w : (O.sheetData.loc i).Wall) (hL : (O.sheetData.loc i).kind ≠ .swallowtail) :
    ∃ t t', t ≠ t' ∧ (range ((O.sheetData.loc i).incl w))ᶜ = {t, t'} ∧
      O.sign i ((O.sheetData.loc i).upper w) t' = -O.sign i ((O.sheetData.loc i).upper w) t := by
  obtain ⟨t, t', hne, he⟩ :=
    ncard_eq_two.1 (FramedFurtherChecks.ncard_compl_range_incl_of_kind _ hL w)
  have ht : t ∉ range ((O.sheetData.loc i).incl w) := by
    have h : t ∈ ({t, t'} : Set _) := Or.inl rfl
    rw [← he] at h
    exact h
  have ht' : t' ∉ range ((O.sheetData.loc i).incl w) := by
    have h : t' ∈ ({t, t'} : Set _) := Or.inr rfl
    rw [← he] at h
    exact h
  have hs := O.sign_fold i w t t' ht ht' hne
  refine ⟨t, t', hne, he, ?_⟩
  rcases Int.units_eq_one_or (O.sign i _ t) with h | h <;>
    rcases Int.units_eq_one_or (O.sign i _ t') with h' | h'
  · exact absurd (h.trans h'.symm) hs
  · rw [h, h']
  · rw [h, h', neg_neg]
  · exact absurd (h.trans h'.symm) hs

/-- The signed number of sheets is the same on the two sides of a wall: in an oriented planar
diagram, at every wall of a chart whose local model is not a swallowtail, with finitely many
sheets below the wall, the sum of the signs of the sheets above the wall is the sum of the signs
of the sheets below it. -/
theorem finsum_sign_upper (O : OrientedPlanarDiagram X) (i : O.ι)
    (w : (O.sheetData.loc i).Wall) (hL : (O.sheetData.loc i).kind ≠ .swallowtail)
    [Finite ((O.sheetData.loc i).Sheets ((O.sheetData.loc i).lower w))] :
    ∑ᶠ t, ((O.sign i ((O.sheetData.loc i).upper w) t : ℤˣ) : ℤ) =
      ∑ᶠ s, ((O.sign i ((O.sheetData.loc i).lower w) s : ℤˣ) : ℤ) := by
  obtain ⟨t, t', hne, hc, hs⟩ := exists_folded_pair_sign_neg O i w hL
  have hu : (univ : Set ((O.sheetData.loc i).Sheets ((O.sheetData.loc i).upper w))) =
      range ((O.sheetData.loc i).incl w) ∪ {t, t'} := by
    rw [← hc, union_compl_self]
  have hd : Disjoint (range ((O.sheetData.loc i).incl w)) {t, t'} := by
    rw [← hc]
    exact disjoint_compl_right
  rw [← finsum_mem_univ, hu, finsum_mem_union hd (finite_range _) (toFinite _),
    finsum_mem_range (FramedFurtherChecks.injective_incl_of_kind _ hL w), finsum_mem_pair hne, hs,
    Units.val_neg, add_neg_cancel, add_zero]
  exact finsum_congr fun s => congrArg Units.val (O.sign_incl i w s)

/-- The fold is an oriented planar diagram: on the planar diagram of the square with one fold
line, any signs `σ` on the sheets `S`, the same over the two halves of the square, and opposite
signs `τ`, `-τ` on the two folded sheets are the signs of an oriented planar diagram. -/
theorem exists_sign_eq_fold (S : Type) [Finite S] (σ : S → ℤˣ) (τ : ℤˣ) :
    ∃ O : OrientedPlanarDiagram (Icc (0 : Fin 2 → ℝ) 1),
      O.toPlanarDiagram = FoldLine.diagram S ∧ HEq O.sign (FoldLine.sign S σ σ τ (-τ)) :=
  ⟨{ toPlanarDiagram := FoldLine.diagram S
     sign := FoldLine.sign S σ σ τ (-τ)
     sign_glue := FoldLine.sign_glue σ σ τ (-τ)
     sign_incl := FoldLine.sign_incl σ τ (-τ)
     sign_fold := FoldLine.sign_fold σ σ τ (-τ) (units_ne_neg_self τ) }, rfl, HEq.rfl⟩

/-- The fold is a diagram of the printed kind, in the square `I²` and adapted to its boundary:
the fold line ends on the bottom and on the top edge of the square, is not tangent to them, and
misses the two vertical edges. -/
theorem exists_isBoundaryAdapted_fold (S : Type) [Finite S] (σ : S → ℤˣ) (τ : ℤˣ) :
    ∃ O : OrientedPlanarDiagram (Icc (0 : Fin 2 → ℝ) 1), O.toPlanarDiagram.IsBoundaryAdapted ∧
      O.toPlanarDiagram = FoldLine.diagram S ∧ HEq O.sign (FoldLine.sign S σ σ τ (-τ)) := by
  obtain ⟨O, h1, h2⟩ := exists_sign_eq_fold S σ τ
  exact ⟨O, h1 ▸ FoldLine.isBoundaryAdapted S, h1, h2⟩

/-- With the same sign `τ` on the two folded sheets, the fold is not an oriented planar
diagram. -/
theorem not_exists_sign_eq_fold (S : Type) [Finite S] (σ : S → ℤˣ) (τ : ℤˣ) :
    ¬ ∃ O : OrientedPlanarDiagram (Icc (0 : Fin 2 → ℝ) 1),
      O.toPlanarDiagram = FoldLine.diagram S ∧ HEq O.sign (FoldLine.sign S σ σ τ τ) := by
  rintro ⟨⟨P, sg, hg, hi, hf⟩, h1, h2⟩
  dsimp only at h1 h2
  subst h1
  obtain rfl := eq_of_heq h2
  exact hf () (FoldLine.wall S) _ _ (FoldLine.folded_notMem_range true)
    (FoldLine.folded_notMem_range false) FoldLine.folded_true_ne_false rfl

/-- With a sheet `s` whose sign over the right half of the square is not its sign over the left
half, the fold is not an oriented planar diagram. -/
theorem not_exists_sign_eq_fold_of_ne (S : Type) [Finite S] (σ σ' : S → ℤˣ) (τ τ' : ℤˣ) (s : S)
    (h : σ' s ≠ σ s) :
    ¬ ∃ O : OrientedPlanarDiagram (Icc (0 : Fin 2 → ℝ) 1),
      O.toPlanarDiagram = FoldLine.diagram S ∧ HEq O.sign (FoldLine.sign S σ σ' τ τ') := by
  rintro ⟨⟨P, sg, hg, hi, hf⟩, h1, h2⟩
  dsimp only at h1 h2
  subst h1
  obtain rfl := eq_of_heq h2
  exact h (hi () (FoldLine.wall S) (FoldLine.left S s))

/-- The orientations of the fold are the ones of `exists_sign_eq_fold`: the signs of an
oriented planar diagram on the planar diagram of the square with one fold line are given by
the signs `σ` of the sheets `S`, the same over the two halves of the square, and the sign `τ`
of one folded sheet, the other folded sheet having the sign `-τ`. -/
theorem exists_sign_eq_of_fold (S : Type) [Finite S]
    (O : OrientedPlanarDiagram (Icc (0 : Fin 2 → ℝ) 1))
    (h : O.toPlanarDiagram = FoldLine.diagram S) :
    ∃ (σ : S → ℤˣ) (τ : ℤˣ), HEq O.sign (FoldLine.sign S σ σ τ (-τ)) := by
  obtain ⟨P, sg, hg, hi, hf⟩ := O
  dsimp only at h
  subst h
  refine ⟨fun s => sg () _ (FoldLine.left S s), sg () _ (FoldLine.folded S true), heq_of_eq ?_⟩
  funext i r x
  obtain rfl : i = () := rfl
  have hfold : ∀ b, sg () _ (FoldLine.folded S b) =
      cond b (sg () _ (FoldLine.folded S true)) (-sg () _ (FoldLine.folded S true)) := by
    intro b
    cases b
    · have hne := hf () (FoldLine.wall S) _ _ (FoldLine.folded_notMem_range true)
        (FoldLine.folded_notMem_range false) FoldLine.folded_true_ne_false
      show sg () _ (FoldLine.folded S false) = -sg () _ (FoldLine.folded S true)
      rcases Int.units_eq_one_or (sg () _ (FoldLine.folded S true)) with h1 | h1 <;>
        rcases Int.units_eq_one_or (sg () _ (FoldLine.folded S false)) with h2 | h2
      · exact absurd (h1.trans h2.symm) hne
      · rw [h1, h2]
      · rw [h1, h2, neg_neg]
      · exact absurd (h1.trans h2.symm) hne
    · rfl
  refine FoldLine.sheets_induction (motive := fun r x => sg () r x = FoldLine.sign S
    (fun s => sg () _ (FoldLine.left S s)) (fun s => sg () _ (FoldLine.left S s))
    (sg () _ (FoldLine.folded S true)) (-sg () _ (FoldLine.folded S true)) () r x)
    (fun s => rfl) (fun s => ?_) hfold r x
  exact hi () (FoldLine.wall S) (FoldLine.left S s)

/-- Two charts that name two sheets in opposite orders: on the planar diagram of the square
with the empty graphic, two sheets and the square taken twice as a chart, the gluing of the two
charts exchanging the sheets, the sign `ρ b` on the sheet `b` of the first chart and on the
sheet `!b` of the second chart are the signs of an oriented planar diagram. -/
theorem exists_sign_eq_swap (ρ : Bool → ℤˣ) :
    ∃ O : OrientedPlanarDiagram (Icc (0 : Fin 2 → ℝ) 1),
      O.toPlanarDiagram = SwapCharts.diagram ∧
        HEq O.sign (SwapCharts.sign fun i b => ρ (xor i b)) :=
  ⟨{ toPlanarDiagram := SwapCharts.diagram
     sign := SwapCharts.sign fun i b => ρ (xor i b)
     sign_glue := SwapCharts.sign_glue _ fun b => by cases b <;> rfl
     sign_incl := SwapCharts.sign_incl _
     sign_fold := SwapCharts.sign_fold _ }, rfl, HEq.rfl⟩

/-- On the two charts with exchanged sheets, signs `ρ i b` on the sheet `b` of the chart `i`
that differ on a sheet `b` of the first chart and the sheet `!b` of the second chart, which the
gluing identifies, are not the signs of an oriented planar diagram. -/
theorem not_exists_sign_eq_swap (ρ : Bool → Bool → ℤˣ) (b : Bool) (h : ρ true (!b) ≠ ρ false b) :
    ¬ ∃ O : OrientedPlanarDiagram (Icc (0 : Fin 2 → ℝ) 1),
      O.toPlanarDiagram = SwapCharts.diagram ∧ HEq O.sign (SwapCharts.sign ρ) := by
  rintro ⟨⟨P, sg, hg, hi, hf⟩, h1, h2⟩
  dsimp only at h1 h2
  subst h1
  obtain rfl := eq_of_heq h2
  exact h (hg false true (SwapCharts.overlap false true) (SwapCharts.sheet false true b))

end GenericMap.OrientedPlanarDiagramSanity
