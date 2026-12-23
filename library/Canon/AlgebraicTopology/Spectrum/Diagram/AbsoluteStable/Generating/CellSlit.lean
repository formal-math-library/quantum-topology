import Canon.AlgebraicTopology.Spectrum.Diagram.AbsoluteStable.Generating.CellRecentre

open Set Metric Topology

noncomputable section

universe u

namespace CWReplace

variable {X : Type u} [TopologicalSpace X] {C : Set X} [CWComplex C]

/-- The cells of the replacement of the cell `i` by the new cells `E`: every old cell but `i`, and
the new cells.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def replaceCell {n : ℕ} (i : RelCWComplex.cell C n) (E : ℕ → Type u) (m : ℕ) : Type u :=
  {j : RelCWComplex.cell C m // (⟨m, j⟩ : Σ k, RelCWComplex.cell C k) ≠ ⟨n, i⟩} ⊕ E m

/-- The characteristic maps of the replacement: the old ones, and `φ` on the new cells.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def replaceMap {n : ℕ} (i : RelCWComplex.cell C n) {E : ℕ → Type u}
    (φ : ∀ m, E m → PartialEquiv (Fin m → ℝ) X) (m : ℕ) :
    replaceCell i E m → PartialEquiv (Fin m → ℝ) X
  | .inl j => RelCWComplex.map m j.1
  | .inr e => φ m e

/-- New cells that may replace the cell `i` of dimension `n` of a CW complex: finitely many in
each dimension and none above `n`; characteristic maps as in a CW complex; open cells pairwise
disjoint and inside the open cell `i`; closed cells inside the closed cell `i` and covering it;
the boundary of each new cell inside the closed cells of lower dimension of the replacement.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
structure Replacement {n : ℕ} (i : RelCWComplex.cell C n) where
  /-- The new cells, by dimension. -/
  E : ℕ → Type u
  /-- The characteristic maps of the new cells. -/
  φ : ∀ m, E m → PartialEquiv (Fin m → ℝ) X
  finite_E : ∀ m, Finite (E m)
  isEmpty_E : ∀ m, n < m → IsEmpty (E m)
  source_eq : ∀ m e, (φ m e).source = ball 0 1
  continuousOn : ∀ m e, ContinuousOn (φ m e) (closedBall 0 1)
  continuousOn_symm : ∀ m e, ContinuousOn (φ m e).symm (φ m e).target
  pairwiseDisjoint :
    (univ : Set (Σ m, E m)).PairwiseDisjoint (fun me => φ me.1 me.2 '' ball 0 1)
  image_ball_subset : ∀ m e, φ m e '' ball 0 1 ⊆ RelCWComplex.openCell n i
  image_closedBall_subset : ∀ m e, φ m e '' closedBall 0 1 ⊆ RelCWComplex.closedCell n i
  closedCell_subset : RelCWComplex.closedCell n i ⊆ ⋃ (m : ℕ) (e : E m), φ m e '' closedBall 0 1
  mapsTo : ∀ m e, MapsTo (φ m e) (sphere 0 1)
    (⋃ (k < m) (c : replaceCell i E k), replaceMap i φ k c '' closedBall 0 1)

variable {n : ℕ} {i : RelCWComplex.cell C n} (R : Replacement i)

/-- A point of an old closed cell of dimension `m` lies in a closed cell of the replacement of
dimension at most `m`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem exists_mem_replace {m : ℕ} (j : RelCWComplex.cell C m) {x : X}
    (hx : x ∈ RelCWComplex.closedCell m j) :
    ∃ k ≤ m, ∃ c : replaceCell i R.E k, x ∈ replaceMap i R.φ k c '' closedBall 0 1 := by
  by_cases h : (⟨m, j⟩ : Σ k, RelCWComplex.cell C k) = ⟨n, i⟩
  · cases h
    have hx' := R.closedCell_subset hx
    simp only [mem_iUnion] at hx'
    obtain ⟨k, e, hk⟩ := hx'
    have hkn : k ≤ n := by
      by_contra hlt
      exact (R.isEmpty_E k (not_le.1 hlt)).false e
    exact ⟨k, hkn, .inr e, hk⟩
  · exact ⟨m, le_rfl, .inl ⟨j, h⟩, hx⟩

/-- The characteristic maps of the replacement have the open unit ball as source.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem replaceMap_source (m : ℕ) (c : replaceCell i R.E m) :
    (replaceMap i R.φ m c).source = ball 0 1 := by
  rcases c with ⟨j, -⟩ | e
  · exact RelCWComplex.source_eq m j
  · exact R.source_eq m e

/-- The characteristic maps of the replacement are continuous on the closed unit ball.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem replaceMap_continuousOn (m : ℕ) (c : replaceCell i R.E m) :
    ContinuousOn (replaceMap i R.φ m c) (closedBall 0 1) := by
  rcases c with ⟨j, -⟩ | e
  · exact RelCWComplex.continuousOn m j
  · exact R.continuousOn m e

/-- The inverses of the characteristic maps of the replacement are continuous on their targets.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem replaceMap_continuousOn_symm (m : ℕ) (c : replaceCell i R.E m) :
    ContinuousOn (replaceMap i R.φ m c).symm (replaceMap i R.φ m c).target := by
  rcases c with ⟨j, -⟩ | e
  · exact RelCWComplex.continuousOn_symm m j
  · exact R.continuousOn_symm m e

/-- The open cells of the replacement are pairwise disjoint: old cells by the old structure, an
old cell and a new one since the new one lies in the open cell `i`, new cells by hypothesis.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem replaceMap_pairwiseDisjoint :
    (univ : Set (Σ m, replaceCell i R.E m)).PairwiseDisjoint
      (fun mc => replaceMap i R.φ mc.1 mc.2 '' ball 0 1) := by
  rintro ⟨m, c⟩ - ⟨m', c'⟩ - hne
  rcases c with ⟨j, hj⟩ | e <;> rcases c' with ⟨j', hj'⟩ | e'
  · have h : (⟨m, j⟩ : Σ k, RelCWComplex.cell C k) ≠ ⟨m', j'⟩ := by
      rintro h
      cases h
      exact hne rfl
    exact RelCWComplex.disjoint_openCell_of_ne h
  · exact (RelCWComplex.disjoint_openCell_of_ne hj).mono_right (R.image_ball_subset m' e')
  · exact (RelCWComplex.disjoint_openCell_of_ne hj').symm.mono_left (R.image_ball_subset m e)
  · refine R.pairwiseDisjoint (mem_univ ⟨m, e⟩) (mem_univ ⟨m', e'⟩) fun h => hne ?_
    cases h
    rfl

/-- The boundary of a cell of the replacement lies in its closed cells of lower dimension.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem replaceMap_mapsTo (m : ℕ) (c : replaceCell i R.E m) :
    MapsTo (replaceMap i R.φ m c) (sphere 0 1)
      (⋃ (k < m) (c' : replaceCell i R.E k), replaceMap i R.φ k c' '' closedBall 0 1) := by
  rcases c with ⟨j, -⟩ | e
  · intro x hx
    obtain ⟨I, hI⟩ := CWComplex.mapsTo (C := C) m j
    have := hI hx
    simp only [mem_iUnion] at this
    obtain ⟨k, hk, j', -, hj'⟩ := this
    obtain ⟨l, hl, c', hc'⟩ := exists_mem_replace R j' hj'
    exact mem_iUnion₂.2 ⟨l, lt_of_le_of_lt hl hk, mem_iUnion.2 ⟨c', hc'⟩⟩
  · exact R.mapsTo m e

/-- The closed cells of the replacement cover `C` and lie in it.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem replaceMap_union :
    ⋃ (m : ℕ) (c : replaceCell i R.E m), replaceMap i R.φ m c '' closedBall 0 1 = C := by
  apply Subset.antisymm
  · refine iUnion₂_subset fun m c => ?_
    rcases c with ⟨j, -⟩ | e
    · exact RelCWComplex.closedCell_subset_complex m j
    · exact (R.image_closedBall_subset m e).trans (RelCWComplex.closedCell_subset_complex n i)
  · intro x hx
    rw [← CWComplex.union' (C := C)] at hx
    obtain ⟨m, hm⟩ := mem_iUnion.1 hx
    obtain ⟨j, hj⟩ := mem_iUnion.1 hm
    obtain ⟨k, -, c, hc⟩ := exists_mem_replace R j hj
    exact mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨c, hc⟩⟩

/-- The replacement of a cell of a finite complex has finitely many cells in each dimension.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13: ⸢finite CW complexes⸣).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem finite_replaceCell [RelCWComplex.Finite C] (m : ℕ) : Finite (replaceCell i R.E m) := by
  have : Finite (RelCWComplex.cell C m) := RelCWComplex.FiniteType.finite_cell m
  have := R.finite_E m
  unfold replaceCell
  infer_instance

/-- The replacement of a cell of a finite complex has no cells in high dimension.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13: ⸢finite CW complexes⸣).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem replaceCell_eventually_isEmpty [RelCWComplex.Finite C] :
    ∀ᶠ m in Filter.atTop, IsEmpty (replaceCell i R.E m) := by
  filter_upwards [RelCWComplex.FiniteDimensional.eventually_isEmpty_cell (C := C) (D := ∅),
    Filter.eventually_gt_atTop n] with m hm hn
  have := R.isEmpty_E m hn
  unfold replaceCell
  infer_instance

variable [RelCWComplex.Finite C]

/-- The replacement of the cell `i` of a finite CW complex by the new cells of `R`: the same set
`C`, with every old cell but `i` and the new cells.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
@[instance_reducible]
def replaceCW : CWComplex C :=
  CWComplex.mkFinite C (replaceCell i R.E) (replaceMap i R.φ) (replaceCell_eventually_isEmpty R)
    (finite_replaceCell R) (replaceMap_source R) (replaceMap_continuousOn R)
    (replaceMap_continuousOn_symm R) (replaceMap_pairwiseDisjoint R) (replaceMap_mapsTo R)
    (replaceMap_union R)

/-- The replacement is a finite CW structure.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13: ⸢finite CW complexes⸣).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem finite_replaceCW :
    letI := replaceCW R
    RelCWComplex.Finite C :=
  CWComplex.finite_mkFinite C (replaceCell i R.E) (replaceMap i R.φ)
    (replaceCell_eventually_isEmpty R) (finite_replaceCell R) (replaceMap_source R)
    (replaceMap_continuousOn R) (replaceMap_continuousOn_symm R) (replaceMap_pairwiseDisjoint R)
    (replaceMap_mapsTo R) (replaceMap_union R)

/-- In the replacement, an old cell other than `i` keeps its characteristic map.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem replaceCW_map_inl {m : ℕ} (j : RelCWComplex.cell C m)
    (hj : (⟨m, j⟩ : Σ k, RelCWComplex.cell C k) ≠ ⟨n, i⟩) :
    @RelCWComplex.map X _ C ∅ (@CWComplex.instRelCWComplex X _ C (replaceCW R)) m
      (Sum.inl ⟨j, hj⟩) = RelCWComplex.map m j := rfl

/-- In the replacement, a new cell has the characteristic map that `R` gives it.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem replaceCW_map_inr {m : ℕ} (e : R.E m) :
    @RelCWComplex.map X _ C ∅ (@CWComplex.instRelCWComplex X _ C (replaceCW R)) m
      (Sum.inr e) = R.φ m e := rfl

end CWReplace

namespace CWReplace

variable {X : Type u} [TopologicalSpace X] {C : Set X}

/-- The CW structure `T` on `C` keeps every cell of the CW structure `S` of dimension above `k`:
each such cell of `S` is a cell of `T` with the same characteristic map. This is the invariant of
the induction that makes a point a `0`-cell: subdividing a lower cell must keep the upper ones.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def KeepsAbove (S T : CWComplex C) (k : ℕ) : Prop :=
  ∀ m, k < m → ∀ j : @RelCWComplex.cell X _ C ∅ (@CWComplex.instRelCWComplex X _ C S) m,
    ∃ j' : @RelCWComplex.cell X _ C ∅ (@CWComplex.instRelCWComplex X _ C T) m,
      @RelCWComplex.map X _ C ∅ (@CWComplex.instRelCWComplex X _ C T) m j' =
        @RelCWComplex.map X _ C ∅ (@CWComplex.instRelCWComplex X _ C S) m j

/-- Every CW structure keeps its own cells.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem keepsAbove_refl (S : CWComplex C) (k : ℕ) : KeepsAbove S S k :=
  fun _ _ j => ⟨j, rfl⟩

/-- Keeping the cells above `k` composes.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem KeepsAbove.trans {S T U : CWComplex C} {k : ℕ} (hST : KeepsAbove S T k)
    (hTU : KeepsAbove T U k) : KeepsAbove S U k := by
  intro m hm j
  obtain ⟨j', hj'⟩ := hST m hm j
  obtain ⟨j'', hj''⟩ := hTU m hm j'
  exact ⟨j'', hj''.trans hj'⟩

/-- Keeping the cells above `k` implies keeping those above any `l ≥ k`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem KeepsAbove.mono {S T : CWComplex C} {k l : ℕ} (h : KeepsAbove S T k) (hkl : k ≤ l) :
    KeepsAbove S T l :=
  fun m hm j => h m (lt_of_le_of_lt hkl hm) j

variable [CWComplex C] [RelCWComplex.Finite C]

/-- The replacement of a cell of dimension `n` keeps every cell of dimension above `n`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem keepsAbove_replaceCW {n : ℕ} {i : RelCWComplex.cell C n} (R : Replacement i) :
    KeepsAbove inferInstance (replaceCW R) n := by
  intro m hm j
  have hj : (⟨m, j⟩ : Σ k, RelCWComplex.cell C k) ≠ ⟨n, i⟩ :=
    fun h => (Nat.ne_of_gt hm) (congrArg Sigma.fst h)
  exact ⟨Sum.inl ⟨j, hj⟩, rfl⟩

end CWReplace

namespace CWReplace

variable {X : Type u} [TopologicalSpace X] {C : Set X} [CWComplex C]

/-- A point of the boundary sphere of an `n`-cell goes to an open cell of lower dimension. This
starts the induction: the end `Φ(s)` of the new `1`-cell lies in a lower cell, to be made a
`0`-cell first.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem exists_lt_mem_openCell_of_mem_sphere {n : ℕ} (i : RelCWComplex.cell C n)
    {x : Fin n → ℝ} (hx : x ∈ sphere 0 1) :
    ∃ k < n, ∃ j : RelCWComplex.cell C k,
      RelCWComplex.map n i x ∈ RelCWComplex.openCell k j := by
  obtain ⟨I, hI⟩ := CWComplex.cellFrontier_subset_finite_openCell (C := C) n i
  have := hI (mem_image_of_mem _ hx)
  simp only [mem_iUnion] at this
  obtain ⟨k, hk, j, -, hj⟩ := this
  exact ⟨k, hk, j, hj⟩

variable (h : ∀ n, RelCWComplex.cell C n → (Fin n → ℝ) ≃ₜ (Fin n → ℝ))
  (hfix : ∀ n i x, 1 ≤ ‖x‖ → h n i x = x) (hball : ∀ n i x, ‖x‖ < 1 → ‖h n i x‖ < 1)

/-- A re-parametrised characteristic map whose homeomorphism is the identity is the old map.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem reparamMap_eq_of_apply_eq (m : ℕ) (j : RelCWComplex.cell C m)
    (hid : ∀ x, h m j x = x) : CWRecentre.reparamMap h m j = RelCWComplex.map m j := by
  have hsymm : ∀ y, (h m j).symm y = y := fun y =>
    (h m j).injective (((h m j).apply_symm_apply y).trans (hid y).symm)
  refine PartialEquiv.ext (fun x => ?_) (fun y => ?_) ?_
  · rw [CWRecentre.reparamMap_apply, hid]
  · exact hsymm _
  · rw [CWRecentre.reparamMap, PartialEquiv.trans_source, Equiv.toPartialEquiv_source,
      univ_inter]
    ext x
    show (h m j) x ∈ (RelCWComplex.map m j).source ↔ x ∈ (RelCWComplex.map m j).source
    rw [hid]

/-- Re-centring the cell `i` of dimension `n` keeps every other cell, so every cell of dimension
above `n`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem keepsAbove_recentreAt {n : ℕ} (i : RelCWComplex.cell C n) {q : Fin n → ℝ}
    (hq : ‖q‖ < 1) : KeepsAbove inferInstance (CWRecentre.recentreAt i hq) n := by
  classical
  intro m hm j
  have hj : (⟨m, j⟩ : Σ k, RelCWComplex.cell C k) ≠ ⟨n, i⟩ :=
    fun h => (Nat.ne_of_gt hm) (congrArg Sigma.fst h)
  refine ⟨j, reparamMap_eq_of_apply_eq _ m j fun x => ?_⟩
  show CWRecentre.recentreFun (CWRecentre.centreAt i q ⟨m, j⟩) x = x
  unfold CWRecentre.centreAt
  rw [Function.update_of_ne hj]
  simp [CWRecentre.recentreFun]

end CWReplace

namespace CWSplit

variable {X : Type u} [TopologicalSpace X] {C : Set X} [CWComplex C]

/-- The split of a `1`-cell at its centre, as a replacement: a `0`-cell at the centre and the two
halves.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def replacement (i : RelCWComplex.cell C 1) : CWReplace.Replacement i where
  E := Extra.{u}
  φ := pieceMap i
  finite_E m := match m with
    | 0 => inferInstanceAs (Finite PUnit)
    | 1 => inferInstanceAs (Finite (ULift Bool))
    | _ + 2 => inferInstanceAs (Finite PEmpty)
  isEmpty_E m hm := match m, hm with
    | _ + 2, _ => inferInstanceAs (IsEmpty PEmpty)
  source_eq := pieceMap_source i
  continuousOn := pieceMap_continuousOn i
  continuousOn_symm := pieceMap_continuousOn_symm i
  pairwiseDisjoint := by
    rintro ⟨m, e⟩ - ⟨m', e'⟩ - hne
    exact pieceMap_disjoint i m e m' e' hne
  image_ball_subset := pieceMap_image_ball_subset i
  image_closedBall_subset := pieceMap_image_closedBall_subset i
  closedCell_subset := by
    rintro _ ⟨y, hy, rfl⟩
    rw [mem_closedBall_zero_iff, norm_fin_one, abs_le] at hy
    rcases le_or_gt (y 0) 0 with h0 | h0
    · refine mem_iUnion₂.2 ⟨1, ⟨false⟩, fun _ => 2 * y 0 + 1, ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_fin_one, abs_le]
        constructor <;> linarith
      · show RelCWComplex.map 1 i (half (if false then 1 else -1) _) = _
        congr 1
        exact fin_one_ext (by rw [half_apply]; simp only [Bool.false_eq_true, if_false]; ring)
    · refine mem_iUnion₂.2 ⟨1, ⟨true⟩, fun _ => 2 * y 0 - 1, ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_fin_one, abs_le]
        constructor <;> linarith
      · show RelCWComplex.map 1 i (half (if true then 1 else -1) _) = _
        congr 1
        exact fin_one_ext (by rw [half_apply]; simp only [if_true]; ring)
  mapsTo m e := by
    have key : ∀ k (c : splitCell i k),
        splitMap i k c = CWReplace.replaceMap i (pieceMap i) k c := by
      intro k c
      rcases c with j | e <;> rfl
    have := splitMap_mapsTo i m (.inr e)
    simp only [key] at this
    exact this

variable [RelCWComplex.Finite C]

/-- The replacement built from the split has, as its new `0`-cell, the centre of `i`: the split
of `splitCW` and the general replacement agree there.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem replaceCW_replacement_centre (i : RelCWComplex.cell C 1) :
    @RelCWComplex.map X _ C ∅
      (@CWComplex.instRelCWComplex X _ C (CWReplace.replaceCW (replacement i))) 0
        (Sum.inr PUnit.unit) 0 = RelCWComplex.map 1 i 0 := rfl

end CWSplit

namespace PointedTop

/-- A based finite CW complex whose basepoint is a new `0`-cell of a replacement of one of its
cells lies in `W₀`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem isFiniteCWBased_of_replacement {A : PointedTop.{u}} [T2Space A]
    [CWComplex (univ : Set A)] [RelCWComplex.Finite (univ : Set A)] {n : ℕ}
    {i : RelCWComplex.cell (univ : Set A) n} (R : CWReplace.Replacement i) (e : R.E 0)
    (he : R.φ 0 e 0 = A.base) : IsFiniteCWBased A :=
  ⟨inferInstance, CWReplace.replaceCW R, CWReplace.finite_replaceCW R, Sum.inr e, he⟩

end PointedTop

namespace CWSlit

section CellMap

variable {X : Type u} {k : ℕ}

/-- A map that is injective on the open unit ball, as a partial equivalence with the open unit
ball as source and its image as target.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def cellMap (F : (Fin k → ℝ) → X) (hinj : InjOn F (ball 0 1)) : PartialEquiv (Fin k → ℝ) X :=
  hinj.toPartialEquiv F (ball 0 1)

/-- The partial equivalence `cellMap` is the map.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem cellMap_apply (F : (Fin k → ℝ) → X) (hinj : InjOn F (ball 0 1)) (x : Fin k → ℝ) :
    cellMap F hinj x = F x := rfl

/-- The source of `cellMap` is the open unit ball.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem cellMap_source (F : (Fin k → ℝ) → X) (hinj : InjOn F (ball 0 1)) :
    (cellMap F hinj).source = ball 0 1 := rfl

/-- For a map continuous on the closed ball, injective on the open ball, into a Hausdorff space,
that sends no point of the sphere into the image of the open ball, the inverse of `cellMap` is
continuous on its target (the closed ball is compact).

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem cellMap_continuousOn_symm [TopologicalSpace X] [T2Space X] (F : (Fin k → ℝ) → X)
    (hinj : InjOn F (ball 0 1)) (hF : ContinuousOn F (closedBall 0 1))
    (hpre : ∀ x ∈ closedBall (0 : Fin k → ℝ) 1, F x ∈ F '' ball 0 1 → x ∈ ball 0 1) :
    ContinuousOn (cellMap F hinj).symm (cellMap F hinj).target := by
  rw [continuousOn_iff_isClosed]
  intro t ht
  refine ⟨F '' (t ∩ closedBall 0 1),
    (((isCompact_closedBall 0 1).inter_left ht).image_of_continuousOn
      (hF.mono inter_subset_right)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨hyt, ⟨x, hx, rfl⟩⟩
    have hxx : (cellMap F hinj).symm (F x) = x := (cellMap F hinj).left_inv hx
    refine ⟨⟨x, ⟨?_, ball_subset_closedBall hx⟩, rfl⟩, ⟨x, hx, rfl⟩⟩
    have := hyt
    rw [mem_preimage, hxx] at this
    exact this
  · rintro ⟨⟨x, ⟨hxt, hxc⟩, rfl⟩, hy⟩
    have hx := hpre x hxc hy
    have hxx : (cellMap F hinj).symm (F x) = x := (cellMap F hinj).left_inv hx
    refine ⟨?_, hy⟩
    rw [mem_preimage, hxx]
    exact hxt

end CellMap

section Geometry

variable {k : ℕ}

/-- The sup norm of `Fin.cons a z` is `max |a| ‖z‖`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem norm_cons (a : ℝ) (z : Fin k → ℝ) :
    ‖(Fin.cons a z : Fin (k + 1) → ℝ)‖ = max |a| ‖z‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (le_max_of_le_left (abs_nonneg a))).2
    fun j => ?_) (max_le ?_ ?_)
  · induction j using Fin.cases with
    | zero => rw [Fin.cons_zero, Real.norm_eq_abs]; exact le_max_left _ _
    | succ j => rw [Fin.cons_succ]; exact (norm_le_pi_norm z j).trans (le_max_right _ _)
  · have := norm_le_pi_norm (Fin.cons a z : Fin (k + 1) → ℝ) 0
    rwa [Fin.cons_zero, Real.norm_eq_abs] at this
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
    have := norm_le_pi_norm (Fin.cons a z : Fin (k + 1) → ℝ) j.succ
    rwa [Fin.cons_succ] at this

/-- The sup norm of `x` is the larger of `|x 0|` and the norm of its tail.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem norm_eq_max_tail (x : Fin (k + 1) → ℝ) : ‖x‖ = max |x 0| ‖Fin.tail x‖ := by
  conv_lhs => rw [← Fin.cons_self_tail x]
  exact norm_cons _ _

/-- The vector `(2‖z‖ - 1, (1 - ‖z‖) • z)`: as `‖z‖` runs from `0` to `1` along a ray, its
direction runs along a meridian from `-e₀` to `e₀`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def meridian (z : Fin k → ℝ) : Fin (k + 1) → ℝ :=
  Fin.cons (2 * ‖z‖ - 1) ((1 - ‖z‖) • z)

/-- The meridian vector is never `0`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem meridian_ne_zero (z : Fin k → ℝ) : meridian z ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  have ht : (1 - ‖z‖) • z = 0 := funext fun j => congrFun h j.succ
  simp only [meridian, Fin.cons_zero, Pi.zero_apply] at h0
  have hz : ‖z‖ = 1 / 2 := by linarith
  rw [hz] at ht
  have : z = 0 := by
    rcases smul_eq_zero.1 ht with h1 | h1
    · norm_num at h1
    · exact h1
  rw [this, norm_zero] at hz
  norm_num at hz

/-- The meridian vector depends continuously on `z`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem continuous_meridian : Continuous (meridian (k := k)) :=
  Continuous.finCons ((continuous_const.mul continuous_norm).sub continuous_const)
    ((continuous_const.sub continuous_norm).smul continuous_id)

/-- The point of the unit sphere on the ray of the meridian vector.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def sphereOf (z : Fin k → ℝ) : Fin (k + 1) → ℝ := ‖meridian z‖⁻¹ • meridian z

/-- `sphereOf z` lies on the unit sphere.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem norm_sphereOf (z : Fin k → ℝ) : ‖sphereOf z‖ = 1 := by
  have h := norm_ne_zero_iff.2 (meridian_ne_zero z)
  rw [sphereOf, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h]

/-- `sphereOf` is continuous.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem continuous_sphereOf : Continuous (sphereOf (k := k)) :=
  (continuous_meridian.norm.inv₀ fun z => norm_ne_zero_iff.2 (meridian_ne_zero z)).smul
    continuous_meridian

/-- The slit map in cone coordinates: `x ↦ ((x 0 + 1) / 2) • sphereOf (tail x)`. The first
coordinate is the radius, the tail the direction; the face `x 0 = -1` goes to `0`, the face
`x 0 = 1` to the sphere, and a tail of norm `1` to the segment from `0` to `e₀`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def slit (x : Fin (k + 1) → ℝ) : Fin (k + 1) → ℝ := ((x 0 + 1) / 2) • sphereOf (Fin.tail x)

/-- The slit map is continuous.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem continuous_slit : Continuous (slit (k := k)) :=
  (((continuous_apply 0).add continuous_const).div_const 2).smul
    (continuous_sphereOf.comp (continuous_pi fun _ => continuous_apply _))

/-- The norm of `slit x` is `|x 0 + 1| / 2`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem norm_slit (x : Fin (k + 1) → ℝ) : ‖slit x‖ = |x 0 + 1| / 2 := by
  rw [slit, norm_smul, norm_sphereOf, mul_one, Real.norm_eq_abs, abs_div, abs_two]

/-- The first coordinate is bounded by the sup norm.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem abs_zero_le_norm (x : Fin (k + 1) → ℝ) : |x 0| ≤ ‖x‖ := by
  rw [← Real.norm_eq_abs]
  exact norm_le_pi_norm x 0

/-- The slit map sends the closed unit ball into itself.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem slit_mem_closedBall {x : Fin (k + 1) → ℝ} (hx : x ∈ closedBall 0 1) :
    slit x ∈ closedBall 0 1 := by
  rw [mem_closedBall_zero_iff] at hx ⊢
  have h := (abs_zero_le_norm x).trans hx
  rw [abs_le] at h
  rw [norm_slit, abs_of_nonneg (by linarith)]
  linarith

/-- The slit map sends the open unit ball into itself.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem slit_mem_ball {x : Fin (k + 1) → ℝ} (hx : x ∈ ball 0 1) : slit x ∈ ball 0 1 := by
  rw [mem_ball_zero_iff] at hx ⊢
  have h := (abs_zero_le_norm x).trans_lt hx
  rw [abs_lt] at h
  rw [norm_slit, abs_of_nonneg (by linarith)]
  linarith

/-- A vector is the head and the tail put together: two vectors with the same head and the same
tail are equal.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem ext_head_tail {x y : Fin (k + 1) → ℝ} (h0 : x 0 = y 0)
    (ht : Fin.tail x = Fin.tail y) : x = y := by
  rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail y, h0, ht]

/-- `sphereOf` is injective on the open unit ball: if the meridian vectors of `z` and `z'` are
positive multiples of each other, then `(ρ - ρ') ((1 - ρ)(1 - ρ') + ρ ρ') = 0` for their norms,
so `ρ = ρ'`, the multiple is `1`, and `z = z'`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem sphereOf_injOn : InjOn (sphereOf (k := k)) (ball 0 1) := by
  intro z hz z' hz' h
  rw [mem_ball_zero_iff] at hz hz'
  have ha := norm_pos_iff.2 (meridian_ne_zero z)
  have ha' := norm_pos_iff.2 (meridian_ne_zero z')
  set c := ‖meridian z‖ * ‖meridian z'‖⁻¹ with hc_def
  have hc : 0 < c := mul_pos ha (inv_pos.2 ha')
  have hm : meridian z = c • meridian z' := by
    have e1 : meridian z = ‖meridian z‖ • sphereOf z := by
      rw [sphereOf, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
    rw [e1, h, sphereOf, smul_smul]
  have h1 : 2 * ‖z‖ - 1 = c * (2 * ‖z'‖ - 1) := by
    have := congrFun hm 0
    simpa [meridian] using this
  have ht : (1 - ‖z‖) • z = c • ((1 - ‖z'‖) • z') := by
    funext j
    have := congrFun hm j.succ
    simpa [meridian] using this
  have h2 : (1 - ‖z‖) * ‖z‖ = c * ((1 - ‖z'‖) * ‖z'‖) := by
    have := congrArg norm ht
    rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hc, abs_of_pos (sub_pos.2 hz), abs_of_pos (sub_pos.2 hz')] at this
    exact this
  have hn0 := norm_nonneg z
  have hn0' := norm_nonneg z'
  have key : (‖z‖ - ‖z'‖) * ((1 - ‖z‖) * (1 - ‖z'‖) + ‖z‖ * ‖z'‖) = 0 := by
    linear_combination (1 - ‖z'‖) * ‖z'‖ * h1 - (2 * ‖z'‖ - 1) * h2
  have hpos : 0 < (1 - ‖z‖) * (1 - ‖z'‖) + ‖z‖ * ‖z'‖ := by
    have := mul_pos (sub_pos.2 hz) (sub_pos.2 hz')
    nlinarith
  have hρ : ‖z‖ = ‖z'‖ := by
    rcases mul_eq_zero.1 key with h | h
    · linarith
    · linarith
  have hc1 : c = 1 := by
    rw [← hρ] at h1 h2
    by_contra hne
    have e1 : (2 * ‖z‖ - 1) * (1 - c) = 0 := by linear_combination h1
    have e2 : (1 - ‖z‖) * ‖z‖ * (1 - c) = 0 := by linear_combination h2
    have hc' : 1 - c ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
    have f1 := (mul_eq_zero.1 e1).resolve_right hc'
    have f2 := (mul_eq_zero.1 e2).resolve_right hc'
    have : ‖z‖ = 1 / 2 := by linarith
    rw [this] at f2
    norm_num at f2
  rw [hc1, one_smul, ← hρ] at ht
  exact smul_right_injective _ (sub_ne_zero.2 (ne_of_gt hz)) ht

/-- The slit map is injective on the open unit ball.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem slit_injOn : InjOn (slit (k := k)) (ball 0 1) := by
  intro x hx x' hx' h
  have hx0 := (abs_zero_le_norm x).trans_lt (mem_ball_zero_iff.1 hx)
  have hx0' := (abs_zero_le_norm x').trans_lt (mem_ball_zero_iff.1 hx')
  rw [abs_lt] at hx0 hx0'
  have hn := congrArg norm h
  rw [norm_slit, norm_slit, abs_of_pos (by linarith), abs_of_pos (by linarith)] at hn
  have h0 : x 0 = x' 0 := by linarith
  have htail : Fin.tail x ∈ ball 0 1 := by
    rw [mem_ball_zero_iff]
    exact (le_max_right _ _).trans_lt ((norm_eq_max_tail x) ▸ mem_ball_zero_iff.1 hx)
  have htail' : Fin.tail x' ∈ ball 0 1 := by
    rw [mem_ball_zero_iff]
    exact (le_max_right _ _).trans_lt ((norm_eq_max_tail x') ▸ mem_ball_zero_iff.1 hx')
  refine ext_head_tail h0 (sphereOf_injOn htail htail' ?_)
  have hc : (x 0 + 1) / 2 ≠ 0 := by
    have : 0 < (x 0 + 1) / 2 := by linarith
    exact this.ne'
  unfold slit at h
  rw [h0] at h hc
  exact smul_right_injective _ hc h

/-- The unit vector `e₀ = (1, 0, …, 0)`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def e₀ : Fin (k + 1) → ℝ := Fin.cons 1 0

/-- `e₀` has norm `1`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem norm_e₀ : ‖(e₀ : Fin (k + 1) → ℝ)‖ = 1 := by
  rw [e₀, norm_cons, abs_one, norm_zero, max_eq_left zero_le_one]

/-- A tail of norm `1` goes to the segment from `0` to `e₀`: `slit x = ((x 0 + 1) / 2) • e₀`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem slit_of_norm_tail {x : Fin (k + 1) → ℝ} (hx : ‖Fin.tail x‖ = 1) :
    slit x = ((x 0 + 1) / 2) • e₀ := by
  have hm : meridian (Fin.tail x) = e₀ := by
    rw [meridian, hx, sub_self, zero_smul, e₀]
    norm_num
  rw [slit, sphereOf, hm, norm_e₀, inv_one, one_smul]

/-- The face `x 0 = -1` goes to `0`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem slit_of_head_neg_one {x : Fin (k + 1) → ℝ} (hx : x 0 = -1) : slit x = 0 := by
  rw [slit, hx]
  norm_num

/-- No point of the open ball goes to the segment `{t • e₀ | t ≥ 0}`: the slit is left out.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem slit_ne_smul_e₀ {x : Fin (k + 1) → ℝ} (hx : x ∈ ball 0 1) {t : ℝ} (ht : 0 ≤ t) :
    slit x ≠ t • e₀ := by
  intro h
  have hx0 := (abs_zero_le_norm x).trans_lt (mem_ball_zero_iff.1 hx)
  rw [abs_lt] at hx0
  have hc : 0 < (x 0 + 1) / 2 := by linarith
  have htail : ‖Fin.tail x‖ < 1 :=
    (le_max_right _ _).trans_lt ((norm_eq_max_tail x) ▸ mem_ball_zero_iff.1 hx)
  have ha := norm_pos_iff.2 (meridian_ne_zero (Fin.tail x))
  have hz : Fin.tail x = 0 := by
    funext j
    have := congrFun h j.succ
    simp only [slit, sphereOf, meridian, e₀, Pi.smul_apply, Fin.cons_succ, Pi.zero_apply,
      smul_eq_mul, mul_zero] at this
    rcases mul_eq_zero.1 this with h1 | h1
    · exact absurd h1 hc.ne'
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact absurd h2 (inv_ne_zero ha.ne')
    rcases mul_eq_zero.1 h2 with h3 | h3
    · linarith
    · exact h3
  have h0 := congrFun h 0
  have hm : meridian (Fin.tail x) = Fin.cons (-1) 0 := by
    rw [meridian, hz, norm_zero, smul_zero]
    norm_num
  rw [slit, sphereOf, hm, norm_cons, abs_neg, abs_one, norm_zero, max_eq_left zero_le_one,
    inv_one, one_smul] at h0
  simp only [Pi.smul_apply, Fin.cons_zero, smul_eq_mul, e₀] at h0
  linarith

/-- A vector of norm `1` goes to `e₀` under `sphereOf`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem sphereOf_of_norm_eq_one {z : Fin k → ℝ} (hz : ‖z‖ = 1) : sphereOf z = e₀ := by
  have hm : meridian z = e₀ := by
    rw [meridian, hz, sub_self, zero_smul, e₀]
    norm_num
  rw [sphereOf, hm, norm_e₀, inv_one, one_smul]

/-- The centre `0` goes to `-e₀` under `sphereOf`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem sphereOf_zero : sphereOf (0 : Fin k → ℝ) = Fin.cons (-1) 0 := by
  have hm : meridian (0 : Fin k → ℝ) = Fin.cons (-1) 0 := by
    rw [meridian, norm_zero, smul_zero]
    norm_num
  rw [sphereOf, hm, norm_cons, abs_neg, abs_one, norm_zero, max_eq_left zero_le_one, inv_one,
    one_smul]

/-- For `k ≥ 1`, every point `u` of the unit sphere of `ℝᵏ⁺¹` is `sphereOf z` for some `z` of
norm at most `1`: off `±e₀`, `z = (ρ / ‖w‖) • w` for the tail `w` of `u` and a root `ρ` of
`(2ρ - 1) ‖w‖ = u₀ (1 - ρ) ρ` (intermediate values).

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem exists_sphereOf_eq (hk : 0 < k) {u : Fin (k + 1) → ℝ} (hu : ‖u‖ = 1) :
    ∃ z : Fin k → ℝ, ‖z‖ ≤ 1 ∧ sphereOf z = u := by
  by_cases hw : Fin.tail u = 0
  · have h0 : |u 0| = 1 := by
      have := norm_eq_max_tail u
      rw [hw, norm_zero, hu, max_eq_left (abs_nonneg _)] at this
      exact this.symm
    rcases (abs_eq zero_le_one).1 h0 with h1 | h1
    · have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
      have hz : ‖(fun _ => (1 : ℝ) : Fin k → ℝ)‖ = 1 := by rw [pi_norm_const, norm_one]
      refine ⟨fun _ => 1, hz.le, ?_⟩
      rw [sphereOf_of_norm_eq_one hz]
      refine ext_head_tail ?_ ?_
      · rw [h1, e₀, Fin.cons_zero]
      · rw [hw, e₀, Fin.tail_cons]
    · refine ⟨0, by rw [norm_zero]; exact zero_le_one, ?_⟩
      rw [sphereOf_zero]
      refine ext_head_tail ?_ ?_
      · rw [h1, Fin.cons_zero]
      · rw [hw, Fin.tail_cons]
  · set w := Fin.tail u with hw_def
    set s := ‖w‖ with hs_def
    have hs : 0 < s := norm_pos_iff.2 hw
    set g : ℝ → ℝ := fun ρ => (2 * ρ - 1) * s - u 0 * ((1 - ρ) * ρ) with hg_def
    have hgc : Continuous g := by
      simp only [hg_def]
      fun_prop
    have hmem : (0 : ℝ) ∈ Icc (g 0) (g 1) := by
      simp only [hg_def]
      constructor <;> nlinarith
    obtain ⟨ρ, hρ, hgρ⟩ := intermediate_value_Icc zero_le_one hgc.continuousOn hmem
    simp only [hg_def] at hgρ
    have hρ0 : ρ ≠ 0 := by
      rintro rfl
      nlinarith
    have hρ1 : ρ ≠ 1 := by
      rintro rfl
      nlinarith
    have hρ0' : 0 < ρ := lt_of_le_of_ne hρ.1 (Ne.symm hρ0)
    have hρ1' : ρ < 1 := lt_of_le_of_ne hρ.2 hρ1
    set z : Fin k → ℝ := (ρ / s) • w with hz_def
    have hnz : ‖z‖ = ρ := by
      rw [hz_def, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hρ0' hs), ← hs_def,
        div_mul_cancel₀ _ hs.ne']
    set l := (1 - ρ) * ρ / s with hl_def
    have hl : 0 < l := div_pos (mul_pos (sub_pos.2 hρ1') hρ0') hs
    have hm : meridian z = l • u := by
      refine ext_head_tail ?_ ?_
      · simp only [meridian, Fin.cons_zero, Pi.smul_apply, smul_eq_mul, hnz, hl_def]
        field_simp
        linarith
      · rw [meridian, Fin.tail_cons, hnz, hz_def]
        funext j
        show (1 - ρ) * ((ρ / s) * u j.succ) = (1 - ρ) * ρ / s * u j.succ
        ring
    refine ⟨z, hnz ▸ hρ.2, ?_⟩
    rw [sphereOf, hm, norm_smul, Real.norm_eq_abs, abs_of_pos hl, hu, mul_one, smul_smul,
      inv_mul_cancel₀ hl.ne', one_smul]

/-- For `k ≥ 1`, the slit map sends the closed unit ball onto itself.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem exists_slit_eq (hk : 0 < k) {y : Fin (k + 1) → ℝ} (hy : y ∈ closedBall 0 1) :
    ∃ x ∈ closedBall (0 : Fin (k + 1) → ℝ) 1, slit x = y := by
  rw [mem_closedBall_zero_iff] at hy
  by_cases hy0 : y = 0
  · refine ⟨Fin.cons (-1) 0, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_cons, abs_neg, abs_one, norm_zero,
        max_eq_left zero_le_one]
    · rw [slit_of_head_neg_one (Fin.cons_zero _ _), hy0]
  · have hr : 0 < ‖y‖ := norm_pos_iff.2 hy0
    have hu : ‖‖y‖⁻¹ • y‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
    obtain ⟨z, hz, hzu⟩ := exists_sphereOf_eq hk hu
    refine ⟨Fin.cons (2 * ‖y‖ - 1) z, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_cons]
      refine max_le ?_ hz
      rw [abs_le]
      constructor <;> linarith
    · rw [slit, Fin.cons_zero, Fin.tail_cons, hzu, smul_smul]
      have : (2 * ‖y‖ - 1 + 1) / 2 * ‖y‖⁻¹ = 1 := by
        field_simp
        ring
      rw [this, one_smul]

end Geometry

section Cell

variable {X : Type u} [TopologicalSpace X] {C : Set X} [CWComplex C]

/-- A characteristic map is injective on the open unit ball.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem injOn_map {n : ℕ} (i : RelCWComplex.cell C n) :
    InjOn (RelCWComplex.map n i) (ball 0 1) := by
  rw [← RelCWComplex.source_eq n i]
  exact (RelCWComplex.map n i).injOn

/-- A point of the sphere and a point of the open ball have different images under a
characteristic map: the first lies in a cell of lower dimension.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem map_sphere_ne_map_ball {n : ℕ} (i : RelCWComplex.cell C n) {x y : Fin n → ℝ}
    (hx : x ∈ sphere 0 1) (hy : y ∈ ball 0 1) :
    RelCWComplex.map n i x ≠ RelCWComplex.map n i y := by
  intro h
  obtain ⟨l, hl, j, hj⟩ := CWReplace.exists_lt_mem_openCell_of_mem_sphere i hx
  have hne : (⟨l, j⟩ : Σ m, RelCWComplex.cell C m) ≠ ⟨n, i⟩ :=
    fun h' => (Nat.ne_of_lt hl) (congrArg Sigma.fst h')
  refine Set.disjoint_left.1 (RelCWComplex.disjoint_openCell_of_ne hne) hj ?_
  rw [h]
  exact mem_image_of_mem _ hy

variable {k : ℕ} (i : RelCWComplex.cell C (k + 1))

/-- The segment from the centre `0` of the cell `i` to `e₀`: `t ↦ map i (((t + 1) / 2) • e₀)`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def segment (t : Fin 1 → ℝ) : X := RelCWComplex.map (k + 1) i (((t 0 + 1) / 2) • e₀)

/-- The slit cell: the characteristic map of `i` after the slit map.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def slitted (x : Fin (k + 1) → ℝ) : X := RelCWComplex.map (k + 1) i (slit x)

/-- The norm of `a • e₀` is `|a|`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem norm_smul_e₀ (a : ℝ) : ‖a • (e₀ : Fin (k + 1) → ℝ)‖ = |a| := by
  rw [norm_smul, norm_e₀, mul_one, Real.norm_eq_abs]

/-- The coordinate `0` of `a • e₀` is `a`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem smul_e₀_zero (a : ℝ) : (a • (e₀ : Fin (k + 1) → ℝ)) 0 = a := by
  simp [e₀]

/-- For `t` in the closed ball of `ℝ¹`, `(t 0 + 1) / 2` lies in `[0, 1]`; in the open ball, in
`(0, 1)`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem half_mem_Icc {t : Fin 1 → ℝ} (ht : t ∈ closedBall 0 1) :
    0 ≤ (t 0 + 1) / 2 ∧ (t 0 + 1) / 2 ≤ 1 := by
  rw [mem_closedBall_zero_iff, CWSplit.norm_fin_one, abs_le] at ht
  constructor <;> linarith

/-- See `half_mem_Icc`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem half_mem_Ioo {t : Fin 1 → ℝ} (ht : t ∈ ball 0 1) :
    0 < (t 0 + 1) / 2 ∧ (t 0 + 1) / 2 < 1 := by
  rw [mem_ball_zero_iff, CWSplit.norm_fin_one, abs_lt] at ht
  constructor <;> linarith

/-- The segment is injective on the open ball.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem segment_injOn : InjOn (segment i) (ball 0 1) := by
  intro t ht t' ht' h
  have h1 := half_mem_Ioo ht
  have h2 := half_mem_Ioo ht'
  have hm : ∀ {a : ℝ}, 0 < a → a < 1 → a • (e₀ : Fin (k + 1) → ℝ) ∈ ball 0 1 := fun ha ha' => by
    rw [mem_ball_zero_iff, norm_smul_e₀, abs_of_pos ha]
    exact ha'
  have := injOn_map i (hm h1.1 h1.2) (hm h2.1 h2.2) h
  have h0 := congrArg (fun v => v 0) this
  simp only [smul_e₀_zero] at h0
  exact CWSplit.fin_one_ext (by linarith)

/-- The slit cell is injective on the open ball.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem slitted_injOn : InjOn (slitted i) (ball 0 1) :=
  fun _ hx _ hx' h => slit_injOn hx hx' (injOn_map i (slit_mem_ball hx) (slit_mem_ball hx') h)

/-- No end of the segment lies in the image of the open ball.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem segment_pre (t : Fin 1 → ℝ) (ht : t ∈ closedBall 0 1)
    (h : segment i t ∈ segment i '' ball 0 1) : t ∈ ball 0 1 := by
  obtain ⟨t', ht', he⟩ := h
  by_contra hn
  have h1 := half_mem_Ioo ht'
  have hab : |t 0| = 1 := by
    rw [mem_closedBall_zero_iff, CWSplit.norm_fin_one] at ht
    rw [mem_ball_zero_iff, CWSplit.norm_fin_one, not_lt] at hn
    exact le_antisymm ht hn
  have hb : ((t' 0 + 1) / 2) • (e₀ : Fin (k + 1) → ℝ) ∈ ball 0 1 := by
    rw [mem_ball_zero_iff, norm_smul_e₀, abs_of_pos h1.1]
    exact h1.2
  rcases (abs_eq zero_le_one).1 hab with h0 | h0
  · refine map_sphere_ne_map_ball i (x := ((t 0 + 1) / 2) • e₀) ?_ hb he.symm
    rw [mem_sphere_zero_iff_norm, norm_smul_e₀, h0]
    norm_num
  · have hz : ((t 0 + 1) / 2) • (e₀ : Fin (k + 1) → ℝ) ∈ ball 0 1 := by
      rw [h0]
      simp
    have := congrArg (fun v => v 0) (injOn_map i hb hz he)
    simp only [smul_e₀_zero, h0] at this
    linarith

/-- No point of the sphere goes by the slit cell into the image of the open ball.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem slitted_pre (x : Fin (k + 1) → ℝ) (hx : x ∈ closedBall 0 1)
    (h : slitted i x ∈ slitted i '' ball 0 1) : x ∈ ball 0 1 := by
  obtain ⟨x', hx', he⟩ := h
  by_contra hn
  have hn1 : ‖x‖ = 1 :=
    le_antisymm (mem_closedBall_zero_iff.1 hx) (not_lt.1 (fun h => hn (mem_ball_zero_iff.2 h)))
  have hs := slit_mem_closedBall hx
  by_cases hsb : slit x ∈ ball 0 1
  · have heq := injOn_map i (slit_mem_ball hx') hsb he
    by_cases ht : ‖Fin.tail x‖ = 1
    · rw [slit_of_norm_tail ht] at heq
      have h0 := (abs_zero_le_norm x).trans (mem_closedBall_zero_iff.1 hx)
      rw [abs_le] at h0
      exact slit_ne_smul_e₀ hx' (by linarith) heq
    · have hmax := norm_eq_max_tail x
      rw [hn1] at hmax
      have habs : |x 0| = 1 := by
        rcases le_total |x 0| ‖Fin.tail x‖ with hle | hle
        · rw [max_eq_right hle] at hmax
          exact absurd hmax.symm ht
        · rw [max_eq_left hle] at hmax
          exact hmax.symm
      rcases (abs_eq zero_le_one).1 habs with h0 | h0
      · rw [mem_ball_zero_iff, norm_slit, h0] at hsb
        norm_num at hsb
      · rw [slit_of_head_neg_one h0, ← zero_smul ℝ (e₀ : Fin (k + 1) → ℝ)] at heq
        exact slit_ne_smul_e₀ hx' le_rfl heq
  · have hsp : slit x ∈ sphere 0 1 := by
      rw [mem_sphere_zero_iff_norm]
      exact le_antisymm (mem_closedBall_zero_iff.1 hs)
        (not_lt.1 fun h => hsb (mem_ball_zero_iff.2 h))
    exact map_sphere_ne_map_ball i hsp (slit_mem_ball hx') he.symm

/-- The centre of the cell `i` is neither on the open segment nor in the open slit cell.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem centre_not_mem :
    RelCWComplex.map (k + 1) i 0 ∉ segment i '' ball 0 1 ∧
      RelCWComplex.map (k + 1) i 0 ∉ slitted i '' ball 0 1 := by
  constructor
  · rintro ⟨t, ht, h⟩
    have h1 := half_mem_Ioo ht
    have hb : ((t 0 + 1) / 2) • (e₀ : Fin (k + 1) → ℝ) ∈ ball 0 1 := by
      rw [mem_ball_zero_iff, norm_smul_e₀, abs_of_pos h1.1]
      exact h1.2
    have := congrArg (fun v => v 0) (injOn_map i hb (mem_ball_self zero_lt_one) h)
    simp only [smul_e₀_zero, Pi.zero_apply] at this
    linarith
  · rintro ⟨x, hx, h⟩
    have := injOn_map i (slit_mem_ball hx) (mem_ball_self zero_lt_one) h
    rw [← zero_smul ℝ (e₀ : Fin (k + 1) → ℝ)] at this
    exact slit_ne_smul_e₀ hx le_rfl this

/-- The open segment and the open slit cell are disjoint.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem disjoint_segment_slitted : Disjoint (segment i '' ball 0 1) (slitted i '' ball 0 1) := by
  rw [Set.disjoint_left]
  rintro _ ⟨t, ht, rfl⟩ ⟨x, hx, h⟩
  have h1 := half_mem_Ioo ht
  have hb : ((t 0 + 1) / 2) • (e₀ : Fin (k + 1) → ℝ) ∈ ball 0 1 := by
    rw [mem_ball_zero_iff, norm_smul_e₀, abs_of_pos h1.1]
    exact h1.2
  exact slit_ne_smul_e₀ hx h1.1.le (injOn_map i (slit_mem_ball hx) hb h)

/-- The new cells of the slit of a `(k + 1)`-cell: one `0`-cell, one `1`-cell, one
`(k + 1)`-cell.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def SlitCell (k m : ℕ) : Type u :=
  {_u : PUnit.{u + 1} // m = 0} ⊕ {_u : PUnit.{u + 1} // m = 1} ⊕
    {_u : PUnit.{u + 1} // m = k + 1}

/-- The characteristic maps of the new cells: the centre `map i 0`, the segment to `map i e₀`,
and the slit cell.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def slitPiece : ∀ m, SlitCell.{u} k m → PartialEquiv (Fin m → ℝ) X
  | _, .inl ⟨_, rfl⟩ => CWSplit.pointAt (RelCWComplex.map (k + 1) i 0)
  | _, .inr (.inl ⟨_, rfl⟩) => cellMap (segment i) (segment_injOn i)
  | _, .inr (.inr ⟨_, rfl⟩) => cellMap (slitted i) (slitted_injOn i)

/-- The new cells of the slit are pairwise disjoint.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem slitPiece_pairwiseDisjoint :
    (univ : Set (Σ m, SlitCell.{u} k m)).PairwiseDisjoint
      (fun me => slitPiece i me.1 me.2 '' ball 0 1) := by
  have hp : CWSplit.pointAt (RelCWComplex.map (k + 1) i 0) '' ball (0 : Fin 0 → ℝ) 1 =
      {RelCWComplex.map (k + 1) i 0} :=
    (nonempty_ball.2 zero_lt_one).image_const _
  have d1 : Disjoint (CWSplit.pointAt (RelCWComplex.map (k + 1) i 0) '' ball (0 : Fin 0 → ℝ) 1)
      (segment i '' ball 0 1) := by
    rw [hp, disjoint_singleton_left]
    exact (centre_not_mem i).1
  have d2 : Disjoint (CWSplit.pointAt (RelCWComplex.map (k + 1) i 0) '' ball (0 : Fin 0 → ℝ) 1)
      (slitted i '' ball 0 1) := by
    rw [hp, disjoint_singleton_left]
    exact (centre_not_mem i).2
  have d3 := disjoint_segment_slitted i
  rintro ⟨m, e⟩ - ⟨m', e'⟩ - hne
  rcases e with ⟨⟨⟩, rfl⟩ | ⟨⟨⟩, rfl⟩ | ⟨⟨⟩, rfl⟩ <;>
    rcases e' with ⟨⟨⟩, h'⟩ | ⟨⟨⟩, h'⟩ | ⟨⟨⟩, h'⟩ <;> subst h'
  · exact absurd rfl hne
  · exact d1
  · exact d2
  · exact d1.symm
  · exact absurd rfl hne
  · exact d3
  · exact d2.symm
  · exact d3.symm
  · exact absurd rfl hne

/-- The segment is continuous on the closed ball.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem segment_continuousOn : ContinuousOn (segment i) (closedBall 0 1) := by
  refine (RelCWComplex.continuousOn (k + 1) i).comp (f := fun t : Fin 1 → ℝ =>
    ((t 0 + 1) / 2) • (e₀ : Fin (k + 1) → ℝ)) (Continuous.continuousOn (by fun_prop))
      fun t ht => ?_
  have h := half_mem_Icc ht
  rw [mem_closedBall_zero_iff, norm_smul_e₀, abs_of_nonneg h.1]
  exact h.2

/-- The slit cell is continuous on the closed ball.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem slitted_continuousOn : ContinuousOn (slitted i) (closedBall 0 1) :=
  (RelCWComplex.continuousOn (k + 1) i).comp continuous_slit.continuousOn
    fun _ hx => slit_mem_closedBall hx

/-- The characteristic maps of the new cells have the open unit ball as source.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem slitPiece_source (m : ℕ) (e : SlitCell.{u} k m) :
    (slitPiece i m e).source = ball 0 1 := by
  rcases e with ⟨⟨⟩, rfl⟩ | ⟨⟨⟩, rfl⟩ | ⟨⟨⟩, rfl⟩ <;> rfl

/-- The characteristic maps of the new cells are continuous on the closed unit ball.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem slitPiece_continuousOn (m : ℕ) (e : SlitCell.{u} k m) :
    ContinuousOn (slitPiece i m e) (closedBall 0 1) := by
  rcases e with ⟨⟨⟩, rfl⟩ | ⟨⟨⟩, rfl⟩ | ⟨⟨⟩, rfl⟩
  · exact continuousOn_const
  · exact segment_continuousOn i
  · exact slitted_continuousOn i

variable [T2Space X]

/-- The inverses of the characteristic maps of the new cells are continuous on their targets.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem slitPiece_continuousOn_symm (m : ℕ) (e : SlitCell.{u} k m) :
    ContinuousOn (slitPiece i m e).symm (slitPiece i m e).target := by
  rcases e with ⟨⟨⟩, rfl⟩ | ⟨⟨⟩, rfl⟩ | ⟨⟨⟩, rfl⟩
  · exact continuousOn_const
  · exact cellMap_continuousOn_symm _ _ (segment_continuousOn i) (segment_pre i)
  · exact cellMap_continuousOn_symm _ _ (slitted_continuousOn i) (slitted_pre i)

omit [T2Space X] in
/-- The new open cells lie in the open cell `i`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem slitPiece_image_ball_subset (m : ℕ) (e : SlitCell.{u} k m) :
    slitPiece i m e '' ball 0 1 ⊆ RelCWComplex.openCell (k + 1) i := by
  rcases e with ⟨⟨⟩, rfl⟩ | ⟨⟨⟩, rfl⟩ | ⟨⟨⟩, rfl⟩
  · rintro _ ⟨_, _, rfl⟩
    exact ⟨0, mem_ball_self zero_lt_one, rfl⟩
  · rintro _ ⟨t, ht, rfl⟩
    have h1 := half_mem_Ioo ht
    refine ⟨((t 0 + 1) / 2) • e₀, ?_, rfl⟩
    rw [mem_ball_zero_iff, norm_smul_e₀, abs_of_pos h1.1]
    exact h1.2
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨slit x, slit_mem_ball hx, rfl⟩

omit [T2Space X] in
/-- The new closed cells lie in the closed cell `i`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem slitPiece_image_closedBall_subset (m : ℕ) (e : SlitCell.{u} k m) :
    slitPiece i m e '' closedBall 0 1 ⊆ RelCWComplex.closedCell (k + 1) i := by
  rcases e with ⟨⟨⟩, rfl⟩ | ⟨⟨⟩, rfl⟩ | ⟨⟨⟩, rfl⟩
  · rintro _ ⟨_, _, rfl⟩
    exact ⟨0, mem_closedBall_self zero_le_one, rfl⟩
  · rintro _ ⟨t, ht, rfl⟩
    have h1 := half_mem_Icc ht
    refine ⟨((t 0 + 1) / 2) • e₀, ?_, rfl⟩
    rw [mem_closedBall_zero_iff, norm_smul_e₀, abs_of_nonneg h1.1]
    exact h1.2
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨slit x, slit_mem_closedBall hx, rfl⟩

omit [T2Space X] in
/-- For `k ≥ 1`, the slit cell alone covers the closed cell `i` (the slit map is onto).

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem closedCell_subset_slitPiece (hk : 0 < k) :
    RelCWComplex.closedCell (k + 1) i ⊆
      ⋃ (m : ℕ) (e : SlitCell.{u} k m), slitPiece i m e '' closedBall 0 1 := by
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨x, hx, rfl⟩ := exists_slit_eq hk hy
  exact mem_iUnion₂.2 ⟨k + 1, .inr (.inr ⟨PUnit.unit, rfl⟩), x, hx, rfl⟩

omit [T2Space X] in
/-- The boundary of each new cell lies in the closed cells of lower dimension of the replacement:
the ends of the segment are the new `0`-cell and the `0`-cell `j₀` at `map i e₀`; the boundary of
the slit cell goes to the new `0`-cell, the segment, or the boundary of `i`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem slitPiece_mapsTo (hk : 0 < k) (j₀ : RelCWComplex.cell C 0)
    (hj₀ : RelCWComplex.map 0 j₀ 0 = RelCWComplex.map (k + 1) i e₀) (m : ℕ)
    (e : SlitCell.{u} k m) :
    MapsTo (slitPiece i m e) (sphere 0 1)
      (⋃ (l < m) (c : CWReplace.replaceCell i (SlitCell.{u} k) l),
        CWReplace.replaceMap i (slitPiece i) l c '' closedBall 0 1) := by
  have hcentre : ∀ {m : ℕ}, 0 < m → RelCWComplex.map (k + 1) i 0 ∈
      ⋃ (l < m) (c : CWReplace.replaceCell i (SlitCell.{u} k) l),
        CWReplace.replaceMap i (slitPiece i) l c '' closedBall 0 1 := fun hm =>
    mem_iUnion₂.2 ⟨0, hm, mem_iUnion.2 ⟨.inr (.inl ⟨PUnit.unit, rfl⟩), 0,
      mem_closedBall_self zero_le_one, rfl⟩⟩
  rcases e with ⟨⟨⟩, rfl⟩ | ⟨⟨⟩, rfl⟩ | ⟨⟨⟩, rfl⟩
  · intro x hx
    rw [mem_sphere_zero_iff_norm, Subsingleton.elim x 0, norm_zero] at hx
    exact absurd hx zero_ne_one
  · intro t ht
    rw [mem_sphere_zero_iff_norm, CWSplit.norm_fin_one] at ht
    rcases (abs_eq zero_le_one).1 ht with h0 | h0
    · have hne : (⟨0, j₀⟩ : Σ m, RelCWComplex.cell C m) ≠ ⟨k + 1, i⟩ :=
        fun h => absurd (congrArg Sigma.fst h) (by simp)
      refine mem_iUnion₂.2 ⟨0, zero_lt_one, mem_iUnion.2 ⟨.inl ⟨j₀, hne⟩, 0,
        mem_closedBall_self zero_le_one, ?_⟩⟩
      show RelCWComplex.map 0 j₀ 0 = segment i t
      rw [hj₀, segment, h0]
      norm_num
    · have := hcentre (m := 1) zero_lt_one
      have hs : segment i t = RelCWComplex.map (k + 1) i 0 := by
        rw [segment, h0]
        norm_num
      show segment i t ∈ _
      rw [hs]
      exact this
  · intro x hx
    have hn1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
    have h0 := (abs_zero_le_norm x).trans hn1.le
    rw [abs_le] at h0
    show slitted i x ∈ _
    by_cases ht : ‖Fin.tail x‖ = 1
    · refine mem_iUnion₂.2 ⟨1, by omega, mem_iUnion.2 ⟨.inr (.inr (.inl ⟨PUnit.unit, rfl⟩)),
        fun _ => x 0, ?_, ?_⟩⟩
      · rw [mem_closedBall_zero_iff, CWSplit.norm_fin_one, abs_le]
        exact h0
      · show segment i (fun _ => x 0) = slitted i x
        rw [slitted, slit_of_norm_tail ht]
        rfl
    · have hmax := norm_eq_max_tail x
      rw [hn1] at hmax
      have habs : |x 0| = 1 := by
        rcases le_total |x 0| ‖Fin.tail x‖ with hle | hle
        · rw [max_eq_right hle] at hmax
          exact absurd hmax.symm ht
        · rw [max_eq_left hle] at hmax
          exact hmax.symm
      rcases (abs_eq zero_le_one).1 habs with h1 | h1
      · have hsp : slit x ∈ sphere 0 1 := by
          rw [mem_sphere_zero_iff_norm, norm_slit, h1]
          norm_num
        obtain ⟨I, hI⟩ := CWComplex.mapsTo (C := C) (k + 1) i
        have := hI hsp
        simp only [mem_iUnion] at this
        obtain ⟨l, hl, j, -, hj⟩ := this
        have hne : (⟨l, j⟩ : Σ m, RelCWComplex.cell C m) ≠ ⟨k + 1, i⟩ :=
          fun h => (Nat.ne_of_lt hl) (congrArg Sigma.fst h)
        exact mem_iUnion₂.2 ⟨l, hl, mem_iUnion.2 ⟨.inl ⟨j, hne⟩, hj⟩⟩
      · show RelCWComplex.map (k + 1) i (slit x) ∈ _
        rw [slit_of_head_neg_one h1]
        exact hcentre (by omega)

omit [T2Space X] in
/-- No new cell has dimension above `k + 1`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem slitCell_isEmpty (m : ℕ) (hm : k + 1 < m) : IsEmpty (SlitCell.{u} k m) :=
  ⟨fun e => by rcases e with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega⟩

omit [T2Space X] in
/-- There are finitely many new cells.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem slitCell_finite (m : ℕ) : Finite (SlitCell.{u} k m) := by
  unfold SlitCell
  infer_instance

/-- The slit of the `(k + 1)`-cell `i` (`k ≥ 1`) at its centre, when the point `map i e₀` of its
boundary is a `0`-cell `j₀`: a new `0`-cell at the centre `map i 0`, a new `1`-cell along the
segment from `0` to `e₀`, and the slit cell `map i ∘ slit`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def slitReplacement (hk : 0 < k) (j₀ : RelCWComplex.cell C 0)
    (hj₀ : RelCWComplex.map 0 j₀ 0 = RelCWComplex.map (k + 1) i e₀) :
    CWReplace.Replacement i where
  E := SlitCell.{u} k
  φ := slitPiece i
  finite_E := slitCell_finite
  isEmpty_E := slitCell_isEmpty
  source_eq := slitPiece_source i
  continuousOn := slitPiece_continuousOn i
  continuousOn_symm := slitPiece_continuousOn_symm i
  pairwiseDisjoint := slitPiece_pairwiseDisjoint i
  image_ball_subset := slitPiece_image_ball_subset i
  image_closedBall_subset := slitPiece_image_closedBall_subset i
  closedCell_subset := closedCell_subset_slitPiece i hk
  mapsTo := slitPiece_mapsTo i hk j₀ hj₀

/-- In the slit, the centre `map i 0` of the cell `i` is the new `0`-cell.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem slitReplacement_centre (hk : 0 < k) (j₀ : RelCWComplex.cell C 0)
    (hj₀ : RelCWComplex.map 0 j₀ 0 = RelCWComplex.map (k + 1) i e₀) :
    (slitReplacement i hk j₀ hj₀).φ 0 (.inl ⟨PUnit.unit, rfl⟩) 0 =
      RelCWComplex.map (k + 1) i 0 := rfl

end Cell

end CWSlit

namespace PointedTop

/-- A based finite CW complex whose basepoint is the centre `map i 0` of a cell `i` of dimension
`k + 1 ≥ 2`, with `map i e₀` a `0`-cell, lies in `W₀`: slit the cell.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem isFiniteCWBased_of_slit {A : PointedTop.{u}} [T2Space A] [CWComplex (univ : Set A)]
    [RelCWComplex.Finite (univ : Set A)] {k : ℕ} (hk : 0 < k)
    (i : RelCWComplex.cell (univ : Set A) (k + 1)) (j₀ : RelCWComplex.cell (univ : Set A) 0)
    (hj₀ : RelCWComplex.map 0 j₀ 0 = RelCWComplex.map (k + 1) i CWSlit.e₀)
    (hb : RelCWComplex.map (k + 1) i 0 = A.base) : IsFiniteCWBased A :=
  isFiniteCWBased_of_replacement (CWSlit.slitReplacement i hk j₀ hj₀)
    (.inl ⟨PUnit.unit, rfl⟩) hb

end PointedTop

namespace CWSlit

variable {X : Type u} [TopologicalSpace X] {C : Set X}

/-- Re-centring a cell of a finite CW complex gives a finite CW structure.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13: ⸢finite CW complexes⸣).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem finite_recentreAt [CWComplex C] [RelCWComplex.Finite C] {n : ℕ}
    (i : RelCWComplex.cell C n) {q : Fin n → ℝ} (hq : ‖q‖ < 1) :
    letI := CWRecentre.recentreAt i hq
    RelCWComplex.Finite C :=
  CWRecentre.finite_reparam _ _ _

variable [T2Space X]

/-- Every point of an open `n`-cell of a finite CW structure `S` on `C` is a `0`-cell of some
finite CW structure `T` on `C` that keeps every cell of `S` of dimension above `n`. By strong
induction on `n`: for `n = 0` take `T = S`; for `n = 1` re-centre and split; for `n ≥ 2`
re-centre the cell at the point, make the image of `e₀` a `0`-cell by the induction (the cell is
kept, with its map), then slit the cell.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem exists_zeroCell_of_mem_openCell (n : ℕ) :
    ∀ (S : CWComplex C), @RelCWComplex.Finite X _ C ∅ (@CWComplex.instRelCWComplex X _ C S) →
      ∀ (i : @RelCWComplex.cell X _ C ∅ (@CWComplex.instRelCWComplex X _ C S) n) (x : X),
        x ∈ @RelCWComplex.openCell X _ C ∅ (@CWComplex.instRelCWComplex X _ C S) n i →
        ∃ T : CWComplex C,
          @RelCWComplex.Finite X _ C ∅ (@CWComplex.instRelCWComplex X _ C T) ∧
          CWReplace.KeepsAbove S T n ∧
          ∃ j : @RelCWComplex.cell X _ C ∅ (@CWComplex.instRelCWComplex X _ C T) 0,
            @RelCWComplex.map X _ C ∅ (@CWComplex.instRelCWComplex X _ C T) 0 j 0 = x := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S hS i x hx
  rcases n with _ | _ | k
  · refine ⟨S, hS, CWReplace.keepsAbove_refl S 0, i, ?_⟩
    obtain ⟨q, -, hq⟩ := hx
    rw [Subsingleton.elim (0 : Fin 0 → ℝ) q]
    exact hq
  · obtain ⟨q, hq, rfl⟩ := hx
    have hq' : ‖q‖ < 1 := mem_ball_zero_iff.1 hq
    have hS' := finite_recentreAt i hq'
    have hk1 := CWReplace.keepsAbove_recentreAt i hq'
    have h0 := CWRecentre.recentreAt_map_zero i hq'
    let S' := CWRecentre.recentreAt i hq'
    have := hS'
    let i₁ : RelCWComplex.cell C 1 := i
    exact ⟨CWReplace.replaceCW (CWSplit.replacement i₁), CWReplace.finite_replaceCW _,
      hk1.trans (CWReplace.keepsAbove_replaceCW _), Sum.inr PUnit.unit, h0⟩
  · obtain ⟨q, hq, rfl⟩ := hx
    have hq' : ‖q‖ < 1 := mem_ball_zero_iff.1 hq
    have hS' := finite_recentreAt i hq'
    have hk1 := CWReplace.keepsAbove_recentreAt i hq'
    have h0 := CWRecentre.recentreAt_map_zero i hq'
    let S' := CWRecentre.recentreAt i hq'
    have := hS'
    let i₁ : RelCWComplex.cell C (k + 1 + 1) := i
    obtain ⟨l, hl, j, hj⟩ := CWReplace.exists_lt_mem_openCell_of_mem_sphere i₁
      (x := (e₀ : Fin (k + 1 + 1) → ℝ)) (mem_sphere_zero_iff_norm.2 norm_e₀)
    obtain ⟨T', hT', hkeep', j₀, hj₀⟩ := ih l hl S' hS' j _ hj
    obtain ⟨i', hi'⟩ := hkeep' (k + 1 + 1) hl i₁
    have hj₀' : RelCWComplex.map 0 j₀ 0 = RelCWComplex.map (k + 1 + 1) i' e₀ := by
      rw [hj₀, hi']
    refine ⟨CWReplace.replaceCW (slitReplacement i' (Nat.succ_pos k) j₀ hj₀'),
      CWReplace.finite_replaceCW _,
      (hk1.trans (hkeep'.mono hl.le)).trans (CWReplace.keepsAbove_replaceCW _),
      Sum.inr (Sum.inl ⟨PUnit.unit, rfl⟩), ?_⟩
    show RelCWComplex.map (k + 1 + 1) i' 0 = _
    rw [hi']
    exact h0

end CWSlit

namespace PointedTop

/-- Every space of `W` lies in `W₀`: a based space homeomorphic to a finite CW complex has a
finite CW structure in which its basepoint is a `0`-cell. So the extra condition that the
basepoint be a `0`-cell, under which `− ∧ B` was built, imposes no restriction on the paper's `W`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem isFiniteCWBased_of_isFiniteCW {A : PointedTop.{u}} (hA : IsFiniteCW A) :
    IsFiniteCWBased A := by
  obtain ⟨hT2, S, hS⟩ := hA
  have hb : A.base ∈ (univ : Set A) := mem_univ _
  rw [← @CWComplex.iUnion_openCell_eq_complex _ _ _ S] at hb
  obtain ⟨n, hn⟩ := mem_iUnion.1 hb
  obtain ⟨i, hi⟩ := mem_iUnion.1 hn
  obtain ⟨T, hT, -, j, hj⟩ := CWSlit.exists_zeroCell_of_mem_openCell n S hS i _ hi
  exact ⟨hT2, T, hT, j, hj⟩

/-- The object properties of `W₀` and `W` are equal: `W₀ = W`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem isFiniteCWBased_eq_isFiniteCW : IsFiniteCWBased.{u} = IsFiniteCW.{u} :=
  le_antisymm isFiniteCWBased_le fun _ hA => isFiniteCWBased_of_isFiniteCW hA

end PointedTop

namespace FiniteCWBased

open CategoryTheory

/-- The inclusion `W₀ ⥤ W` is essentially surjective: every object of `W` is an object of `W₀`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem essSurj_toFiniteCW : toFiniteCW.{u}.EssSurj where
  mem_essImage A :=
    ⟨⟨A.obj, PointedTop.isFiniteCWBased_of_isFiniteCW A.property⟩, ⟨Iso.refl _⟩⟩

/-- The inclusion `W₀ ⥤ W` is an equivalence of categories, so every construction made on `W₀`
(the functor `− ∧ B`, the W-space `X(− ∧ B)`, the map `X ∧ B → X(− ∧ B)`) is one on `W`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (p. 13),
where the category `W` of based finite CW complexes is introduced.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem isEquivalence_toFiniteCW : toFiniteCW.{u}.IsEquivalence :=
  have := essSurj_toFiniteCW.{u}
  { }

end FiniteCWBased

namespace FiniteCWBased

open CategoryTheory PointedTop KTop KTopStar

/-- The category of W-spaces in the `Top` regime (a notation, no declaration). -/
local macro "WT" : term =>
  `(InducedCategory (FiniteCW.{0} ⥤ PointedTop.{0})
    (ContinuousFunctorOn.toFunctor (P := IsFiniteCW)))

/-- The lift `W ⥤ W₀`: an object of `W` is an object of `W₀` (`isFiniteCWBased_of_isFiniteCW`),
and a map is the same map. It is a section of `toFiniteCW` on the nose (`liftW_comp_toFiniteCW`).

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def liftW : FiniteCW.{u} ⥤ FiniteCWBased.{u} :=
  IsFiniteCWBased.lift IsFiniteCW.ι fun A => isFiniteCWBased_of_isFiniteCW A.property

/-- The lift followed by the inclusion is the identity functor of `W`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem liftW_comp_toFiniteCW : liftW.{u} ⋙ toFiniteCW = 𝟭 FiniteCW.{u} :=
  rfl

/-- MMSS's `− ∧ B : W ⥤ W`, `A ↦ A ∧ B`, `g ↦ g ∧ id`, for `B` in `W`: the functor of `W₀`
read through `W₀ = W`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §17, unnumbered
(p. 49), where the shifted W-space `X(− ∧ B)` is built from this functor, and Example 4.6
(p. 13), for the category `W`.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def smashRightW (B : FiniteCW.{0}) : FiniteCW.{0} ⥤ FiniteCW.{0} :=
  liftW ⋙ smashRight (liftW.obj B) ⋙ toFiniteCW

/-- On objects, `(− ∧ B)(A)` is the smash `A ∧ B` of the underlying based spaces.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §17, unnumbered
(printed p. 49, pdf p. 49).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem smashRightW_obj (B A : FiniteCW.{0}) :
    ((smashRightW B).obj A).obj = A.obj.smashProduct B.obj :=
  rfl

/-- `− ∧ B : W ⥤ W` is continuous on the spaces of maps.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
p. 7, pdf p. 7, the sentence before Definition 1.1), and §17, unnumbered (printed p. 49,
pdf p. 49).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem continuous_smashRightW_map (B A A' : FiniteCW.{0}) :
    Continuous fun n : A.obj ⟶ A'.obj =>
      ((smashRightW B).map (ObjectProperty.homMk n : A ⟶ A')).hom :=
  continuous_smashRight_map (liftW.obj B) (liftW.obj A) (liftW.obj A')

/-- MMSS's W-space `X(− ∧ B)` on all of `W`: `A ↦ X(A ∧ B)`, with jointly continuous evaluation
and `0 ↦ 0`; a `ContinuousFunctorOn` at `P = W`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §17, unnumbered
(p. 49).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def shiftW (X : WT) (B : FiniteCW.{0}) : ContinuousFunctorOn.{0, 0} IsFiniteCW where
  toFunctor := smashRightW B ⋙ X.toFunctor
  continuous_map K L := (shiftBased X (liftW.obj B)).continuous_map (liftW.obj K) (liftW.obj L)
  map_const K L := (shiftBased X (liftW.obj B)).map_const (liftW.obj K) (liftW.obj L)

/-- MMSS's map `X ∧ B → X(− ∧ B)` with `B` fixed in `W`, on all of `W`: at each `A` the pairing
`σ : X(A) ∧ B → X(A ∧ B)`, `x ∧ b ↦ X(a ↦ a ∧ b)(x)`, natural in `A`; a map of the underlying
functors (the `Top` regime).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §17, unnumbered
(p. 49).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def smashToShiftW (X : WT) (B : FiniteCW.{0}) :
    WSpace.smashBased X B.obj ⟶ (shiftW X B).toFunctor :=
  Functor.whiskerLeft liftW (smashBasedToShiftBased X (liftW.obj B))

/-- MMSS's map `X ∧ B → X(− ∧ B)` of underlying functors in based k-spaces, with `B` fixed in `W`,
on all of `W`: levelwise `[x, b] ↦ X(a ↦ a ∧ b)(x)`, continuous and natural.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §17, unnumbered
(p. 49), and §1 (p. 7), for the setting of based k-spaces.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def kSmashToShiftW (X : WSpace.KWSpace) (B : FiniteCW.{0}) :
    (X.smash (ofPt (kify B.obj) (toK B.obj.base))).toFunctor ⟶ smashRightW B ⋙ X.toFunctor :=
  Functor.whiskerLeft liftW (kSmashToShift X (liftW.obj B))

/-- `kSmashToShiftW` on a point `[x, b]`: `X(a ↦ a ∧ b)(x)`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §17, unnumbered (printed
p. 49, pdf p. 49).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem kSmashToShiftW_apply (X : WSpace.KWSpace) (B A : FiniteCW.{0})
    (x : (X.toFunctor.obj A).right) (b : B.obj) :
    ap ((kSmashToShiftW X B).app A).right (smk x (toK b)) =
      ap (X.toFunctor.map (smashSlice (liftW.obj A) (liftW.obj B) b)).right x :=
  rfl

/-- The smash pairings `A × B → A ∧ B` are natural in `A` along `− ∧ B : W ⥤ W`:
`(g ∧ id)(a ∧ b) = g(a) ∧ b` for every map `g : A → A'` of `W`. With `S = − ∧ B` these are the
hypotheses `S`, `φ`, `hφ` of the map `WSpace.smashBasedToShift`, met for every `B` in `W`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §17, unnumbered
(p. 49).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem smashPairingW_natural (B : FiniteCW.{0}) {A A' : FiniteCW.{0}} (g : A ⟶ A')
    (a : A.obj) (b : B.obj) :
    ((smashRightW B).map g).hom.1 ((smashPairing A.obj B.obj).toFun a b) =
      (smashPairing A'.obj B.obj).toFun (g.hom.1 a) b :=
  rfl

/-- The head map `WSpace.smashBasedToShift X B S φ hφ`, taken at `S = − ∧ B : W ⥤ W`
(`smashRightW`) with the smash pairings `φ_A : A × B → A ∧ B` (natural by
`smashPairingW_natural`), is p. 49's map `smashToShiftW X B`, which is the map
`smashBasedToShiftBased` of `W₀` read through `W₀ = W`. So the head's hypotheses are met for every
`B` in `W`, and the head and the map on `W₀` are one map.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §17, unnumbered
(p. 49).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem smashBasedToShift_smashRightW (X : WT) (B : FiniteCW.{0}) :
    WSpace.smashBasedToShift X B.obj (smashRightW B) (fun A => smashPairing A.obj B.obj)
        (fun g a b => smashPairingW_natural B g a b) =
      smashToShiftW X B :=
  rfl

end FiniteCWBased
