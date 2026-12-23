import Canon.AlgebraicTopology.TQFT.Defect.GrayCategory
import Canon.Lemmas.TQFT.Defect.FoldingMap
import Canon.Lemmas.TQFT.Defect.FoldingUnique
import Canon.Lemmas.TQFT.Defect.WallChartSides

open Set Topology CategoryTheory Manifold Filter
open scoped Manifold ContDiff

noncomputable section

namespace GrayCategorySanity

attribute [local instance] DefectData₃.edgeQuiver

theorem ι_anticomm (a b : Fin 3 → ℝ) : ExteriorAlgebra.ι ℝ a * ExteriorAlgebra.ι ℝ b =
    -(ExteriorAlgebra.ι ℝ b * ExteriorAlgebra.ι ℝ a) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := ℝ) a b)

/-- One label of each kind; the line is wrapped once by the surface, with sign `+`. -/
def unitData : DefectData₃.{0} where
  D3 := Unit
  D2 := Unit
  D1 := Unit
  source := id
  target := id
  fold := fun _ => .inr ↑[((), (1 : ℤˣ))]
  fold_chain x c h := by
    obtain rfl := Sum.inr_injective h
    exact ⟨fun h' => List.cons_ne_nil _ _ ((Cycle.coe_eq_nil _).1 h'),
      (Cycle.chain_singleton _ _).2 rfl⟩

/-- Bulks `false`, `true`; one surface with source `false` and target `true`; no lines. -/
def twoData : DefectData₃.{0} where
  D3 := Bool
  D2 := Unit
  D1 := PEmpty
  source := fun _ => false
  target := fun _ => true
  fold := fun x => x.elim
  fold_chain x := x.elim

/-- A signed word `(g₁, ε₁) ⋯ (gₘ, εₘ)` in a group, evaluated: `∏ gᵢ^{εᵢ}`. -/
def signedProd {G : Type} [Group G] (l : List (G × ℤˣ)) : G :=
  (l.map fun a => a.1 ^ (a.2 : ℤ)).prod

/-- Whether a signed word evaluates to `1` does not depend on its rotation. -/
theorem signedProd_eq_one_of_isRotated {G : Type} [Group G] {l l' : List (G × ℤˣ)}
    (h : l ~r l') (hl : signedProd l = 1) : signedProd l' = 1 := by
  obtain ⟨n, rfl⟩ := h
  rw [List.rotate_eq_drop_append_take_mod] at *
  rw [signedProd, List.map_append, List.prod_append, mul_eq_one_comm, ← List.prod_append,
    ← List.map_append, List.take_append_drop]
  exact hl

/-- CMS's defect data `D^G` of a group `G`: one bulk label, surfaces labelled by `G` (trivial
source and target), lines labelled by the nonempty cyclic signed words with `∏ gᵢ^{εᵢ} = 1`,
folded to themselves.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  §4.3, eq. (4.6), pdf p. 49 (catalogue qt-con-defect-data-d-g-for-a-finite-group-g). -/
def groupData (G : Type) [Group G] : DefectData₃.{0} where
  D3 := Unit
  D2 := G
  D1 := {c : Cycle (G × ℤˣ) //
    c ≠ Cycle.nil ∧ ∃ l : List (G × ℤˣ), (l : Cycle (G × ℤˣ)) = c ∧ signedProd l = 1}
  source := fun _ => ()
  target := fun _ => ()
  fold := fun d => .inr d.1
  fold_chain x c h := by
    obtain rfl := Sum.inr_injective h
    exact ⟨x.2.1, Cycle.chain_of_pairwise fun _ _ _ _ => Subsingleton.elim _ _⟩

/-- A line of `D^G` is a word with product `1` in every one of its representatives. -/
theorem groupData_line_prod {G : Type} [Group G] (d : (groupData G).D1) (l : List (G × ℤˣ))
    (hl : (l : Cycle (G × ℤˣ)) = d.1) : signedProd l = 1 := by
  obtain ⟨-, l', hl', h⟩ := d.2
  rw [← hl, Cycle.coe_eq_coe] at hl'
  exact signedProd_eq_one_of_isRotated hl' h

/-- The line `[(g, +), (g, -)]` of `D^G`: a surface `g` folded back on itself. -/
def groupData_cancelLine {G : Type} [Group G] (g : G) : (groupData G).D1 :=
  ⟨↑[(g, (1 : ℤˣ)), (g, -1)], fun h => List.cons_ne_nil _ _ ((Cycle.coe_eq_nil _).1 h),
    _, rfl, by simp [signedProd]⟩

/-- A word whose product is not `1` is no line: `[(σ, +)]` for `σ ≠ 1`. -/
theorem groupData_not_line {G : Type} [Group G] (g : G) (hg : g ≠ 1) (d : (groupData G).D1) :
    d.1 ≠ ↑[(g, (1 : ℤˣ))] := fun h =>
  hg (by simpa [signedProd] using groupData_line_prod d _ h.symm)

/-- `D^{S₃}`, the defect data of CMS §4.3 for the symmetric group on three letters.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  §4.3, eq. (4.6), pdf p. 49. -/
def symmetricGroupData : DefectData₃.{0} := groupData (Equiv.Perm (Fin 3))

/-- Defect data may have no labels at all. -/
theorem defectData_empty : ∃ D : DefectData₃.{0}, IsEmpty D.D3 :=
  ⟨⟨PEmpty, PEmpty, PEmpty, fun x => x.elim, fun x => x.elim, fun x => x.elim, fun x => x.elim⟩,
    inferInstanceAs (IsEmpty PEmpty)⟩

/-- A line wrapped by a single surface forces `s = t` on it. -/
theorem fold_singleton (D : DefectData₃.{0}) (X : D.D1) (x : D.D2) (ε : ℤˣ)
    (h : D.fold X = .inr ↑[(x, ε)]) : D.source x = D.target x := by
  have h' := (Cycle.chain_singleton _ _).1 (D.fold_chain X _ h).2
  simp only [DefectData₃.signedEnd] at h'
  split_ifs at h'
  · exact h'
  · exact h'.symm

/-- Around a line `(x, +), (y, +), (z, +)`, the target of `x` is the source of `y`. -/
theorem fold_three (D : DefectData₃.{0}) (X : D.D1) (x y z : D.D2)
    (h : D.fold X = .inr (([(x, 1), (y, 1), (z, 1)] : List (D.D2 × ℤˣ)) :
      Cycle (D.D2 × ℤˣ))) : D.source y = D.target x := by
  have h' := (D.fold_chain X _ h).2
  simp [DefectData₃.signedEnd, List.isChain_cons_cons] at h'
  exact h'.1

/-- Around a line `(x, +), (y, -)`: `t(y) = t(x)` and `s(x) = s(y)`. -/
theorem fold_mixed (D : DefectData₃.{0}) (X : D.D1) (x y : D.D2)
    (h : D.fold X = .inr (([(x, 1), (y, -1)] : List (D.D2 × ℤˣ)) : Cycle (D.D2 × ℤˣ))) :
    D.target y = D.target x ∧ D.source x = D.source y := by
  have h' := (D.fold_chain X _ h).2
  simp [DefectData₃.signedEnd, List.isChain_cons_cons] at h'
  exact h'

/-- Three bulks `0, 1, 2`, three surfaces `i` with source `i` and target `i + 1`, and one line,
wrapped by the three surfaces in turn. -/
def threeBulkData : DefectData₃.{0} where
  D3 := ZMod 3
  D2 := ZMod 3
  D1 := Unit
  source := id
  target := (· + 1)
  fold := fun _ => .inr ↑[((0 : ZMod 3), (1 : ℤˣ)), (1, 1), (2, 1)]
  fold_chain x c h := by
    obtain rfl := Sum.inr_injective h
    exact ⟨fun h' => List.cons_ne_nil _ _ ((Cycle.coe_eq_nil _).1 h'),
      by simp [Cycle.chain_coe_cons, DefectData₃.signedEnd]; decide⟩

/-- Only neighbours in the word of a line have to fit: there are defect data with a line at which
different bulks meet, here three of them. -/
theorem exists_fold_three_bulks : ∃ (D : DefectData₃.{0}) (X : D.D1) (c : Cycle (D.D2 × ℤˣ)),
    D.fold X = .inr c ∧ ∃ a ∈ c, ∃ b ∈ c, ∃ d ∈ c, D.source a.1 ≠ D.source b.1 ∧
      D.source b.1 ≠ D.source d.1 ∧ D.source d.1 ≠ D.source a.1 :=
  ⟨threeBulkData, (), _, rfl, ((0 : ZMod 3), 1), .head _, ((1 : ZMod 3), 1), .tail _ (.head _),
    ((2 : ZMod 3), 1), .tail _ (.tail _ (.head _)), show (0 : ZMod 3) ≠ 1 by decide,
    show (1 : ZMod 3) ≠ 2 by decide, show (2 : ZMod 3) ≠ 0 by decide⟩

/-- A line is never folded to the empty word: `m ≥ 1` in `⊔_{m ≥ 1} (D₂ × {±})^m / C_m`. -/
theorem fold_ne_nil (D : DefectData₃.{0}) (X : D.D1) : D.fold X ≠ .inr Cycle.nil :=
  fun h => (D.fold_chain X _ h).1 rfl

/-- `f(d)` on labels keeps the cyclic order and the signs: a line folded to
`(x, +), (y, +), (z, -)` has the word `(⟨2, x⟩, +), (⟨2, y⟩, +), (⟨2, z⟩, -)`. -/
theorem foldLabels_three (D : DefectData₃.{0}) (X : D.D1) (x y z : D.D2)
    (h : D.fold X = .inr (([(x, 1), (y, 1), (z, -1)] : List (D.D2 × ℤˣ)) : Cycle (D.D2 × ℤˣ))) :
    D.foldLabels X = .inr (([((⟨2, x⟩ : Σ j, D.labels j), 1), (⟨2, y⟩, 1), (⟨2, z⟩, -1)] :
      List ((Σ j, D.labels j) × ℤˣ)) : Cycle ((Σ j, D.labels j) × ℤˣ)) := by
  rw [DefectData₃.foldLabels, h]
  rfl

/-- A line folded to a bulk label `u` has the `3`-label `u`. -/
theorem foldLabels_bulk (D : DefectData₃.{0}) (X : D.D1) (u : D.D3) (h : D.fold X = .inl u) :
    D.foldLabels X = .inl ⟨3, u⟩ := by
  rw [DefectData₃.foldLabels, h]
  rfl

theorem selfChart {L : ℕ → Type} {n : ℕ} (X : StratifiedModel L n)
    (s : OrientedStratification L (Fin n → ℝ) (Fin n → ℝ)) (hX : IsOpen X.carrier)
    (x : Fin n → ℝ) (hx : x ∈ X.carrier) (hlab : ∀ y ∈ X.carrier, s.label y = X.strat.label y)
    (hor : ∀ y ∈ X.carrier, s.orient y = X.strat.orient y) :
    s.IsStratumwiseModelledAt {X} 𝓘(ℝ, Fin n → ℝ) univ x := by
  refine ⟨X, rfl, id, mapsTo_univ _ _, injOn_id _, IsEmbedding.subtypeVal, ?_, fun y hy =>
    ⟨hlab y hy, id, EventuallyEq.rfl, contMDiffWithinAt_id, ?_, 1, one_pos, ?_⟩⟩
  · rw [image_id, nhdsWithin_univ]; exact hX.mem_nhds hx
  · rw [mfderivWithin_id (hX.uniqueMDiffWithinAt hy)]; exact fun a b h => by simpa using h
  · rw [mfderivWithin_id (hX.uniqueMDiffWithinAt hy)]; simp only [one_smul, id, hor y hy]
    exact (DFunLike.congr_fun ExteriorAlgebra.map_id _).symm

/-- The wall `{y₀ = 0}` labelled `a` between `y₀ < 0` (label `b`) and `y₀ > 0` (label `c`),
oriented `e₁ ∧ e₂`, bulks oriented `e₀ ∧ e₁ ∧ e₂`, written out. -/
def testWall (a b c : ℕ) : OrientedStratification (fun _ => ℕ) (Fin 3 → ℝ) (Fin 3 → ℝ) :=
  ⟨fun y => if y 0 < 0 then ⟨3, b⟩ else if y 0 = 0 then ⟨2, a⟩ else ⟨3, c⟩,
    fun y => if y 0 = 0 then ExteriorAlgebra.ιMulti ℝ 2 ![Pi.single 1 1, Pi.single 2 1]
      else ExteriorAlgebra.ιMulti ℝ 3 ![Pi.single 0 1, Pi.single 1 1, Pi.single 2 1]⟩

/-- On the explicit wall, `m₂` at the origin is (source `b` at `y₀ < 0`, target `c`). -/
theorem isSourceTarget_testWall (a b c : ℕ) :
    (testWall a b c).IsSourceTarget (n := 2) 𝓘(ℝ, Fin 3 → ℝ) 0 a b c := by
  refine ⟨by simp [testWall], selfChart (StratifiedModel.wall 2 a b c) (testWall a b c)
    isOpen_univ 0 trivial
    (fun y _ => rfl) (fun y _ => ?_)⟩
  simp only [testWall, StratifiedModel.wall]
  split_ifs
  · exact congrArg _ (funext fun i => by fin_cases i <;> rfl)
  · exact congrArg _ (funext fun i => by fin_cases i <;> rfl)

/-- `m₂` is defined on `2`-strata only: not at a point of a `3`-stratum. -/
theorem not_isSourceTarget_of_bulk {L : ℕ → Type} {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) (s : OrientedStratification L E M) (x : M) (a : L 2)
    (b c : L 3) (h : (s.label x).1 = 3) : ¬ s.IsSourceTarget (n := 2) I x a b c := fun h' => by
  rw [h'.1] at h; simp at h

/-- At the origin of the wall `(a, b, c)` no wall chart reads a source label `b' ∉ {b, c}`. -/
theorem not_isSourceTarget_absent (a b c b' : ℕ) (hb : b' ≠ b) (hc : b' ≠ c) :
    ¬ (StratifiedModel.wall (L := fun _ => ℕ) 2 a b c).strat.IsSourceTarget (n := 2)
      𝓘(ℝ, Fin 3 → ℝ) 0 a b' c := by
  rintro ⟨-, X, rfl, φ, -, -, -, -, hφ⟩
  have h := (hφ (fun _ => -1) trivial).1
  simp only [StratifiedModel.wall] at h
  split_ifs at h <;> simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h <;>
    first | exact hb h.symm | exact hc h.symm | omega | simp_all

/-- On the explicit wall the swapped pair is refused: the source is the label at `y₀ < 0`, in
every wall chart. -/
theorem not_isSourceTarget_swapped (a b c : ℕ) (h : b ≠ c) :
    ¬ (testWall a b c).IsSourceTarget (n := 2) 𝓘(ℝ, Fin 3 → ℝ) 0 a c b :=
  fun hs => h ((isSourceTarget_testWall a b c).eq_and_eq hs).1

/-- Any two wall charts around a point read the same source and target, whatever the
stratification. -/
theorem isSourceTarget_unique {L : ℕ → Type}
    (s : OrientedStratification L (Fin 3 → ℝ) (Fin 3 → ℝ)) (x : Fin 3 → ℝ) (a : L 2)
    (b c b' c' : L 3) (h : s.IsSourceTarget (n := 2) 𝓘(ℝ, Fin 3 → ℝ) x a b c)
    (h' : s.IsSourceTarget (n := 2) 𝓘(ℝ, Fin 3 → ℝ) x a b' c') : b = b' ∧ c = c' :=
  h.eq_and_eq h'

/-- `m = 0`: a line touching no surface reads its bulk label. -/
theorem starFoldWord_zero {L : ℕ → Type} (ε : Fin (0 + 2) → ℤˣ) (lab : (Fin 3 → ℝ) → Σ j, L j) :
    StratifiedModel.starFoldWord 0 ε lab = .inl (lab ![1 / 2, 0, 1 / 2]) := by
  simp [StratifiedModel.starFoldWord]

/-- Axis up, rays outward, sectors positive: rays counterclockwise, every sign `-`. -/
theorem starFoldWord_ccw {L : ℕ → Type} (ε : Fin (3 + 2) → ℤˣ)
    (hr : ∀ α : Fin 3, ε α.castSucc.castSucc = 1) (hc : ε (Fin.last 3).castSucc = 1)
    (hs : ε (Fin.last (3 + 1)) = 1) (lab : (Fin 3 → ℝ) → Σ j, L j) :
    StratifiedModel.starFoldWord 3 ε lab = .inr ↑(List.ofFn fun α : Fin 3 =>
      (lab (StratifiedModel.starRayPoint 3 α), (-1 : ℤˣ))) := by
  unfold StratifiedModel.starFoldWord
  simp only [hr, hc, hs]
  simp

/-- Sectors negative (the chart reverses orientation): the positive loop is clockwise. -/
theorem starFoldWord_reverse {L : ℕ → Type} (ε : Fin (3 + 2) → ℤˣ)
    (hr : ∀ α : Fin 3, ε α.castSucc.castSucc = 1) (hc : ε (Fin.last 3).castSucc = 1)
    (hs : ε (Fin.last (3 + 1)) = -1) (lab : (Fin 3 → ℝ) → Σ j, L j) :
    StratifiedModel.starFoldWord 3 ε lab = .inr (↑(List.ofFn fun α : Fin 3 =>
      (lab (StratifiedModel.starRayPoint 3 α), (-1 : ℤˣ))) : Cycle _).reverse := by
  unfold StratifiedModel.starFoldWord
  simp only [hr, hc, hs]
  simp

/-- `m₁` is defined on `1`-strata only. -/
theorem not_isFolding_of_dim {L : ℕ → Type} {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) (s : OrientedStratification L E M) (x : M)
    (w : (Σ j, L j) ⊕ Cycle ((Σ j, L j) × ℤˣ)) (h : (s.label x).1 ≠ 1) : ¬ s.IsFolding I x w :=
  fun h' => h h'.1

/-- No label for `0`-strata. -/
theorem labels_zero_isEmpty (D : DefectData₃.{0}) : IsEmpty (D.labels 0) :=
  inferInstanceAs (IsEmpty PEmpty)

/-- `f(d)` on labels, for `unitData`: the cyclic word `(⟨2, ()⟩, +)`. -/
theorem foldLabels_unit :
    unitData.foldLabels () =
      .inr (([((⟨2, ()⟩ : Σ j, unitData.labels j), 1)] : List ((Σ j, unitData.labels j) × ℤˣ)) :
        Cycle _) :=
  rfl

section
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M]

/-- In a decorated stratification `m₂` reads `(s(a), t(a))` at a surface labelled `a`. -/
theorem decorated_sourceTarget (D : DefectData₃.{0}) (I : ModelWithCorners ℝ E H)
    (s : OrientedStratification D.labels E M) (hD : D.IsDecorated I s) (x : M)
    (hx : x ∈ I.interior M) (a : D.D2) (b c : D.D3) (ha : s.label x = ⟨2, a⟩)
    (h : s.IsSourceTarget (n := 2) I x a b c) : b = D.source a ∧ c = D.target a :=
  (hD.1 x hx a b c ha).1 h

/-- In a decorated stratification `m₁` reads `f(d)` at a line labelled `d`. -/
theorem decorated_folding (D : DefectData₃.{0}) (I : ModelWithCorners ℝ E H)
    (s : OrientedStratification D.labels E M) (hD : D.IsDecorated I s) (x : M) (d : D.D1)
    (w : (Σ j, D.labels j) ⊕ Cycle ((Σ j, D.labels j) × ℤˣ)) (hd : s.label x = ⟨1, d⟩)
    (h : s.IsFolding I x w) : w = D.foldLabels d :=
  ((hD.2.1 x d w hd).1 h)

/-- In a decorated stratification the points of one stratum carry one label. -/
theorem decorated_label_eq (D : DefectData₃.{0}) (I : ModelWithCorners ℝ E H)
    (s : OrientedStratification D.labels E M) (hD : D.IsDecorated I s) (x y : M)
    (hy : y ∈ s.stratum x) : s.label y = s.label x :=
  hD.2.2 x y hy

/-- A stratification all of whose points lie on `3`-strata, with one label on each of them, is
`D`-decorated, for every `D`. -/
theorem isDecorated_of_bulk (D : DefectData₃.{0}) (I : ModelWithCorners ℝ E H)
    (s : OrientedStratification D.labels E M) (hs : ∀ x, (s.label x).1 = 3)
    (hc : ∀ x, ∀ y ∈ s.stratum x, s.label y = s.label x) :
    D.IsDecorated I s :=
  ⟨fun x _ a _ _ ha => absurd (hs x) (by simp [ha]),
    fun x d _ hd => absurd (hs x) (by simp [hd]), hc⟩

end

/-- The `ℝ³` wall with its bulk labels swapped, `t(a)` on the source side and `s(a)` on the
target side, is not `D`-decorated when `s(a) ≠ t(a)`. -/
theorem not_isDecorated_swappedWall (D : DefectData₃.{0}) (a : D.D2)
    (h : D.source a ≠ D.target a) : ¬ D.IsDecorated 𝓘(ℝ, Fin 3 → ℝ)
      (StratifiedModel.wall (L := D.labels) 2 a (D.target a) (D.source a)).strat := by
  intro hD
  have hlab : (StratifiedModel.wall (L := D.labels) 2 a (D.target a) (D.source a)).strat.label 0 =
      ⟨2, a⟩ := by
    simp [StratifiedModel.wall]
  have hst : OrientedStratification.IsSourceTarget (n := 2) 𝓘(ℝ, Fin 3 → ℝ)
      (StratifiedModel.wall (L := D.labels) 2 a (D.target a) (D.source a)).strat 0 a
      (D.target a) (D.source a) :=
    ⟨hlab, selfChart _ _ isOpen_univ 0 trivial (fun _ _ => rfl) (fun _ _ => rfl)⟩
  have hint : (0 : Fin 3 → ℝ) ∈ 𝓘(ℝ, Fin 3 → ℝ).interior (Fin 3 → ℝ) := by
    rw [ModelWithCorners.interior_eq_univ]; trivial
  exact h ((hD.1 0 hint a _ _ hlab).1 hst).1.symm

/-- The points of one stratum of the wall carry one label: a connected set on which `y₀ ≠ 0`
lies on one side. -/
theorem wall_label_eq_of_mem_stratum {L : ℕ → Type} {n : ℕ} (a : L n) (b c : L (n + 1))
    (x : Fin (n + 1) → ℝ) : ∀ y ∈ (StratifiedModel.wall n a b c).strat.stratum x,
      (StratifiedModel.wall n a b c).strat.label y =
        (StratifiedModel.wall n a b c).strat.label x := by
  intro y hy
  set s := (StratifiedModel.wall n a b c).strat with hs
  have hfst : ∀ z, (s.label z).1 = if z 0 = 0 then n else n + 1 := by
    intro z
    rcases lt_trichotomy (z 0) 0 with h | h | h
    · simp [hs, StratifiedModel.wall, h, h.ne]
    · simp [hs, StratifiedModel.wall, h]
    · simp [hs, StratifiedModel.wall, h.ne', not_lt.2 h.le]
  have hdim : ∀ z ∈ s.stratum x, (z 0 = 0 ↔ x 0 = 0) := by
    intro z hz
    have h : (s.label z).1 = (s.label x).1 :=
      connectedComponentIn_subset {y | (s.label y).1 = (s.label x).1} x hz
    rw [hfst, hfst] at h
    split_ifs at h with h1 h2 h2 <;> first | omega | tauto
  by_cases hx : x 0 = 0
  · simp [hs, StratifiedModel.wall, hx, (hdim y hy).2 hx]
  · have hy0 : y 0 ≠ 0 := fun h => hx ((hdim y hy).1 h)
    have hpre : _root_.IsPreconnected ((fun z : Fin (n + 1) → ℝ => z 0) '' s.stratum x) :=
      isPreconnected_connectedComponentIn.image _ (continuous_apply 0).continuousOn
    have hxm : x ∈ s.stratum x := mem_connectedComponentIn rfl
    have hiff : y 0 < 0 ↔ x 0 < 0 := by
      by_contra hne
      have hmem : (0 : ℝ) ∈ (fun z : Fin (n + 1) → ℝ => z 0) '' s.stratum x := by
        rcases lt_or_ge (x 0) 0 with h | h
        · exact hpre.Icc_subset (mem_image_of_mem _ hxm) (mem_image_of_mem _ hy)
            ⟨h.le, not_lt.1 fun h' => hne ⟨fun _ => h, fun _ => h'⟩⟩
        · exact hpre.Icc_subset (mem_image_of_mem _ hy) (mem_image_of_mem _ hxm)
            ⟨le_of_lt <| lt_of_not_ge fun h' => hne
              ⟨fun h'' => absurd h'' (not_lt.2 h'), fun h'' => absurd h'' (not_lt.2 h)⟩, h⟩
      obtain ⟨z, hz, hz0⟩ := hmem
      exact hx ((hdim z hz).1 hz0)
    simp [hs, StratifiedModel.wall, hx, hy0, hiff]

/-- Space cut by a surface labelled `a`, with `s(a)` before the arrow and `t(a)` behind it, is
`D`-decorated. -/
theorem isDecorated_wall (D : DefectData₃.{0}) (a : D.D2) :
    D.IsDecorated 𝓘(ℝ, Fin 3 → ℝ)
      (StratifiedModel.wall (L := D.labels) 2 a (D.source a) (D.target a)).strat := by
  refine ⟨fun x _ a' b c ha => ?_, fun x d w hd => ?_, wall_label_eq_of_mem_stratum (L := D.labels) (n := 2) a _ _⟩
  · have h1 := (StratifiedModel.wall_label_fst (L := D.labels) (n := 2) (a := a) (b := D.source a)
      (c := D.target a) x).symm.trans (congrArg Sigma.fst ha)
    have hx : x 0 = 0 := by
      by_contra hx
      simp [hx] at h1
    replace ha := (StratifiedModel.wall_label_zero (L := D.labels) (n := 2) (a := a) (b := D.source a)
      (c := D.target a) hx).symm.trans ha
    obtain rfl : a = a' := eq_of_heq (Sigma.mk.inj ha).2
    exact OrientedStratification.isSourceTarget_wall_iff (L := D.labels) (n := 2) a _ _ hx b c
  · have h1 := (StratifiedModel.wall_label_fst (L := D.labels) (n := 2) (a := a) (b := D.source a)
      (c := D.target a) x).symm.trans (congrArg Sigma.fst hd)
    split_ifs at h1 <;> simp at h1

/-- `twoData` is carried by a stratification with a surface whose two sides differ. -/
theorem isDecorated_twoWall : twoData.IsDecorated 𝓘(ℝ, Fin 3 → ℝ)
    (StratifiedModel.wall (L := twoData.labels) 2 () false true).strat :=
  isDecorated_wall twoData ()

/-- The one-letter path `(x, +)` of `unitData`. -/
def uPlus : @Quiver.Path _ unitData.edgeQuiver () () :=
  Quiver.Path.nil.cons (ULift.up ⟨Sum.inr ((), 1), rfl, rfl⟩)

/-- `f(X) = (x, +)`: a generator from the empty word to `(x, +)`. -/
theorem computad_cell_nil_plus : Nonempty (unitData.computad.Cell Quiver.Path.nil uPlus) :=
  ⟨Sum.inl ⟨(), Or.inl ⟨(([((), 1)] : List (Unit × ℤˣ)) : Cycle (Unit × ℤˣ)), rfl, rfl⟩⟩⟩

/-- No generator from `(x, +)` to the empty word: that needs `f(X) = (x, +)^# = (x, -)`. -/
theorem computad_no_cell_plus_nil : IsEmpty (unitData.computad.Cell uPlus Quiver.Path.nil) := by
  refine ⟨fun z => ?_⟩
  rcases z with ⟨X, ⟨c, hc, h⟩ | ⟨u, hu, -⟩⟩ | ⟨h⟩
  · obtain rfl := Sum.inr_injective hc
    have h2 : (([Sum.inr ((), 1)] : List (Unit ⊕ Unit × ℤˣ)) : Cycle (Unit ⊕ Unit × ℤˣ)) =
        ↑([Sum.inr ((), -1)] : List (Unit ⊕ Unit × ℤˣ)) := h
    rw [Cycle.coe_eq_coe, List.isRotated_singleton_iff] at h2
    simp at h2
  · cases hu
  · have h1 : (1 : ℕ) = 0 := h.down.1
    exact absurd h1 (by decide)

/-- `u ∈ D₃ ⊂ K₀`: a generator on the empty word. -/
theorem computad_cell_nil_nil :
    Nonempty (unitData.computad.Cell (Quiver.Path.nil : @Quiver.Path _ unitData.edgeQuiver () ())
      Quiver.Path.nil) :=
  ⟨Sum.inr ⟨⟨rfl, rfl⟩⟩⟩

/-- One bulk label, no surfaces, one line folded to the bulk label (`f(X) = u ∈ D₃`). -/
def bulkLineData : DefectData₃.{0} where
  D3 := Unit
  D2 := PEmpty
  D1 := Unit
  source := fun x => x.elim
  target := fun x => x.elim
  fold := fun _ => .inl ()
  fold_chain _ _ h := by cases h

/-- The one-letter path `(u)`: the loop `u ∈ D₃ ⊂ K₁`. -/
def uLoop : @Quiver.Path _ bulkLineData.edgeQuiver () () :=
  Quiver.Path.nil.cons (ULift.up ⟨Sum.inl (), rfl, rfl⟩)

/-- `f(X) = u`: the line `X` is a generator `∅ ⇒ (u)`, in `f⁻¹((u))` (CMS p. 18). -/
theorem computad_cell_nil_bulk : Nonempty (bulkLineData.computad.Cell Quiver.Path.nil uLoop) :=
  ⟨Sum.inl ⟨(), Or.inr ⟨(), rfl, rfl⟩⟩⟩

/-- The object cube determines its label. -/
theorem grayObject_injective (D : DefectData₃.{0}) : Function.Injective D.grayObject := by
  intro u u' h
  have := congrArg (fun X : StratifiedModel D.labels 3 => X.strat.label 0) h
  simp only [DefectData₃.grayObject] at this
  exact eq_of_heq (Sigma.mk.inj this).2

/-- The object cube has the standard orientation `e₀ ∧ e₁ ∧ e₂`. -/
theorem grayObject_orient (D : DefectData₃.{0}) (u : D.D3) (y : Fin 3 → ℝ) :
    (D.grayObject u).strat.orient y =
      ExteriorAlgebra.ιMulti ℝ 3 ![Pi.single 0 1, Pi.single 1 1, Pi.single 2 1] := by
  simp only [DefectData₃.grayObject]
  exact congrArg _ (funext fun i => by fin_cases i <;> rfl)

/-- The cube is closed: its corner `(1, 1, 1)` belongs to it. -/
theorem grayObject_corner (D : DefectData₃.{0}) (u : D.D3) :
    (1 : Fin 3 → ℝ) ∈ (D.grayObject u).carrier := by
  simp [DefectData₃.grayObject]

/-- The edge `(x, +) : false → true` of `twoData`. -/
def ePlus : @Quiver.Hom _ twoData.edgeQuiver false true :=
  ULift.up ⟨Sum.inr ((), 1), by simp [twoData, DefectData₃.signedEnd],
    by simp [twoData, DefectData₃.signedEnd]⟩

/-- The diagram with one line `(x, +)` at height `½`. -/
def oneLine : Computad.LineDiagram (K := twoData.computad) false true where
  word := Quiver.Path.nil.cons ePlus
  height := fun _ => 1 / 2
  strictMono := by
    intro a b h
    have hb : (b : ℕ) < 1 := b.2
    have : (a : ℕ) < b := h
    exfalso; omega
  mem_Ioo := fun _ => ⟨by norm_num, by norm_num⟩

theorem oneLine_height (i : Fin oneLine.word.length) : oneLine.height i = 1 / 2 := rfl

/-- Below the line (the face `y = 0`) the slab carries the source `s(x) = false`. -/
theorem cylinder_below : (twoData.cylinder oneLine).strat.label 0 = ⟨3, false⟩ := by
  have hnex : ¬ ∃ i, oneLine.height i = (0 : Fin 3 → ℝ) 1 := by
    rintro ⟨i, h⟩; norm_num [oneLine_height] at h
  have hcard : (Finset.univ.filter fun i => oneLine.height i < (0 : Fin 3 → ℝ) 1).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro i _; norm_num [oneLine_height]
  simp only [DefectData₃.cylinder, if_neg hnex, hcard]
  rfl

/-- The plane of `(x, +)`: the arrow `e_y` from source to target, then its orientation, is
positive. -/
theorem cylinder_plane_orient :
    ExteriorAlgebra.ι ℝ (Pi.single 1 1 : Fin 3 → ℝ) *
      (twoData.cylinder oneLine).strat.orient ![0, 1 / 2, 0] =
      ExteriorAlgebra.ι ℝ (Pi.single 0 1) * ExteriorAlgebra.ι ℝ (Pi.single 1 1) *
        ExteriorAlgebra.ι ℝ (Pi.single 2 1) := by
  have hex : ∃ i, oneLine.height i = (![0, 1 / 2, 0] : Fin 3 → ℝ) 1 :=
    ⟨⟨0, Nat.zero_lt_one⟩, by norm_num [oneLine_height]⟩
  have hcard : (Finset.univ.filter fun i =>
      oneLine.height i < (![0, 1 / 2, 0] : Fin 3 → ℝ) 1).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro i _; norm_num [oneLine_height]
  simp only [DefectData₃.cylinder, if_pos hex, hcard]
  change ExteriorAlgebra.ι ℝ (Pi.single 1 1 : Fin 3 → ℝ) * ((((1 : ℤˣ) : ℤ) : ℝ) •
    (ExteriorAlgebra.ι ℝ (Pi.single 2 1) * ExteriorAlgebra.ι ℝ (Pi.single 0 1))) = _
  rw [Units.val_one, Int.cast_one, one_smul, ι_anticomm (Pi.single 2 1) (Pi.single 0 1), mul_neg,
    ← mul_assoc, ι_anticomm (Pi.single 1 1) (Pi.single 0 1), neg_mul, neg_neg]

/-- `1_u` is represented by the object cube: the cube over the empty diagram is `u`'s cube. -/
theorem cylinder_emptyDiagram (D : DefectData₃.{0}) (u : D.D3) :
    D.cylinder (D.emptyDiagram u) = D.grayObject u := by
  have he : D.pathWord (D.emptyDiagram u).word = [] := rfl
  simp [DefectData₃.cylinder, DefectData₃.grayObject, he]
  rfl

/-- `1_u` is the class of the object cube of `u` (no labelled planes). -/
theorem grayId_eq_mk_grayObject (D : DefectData₃.{0}) (u : D.D3) :
    D.grayId u =
      Quot.mk _ ⟨D.grayObject u, D.emptyDiagram u, (cylinder_emptyDiagram D u).symm⟩ :=
  congrArg (Quot.mk _) (Subtype.ext (cylinder_emptyDiagram D u))

end GrayCategorySanity

namespace GrayCategorySanity

attribute [local instance] DefectData₃.edgeQuiver

/-- The point of ray `1` of `D²_{4,ε} × I` is `(0, ½, ½)`, a quarter turn: not the zero vector,
not the point `(½, 0, ½)` of ray `0`.
Catalogue: qt-con-the-folding-map-m1-on-1-strata. -/
theorem starRayPoint_four_one : StratifiedModel.starRayPoint 4 1 = ![0, 1 / 2, 1 / 2] := by
  have h : 2 * Real.pi * ((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = Real.pi / 2 := by push_cast; ring
  unfold StratifiedModel.starRayPoint
  rw [h, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

/-- On the explicit wall, `byStrata` labels the origin by dimension `2` and by a stratum that
contains the origin but not the bulk point `e₀`: neither the empty nor the full set.
Catalogue: qt-con-the-source-target-map-m2-on-2-strata. -/
theorem byStrata_testWall :
    ((OrientedStratification.byStrata (testWall 0 1 2)).label 0).1 = 2 ∧
      (0 : Fin 3 → ℝ) ∈
        (((OrientedStratification.byStrata (testWall 0 1 2)).label 0).2 : Set (Fin 3 → ℝ)) ∧
      (Pi.single 0 1 : Fin 3 → ℝ) ∉
        (((OrientedStratification.byStrata (testWall 0 1 2)).label 0).2 : Set (Fin 3 → ℝ)) := by
  have h0 : ((testWall 0 1 2).label 0).1 = 2 := by simp [testWall]
  refine ⟨h0, ?_, fun h => ?_⟩
  · show (0 : Fin 3 → ℝ) ∈ connectedComponentIn
      {y | ((testWall 0 1 2).label y).1 = ((testWall 0 1 2).label 0).1} 0
    exact mem_connectedComponentIn rfl
  · have h' : (Pi.single 0 1 : Fin 3 → ℝ) ∈
        {y : Fin 3 → ℝ | ((testWall 0 1 2).label y).1 = ((testWall 0 1 2).label 0).1} :=
      connectedComponentIn_subset _ _ h
    simp [testWall] at h'
    split_ifs at h' with hc
    · norm_num at hc
    · simp at h'

/-- On the explicit wall, the label that `byStrata` gives the origin is the whole plane
`{y₀ = 0}`: it holds every point of the plane (so it is not the singleton of the origin), and
nothing else.
Catalogue: qt-con-the-source-target-map-m2-on-2-strata. -/
theorem byStrata_testWall_plane :
    (((OrientedStratification.byStrata (testWall 0 1 2)).label 0).2 : Set (Fin 3 → ℝ)) =
      {y | y 0 = 0} := by
  have hset : {y : Fin 3 → ℝ | ((testWall 0 1 2).label y).1 = ((testWall 0 1 2).label 0).1} =
      {y | y 0 = 0} := by
    ext y
    simp only [testWall, mem_ofPred_eq, Pi.zero_apply, lt_self_iff_false, if_false, if_true]
    split_ifs with h1 h2
    · simp [h1.ne]
    · simp [h2]
    · simp [h2]
  show connectedComponentIn
      {y | ((testWall 0 1 2).label y).1 = ((testWall 0 1 2).label 0).1} (0 : Fin 3 → ℝ) = _
  rw [hset]
  refine subset_antisymm (connectedComponentIn_subset _ _) ?_
  have hconv : Convex ℝ {y : Fin 3 → ℝ | y 0 = 0} := by
    intro x hx y hy a b _ _ _
    simp only [mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
    rw [hx, hy]; ring
  exact hconv.isPreconnected.subset_connectedComponentIn (by simp) subset_rfl

/-- On the explicit wall, `byStrata` tells the two bulks apart: the points `-e₀` and `e₀`, both
on `3`-strata, get different labels (a labelling by the set of all points of equal dimension
would give them the same one).
Catalogue: qt-con-the-source-target-map-m2-on-2-strata. -/
theorem byStrata_testWall_sides :
    ((OrientedStratification.byStrata (testWall 0 1 2)).label (-Pi.single 0 1)).1 = 3 ∧
      ((OrientedStratification.byStrata (testWall 0 1 2)).label (Pi.single 0 1)).1 = 3 ∧
      (OrientedStratification.byStrata (testWall 0 1 2)).label (-Pi.single 0 1) ≠
        (OrientedStratification.byStrata (testWall 0 1 2)).label (Pi.single 0 1) := by
  have hm : ((testWall 0 1 2).label (-Pi.single 0 1)).1 = 3 := by simp [testWall]
  have hp : ((testWall 0 1 2).label (Pi.single 0 1)).1 = 3 := by
    simp only [testWall, Pi.single_eq_same]
    norm_num
  refine ⟨hm, hp, fun h => ?_⟩
  -- the stratum of `-e₀` would contain `e₀`
  have hmem : (Pi.single 0 1 : Fin 3 → ℝ) ∈ connectedComponentIn
      {y | ((testWall 0 1 2).label y).1 = ((testWall 0 1 2).label (-Pi.single 0 1)).1}
      (-Pi.single 0 1 : Fin 3 → ℝ) := by
    have h2 : (⟨((testWall 0 1 2).label (-Pi.single 0 1)).1,
        (testWall 0 1 2).stratum (-Pi.single 0 1)⟩ : Σ _ : ℕ, Set (Fin 3 → ℝ)) =
        ⟨((testWall 0 1 2).label (Pi.single 0 1)).1, (testWall 0 1 2).stratum (Pi.single 0 1)⟩ := h
    have h3 : (testWall 0 1 2).stratum (-Pi.single 0 1) =
        (testWall 0 1 2).stratum (Pi.single 0 1) := by
      have := congrArg (fun z : Σ _ : ℕ, Set (Fin 3 → ℝ) => z.2) h2
      exact this
    show (Pi.single 0 1 : Fin 3 → ℝ) ∈ (testWall 0 1 2).stratum (-Pi.single 0 1)
    rw [h3]
    exact mem_connectedComponentIn rfl
  set F : Set (Fin 3 → ℝ) :=
    {y | ((testWall 0 1 2).label y).1 = ((testWall 0 1 2).label (-Pi.single 0 1)).1} with hF
  have hFsub : F ⊆ {y | y 0 ≠ 0} := by
    intro y hy h0
    rw [hF, mem_ofPred_eq, hm] at hy
    simp only [testWall, h0, lt_self_iff_false, if_false, if_true] at hy
    norm_num at hy
  have hpre : _root_.IsPreconnected ((fun y : Fin 3 → ℝ => y 0) ''
      connectedComponentIn F (-Pi.single 0 1)) :=
    isPreconnected_connectedComponentIn.image _ (continuous_apply 0).continuousOn
  have hneg : (-1 : ℝ) ∈ (fun y : Fin 3 → ℝ => y 0) '' connectedComponentIn F (-Pi.single 0 1) :=
    ⟨-Pi.single 0 1, mem_connectedComponentIn (by simp [hF]), by simp⟩
  have hpos : (1 : ℝ) ∈ (fun y : Fin 3 → ℝ => y 0) '' connectedComponentIn F (-Pi.single 0 1) :=
    ⟨Pi.single 0 1, hmem, by simp⟩
  obtain ⟨y, hy, hy0⟩ := hpre.Icc_subset hneg hpos (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Icc (-1) 1)
  exact hFsub (connectedComponentIn_subset _ _ hy) hy0

theorem starCylinder_zero_isOpen :
    IsOpen (starCylinder 0 (fun _ => 1) (Ioo 0 1)).carrier := by
  have h1 : IsOpen {y : Fin 3 → ℝ | y (Fin.castSucc 0) ^ 2 + y (Fin.castSucc 1) ^ 2 < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  have h2 : IsOpen {y : Fin 3 → ℝ | y (Fin.last 2) ∈ Ioo (0 : ℝ) 1} :=
    isOpen_Ioo.preimage (continuous_apply _)
  exact h1.inter h2

/-- The axis point `(0, 0, ½)` of `D²_{0,+} × (0, 1)` folds to the bulk label `⟨3, ()⟩` (a line
touching no surface); the off-axis point `(½, 0, ½)` lies on no line, so `IsFolding` fails there:
neither ⸤always False⸥ nor ⸤always True⸥.
Catalogue: qt-con-the-folding-map-m1-on-1-strata. -/
theorem isFolding_starCylinder_zero :
    OrientedStratification.IsFolding 𝓘(ℝ, Fin 3 → ℝ)
        (starCylinder 0 (fun _ => 1) (Ioo 0 1)).strat ![0, 0, 1 / 2] (.inl ⟨3, PUnit.unit⟩) ∧
      ¬ OrientedStratification.IsFolding 𝓘(ℝ, Fin 3 → ℝ)
        (starCylinder 0 (fun _ => 1) (Ioo 0 1)).strat ![1 / 2, 0, 1 / 2]
        (.inl ⟨3, PUnit.unit⟩) := by
  have hinit : Fin.init (![0, 0, 1 / 2] : Fin 3 → ℝ) = 0 := by
    ext i; fin_cases i <;> rfl
  have hoff : Fin.init (![1 / 2, 0, 1 / 2] : Fin 3 → ℝ) = ![1 / 2, 0] := by
    ext i; fin_cases i <;> rfl
  have hne : (![1 / 2, 0] : Fin 2 → ℝ) ≠ 0 := fun h => by
    have := congrFun h 0; norm_num at this
  have hl : ((starCylinder 0 (fun _ => 1) (Ioo 0 1)).strat.label ![1 / 2, 0, 1 / 2]).1 = 3 := by
    show ((starDisc 0 (fun _ => 1)).strat.label (Fin.init ![1 / 2, 0, 1 / 2])).1 + 1 = 3
    rw [hoff]; simp [starDisc, hne]
  refine ⟨⟨?_, ?_⟩, fun h => absurd (hl.symm.trans h.1) (by norm_num)⟩
  · show ((starDisc 0 (fun _ => 1)).strat.label (Fin.init ![0, 0, 1 / 2])).1 + 1 = 1
    rw [hinit]; simp [starDisc]
  · have hmem : (![0, 0, 1 / 2] : Fin 3 → ℝ) ∈
        (starCylinder 0 (fun _ => 1) (Ioo 0 1)).carrier := by
      show Fin.init ![0, 0, 1 / 2] ∈ (starDisc 0 (fun _ => 1)).carrier ∧
        (![0, 0, 1 / 2] : Fin 3 → ℝ) (Fin.last 2) ∈ Ioo 0 1
      rw [hinit]
      refine ⟨by simp [starDisc], ?_⟩
      show (1 / 2 : ℝ) ∈ Ioo 0 1
      constructor <;> norm_num
    obtain ⟨X, hX, rest⟩ := selfChart (starCylinder 0 (fun _ => 1) (Ioo 0 1))
      (starCylinder 0 (fun _ => 1) (Ioo 0 1)).strat starCylinder_zero_isOpen _ hmem
      (fun _ _ => rfl) (fun _ _ => rfl)
    rw [Set.mem_singleton_iff] at hX
    subst hX
    refine ⟨_, ⟨0, fun _ => 1, Ioo 0 1, by simp [unitIntervals],
      (starCylinder 0 (fun _ => 1) (Ioo 0 1)).strat.label, fun _ => rfl, rfl, ?_⟩, rest⟩
    simp only [StratifiedModel.starFoldWord, if_pos rfl]
    exact congrArg Sum.inl (Sigma.ext hl.symm (Subsingleton.helim rfl _ _))

/-- In `K₁` of `twoData` there is an edge `false → true`, and every such edge is the letter
`(x, +)`: the hom-set is neither empty nor all of `D₃ ⊔ (D₂ × {±})`.
Catalogue: qt-con-the-computad-k-d-associated-to-defect-data-d. -/
theorem edgeQuiver_twoData :
    Nonempty (@Quiver.Hom _ (DefectData₃.edgeQuiver twoData) false true) ∧
      ∀ e : @Quiver.Hom _ (DefectData₃.edgeQuiver twoData) false true,
        (ULift.down e).val = Sum.inr ((), 1) := by
  refine ⟨⟨ePlus⟩, fun e => ?_⟩
  obtain ⟨⟨e, h1, h2⟩⟩ := e
  rcases e with u | ⟨⟨⟩, ε⟩
  · exact absurd (h2.symm.trans h1) (by simp)
  · rcases Int.units_eq_one_or ε with rfl | rfl
    · rfl
    · have hne : (-1 : ℤˣ) ≠ 1 := fun h => absurd (congrArg Units.val h) (by norm_num)
      simp [twoData, DefectData₃.signedEnd, hne] at h1

/-- The path `(x, +)` then the bulk loop `true` of `twoData`. -/
def plusThenLoop : @Quiver.Path _ (DefectData₃.edgeQuiver twoData) false true :=
  (Quiver.Path.nil.cons ePlus).cons (ULift.up ⟨Sum.inl true, rfl, rfl⟩)

/-- The word of `(x, +)` then `true` is `[(x, +), true]`, first letter first: not `[]`, not the
reversed word.
Catalogue: qt-con-the-computad-k-d-associated-to-defect-data-d. -/
theorem pathWord_plusThenLoop :
    DefectData₃.pathWord twoData plusThenLoop = [Sum.inr ((), 1), Sum.inl true] :=
  rfl

/-- `(false, (x, +), true)^# = (true, (x, -), false)`: reversed with the sign flipped, not the
identity on words.
Catalogue: qt-con-the-computad-k-d-associated-to-defect-data-d. -/
theorem sharp_twoData :
    DefectData₃.sharp twoData [Sum.inl false, Sum.inr ((), 1), Sum.inl true] =
      [Sum.inl true, Sum.inr ((), -1), Sum.inl false] :=
  rfl

/-- Bulks `false`, `true`; no surfaces, no lines. -/
def twoBulkData : DefectData₃.{0} where
  D3 := Bool
  D2 := PEmpty
  D1 := PEmpty
  source := fun x => x.elim
  target := fun x => x.elim
  fold := fun x => x.elim
  fold_chain x := x.elim

/-- Without surfaces every path of `K₁` is a loop. -/
theorem twoBulkData_path_eq {a : Bool} : ∀ {b : Bool},
    @Quiver.Path _ (DefectData₃.edgeQuiver twoBulkData) a b → b = a
  | _, .nil => rfl
  | _, .cons p e => by
    obtain ⟨⟨e | e, h1, h2⟩⟩ := e
    · exact h2.symm.trans (h1.trans (twoBulkData_path_eq p))
    · exact e.1.elim

/-- For `twoBulkData`, `T'_Z(false, false)` contains `1_false` while `T'_Z(false, true)` is
empty (no surface joins the bulks): `GrayHom` is neither constantly empty nor constantly a point.
Catalogue: qt-con-1-morphisms-of-the-gray-category-t-z. -/
theorem grayHom_twoBulkData :
    Nonempty (DefectData₃.GrayHom twoBulkData false false) ∧
      IsEmpty (DefectData₃.GrayHom twoBulkData false true) :=
  ⟨⟨DefectData₃.grayId twoBulkData false⟩, ⟨fun q =>
    Quot.inductionOn (motive := fun _ => False) q fun X => by
      obtain ⟨-, α, -⟩ := X
      exact absurd (twoBulkData_path_eq α.word) (by simp)⟩⟩

/-- `p = 2`, every `ε = +`: the rays in counterclockwise order, both signed `-`. The left-handed
reading of the positive loop would give `[(ray 1, +), (ray 0, +)]`.
Catalogue: qt-con-the-folding-map-m1-on-1-strata. -/
theorem starFoldWord_two_plus {L : ℕ → Type} (lab : (Fin 3 → ℝ) → Σ j, L j) :
    StratifiedModel.starFoldWord 2 (fun _ => 1) lab =
      .inr ↑[(lab (StratifiedModel.starRayPoint 2 0), (-1 : ℤˣ)),
        (lab (StratifiedModel.starRayPoint 2 1), (-1 : ℤˣ))] := by
  unfold StratifiedModel.starFoldWord
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, mul_one, List.ofFn_succ, Fin.isValue,
      Fin.coe_ofNat_eq_mod, Nat.zero_mod, Fin.val_succ, Fin.val_eq_zero, zero_add, List.ofFn_zero]

/-- The sign of the dictionary at `p = 2`, every `ε = +`: on `D²_{2,ε} × J` the sheet through
`(½, 0, ½)` (ray `0`), followed by the tangent `e_y` of the counterclockwise loop, is a NEGATIVE
multiple of the orientation of the sector through `(½, ½, ½)`: hence the sign `-` of ray `0`.
Catalogue: qt-con-the-folding-map-m1-on-1-strata. -/
theorem starCylinder_two_plus_sheet_tangent (J : Set ℝ) :
    (starCylinder 2 (fun _ => 1) J).strat.orient ![1 / 2, 0, 1 / 2] *
        ExteriorAlgebra.ι ℝ (Pi.single 1 1 : Fin 3 → ℝ) =
      -((1 / 2 : ℝ) • (starCylinder 2 (fun _ => 1) J).strat.orient ![1 / 2, 1 / 2, 1 / 2]) := by
  have h0 : Fin.init (![1 / 2, 0, 1 / 2] : Fin 3 → ℝ) = ![1 / 2, 0] := by
    ext i; fin_cases i <;> rfl
  have h1 : Fin.init (![1 / 2, 1 / 2, 1 / 2] : Fin 3 → ℝ) = ![1 / 2, 1 / 2] := by
    ext i; fin_cases i <;> rfl
  show ExteriorAlgebra.map (StratifiedModel.snocZero 2) ((starDisc 2 (fun _ => 1)).strat.orient
      (Fin.init ![1 / 2, 0, 1 / 2])) * ExteriorAlgebra.ι ℝ (Pi.single (Fin.last 2) 1) * _ =
    -((1 / 2 : ℝ) • (ExteriorAlgebra.map (StratifiedModel.snocZero 2)
      ((starDisc 2 (fun _ => 1)).strat.orient (Fin.init ![1 / 2, 1 / 2, 1 / 2])) *
        ExteriorAlgebra.ι ℝ (Pi.single (Fin.last 2) 1)))
  rw [h0, h1]
  have hne0 : (![1 / 2, 0] : Fin 2 → ℝ) ≠ 0 := fun h => by
    have := congrFun h 0; norm_num at this
  have hne1 : (![1 / 2, 1 / 2] : Fin 2 → ℝ) ≠ 0 := fun h => by
    have := congrFun h 0; norm_num at this
  have hv0 : StratifiedModel.snocZero 2 ![1 / 2, 0] =
      (1 / 2 : ℝ) • (Pi.single 0 1 : Fin 3 → ℝ) := by
    ext i; fin_cases i <;> simp only [Nat.reduceAdd, StratifiedModel.snocZero, Order.lt_two_iff,
        one_div, Fin.zero_eta, Fin.isValue, LinearMap.pi_apply, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
        zero_le, ↓reduceDIte, LinearMap.coe_proj, Function.eval, Matrix.cons_val_zero,
        Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, Fin.mk_one, Nat.one_mod,
        Std.le_refl, Matrix.cons_val_one, Matrix.cons_val_fin_one, ne_eq, one_ne_zero,
        not_false_eq_true, Pi.single_eq_of_ne, mul_zero, Fin.reduceFinMk, Nat.mod_succ,
        Nat.not_ofNat_le_one, LinearMap.zero_apply, Fin.reduceEq]
  have hv1 : StratifiedModel.snocZero 2 (Pi.single 0 1) = (Pi.single 0 1 : Fin 3 → ℝ) := by
    ext i; fin_cases i <;> simp only [Nat.reduceAdd, StratifiedModel.snocZero, Order.lt_two_iff,
        Fin.isValue, Fin.zero_eta, LinearMap.pi_apply, Fin.coe_ofNat_eq_mod, Nat.zero_mod, zero_le,
        ↓reduceDIte, LinearMap.coe_proj, Function.eval, Pi.single_eq_same, Fin.mk_one, Nat.one_mod,
        Std.le_refl, ne_eq, one_ne_zero, not_false_eq_true, Pi.single_eq_of_ne, Fin.reduceFinMk,
        Nat.mod_succ, Nat.not_ofNat_le_one, LinearMap.zero_apply, Fin.reduceEq]
  have hv2 : StratifiedModel.snocZero 2 (Pi.single 1 1) = (Pi.single 1 1 : Fin 3 → ℝ) := by
    ext i; fin_cases i <;> simp only [Nat.reduceAdd, StratifiedModel.snocZero, Order.lt_two_iff,
        Fin.isValue, Fin.zero_eta, LinearMap.pi_apply, Fin.coe_ofNat_eq_mod, Nat.zero_mod, zero_le,
        ↓reduceDIte, LinearMap.coe_proj, Function.eval, ne_eq, zero_ne_one, not_false_eq_true,
        Pi.single_eq_of_ne, Fin.mk_one, Nat.one_mod, Std.le_refl, Pi.single_eq_same,
        Fin.reduceFinMk, Nat.mod_succ, Nat.not_ofNat_le_one, LinearMap.zero_apply, Fin.reduceEq]
  unfold starDisc
  simp only [hne0, hne1, if_false]
  split_ifs with ha hb hb
  · exfalso
    obtain ⟨α, r, hr, h⟩ := hb
    have := congrFun h 1
    fin_cases α <;> norm_num at this
  · simp only [Units.val_one, Int.cast_one, one_smul, ExteriorAlgebra.map_apply_ι, map_mul, hv0,
      hv1, hv2]
    rw [LinearMap.map_smul, smul_mul_assoc, smul_mul_assoc, mul_assoc,
      GrayCategorySanity.ι_anticomm (Pi.single (Fin.last 2) 1) (Pi.single 1 1), mul_neg,
      ← mul_assoc, smul_neg]
  · exfalso; exact ha ⟨0, 1 / 2, by norm_num,
      by ext i; fin_cases i <;> simp only [Nat.succ_eq_add_one, Nat.reduceAdd, one_div,
      Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
      CharP.cast_eq_zero, mul_zero, Nat.cast_ofNat, zero_div, Real.cos_zero, Real.sin_zero,
      Pi.smul_apply, smul_eq_mul, mul_one, Fin.mk_one, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]⟩
  · exfalso; exact ha ⟨0, 1 / 2, by norm_num,
      by ext i; fin_cases i <;> simp only [Nat.succ_eq_add_one, Nat.reduceAdd, one_div,
      Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
      CharP.cast_eq_zero, mul_zero, Nat.cast_ofNat, zero_div, Real.cos_zero, Real.sin_zero,
      Pi.smul_apply, smul_eq_mul, mul_one, Fin.mk_one, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]⟩

/-- Above the line `(x, +)` at height `½` (the face `y = 1`) the slab carries the target
`t(x) = true`: the word runs from `a` at low `y` to `b` at high `y`.
Catalogue: qt-con-1-morphisms-of-the-gray-category-t-z. -/
theorem cylinder_above : (twoData.cylinder oneLine).strat.label ![0, 1, 0] = ⟨3, true⟩ := by
  have hnex : ¬ ∃ i, oneLine.height i = (![0, 1, 0] : Fin 3 → ℝ) 1 := by
    rintro ⟨i, h⟩; norm_num [oneLine_height] at h
  have hcard : (Finset.univ.filter fun i =>
      oneLine.height i < (![0, 1, 0] : Fin 3 → ℝ) 1).card = 1 := by
    rw [Finset.filter_true_of_mem fun i _ => by norm_num [oneLine_height]]
    rfl
  simp only [DefectData₃.cylinder, if_neg hnex, hcard]
  rfl

/-- The one-letter diagram `(u)` at height `½`: the bulk loop `u ∈ D₃ ⊂ K₁`. -/
def loopDiagram (D : DefectData₃.{0}) (u : D.D3) : Computad.LineDiagram (K := D.computad) u u where
  word := Quiver.Path.nil.cons (ULift.up ⟨Sum.inl u, rfl, rfl⟩)
  height := fun _ => 1 / 2
  strictMono := by
    intro a b h
    have hb : (b : ℕ) < 1 := b.2
    have : (a : ℕ) < b := h
    exfalso; omega
  mem_Ioo := fun _ => ⟨by norm_num, by norm_num⟩

/-- A letter `u ∈ D₃` leaves no trace: the cube of the one-letter diagram `(u)` is the cube of
`u`, as for the empty diagram.
Catalogue: qt-con-1-morphisms-of-the-gray-category-t-z. -/
theorem cylinder_loopDiagram (D : DefectData₃.{0}) (u : D.D3) :
    D.cylinder (loopDiagram D u) = D.grayObject u := by
  have he : D.pathWord (loopDiagram D u).word = [Sum.inl u] := rfl
  have key : ∀ k : ℕ, ([Sum.inl u] : List (D.D3 ⊕ (D.D2 × ℤˣ)))[k]? = none ∨
      ([Sum.inl u] : List (D.D3 ⊕ (D.D2 × ℤˣ)))[k]? = some (Sum.inl u) := by
    intro k; rcases k with _ | k <;> simp only [List.length_cons, List.length_nil, zero_add,
        Order.lt_one_iff, getElem?_pos, List.getElem_cons_zero, reduceCtorEq, or_true,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, getElem?_neg, or_false]
  simp only [DefectData₃.cylinder, DefectData₃.grayObject, he]
  congr 2
  · funext y
    rcases key (Finset.univ.filter fun i => (loopDiagram D u).height i < y 1).card with h | h <;>
      simp only [Fin.isValue, h, Option.bind_none, ite_self, Option.elim_none, Option.bind_some,
          Sum.elim_inl] <;> rfl
  · funext y
    rcases key (Finset.univ.filter fun i => (loopDiagram D u).height i < y 1).card with h | h <;>
      simp only [Fin.isValue, h, Option.bind_none, ite_self, ExteriorAlgebra.ιMulti_succ_apply,
          Matrix.tail_val', ExteriorAlgebra.ιMulti_zero_apply, mul_one, Option.elim_none,
          Option.bind_some, Sum.elim_inl]

/-- So `1_u` is also the class of the cube of `(u)`: `GrayHom` is read through cubes, and the
diagrams `(u)` and `∅` (different words) give one 1-morphism.
Catalogue: qt-con-identity-1-and-2-morphisms-in-tz. -/
theorem grayId_eq_mk_loopDiagram (D : DefectData₃.{0}) (u : D.D3) :
    D.grayId u = Quot.mk _ ⟨D.cylinder (loopDiagram D u), loopDiagram D u, rfl⟩ :=
  congrArg (Quot.mk _) (Subtype.ext ((cylinder_emptyDiagram D u).trans
    (cylinder_loopDiagram D u).symm))

/-- Labels live on strata: `ℝ³` with every point on a `3`-stratum and the bulk label changing
across `{y₀ = 0}`, where there is no surface, is one stratum with two labels, so not decorated.
Catalogue: qt-def-d-decorated-bordism. -/
theorem not_isDecorated_twoBulks :
    ¬ twoData.IsDecorated 𝓘(ℝ, Fin 3 → ℝ)
      (⟨fun y => if y 0 < 0 then ⟨3, false⟩ else ⟨3, true⟩,
        fun _ => ExteriorAlgebra.ιMulti ℝ 3 (Pi.single · 1)⟩ :
        OrientedStratification twoData.labels (Fin 3 → ℝ) (Fin 3 → ℝ)) := by
  intro h
  have h' := decorated_label_eq twoData _ _ h (-Pi.single 0 1) (Pi.single 0 1) (by
    have hdim : ∀ y : Fin 3 → ℝ,
        ((if y 0 < 0 then ⟨3, false⟩ else ⟨3, true⟩ : Σ j, twoData.labels j)).1 = 3 := fun y => by
      split_ifs <;> rfl
    simp only [OrientedStratification.stratum, hdim, Set.ofPred_true]
    rw [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
    trivial)
  simp at h'
  exact Bool.noConfusion (eq_of_heq (Sigma.mk.inj h').2)

/-- Space of one bulk label is decorated. -/
theorem isDecorated_oneBulk (u : twoData.D3) :
    twoData.IsDecorated 𝓘(ℝ, Fin 3 → ℝ)
      (⟨fun _ => ⟨3, u⟩, fun _ => ExteriorAlgebra.ιMulti ℝ 3 (Pi.single · 1)⟩ :
        OrientedStratification twoData.labels (Fin 3 → ℝ) (Fin 3 → ℝ)) :=
  isDecorated_of_bulk twoData _ _ (fun _ => rfl) fun _ _ _ => rfl

/-- The wall `(5, 7, 9)` in `ℝ³`, labels in `ℕ`: its region is all of `ℝ³`; the point
`(-1, 0, 0)` lies on the source `3`-stratum labelled `7`, the origin on the `2`-stratum labelled
`5`, the point `(1, 0, 0)` on the target `3`-stratum labelled `9` (source side `y₀ < 0`,
ours). A wall with its sides swapped, one constant label or an empty region fails a
clause.
Catalogue: qt-con-the-source-target-map-m2-on-2-strata. -/
theorem wall_five_seven_nine :
    (StratifiedModel.wall (L := fun _ => ℕ) 2 5 7 9).carrier = univ ∧
      (StratifiedModel.wall (L := fun _ => ℕ) 2 5 7 9).strat.label ![-1, 0, 0] = ⟨3, 7⟩ ∧
      (StratifiedModel.wall (L := fun _ => ℕ) 2 5 7 9).strat.label 0 = ⟨2, 5⟩ ∧
      (StratifiedModel.wall (L := fun _ => ℕ) 2 5 7 9).strat.label ![1, 0, 0] = ⟨3, 9⟩ := by
  refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [StratifiedModel.wall]

/-- `m₁` read off `D²_{2,ε} × I` with `ε = (-, +, +, +)`, each point labelled `⟨2, 1⟩` where its
first coordinate is positive and `⟨2, 2⟩` elsewhere. Ray `0` passes through
`(cos 0 / 2, sin 0 / 2, ½) = (½, 0, ½)` (label `1`), ray `1` through `(cos π / 2, sin π / 2, ½) =
(-½, 0, ½)` (label `2`); ray `α` is signed `-ε_α ε_3`, so ray `0` gets `-(-1 · 1) = +` and ray `1`
gets `-(1 · 1) = -`; `ε_3 ε_4 = +`, so the word is not reversed: `[(⟨2, 1⟩, +), (⟨2, 2⟩, -)]`. A
bulk value, a constant sign or the sign `+ε_α ε_3` gives another cyclic word.
Catalogue: qt-con-the-folding-map-m1-on-1-strata. -/
theorem starFoldWord_two_mixed :
    StratifiedModel.starFoldWord (L := fun _ => ℕ) 2 ![-1, 1, 1, 1]
        (fun y => ⟨2, if 0 < y 0 then 1 else 2⟩) =
      .inr ↑[((⟨2, 1⟩ : Σ _ : ℕ, ℕ), (1 : ℤˣ)), (⟨2, 2⟩, -1)] := by
  have h0 : StratifiedModel.starRayPoint 2 0 = ![1 / 2, 0, 1 / 2] := by
    unfold StratifiedModel.starRayPoint
    simp
  have h1 : StratifiedModel.starRayPoint 2 1 = ![-1 / 2, 0, 1 / 2] := by
    have h : 2 * Real.pi * ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = Real.pi := by push_cast; ring
    unfold StratifiedModel.starRayPoint
    rw [h, Real.cos_pi, Real.sin_pi]
    simp
  unfold StratifiedModel.starFoldWord
  simp [List.ofFn_succ, h0, h1]
  norm_num
  exact List.IsRotated.refl _

/-- The signed end with `s(n) = n + 1` and `t(n) = 2n` on `ℕ`: at `(5, +)` it is `s(5) = 6`, at
`(5, -)` it is `t(5) = 10` (CMS Definition 2.6: `s(x, +) = s(x)`, `s(x, -) = t(x)`). A
signed end that ignores the sign, or swaps the two cases, gives `6` twice, `10` twice or `10, 6`.
Catalogue: qt-def-defect-data. -/
theorem signedEnd_succ_double :
    DefectData₃.signedEnd (fun n : ℕ => n + 1) (fun n => 2 * n) (5, 1) = 6 ∧
      DefectData₃.signedEnd (fun n : ℕ => n + 1) (fun n => 2 * n) (5, -1) = 10 := by
  have hne : (-1 : ℤˣ) ≠ 1 := fun h => absurd (congrArg Units.val h) (by norm_num)
  exact ⟨by simp [DefectData₃.signedEnd], by simp [DefectData₃.signedEnd, hne]⟩

/-- The label family of `twoData` (bulks `false`, `true`; one surface; no lines): two labels
for `3`-strata, one for `2`-strata, none for `1`-strata and none for `4`-strata (`D₃, D₂, D₁`
in dimensions `3, 2, 1`, nothing else). A family that is constant, shifted or empty fails a
clause.
Catalogue: qt-def-d-decorated-bordism. -/
theorem labels_twoData_card :
    Nat.card (twoData.labels 3) = 2 ∧ Nat.card (twoData.labels 2) = 1 ∧
      IsEmpty (twoData.labels 1) ∧ IsEmpty (twoData.labels 4) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show Nat.card Bool = 2
    simp
  · show Nat.card Unit = 1
    simp
  · show IsEmpty PEmpty
    infer_instance
  · show IsEmpty PEmpty
    infer_instance

/-- For `twoData` (surface source `false`, target `true`): the wall with `false` before the arrow
and `true` behind it is decorated, while the wall with the two ends swapped is not. So
`IsDecorated` is neither constantly true nor constantly false, and it tells `(s(a), t(a))` from
`(t(a), s(a))`.
Catalogue: qt-def-d-decorated-bordism. -/
theorem isDecorated_twoWall_not_swapped :
    twoData.IsDecorated 𝓘(ℝ, Fin 3 → ℝ)
        (StratifiedModel.wall (L := twoData.labels) 2 () false true).strat ∧
      ¬ twoData.IsDecorated 𝓘(ℝ, Fin 3 → ℝ)
        (StratifiedModel.wall (L := twoData.labels) 2 () true false).strat :=
  ⟨isDecorated_twoWall, not_isDecorated_swappedWall twoData () Bool.false_ne_true⟩

/-- The object cube of the bulk label `true` of `twoData` (bulks `false`, `true`): the
cube `[0, 1]³` holds its centre `(½, ½, ½)` and not `(2, 0, 0)` (first coordinate `2 > 1`); its
one `3`-stratum carries the label `⟨3, true⟩`, not `⟨3, false⟩`; its orientation at the centre is
the standard `e₀ ∧ e₁ ∧ e₂`.
An empty or unbounded carrier, a constant label `false` or the reversed orientation
`-e₀ ∧ e₁ ∧ e₂` fails a clause.
Catalogue: qt-con-objects-of-the-gray-category-t-z. -/
theorem grayObject_twoData_true :
    (![1 / 2, 1 / 2, 1 / 2] : Fin 3 → ℝ) ∈ (twoData.grayObject true).carrier ∧
      (![2, 0, 0] : Fin 3 → ℝ) ∉ (twoData.grayObject true).carrier ∧
      (twoData.grayObject true).strat.label ![1 / 2, 1 / 2, 1 / 2] = ⟨3, true⟩ ∧
      (twoData.grayObject true).strat.orient ![1 / 2, 1 / 2, 1 / 2] =
        ExteriorAlgebra.ιMulti ℝ 3 ![Pi.single 0 1, Pi.single 1 1, Pi.single 2 1] := by
  refine ⟨?_, ?_, rfl, ?_⟩
  · show ∀ i, (![1 / 2, 1 / 2, 1 / 2] : Fin 3 → ℝ) i ∈ Icc (0 : ℝ) 1
    intro i
    fin_cases i <;> exact ⟨by norm_num, by norm_num⟩
  · intro h
    have h0 : (![2, 0, 0] : Fin 3 → ℝ) 0 ∈ Icc (0 : ℝ) 1 := h 0
    exact absurd h0.2 (by norm_num)
  · simp only [DefectData₃.grayObject]
    exact congrArg _ (funext fun i => by fin_cases i <;> rfl)

/-- The empty diagram at the bulk `false` of `twoData`: its word is the empty path, of
length `0`, so it is not the one-letter diagram `(false)` of `loopDiagram` (word length `1`). A
diagram at `false` with any line (a bulk loop, or the surface crossed and crossed back) fails the
first clause.
Catalogue: qt-con-identity-1-and-2-morphisms-in-tz. -/
theorem emptyDiagram_twoData_false :
    (twoData.emptyDiagram false).word.length = 0 ∧
      twoData.emptyDiagram false ≠ loopDiagram twoData false := by
  refine ⟨rfl, fun h => ?_⟩
  have h1 : (twoData.emptyDiagram false).word.length = (loopDiagram twoData false).word.length :=
    congrArg (fun α : Computad.LineDiagram (K := twoData.computad) false false => α.word.length) h
  exact Nat.zero_ne_one h1

/-- Bulks `false`, `true`; surfaces `false`, `true`, each with source and target the bulk of its
own name; no lines. -/
def sameEndsData : DefectData₃.{0} where
  D3 := Bool
  D2 := Bool
  D1 := PEmpty
  source := id
  target := id
  fold := fun x => x.elim
  fold_chain x := x.elim

/-- The diagram on the bulk `true` of `sameEndsData` with the one line `(true, +)` at height `½`
(source and target of the surface `true` are both `true`). -/
def sameEndsLine : Computad.LineDiagram (K := sameEndsData.computad) true true where
  word := Quiver.Path.nil.cons (ULift.up ⟨Sum.inr (true, 1),
    by simp only [Sum.elim_inr, DefectData₃.signedEnd]; rfl,
    by simp only [Sum.elim_inr, DefectData₃.signedEnd]; rfl⟩)
  height := fun _ => 1 / 2
  strictMono := by
    intro a b h
    have hb : (b : ℕ) < 1 := b.2
    have : (a : ℕ) < b := h
    exfalso; omega
  mem_Ioo := fun _ => ⟨by norm_num, by norm_num⟩

/-- `1_true` of `sameEndsData` is not the class of the cube of `sameEndsLine`. The cube
of the empty diagram is the object cube, every point on the `3`-stratum `true`; the cube of
`sameEndsLine` has at `(½, ½, ½)` the plane `y = ½` of its line, labelled `⟨2, true⟩`. Having a
point on a `2`-stratum is kept by linear isotopy (same word; the `i`-th line keeps its letter), so
it is a property of the class: the two classes differ. An identity taken as the class of a diagram
with a surface line fails here.
Catalogue: qt-con-identity-1-and-2-morphisms-in-tz. -/
theorem grayId_sameEndsData_ne_line :
    sameEndsData.grayId true ≠
      Quot.mk _ ⟨sameEndsData.cylinder sameEndsLine, sameEndsLine, rfl⟩ := by
  intro h
  have hcard : ∀ {n : ℕ} (f : Fin n → ℝ), StrictMono f → ∀ i : Fin n,
      (Finset.univ.filter fun j => f j < f i).card = i := by
    intro n f hf i
    have hs : (Finset.univ.filter fun j => f j < f i) = Finset.Iio i := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, hf.lt_iff_lt]
    rw [hs, Fin.card_Iio]
  have key : ∀ α β : Computad.LineDiagram (K := sameEndsData.computad) true true,
      α.word = β.word → (∃ y, ((sameEndsData.cylinder α).strat.label y).1 = 2) →
      ∃ y, ((sameEndsData.cylinder β).strat.label y).1 = 2 := by
    rintro ⟨w, hα, smα, mα⟩ ⟨w', hβ, smβ, mβ⟩ hw ⟨y, hy⟩
    dsimp only at hw
    subst hw
    by_cases hex : ∃ i, hα i = y 1
    · obtain ⟨i, hi⟩ := hex
      refine ⟨![0, hβ i, 0], ?_⟩
      have hexβ : ∃ j, hβ j = (![0, hβ i, 0] : Fin 3 → ℝ) 1 := ⟨i, rfl⟩
      have hcα : (Finset.univ.filter fun j => hα j < y 1).card = i := by
        rw [← hi]; exact hcard hα smα i
      have hcβ : (Finset.univ.filter fun j => hβ j < (![0, hβ i, 0] : Fin 3 → ℝ) 1).card = i :=
        hcard hβ smβ i
      simp only [DefectData₃.cylinder, if_pos (⟨i, hi⟩ : ∃ i, hα i = y 1), hcα] at hy
      simp only [DefectData₃.cylinder, if_pos hexβ, hcβ]
      exact hy
    · simp only [DefectData₃.cylinder, if_neg hex] at hy
      exact absurd (show (3 : ℕ) = 2 from hy) (by norm_num)
  have hinv : ∀ X Y : {X : StratifiedModel sameEndsData.labels 3 //
      ∃ α : Computad.LineDiagram (K := sameEndsData.computad) true true,
        X = sameEndsData.cylinder α},
      (∃ α β : Computad.LineDiagram (K := sameEndsData.computad) true true,
        X.1 = sameEndsData.cylinder α ∧ Y.1 = sameEndsData.cylinder β ∧ α.LinearIsotopic β) →
      (∃ y, (X.1.strat.label y).1 = 2) = ∃ y, (Y.1.strat.label y).1 = 2 := by
    rintro X Y ⟨α, β, hX, hY, hw, -⟩
    rw [hX, hY]
    exact propext ⟨key α β hw, key β α hw.symm⟩
  have hlift := congrArg (Quot.lift (fun X : {X : StratifiedModel sameEndsData.labels 3 //
      ∃ α : Computad.LineDiagram (K := sameEndsData.computad) true true,
        X = sameEndsData.cylinder α} => ∃ y, (X.1.strat.label y).1 = 2) hinv) h
  have hP : (∃ y, ((sameEndsData.cylinder (sameEndsData.emptyDiagram true)).strat.label y).1 = 2) =
      ∃ y, ((sameEndsData.cylinder sameEndsLine).strat.label y).1 = 2 := hlift
  have hL : ¬ ∃ y,
      ((sameEndsData.cylinder (sameEndsData.emptyDiagram true)).strat.label y).1 = 2 := by
    rintro ⟨y, hy⟩
    have h3 : ((sameEndsData.grayObject true).strat.label y).1 = 2 :=
      (congrArg (fun X : StratifiedModel sameEndsData.labels 3 => (X.strat.label y).1)
        (cylinder_emptyDiagram sameEndsData true)).symm.trans hy
    exact absurd (show (3 : ℕ) = 2 from h3) (by norm_num)
  have hR : ∃ y, ((sameEndsData.cylinder sameEndsLine).strat.label y).1 = 2 := by
    refine ⟨fun _ => sameEndsLine.height ⟨0, Nat.zero_lt_one⟩, ?_⟩
    have hex : ∃ j, sameEndsLine.height j = sameEndsLine.height ⟨0, Nat.zero_lt_one⟩ :=
      ⟨_, rfl⟩
    have hc := hcard sameEndsLine.height sameEndsLine.strictMono ⟨0, Nat.zero_lt_one⟩
    simp only [DefectData₃.cylinder, if_pos hex, hc]
    rfl
  exact hL (cast hP.symm hR)

/-- On the wall of dimension `0` (a point of `ℝ`), a point of the `0`-stratum carries the
orientation `1`. -/
theorem wall_zero_orient_of_label {L : ℕ → Type*} (a : L 0) (b c : L 1) (y : Fin 1 → ℝ)
    (h : ((StratifiedModel.wall 0 a b c).strat.label y).1 = 0) :
    (StratifiedModel.wall 0 a b c).strat.orient y = 1 := by
  have hy : y 0 = 0 := by
    by_contra hne
    have h' : ((StratifiedModel.wall 0 a b c).strat.label y).1 = 1 := by
      show ((if y 0 < 0 then _ else if y 0 = 0 then _ else _ : Σ j, L j)).1 = 1
      split_ifs <;> rfl
    omega
  show (if y 0 = 0 then _ else _) = _
  rw [if_pos hy, ExteriorAlgebra.ιMulti_zero_apply]

/-- At `n = 0` no reversal: where `s` reads `(a, b, c)` on a wall of dimension `0`, the
stratification with the orientation of its `0`-strata reversed reads no `(a, c, b)` (an
orientation of a point is a sign, and a chart carries it to a positive multiple). -/
theorem not_isSourceTarget_reverse_zero {L : ℕ → Type*} {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) (s s' : OrientedStratification L E M)
    (hl : s'.label = s.label)
    (ho : ∀ y, s'.orient y = if (s.label y).1 = 0 then -s.orient y else s.orient y)
    (x : M) (a : L 0) (b c : L 1) (h : s.IsSourceTarget I x a b c) :
    ¬ s'.IsSourceTarget I x a c b := by
  rintro ⟨-, X', hX', φ', -, -, -, hn', hφ'⟩
  obtain ⟨hx, X, hX, φ, -, -, -, hn, hφ⟩ := h
  rw [Set.mem_singleton_iff] at hX hX'
  subst hX hX'
  rw [nhdsWithin_univ] at hn hn'
  obtain ⟨y, -, rfl⟩ := mem_of_mem_nhds hn
  obtain ⟨y', -, hy'⟩ := mem_of_mem_nhds hn'
  obtain ⟨hlab, ψ, -, -, -, c₁, hc₁, hor⟩ := hφ y trivial
  obtain ⟨hlab', ψ', -, -, -, c₂, hc₂, hor'⟩ := hφ' y' trivial
  have hd : ((StratifiedModel.wall 0 a b c).strat.label y).1 = 0 := by rw [← hlab, hx]
  have hd' : ((StratifiedModel.wall 0 a c b).strat.label y').1 = 0 := by
    rw [← hlab', hy', hl, hx]
  rw [wall_zero_orient_of_label a b c y hd, map_one] at hor
  rw [wall_zero_orient_of_label a c b y' hd', map_one, hy', ho, hx, if_pos rfl, hor] at hor'
  have := congrArg ExteriorAlgebra.algebraMapInv hor'
  simp only [map_neg, map_smul, map_one, smul_eq_mul, mul_one] at this
  linarith

/-- The reversal fails at `n = 0`: on the wall `(0, 1, 2)` of dimension `0` in `ℝ`, `m₂` reads
`(1, 2)` at the origin, while the wall with its point's orientation reversed reads no `(2, 1)`
there. So the reversal statement needs a wall of dimension at least `1`.
Catalogue: qt-con-the-source-target-map-m2-on-2-strata. -/
theorem isSourceTarget_reverse_zero_fails :
    (StratifiedModel.wall (L := fun _ => ℕ) 0 0 1 2).strat.IsSourceTarget (n := 0)
        𝓘(ℝ, Fin 1 → ℝ) 0 (0 : ℕ) (1 : ℕ) (2 : ℕ) ∧
      ¬ OrientedStratification.IsSourceTarget (n := 0) 𝓘(ℝ, Fin 1 → ℝ)
        ⟨(StratifiedModel.wall (L := fun _ => ℕ) 0 0 1 2).strat.label, fun y =>
          if ((StratifiedModel.wall (L := fun _ => ℕ) 0 0 1 2).strat.label y).1 = 0 then
            -(StratifiedModel.wall (L := fun _ => ℕ) 0 0 1 2).strat.orient y
          else (StratifiedModel.wall (L := fun _ => ℕ) 0 0 1 2).strat.orient y⟩
        0 (0 : ℕ) (2 : ℕ) (1 : ℕ) := by
  have h : (StratifiedModel.wall (L := fun _ => ℕ) 0 0 1 2).strat.IsSourceTarget (n := 0)
      𝓘(ℝ, Fin 1 → ℝ) 0 (0 : ℕ) (1 : ℕ) (2 : ℕ) :=
    ⟨by simp [StratifiedModel.wall],
      selfChart _ _ isOpen_univ 0 trivial (fun _ _ => rfl) (fun _ _ => rfl)⟩
  refine ⟨h, not_isSourceTarget_reverse_zero _
    (StratifiedModel.wall (L := fun _ => ℕ) 0 0 1 2).strat _ ?_ ?_ 0 0 1 2 h⟩
  · rfl
  · intro y
    rfl

/-- The sign rule of `m₁`, checked against `starCylinder`: at the point of ray `α` of
`D²_{p,ε} × J`, the sheet's orientation followed by the tangent `(-sin θ, cos θ, 0)` of the
counterclockwise loop (`θ = 2πα/p`) is `-ε_α / 2` times the standard orientation
`e₀ ∧ e₁ ∧ e₂`. So with sectors oriented `ε_{p+2} e₀ ∧ e₁ ∧ e₂` and the loop run
counterclockwise iff `ε_{p+1} ε_{p+2} = +`, the letter of ray `α` is `+` iff the sheet's
orientation followed by the loop's tangent is positive: the sign `-ε_α ε_{p+1}` of
`starFoldWord`.
Catalogue: qt-con-the-folding-map-m1-on-1-strata. -/
theorem starCylinder_sheet_mul_tangent (p : ℕ) (ε : Fin (p + 2) → ℤˣ) (J : Set ℝ) (α : Fin p) :
    (starCylinder p ε J).strat.orient (StratifiedModel.starRayPoint p α) *
        ExteriorAlgebra.ι ℝ ![-Real.sin (2 * Real.pi * ((α : ℕ) : ℝ) / p),
          Real.cos (2 * Real.pi * ((α : ℕ) : ℝ) / p), 0] =
      (-(((ε α.castSucc.castSucc : ℤˣ) : ℤ) : ℝ) / 2) •
        ExteriorAlgebra.ιMulti ℝ 3 ![Pi.single 0 1, Pi.single 1 1, Pi.single 2 1] := by
  have hp : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le _) α.isLt
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
  set θ : ℝ := 2 * Real.pi * ((α : ℕ) : ℝ) / p with hθ
  have hinit : Fin.init (StratifiedModel.starRayPoint p α) =
      ![Real.cos θ / 2, Real.sin θ / 2] := by
    ext i; fin_cases i <;> rfl
  have hv0 : (![Real.cos θ / 2, Real.sin θ / 2] : Fin 2 → ℝ) ≠ 0 := by
    intro h
    have h0 : Real.cos θ / 2 = 0 := by simpa using congrFun h 0
    have h1 : Real.sin θ / 2 = 0 := by simpa using congrFun h 1
    have e := Real.sin_sq_add_cos_sq θ
    nlinarith
  have hray : ∀ β : Fin p, ∀ r : ℝ, 0 < r →
      (![Real.cos θ / 2, Real.sin θ / 2] : Fin 2 → ℝ) =
        r • ![Real.cos (2 * Real.pi * ((β : ℕ) : ℝ) / p),
          Real.sin (2 * Real.pi * ((β : ℕ) : ℝ) / p)] → β = α := by
    intro β r hr h
    set θ' : ℝ := 2 * Real.pi * ((β : ℕ) : ℝ) / p with hθ'
    have h0 : Real.cos θ / 2 = r * Real.cos θ' := by simpa using congrFun h 0
    have h1 : Real.sin θ / 2 = r * Real.sin θ' := by simpa using congrFun h 1
    have e1 := Real.sin_sq_add_cos_sq θ
    have e2 := Real.sin_sq_add_cos_sq θ'
    have hsq : (r * Real.sin θ') ^ 2 + (r * Real.cos θ') ^ 2 = r ^ 2 := by
      rw [mul_pow, mul_pow, ← mul_add, e2, mul_one]
    rw [← h0, ← h1] at hsq
    have hr2 : r ^ 2 = 1 / 4 := by linear_combination e1 / 4 - hsq
    have hr' : r = 1 / 2 := by nlinarith
    have hc : Real.cos θ = Real.cos θ' := by rw [hr'] at h0; linarith
    have hs : Real.sin θ = Real.sin θ' := by rw [hr'] at h1; linarith
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
    have h2π : (2 * Real.pi) ≠ 0 := by positivity
    have e : ((α : ℕ) : ℝ) - ((β : ℕ) : ℝ) = p * k := by
      calc ((α : ℕ) : ℝ) - ((β : ℕ) : ℝ) = (p / (2 * Real.pi)) * (θ - θ') := by
            rw [hθ, hθ']; field_simp
        _ = p * k := by rw [hk]; field_simp
    have eZ : ((α : ℕ) : ℤ) - ((β : ℕ) : ℤ) = p * k := by exact_mod_cast e
    have ha : ((α : ℕ) : ℤ) < p := by exact_mod_cast α.isLt
    have hb : ((β : ℕ) : ℤ) < p := by exact_mod_cast β.isLt
    have ha0 : (0 : ℤ) ≤ ((α : ℕ) : ℤ) := Int.natCast_nonneg _
    have hb0 : (0 : ℤ) ≤ ((β : ℕ) : ℤ) := Int.natCast_nonneg _
    have hk0 : k = 0 := by
      rcases lt_trichotomy k 0 with hk | hk | hk
      · have : k ≤ -1 := by omega
        nlinarith
      · exact hk
      · have : 1 ≤ k := by omega
        nlinarith
    rw [hk0, mul_zero] at eZ
    exact Fin.ext (by omega)
  have hsv : StratifiedModel.snocZero 2 ![Real.cos θ / 2, Real.sin θ / 2] =
      (Real.cos θ / 2) • (Pi.single 0 1 : Fin 3 → ℝ) + (Real.sin θ / 2) • Pi.single 1 1 := by
    ext i; fin_cases i <;> simp [StratifiedModel.snocZero]
  have ht : (![-Real.sin θ, Real.cos θ, 0] : Fin 3 → ℝ) =
      (-Real.sin θ) • (Pi.single 0 1 : Fin 3 → ℝ) + Real.cos θ • Pi.single 1 1 := by
    ext i; fin_cases i <;> simp
  have h2 : ∀ x y u v : ℝ,
      ExteriorAlgebra.ι ℝ (x • (Pi.single 0 1 : Fin 3 → ℝ) + y • Pi.single 1 1) *
        ExteriorAlgebra.ι ℝ (u • (Pi.single 0 1 : Fin 3 → ℝ) + v • Pi.single 1 1) =
      (x * v - y * u) • (ExteriorAlgebra.ι ℝ (Pi.single 0 1 : Fin 3 → ℝ) *
        ExteriorAlgebra.ι ℝ (Pi.single 1 1)) := by
    intro x y u v
    simp only [map_add, map_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      ExteriorAlgebra.ι_sq_zero, smul_zero, add_zero, zero_add,
      ι_anticomm (Pi.single 1 1) (Pi.single 0 1), smul_neg]
    module
  have hM : ExteriorAlgebra.ιMulti ℝ 3 ![Pi.single 0 1, Pi.single 1 1, Pi.single 2 1] =
      ExteriorAlgebra.ι ℝ (Pi.single 0 1 : Fin 3 → ℝ) * ExteriorAlgebra.ι ℝ (Pi.single 1 1) *
        ExteriorAlgebra.ι ℝ (Pi.single 2 1) := by
    simp [ExteriorAlgebra.ιMulti_succ_apply, Matrix.vecTail, mul_assoc]
  have hco : Real.cos θ / 2 * Real.cos θ - Real.sin θ / 2 * -Real.sin θ = 1 / 2 := by
    linear_combination Real.sin_sq_add_cos_sq θ / 2
  show ExteriorAlgebra.map (StratifiedModel.snocZero 2) ((starDisc p ε).strat.orient
      (Fin.init (StratifiedModel.starRayPoint p α))) *
        ExteriorAlgebra.ι ℝ (Pi.single (Fin.last 2) 1) * _ = _
  rw [hinit]
  unfold starDisc
  simp only [hv0, if_false]
  split_ifs with h
  · have hch : h.choose = α := by
      obtain ⟨r, hr, hv⟩ := h.choose_spec
      exact hray _ r hr hv
    have hl : (Fin.last 2 : Fin 3) = 2 := rfl
    rw [hch, map_smul, ExteriorAlgebra.map_apply_ι, hsv, ht, hM, hl, smul_mul_assoc,
      smul_mul_assoc, mul_assoc, ι_anticomm (Pi.single 2 1), mul_neg, ← mul_assoc, h2, hco,
      smul_mul_assoc]
    change _ • -((1 / 2 : ℝ) • _) = _
    module
  · exfalso
    exact h ⟨α, 1 / 2, by norm_num, by ext i; fin_cases i <;> simp [hθ] <;> ring⟩

theorem testWall_label_fst (a b c : ℕ) (y : Fin 3 → ℝ) :
    ((testWall a b c).label y).1 = if y 0 = 0 then 2 else 3 := by
  rcases lt_trichotomy (y 0) 0 with h | h | h
  · simp [testWall, h, h.ne]
  · simp [testWall, h]
  · simp [testWall, h.ne', not_lt.2 h.le]

/-- The strata of the explicit wall are the plane and the two half-spaces. -/
theorem testWall_stratum (a b c : ℕ) (y : Fin 3 → ℝ) :
    (testWall a b c).stratum y =
      if y 0 < 0 then {z | z 0 < 0} else if y 0 = 0 then {z | z 0 = 0} else {z | 0 < z 0} := by
  have hdim := testWall_label_fst a b c
  have hsub : ∀ z ∈ (testWall a b c).stratum y, (z 0 = 0 ↔ y 0 = 0) := by
    intro z hz
    have h : ((testWall a b c).label z).1 = ((testWall a b c).label y).1 :=
      connectedComponentIn_subset
        {w | ((testWall a b c).label w).1 = ((testWall a b c).label y).1} y hz
    rw [hdim, hdim] at h
    split_ifs at h with h1 h2 h2 <;> first | omega | tauto
  have hym : y ∈ (testWall a b c).stratum y := mem_connectedComponentIn rfl
  have hlin : IsLinearMap ℝ fun w : Fin 3 → ℝ => w 0 := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hpre : _root_.IsPreconnected ((fun w : Fin 3 → ℝ => w 0) '' (testWall a b c).stratum y) :=
    isPreconnected_connectedComponentIn.image _ (continuous_apply 0).continuousOn
  have hno : y 0 ≠ 0 → (0 : ℝ) ∉ (fun w : Fin 3 → ℝ => w 0) '' (testWall a b c).stratum y := by
    rintro hy ⟨w, hw, hw0⟩
    exact hy ((hsub w hw).1 hw0)
  have hsame : ∀ S : Set (Fin 3 → ℝ), y ∈ S → _root_.IsPreconnected S →
      (∀ z ∈ S, (z 0 = 0 ↔ y 0 = 0)) → (∀ z ∈ (testWall a b c).stratum y, z ∈ S) →
      (testWall a b c).stratum y = S :=
    fun S hy hS h1 h2 => subset_antisymm h2 (hS.subset_connectedComponentIn hy fun z hz => by
      show ((testWall a b c).label z).1 = ((testWall a b c).label y).1
      rw [hdim, hdim]
      simp only [h1 z hz])
  rcases lt_trichotomy (y 0) 0 with h | h | h
  · rw [if_pos h]
    refine hsame _ h (convex_halfSpace_lt hlin 0).isPreconnected
      (fun z hz => iff_of_false (ne_of_lt hz) h.ne) fun z hz => ?_
    by_contra hn
    exact hno h.ne
      (hpre.Icc_subset (mem_image_of_mem _ hym) (mem_image_of_mem _ hz) ⟨h.le, not_lt.1 hn⟩)
  · rw [if_neg (not_lt.2 h.ge), if_pos h]
    exact hsame _ h (convex_hyperplane hlin 0).isPreconnected
      (fun z hz => iff_of_true hz h) fun z hz => (hsub z hz).2 h
  · rw [if_neg (not_lt.2 h.le), if_neg h.ne']
    refine hsame _ h (convex_halfSpace_gt hlin 0).isPreconnected
      (fun z hz => iff_of_false (ne_of_gt hz) h.ne') fun z hz => ?_
    by_contra hn
    exact hno h.ne'
      (hpre.Icc_subset (mem_image_of_mem _ hz) (mem_image_of_mem _ hym) ⟨not_lt.1 hn, h.le⟩)

/-- With each point labelled by its stratum, `m₂` is the map on strata: the plane `{y₀ = 0}` has
source the half-space `y₀ < 0` and target the half-space `0 < y₀`, whatever the labels `a, b, c`
were (they may all be equal).
Catalogue: qt-con-the-source-target-map-m2-on-2-strata. -/
theorem isSourceTarget_byStrata_testWall (a b c : ℕ) :
    (testWall a b c).byStrata.IsSourceTarget (n := 2) 𝓘(ℝ, Fin 3 → ℝ) 0
      ({y | y 0 = 0} : Set (Fin 3 → ℝ)) {y | y 0 < 0} {y | 0 < y 0} := by
  have hlab : ∀ y : Fin 3 → ℝ, (testWall a b c).byStrata.label y =
      (StratifiedModel.wall (L := fun _ => Set (Fin 3 → ℝ)) 2
        {y | y 0 = 0} {y | y 0 < 0} {y | 0 < y 0}).strat.label y := by
    intro y
    show (⟨((testWall a b c).label y).1, (testWall a b c).stratum y⟩ : Σ _ : ℕ, Set (Fin 3 → ℝ)) = _
    rw [testWall_label_fst, testWall_stratum]
    simp only [StratifiedModel.wall]
    rcases lt_trichotomy (y 0) 0 with h | h | h
    · simp [h, h.ne]
    · simp [h]
    · simp [h.ne', not_lt.2 h.le]
  refine ⟨(hlab 0).trans (by simp [StratifiedModel.wall]), selfChart _ _ isOpen_univ 0 trivial
    (fun y _ => hlab y) (fun y _ => ?_)⟩
  show (testWall a b c).orient y = _
  simp only [testWall, StratifiedModel.wall]
  split_ifs
  · exact congrArg _ (funext fun i => by fin_cases i <;> rfl)
  · exact congrArg _ (funext fun i => by fin_cases i <;> rfl)

/-- Every point `z` of a translate of an open model is modelled on it, if the stratification is
invariant under that translation. -/
theorem translatedChart {L : ℕ → Type} {n : ℕ} (X : StratifiedModel L n)
    (s : OrientedStratification L (Fin n → ℝ) (Fin n → ℝ)) (hX : IsOpen X.carrier)
    (x v : Fin n → ℝ) (hx : x ∈ X.carrier)
    (hlab : ∀ y ∈ X.carrier, s.label (y + v) = X.strat.label y)
    (hor : ∀ y ∈ X.carrier, s.orient (y + v) = X.strat.orient y) :
    s.IsStratumwiseModelledAt {X} 𝓘(ℝ, Fin n → ℝ) univ (x + v) := by
  have hd : ∀ y ∈ X.carrier, mfderivWithin 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) (fun y => y + v)
      X.carrier y = ContinuousLinearMap.id ℝ (Fin n → ℝ) := by
    intro y hy
    rw [mfderivWithin_eq_fderivWithin, fderivWithin_add_const, fderivWithin_fun_id (hX.uniqueDiffWithinAt hy)]
  refine ⟨X, rfl, fun y => y + v, mapsTo_univ _ _, fun a _ b _ h => add_right_cancel h,
    (Homeomorph.addRight v).isEmbedding.comp IsEmbedding.subtypeVal, ?_, fun y hy =>
    ⟨hlab y hy, fun y => y + v, EventuallyEq.rfl, ?_, ?_, 1, one_pos, ?_⟩⟩
  · rw [nhdsWithin_univ]
    exact (((Homeomorph.addRight v).isOpenMap) _ hX).mem_nhds ⟨x, hx, rfl⟩
  · exact ((contDiff_id.add contDiff_const).contMDiff _).contMDiffWithinAt
  · rw [hd y hy]; exact fun a b h => h
  · rw [hd y hy]; simp only [one_smul, hor y hy]
    exact (DFunLike.congr_fun ExteriorAlgebra.map_id _).symm

theorem starCylinder_carrier_isOpen (p : ℕ) (ε : Fin (p + 2) → ℤˣ) :
    IsOpen (starCylinder p ε (Ioo 0 1)).carrier :=
  starCylinder_zero_isOpen

theorem axis_mem_starCylinder (p : ℕ) (ε : Fin (p + 2) → ℤˣ) :
    (![0, 0, 1 / 2] : Fin 3 → ℝ) ∈ (starCylinder p ε (Ioo 0 1)).carrier := by
  constructor
  · show (![0, 0, 1 / 2] : Fin 3 → ℝ) 0 ^ 2 + (![0, 0, 1 / 2] : Fin 3 → ℝ) 1 ^ 2 < 1
    norm_num
  · show (1 / 2 : ℝ) ∈ Ioo 0 1
    constructor <;> norm_num

/-- `m₁` on the standard neighbourhood `D²_{p,ε} × (0, 1)`, labelled in any way that keeps the
dimensions: the axis reads the word of that star, for every `p` and every `ε`. -/
theorem isFolding_starCylinder {L : ℕ → Type} (p : ℕ) (ε : Fin (p + 2) → ℤˣ)
    (lab : (Fin 3 → ℝ) → Σ j, L j)
    (hlab : ∀ y, (lab y).1 = ((starCylinder p ε (Ioo 0 1)).strat.label y).1) :
    OrientedStratification.IsFolding 𝓘(ℝ, Fin 3 → ℝ)
      (⟨lab, (starCylinder p ε (Ioo 0 1)).strat.orient⟩ :
        OrientedStratification L (Fin 3 → ℝ) (Fin 3 → ℝ))
      ![0, 0, 1 / 2] (StratifiedModel.starFoldWord p ε lab) := by
  have hinit : Fin.init (![0, 0, 1 / 2] : Fin 3 → ℝ) = 0 := by
    ext i; fin_cases i <;> rfl
  refine ⟨?_, ?_⟩
  · show (lab _).1 = 1
    rw [hlab]
    show ((starDisc p ε).strat.label (Fin.init ![0, 0, 1 / 2])).1 + 1 = 1
    rw [hinit]; simp [starDisc]
  · obtain ⟨X, hX, rest⟩ := selfChart
      (⟨(starCylinder p ε (Ioo 0 1)).carrier, lab, (starCylinder p ε (Ioo 0 1)).strat.orient⟩ :
        StratifiedModel L 3)
      (⟨lab, (starCylinder p ε (Ioo 0 1)).strat.orient⟩ :
        OrientedStratification L (Fin 3 → ℝ) (Fin 3 → ℝ))
      (starCylinder_carrier_isOpen p ε) ![0, 0, 1 / 2] (axis_mem_starCylinder p ε)
      (fun _ _ => rfl) (fun _ _ => rfl)
    rw [Set.mem_singleton_iff] at hX
    subst hX
    exact ⟨_, ⟨p, ε, Ioo 0 1, by simp [unitIntervals], lab, hlab, rfl, rfl⟩, rest⟩

/-- `D²_{2,+} × (0, 1)` with the sheet at `y₀ > 0` labelled `a`, the sheet at `y₀ < 0` labelled `b`
and both sectors labelled `c`. -/
def bookTwo (a b c : ℕ) : OrientedStratification (fun _ => ℕ) (Fin 3 → ℝ) (Fin 3 → ℝ) :=
  ⟨fun y => ⟨((starCylinder 2 (fun _ => 1) (Ioo 0 1)).strat.label y).1,
    if y 1 = 0 then (if 0 < y 0 then a else b) else c⟩,
    (starCylinder 2 (fun _ => 1) (Ioo 0 1)).strat.orient⟩

/-- The line of `bookTwo` folds to the two sheets, the one at `y₀ > 0` first, both signed `-`. -/
theorem isFolding_bookTwo (a b c : ℕ) :
    (bookTwo a b c).IsFolding 𝓘(ℝ, Fin 3 → ℝ) ![0, 0, 1 / 2]
      (.inr ↑[((⟨2, a⟩ : Σ _ : ℕ, ℕ), (-1 : ℤˣ)), (⟨2, b⟩, (-1 : ℤˣ))]) := by
  have hray : ∀ α : Fin 2, ((starCylinder 2 (fun _ => 1) (Ioo 0 1)).strat.label
      (StratifiedModel.starRayPoint 2 α)).1 = 2 := by
    intro α
    set θ : ℝ := 2 * Real.pi * ((α : ℕ) : ℝ) / (2 : ℕ) with hθ
    have hv : Fin.init (StratifiedModel.starRayPoint 2 α) = ![Real.cos θ / 2, Real.sin θ / 2] := by
      ext i; fin_cases i <;> rfl
    have hne : (![Real.cos θ / 2, Real.sin θ / 2] : Fin 2 → ℝ) ≠ 0 := by
      intro h
      have h0 : Real.cos θ / 2 = 0 := by simpa using congrFun h 0
      have h1 : Real.sin θ / 2 = 0 := by simpa using congrFun h 1
      nlinarith [Real.sin_sq_add_cos_sq θ]
    show ((starDisc 2 (fun _ => 1)).strat.label
      (Fin.init (StratifiedModel.starRayPoint 2 α))).1 + 1 = 2
    rw [hv]
    unfold starDisc
    simp only [hne, if_false]
    rw [if_pos ⟨α, 1 / 2, by norm_num, by ext i; fin_cases i <;> simp [hθ] <;> ring⟩]
  have h := isFolding_starCylinder (L := fun _ => ℕ) 2 (fun _ => 1) (bookTwo a b c).label
    (fun _ => rfl)
  have e0 : (bookTwo a b c).label (StratifiedModel.starRayPoint 2 0) = ⟨2, a⟩ :=
    Sigma.ext (hray 0) (heq_of_eq (by simp [bookTwo, StratifiedModel.starRayPoint]))
  have e1 : (bookTwo a b c).label (StratifiedModel.starRayPoint 2 1) = ⟨2, b⟩ :=
    Sigma.ext (hray 1) (heq_of_eq (by simp [bookTwo, StratifiedModel.starRayPoint]))
  rw [starFoldWord_two_plus, e0, e1] at h
  exact h

/-- At the line of `bookTwo`, where two sheets meet, no chart reads a bulk label, and every letter
of a word read there is the label of one of the two sheets. -/
theorem isFolding_bookTwo_letters (a b c : ℕ)
    (w : (Σ _ : ℕ, ℕ) ⊕ Cycle ((Σ _ : ℕ, ℕ) × ℤˣ))
    (h : (bookTwo a b c).IsFolding 𝓘(ℝ, Fin 3 → ℝ) ![0, 0, 1 / 2] w) :
    ∃ cy, w = .inr cy ∧ ∀ l ∈ cy, l.1 = ⟨2, a⟩ ∨ l.1 = ⟨2, b⟩ := by
  obtain ⟨-, X, ⟨p, ε, J, hJ, lab, hlab, rfl, rfl⟩, φ, -, -, -, hnhds, hφ⟩ := h
  have hsheet : ∀ z : Fin 3 → ℝ, ((bookTwo a b c).label z).1 = 2 →
      (bookTwo a b c).label z = ⟨2, a⟩ ∨ (bookTwo a b c).label z = ⟨2, b⟩ := by
    intro z hz
    have h1 : z 1 = 0 := by
      change ((starDisc 2 _).strat.label (Fin.init z)).1 + 1 = 2 at hz
      unfold starDisc at hz
      dsimp only at hz
      by_cases h0 : Fin.init z = 0
      · exact congrFun h0 1
      rw [if_neg h0] at hz
      by_cases hr : ∃ α : Fin 2, Fin.init z ∈ {y : Fin 2 → ℝ | ∃ r : ℝ, 0 < r ∧ y =
          r • ![Real.cos (2 * Real.pi * α / (2 : ℕ)), Real.sin (2 * Real.pi * α / (2 : ℕ))]}
      · obtain ⟨α, r, -, hv⟩ := hr
        have := congrFun hv 1
        fin_cases α <;> simpa [Fin.init, mul_div_assoc] using this
      · rw [if_neg hr] at hz
        simp at hz
    by_cases h0 : 0 < z 0
    · exact Or.inl (Sigma.ext hz (heq_of_eq (by simp [bookTwo, h1, h0])))
    · exact Or.inr (Sigma.ext hz (heq_of_eq (by simp [bookTwo, h1, h0])))
  rw [nhdsWithin_univ] at hnhds
  by_cases hp : p = 0
  · exfalso
    subst hp
    have hcont : Filter.Tendsto (fun t : ℝ => (![0, 0, 1 / 2] : Fin 3 → ℝ) + Pi.single 0 t)
        (𝓝[>] 0) (𝓝 ![0, 0, 1 / 2]) := by
      have : Continuous fun t : ℝ => (![0, 0, 1 / 2] : Fin 3 → ℝ) + Pi.single 0 t :=
        continuous_const.add (continuous_single (A := fun _ : Fin 3 => ℝ) 0)
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨t, ⟨y, hy, hyt⟩, ht⟩ := ((hcont.eventually hnhds).and self_mem_nhdsWithin).exists
    have hdim : ((bookTwo a b c).label (φ y)).1 = 2 := by
      rw [hyt]
      show ((starDisc 2 (fun _ => 1)).strat.label
        (Fin.init ((![0, 0, 1 / 2] : Fin 3 → ℝ) + Pi.single 0 t))).1 + 1 = 2
      unfold starDisc
      have hne : Fin.init ((![0, 0, 1 / 2] : Fin 3 → ℝ) + Pi.single 0 t) ≠ 0 := fun h =>
        (ne_of_gt ht) (by simpa [Fin.init] using congrFun h 0)
      simp only [hne, if_false]
      rw [if_pos ⟨⟨0, Nat.two_pos⟩, t, ht, by ext i; fin_cases i <;> simp [Fin.init]⟩]
    rw [(hφ y hy).1] at hdim
    rw [hlab] at hdim
    change ((starDisc 0 ε).strat.label (Fin.init y)).1 + 1 = 2 at hdim
    unfold starDisc at hdim
    dsimp only at hdim
    split_ifs at hdim with h0 hr <;> first | exact hr.choose.elim0 | simp at hdim
  · have hhalf : (1 / 2 : ℝ) ∈ J := by
      simp only [unitIntervals, mem_insert_iff, mem_singleton_iff] at hJ
      rcases hJ with rfl | rfl | rfl | rfl <;> constructor <;> norm_num
    have hlet : ∀ α : Fin p, lab (StratifiedModel.starRayPoint p α) = ⟨2, a⟩ ∨
        lab (StratifiedModel.starRayPoint p α) = ⟨2, b⟩ := by
      intro α
      set θ : ℝ := 2 * Real.pi * ((α : ℕ) : ℝ) / p with hθ
      have hv : Fin.init (StratifiedModel.starRayPoint p α) =
          ![Real.cos θ / 2, Real.sin θ / 2] := by
        ext i; fin_cases i <;> rfl
      have hmem : StratifiedModel.starRayPoint p α ∈ (starCylinder p ε J).carrier := by
        refine ⟨?_, hhalf⟩
        rw [hv]
        show (Real.cos θ / 2) ^ 2 + (Real.sin θ / 2) ^ 2 < 1
        nlinarith [Real.sin_sq_add_cos_sq θ]
      have hne : (![Real.cos θ / 2, Real.sin θ / 2] : Fin 2 → ℝ) ≠ 0 := by
        intro h
        have h0 : Real.cos θ / 2 = 0 := by simpa using congrFun h 0
        have h1 : Real.sin θ / 2 = 0 := by simpa using congrFun h 1
        nlinarith [Real.sin_sq_add_cos_sq θ]
      have hl := (hφ _ hmem).1
      change (bookTwo a b c).label _ = lab _ at hl
      rw [← hl]
      refine hsheet _ ?_
      rw [hl, hlab]
      show ((starDisc p ε).strat.label (Fin.init (StratifiedModel.starRayPoint p α))).1 + 1 = 2
      rw [hv]
      unfold starDisc
      simp only [hne, if_false]
      rw [if_pos ⟨α, 1 / 2, by norm_num, by ext i; fin_cases i <;> simp [hθ] <;> ring⟩]
    simp only [StratifiedModel.starFoldWord, hp, if_false]
    refine ⟨_, rfl, fun l hl => ?_⟩
    have hl' : l ∈ (↑(List.ofFn fun α : Fin p => (lab (StratifiedModel.starRayPoint p α),
        -(ε α.castSucc.castSucc * ε (Fin.last p).castSucc))) :
        Cycle ((Σ _ : ℕ, ℕ) × ℤˣ)) := by
      split_ifs at hl
      · exact hl
      · exact Cycle.mem_reverse_iff.1 hl
    obtain ⟨α, rfl⟩ := List.mem_ofFn.1 (Cycle.mem_coe_iff.1 hl')
    exact hlet α

/-- One line labelled `d` on the vertical axis, in a bulk labelled `u`: no surface meets it. -/
def lineInBulk {L : ℕ → Type} (d : L 1) (u : L 3) :
    OrientedStratification L (Fin 3 → ℝ) (Fin 3 → ℝ) :=
  ⟨fun y => if Fin.init y = 0 then ⟨1, d⟩ else ⟨3, u⟩,
    (starCylinder 0 (fun _ => 1) (Ioo 0 1)).strat.orient⟩

/-- A line that no surface meets folds to its bulk label, and to no other word. -/
theorem isFolding_lineInBulk_iff {L : ℕ → Type} (d : L 1) (u : L 3) (x : Fin 3 → ℝ)
    (hx : Fin.init x = 0) (w : (Σ j, L j) ⊕ Cycle ((Σ j, L j) × ℤˣ)) :
    (lineInBulk d u).IsFolding 𝓘(ℝ, Fin 3 → ℝ) x w ↔ w = .inl ⟨3, u⟩ := by
  have hhalf : ∀ {J : Set ℝ}, J ∈ unitIntervals → (1 / 2 : ℝ) ∈ J := by
    intro J hJ
    simp only [unitIntervals, mem_insert_iff, mem_singleton_iff] at hJ
    rcases hJ with rfl | rfl | rfl | rfl <;> constructor <;> norm_num
  constructor
  · rintro ⟨-, X, ⟨p, ε, J, hJ, lab, hlab, rfl, rfl⟩, φ, -, -, -, -, hφ⟩
    have hmem : ∀ v : Fin 3 → ℝ, v 0 ^ 2 + v 1 ^ 2 < 1 → v 2 = 1 / 2 →
        v ∈ (starCylinder p ε J).carrier :=
      fun v h1 h2 => ⟨h1, show v (Fin.last 2) ∈ J by rw [show (Fin.last 2 : Fin 3) = 2 from rfl, h2]
                                                     exact hhalf hJ⟩
    have hpt := hmem ![1 / 2, 0, 1 / 2] (by norm_num) rfl
    have hl := (hφ _ hpt).1
    have hi : Fin.init (![1 / 2, 0, 1 / 2] : Fin 3 → ℝ) = ![1 / 2, 0] := by
      ext i; fin_cases i <;> rfl
    have hne : (![1 / 2, 0] : Fin 2 → ℝ) ≠ 0 := fun h => by
      have := congrFun h 0; norm_num at this
    have hdim := (congrArg Sigma.fst hl).trans (hlab _)
    change _ = ((starDisc p ε).strat.label (Fin.init ![1 / 2, 0, 1 / 2])).1 + 1 at hdim
    rw [hi] at hdim
    have hp : p = 0 := by
      by_contra hp
      have : ((starDisc p ε).strat.label ![1 / 2, 0]).1 = 1 := by
        unfold starDisc
        simp only [hne, if_false]
        rw [if_pos ⟨⟨0, Nat.pos_of_ne_zero hp⟩, 1 / 2, by norm_num,
          by ext i; fin_cases i <;> simp⟩]
      rw [this] at hdim
      simp only [lineInBulk] at hdim
      split_ifs at hdim <;> simp at hdim
    subst hp
    have : ((starDisc 0 ε).strat.label ![1 / 2, 0]).1 = 2 := by
      simp [starDisc]
    rw [this] at hdim
    simp only [StratifiedModel.starFoldWord, ↓reduceIte]
    refine congrArg Sum.inl ?_
    change (lineInBulk d u).label _ = lab _ at hl
    rw [← hl]
    simp only [lineInBulk] at hdim ⊢
    split_ifs at hdim ⊢
    · simp at hdim
    · rfl
  · rintro rfl
    refine ⟨by simp [lineInBulk, hx], ?_⟩
    let v : Fin 3 → ℝ := x - ![0, 0, 1 / 2]
    have hinit : ∀ y : Fin 3 → ℝ, Fin.init (y + v) = Fin.init y := by
      intro y
      have h0 : x 0 = 0 := congrFun hx 0
      have h1 : x 1 = 0 := congrFun hx 1
      ext i; fin_cases i <;> simp [v, Fin.init, h0, h1, Matrix.vecHead, Matrix.vecTail]
    obtain ⟨X, hX, rest⟩ := translatedChart
      (⟨(starCylinder 0 (fun _ => 1) (Ioo 0 1)).carrier, lineInBulk d u⟩ : StratifiedModel L 3)
      (lineInBulk d u) (starCylinder_carrier_isOpen 0 _) ![0, 0, 1 / 2] v
      (axis_mem_starCylinder 0 _) (fun y _ => by simp only [lineInBulk, hinit y])
      (fun y _ => by
        show ExteriorAlgebra.map _ ((starDisc 0 _).strat.orient (Fin.init (y + v))) * _ =
          ExteriorAlgebra.map _ ((starDisc 0 _).strat.orient (Fin.init y)) * _
        rw [hinit y])
    rw [Set.mem_singleton_iff] at hX
    subst hX
    rw [show (![0, 0, 1 / 2] : Fin 3 → ℝ) + v = x from add_sub_cancel _ _] at rest
    refine ⟨_, ⟨0, fun _ => 1, Ioo 0 1, by simp [unitIntervals], (lineInBulk d u).label,
      fun y => ?_, rfl, ?_⟩, rest⟩
    · show _ = ((starDisc 0 _).strat.label (Fin.init y)).1 + 1
      simp only [lineInBulk, starDisc]
      split_ifs with h1 h2 <;> first | rfl | exact (h2.choose.elim0)
    · have hne : Fin.init (![1 / 2, 0, 1 / 2] : Fin 3 → ℝ) ≠ 0 := fun h => by
        have := congrFun h 0; norm_num [Fin.init] at this
      simp only [StratifiedModel.starFoldWord, lineInBulk, if_neg hne, if_true]

/-- A line labelled `d` in a bulk labelled `u`, meeting no surface, is `D`-decorated exactly when
`f(d) = u`. -/
theorem isDecorated_lineInBulk_iff (D : DefectData₃.{0}) (d : D.D1) (u : D.D3) :
    D.IsDecorated 𝓘(ℝ, Fin 3 → ℝ) (lineInBulk (L := D.labels) d u) ↔ D.fold d = .inl u := by
  have key : D.fold d = .inl u ↔
      (Sum.inl ⟨3, u⟩ : (Σ j, D.labels j) ⊕ Cycle ((Σ j, D.labels j) × ℤˣ)) = D.foldLabels d := by
    rw [DefectData₃.foldLabels]
    rcases D.fold d with a | c
    · constructor
      · intro h; cases h; rfl
      · intro h
        exact congrArg Sum.inl (eq_of_heq (Sigma.mk.inj (Sum.inl_injective h)).2).symm
    · constructor <;> intro h <;> cases h
  constructor
  · intro h
    have h0 : (lineInBulk (L := D.labels) d u).label 0 = ⟨1, d⟩ := if_pos (by ext i; rfl)
    exact key.2 ((h.2.1 0 d _ h0).1 ((isFolding_lineInBulk_iff (L := D.labels) d u 0
      (by ext i; rfl) _).2 rfl))
  · intro h
    refine ⟨fun x _ a b c ha => ?_, fun x d' w hd => ?_, fun x y hy => ?_⟩
    · exfalso
      simp only [lineInBulk] at ha
      split_ifs at ha <;>
        · have h2 := congrArg Sigma.fst ha; dsimp only at h2; omega
    · simp only [lineInBulk] at hd
      split_ifs at hd with hx
      · obtain rfl := eq_of_heq (Sigma.mk.inj hd).2
        rw [isFolding_lineInBulk_iff (L := D.labels) d u x hx w, key.1 h]
      · have h2 := congrArg Sigma.fst hd; dsimp only at h2; omega
    · have h2 : ((lineInBulk (L := D.labels) d u).label y).1 =
          ((lineInBulk (L := D.labels) d u).label x).1 :=
        connectedComponentIn_subset {y | ((lineInBulk (L := D.labels) d u).label y).1 =
          ((lineInBulk (L := D.labels) d u).label x).1} x hy
      simp only [lineInBulk] at h2 ⊢
      split_ifs at h2 ⊢ <;> first | rfl | simp at h2

/-- For `p ≠ 0` the word of `starFoldWord p ε lab` lists the ray labels in the order in which the
loop `k ↦ (cos (σ 2πk/p), sin (σ 2πk/p), 1)/2` of sign `σ = ε_{p+1} ε_{p+2}` meets the rays (as
`starRayPoint`s), ray `α` signed `-ε_α ε_{p+1}`: the `k`-th letter is that of ray `r k`, the ray
through the `k`-th point of the loop.
Catalogue: qt-con-the-folding-map-m1-on-1-strata. -/
theorem starFoldWord_follows_loop {L : ℕ → Type} {p : ℕ} (hp : p ≠ 0) (ε : Fin (p + 2) → ℤˣ)
    (lab : (Fin 3 → ℝ) → Σ j, L j) :
    ∃ r : Fin p → Fin p, (∀ k, StratifiedModel.starRayPoint p (r k) =
      ![Real.cos ((((ε (Fin.last p).castSucc * ε (Fin.last (p + 1)) : ℤˣ) : ℤ) : ℝ) *
          (2 * Real.pi * k / p)) / 2,
        Real.sin ((((ε (Fin.last p).castSucc * ε (Fin.last (p + 1)) : ℤˣ) : ℤ) : ℝ) *
          (2 * Real.pi * k / p)) / 2, 1 / 2]) ∧
      StratifiedModel.starFoldWord p ε lab = .inr ↑(List.ofFn fun k =>
        (lab (StratifiedModel.starRayPoint p (r k)),
          -(ε (r k).castSucc.castSucc * ε (Fin.last p).castSucc))) := by
  have hp0 : 0 < p := Nat.pos_of_ne_zero hp
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp
  rcases Int.units_eq_one_or (ε (Fin.last p).castSucc * ε (Fin.last (p + 1))) with h | h
  · refine ⟨id, fun k => ?_, ?_⟩
    · simp [h, StratifiedModel.starRayPoint]
    · simp [StratifiedModel.starFoldWord, hp, h]
  · let r : Fin p → Fin p := fun k => ⟨(p - k) % p, Nat.mod_lt _ hp0⟩
    refine ⟨r, fun k => ?_, ?_⟩
    · have hang : Real.cos (2 * Real.pi * ((r k : ℕ) : ℝ) / p) =
            Real.cos (-(2 * Real.pi * k / p)) ∧
          Real.sin (2 * Real.pi * ((r k : ℕ) : ℝ) / p) = Real.sin (-(2 * Real.pi * k / p)) := by
        rcases Nat.eq_zero_or_pos (k : ℕ) with hk | hk
        · simp [r, hk]
        · have hrk : ((r k : ℕ) : ℝ) = p - k := by
            simp only [r]
            rw [Nat.mod_eq_of_lt (by omega), Nat.cast_sub k.is_lt.le]
          have hx : 2 * Real.pi * ((r k : ℕ) : ℝ) / p = -(2 * Real.pi * k / p) + 2 * Real.pi := by
            rw [hrk]; field_simp; ring
          rw [hx, Real.cos_add_two_pi, Real.sin_add_two_pi]
          exact ⟨rfl, rfl⟩
      rw [StratifiedModel.starRayPoint, hang.1, hang.2, h]
      simp
    · have hne : (-1 : ℤˣ) ≠ 1 := by decide
      simp only [StratifiedModel.starFoldWord, hp, if_false, h, if_neg hne]
      set f : Fin p → (Σ j, L j) × ℤˣ := fun α => (lab (StratifiedModel.starRayPoint p α),
        -(ε α.castSucc.castSucc * ε (Fin.last p).castSucc)) with hf
      show Sum.inr (↑(List.ofFn f) : Cycle ((Σ j, L j) × ℤˣ)).reverse =
        Sum.inr (↑(List.ofFn fun k => f (r k)) : Cycle ((Σ j, L j) × ℤˣ))
      congr 1
      rw [Cycle.reverse_coe, Cycle.coe_eq_coe]
      refine ⟨p - 1, List.ext_getElem (by simp) fun i h1 h2 => ?_⟩
      rw [List.getElem_rotate, List.getElem_reverse, List.getElem_ofFn, List.getElem_ofFn]
      congr 1
      ext
      have hip : i < p := by simpa using h2
      simp only [List.length_reverse, List.length_ofFn, r]
      rcases Nat.eq_zero_or_pos i with hi | hi
      · subst hi
        rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega), Nat.sub_zero, Nat.mod_self]
        omega
      · rw [show i + (p - 1) = (i - 1) + p by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega

/-- One direction of `isSourceTarget_reverse_iff`: a wall chart of `s'` from the wall `(a, c, b)`,
composed with the reflection of the first two coordinates, is a wall chart of `s` from the wall
`(a, b, c)` (the reflection keeps the bulk orientation `e₀ ∧ ⋯`, negates the wall orientation
`e₁ ∧ ⋯` and swaps the two sides `y₀ < 0`, `y₀ > 0`).
Catalogue: qt-con-the-source-target-map-m2-on-2-strata. -/
theorem isSourceTarget_of_reflect {L : ℕ → Type*} {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) {n : ℕ} (s s' : OrientedStratification L E M)
    (hl : s'.label = s.label)
    (ho : ∀ y, s'.orient y = if (s.label y).1 = n + 1 then -s.orient y else s.orient y)
    (x : M) (a : L (n + 1)) (b c : L (n + 2)) (h : s'.IsSourceTarget I x a c b) :
    s.IsSourceTarget I x a b c := by
  obtain ⟨hx, X, hX, φ, -, hinj, hemb, hnhds, hφ⟩ := h
  rw [Set.mem_singleton_iff] at hX
  subst hX
  have hcar : ∀ b' c' : L (n + 1 + 1), (StratifiedModel.wall (n + 1) a b' c').carrier = univ :=
    fun _ _ => rfl
  simp only [hcar] at hinj hemb hnhds hφ
  let f : (Fin (n + 1 + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1 + 1) → ℝ) :=
    LinearMap.pi fun i => if (i : ℕ) < 2 then -LinearMap.proj i else LinearMap.proj i
  have hf : ∀ y i, f y i = if (i : ℕ) < 2 then -y i else y i := by
    intro y i
    simp only [f, LinearMap.pi_apply]
    split_ifs <;> simp
  have hinv : Function.Involutive f := fun y => funext fun i => by
    rw [hf, hf]
    split_ifs <;> simp
  let R := (LinearEquiv.ofInvolutive f hinv).toContinuousLinearEquiv
  have hR : ∀ y i, R y i = if (i : ℕ) < 2 then -y i else y i := hf
  have hR0 : ∀ y, R y 0 = -y 0 := fun y => by rw [hR]; simp
  have hRe : ∀ k : Fin (n + 1 + 1), R (Pi.single k 1) =
      if (k : ℕ) < 2 then -Pi.single k 1 else Pi.single k 1 := by
    intro k
    funext j
    rw [hR]
    by_cases hjk : j = k
    · subst hjk
      split_ifs <;> simp
    · split_ifs <;> simp [hjk]
  have hlab : ∀ y, (StratifiedModel.wall (n + 1) a c b).strat.label (R y) =
      (StratifiedModel.wall (n + 1) a b c).strat.label y := by
    intro y
    simp only [StratifiedModel.wall, hR0]
    rcases lt_trichotomy (y 0) 0 with h | h | h
    · simp [h, not_lt.2 h.le, h.ne]
    · simp [h]
    · simp [h, not_lt.2 h.le, h.ne']
  have hwall : ExteriorAlgebra.map
      (R : (Fin (n + 1 + 1) → ℝ) →L[ℝ] (Fin (n + 1 + 1) → ℝ)).toLinearMap
      (ExteriorAlgebra.ιMulti ℝ (n + 1) fun i : Fin (n + 1) => Pi.single i.succ 1) =
      -ExteriorAlgebra.ιMulti ℝ (n + 1) fun i : Fin (n + 1) => Pi.single i.succ 1 := by
    rw [ExteriorAlgebra.map_apply_ιMulti, ExteriorAlgebra.ιMulti_succ_apply,
      ExteriorAlgebra.ιMulti_succ_apply]
    have h1 : Matrix.vecTail
        ((R : (Fin (n + 1 + 1) → ℝ) →L[ℝ] (Fin (n + 1 + 1) → ℝ)).toLinearMap ∘
          fun i : Fin (n + 1) => Pi.single i.succ 1) =
        Matrix.vecTail fun i : Fin (n + 1) => (Pi.single i.succ 1 : Fin (n + 1 + 1) → ℝ) := by
      funext i
      simp [Matrix.vecTail, hRe, Fin.val_succ]
    rw [h1]
    simp [hRe, neg_mul]
  have hbulk : ExteriorAlgebra.map
      (R : (Fin (n + 1 + 1) → ℝ) →L[ℝ] (Fin (n + 1 + 1) → ℝ)).toLinearMap
      (ExteriorAlgebra.ιMulti ℝ (n + 1 + 1) fun i : Fin (n + 1 + 1) => Pi.single i 1) =
      ExteriorAlgebra.ιMulti ℝ (n + 1 + 1) fun i : Fin (n + 1 + 1) => Pi.single i 1 := by
    rw [ExteriorAlgebra.map_apply_ιMulti]
    simp only [ExteriorAlgebra.ιMulti_succ_apply]
    have h1 : Matrix.vecTail (Matrix.vecTail
        ((R : (Fin (n + 1 + 1) → ℝ) →L[ℝ] (Fin (n + 1 + 1) → ℝ)).toLinearMap ∘
          fun i : Fin (n + 1 + 1) => Pi.single i 1)) =
        Matrix.vecTail (Matrix.vecTail
          fun i : Fin (n + 1 + 1) => (Pi.single i 1 : Fin (n + 1 + 1) → ℝ)) := by
      funext i
      simp [Matrix.vecTail, hRe, Fin.val_succ]
    rw [h1]
    simp [Matrix.vecTail, hRe]
  have hφe : Topology.IsEmbedding φ := hemb.comp (Homeomorph.Set.univ _).symm.isEmbedding
  refine ⟨by rw [← hl]; exact hx, _, rfl, φ ∘ R, mapsTo_univ _ _,
    ((injOn_univ.1 hinj).comp R.injective).injOn,
    (hφe.comp R.toHomeomorph.isEmbedding).comp Topology.IsEmbedding.subtypeVal, ?_,
    fun y _ => ?_⟩
  · rw [Set.image_comp, hcar, Set.image_univ_of_surjective R.surjective]
    exact hnhds
  simp only [hcar]
  obtain ⟨hly, ψ, hψe, hψs, hψi, c0, hc0, hor⟩ := hφ (R y) trivial
  have hly' : s.label (φ (R y)) = (StratifiedModel.wall (n + 1) a b c).strat.label y := by
    rw [← hl]; exact hly.trans (hlab y)
  have hD : mfderivWithin 𝓘(ℝ, Fin (n + 1 + 1) → ℝ) I (ψ ∘ R) univ y =
      (mfderivWithin 𝓘(ℝ, Fin (n + 1 + 1) → ℝ) I ψ univ (R y)).comp
        (R : (Fin (n + 1 + 1) → ℝ) →L[ℝ] (Fin (n + 1 + 1) → ℝ)) := by
    rw [mfderivWithin_comp y (hψs.mdifferentiableWithinAt (by simp)) R.mdifferentiableWithinAt
      (subset_univ _) (uniqueMDiffWithinAt_univ _), R.mfderivWithin_eq (uniqueMDiffWithinAt_univ _)]
    rfl
  refine ⟨hly', ψ ∘ R, ?_, ?_, ?_, c0, hc0, ?_⟩
  · refine hψe.comp_tendsto (R.continuous.continuousWithinAt.tendsto_nhdsWithin ?_)
    have hS : MapsTo R
        (univ ∩ {z | ((StratifiedModel.wall (n + 1) a b c).strat.label z).1 =
          ((StratifiedModel.wall (n + 1) a b c).strat.label y).1})
        (univ ∩ {z | ((StratifiedModel.wall (n + 1) a c b).strat.label z).1 =
          ((StratifiedModel.wall (n + 1) a c b).strat.label (R y)).1}) := by
      intro z hz
      refine ⟨trivial, ?_⟩
      change _ = _
      rw [hlab, hlab]
      exact hz.2
    have hyS : y ∈ univ ∩ {z | ((StratifiedModel.wall (n + 1) a b c).strat.label z).1 =
        ((StratifiedModel.wall (n + 1) a b c).strat.label y).1} := ⟨trivial, rfl⟩
    have hsub := (isPreconnected_connectedComponentIn.image _
      R.continuous.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem R (mem_connectedComponentIn hyS))
      ((image_mono (connectedComponentIn_subset _ _)).trans hS.image_subset)
    exact fun z hz => hsub (mem_image_of_mem R hz)
  · exact hψs.comp y
      (R : (Fin (n + 1 + 1) → ℝ) →L[ℝ] (Fin (n + 1 + 1) → ℝ)).contMDiffWithinAt
      (mapsTo_univ _ _)
  · rw [hD]
    exact hψi.comp R.injective
  · let D : (Fin (n + 1 + 1) → ℝ) →L[ℝ] E :=
      mfderivWithin 𝓘(ℝ, Fin (n + 1 + 1) → ℝ) I ψ univ (R y)
    have hD' : (mfderivWithin 𝓘(ℝ, Fin (n + 1 + 1) → ℝ) I (ψ ∘ R) univ y :
        (Fin (n + 1 + 1) → ℝ) →L[ℝ] E) =
        D.comp (R : (Fin (n + 1 + 1) → ℝ) →L[ℝ] (Fin (n + 1 + 1) → ℝ)) := hD
    change s.orient (φ (R y)) = c0 • ExteriorAlgebra.map
      (mfderivWithin 𝓘(ℝ, Fin (n + 1 + 1) → ℝ) I (ψ ∘ R) univ y :
        (Fin (n + 1 + 1) → ℝ) →L[ℝ] E).toLinearMap
      ((StratifiedModel.wall (n + 1) a b c).strat.orient y)
    have hmapeq : ∀ v, ExteriorAlgebra.map (D.comp
        (R : (Fin (n + 1 + 1) → ℝ) →L[ℝ] (Fin (n + 1 + 1) → ℝ))).toLinearMap v =
        ExteriorAlgebra.map D.toLinearMap (ExteriorAlgebra.map
          (R : (Fin (n + 1 + 1) → ℝ) →L[ℝ] (Fin (n + 1 + 1) → ℝ)).toLinearMap v) := fun v =>
      (DFunLike.congr_fun (ExteriorAlgebra.map_comp_map _ _) v).symm
    rw [hD']
    refine Eq.trans ?_ (congrArg (c0 • ·) (hmapeq _).symm)
    have ho' := ho (φ (R y))
    rw [hor, hly'] at ho'
    by_cases h0 : y 0 = 0
    · have hRy : R y 0 = 0 := by rw [hR0, h0, neg_zero]
      have hOy : (StratifiedModel.wall (n + 1) a b c).strat.orient y =
          ExteriorAlgebra.ιMulti ℝ (n + 1) fun i : Fin (n + 1) => Pi.single i.succ 1 := by
        simp only [StratifiedModel.wall]; rw [if_pos h0]
      have hORy : (StratifiedModel.wall (n + 1) a c b).strat.orient (R y) =
          ExteriorAlgebra.ιMulti ℝ (n + 1) fun i : Fin (n + 1) => Pi.single i.succ 1 := by
        simp only [StratifiedModel.wall]; rw [if_pos hRy]
      have hLy : ((StratifiedModel.wall (n + 1) a b c).strat.label y).1 = n + 1 := by
        simp [StratifiedModel.wall, h0]
      rw [hORy] at ho'
      rw [if_pos hLy] at ho'
      rw [hOy, hwall, map_neg]
      exact (neg_eq_iff_eq_neg.1 ho'.symm).trans (smul_neg _ _).symm
    · have hRy : R y 0 ≠ 0 := by rw [hR0]; exact neg_ne_zero.2 h0
      have hOy : (StratifiedModel.wall (n + 1) a b c).strat.orient y =
          ExteriorAlgebra.ιMulti ℝ (n + 1 + 1) fun i : Fin (n + 1 + 1) => Pi.single i 1 := by
        simp only [StratifiedModel.wall]; rw [if_neg h0]
      have hORy : (StratifiedModel.wall (n + 1) a c b).strat.orient (R y) =
          ExteriorAlgebra.ιMulti ℝ (n + 1 + 1) fun i : Fin (n + 1 + 1) => Pi.single i 1 := by
        simp only [StratifiedModel.wall]; rw [if_neg hRy]
      have hLy : ((StratifiedModel.wall (n + 1) a b c).strat.label y).1 ≠ n + 1 := by
        simp only [StratifiedModel.wall, if_neg h0]
        split_ifs <;> simp
      rw [hORy] at ho'
      rw [if_neg hLy] at ho'
      rw [hOy, hbulk]
      exact ho'.symm

/-- Reversing the orientation of the walls (the strata of dimension `n + 1`, all else kept) swaps
source and target: `m₂(S, -) = (γ, β)` read off wall charts.
Catalogue: qt-con-the-source-target-map-m2-on-2-strata. -/
theorem isSourceTarget_reverse_iff {L : ℕ → Type*} {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) {n : ℕ} (s s' : OrientedStratification L E M)
    (hl : s'.label = s.label)
    (ho : ∀ y, s'.orient y = if (s.label y).1 = n + 1 then -s.orient y else s.orient y)
    (x : M) (a : L (n + 1)) (b c : L (n + 2)) :
    s'.IsSourceTarget I x a c b ↔ s.IsSourceTarget I x a b c := by
  refine ⟨isSourceTarget_of_reflect I s s' hl ho x a b c,
    isSourceTarget_of_reflect I s' s hl.symm (fun y => ?_) x a c b⟩
  rw [ho y, hl]
  split_ifs <;> simp

/-- On the explicit wall `testWall a b c`, the arrow `e₀` followed by the wall's orientation
`e₁ ∧ e₂` at the origin is the bulk orientation `e₀ ∧ e₁ ∧ e₂` at `e₀`: the arrow-first frame
rule of the wall.
Catalogue: qt-con-the-source-target-map-m2-on-2-strata. -/
theorem testWall_arrow_mul_orient (a b c : ℕ) :
    ExteriorAlgebra.ι ℝ (Pi.single 0 1) * (testWall a b c).orient 0 =
      (testWall a b c).orient (Pi.single 0 1) := by
  simp [testWall, ExteriorAlgebra.ιMulti_succ_apply, Matrix.vecTail]

/-- Every `D²_{p,ε} × (0, 1)` with `p ≥ 1`, whatever its labels, has at its axis a word listing the
ray labels in the order in which the loop of sign `ε_{p+1} ε_{p+2}` meets the rays.
Catalogue: qt-con-the-folding-map-m1-on-1-strata. -/
theorem isFolding_starCylinder_follows_loop {L : ℕ → Type} {p : ℕ} (hp : p ≠ 0)
    (ε : Fin (p + 2) → ℤˣ) (lab : (Fin 3 → ℝ) → Σ j, L j)
    (hlab : ∀ y, (lab y).1 = ((starCylinder p ε (Ioo 0 1)).strat.label y).1) :
    ∃ r : Fin p → Fin p, (∀ k, StratifiedModel.starRayPoint p (r k) =
      ![Real.cos ((((ε (Fin.last p).castSucc * ε (Fin.last (p + 1)) : ℤˣ) : ℤ) : ℝ) *
          (2 * Real.pi * k / p)) / 2,
        Real.sin ((((ε (Fin.last p).castSucc * ε (Fin.last (p + 1)) : ℤˣ) : ℤ) : ℝ) *
          (2 * Real.pi * k / p)) / 2, 1 / 2]) ∧
      OrientedStratification.IsFolding 𝓘(ℝ, Fin 3 → ℝ)
        (⟨lab, (starCylinder p ε (Ioo 0 1)).strat.orient⟩ :
          OrientedStratification L (Fin 3 → ℝ) (Fin 3 → ℝ)) ![0, 0, 1 / 2]
        (.inr ↑(List.ofFn fun k => (lab (StratifiedModel.starRayPoint p (r k)),
          -(ε (r k).castSucc.castSucc * ε (Fin.last p).castSucc)))) := by
  obtain ⟨r, hr, hw⟩ := starFoldWord_follows_loop hp ε lab
  exact ⟨r, hr, hw ▸ isFolding_starCylinder p ε lab hlab⟩

/-- With each point labelled by its stratum a line has one word: `m₁` on strata is a map. -/
theorem isFolding_byStrata_unique {L : ℕ → Type} {x : Fin 3 → ℝ}
    {w w' : (Σ _ : ℕ, Set (Fin 3 → ℝ)) ⊕ Cycle ((Σ _ : ℕ, Set (Fin 3 → ℝ)) × ℤˣ)}
    (s : OrientedStratification L (Fin 3 → ℝ) (Fin 3 → ℝ))
    (h : s.byStrata.IsFolding 𝓘(ℝ, Fin 3 → ℝ) x w)
    (h' : s.byStrata.IsFolding 𝓘(ℝ, Fin 3 → ℝ) x w') : w = w' :=
  h.unique (fun x y hy => by
    have h1 : y ∈ s.stratum x := hy
    have h2 : (s.label y).1 = (s.label x).1 :=
      connectedComponentIn_subset {y | (s.label y).1 = (s.label x).1} x h1
    refine Sigma.ext h2 (heq_of_eq ?_)
    show connectedComponentIn {z | (s.label z).1 = (s.label y).1} y =
      connectedComponentIn {z | (s.label z).1 = (s.label x).1} x
    rw [h2]
    exact (connectedComponentIn_eq h1).symm) h'

section Junction

open OrientedStratified OrientedStratified.Stratification
open OrientedStratified.Stratification.Book (InWedge sectorAt pageAt index rot onPage_iff OnPageAt
  dvd_index_sub)
open OrientedStratification (starCylinder_label_fst not_axis_of_onPage onPage_starRayPoint)

/-- The signs of a star of `p` rays with positive centre and bulk in which the letter of ray `α`
has the sign `σ α`. -/
def starSigns {p : ℕ} (σ : Fin p → ℤˣ) : Fin (p + 2) → ℤˣ :=
  fun i => if h : (i : ℕ) < p then -σ ⟨i, h⟩ else 1

open scoped Classical in
/-- The vertical axis, labelled `d` and oriented upwards, with `n + 1` half planes around it and the
bulk between them. Counterclockwise, half plane `α` is labelled `(a α).1` and the bulk after it
`u α`; the sign `(a α).2` is `+` if the orientation of the half plane, followed by the direction of
the positive loop around the axis, is positive. -/
def junction (D : DefectData₃.{0}) {n : ℕ} (d : D.D1) (a : Fin (n + 1) → D.D2 × ℤˣ)
    (u : Fin (n + 1) → D.D3) : OrientedStratification D.labels (Fin 3 → ℝ) (Fin 3 → ℝ) :=
  ⟨fun y => if h : ∃ α : Fin (n + 1), OnPage α y then ⟨2, (a h.choose).1⟩ else
      if h : ∃ α : Fin (n + 1), InWedge (n + 1) (sectorAt (n + 1) α) y then ⟨3, u h.choose⟩
      else ⟨1, d⟩,
    (starCylinder (n + 1) (starSigns fun α => (a α).2) (Ioo 0 1)).strat.orient⟩

variable {D : DefectData₃.{0}} {n : ℕ} {d : D.D1} {a : Fin (n + 1) → D.D2 × ℤˣ}
  {u : Fin (n + 1) → D.D3} {y : Fin 3 → ℝ}

/-- The label of a half plane. -/
theorem junction_page {α : Fin (n + 1)} (h : OnPage α y) :
    (junction D d a u).label y = ⟨2, (a α).1⟩ := by
  have hex : ∃ α : Fin (n + 1), OnPage α y := ⟨α, h⟩
  simp only [junction, dif_pos hex]
  rw [BookSpace.page_injective (y := WithLp.toLp 2 y) hex.choose_spec h]

/-- The label of the bulk after a half plane. -/
theorem junction_sector {m : ℤ} (h : InWedge (n + 1) (sectorAt (n + 1) m) y) :
    (junction D d a u).label y = ⟨3, u (index n.succ_pos m)⟩ := by
  have h1 : ¬ ∃ α : Fin (n + 1), OnPage α y := fun ⟨α, hα⟩ =>
    Book.not_onPageAt_of_inWedge h ((onPage_iff α y).1 hα)
  have h2 : InWedge (n + 1) (sectorAt (n + 1) (index n.succ_pos m : ℤ)) y := by
    have h3 := Book.inWedge_of_dvd (c := sectorAt (n + 1) m) (v := y) (dvd_index_sub n.succ_pos m)
    rw [← Book.sectorAt_eq] at h3
    exact ⟨h3 ▸ h.1, h3 ▸ h.2⟩
  have hex : ∃ α : Fin (n + 1), InWedge (n + 1) (sectorAt (n + 1) (α : ℤ)) y := ⟨_, h2⟩
  simp only [junction, dif_neg h1, dif_pos hex]
  have h4 := Book.index_congr n.succ_pos
    (Book.dvd_of_inWedge h2 hex.choose_spec (Book.sectorAt_eq (n + 1) _ _))
  rw [Book.index_natCast, Book.index_natCast] at h4
  rw [h4]

/-- The label of the line. -/
theorem junction_axis (h : y 0 = 0 ∧ y 1 = 0) : (junction D d a u).label y = ⟨1, d⟩ := by
  have h1 : ¬ ∃ α : Fin (n + 1), OnPage α y := fun ⟨α, hα⟩ => not_axis_of_onPage hα h
  have h2 : ¬ ∃ α : Fin (n + 1), InWedge (n + 1) (sectorAt (n + 1) (α : ℤ)) y :=
    fun ⟨α, hα⟩ => hα.off_axis h
  simp only [junction, dif_neg h1, dif_neg h2]

/-- Every point is on the axis, on a page or in a sector. -/
private theorem junction_cases (n : ℕ) (y : Fin 3 → ℝ) : (y 0 = 0 ∧ y 1 = 0) ∨
    (∃ α : Fin (n + 1), OnPage α y) ∨ ∃ m, InWedge (n + 1) (sectorAt (n + 1) m) y := by
  by_cases h : y 0 = 0 ∧ y 1 = 0
  · exact .inl h
  by_cases h' : ∃ m, OnPageAt (n + 1) m y
  · exact .inr (.inl ⟨_, h'.choose_spec.onPage n.succ_pos⟩)
  · exact .inr (.inr (Book.exists_sector n.succ_pos h (not_exists.1 h')))

private theorem junction_label_fst (ε : Fin (n + 1 + 2) → ℤˣ) (J : Set ℝ) (y : Fin 3 → ℝ) :
    ((junction D d a u).label y).1 = ((starCylinder (n + 1) ε J).strat.label y).1 := by
  rw [starCylinder_label_fst]
  rcases junction_cases n y with h | ⟨α, h⟩ | ⟨m, h⟩
  · rw [junction_axis h, if_pos h]
  · rw [junction_page h, if_neg (not_axis_of_onPage h), if_pos ⟨α, h⟩]
  · rw [junction_sector h, if_neg h.off_axis, if_neg fun ⟨α, hα⟩ =>
      Book.not_onPageAt_of_inWedge h ((onPage_iff α y).1 hα)]

private theorem junction_label_eq (x : Fin 3 → ℝ) (hy : y ∈ (junction D d a u).stratum x) :
    (junction D d a u).label y = (junction D d a u).label x := by
  let X := (junction D d a u).stratum x
  let _ : TopologicalSpace (Σ j, D.labels j) := ⊥
  have : DiscreteTopology (Σ j, D.labels j) := ⟨rfl⟩
  have hdim : ∀ z ∈ X, ((junction D d a u).label z).1 = ((junction D d a u).label x).1 :=
    fun z hz => connectedComponentIn_subset {y | ((junction D d a u).label y).1 =
      ((junction D d a u).label x).1} x hz
  have hx : x ∈ X := mem_connectedComponentIn rfl
  have hc : ContinuousOn (junction D d a u).label X := by
    intro z hz
    refine tendsto_nhds_of_eventually_eq ?_
    rcases junction_cases n z with h | ⟨α, h⟩ | ⟨m, h⟩
    · filter_upwards [self_mem_nhdsWithin] with w hw
      have h1 := (hdim w hw).trans (hdim z hz).symm
      rw [junction_axis h] at h1 ⊢
      rcases junction_cases n w with h' | ⟨β, h'⟩ | ⟨m', h'⟩
      · exact junction_axis h'
      · rw [junction_page h'] at h1
        cases h1
      · rw [junction_sector h'] at h1
        cases h1
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        ((Book.isOpen_inWedge (n + 1) (pageAt (n + 1) α)).mem_nhds ((onPage_iff α z).1 h).1)]
        with w hw hwα
      have h1 := (hdim w hw).trans (hdim z hz).symm
      rw [junction_page h] at h1 ⊢
      rcases junction_cases n w with h' | ⟨β, h'⟩ | ⟨m', h'⟩
      · rw [junction_axis h'] at h1
        cases h1
      · exact junction_page ((onPage_iff α w).2
          (Book.onPageAt_congr_wedge hwα ((onPage_iff β w).1 h')))
      · rw [junction_sector h'] at h1
        cases h1
    · filter_upwards [nhdsWithin_le_nhds
        ((Book.isOpen_inWedge (n + 1) (sectorAt (n + 1) m)).mem_nhds h)] with w hw
      rw [junction_sector hw, junction_sector h]
  exact isPreconnected_connectedComponentIn.constant hc hy hx

private theorem index_sub_one (α : Fin (n + 1)) : index n.succ_pos ((α : ℤ) - 1) = α - 1 := by
  rw [← Book.index_natCast n.succ_pos (α - 1)]
  refine Book.index_congr n.succ_pos ?_
  rw [Fin.coe_sub_one]
  split_ifs with h
  · exact ⟨-1, by simp [h]; ring⟩
  · have := Fin.pos_iff_ne_zero.2 h
    have h1 : 1 ≤ (α : ℕ) := this
    simp [Nat.cast_sub h1]

/-- The source and the target of a half plane are the bulks before and behind it, in the direction
of its sign. -/
theorem junction_isSourceTarget_iff {α : Fin (n + 1)} (h : OnPage α y) {b c : D.D3} :
    (junction D d a u).IsSourceTarget (n := 2) 𝓘(ℝ, Fin 3 → ℝ) y (a α).1 b c ↔
      if (a α).2 = 1 then b = u (α - 1) ∧ c = u α else b = u α ∧ c = u (α - 1) := by
  suffices h1 : ∀ b c : D.D3,
      (if (a α).2 = 1 then b = u (α - 1) ∧ c = u α else b = u α ∧ c = u (α - 1)) →
      (junction D d a u).IsSourceTarget (n := 2) 𝓘(ℝ, Fin 3 → ℝ) y (a α).1 b c by
    refine ⟨fun h2 => ?_, h1 b c⟩
    split_ifs at h1 ⊢
    exacts [h2.eq_and_eq (h1 _ _ ⟨rfl, rfl⟩), h2.eq_and_eq (h1 _ _ ⟨rfl, rfl⟩)]
  intro b c h1
  refine OrientedStratification.isSourceTarget_page (L := D.labels) h (τ := (a α).2)
    (by simp [starSigns, Fin.is_le]) ?_ (junction_label_fst _ _)
  have hα : pageAt (n + 1) (α : ℤ) = pageAngle α := by simp [pageAt, pageAngle]
  filter_upwards [(Book.isOpen_inWedge (n + 1) (pageAt (n + 1) α)).mem_nhds
    ((onPage_iff α y).1 h).1] with z hz
  rw [← hα]
  have h2 : (rot (pageAt (n + 1) α) z).im < 0 → (junction D d a u).label z = ⟨3, u (α - 1)⟩ :=
    fun h => by rw [junction_sector (Book.inWedge_prev hz h), index_sub_one]
  have h3 : 0 < (rot (pageAt (n + 1) α) z).im → (junction D d a u).label z = ⟨3, u α⟩ :=
    fun h => by rw [junction_sector (Book.inWedge_next hz h), Book.index_natCast]
  refine ⟨fun h0 => ?_, fun h0 => ?_, fun h0 => ?_⟩
  · have h4 : OnPage α z := (onPage_iff α z).2 ⟨hz, h0⟩
    exact ⟨h4, junction_page h4⟩
  · rcases Int.units_eq_one_or (a α).2 with h4 | h4 <;>
      simp [h4, SignedModel.sign] at h0 h1 <;> rw [h1.1]
    exacts [h2 h0, h3 h0]
  · rcases Int.units_eq_one_or (a α).2 with h4 | h4 <;>
      simp [h4, SignedModel.sign] at h0 h1 <;> rw [h1.2]
    exacts [h3 h0, h2 h0]

/-- `m₁` on the axis of a star cylinder whose labels do not change along the vertical lines. -/
theorem isFolding_axis {L : ℕ → Type} {p : ℕ} {ε : Fin (p + 2) → ℤˣ} {lab : (Fin 3 → ℝ) → Σ j, L j}
    (hlab : ∀ y, (lab y).1 = ((starCylinder p ε (Ioo 0 1)).strat.label y).1)
    (hvert : ∀ y z : Fin 3 → ℝ, y 0 = z 0 → y 1 = z 1 → lab y = lab z) (hy : y 0 = 0 ∧ y 1 = 0) :
    OrientedStratification.IsFolding 𝓘(ℝ, Fin 3 → ℝ)
      (⟨lab, (starCylinder p ε (Ioo 0 1)).strat.orient⟩ :
        OrientedStratification L (Fin 3 → ℝ) (Fin 3 → ℝ)) y
      (StratifiedModel.starFoldWord p ε lab) := by
  refine ⟨?_, ?_⟩
  · show (lab y).1 = 1
    rw [hlab, starCylinder_label_fst, if_pos hy]
  let v : Fin 3 → ℝ := y - ![0, 0, 1 / 2]
  have h0 : ∀ z : Fin 3 → ℝ, (z + v) 0 = z 0 := fun z => by simp [v, Matrix.vecHead, hy.1]
  have h1 : ∀ z : Fin 3 → ℝ, (z + v) 1 = z 1 := fun z => by
    simp [v, Matrix.vecHead, Matrix.vecTail, hy.2]
  have hinit : ∀ z : Fin 3 → ℝ, Fin.init (z + v) = Fin.init z := fun z => by
    ext i
    fin_cases i
    exacts [h0 z, h1 z]
  obtain ⟨X, hX, rest⟩ := translatedChart
    (⟨(starCylinder p ε (Ioo 0 1)).carrier, lab, (starCylinder p ε (Ioo 0 1)).strat.orient⟩ :
      StratifiedModel L 3) ⟨lab, (starCylinder p ε (Ioo 0 1)).strat.orient⟩
    (starCylinder_carrier_isOpen _ ε) ![0, 0, 1 / 2] v (axis_mem_starCylinder _ ε)
    (fun z _ => hvert _ _ (h0 z) (h1 z)) fun z _ => by
      show ExteriorAlgebra.map _ ((starDisc _ ε).strat.orient (Fin.init (z + v))) * _ =
        ExteriorAlgebra.map _ ((starDisc _ ε).strat.orient (Fin.init z)) * _
      rw [hinit z]
  rw [Set.mem_singleton_iff] at hX
  subst hX
  rw [show (![0, 0, 1 / 2] : Fin 3 → ℝ) + v = y from add_sub_cancel _ _] at rest
  exact ⟨_, ⟨p, ε, Ioo 0 1, by simp [unitIntervals], lab, hlab, rfl, rfl⟩, rest⟩

private theorem junction_vertical {y z : Fin 3 → ℝ} (h0 : y 0 = z 0) (h1 : y 1 = z 1) :
    (junction D d a u).label y = (junction D d a u).label z := by
  rcases junction_cases n z with h | ⟨α, h⟩ | ⟨m, h⟩
  · rw [junction_axis h, junction_axis ⟨h0.trans h.1, h1.trans h.2⟩]
  · rw [junction_page h]
    obtain ⟨r, hr, h2, h3⟩ := h
    exact junction_page ⟨r, hr, h0.trans h2, h1.trans h3⟩
  · rw [junction_sector h]
    refine junction_sector ?_
    simpa only [InWedge, rot, h0, h1] using h

/-- The word of the axis lists the half planes with their signs, and it has no other word. -/
theorem junction_isFolding_iff (hy : y 0 = 0 ∧ y 1 = 0)
    (w : (Σ j, D.labels j) ⊕ Cycle ((Σ j, D.labels j) × ℤˣ)) :
    (junction D d a u).IsFolding 𝓘(ℝ, Fin 3 → ℝ) y w ↔
      w = .inr ↑(List.ofFn fun α => ((⟨2, (a α).1⟩, (a α).2) : (Σ j, D.labels j) × ℤˣ)) := by
  have h := isFolding_axis (L := D.labels) (lab := (junction D d a u).label)
    (junction_label_fst (starSigns fun α => (a α).2) _)
    (fun y z => junction_vertical) hy
  have h' : StratifiedModel.starFoldWord (n + 1) (starSigns fun α => (a α).2)
      (junction D d a u).label =
        .inr ↑(List.ofFn fun α => ((⟨2, (a α).1⟩, (a α).2) : (Σ j, D.labels j) × ℤˣ)) := by
    simp [StratifiedModel.starFoldWord, junction_page (onPage_starRayPoint _), starSigns]
  rw [h'] at h
  exact ⟨fun h'' => h''.unique (fun x _ => junction_label_eq x) h, fun h'' => h'' ▸ h⟩

/-- The half planes around the axis are strata. -/
theorem junction_stratum {α : Fin (n + 1)} (h : OnPage α y) :
    (junction D d a u).stratum y = {z | OnPage α z} := by
  have hdim : ∀ z, OnPage α z → ((junction D d a u).label z).1 = ((junction D d a u).label y).1 :=
    fun z hz => by rw [junction_page hz, junction_page h]
  refine Subset.antisymm (fun z hz => ?_) ?_
  · have hK : ∀ w ∈ (junction D d a u).stratum y, ∃ β : Fin (n + 1), OnPage β w := fun w hw => by
      have h1 : ((junction D d a u).label w).1 = ((junction D d a u).label y).1 :=
        connectedComponentIn_subset {z | ((junction D d a u).label z).1 =
          ((junction D d a u).label y).1} y hw
      rw [junction_page h] at h1
      rcases junction_cases n w with h' | h' | ⟨m, h'⟩
      · rw [junction_axis h'] at h1
        cases h1
      · exact h'
      · rw [junction_sector h'] at h1
        cases h1
    have hc : _root_.IsPreconnected ((junction D d a u).stratum y) :=
      isPreconnected_connectedComponentIn
    have h1 := Book.subset_inWedge (c := 0) (k := α) hc (mem_connectedComponentIn rfl)
      (by rw [zero_add]; exact ((onPage_iff α y).1 h).1) (fun w hw => by
        obtain ⟨β, hβ⟩ := hK w hw
        exact ⟨β, by rw [zero_add]; exact ((onPage_iff β w).1 hβ).1⟩) z hz
    rw [zero_add] at h1
    obtain ⟨β, hβ⟩ := hK z hz
    exact (onPage_iff α z).2 (Book.onPageAt_congr_wedge h1 ((onPage_iff β z).1 hβ))
  · refine IsPreconnected.subset_connectedComponentIn (Convex.isPreconnected ?_) h hdim
    rintro z ⟨r, hr, h0, h1⟩ z' ⟨r', hr', h0', h1'⟩ b c hb hc hbc
    refine ⟨_, convex_Ioi (0 : ℝ) hr hr' hb hc hbc, ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h0, h0']
      ring
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1, h1']
      ring

/-- `m₁` on strata: the word of the axis lists the half planes themselves, counterclockwise. -/
theorem junction_isFolding_byStrata_iff (hy : y 0 = 0 ∧ y 1 = 0)
    (w : (Σ _ : ℕ, Set (Fin 3 → ℝ)) ⊕ Cycle ((Σ _ : ℕ, Set (Fin 3 → ℝ)) × ℤˣ)) :
    (junction D d a u).byStrata.IsFolding 𝓘(ℝ, Fin 3 → ℝ) y w ↔ w = .inr ↑(List.ofFn fun α =>
      ((⟨2, {z | OnPage α z}⟩, (a α).2) : (Σ _ : ℕ, Set (Fin 3 → ℝ)) × ℤˣ)) := by
  have hvert : ∀ y z : Fin 3 → ℝ, y 0 = z 0 → y 1 = z 1 →
      (junction D d a u).byStrata.label y = (junction D d a u).byStrata.label z := by
    intro y z h0 h1
    have h2 := junction_vertical (D := D) (d := d) (a := a) (u := u) h0 h1
    have h3 : z ∈ (junction D d a u).stratum y := by
      refine (convex_segment y z).isPreconnected.subset_connectedComponentIn
        (left_mem_segment ℝ y z) (fun w hw => ?_) (right_mem_segment ℝ y z)
      obtain ⟨b, c, -, -, hbc, rfl⟩ := hw
      refine congrArg Sigma.fst (junction_vertical ?_ ?_)
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← h0, ← add_mul, hbc, one_mul]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← h1, ← add_mul, hbc, one_mul]
    have h4 : ((junction D d a u).label y).1 = ((junction D d a u).label z).1 := by rw [h2]
    refine Sigma.ext h4 (heq_of_eq ?_)
    show connectedComponentIn {w | _ = ((junction D d a u).label y).1} y =
      connectedComponentIn {w | _ = ((junction D d a u).label z).1} z
    rw [← h2]
    exact connectedComponentIn_eq h3
  have h := isFolding_axis (L := fun _ => Set (Fin 3 → ℝ))
    (lab := (junction D d a u).byStrata.label) (junction_label_fst (starSigns fun α => (a α).2) _)
    hvert hy
  have hray : ∀ α : Fin (n + 1), (junction D d a u).byStrata.label
      (StratifiedModel.starRayPoint (n + 1) α) = ⟨2, {z | OnPage α z}⟩ := fun α => by
    have h1 := onPage_starRayPoint α
    exact Sigma.ext (show ((junction D d a u).label _).1 = 2 by rw [junction_page h1])
      (heq_of_eq (junction_stratum h1))
  have h' : StratifiedModel.starFoldWord (n + 1) (starSigns fun α => (a α).2)
      (junction D d a u).byStrata.label = .inr ↑(List.ofFn fun α =>
        ((⟨2, {z | OnPage α z}⟩, (a α).2) : (Σ _ : ℕ, Set (Fin 3 → ℝ)) × ℤˣ)) := by
    simp [StratifiedModel.starFoldWord, hray, starSigns]
  rw [h'] at h
  exact ⟨fun h'' => isFolding_byStrata_unique _ h'' h, fun h'' => h'' ▸ h⟩

/-- Half planes around a line are decorated exactly when `f(d)` is their cyclic word and each has
the bulks on its two sides as source and target, in the direction of its sign. -/
theorem isDecorated_junction_iff : D.IsDecorated 𝓘(ℝ, Fin 3 → ℝ) (junction D d a u) ↔
    D.fold d = .inr ↑(List.ofFn a) ∧ ∀ α,
      DefectData₃.signedEnd D.source D.target (a α) = u (α - 1) ∧
      DefectData₃.signedEnd D.target D.source (a α) = u α := by
  have key : D.fold d = .inr ↑(List.ofFn a) ↔ (.inr ↑(List.ofFn fun α =>
      ((⟨2, (a α).1⟩, (a α).2) : (Σ j, D.labels j) × ℤˣ))) = D.foldLabels d := by
    have hinj : Function.Injective fun b : D.D2 × ℤˣ =>
        ((⟨2, b.1⟩, b.2) : (Σ j, D.labels j) × ℤˣ) :=
      fun b b' h => Prod.ext (eq_of_heq (Sigma.mk.inj (Prod.mk.inj h).1).2) (Prod.mk.inj h).2
    have hw : (↑(List.ofFn fun α => ((⟨2, (a α).1⟩, (a α).2) : (Σ j, D.labels j) × ℤˣ)) : Cycle _) =
        Cycle.map (fun b : D.D2 × ℤˣ => ((⟨2, b.1⟩, b.2) : (Σ j, D.labels j) × ℤˣ))
          ↑(List.ofFn a) := by
      rw [Cycle.map_coe, List.map_ofFn]
      rfl
    rw [hw, DefectData₃.foldLabels]
    rcases D.fold d with b | c
    · constructor <;> intro h <;> cases h
    · exact ⟨fun h => by rw [Sum.inr_injective h]; rfl,
        fun h => congrArg _ (Cycle.map_injective hinj (Sum.inr_injective h)).symm⟩
  have hpage : ∀ α : Fin (n + 1), ∃ y, OnPage α y := fun α =>
    ⟨![Real.cos (pageAngle α), Real.sin (pageAngle α), 0], 1, one_pos, by simp, by simp⟩
  constructor
  · intro h
    refine ⟨key.2 ((h.2.1 0 d _ (junction_axis ⟨rfl, rfl⟩)).1
      ((junction_isFolding_iff ⟨rfl, rfl⟩ _).2 rfl)), fun α => ?_⟩
    obtain ⟨y, hy⟩ := hpage α
    have h1 := (junction_isSourceTarget_iff hy).1 ((h.1 y (by
      simp [ModelWithCorners.interior_eq_univ]) _ _ _ (junction_page hy)).2 ⟨rfl, rfl⟩)
    rw [DefectData₃.signedEnd, DefectData₃.signedEnd]
    split_ifs at h1 ⊢
    exacts [h1, h1.symm]
  · rintro ⟨h, h'⟩
    refine ⟨fun x _ b c c' hb => ?_, fun x d' w hd => ?_, fun x y => junction_label_eq x⟩
    · rcases junction_cases n x with hx | ⟨α, hx⟩ | ⟨m, hx⟩
      · rw [junction_axis hx] at hb
        cases hb
      · rw [junction_page hx] at hb
        obtain rfl : (a α).1 = b := eq_of_heq (Sigma.mk.inj hb).2
        rw [junction_isSourceTarget_iff hx]
        have h1 := h' α
        rw [DefectData₃.signedEnd, DefectData₃.signedEnd] at h1
        split_ifs at h1 ⊢ <;> rw [h1.1, h1.2]
      · rw [junction_sector hx] at hb
        cases hb
    · rcases junction_cases n x with hx | ⟨α, hx⟩ | ⟨m, hx⟩
      · rw [junction_axis hx] at hd
        obtain rfl : d = d' := eq_of_heq (Sigma.mk.inj hd).2
        rw [junction_isFolding_iff hx, key.1 h]
      · rw [junction_page hx] at hd
        cases hd
      · rw [junction_sector hx] at hd
        cases hd

/-- Every line label with surfaces in its word labels the axis of a decorated junction. -/
theorem exists_isDecorated_junction (D : DefectData₃.{0}) (d : D.D1) (c : Cycle (D.D2 × ℤˣ))
    (h : D.fold d = .inr c) : ∃ (n : ℕ) (a : Fin (n + 1) → D.D2 × ℤˣ) (u : Fin (n + 1) → D.D3),
      D.IsDecorated 𝓘(ℝ, Fin 3 → ℝ) (junction D d a u) := by
  obtain ⟨hne, hc⟩ := D.fold_chain d c h
  induction c using Quotient.inductionOn' with | h l => ?_
  obtain _ | ⟨b, l⟩ := l
  · exact absurd rfl hne
  refine ⟨l.length, (b :: l).get, fun α => DefectData₃.signedEnd D.target D.source ((b :: l).get α),
    isDecorated_junction_iff.2 ⟨h.trans (by rw [List.ofFn_get]; rfl), fun α => ⟨?_, rfl⟩⟩⟩
  have h1 := (Cycle.chain_ne_nil _ (List.cons_ne_nil b l)).1 hc
  rw [List.isChain_iff_getElem] at h1
  refine (h1 α (by simpa using Nat.lt_succ_iff.1 α.2)).trans (congrArg _ ?_)
  obtain rfl | ⟨k, rfl⟩ := α.eq_zero_or_eq_succ
  · simp [List.getLast_eq_getElem]
  · simp [Fin.coe_sub_one]

/-- Half planes labelled by elements of a group meet in a decorated line exactly when their signed
product around the line is `1`. -/
theorem exists_isDecorated_junction_groupData_iff {G : Type} [Group G] {n : ℕ}
    (a : Fin (n + 1) → G × ℤˣ) : (∃ d, (groupData G).IsDecorated 𝓘(ℝ, Fin 3 → ℝ)
      (junction (groupData G) d a fun _ => ())) ↔ signedProd (List.ofFn a) = 1 := by
  refine ⟨fun ⟨d, h⟩ => ?_, fun h => ⟨⟨↑(List.ofFn a), by simp, _, rfl, h⟩, ?_⟩⟩
  · exact groupData_line_prod d _ (Sum.inr_injective (isDecorated_junction_iff.1 h).1).symm
  · exact isDecorated_junction_iff.2 ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩

end Junction

end GrayCategorySanity
