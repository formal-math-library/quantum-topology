import Canon.AlgebraicTopology.Spectrum.Diagram.AbsoluteStable.Generating.KTensorHomeo

open CategoryTheory Set Metric Topology PointedTop

noncomputable section

universe u

namespace FiniteCWProd

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [CWComplex (univ : Set X)] [CWComplex (univ : Set Y)]

variable (X Y) in
/-- The cells of dimension `k` of the product CW complex `X × Y`: pairs of a cell of `X` and a cell
of `Y` whose dimensions add up to `k`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13), which uses the finite CW complexes and their products.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
abbrev prodCell (k : ℕ) : Type u :=
  {p : (Σ m, RelCWComplex.cell (univ : Set X) m) × (Σ n, RelCWComplex.cell (univ : Set Y) n) //
    p.1.1 + p.2.1 = k}

/-- The splitting `ℝᵏ ≅ ℝᵐ × ℝⁿ` of the coordinates of a product cell of dimension `k = m + n`
(first `m` coordinates, last `n`): an isometry for the sup norms.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def split {k : ℕ} (c : prodCell X Y k) : (Fin k → ℝ) ≃ᵢ (Fin c.1.1.1 → ℝ) × (Fin c.1.2.1 → ℝ) :=
  (Fin.appendIsometryOfEq c.2).symm

/-- The splitting sends `0` to `0`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem split_zero {k : ℕ} (c : prodCell X Y k) : split c 0 = 0 := by
  simp only [split, Fin.appendIsometryOfEq_symm_apply]
  rfl

/-- The splitting carries the unit ball of `ℝᵏ` onto the product of the unit balls.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem split_preimage_ball {k : ℕ} (c : prodCell X Y k) :
    split c ⁻¹' (ball 0 1 ×ˢ ball 0 1) = ball 0 1 := by
  rw [ball_prod_same, Prod.mk_zero_zero, IsometryEquiv.preimage_ball,
    (split c).symm_apply_eq.2 (split_zero c).symm]

/-- The splitting carries the closed unit ball of `ℝᵏ` onto the product of the closed unit balls.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem split_preimage_closedBall {k : ℕ} (c : prodCell X Y k) :
    split c ⁻¹' (closedBall 0 1 ×ˢ closedBall 0 1) = closedBall 0 1 := by
  rw [closedBall_prod_same, Prod.mk_zero_zero, IsometryEquiv.preimage_closedBall,
    (split c).symm_apply_eq.2 (split_zero c).symm]

/-- The splitting carries the unit sphere of `ℝᵏ` onto `S × D ∪ D × S` (sphere `S`, closed ball
`D`).

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem split_preimage_sphere {k : ℕ} (c : prodCell X Y k) :
    split c ⁻¹' (sphere 0 1 ×ˢ closedBall 0 1 ∪ closedBall 0 1 ×ˢ sphere 0 1) = sphere 0 1 := by
  have h := sphere_prod ((0 : Fin c.1.1.1 → ℝ), (0 : Fin c.1.2.1 → ℝ)) 1
  dsimp only at h
  rw [Prod.mk_zero_zero] at h
  rw [← h, IsometryEquiv.preimage_sphere, (split c).symm_apply_eq.2 (split_zero c).symm]

/-- The characteristic map of the product cell `e × f`: `x ↦ (φ_e(x'), φ_f(x''))` where
`x = (x', x'')` is split by `split`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13), which uses the finite CW complexes and their products.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def prodMap (k : ℕ) (c : prodCell X Y k) : PartialEquiv (Fin k → ℝ) (X × Y) :=
  (split c).toEquiv.toPartialEquiv.trans
    ((RelCWComplex.map c.1.1.1 c.1.1.2).prod (RelCWComplex.map c.1.2.1 c.1.2.2))

/-- The product characteristic map, pointwise.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem prodMap_apply (k : ℕ) (c : prodCell X Y k) (x : Fin k → ℝ) :
    prodMap k c x = (RelCWComplex.map c.1.1.1 c.1.1.2 (split c x).1,
      RelCWComplex.map c.1.2.1 c.1.2.2 (split c x).2) := rfl

/-- The product characteristic map carries `split⁻¹(s × t)` onto `φ_e(s) × φ_f(t)`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem prodMap_image (k : ℕ) (c : prodCell X Y k) (s : Set (Fin c.1.1.1 → ℝ))
    (t : Set (Fin c.1.2.1 → ℝ)) :
    prodMap k c '' (split c ⁻¹' (s ×ˢ t)) =
      (RelCWComplex.map c.1.1.1 c.1.1.2 '' s) ×ˢ (RelCWComplex.map c.1.2.1 c.1.2.2 '' t) := by
  rw [prod_image_image_eq]
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨split c x, hx, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    refine ⟨(split c).symm q, ?_, ?_⟩
    · show split c ((split c).symm q) ∈ s ×ˢ t
      rw [(split c).apply_symm_apply]
      exact hq
    · rw [prodMap_apply, (split c).apply_symm_apply]

/-- The open product cell is the product of the open cells.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem prodMap_image_ball (k : ℕ) (c : prodCell X Y k) :
    prodMap k c '' ball 0 1 =
      RelCWComplex.openCell (C := (univ : Set X)) c.1.1.1 c.1.1.2 ×ˢ
        RelCWComplex.openCell (C := (univ : Set Y)) c.1.2.1 c.1.2.2 := by
  rw [← split_preimage_ball c, prodMap_image]
  rfl

/-- The closed product cell is the product of the closed cells.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem prodMap_image_closedBall (k : ℕ) (c : prodCell X Y k) :
    prodMap k c '' closedBall 0 1 =
      RelCWComplex.closedCell (C := (univ : Set X)) c.1.1.1 c.1.1.2 ×ˢ
        RelCWComplex.closedCell (C := (univ : Set Y)) c.1.2.1 c.1.2.2 := by
  rw [← split_preimage_closedBall c, prodMap_image]
  rfl

/-- The product characteristic maps have the unit ball as source.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem prodMap_source (k : ℕ) (c : prodCell X Y k) : (prodMap k c).source = ball 0 1 := by
  rw [prodMap, PartialEquiv.trans_source, PartialEquiv.prod_source, RelCWComplex.source_eq,
    RelCWComplex.source_eq, Equiv.toPartialEquiv_source, univ_inter]
  exact split_preimage_ball c

/-- The product characteristic maps are continuous on the closed unit ball.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem prodMap_continuousOn (k : ℕ) (c : prodCell X Y k) :
    ContinuousOn (prodMap k c) (closedBall 0 1) := by
  have h := (RelCWComplex.continuousOn (C := (univ : Set X)) c.1.1.1 c.1.1.2).prodMap
    (RelCWComplex.continuousOn (C := (univ : Set Y)) c.1.2.1 c.1.2.2)
  refine h.comp (split c).continuous.continuousOn ?_
  intro x hx
  rw [← split_preimage_closedBall c] at hx
  exact hx

/-- The inverses of the product characteristic maps are continuous on their targets.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem prodMap_continuousOn_symm (k : ℕ) (c : prodCell X Y k) :
    ContinuousOn (prodMap k c).symm (prodMap k c).target := by
  have h := (RelCWComplex.continuousOn_symm (C := (univ : Set X)) c.1.1.1 c.1.1.2).prodMap
    (RelCWComplex.continuousOn_symm (C := (univ : Set Y)) c.1.2.1 c.1.2.2)
  refine ((split c).symm.continuous.comp_continuousOn h).mono ?_
  intro p hp
  rw [prodMap, PartialEquiv.trans_target, PartialEquiv.prod_target] at hp
  exact hp.1

/-- The open product cells are pairwise disjoint.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem prodMap_pairwiseDisjoint :
    (univ : Set (Σ k, prodCell X Y k)).PairwiseDisjoint
      (fun c => prodMap c.1 c.2 '' ball 0 1) := by
  rintro ⟨k, ⟨⟨⟨m, i⟩, ⟨n, j⟩⟩, hk⟩⟩ - ⟨k', ⟨⟨⟨m', i'⟩, ⟨n', j'⟩⟩, hk'⟩⟩ - hne
  subst hk hk'
  simp only [Function.onFun]
  rw [prodMap_image_ball, prodMap_image_ball, disjoint_prod]
  by_cases h1 : (⟨m, i⟩ : Σ m, RelCWComplex.cell (univ : Set X) m) = ⟨m', i'⟩
  · right
    refine RelCWComplex.disjoint_openCell_of_ne fun h2 => hne ?_
    cases h1
    cases h2
    rfl
  · left
    exact RelCWComplex.disjoint_openCell_of_ne h1

/-- The boundary of a product cell lies in the union of the closed product cells of lower
dimension.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem prodMap_mapsTo (k : ℕ) (c : prodCell X Y k) :
    MapsTo (prodMap k c) (sphere 0 1)
      (⋃ (l < k) (d : prodCell X Y l), prodMap l d '' closedBall 0 1) := by
  obtain ⟨⟨⟨m, i⟩, ⟨n, j⟩⟩, hk⟩ := c
  subst hk
  intro x hx
  rw [← split_preimage_sphere (⟨(⟨m, i⟩, ⟨n, j⟩), rfl⟩ : prodCell X Y (m + n))] at hx
  simp only [mem_iUnion, exists_prop]
  rcases hx with ⟨hy, hz⟩ | ⟨hy, hz⟩
  · obtain ⟨I, hI⟩ := CWComplex.mapsTo (C := (univ : Set X)) m i
    have := hI hy
    simp only [mem_iUnion, exists_prop] at this
    obtain ⟨m', hm', i', -, hmem⟩ := this
    refine ⟨m' + n, by omega, ⟨(⟨m', i'⟩, ⟨n, j⟩), rfl⟩, ?_⟩
    rw [prodMap_image_closedBall]
    exact ⟨hmem, mem_image_of_mem _ hz⟩
  · obtain ⟨I, hI⟩ := CWComplex.mapsTo (C := (univ : Set Y)) n j
    have := hI hz
    simp only [mem_iUnion, exists_prop] at this
    obtain ⟨n', hn', j', -, hmem⟩ := this
    refine ⟨m + n', by omega, ⟨(⟨m, i⟩, ⟨n', j'⟩), rfl⟩, ?_⟩
    rw [prodMap_image_closedBall]
    exact ⟨mem_image_of_mem _ hy, hmem⟩

/-- The closed product cells cover `X × Y`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem prodMap_union :
    ⋃ (k : ℕ) (c : prodCell X Y k), prodMap k c '' closedBall 0 1 = univ := by
  refine eq_univ_of_forall fun ⟨a, b⟩ => ?_
  have ha : a ∈ ⋃ (m : ℕ) (i : RelCWComplex.cell (univ : Set X) m),
      RelCWComplex.closedCell (C := (univ : Set X)) m i := by
    rw [CWComplex.union]
    exact mem_univ a
  have hb : b ∈ ⋃ (n : ℕ) (j : RelCWComplex.cell (univ : Set Y) n),
      RelCWComplex.closedCell (C := (univ : Set Y)) n j := by
    rw [CWComplex.union]
    exact mem_univ b
  simp only [mem_iUnion] at ha hb ⊢
  obtain ⟨m, i, ha⟩ := ha
  obtain ⟨n, j, hb⟩ := hb
  refine ⟨m + n, ⟨(⟨m, i⟩, ⟨n, j⟩), rfl⟩, ?_⟩
  rw [prodMap_image_closedBall]
  exact ⟨ha, hb⟩

variable [RelCWComplex.Finite (univ : Set X)] [RelCWComplex.Finite (univ : Set Y)]

/-- A product of finite CW complexes has no cells above the sum of the dimension bounds.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem prodCell_eventually_isEmpty :
    ∀ᶠ k in Filter.atTop, IsEmpty (prodCell X Y k) := by
  have hX := RelCWComplex.FiniteDimensional.eventually_isEmpty_cell (C := (univ : Set X))
    (D := ∅)
  have hY := RelCWComplex.FiniteDimensional.eventually_isEmpty_cell (C := (univ : Set Y))
    (D := ∅)
  rw [Filter.eventually_atTop] at hX hY ⊢
  obtain ⟨N, hN⟩ := hX
  obtain ⟨M, hM⟩ := hY
  refine ⟨N + M, fun k hk => ⟨fun ⟨⟨⟨m, i⟩, ⟨n, j⟩⟩, h⟩ => ?_⟩⟩
  by_cases hm : N ≤ m
  · exact (hN m hm).false i
  · exact (hM n (by simp only at h; omega)).false j

/-- A product of finite CW complexes has finitely many cells in each dimension.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem prodCell_finite (k : ℕ) : Finite (prodCell X Y k) := by
  have := RelCWComplex.finite_cells_of_finite (C := (univ : Set X))
  have := RelCWComplex.finite_cells_of_finite (C := (univ : Set Y))
  exact Subtype.finite

variable (X Y) in
/-- The product CW complex `X × Y` of two finite CW complexes: its `k`-cells are the products
`e × f` of an `m`-cell of `X` and an `n`-cell of `Y` with `m + n = k`, with characteristic maps
`ℝᵏ ≅ ℝᵐ × ℝⁿ → X × Y`. The product topology is used; for finite complexes (compact spaces) it is
already compactly generated, as the spaces in the source are.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13), which uses the finite CW complexes and their products.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
@[instance_reducible]
def prodCW : CWComplex (univ : Set (X × Y)) :=
  CWComplex.mkFinite _ (prodCell X Y) prodMap prodCell_eventually_isEmpty prodCell_finite
    prodMap_source prodMap_continuousOn prodMap_continuousOn_symm prodMap_pairwiseDisjoint
    prodMap_mapsTo prodMap_union

/-- The product CW complex of two finite CW complexes is finite.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem finite_prodCW :
    letI := prodCW X Y
    RelCWComplex.Finite (univ : Set (X × Y)) :=
  CWComplex.finite_mkFinite _ (prodCell X Y) prodMap prodCell_eventually_isEmpty prodCell_finite
    prodMap_source prodMap_continuousOn prodMap_continuousOn_symm prodMap_pairwiseDisjoint
    prodMap_mapsTo prodMap_union

/-- If `x₀` and `y₀` are `0`-cells of `X` and `Y`, then `(x₀, y₀)` is a `0`-cell of `prodCW`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem prodCW_base {x₀ : X} {y₀ : Y} (ia : RelCWComplex.cell (univ : Set X) 0)
    (hia : RelCWComplex.map (C := (univ : Set X)) 0 ia 0 = x₀)
    (ib : RelCWComplex.cell (univ : Set Y) 0)
    (hib : RelCWComplex.map (C := (univ : Set Y)) 0 ib 0 = y₀) :
    letI := prodCW X Y
    ∃ i : RelCWComplex.cell (univ : Set (X × Y)) 0, RelCWComplex.map 0 i 0 = (x₀, y₀) := by
  refine ⟨⟨(⟨0, ia⟩, ⟨0, ib⟩), rfl⟩, ?_⟩
  show prodMap 0 ⟨(⟨0, ia⟩, ⟨0, ib⟩), rfl⟩ 0 = (x₀, y₀)
  rw [prodMap_apply]
  refine Prod.ext ?_ ?_
  · show RelCWComplex.map (C := (univ : Set X)) 0 ia _ = x₀
    rw [Subsingleton.elim (split (⟨(⟨0, ia⟩, ⟨0, ib⟩), rfl⟩ : prodCell X Y 0) 0).1 0, hia]
  · show RelCWComplex.map (C := (univ : Set Y)) 0 ib _ = y₀
    rw [Subsingleton.elim (split (⟨(⟨0, ia⟩, ⟨0, ib⟩), rfl⟩ : prodCell X Y 0) 0).2 0, hib]

end FiniteCWProd

namespace PointedTop

/-- `W` is closed under based products: if `A` and `B` admit finite CW structures, so does
`(A × B, (a₀, b₀))` (the product cells).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13), which uses the finite CW complexes and their products.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem isFiniteCW_prod {A B : PointedTop.{u}} (hA : IsFiniteCW A) (hB : IsFiniteCW B) :
    IsFiniteCW (⟨A × B, (A.base, B.base)⟩ : PointedTop.{u}) := by
  obtain ⟨hA2, CA, hAf⟩ := hA
  obtain ⟨hB2, CB, hBf⟩ := hB
  exact ⟨inferInstanceAs (T2Space (A × B)), FiniteCWProd.prodCW A B,
    FiniteCWProd.finite_prodCW (X := A) (Y := B)⟩

end PointedTop

namespace FiniteCWProd

/-- The based product `A × B` of two objects of `W`, as an object of `W`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13), which uses the finite CW complexes and their products.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def prodW (A B : FiniteCW.{u}) : FiniteCW.{u} :=
  ⟨⟨A.obj × B.obj, (A.obj.base, B.obj.base)⟩, isFiniteCW_prod A.property B.property⟩

/-- The functor `− × B : W → W`, `A ↦ A × B`, `g ↦ g × id`: the first half of `− ∧ B`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13), and §17, unnumbered (printed p. 49, pdf p. 49), where smashing with a fixed
object of `W` is used.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def prodRight (B : FiniteCW.{u}) : FiniteCW.{u} ⥤ FiniteCW.{u} where
  obj A := prodW A B
  map g := ObjectProperty.homMk
    ⟨g.hom.1.prodMap (ContinuousMap.id B.obj), Prod.ext g.hom.2 rfl⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end FiniteCWProd

namespace FiniteCWSmash

variable {X Y : Type u}

/-- The wedge `X × {y₀} ∪ {x₀} × Y` inside `X × Y`, the set that the smash collapses.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13), which uses the finite CW complexes and their smash products.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def wedge (x₀ : X) (y₀ : Y) : Set (X × Y) := {p | p.1 = x₀ ∨ p.2 = y₀}

/-- Off the wedge the collapse `X × Y → X ∧ Y` is injective.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem eq_of_mk_eq {x₀ : X} {y₀ : Y} {p q : X × Y} (hp : p ∉ wedge x₀ y₀)
    (h : (Quot.mk _ p : SmashProduct x₀ y₀) = Quot.mk _ q) : p = q := by
  have key : ∀ a b : X × Y, Relation.EqvGen
      (fun p q : X × Y => (p.1 = x₀ ∨ p.2 = y₀) ∧ (q.1 = x₀ ∨ q.2 = y₀)) a b →
      a = b ∨ (a ∈ wedge x₀ y₀ ∧ b ∈ wedge x₀ y₀) := by
    intro a b hab
    induction hab with
    | rel a b h => exact Or.inr h
    | refl a => exact Or.inl rfl
    | symm a b _ ih =>
      rcases ih with h | h
      · exact Or.inl h.symm
      · exact Or.inr ⟨h.2, h.1⟩
    | trans a b c _ _ ih1 ih2 =>
      rcases ih1 with h1 | h1 <;> rcases ih2 with h2 | h2
      · exact Or.inl (h1.trans h2)
      · exact Or.inr (h1 ▸ h2)
      · exact Or.inr (h2 ▸ h1)
      · exact Or.inr ⟨h1.1, h2.2⟩
  rcases key p q (Quot.eqvGen_exact h) with h' | h'
  · exact h'
  · exact absurd h'.1 hp

/-- The wedge collapses to the basepoint of `X ∧ Y`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem mk_eq_base {x₀ : X} {y₀ : Y} {p : X × Y} (hp : p ∈ wedge x₀ y₀) :
    (Quot.mk _ p : SmashProduct x₀ y₀) = SmashProduct.base x₀ y₀ :=
  Quot.sound ⟨hp, Or.inl rfl⟩

/-- A chosen representative (`Quot.out`) undoes the collapse off the wedge.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem out_mk {x₀ : X} {y₀ : Y} {p : X × Y} (hp : p ∉ wedge x₀ y₀) :
    Quot.out (Quot.mk _ p : SmashProduct x₀ y₀) = p :=
  (eq_of_mk_eq hp (Quot.out_eq _).symm).symm

/-- The collapses of two sets, one of which misses the wedge, are disjoint when the sets are.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem disjoint_image_mk {x₀ : X} {y₀ : Y} {U V : Set (X × Y)} (hUV : Disjoint U V)
    (hU : Disjoint U (wedge x₀ y₀)) :
    Disjoint ((fun p => (Quot.mk _ p : SmashProduct x₀ y₀)) '' U)
      ((fun p => (Quot.mk _ p : SmashProduct x₀ y₀)) '' V) := by
  rw [Set.disjoint_left]
  rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, he⟩
  have hw : u ∉ wedge x₀ y₀ := Set.disjoint_left.1 hU hu
  exact Set.disjoint_left.1 hUV hu ((eq_of_mk_eq hw he.symm) ▸ hv)

variable [TopologicalSpace X] [TopologicalSpace Y]

/-- The collapse of an open set that contains the wedge or misses it is open in `X ∧ Y`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem isOpen_image_mk {x₀ : X} {y₀ : Y} {U : Set (X × Y)} (hU : IsOpen U)
    (hsat : wedge x₀ y₀ ⊆ U ∨ Disjoint U (wedge x₀ y₀)) :
    IsOpen ((fun p => (Quot.mk _ p : SmashProduct x₀ y₀)) '' U) := by
  have hpre : (fun p => (Quot.mk _ p : SmashProduct x₀ y₀)) ⁻¹'
      ((fun p => (Quot.mk _ p : SmashProduct x₀ y₀)) '' U) = U := by
    ext p
    constructor
    · rintro ⟨u, hu, he⟩
      by_cases hp : p ∈ wedge x₀ y₀
      · rcases hsat with hs | hs
        · exact hs hp
        · by_cases hw : u ∈ wedge x₀ y₀
          · exact absurd hw (Set.disjoint_left.1 hs hu)
          · have := eq_of_mk_eq hw he
            exact absurd (this ▸ hp) hw
      · exact (eq_of_mk_eq hp he.symm) ▸ hu
    · intro hp
      exact ⟨p, hp, rfl⟩
  exact isQuotientMap_quot_mk.isOpen_preimage.1 ((congrArg IsOpen hpre).mpr hU)

variable [T2Space X] [T2Space Y]

/-- The wedge of two Hausdorff spaces is closed in the product.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem isClosed_wedge (x₀ : X) (y₀ : Y) : IsClosed (wedge x₀ y₀) :=
  (isClosed_singleton.preimage continuous_fst).union (isClosed_singleton.preimage continuous_snd)

/-- The smash product (Canon's `SmashProduct`, the quotient topology of `Top`) of two compact
Hausdorff spaces is Hausdorff: the wedge is closed, and a compact Hausdorff space is normal.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem t2Space_smash [CompactSpace X] [CompactSpace Y] (x₀ : X) (y₀ : Y) :
    T2Space (SmashProduct x₀ y₀) := by
  refine ⟨fun q₁ q₂ hne => ?_⟩
  induction q₁ using Quot.ind with | _ p₁ => ?_
  induction q₂ using Quot.ind with | _ p₂ => ?_
  have key : ∀ a b : X × Y, a ∉ wedge x₀ y₀ → a ≠ b →
      ∃ U V : Set (X × Y), IsOpen U ∧ IsOpen V ∧ a ∈ U ∧ b ∈ V ∧ Disjoint U V ∧
        Disjoint U (wedge x₀ y₀) ∧ wedge x₀ y₀ ⊆ V := by
    intro a b ha hab
    obtain ⟨U, V, hU, hV, haU, hbV, hUV⟩ := normal_separation (isClosed_singleton (x := a))
      ((isClosed_wedge x₀ y₀).union (isClosed_singleton (x := b)))
      (by
        rw [Set.disjoint_singleton_left]
        rintro (h | h)
        · exact ha h
        · exact hab h)
    refine ⟨U, V, hU, hV, haU rfl, hbV (Or.inr rfl), hUV, ?_, fun w hw => hbV (Or.inl hw)⟩
    exact Set.disjoint_of_subset_right (fun w hw => hbV (Or.inl hw)) hUV
  by_cases h₁ : p₁ ∈ wedge x₀ y₀
  · by_cases h₂ : p₂ ∈ wedge x₀ y₀
    · exact absurd ((mk_eq_base h₁).trans (mk_eq_base h₂).symm) hne
    · have hne' : p₂ ≠ p₁ := fun h => h₂ (h ▸ h₁)
      obtain ⟨U, V, hU, hV, hp₂, hp₁, hUV, hUw, hwV⟩ := key p₂ p₁ h₂ hne'
      exact ⟨_, _, isOpen_image_mk hV (Or.inl hwV), isOpen_image_mk hU (Or.inr hUw),
        mem_image_of_mem _ hp₁, mem_image_of_mem _ hp₂,
        (disjoint_image_mk hUV hUw).symm⟩
  · have hne' : p₁ ≠ p₂ := fun h => hne (h ▸ rfl)
    obtain ⟨U, V, hU, hV, hp₁, hp₂, hUV, hUw, hwV⟩ := key p₁ p₂ h₁ hne'
    exact ⟨_, _, isOpen_image_mk hU (Or.inr hUw), isOpen_image_mk hV (Or.inl hwV),
      mem_image_of_mem _ hp₁, mem_image_of_mem _ hp₂, disjoint_image_mk hUV hUw⟩

/-- A chosen representative is continuous on the collapse of the complement of the wedge (the
collapse restricted there is a quotient map and injective).

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem continuousOn_out (x₀ : X) (y₀ : Y) :
    ContinuousOn (Quot.out : SmashProduct x₀ y₀ → X × Y)
      ((fun p => (Quot.mk _ p : SmashProduct x₀ y₀)) '' (wedge x₀ y₀)ᶜ) := by
  have hS := isOpen_image_mk (x₀ := x₀) (y₀ := y₀) (isClosed_wedge x₀ y₀).isOpen_compl
    (Or.inr disjoint_compl_left)
  rw [continuousOn_iff_continuous_domRestrict]
  have hq := (isQuotientMap_quot_mk (r := fun p q : X × Y =>
    (p.1 = x₀ ∨ p.2 = y₀) ∧ (q.1 = x₀ ∨ q.2 = y₀))).restrictPreimage_isOpen hS
  rw [hq.continuous_iff]
  refine continuous_subtype_val.congr fun p => ?_
  obtain ⟨u, hu, he⟩ := p.2
  have hp : p.1 ∉ wedge x₀ y₀ := (eq_of_mk_eq hu he) ▸ hu
  exact (out_mk hp).symm

end FiniteCWSmash

namespace FiniteCWSmash

open FiniteCWProd

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [CWComplex (univ : Set X)] [CWComplex (univ : Set Y)] {x₀ : X} {y₀ : Y}

variable (x₀ y₀) in
/-- The product cells of `X × Y` whose open cell misses the wedge: they become the cells of
`X ∧ Y` other than the basepoint.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13), which uses the finite CW complexes and their smash products.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
abbrev offCell (k : ℕ) : Type u :=
  {c : prodCell X Y k // Disjoint (prodMap k c '' ball 0 1) (wedge x₀ y₀)}

/-- On an open cell off the wedge, a chosen representative undoes the collapse.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem out_prodMap {k : ℕ} (c : offCell x₀ y₀ k) {x : Fin k → ℝ} (hx : x ∈ ball 0 1) :
    Quot.out (Quot.mk _ (prodMap k c.1 x) : SmashProduct x₀ y₀) = prodMap k c.1 x :=
  out_mk (Set.disjoint_left.1 c.2 (mem_image_of_mem _ hx))

/-- The characteristic map of a cell of `X ∧ Y` off the basepoint: the product characteristic map
followed by the collapse; its inverse on the open cell goes through a chosen representative.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def cellMap {k : ℕ} (c : offCell x₀ y₀ k) : PartialEquiv (Fin k → ℝ) (SmashProduct x₀ y₀) where
  toFun x := Quot.mk _ (prodMap k c.1 x)
  invFun q := (prodMap k c.1).symm (Quot.out q)
  source := ball 0 1
  target := (fun p => (Quot.mk _ p : SmashProduct x₀ y₀)) '' (prodMap k c.1 '' ball 0 1)
  map_source' x hx := ⟨prodMap k c.1 x, mem_image_of_mem _ hx, rfl⟩
  map_target' q := by
    rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    show (prodMap k c.1).symm (Quot.out (Quot.mk _ (prodMap k c.1 x))) ∈ ball 0 1
    rw [out_prodMap c hx, (prodMap k c.1).left_inv (by rwa [prodMap_source])]
    exact hx
  left_inv' x hx := by
    show (prodMap k c.1).symm (Quot.out (Quot.mk _ (prodMap k c.1 x))) = x
    rw [out_prodMap c hx, (prodMap k c.1).left_inv (by rwa [prodMap_source])]
  right_inv' q := by
    rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    show (Quot.mk _ (prodMap k c.1 ((prodMap k c.1).symm
      (Quot.out (Quot.mk _ (prodMap k c.1 x))))) : SmashProduct x₀ y₀) = Quot.mk _ (prodMap k c.1 x)
    rw [out_prodMap c hx, (prodMap k c.1).left_inv (by rwa [prodMap_source])]

/-- The image under `cellMap` is the collapse of the image under the product map.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem cellMap_image {k : ℕ} (c : offCell x₀ y₀ k) (s : Set (Fin k → ℝ)) :
    cellMap c '' s = (fun p => (Quot.mk _ p : SmashProduct x₀ y₀)) '' (prodMap k c.1 '' s) :=
  (image_image (fun p => (Quot.mk _ p : SmashProduct x₀ y₀)) (prodMap k c.1) s).symm

/-- `cellMap` is continuous on the closed unit ball.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem cellMap_continuousOn {k : ℕ} (c : offCell x₀ y₀ k) :
    ContinuousOn (cellMap c) (closedBall 0 1) :=
  continuous_quot_mk.comp_continuousOn (prodMap_continuousOn k c.1)

/-- The inverse of `cellMap` is continuous on its target (Hausdorff factors).

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem cellMap_continuousOn_symm [T2Space X] [T2Space Y] {k : ℕ} (c : offCell x₀ y₀ k) :
    ContinuousOn (cellMap c).symm (cellMap c).target := by
  refine (prodMap_continuousOn_symm k c.1).comp ((continuousOn_out x₀ y₀).mono ?_) ?_
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, Set.disjoint_left.1 c.2 (mem_image_of_mem _ hx), rfl⟩
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    show Quot.out (Quot.mk _ (prodMap k c.1 x) : SmashProduct x₀ y₀) ∈ (prodMap k c.1).target
    rw [out_prodMap c hx]
    exact (prodMap k c.1).map_source (by rwa [prodMap_source])

variable (x₀ y₀) in
/-- The `0`-cell of `X ∧ Y` at the basepoint `x₀ ∧ y₀`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def baseMap : PartialEquiv (Fin 0 → ℝ) (SmashProduct x₀ y₀) where
  toFun _ := SmashProduct.base x₀ y₀
  invFun _ := 0
  source := ball 0 1
  target := {SmashProduct.base x₀ y₀}
  map_source' _ _ := rfl
  map_target' _ _ := mem_ball_self one_pos
  left_inv' _ _ := Subsingleton.elim _ _
  right_inv' _ hq := hq.symm

variable (x₀ y₀) in
/-- The cells of `X ∧ Y` in dimension `k`: the product cells off the wedge, and (in dimension `0`)
one cell at the basepoint.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
abbrev smashCell (k : ℕ) : Type u := offCell x₀ y₀ k ⊕ PLift (k = 0)

/-- The characteristic maps of the cells of `X ∧ Y`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def smashMap : ∀ k, smashCell x₀ y₀ k → PartialEquiv (Fin k → ℝ) (SmashProduct x₀ y₀)
  | _, .inl c => cellMap c
  | _, .inr ⟨rfl⟩ => baseMap x₀ y₀

/-- Every cell of `X ∧ Y` is parametrised by the open cube.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem smashMap_source (k : ℕ) (c : smashCell x₀ y₀ k) : (smashMap k c).source = ball 0 1 := by
  rcases c with c | ⟨⟨hk⟩⟩
  · rfl
  · subst hk
    rfl

/-- The characteristic maps of `X ∧ Y` are continuous on the closed unit ball.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem smashMap_continuousOn (k : ℕ) (c : smashCell x₀ y₀ k) :
    ContinuousOn (smashMap k c) (closedBall 0 1) := by
  rcases c with c | ⟨⟨hk⟩⟩
  · exact cellMap_continuousOn c
  · subst hk
    exact continuousOn_const

/-- Their inverses are continuous on the targets.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem smashMap_continuousOn_symm [T2Space X] [T2Space Y] (k : ℕ) (c : smashCell x₀ y₀ k) :
    ContinuousOn (smashMap k c).symm (smashMap k c).target := by
  rcases c with c | ⟨⟨hk⟩⟩
  · exact cellMap_continuousOn_symm c
  · subst hk
    exact continuousOn_const

/-- The basepoint is not in the open cell of a cell off the wedge.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem base_not_mem_cellMap {k : ℕ} (c : offCell x₀ y₀ k) {x : Fin k → ℝ} (hx : x ∈ ball 0 1) :
    cellMap c x ≠ SmashProduct.base x₀ y₀ := by
  intro h
  have hw : prodMap k c.1 x ∉ wedge x₀ y₀ := Set.disjoint_left.1 c.2 (mem_image_of_mem _ hx)
  have := eq_of_mk_eq hw h
  exact hw (this ▸ Or.inl rfl)

/-- The open cells of `X ∧ Y` are pairwise disjoint.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem smashMap_pairwiseDisjoint :
    (univ : Set (Σ k, smashCell x₀ y₀ k)).PairwiseDisjoint
      (fun c => smashMap c.1 c.2 '' ball 0 1) := by
  rintro ⟨k, ⟨c, hc⟩ | ⟨⟨hk⟩⟩⟩ - ⟨k', ⟨c', hc'⟩ | ⟨⟨hk'⟩⟩⟩ - hne
  · have hne' : (⟨k, c⟩ : Σ k, prodCell X Y k) ≠ ⟨k', c'⟩ := by
      rintro h
      cases h
      exact hne rfl
    have hd := prodMap_pairwiseDisjoint (X := X) (Y := Y) (mem_univ _) (mem_univ _) hne'
    show Disjoint (cellMap ⟨c, hc⟩ '' ball 0 1) (cellMap ⟨c', hc'⟩ '' ball 0 1)
    rw [cellMap_image, cellMap_image]
    exact disjoint_image_mk hd hc
  · subst hk'
    show Disjoint (cellMap ⟨c, hc⟩ '' ball 0 1) (baseMap x₀ y₀ '' ball 0 1)
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, -, hy⟩
    exact base_not_mem_cellMap ⟨c, hc⟩ hx hy.symm
  · subst hk
    show Disjoint (baseMap x₀ y₀ '' ball 0 1) (cellMap ⟨c', hc'⟩ '' ball 0 1)
    rw [Set.disjoint_left]
    rintro _ ⟨y, -, rfl⟩ ⟨x, hx, hy⟩
    exact base_not_mem_cellMap ⟨c', hc'⟩ hx hy
  · subst hk hk'
    exact absurd rfl hne

/-- A vector of `ℝ⁰` is not on the unit sphere.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem not_mem_sphere_zero (x : Fin 0 → ℝ) : x ∉ sphere (0 : Fin 0 → ℝ) 1 := by
  rw [mem_sphere_zero_iff_norm, Subsingleton.elim x 0, norm_zero]
  exact zero_ne_one

/-- If every product cell either misses the wedge or has its closed cell inside it, the boundary
of each cell of `X ∧ Y` lies in the closed cells of lower dimension (a wedge cell of the product
collapses into the basepoint, a `0`-cell).

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem smashMap_mapsTo
    (hdich : ∀ k (c : prodCell X Y k), Disjoint (prodMap k c '' ball 0 1) (wedge x₀ y₀) ∨
      prodMap k c '' closedBall 0 1 ⊆ wedge x₀ y₀)
    (k : ℕ) (c : smashCell x₀ y₀ k) :
    MapsTo (smashMap k c) (sphere 0 1)
      (⋃ (l < k) (d : smashCell x₀ y₀ l), smashMap l d '' closedBall 0 1) := by
  rcases c with ⟨c, hc⟩ | ⟨⟨hk⟩⟩
  · intro x hx
    have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h
        exact absurd hx (not_mem_sphere_zero x)
      · exact h
    have hm := prodMap_mapsTo k c hx
    simp only [mem_iUnion, exists_prop] at hm ⊢
    obtain ⟨l, hl, d, y, hy, hyx⟩ := hm
    rcases hdich l d with hd | hd
    · refine ⟨l, hl, .inl ⟨d, hd⟩, y, hy, ?_⟩
      show (Quot.mk _ (prodMap l d y) : SmashProduct x₀ y₀) = Quot.mk _ (prodMap k c x)
      rw [hyx]
    · refine ⟨0, hk0, .inr ⟨rfl⟩, 0, mem_closedBall_self zero_le_one, ?_⟩
      show SmashProduct.base x₀ y₀ = Quot.mk _ (prodMap k c x)
      rw [← hyx]
      exact (mk_eq_base (hd ⟨y, hy, rfl⟩)).symm
  · subst hk
    intro x hx
    exact absurd hx (not_mem_sphere_zero x)

/-- Under the same condition the closed cells of `X ∧ Y` cover it.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem smashMap_union
    (hdich : ∀ k (c : prodCell X Y k), Disjoint (prodMap k c '' ball 0 1) (wedge x₀ y₀) ∨
      prodMap k c '' closedBall 0 1 ⊆ wedge x₀ y₀) :
    ⋃ (k : ℕ) (c : smashCell x₀ y₀ k), smashMap k c '' closedBall 0 1 = univ := by
  refine eq_univ_of_forall fun q => ?_
  induction q using Quot.ind with | _ p => ?_
  have hp : p ∈ ⋃ (k : ℕ) (c : prodCell X Y k), prodMap k c '' closedBall 0 1 := by
    rw [prodMap_union]
    exact mem_univ p
  simp only [mem_iUnion] at hp
  obtain ⟨k, c, y, hy, rfl⟩ := hp
  rcases hdich k c with hd | hd
  · exact mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨.inl ⟨c, hd⟩, y, hy, rfl⟩⟩
  · exact mem_iUnion.2 ⟨0, mem_iUnion.2 ⟨.inr ⟨rfl⟩, 0, mem_closedBall_self zero_le_one,
      (mk_eq_base (hd ⟨y, hy, rfl⟩)).symm⟩⟩

/-- When the basepoints are `0`-cells, every product cell either misses the wedge or has its
closed cell inside it.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem prodCell_dichotomy (ia : RelCWComplex.cell (univ : Set X) 0)
    (hia : RelCWComplex.map (C := (univ : Set X)) 0 ia 0 = x₀)
    (ib : RelCWComplex.cell (univ : Set Y) 0)
    (hib : RelCWComplex.map (C := (univ : Set Y)) 0 ib 0 = y₀) (k : ℕ) (c : prodCell X Y k) :
    Disjoint (prodMap k c '' ball 0 1) (wedge x₀ y₀) ∨
      prodMap k c '' closedBall 0 1 ⊆ wedge x₀ y₀ := by
  obtain ⟨⟨⟨m, i⟩, ⟨n, j⟩⟩, hk⟩ := c
  subst hk
  by_cases h1 : (⟨m, i⟩ : Σ m, RelCWComplex.cell (univ : Set X) m) = ⟨0, ia⟩
  · right
    cases h1
    rw [prodMap_image_closedBall]
    rintro ⟨a, b⟩ ⟨⟨y, -, rfl⟩, -⟩
    left
    show RelCWComplex.map (C := (univ : Set X)) 0 ia y = x₀
    rw [Subsingleton.elim y 0, hia]
  by_cases h2 : (⟨n, j⟩ : Σ n, RelCWComplex.cell (univ : Set Y) n) = ⟨0, ib⟩
  · right
    cases h2
    rw [prodMap_image_closedBall]
    rintro ⟨a, b⟩ ⟨-, ⟨y, -, rfl⟩⟩
    right
    show RelCWComplex.map (C := (univ : Set Y)) 0 ib y = y₀
    rw [Subsingleton.elim y 0, hib]
  left
  rw [prodMap_image_ball, Set.disjoint_left]
  rintro ⟨a, b⟩ ⟨ha, hb⟩ (hw | hw)
  · have h0 : a ∈ RelCWComplex.openCell (C := (univ : Set X)) 0 ia :=
      ⟨0, mem_ball_self one_pos, hia.trans hw.symm⟩
    exact Set.disjoint_left.1 (RelCWComplex.disjoint_openCell_of_ne h1) ha h0
  · have h0 : b ∈ RelCWComplex.openCell (C := (univ : Set Y)) 0 ib :=
      ⟨0, mem_ball_self one_pos, hib.trans hw.symm⟩
    exact Set.disjoint_left.1 (RelCWComplex.disjoint_openCell_of_ne h2) hb h0

variable [RelCWComplex.Finite (univ : Set X)] [RelCWComplex.Finite (univ : Set Y)]

/-- `X ∧ Y` has no cells in large dimensions.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem smashCell_eventually_isEmpty :
    ∀ᶠ k in Filter.atTop, IsEmpty (smashCell x₀ y₀ k) := by
  have h := prodCell_eventually_isEmpty (X := X) (Y := Y)
  rw [Filter.eventually_atTop] at h ⊢
  obtain ⟨N, hN⟩ := h
  refine ⟨N + 1, fun k hk => ⟨fun c => ?_⟩⟩
  rcases c with ⟨c, -⟩ | ⟨⟨h0⟩⟩
  · exact (hN k (by omega)).false c
  · omega

/-- `X ∧ Y` has finitely many cells in each dimension.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem smashCell_finite (k : ℕ) : Finite (smashCell x₀ y₀ k) := by
  have := prodCell_finite (X := X) (Y := Y) k
  infer_instance

variable [T2Space X] [T2Space Y]

variable (x₀ y₀) in
/-- The finite CW structure on the smash `X ∧ Y = X × Y / (X ∨ Y)` of two finite CW complexes
(Canon's `SmashProduct`, the quotient topology of `Top`): the product cells off the wedge and one
`0`-cell at the basepoint. It is built under the condition that every product cell misses the
wedge or has its closed cell inside it, which holds when the basepoints are `0`-cells
(`prodCell_dichotomy`); the print's `W` does not ask that (proved:
`PointedTop.isFiniteCWBased_eq_isFiniteCW`).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
@[instance_reducible]
def smashCW
    (hdich : ∀ k (c : prodCell X Y k), Disjoint (prodMap k c '' ball 0 1) (wedge x₀ y₀) ∨
      prodMap k c '' closedBall 0 1 ⊆ wedge x₀ y₀) :
    CWComplex (univ : Set (SmashProduct x₀ y₀)) :=
  CWComplex.mkFinite _ (smashCell x₀ y₀) smashMap smashCell_eventually_isEmpty smashCell_finite
    smashMap_source smashMap_continuousOn smashMap_continuousOn_symm smashMap_pairwiseDisjoint
    (smashMap_mapsTo hdich) (smashMap_union hdich)

/-- The CW structure `smashCW` is finite.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem finite_smashCW
    (hdich : ∀ k (c : prodCell X Y k), Disjoint (prodMap k c '' ball 0 1) (wedge x₀ y₀) ∨
      prodMap k c '' closedBall 0 1 ⊆ wedge x₀ y₀) :
    letI := smashCW x₀ y₀ hdich
    RelCWComplex.Finite (univ : Set (SmashProduct x₀ y₀)) :=
  CWComplex.finite_mkFinite _ (smashCell x₀ y₀) smashMap smashCell_eventually_isEmpty
    smashCell_finite smashMap_source smashMap_continuousOn smashMap_continuousOn_symm
    smashMap_pairwiseDisjoint (smashMap_mapsTo hdich) (smashMap_union hdich)

/-- The basepoint of `X ∧ Y` is the `0`-cell of `smashCW`: the construction can be repeated.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem smashCW_base
    (hdich : ∀ k (c : prodCell X Y k), Disjoint (prodMap k c '' ball 0 1) (wedge x₀ y₀) ∨
      prodMap k c '' closedBall 0 1 ⊆ wedge x₀ y₀) :
    letI := smashCW x₀ y₀ hdich
    ∃ i : RelCWComplex.cell (univ : Set (SmashProduct x₀ y₀)) 0,
      RelCWComplex.map 0 i 0 = SmashProduct.base x₀ y₀ :=
  ⟨.inr ⟨rfl⟩, rfl⟩

end FiniteCWSmash

namespace PointedTop

/-- `W` is closed under smash products, for objects whose basepoints are `0`-cells of a finite
CW structure: then `A ∧ B` (Canon's `smashProduct`, the quotient topology of `Top`) is Hausdorff,
has a finite CW structure, and its basepoint is again a `0`-cell. The `0`-cell clause is not in
the print; dropping it needs a subdivision that makes any point a `0`-cell (proved:
`PointedTop.isFiniteCWBased_eq_isFiniteCW`).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem isFiniteCW_smash_of_base_cell (A B : FiniteCW.{0})
    (hA : ∃ _ : CWComplex (univ : Set A.obj), RelCWComplex.Finite (univ : Set A.obj) ∧
      ∃ i : RelCWComplex.cell (univ : Set A.obj) 0, RelCWComplex.map 0 i 0 = A.obj.base)
    (hB : ∃ _ : CWComplex (univ : Set B.obj), RelCWComplex.Finite (univ : Set B.obj) ∧
      ∃ i : RelCWComplex.cell (univ : Set B.obj) 0, RelCWComplex.map 0 i 0 = B.obj.base) :
    IsFiniteCW (A.obj.smashProduct B.obj) ∧
      ∃ _ : CWComplex (univ : Set (A.obj.smashProduct B.obj)),
        RelCWComplex.Finite (univ : Set (A.obj.smashProduct B.obj)) ∧
        ∃ i : RelCWComplex.cell (univ : Set (A.obj.smashProduct B.obj)) 0,
          RelCWComplex.map 0 i 0 = (A.obj.smashProduct B.obj).base := by
  obtain ⟨CA, hAf, ia, hia⟩ := hA
  obtain ⟨CB, hBf, ib, hib⟩ := hB
  have : T2Space A.obj := A.property.1
  have : T2Space B.obj := B.property.1
  have : CompactSpace A.obj := (WSpace.KWSpace.compact_secondCountable_finiteCW A).1
  have : CompactSpace B.obj := (WSpace.KWSpace.compact_secondCountable_finiteCW B).1
  have hd := FiniteCWSmash.prodCell_dichotomy ia hia ib hib
  exact ⟨⟨FiniteCWSmash.t2Space_smash _ _, FiniteCWSmash.smashCW _ _ hd,
    FiniteCWSmash.finite_smashCW hd⟩, FiniteCWSmash.smashCW _ _ hd,
    FiniteCWSmash.finite_smashCW hd, FiniteCWSmash.smashCW_base hd⟩

end PointedTop
