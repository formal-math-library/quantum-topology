import Canon.AlgebraicTopology.Spectrum.Diagram.AbsoluteStable.Generating.FiniteCWSmash
import Canon.Lemmas.ComplementaryLemmas.WSpace.Represented

noncomputable section

namespace FiniteCWProdSanity

open CategoryTheory Set Metric Topology PointedTop OnePoint MatrixGroupSpectrum
open ComplementaryLemmas.WSpaceRepresented
open FiniteCWProd

/-- The sphere `Sⁿ = (ℝⁿ)⁺` as a bare type. -/
abbrev S (n : ℕ) : Type := OnePoint (Fin n → ℝ)

attribute [local instance] OnePoint.cwComplex

/-- The CW structure `OnePoint.cwComplex n` on `Sⁿ` is finite. -/
theorem sphere_finite (n : ℕ) : RelCWComplex.Finite (univ : Set (S n)) :=
  CWComplex.finite_mkFinite _ _ _ _ _ _ _ _ _ _ _

attribute [local instance] sphere_finite

/-- The top cell `e¹ × e¹` of the torus `S¹ × S¹`. -/
def topCell : prodCell (S 1) (S 1) 2 := ⟨(⟨1, .inr ⟨rfl⟩⟩, ⟨1, .inr ⟨rfl⟩⟩), rfl⟩

/-- The `1`-cell `e¹ × ∞` of the torus. -/
def edgeLeft : prodCell (S 1) (S 1) 1 := ⟨(⟨1, .inr ⟨rfl⟩⟩, ⟨0, .inl ⟨rfl⟩⟩), rfl⟩

/-- The `1`-cell `∞ × e¹` of the torus. -/
def edgeRight : prodCell (S 1) (S 1) 1 := ⟨(⟨0, .inl ⟨rfl⟩⟩, ⟨1, .inr ⟨rfl⟩⟩), rfl⟩

/-- The torus has two distinct `1`-cells, `e¹ × ∞` and `∞ × e¹` (a reading that pairs only cells
of equal dimension would have none). -/
theorem edgeLeft_ne_edgeRight : edgeLeft ≠ edgeRight := by
  intro h
  have := congrArg (fun c : prodCell (S 1) (S 1) 1 => c.1.1.1) h
  simp [edgeLeft, edgeRight] at this

/-- The torus has no `3`-cell: both factors have cells of dimension at most `1`. -/
theorem prodCell_three_isEmpty : IsEmpty (prodCell (S 1) (S 1) 3) := by
  refine ⟨fun ⟨⟨⟨m, i⟩, ⟨n, j⟩⟩, h⟩ => ?_⟩
  have hm : m ≤ 1 := by
    obtain ⟨⟨h'⟩⟩ | ⟨⟨h'⟩⟩ : OnePoint.Cell 1 m := i <;> omega
  have hn : n ≤ 1 := by
    obtain ⟨⟨h'⟩⟩ | ⟨⟨h'⟩⟩ : OnePoint.Cell 1 n := j <;> omega
  simp only at h
  omega

/-- In `S⁰ × S¹` a `1`-cell is `e⁰ × e¹`, a point of `S⁰` times the `1`-cell: the product has
`1`-cells though `S⁰` has none. -/
theorem prodCell_sphere_zero_one : Nonempty (prodCell (S 0) (S 1) 1) :=
  ⟨⟨(⟨0, .inl ⟨rfl⟩⟩, ⟨1, .inr ⟨rfl⟩⟩), rfl⟩⟩

/-- On the top cell of the torus, `split` sends `(a, b) ∈ ℝ²` to `((a), (b))`. -/
theorem split_topCell (a b : ℝ) : split topCell ![a, b] = (![a], ![b]) := by
  simp only [split, Fin.appendIsometryOfEq_symm_apply]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · fin_cases i
    rfl
  · fin_cases i
    rfl

/-- The characteristic map of the top cell of the torus sends the centre `(0, 0)` to the point
`(0, 0)` of `ℝ¹ × ℝ¹ ⊆ S¹ × S¹`. -/
theorem prodMap_topCell_zero :
    prodMap 2 topCell ![0, 0] = (((0 : Fin 1 → ℝ) : S 1), ((0 : Fin 1 → ℝ) : S 1)) := by
  rw [prodMap_apply, split_topCell]
  have h0 : (![0] : Fin 1 → ℝ) = 0 := by
    ext i
    fin_cases i
    rfl
  rw [h0]
  show (OnePoint.radialCell 1 0, OnePoint.radialCell 1 0) = _
  simp [OnePoint.radialCell]

/-- The boundary point `(1, 0)` of the square goes to `(∞, 0)`, a point of the `1`-cell `∞ × e¹`
(not of the open `2`-cell). -/
theorem prodMap_topCell_boundary :
    prodMap 2 topCell ![1, 0] = ((∞ : S 1), ((0 : Fin 1 → ℝ) : S 1)) := by
  rw [prodMap_apply, split_topCell]
  have h0 : (![0] : Fin 1 → ℝ) = 0 := by
    ext i
    fin_cases i
    rfl
  have h1 : (![1] : Fin 1 → ℝ) = fun _ => 1 := by
    ext i
    fin_cases i
    rfl
  rw [h0, h1]
  show (OnePoint.radialCell 1 (fun _ => 1), OnePoint.radialCell 1 0) = _
  simp [OnePoint.radialCell, pi_norm_const]

/-- The open top cell of the torus is the product of the two open `1`-cells. -/
theorem topCell_open :
    prodMap 2 topCell '' ball 0 1 =
      RelCWComplex.openCell (C := (univ : Set (S 1))) 1 (Sum.inr ⟨rfl⟩ : OnePoint.Cell 1 1) ×ˢ
        RelCWComplex.openCell (C := (univ : Set (S 1))) 1 (Sum.inr ⟨rfl⟩ : OnePoint.Cell 1 1) :=
  prodMap_image_ball 2 topCell

/-- Under `prodCW`, the torus has two distinct `1`-cells and no `3`-cell. -/
theorem torus_cells :
    letI := prodCW (S 1) (S 1)
    (∃ c d : RelCWComplex.cell (univ : Set (S 1 × S 1)) 1, c ≠ d) ∧
      IsEmpty (RelCWComplex.cell (univ : Set (S 1 × S 1)) 3) :=
  ⟨⟨edgeLeft, edgeRight, edgeLeft_ne_edgeRight⟩, prodCell_three_isEmpty⟩

/-- Under `prodCW`, the torus is a finite CW complex, so it has finitely many cells in all. -/
theorem torus_finite_cells :
    letI := prodCW (S 1) (S 1)
    Finite (Σ n, RelCWComplex.cell (univ : Set (S 1 × S 1)) n) :=
  letI := prodCW (S 1) (S 1)
  haveI := finite_prodCW (X := S 1) (Y := S 1)
  RelCWComplex.finite_cells_of_finite

/-- Under `prodCW`, Mathlib's lemma on disjoint open cells applies to the torus: the two open
`1`-cells are disjoint. -/
theorem torus_edges_disjoint :
    letI := prodCW (S 1) (S 1)
    Disjoint (RelCWComplex.openCell (C := (univ : Set (S 1 × S 1))) 1 edgeLeft)
      (RelCWComplex.openCell (C := (univ : Set (S 1 × S 1))) 1 edgeRight) :=
  letI := prodCW (S 1) (S 1)
  RelCWComplex.disjoint_openCell_of_ne fun h => edgeLeft_ne_edgeRight (eq_of_heq (Sigma.mk.inj h).2)

/-- Under `prodCW`, the basepoint `(∞, ∞)` of the torus is a `0`-cell (the product of the two
`0`-cells), so the torus can be smashed further. -/
theorem torus_base_cell :
    letI := prodCW (S 1) (S 1)
    ∃ i : RelCWComplex.cell (univ : Set (S 1 × S 1)) 0,
      RelCWComplex.map 0 i 0 = ((∞ : S 1), (∞ : S 1)) :=
  prodCW_base (Sum.inl ⟨rfl⟩ : OnePoint.Cell 1 0) rfl (Sum.inl ⟨rfl⟩ : OnePoint.Cell 1 0) rfl

/-- `S¹ × S²`, based at `(∞, ∞)`, lies in `W`. -/
theorem sphere_one_two_prod :
    IsFiniteCW (⟨(sphere ℝ).level 1 × (sphere ℝ).level 2,
      (((sphere ℝ).level 1).base, ((sphere ℝ).level 2).base)⟩ : PointedTop.{0}) :=
  isFiniteCW_prod (sphere_isFiniteCW 1) (sphere_isFiniteCW 2)

/-- Hence `S¹ × S²` is compact. -/
theorem sphere_one_two_prod_compact :
    CompactSpace ((sphere ℝ).level 1 × (sphere ℝ).level 2) :=
  ComplementaryLemmas.compactSpace_finiteCW ⟨_, sphere_one_two_prod⟩

/-- The based product `S⁰ × S⁰` is not the smash: `(∞, 0)` is not its basepoint `(∞, ∞)` (in
`S⁰ ∧ S⁰` it would be). -/
theorem prodW_point_ne_base :
    (show (prodW (sphereW 0) (sphereW 0)).obj from ((∞ : S 0), ((0 : Fin 0 → ℝ) : S 0))) ≠
      (prodW (sphereW 0) (sphereW 0)).obj.base := by
  intro h
  exact OnePoint.coe_ne_infty _ (congrArg Prod.snd h)

/-- `− × S⁰` is not reduced: it sends the zero map `S¹ → S¹` to `(a, b) ↦ (∞, b)`, which moves
`(0, 0)` off the basepoint (the smash `− ∧ S⁰` would send it to the zero map). -/
theorem prodRight_not_reduced :
    ((prodRight (sphereW 0)).map
        (ObjectProperty.homMk (const (sphereW 1).obj (sphereW 1).obj))).hom.1
      (show (prodW (sphereW 1) (sphereW 0)).obj from
        (((0 : Fin 1 → ℝ) : S 1), ((0 : Fin 0 → ℝ) : S 0))) ≠
      (prodW (sphereW 1) (sphereW 0)).obj.base := by
  intro h
  exact OnePoint.coe_ne_infty _ (congrArg Prod.snd h)

end FiniteCWProdSanity

namespace FiniteCWSmashSanity

open CategoryTheory Set Metric Topology PointedTop OnePoint MatrixGroupSpectrum
open ComplementaryLemmas.WSpaceRepresented
open FiniteCWProd FiniteCWSmash FiniteCWProdSanity

attribute [local instance] OnePoint.cwComplex sphere_finite

/-- The basepoint `∞` of `Sⁿ` is the `0`-cell of `OnePoint.cwComplex n`. -/
theorem sphere_base_cell (n : ℕ) :
    RelCWComplex.map (C := (univ : Set (S n))) 0 (Sum.inl ⟨rfl⟩ : OnePoint.Cell n 0) 0 = ∞ := rfl

/-- On the torus based at `(∞, ∞)`, every product cell misses the wedge or lies in it. -/
theorem torus_dichotomy (k : ℕ) (c : prodCell (S 1) (S 1) k) :
    Disjoint (prodMap k c '' ball 0 1) (wedge (∞ : S 1) (∞ : S 1)) ∨
      prodMap k c '' closedBall 0 1 ⊆ wedge (∞ : S 1) (∞ : S 1) :=
  prodCell_dichotomy (Sum.inl ⟨rfl⟩ : OnePoint.Cell 1 0) (sphere_base_cell 1)
    (Sum.inl ⟨rfl⟩ : OnePoint.Cell 1 0) (sphere_base_cell 1) k c

/-- `(∞, 0)` lies in the wedge `S¹ ∨ S¹ ⊆ S¹ × S¹` (a union, not an intersection). -/
theorem wedge_mem : ((∞ : S 1), ((0 : Fin 1 → ℝ) : S 1)) ∈ wedge (∞ : S 1) (∞ : S 1) :=
  Or.inl rfl

/-- `(0, 0)` does not lie in the wedge. -/
theorem wedge_not_mem :
    (((0 : Fin 1 → ℝ) : S 1), ((0 : Fin 1 → ℝ) : S 1)) ∉ wedge (∞ : S 1) (∞ : S 1) := by
  rintro (h | h) <;> exact OnePoint.coe_ne_infty _ h

/-- The open top cell of the torus misses the wedge. -/
theorem topCell_off : Disjoint (prodMap 2 topCell '' ball 0 1) (wedge (∞ : S 1) (∞ : S 1)) := by
  rw [prodMap_image_ball, Set.disjoint_left]
  rintro ⟨a, b⟩ ⟨ha, hb⟩ (h | h)
  · exact (radialCell 1).image_source_eq_target.subset ha h
  · exact (radialCell 1).image_source_eq_target.subset hb h

/-- The top cell of the torus as a cell of `S¹ ∧ S¹`. -/
def topOff : offCell (∞ : S 1) (∞ : S 1) 2 := ⟨topCell, topCell_off⟩

/-- `S¹ ∧ S¹` has no `1`-cell: both `1`-cells of the torus lie in the wedge (a reading that kept
every product cell would have two). -/
theorem smashCell_one_isEmpty : IsEmpty (smashCell (∞ : S 1) (∞ : S 1) 1) := by
  refine ⟨fun c => ?_⟩
  rcases c with ⟨⟨⟨⟨m, i⟩, ⟨n, j⟩⟩, hk⟩, hc⟩ | ⟨⟨h⟩⟩
  · simp only at hk
    have hmem : prodMap 1 ⟨(⟨m, i⟩, ⟨n, j⟩), hk⟩ 0 ∈
        prodMap 1 ⟨(⟨m, i⟩, ⟨n, j⟩), hk⟩ '' ball 0 1 :=
      mem_image_of_mem _ (mem_ball_self one_pos)
    refine Set.disjoint_left.1 hc hmem ?_
    change OnePoint.Cell 1 m at i
    change OnePoint.Cell 1 n at j
    rcases i with ⟨⟨rfl⟩⟩ | ⟨⟨rfl⟩⟩
    · exact Or.inl rfl
    · obtain rfl : n = 0 := by omega
      rcases j with ⟨⟨h⟩⟩ | ⟨⟨h⟩⟩
      · exact Or.inr rfl
      · omega
  · omega

/-- Non-example: with `S¹` based at `0`, a point of the open `1`-cell and not a `0`-cell, the
condition of `smashCW` fails: the product `1`-cell `e¹ × ∞` meets the wedge at `(0, ∞)` but its
closed cell does not lie in it (it holds `(∞, ∞)`). -/
theorem dichotomy_fails_off_vertex :
    ¬ (Disjoint (prodMap 1 edgeLeft '' ball 0 1)
        (wedge ((0 : Fin 1 → ℝ) : S 1) ((0 : Fin 1 → ℝ) : S 1)) ∨
      prodMap 1 edgeLeft '' closedBall 0 1 ⊆
        wedge ((0 : Fin 1 → ℝ) : S 1) ((0 : Fin 1 → ℝ) : S 1)) := by
  rintro (h | h)
  · refine Set.disjoint_left.1 h (mem_image_of_mem _ (mem_ball_self one_pos)) ?_
    left
    show OnePoint.radialCell 1 (split edgeLeft 0).1 = ((0 : Fin 1 → ℝ) : S 1)
    rw [split_zero, Prod.fst_zero]
    show OnePoint.radialCell 1 (0 : Fin 1 → ℝ) = ((0 : Fin 1 → ℝ) : S 1)
    simp [OnePoint.radialCell]
  · have hx : (![1] : Fin 1 → ℝ) ∈ closedBall (0 : Fin 1 → ℝ) 1 := by
      have h1 : (![1] : Fin 1 → ℝ) = fun _ => 1 := by
        ext i
        fin_cases i
        rfl
      rw [mem_closedBall_zero_iff, h1, pi_norm_const, norm_one]
    have hs : (split edgeLeft ![1]).1 = fun _ => 1 := by
      simp only [split, Fin.appendIsometryOfEq_symm_apply]
      funext i
      fin_cases i
      rfl
    rcases h (mem_image_of_mem _ hx) with h1 | h1
    · have h2 : OnePoint.radialCell 1 (split edgeLeft ![1]).1 = ((0 : Fin 1 → ℝ) : S 1) := h1
      have hinf : OnePoint.radialCell 1 (fun _ => (1 : ℝ)) = ∞ := by
        simp [OnePoint.radialCell, pi_norm_const]
      rw [hs] at h2
      exact OnePoint.infty_ne_coe _ (hinf.symm.trans h2)
    · exact OnePoint.infty_ne_coe _ h1

/-- The centre of the `2`-cell of `S¹ ∧ S¹` is not the basepoint. -/
theorem cellMap_topOff_zero_ne :
    cellMap topOff ![0, 0] ≠ SmashProduct.base (∞ : S 1) (∞ : S 1) := by
  have h0 : (![0, 0] : Fin 2 → ℝ) = 0 := by
    ext i
    fin_cases i <;> rfl
  refine base_not_mem_cellMap topOff ?_
  rw [h0]
  exact mem_ball_self one_pos

/-- The boundary point `(1, 0)` of the `2`-cell of `S¹ ∧ S¹` goes to the basepoint: the cell is
attached to the `0`-cell (`S¹ ∧ S¹ = S²`), not to a `1`-cell. -/
theorem cellMap_topOff_boundary :
    cellMap topOff ![1, 0] = SmashProduct.base (∞ : S 1) (∞ : S 1) := by
  show (Quot.mk _ (prodMap 2 topCell ![1, 0]) : SmashProduct (∞ : S 1) (∞ : S 1)) = _
  rw [prodMap_topCell_boundary]
  exact mk_eq_base (Or.inl rfl)

/-- The whole wedge collapses onto the point of the `0`-cell `baseMap`. -/
theorem wedge_to_baseMap (p : S 1 × S 1) (hp : p ∈ wedge (∞ : S 1) (∞ : S 1)) :
    (Quot.mk _ p : SmashProduct (∞ : S 1) (∞ : S 1)) = baseMap (∞ : S 1) (∞ : S 1) 0 :=
  mk_eq_base hp

/-- Through `smashMap`, the boundary of the `2`-cell lands on the `0`-cell. -/
theorem smashMap_boundary :
    smashMap 2 (.inl topOff : smashCell (∞ : S 1) (∞ : S 1) 2) ![1, 0] =
      smashMap 0 (.inr ⟨rfl⟩ : smashCell (∞ : S 1) (∞ : S 1) 0) 0 :=
  cellMap_topOff_boundary

/-- Under `smashCW`, `S¹ ∧ S¹` has no `1`-cell and a `2`-cell. -/
theorem smash_sphere_cells :
    letI := smashCW (∞ : S 1) (∞ : S 1) torus_dichotomy
    IsEmpty (RelCWComplex.cell (univ : Set (SmashProduct (∞ : S 1) (∞ : S 1))) 1) ∧
      Nonempty (RelCWComplex.cell (univ : Set (SmashProduct (∞ : S 1) (∞ : S 1))) 2) :=
  ⟨smashCell_one_isEmpty, ⟨.inl topOff⟩⟩

/-- Under `smashCW`, `S¹ ∧ S¹` is a finite CW complex, so it has finitely many cells in all. -/
theorem smash_sphere_finite_cells :
    letI := smashCW (∞ : S 1) (∞ : S 1) torus_dichotomy
    Finite (Σ n, RelCWComplex.cell (univ : Set (SmashProduct (∞ : S 1) (∞ : S 1))) n) :=
  letI := smashCW (∞ : S 1) (∞ : S 1) torus_dichotomy
  haveI := finite_smashCW (x₀ := (∞ : S 1)) (y₀ := (∞ : S 1)) torus_dichotomy
  RelCWComplex.finite_cells_of_finite

/-- `S¹ ∧ S¹` (quotient topology of `Top`) is Hausdorff. -/
theorem smash_sphere_t2 : T2Space (SmashProduct (∞ : S 1) (∞ : S 1)) :=
  t2Space_smash _ _

/-- `S¹ ∧ S¹` lies in `W` (the first half of the conclusion of the main theorem). -/
theorem smash_sphere_isFiniteCW :
    IsFiniteCW ((sphereW 1).obj.smashProduct (sphereW 1).obj) :=
  (isFiniteCW_smash_of_base_cell (sphereW 1) (sphereW 1)
    ⟨OnePoint.cwComplex 1, sphere_finite 1, Sum.inl ⟨rfl⟩, rfl⟩
    ⟨OnePoint.cwComplex 1, sphere_finite 1, Sum.inl ⟨rfl⟩, rfl⟩).1

/-- `S¹ ∧ S¹ ∧ S²` lies in `W`: the basepoint clause of the conclusion lets the smash be repeated
(here with the smash on the left). -/
theorem smash_sphere_three_isFiniteCW :
    IsFiniteCW (((sphereW 1).obj.smashProduct (sphereW 1).obj).smashProduct (sphereW 2).obj) := by
  obtain ⟨h, C, hC, i, hi⟩ := isFiniteCW_smash_of_base_cell (sphereW 1) (sphereW 1)
    ⟨OnePoint.cwComplex 1, sphere_finite 1, Sum.inl ⟨rfl⟩, rfl⟩
    ⟨OnePoint.cwComplex 1, sphere_finite 1, Sum.inl ⟨rfl⟩, rfl⟩
  exact (isFiniteCW_smash_of_base_cell ⟨_, h⟩ (sphereW 2) ⟨C, hC, i, hi⟩
    ⟨OnePoint.cwComplex 2, sphere_finite 2, Sum.inl ⟨rfl⟩, rfl⟩).1

end FiniteCWSmashSanity
