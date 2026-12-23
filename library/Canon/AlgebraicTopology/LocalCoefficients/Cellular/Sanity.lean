import Canon.AlgebraicTopology.LocalCoefficients.Cellular
import Canon.Lemmas.LocalCoefficients.Singular
import Canon.Lemmas.Topology.Sheaves.ConstantSheaf
import Canon.Topology.CWComplex.Classical.Regular.Sanity
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Topology.LocallyConstant.Basic

universe u

open CategoryTheory Limits TopologicalSpace Opposite Topology SimplexCategory Simplicial

noncomputable section

namespace Topology.FiniteRegularCWComplex

/-- `X₋₁ = ∅`: `skeletonLTSet X 0` (cells of dimension `< 0`) is empty. Catches an off-by-one
skeleton `X_n` in place of `X_{n-1}`. Catalogue: qt-def-regular-cw-complex-finite. -/
theorem skeletonLTSet_zero (X : FiniteRegularCWComplex) : skeletonLTSet.{u} X 0 = ∅ := by
  ext x
  change (x.down : Fin X.ambientDim → ℝ) ∈ X.skeletonLT 0 ↔ _
  rw [← X.skeletonLT_eq 0]
  simp only [CharP.cast_eq_zero, CWComplex.skeletonLT_zero_eq_empty, Set.mem_empty_iff_false]

/-- Agreement with Mathlib's `RelCWComplex.skeletonLT`: the skeleta recorded in a complex, which
are the ones used for the cellular chains, are the skeleta of a CW structure on its carrier. A
point lies in `skeletonLTSet X n` exactly when it lies in the union of the cells of dimension
`< n` of the CW structure on the carrier that the complex asserts to exist.
Catalogue: qt-def-regular-cw-complex-finite. -/
theorem mem_skeletonLTSet_iff (X : FiniteRegularCWComplex) (n : ℕ) (x : toTop.{u}.obj X) :
    x ∈ skeletonLTSet X n ↔
      (x.down : Fin X.ambientDim → ℝ) ∈
        (RelCWComplex.skeletonLT X.carrier n : Set (Fin X.ambientDim → ℝ)) := by
  rw [X.skeletonLT_eq n]
  rfl

/-- Every point of the point complex lies in its skeleton of cells of dimension `< k`,
`k ≥ 1`. -/
theorem skeletonLTSet_pointComplex {k : ℕ} (hk : 1 ≤ k) :
    skeletonLTSet.{u} pointComplex k = Set.univ :=
  Set.eq_univ_of_forall fun z => by
    change ((z.down : pointComplex.carrier) : Fin pointComplex.ambientDim → ℝ) ∈
      pointComplex.skeletonLT k
    exact discreteCW_mem_skeletonLT (Set.univ : Set (Fin 0 → ℝ))
      Set.subsingleton_of_subsingleton.isDiscrete isClosed_univ z.down.2 hk

/-- The underlying space of a complex in `TopCat` carries the subspace topology of `ℝⁿ`: the
realisation is an embedding. Catches a realisation with the wrong (discrete) topology.
Catalogue: qt-def-strong-cellular-map-and-the-category-cell-of-finite-regular. -/
theorem isEmbedding_toTop (X : FiniteRegularCWComplex) :
    IsEmbedding (fun x : toTop.{u}.obj X => (x.down : Fin X.ambientDim → ℝ)) :=
  IsEmbedding.subtypeVal.comp Homeomorph.ulift.isEmbedding

/-- Every injective strong cellular continuous map `f : X ↪ X'` is a morphism of `Cell`.
Catalogue: qt-def-strong-cellular-map-and-the-category-cell-of-finite-regular. -/
theorem exists_hom_of_preimage_skeletonLT {X X' : FiniteRegularCWComplex}
    (f : C(X.carrier, X'.carrier)) (hi : Function.Injective f)
    (hf : ∀ n : ℕ, f ⁻¹' ((↑) ⁻¹' (RelCWComplex.skeletonLT X'.carrier n :
      Set (Fin X'.ambientDim → ℝ))) =
        (↑) ⁻¹' (RelCWComplex.skeletonLT X.carrier n : Set (Fin X.ambientDim → ℝ))) :
    ∃ g : X ⟶ X', g.1 = f :=
  ⟨⟨f, hi, fun n => by rw [← X.skeletonLT_eq n, ← X'.skeletonLT_eq n]; exact hf n⟩, rfl⟩

/-- Every morphism of `Cell` is a strong cellular map for the CW structures on the carriers whose
skeleta the two complexes keep. -/
theorem preimage_skeletonLT_hom {X X' : FiniteRegularCWComplex} (g : X ⟶ X') :
    ∀ n : ℕ, g.1 ⁻¹' ((↑) ⁻¹' (RelCWComplex.skeletonLT X'.carrier n :
      Set (Fin X'.ambientDim → ℝ))) =
        (↑) ⁻¹' (RelCWComplex.skeletonLT X.carrier n : Set (Fin X.ambientDim → ℝ)) := fun n => by
  rw [X.skeletonLT_eq n, X'.skeletonLT_eq n]
  exact g.2.2 n

/-- The morphisms of `Cell` are the injective strong cellular maps, whichever cell structures
with the kept skeleta are put on the two carriers: a continuous map `f : X → X'` underlies a
morphism exactly when it is injective and strong cellular for such a pair of CW structures. -/
theorem exists_hom_iff_preimage_skeletonLT {X X' : FiniteRegularCWComplex}
    (h : CWComplex X.carrier) (h' : CWComplex X'.carrier)
    (hs : ∀ n : ℕ, (letI := h;
      (RelCWComplex.skeletonLT X.carrier n : Set (Fin X.ambientDim → ℝ))) = X.skeletonLT n)
    (hs' : ∀ n : ℕ, (letI := h';
      (RelCWComplex.skeletonLT X'.carrier n : Set (Fin X'.ambientDim → ℝ))) = X'.skeletonLT n)
    (f : C(X.carrier, X'.carrier)) :
    (∃ g : X ⟶ X', g.1 = f) ↔
      Function.Injective f ∧ (letI := h; letI := h';
      ∀ n : ℕ, f ⁻¹' ((↑) ⁻¹' (RelCWComplex.skeletonLT X'.carrier n :
        Set (Fin X'.ambientDim → ℝ))) =
          (↑) ⁻¹' (RelCWComplex.skeletonLT X.carrier n : Set (Fin X.ambientDim → ℝ))) := by
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨g.2.1, fun n => ?_⟩
    rw [hs n, hs' n]
    exact g.2.2 n
  · rintro ⟨hi, hf⟩
    refine ⟨⟨f, hi, fun n => ?_⟩, rfl⟩
    rw [← hs n, ← hs' n]
    exact hf n

/-- Every morphism of `Cell` is injective (the source writes `f : X ↪ X'`).
Catalogue: qt-def-strong-cellular-map-and-the-category-cell-of-finite-regular. -/
theorem hom_injective {X X' : FiniteRegularCWComplex} (g : X ⟶ X') : Function.Injective g.1 :=
  g.2.1

/-- Every morphism of `Cell` reflects skeleta (`f⁻¹(X'ᵢ) ⊆ Xᵢ`). Catches a category of maps that
are cellular only in the weak sense.
Catalogue: qt-def-strong-cellular-map-and-the-category-cell-of-finite-regular. -/
theorem hom_mem_skeletonLT {X X' : FiniteRegularCWComplex} (g : X ⟶ X') (n : ℕ) (x : X.carrier)
    (hx : (g.1 x : Fin X'.ambientDim → ℝ) ∈ RelCWComplex.skeletonLT X'.carrier n) :
    (x : Fin X.ambientDim → ℝ) ∈ RelCWComplex.skeletonLT X.carrier n :=
  (Set.ext_iff.1 (preimage_skeletonLT_hom g n) x).1 hx

/-- (Degenerate) There is no morphism of `Cell` from two points to one point: the only continuous
map collapses the two points, and morphisms are injective (`f : X ↪ X'`). Catches a `Cell` whose
morphisms are all strong cellular maps.
Catalogue: qt-def-strong-cellular-map-and-the-category-cell-of-finite-regular. -/
theorem isEmpty_hom_twoPointComplex_pointComplex : IsEmpty (twoPointComplex ⟶ pointComplex) :=
  ⟨fun g => by
    have h0 : (fun _ => 0 : Fin 1 → ℝ) ∈ twoPoints := Set.mem_iUnion.2 ⟨false, rfl⟩
    have h1 : (fun _ => 1 : Fin 1 → ℝ) ∈ twoPoints := Set.mem_iUnion.2 ⟨true, rfl⟩
    have h := g.2.1 (a₁ := ⟨_, h0⟩) (a₂ := ⟨_, h1⟩)
      (Subtype.ext (Subsingleton.elim (α := Fin 0 → ℝ) _ _))
    have h' : (fun _ => 0 : Fin 1 → ℝ) = fun _ => 1 := congrArg Subtype.val h
    have h'' := congrFun h' 0
    norm_num at h''⟩

section Interval

open Metric

/-- The cells of the interval `Δ¹ ⊆ ℝ²`: two `0`-cells, one `1`-cell. -/
def intervalCell (n : ℕ) : Type :=
  match n with
  | 0 => Fin 2
  | 1 => Unit
  | _ + 2 => Empty

/-- The characteristic map of the `1`-cell, `x ↦ ((1 - x) / 2, (1 + x) / 2)`. -/
def intervalSegment (x : Fin 1 → ℝ) : Fin 2 → ℝ :=
  fun j => (1 + (2 * ((j : ℕ) : ℝ) - 1) * x 0) / 2

theorem continuous_intervalSegment : Continuous intervalSegment :=
  continuous_pi fun _ => by unfold intervalSegment; fun_prop

theorem intervalSegment_zero (x : Fin 1 → ℝ) : intervalSegment x 0 = (1 - x 0) / 2 := by
  simp [intervalSegment]; ring

theorem intervalSegment_one (x : Fin 1 → ℝ) : intervalSegment x 1 = (1 + x 0) / 2 := by
  simp [intervalSegment]; ring

theorem mem_ball_fin_one {x : Fin 1 → ℝ} : x ∈ ball (0 : Fin 1 → ℝ) 1 ↔ |x 0| < 1 := by
  rw [mem_ball_zero_iff, pi_norm_lt_iff one_pos, Fin.forall_fin_one, Real.norm_eq_abs]

theorem mem_closedBall_fin_one {x : Fin 1 → ℝ} :
    x ∈ closedBall (0 : Fin 1 → ℝ) 1 ↔ |x 0| ≤ 1 := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one, Fin.forall_fin_one,
    Real.norm_eq_abs]

theorem mem_sphere_fin_one {x : Fin 1 → ℝ} : x ∈ sphere (0 : Fin 1 → ℝ) 1 ↔ |x 0| = 1 := by
  have h1 := (mem_ball_fin_one (x := x))
  have h2 := (mem_closedBall_fin_one (x := x))
  rw [mem_ball_zero_iff] at h1
  rw [mem_closedBall_zero_iff] at h2
  rw [mem_sphere_zero_iff_norm]
  constructor
  · intro h; exact le_antisymm (h2.1 h.le) (not_lt.1 fun h' => (h ▸ h1.2 h').false)
  · intro h; exact le_antisymm (h2.2 h.le) (not_lt.1 fun h' => (h1.1 h').ne h)

theorem intervalSegment_injective : Function.Injective intervalSegment := fun x y h => by
  have := congrFun h 1
  rw [intervalSegment_one, intervalSegment_one] at this
  funext i
  rw [Subsingleton.elim i 0]
  linarith

theorem intervalSegment_mem_stdSimplex {x : Fin 1 → ℝ} (hx : x ∈ closedBall 0 1) :
    intervalSegment x ∈ stdSimplex ℝ (Fin 2) := by
  have := abs_le.1 (mem_closedBall_fin_one.1 hx)
  refine ⟨fun j => ?_, ?_⟩
  · fin_cases j
    · change 0 ≤ intervalSegment x 0; rw [intervalSegment_zero]; linarith
    · change 0 ≤ intervalSegment x 1; rw [intervalSegment_one]; linarith
  · rw [Fin.sum_univ_two, intervalSegment_zero, intervalSegment_one]; ring

theorem exists_intervalSegment_eq {y : Fin 2 → ℝ} (hy : y ∈ stdSimplex ℝ (Fin 2)) :
    ∃ x ∈ closedBall (0 : Fin 1 → ℝ) 1, intervalSegment x = y := by
  have hs : y 0 + y 1 = 1 := by simpa [Fin.sum_univ_two] using hy.2
  have h0 := hy.1 0
  have h1 := hy.1 1
  refine ⟨fun _ => y 1 - y 0, mem_closedBall_fin_one.2 (abs_le.2 ⟨by linarith, by linarith⟩), ?_⟩
  funext j
  fin_cases j
  · change intervalSegment _ 0 = y 0; rw [intervalSegment_zero]; linarith
  · change intervalSegment _ 1 = y 1; rw [intervalSegment_one]; linarith

theorem intervalSegment_pos {x : Fin 1 → ℝ} (hx : x ∈ ball 0 1) (j : Fin 2) :
    0 < intervalSegment x j := by
  have := abs_lt.1 (mem_ball_fin_one.1 hx)
  fin_cases j
  · change 0 < intervalSegment x 0; rw [intervalSegment_zero]; linarith
  · change 0 < intervalSegment x 1; rw [intervalSegment_one]; linarith

theorem intervalSegment_of_mem_sphere {x : Fin 1 → ℝ} (hx : x ∈ sphere 0 1) :
    ∃ j : Fin 2, intervalSegment x = Pi.single j 1 := by
  rcases abs_eq (zero_le_one' ℝ) |>.1 (mem_sphere_fin_one.1 hx) with h | h
  · refine ⟨1, funext fun j => ?_⟩
    fin_cases j
    · change intervalSegment x 0 = (Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 0
      rw [intervalSegment_zero, h, Pi.single_eq_of_ne (by decide)]; norm_num
    · change intervalSegment x 1 = (Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 1
      rw [intervalSegment_one, h, Pi.single_eq_same]; norm_num
  · refine ⟨0, funext fun j => ?_⟩
    fin_cases j
    · change intervalSegment x 0 = (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 0
      rw [intervalSegment_zero, h, Pi.single_eq_same]; norm_num
    · change intervalSegment x 1 = (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 1
      rw [intervalSegment_one, h, Pi.single_eq_of_ne (by decide)]; norm_num

/-- The `1`-cell as a partial equivalence from the open ball. -/
def intervalSegmentEquiv : PartialEquiv (Fin 1 → ℝ) (Fin 2 → ℝ) where
  toFun := intervalSegment
  invFun y := fun _ => y 1 - y 0
  source := ball 0 1
  target := {y | 0 < y 0 ∧ 0 < y 1 ∧ y 0 + y 1 = 1}
  map_source' x hx := ⟨intervalSegment_pos hx 0, intervalSegment_pos hx 1, by
    rw [intervalSegment_zero, intervalSegment_one]; ring⟩
  map_target' y hy := mem_ball_fin_one.2 (abs_lt.2 ⟨by linarith [hy.1, hy.2.1, hy.2.2],
    by linarith [hy.1, hy.2.1, hy.2.2]⟩)
  left_inv' x _ := by
    funext i
    rw [Subsingleton.elim i 0, intervalSegment_zero, intervalSegment_one]; ring
  right_inv' y hy := by
    funext j
    fin_cases j
    · change intervalSegment _ 0 = y 0; rw [intervalSegment_zero]; linarith [hy.2.2]
    · change intervalSegment _ 1 = y 1; rw [intervalSegment_one]; linarith [hy.2.2]

/-- The `0`-cell at the vertex `j` as a partial equivalence. -/
def intervalVertexEquiv (j : Fin 2) : PartialEquiv (Fin 0 → ℝ) (Fin 2 → ℝ) where
  toFun _ := Pi.single j 1
  invFun _ := 0
  source := ball 0 1
  target := {Pi.single j 1}
  map_source' _ _ := rfl
  map_target' _ _ := mem_ball_self one_pos
  left_inv' _ _ := Subsingleton.elim _ _
  right_inv' _ hy := hy.symm

/-- The characteristic maps of the interval. -/
def intervalMap (n : ℕ) (i : intervalCell n) : PartialEquiv (Fin n → ℝ) (Fin 2 → ℝ) :=
  match n, i with
  | 0, j => intervalVertexEquiv j
  | 1, _ => intervalSegmentEquiv
  | _ + 2, i => i.elim

theorem intervalVertexEquiv_image (j : Fin 2) {s : Set (Fin 0 → ℝ)} (hs : s.Nonempty) :
    intervalVertexEquiv j '' s = {Pi.single j 1} :=
  hs.image_const _

theorem pi_single_ne {i j : Fin 2} (h : i ≠ j) : (Pi.single i 1 : Fin 2 → ℝ) ≠ Pi.single j 1 :=
  fun e => by simpa [Pi.single_apply, h] using congrFun e i

theorem pi_single_not_mem_segment (j : Fin 2) :
    (Pi.single j 1 : Fin 2 → ℝ) ∉ intervalSegment '' ball 0 1 := by
  rintro ⟨x, hx, e⟩
  have h := intervalSegment_pos hx (1 - j)
  rw [e] at h
  fin_cases j <;> simp at h

theorem pi_single_mem_stdSimplex (j : Fin 2) :
    (Pi.single j 1 : Fin 2 → ℝ) ∈ stdSimplex ℝ (Fin 2) :=
  ⟨fun k => by rw [Pi.single_apply]; split_ifs <;> norm_num, by simp⟩

/-- The CW structure on `Δ¹ ⊆ ℝ²` with two `0`-cells and one `1`-cell. -/
@[instance_reducible]
def intervalCW : CWComplex (stdSimplex ℝ (Fin 2)) :=
  CWComplex.mkFinite _ intervalCell intervalMap
    (Filter.eventually_atTop.2 ⟨2, fun n hn => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      exact (inferInstance : IsEmpty Empty)⟩)
    (fun n => match n with
      | 0 => (inferInstance : Finite (Fin 2))
      | 1 => (inferInstance : Finite Unit)
      | _ + 2 => (inferInstance : Finite Empty))
    (fun n i => match n, i with
      | 0, _ => rfl
      | 1, _ => rfl
      | _ + 2, i => i.elim)
    (fun n i => match n, i with
      | 0, _ => continuousOn_const
      | 1, _ => continuous_intervalSegment.continuousOn
      | _ + 2, i => i.elim)
    (fun n i => match n, i with
      | 0, _ => continuousOn_const
      | 1, _ => (show Continuous fun y : Fin 2 → ℝ => (fun _ => y 1 - y 0 : Fin 1 → ℝ) by
          fun_prop).continuousOn
      | _ + 2, i => i.elim)
    (by
      rintro ⟨n, i⟩ - ⟨m, j⟩ - hne
      rcases n with _ | _ | n <;> rcases m with _ | _ | m
      · have hij : i ≠ j := fun h => hne (congrArg (Sigma.mk 0) h)
        change Disjoint (intervalVertexEquiv i '' ball 0 1) (intervalVertexEquiv j '' ball 0 1)
        rw [intervalVertexEquiv_image i ⟨0, mem_ball_self one_pos⟩,
          intervalVertexEquiv_image j ⟨0, mem_ball_self one_pos⟩]
        exact Set.disjoint_singleton.2 (pi_single_ne hij)
      · change Disjoint (intervalVertexEquiv i '' ball 0 1) (intervalSegment '' ball 0 1)
        rw [intervalVertexEquiv_image i ⟨0, mem_ball_self one_pos⟩]
        exact Set.disjoint_singleton_left.2 (pi_single_not_mem_segment i)
      · exact j.elim
      · change Disjoint (intervalSegment '' ball 0 1) (intervalVertexEquiv j '' ball 0 1)
        rw [intervalVertexEquiv_image j ⟨0, mem_ball_self one_pos⟩]
        exact Set.disjoint_singleton_right.2 (pi_single_not_mem_segment j)
      · exact (hne rfl).elim
      · exact j.elim
      · exact i.elim
      · exact i.elim
      · exact i.elim)
    (fun n i => match n, i with
      | 0, _ => fun x hx => by
        rw [mem_sphere_zero_iff_norm, Subsingleton.elim x 0, norm_zero] at hx
        exact (zero_ne_one hx).elim
      | 1, _ => fun x hx => by
        obtain ⟨j, e⟩ := intervalSegment_of_mem_sphere hx
        refine Set.mem_iUnion₂.2 ⟨0, Nat.one_pos, Set.mem_iUnion.2 ⟨j, ?_⟩⟩
        change intervalSegment x ∈ intervalVertexEquiv j '' closedBall 0 1
        rw [intervalVertexEquiv_image j ⟨0, mem_closedBall_self zero_le_one⟩, e]
        rfl
      | _ + 2, i => i.elim)
    (by
      ext y
      constructor
      · intro hy
        obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hy
        obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hn
        rcases n with _ | _ | n
        · change y ∈ intervalVertexEquiv i '' closedBall 0 1 at hi
          rw [intervalVertexEquiv_image i ⟨0, mem_closedBall_self zero_le_one⟩] at hi
          rw [hi]
          exact pi_single_mem_stdSimplex (i : Fin 2)
        · obtain ⟨x, hx, rfl⟩ := hi
          exact intervalSegment_mem_stdSimplex hx
        · exact i.elim
      · intro hy
        obtain ⟨x, hx, e⟩ := exists_intervalSegment_eq hy
        exact Set.mem_iUnion.2 ⟨1, Set.mem_iUnion.2 ⟨(), x, hx, e⟩⟩)

theorem exists_mem_sphere_intervalSegment_eq (j : Fin 2) :
    ∃ x ∈ sphere (0 : Fin 1 → ℝ) 1, intervalSegment x = Pi.single j 1 := by
  fin_cases j
  · refine ⟨fun _ => -1, mem_sphere_fin_one.2 (by norm_num), funext fun k => ?_⟩
    fin_cases k
    · change intervalSegment _ 0 = (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 0
      rw [intervalSegment_zero, Pi.single_eq_same]; norm_num
    · change intervalSegment _ 1 = (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 1
      rw [intervalSegment_one, Pi.single_eq_of_ne (by decide)]; norm_num
  · refine ⟨fun _ => 1, mem_sphere_fin_one.2 (by norm_num), funext fun k => ?_⟩
    fin_cases k
    · change intervalSegment _ 0 = (Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 0
      rw [intervalSegment_zero, Pi.single_eq_of_ne (by decide)]; norm_num
    · change intervalSegment _ 1 = (Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 1
      rw [intervalSegment_one, Pi.single_eq_same]; norm_num

theorem intervalCW_finite : letI := intervalCW; RelCWComplex.Finite (stdSimplex ℝ (Fin 2)) := by
  let _ := intervalCW
  have : RelCWComplex.FiniteDimensional (stdSimplex ℝ (Fin 2)) :=
    ⟨Filter.eventually_atTop.2 ⟨2, fun n hn => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      exact (inferInstance : IsEmpty Empty)⟩⟩
  have : RelCWComplex.FiniteType (stdSimplex ℝ (Fin 2)) :=
    ⟨fun n => match n with
      | 0 => (inferInstance : Finite (Fin 2))
      | 1 => (inferInstance : Finite Unit)
      | _ + 2 => (inferInstance : Finite Empty)⟩
  exact RelCWComplex.finite_of_finiteDimensional_finiteType _

theorem intervalCW_cellFrontier_eq :
    letI := intervalCW
    ∀ (n : ℕ) (i : RelCWComplex.cell (stdSimplex ℝ (Fin 2)) n),
      ∃ I : ∀ m, Set (RelCWComplex.cell (stdSimplex ℝ (Fin 2)) m),
        RelCWComplex.cellFrontier n i = ⋃ (m < n) (j ∈ I m), RelCWComplex.closedCell m j := by
  let _ := intervalCW
  intro n i
  rcases n with _ | _ | n
  · exact ⟨fun _ => ∅, by simp [RelCWComplex.cellFrontier_zero_eq_empty]⟩
  · refine ⟨fun _ => Set.univ, ?_⟩
    ext y
    simp only [Set.mem_iUnion, Set.mem_univ, exists_prop, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨j, e⟩ := intervalSegment_of_mem_sphere hx
      refine ⟨0, Nat.one_pos, j, ?_⟩
      change intervalSegment x ∈ intervalVertexEquiv j '' closedBall 0 1
      rw [intervalVertexEquiv_image j ⟨0, mem_closedBall_self zero_le_one⟩, e]
      rfl
    · rintro ⟨m, hm, j, hj⟩
      obtain rfl : m = 0 := by omega
      change y ∈ intervalVertexEquiv j '' closedBall 0 1 at hj
      rw [intervalVertexEquiv_image j ⟨0, mem_closedBall_self zero_le_one⟩] at hj
      obtain ⟨x, hx, e⟩ := exists_mem_sphere_intervalSegment_eq j
      exact ⟨x, hx, e.trans hj.symm⟩
  · exact i.elim

/-- The interval `Δ¹ ⊆ ℝ²` with two `0`-cells and one `1`-cell. -/
def intervalComplex : FiniteRegularCWComplex where
  ambientDim := 2
  carrier := stdSimplex ℝ (Fin 2)
  skeletonLT k := letI := intervalCW
    (RelCWComplex.skeletonLT (stdSimplex ℝ (Fin 2)) k : Set (Fin 2 → ℝ))
  exists_cwComplex := ⟨intervalCW, intervalCW_finite, intervalCW_cellFrontier_eq, fun _ => rfl⟩

theorem mem_skeletonLTSet_intervalComplex_one {x : toTop.{u}.obj intervalComplex} :
    x ∈ skeletonLTSet intervalComplex 1 ↔ ∃ j : Fin 2, (x.down.1 : Fin 2 → ℝ) = Pi.single j 1 := by
  let _ := intervalCW
  change (x.down.1 : Fin 2 → ℝ) ∈
    (RelCWComplex.skeletonLT (stdSimplex ℝ (Fin 2)) (1 : ℕ) : Set (Fin 2 → ℝ)) ↔ _
  rw [RelCWComplex.coe_skeletonLT, Set.empty_union]
  constructor
  · intro h
    obtain ⟨m, h⟩ := Set.mem_iUnion.1 h
    obtain ⟨hm, h⟩ := Set.mem_iUnion.1 h
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 h
    obtain rfl : m = 0 := by
      have : m < 1 := by exact_mod_cast hm
      omega
    change _ ∈ intervalVertexEquiv j '' closedBall 0 1 at hj
    rw [intervalVertexEquiv_image j ⟨0, mem_closedBall_self zero_le_one⟩] at hj
    exact ⟨j, hj⟩
  · rintro ⟨j, hj⟩
    refine Set.mem_iUnion.2 ⟨0, Set.mem_iUnion.2 ⟨by norm_num, Set.mem_iUnion.2 ⟨j, ?_⟩⟩⟩
    change _ ∈ intervalVertexEquiv j '' closedBall 0 1
    rw [intervalVertexEquiv_image j ⟨0, mem_closedBall_self zero_le_one⟩]
    exact hj

theorem mem_skeletonLTSet_intervalComplex_two (x : toTop.{u}.obj intervalComplex) :
    x ∈ skeletonLTSet intervalComplex 2 := by
  let _ := intervalCW
  change (x.down.1 : Fin 2 → ℝ) ∈
    (RelCWComplex.skeletonLT (stdSimplex ℝ (Fin 2)) (2 : ℕ) : Set (Fin 2 → ℝ))
  rw [RelCWComplex.coe_skeletonLT]
  obtain ⟨y, hy, e⟩ := exists_intervalSegment_eq x.down.2
  refine Or.inr (Set.mem_iUnion₂.2 ⟨1, by norm_num, Set.mem_iUnion.2 ⟨(), y, hy, e⟩⟩)

end Interval

/-- Every point of the point complex lies in its recorded skeleton of cells of dimension
`< k`, `k ≥ 1`. -/
theorem mem_skeletonLT_pointComplex (x : Fin 0 → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    x ∈ pointComplex.skeletonLT k :=
  discreteCW_mem_skeletonLT (Set.univ : Set (Fin 0 → ℝ))
    Set.subsingleton_of_subsingleton.isDiscrete isClosed_univ (Set.mem_univ x) hk

/-- A point of the interval complex lies in its recorded skeleton of cells of dimension
`< 1` exactly when it is one of the two vertices. -/
theorem mem_skeletonLT_intervalComplex_one {v : Fin 2 → ℝ} (hv : v ∈ stdSimplex ℝ (Fin 2)) :
    v ∈ intervalComplex.skeletonLT 1 ↔ ∃ j : Fin 2, v = Pi.single j 1 :=
  mem_skeletonLTSet_intervalComplex_one.{0} (x := ⟨⟨v, hv⟩⟩)

/-- The recorded skeleta of a complex increase. -/
theorem skeletonLT_subset_of_le (X : FiniteRegularCWComplex) {m n : ℕ} (h : m ≤ n) :
    X.skeletonLT m ⊆ X.skeletonLT n := by
  rw [← X.skeletonLT_eq m, ← X.skeletonLT_eq n]
  exact RelCWComplex.skeletonLT_mono (Nat.cast_le.2 h)

/-- The recorded skeleton of cells of dimension `< 0` is empty. -/
theorem skeletonLT_zero_eq_empty (X : FiniteRegularCWComplex) : X.skeletonLT 0 = ∅ := by
  rw [← X.skeletonLT_eq 0]
  simp only [CharP.cast_eq_zero, CWComplex.skeletonLT_zero_eq_empty]

end Topology.FiniteRegularCWComplex

namespace TopCat

open Topology FiniteRegularCWComplex

/-- (Degenerate) Over the empty space every object of `Cell_Y` has an empty complex. Catches a
`Cell_Y` whose objects are not complexes mapping to `Y`.
Catalogue: qt-con-the-category-cell-y-of-cell-complexes-mapping-to-a-space-y. -/
theorem CellOver.isEmpty_left_of_isEmpty {Y : TopCat.{u}} [IsEmpty Y] (P : CellOver Y) :
    IsEmpty (toTop.{u}.obj P.left) :=
  ⟨fun x => isEmptyElim (P.hom x)⟩

/-- (Degenerate) Two point complexes over distinct points `y₀ ≠ y₁` of `Y` have no morphism
between them in `Cell_Y`: morphisms commute with the maps to `Y`. Catches a `Cell_Y` whose
morphisms need not lie over `Y`.
Catalogue: qt-con-the-category-cell-y-of-cell-complexes-mapping-to-a-space-y. -/
theorem CellOver.isEmpty_hom_of_ne {Y : TopCat.{u}} {y₀ y₁ : Y} (h : y₀ ≠ y₁) :
    IsEmpty ((CostructuredArrow.mk
        (TopCat.ofHom (ContinuousMap.const (toTop.obj pointComplex) y₀)) : CellOver Y) ⟶
      CostructuredArrow.mk (TopCat.ofHom (ContinuousMap.const (toTop.obj pointComplex) y₁))) :=
  ⟨fun α => h (congrArg (fun k : toTop.obj pointComplex ⟶ Y => k ⟨⟨0, Set.mem_univ _⟩⟩)
    (CostructuredArrow.w α)).symm⟩

/-- (Degenerate) Over one point `y` of `Y` there is no morphism of `Cell_Y` from the two-point
complex to the point complex, both mapped constantly to `y`: the morphisms of `Cell_Y` are the
injective strong cellular maps over `Y`, and two points have no injective map to one. Catches a
`Cell_Y` built on all strong cellular maps.
Catalogue: qt-con-the-category-cell-y-of-cell-complexes-mapping-to-a-space-y. -/
theorem CellOver.isEmpty_hom_twoPoints_point {Y : TopCat.{u}} (y : Y) :
    IsEmpty ((CostructuredArrow.mk
        (TopCat.ofHom (ContinuousMap.const (toTop.obj twoPointComplex) y)) : CellOver Y) ⟶
      CostructuredArrow.mk (TopCat.ofHom (ContinuousMap.const (toTop.obj pointComplex) y))) :=
  ⟨fun α => isEmpty_hom_twoPointComplex_pointComplex.false α.left⟩

/-- Characterisation of the morphisms of `Cell_Y`, free of any choice: a continuous map `g` between
the complexes of two objects `(X, f)`, `(X', f')` underlies a morphism exactly when it is
injective, the preimage of each recorded skeleton of `X'` (`FiniteRegularCWComplex.skeletonLT`,
cells of dimension `< n`) is the recorded skeleton of `X`, and `f' ∘ g = f`.
Catalogue: qt-con-the-category-cell-y-of-cell-complexes-mapping-to-a-space-y. -/
theorem CellOver.exists_hom_iff {Y : TopCat.{u}} (P Q : CellOver Y)
    (g : C(P.left.carrier, Q.left.carrier)) :
    (∃ α : P ⟶ Q, α.left.1 = g) ↔ Function.Injective g ∧
      (∀ n : ℕ, g ⁻¹' ((↑) ⁻¹' Q.left.skeletonLT n) = (↑) ⁻¹' P.left.skeletonLT n) ∧
      ∀ x : P.left.carrier, Q.hom ⟨g x⟩ = P.hom ⟨x⟩ := by
  constructor
  · rintro ⟨α, rfl⟩
    exact ⟨α.left.2.1, α.left.2.2, fun x =>
      congrArg (fun k : toTop.obj P.left ⟶ Y => k ⟨x⟩) (CostructuredArrow.w α)⟩
  · rintro ⟨hi, hs, hw⟩
    refine ⟨CostructuredArrow.homMk ⟨g, hi, hs⟩ ?_, rfl⟩
    ext x
    exact hw x.down

/-- A morphism of `Cell_Y` that is not an identity: over a point `y` of `Y`, the inclusion of the
point complex as the vertex `e_j` of the interval complex `Δ¹` is injective and strong cellular
(the vertex is a `0`-cell), so it underlies a morphism from the point complex over `y` to the
interval over `y`.
Catalogue: qt-con-the-category-cell-y-of-cell-complexes-mapping-to-a-space-y. -/
theorem CellOver.exists_hom_point_interval_vertex {Y : TopCat.{u}} (y : Y) (j : Fin 2) :
    ∃ α : (CostructuredArrow.mk
        (TopCat.ofHom (ContinuousMap.const (toTop.obj pointComplex) y)) : CellOver Y) ⟶
      CostructuredArrow.mk (TopCat.ofHom (ContinuousMap.const (toTop.obj intervalComplex) y)),
      ∀ x, ((α.left.1 x).1 : Fin 2 → ℝ) = Pi.single j 1 := by
  refine ((CellOver.exists_hom_iff
    (CostructuredArrow.mk (TopCat.ofHom (ContinuousMap.const (toTop.obj pointComplex) y)))
    (CostructuredArrow.mk (TopCat.ofHom (ContinuousMap.const (toTop.obj intervalComplex) y)))
    (ContinuousMap.const _ ⟨Pi.single j 1, pi_single_mem_stdSimplex j⟩)).2
      ⟨fun a b _ => Subtype.ext (Subsingleton.elim (α := Fin 0 → ℝ) _ _), fun n => ?_,
        fun _ => rfl⟩).imp fun α hα x => by rw [hα]; rfl
  ext x
  rcases n with _ | n
  · change (Pi.single j 1 : Fin 2 → ℝ) ∈ intervalComplex.skeletonLT 0 ↔
      x.1 ∈ pointComplex.skeletonLT 0
    rw [skeletonLT_zero_eq_empty, skeletonLT_zero_eq_empty]
    exact Iff.rfl
  · change (Pi.single j 1 : Fin 2 → ℝ) ∈ intervalComplex.skeletonLT (n + 1) ↔
      x.1 ∈ pointComplex.skeletonLT (n + 1)
    exact ⟨fun _ => mem_skeletonLT_pointComplex _ (by omega), fun _ =>
      skeletonLT_subset_of_le intervalComplex (by omega : 1 ≤ n + 1)
        ((mem_skeletonLT_intervalComplex_one (pi_single_mem_stdSimplex j)).2 ⟨j, rfl⟩)⟩

/-- Non-example: over a point `y` of `Y`, the map of the point complex to the midpoint of the
interval complex `Δ¹` is continuous, injective and lies over `Y`, but underlies no morphism of
`Cell_Y`: the midpoint lies in the open `1`-cell, so the preimage of the `0`-skeleton of the
interval is empty, not the point. The morphisms are the maps that respect the cells.
Catalogue: qt-con-the-category-cell-y-of-cell-complexes-mapping-to-a-space-y. -/
theorem CellOver.not_exists_hom_point_interval_midpoint {Y : TopCat.{u}} (y : Y) :
    ¬ ∃ α : (CostructuredArrow.mk
        (TopCat.ofHom (ContinuousMap.const (toTop.obj pointComplex) y)) : CellOver Y) ⟶
      CostructuredArrow.mk (TopCat.ofHom (ContinuousMap.const (toTop.obj intervalComplex) y)),
      ∀ x, ((α.left.1 x).1 : Fin 2 → ℝ) = fun _ => 1 / 2 := by
  rintro ⟨α, hα⟩
  have hm : (fun _ => 1 / 2 : Fin 2 → ℝ) ∈ stdSimplex ℝ (Fin 2) :=
    ⟨fun _ => by norm_num, by rw [Fin.sum_univ_two]; norm_num⟩
  have h := ((CellOver.exists_hom_iff _ _ α.left.1).1 ⟨α, rfl⟩).2.1 1
  have hx := Set.ext_iff.1 h ⟨0, Set.mem_univ _⟩
  have h1 : ((α.left.1 ⟨0, Set.mem_univ _⟩).1 : Fin 2 → ℝ) ∈ intervalComplex.skeletonLT 1 :=
    hx.2 (mem_skeletonLT_pointComplex _ le_rfl)
  rw [hα] at h1
  obtain ⟨j, hj⟩ := (mem_skeletonLT_intervalComplex_one hm).1 h1
  have := congrFun hj j
  simp only [Pi.single_eq_same] at this
  norm_num at this

end TopCat

namespace TopCat.Sheaf

open Topology FiniteRegularCWComplex

variable {K : Type u} [Field K] {Y : TopCat.{u}} (E : Y.Sheaf (ModuleCat.{u} K))
  {Z : TopCat.{u}} (φ : Z ⟶ Y)

/-- A chain complex of `K`-modules whose terms vanish is zero. -/
theorem isZero_of_isZero_X (C : ChainComplex (ModuleCat.{u} K) ℕ) (h : ∀ n, IsZero (C.X n)) :
    IsZero C :=
  (IsZero.iff_id_eq_zero _).2 (by ext n : 1; exact (h n).eq_of_src _ _)

/-- The germs of one section `u` of `E` over an open set containing the image of `σ` form a
section of `σ*E`. Catches sections of the pullback taken to be pullbacks of global sections of
`E` only, which loses every local system without global sections.
Catalogue: qt-def-singular-homology-with-local-coefficients. -/
theorem pullbackSections.germ_mem {T : Type*} [TopologicalSpace T] (σ : C(T, Y)) (U : Opens Y)
    (hU : ∀ t, σ t ∈ U) (u : E.presheaf.obj (op U)) :
    (fun t => (E.presheaf.germ U (σ t) (hU t)).hom u) ∈ E.pullbackSections σ :=
  Submodule.subset_span fun _ => ⟨U, u, Set.univ, Filter.univ_mem, fun t' _ => ⟨hU t', rfl⟩⟩

/-- Sections of `σ*E` are exactly the germ families that near every point are the germs of one
section of `E`: the span in the definition adds no non-local family. Catches sections of the
pullback taken to be all germ families (`pullbackSections := ⊤`).
Catalogue: qt-def-singular-homology-with-local-coefficients. -/
theorem pullbackSections.mem_iff {T : Type*} [TopologicalSpace T] (σ : C(T, Y))
    (s : ∀ t, E.presheaf.stalk (σ t)) :
    s ∈ E.pullbackSections σ ↔ ∀ t, ∃ (U : Opens Y) (u : E.presheaf.obj (op U)), ∃ W ∈ 𝓝 t,
      ∀ t' ∈ W, ∃ h : σ t' ∈ U, s t' = (E.presheaf.germ U (σ t') h).hom u := by
  refine ⟨fun hs => ?_, fun hs => Submodule.subset_span hs⟩
  induction hs using Submodule.span_induction with
  | mem x hx => exact hx
  | zero =>
    intro t
    refine ⟨⊤, 0, Set.univ, Filter.univ_mem, fun t' _ => ⟨_root_.trivial, ?_⟩⟩
    rw [map_zero]
    rfl
  | add x y _ _ hx hy =>
    intro t
    obtain ⟨U, u, W, hW, h⟩ := hx t
    obtain ⟨U', u', W', hW', h'⟩ := hy t
    refine ⟨U ⊓ U', (E.presheaf.map (homOfLE inf_le_left).op).hom u +
      (E.presheaf.map (homOfLE inf_le_right).op).hom u', W ∩ W', Filter.inter_mem hW hW', ?_⟩
    rintro t' ⟨ht, ht'⟩
    obtain ⟨hU, e⟩ := h t' ht
    obtain ⟨hU', e'⟩ := h' t' ht'
    refine ⟨Opens.mem_inf.2 ⟨hU, hU'⟩, ?_⟩
    have r : ∀ (V : Opens Y) (i : U ⊓ U' ⟶ V) (hV : σ t' ∈ V) (v : E.presheaf.obj (op V)),
        (E.presheaf.germ (U ⊓ U') (σ t') (Opens.mem_inf.2 ⟨hU, hU'⟩)).hom
          ((E.presheaf.map i.op).hom v) = (E.presheaf.germ V (σ t') hV).hom v :=
      fun V i hV v => congrArg (fun k => k.hom v) (E.presheaf.germ_res i (σ t') _)
    rw [map_add, r U _ hU, r U' _ hU', Pi.add_apply, e, e']
  | smul c x _ hx =>
    intro t
    obtain ⟨U, u, W, hW, h⟩ := hx t
    refine ⟨U, c • u, W, hW, fun t' ht => ?_⟩
    obtain ⟨hU, e⟩ := h t' ht
    exact ⟨hU, by rw [map_smul, Pi.smul_apply, e]⟩

/-- On a discrete space every family of germs is a section of `σ*E`: a section has to be given
by a section of `E` near each point only, not by one section of `E` over a neighbourhood of the
image. Catches sections of the pullback taken to be the germ families of single sections of `E`
(no passage to the associated sheaf): see `pullbackSections.update_mem_bool`.
Catalogue: qt-def-singular-homology-with-local-coefficients. -/
theorem pullbackSections.eq_top_of_discreteTopology {T : Type*} [TopologicalSpace T]
    [DiscreteTopology T] (σ : C(T, Y)) : E.pullbackSections σ = ⊤ := by
  refine eq_top_iff.2 fun s _ => (pullbackSections.mem_iff E σ s).2 fun t => ?_
  obtain ⟨U, m, u, hu⟩ := Presheaf.exists_germ_eq E.presheaf (s t)
  refine ⟨U, u, {t}, mem_nhds_discrete.2 (Set.mem_singleton t), ?_⟩
  rintro t' rfl
  exact ⟨m, hu.symm⟩

/-- Over the point, a section of `σ*E` is a locally constant family in the stalk `E_pt`: near
every `t` it equals its value at `t`. Catches `pullbackSections := ⊤`: for `T = [0, 1]` and
`v ≠ 0` in `E_pt`, the family equal to `0` on `[0, 1/2)` and to `v` elsewhere is a germ family
that is not locally constant.
Catalogue: qt-def-singular-homology-with-local-coefficients. -/
theorem pullbackSections.eventually_eq_punit
    (E : (TopCat.of PUnit.{u + 1}).Sheaf (ModuleCat.{u} K)) {T : Type*} [TopologicalSpace T]
    (σ : C(T, TopCat.of PUnit.{u + 1})) (s : ∀ t, E.presheaf.stalk (σ t))
    (hs : s ∈ E.pullbackSections σ) :
    ∀ t, ∀ᶠ t' in 𝓝 t, (s t' : E.presheaf.stalk PUnit.unit) = s t := by
  intro t
  obtain ⟨U, u, W, hW, h⟩ := (pullbackSections.mem_iff E σ s).1 hs t
  obtain ⟨hU, e⟩ := h t (mem_of_mem_nhds hW)
  filter_upwards [hW] with t' ht'
  obtain ⟨hU', e'⟩ := h t' ht'
  exact e'.trans e.symm

/-- (Degenerate) A space with no points has no nonzero singular chains.
Catalogue: qt-def-singular-homology-with-local-coefficients. -/
theorem singularChains_eq_zero_of_isEmpty [IsEmpty Z] (n : SimplexCategory)
    (c : E.singularChains φ n) : c = 0 :=
  DFinsupp.ext fun p => isEmptyElim (p.1.1 (Classical.arbitrary _))

/-- The singular chain complex of an empty space is zero. -/
theorem isZero_singularChainComplex_of_isEmpty [IsEmpty Z] : IsZero (E.singularChainComplex φ) :=
  isZero_of_isZero_X _ fun _ => @ModuleCat.isZero_of_subsingleton _ _ _
    ⟨fun a b => (E.singularChains_eq_zero_of_isEmpty φ _ a).trans
      (E.singularChains_eq_zero_of_isEmpty φ _ b).symm⟩

/-- (Degenerate) Singular homology with local coefficients of the empty space vanishes in every
degree. Catches a constant contribution (an augmentation) in degree `0`.
Catalogue: qt-def-singular-homology-with-local-coefficients. -/
theorem isZero_singularHomology_of_isEmpty [IsEmpty Y] (n : ℕ) :
    IsZero (E.singularHomology n) :=
  (HomologicalComplex.homologyFunctor _ _ n).map_isZero
    (E.isZero_singularChainComplex_of_isEmpty (𝟙 Y))

open scoped Classical in
/-- The inclusion of chains `C_*(A; E) → C_*(B; E)` is injective in each degree. -/
theorem subsetChainMap_f_injective {A B : Set Z} (h : A ⊆ B) (n : ℕ) :
    Function.Injective ((E.subsetChainMap φ h).f n).hom := by
  let G : TopCat.of A ⟶ TopCat.of B := TopCat.ofHom ⟨Set.inclusion h, continuous_inclusion h⟩
  have w : G ≫ (subsetInclusion B ≫ φ) = (subsetInclusion A ≫ φ) ≫ 𝟙 Y := rfl
  let F : E.singularChains (subsetInclusion A ≫ φ) ⦋n⦌ →ₗ[K]
      E.singularChains (subsetInclusion B ≫ φ) ⦋n⦌ := ((E.subsetChainMap φ h).f n).hom
  have hF : ∀ (q : SingularSimplex (subsetInclusion A ≫ φ) ⦋n⦌) (s : E.pullbackSections q.1.2),
      F (DFinsupp.single q s) =
        DFinsupp.single (q.map G w) ((HomOver.id E).mapSections q.1.2 s) :=
    fun q s => DFinsupp.lsum_single ℕ _ _ _
  have key : ∀ (p : SingularSimplex (subsetInclusion A ≫ φ) ⦋n⦌)
      (c : E.singularChains (subsetInclusion A ≫ φ) ⦋n⦌), F c (p.map G w) = c p := by
    intro p c
    induction c using DFinsupp.induction with
    | h0 => rw [map_zero]; rfl
    | ha q s c _ _ ih =>
      rw [map_add, DFinsupp.add_apply, DFinsupp.add_apply, ih, hF]
      congr 1
      by_cases hqp : q = p
      · subst hqp
        rw [DFinsupp.single_eq_same]
        exact DFinsupp.single_eq_same
      · have hne : q.map G w ≠ p.map G w := fun e => hqp (Subtype.ext (Prod.ext
          (ContinuousMap.ext fun t => Set.inclusion_injective h
            (congrArg (fun r : SingularSimplex (subsetInclusion B ≫ φ) ⦋n⦌ => r.1.1 t) e))
          (congrArg (fun r : SingularSimplex (subsetInclusion B ≫ φ) ⦋n⦌ => r.1.2) e)))
        have h1 : (DFinsupp.single (q.map G w) ((HomOver.id E).mapSections q.1.2 s) :
            E.singularChains (subsetInclusion B ≫ φ) ⦋n⦌) (p.map G w) = 0 := by
          first
            | exact DFinsupp.single_eq_of_ne hne
            | exact DFinsupp.single_eq_of_ne (Ne.symm hne)
        have h2 : (DFinsupp.single q s : E.singularChains (subsetInclusion A ≫ φ) ⦋n⦌) p = 0 := by
          first
            | exact DFinsupp.single_eq_of_ne hqp
            | exact DFinsupp.single_eq_of_ne (Ne.symm hqp)
        rw [h1, h2]
        rfl
  intro a b hab
  exact DFinsupp.ext fun p => (key p a).symm.trans
    ((congrArg (fun x : E.singularChains (subsetInclusion B ≫ φ) ⦋n⦌ => x (p.map G w))
      (hab : F a = F b)).trans (key p b))

/-- The pair sequence `0 → C_*(A; E) → C_*(B; E) → C_*(B, A; E) → 0` is short exact (from which the long exact sequence below follows).
Catalogue: qt-def-singular-homology-with-local-coefficients. -/
theorem pairShortComplex_shortExact {A B : Set Z} (h : A ⊆ B) :
    (E.pairShortComplex φ h).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _))
    (HomologicalComplex.mono_of_mono_f _ fun n =>
      (ModuleCat.mono_iff_injective _).2 (E.subsetChainMap_f_injective φ h n))
    (epi_of_isColimit_cofork (colimit.isColimit _))

/-- Exactness of the pair sequence at `Hₙ(B; E)`: the image of `Hₙ(A; E) → Hₙ(B; E)` is the
kernel of `Hₙ(B; E) → Hₙ(B, A; E)`. Catches a relative homology that is not the homology of the
quotient `C_*(B)/C_*(A)`, or a wrong map `relHomologyπ`.
Catalogue: qt-def-singular-homology-with-local-coefficients. -/
theorem range_homologyMap_subsetChainMap_eq_ker_relHomologyπ {A B : Set Z} (h : A ⊆ B) (n : ℕ) :
    LinearMap.range (HomologicalComplex.homologyMap (E.subsetChainMap φ h) n).hom =
      LinearMap.ker (E.relHomologyπ φ h n).hom :=
  (ShortComplex.moduleCat_exact_iff_range_eq_ker _).1
    ((E.pairShortComplex_shortExact φ h).homology_exact₂ n)

/-- Exactness of the pair sequence at `Hₙ₊₁(B, A; E)`: the image of
`Hₙ₊₁(B; E) → Hₙ₊₁(B, A; E)` is the kernel of the connecting map `Hₙ₊₁(B, A; E) → Hₙ(A; E)`.
Catches a connecting map that is not that of the pair.
Catalogue: qt-def-singular-homology-with-local-coefficients. -/
theorem range_relHomologyπ_eq_ker_relHomologyδ {A B : Set Z} (h : A ⊆ B) (n : ℕ) :
    LinearMap.range (E.relHomologyπ φ h (n + 1)).hom =
      LinearMap.ker (E.relHomologyδ φ h n).hom :=
  (ShortComplex.moduleCat_exact_iff_range_eq_ker _).1
    ((E.pairShortComplex_shortExact φ h).homology_exact₃ (n + 1) n rfl)

open scoped Classical in
/-- (Degenerate) `Hₙ(B, B; E) = 0` in every degree. Catches a relative homology that ignores the
subspace (the homology of `C_*(B)`).
Catalogue: qt-def-singular-homology-with-local-coefficients. -/
theorem isZero_relHomology_self (B : Set Z) (n : ℕ) :
    IsZero (E.relHomology φ B B subset_rfl n) := by
  have key : ∀ (m : ℕ) (p : SingularSimplex (subsetInclusion B ≫ φ) ⦋m⦌)
      (s : E.pullbackSections p.1.2),
      ((E.subsetChainMap φ (subset_refl B)).f m).hom (DFinsupp.single p s) =
        DFinsupp.single p s :=
    fun m p s => DFinsupp.lsum_single ℕ (R := K)
      (N := E.singularChains (subsetInclusion B ≫ φ) ⦋m⦌) _ _ _
  have : Epi (E.pairShortComplex φ (subset_refl B)).f :=
    HomologicalComplex.epi_of_epi_f _ fun m => (ModuleCat.epi_iff_surjective _).2 fun c => ⟨c, by
      have hF : ((E.subsetChainMap φ (subset_refl B)).f m).hom = LinearMap.id :=
        DFinsupp.lhom_ext' fun p => LinearMap.ext fun s => key m p s
      exact LinearMap.congr_fun hF c⟩
  have hepi : Epi (E.pairShortComplex φ (subset_refl B)).g :=
    (E.pairShortComplex_shortExact φ (subset_refl B)).epi_g
  have hg : (E.pairShortComplex φ (subset_refl B)).g = 0 :=
    (cancel_epi (E.pairShortComplex φ (subset_refl B)).f).1
      ((E.pairShortComplex φ (subset_refl B)).zero.trans comp_zero.symm)
  exact (HomologicalComplex.homologyFunctor _ _ n).map_isZero
    (@IsZero.of_epi_eq_zero _ _ _ _ _ _ hepi hg)

/-- Relative homology of a pair with equal subsets vanishes. -/
theorem isZero_relHomology_of_eq {A B : Set Z} (h : A ⊆ B) (hAB : A = B) (n : ℕ) :
    IsZero (E.relHomology φ B A h n) := by
  subst hAB
  exact E.isZero_relHomology_self φ A n

/-- Relative homology of a pair in an empty space vanishes. -/
theorem isZero_relHomology_of_isEmpty [IsEmpty Z] {A B : Set Z} (h : A ⊆ B) (n : ℕ) :
    IsZero (E.relHomology φ B A h n) := by
  have : IsEmpty (TopCat.of B) := ⟨fun b => isEmptyElim b.1⟩
  have hepi : Epi (E.pairShortComplex φ h).g := (E.pairShortComplex_shortExact φ h).epi_g
  exact (HomologicalComplex.homologyFunctor _ _ n).map_isZero
    (@IsZero.of_epi _ _ _ _ _ _ hepi (E.isZero_singularChainComplex_of_isEmpty _))

open scoped Classical in
/-- The differential `C₁ → C₀` on one simplex, `σ ↦ σ ∘ δ₀ - σ ∘ δ₁`. -/
theorem singularChainComplex_d_one_single (p : SingularSimplex φ ⦋1⦌)
    (s : E.pullbackSections p.1.2) :
    ((E.singularChainComplex φ).d 1 0).hom (DFinsupp.single p s) =
      DFinsupp.single (p.restrict (toTop₀.map (δ 0)).hom)
          (pullbackSections.restrict E p.1.2 (toTop₀.map (δ 0)).hom s) -
        DFinsupp.single (p.restrict (toTop₀.map (δ 1)).hom)
          (pullbackSections.restrict E p.1.2 (toTop₀.map (δ 1)).hom s) := by
  have h := AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq (E.singularSimplicialModule φ) 0
  change ((AlgebraicTopology.AlternatingFaceMapComplex.obj (E.singularSimplicialModule φ)).d
    (0 + 1) 0).hom (DFinsupp.single p s) = _
  rw [h, Fin.sum_univ_two, ModuleCat.hom_add, ModuleCat.hom_zsmul, ModuleCat.hom_zsmul]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul, ← sub_eq_add_neg]
  exact (LinearMap.sub_apply _ _ _).trans (congrArg₂ (fun a b : E.singularChains φ ⦋0⦌ => a - b)
    (DFinsupp.lsum_single ℕ _ _ _) (DFinsupp.lsum_single ℕ _ _ _))

/-- The vertices `δ 0` and `δ 1` of `Δ¹` differ. -/
theorem toTop₀_map_δ_ne (x : toTop₀.obj ⦋0⦌) :
    (toTop₀.map (δ (0 : Fin 2))).hom x ≠ (toTop₀.map (δ (1 : Fin 2))).hom x := by
  rw [Subsingleton.elim x (stdSimplex.vertex 0)]
  intro h
  have h' := congrArg (fun y : stdSimplex ℝ (Fin 2) => (y : Fin 2 → ℝ) 1) h
  change (stdSimplex.map _ (stdSimplex.vertex 0) : Fin 2 → ℝ) 1 =
    (stdSimplex.map _ (stdSimplex.vertex 0) : Fin 2 → ℝ) 1 at h'
  rw [stdSimplex.map_vertex, stdSimplex.map_vertex, stdSimplex.vertex_coe,
    stdSimplex.vertex_coe] at h'
  have a : (ConcreteCategory.hom (δ (0 : Fin 2))) (0 : Fin 1) = 1 := rfl
  have b : (ConcreteCategory.hom (δ (1 : Fin 2))) (0 : Fin 1) = 0 := rfl
  rw [a, b, Pi.single_eq_same, Pi.single_eq_of_ne (by decide)] at h'
  exact one_ne_zero h'

open scoped Classical in
/-- Over the point, with a nonzero stalk, the identity `1`-simplex of `Δ¹` carrying a section
through `v ≠ 0` has nonzero boundary `[v₁] - [v₀]`. Catches a zero singular differential
(`singularChainComplex` with `d = 0`), which `H₀(pt; E) ≅ E_pt` does not detect.
Catalogue: qt-def-singular-homology-with-local-coefficients. -/
theorem exists_singularChainComplex_d_ne_zero
    (E : (TopCat.of PUnit.{u + 1}).Sheaf (ModuleCat.{u} K))
    (v : E.presheaf.stalk PUnit.unit) (hv : v ≠ 0) :
    ∃ c, ((E.singularChainComplex (TopCat.ofHom (ContinuousMap.const
      (toTop.{u}.obj ⦋1⦌) PUnit.unit))).d 1 0).hom c ≠ 0 := by
  obtain ⟨U, m, u, hu⟩ := Presheaf.exists_germ_eq E.presheaf v
  let p : SingularSimplex (TopCat.ofHom (ContinuousMap.const (toTop.{u}.obj ⦋1⦌)
      PUnit.unit)) ⦋1⦌ := ⟨(⟨ULift.up, continuous_uliftUp⟩, ContinuousMap.const _ PUnit.unit), rfl⟩
  let s : E.pullbackSections p.1.2 :=
    ⟨_, pullbackSections.germ_mem E p.1.2 U (fun _ => m) u⟩
  refine ⟨DFinsupp.single p s, fun h0 => ?_⟩
  rw [singularChainComplex_d_one_single] at h0
  have hne : p.restrict (toTop₀.map (δ 0)).hom ≠ p.restrict (toTop₀.map (δ 1)).hom := fun h =>
    toTop₀_map_δ_ne default (ULift.up_injective
      (congrArg (fun q : SingularSimplex _ ⦋0⦌ => q.1.1 default) h))
  have h0' : (DFinsupp.single (p.restrict (toTop₀.map (δ 0)).hom)
        (pullbackSections.restrict E p.1.2 (toTop₀.map (δ 0)).hom s) -
      DFinsupp.single (p.restrict (toTop₀.map (δ 1)).hom)
        (pullbackSections.restrict E p.1.2 (toTop₀.map (δ 1)).hom s) :
      E.singularChains _ ⦋0⦌) = 0 := h0
  have h1 := congrArg (fun c : E.singularChains _ ⦋0⦌ =>
    (c (p.restrict (toTop₀.map (δ 0)).hom)).1 default) h0'
  simp only at h1
  rw [DFinsupp.sub_apply, DFinsupp.single_eq_same, DFinsupp.single_eq_of_ne hne,
    sub_zero, DFinsupp.zero_apply] at h1
  exact hv (hu.symm.trans h1)

open scoped Classical in
/-- Singles at equal simplices with equal sections agree. -/
theorem single_eq_single_of_heq {Y₁ Z₁ : TopCat.{u}} {E₁ : Y₁.Sheaf (ModuleCat.{u} K)}
    {ψ : Z₁ ⟶ Y₁}
    {n : SimplexCategory} {q q' : SingularSimplex ψ n} (h : q = q')
    {a : E₁.pullbackSections q.1.2} {a' : E₁.pullbackSections q'.1.2} (ha : a ≍ a') :
    (DFinsupp.single q a : E₁.singularChains ψ n) = DFinsupp.single q' a' := by
  subst h; cases ha; rfl

open scoped Classical in
/-- Over the point, the singular complex of a discrete space has zero differential in degree
one: every `1`-simplex is constant, and so is every section over it. -/
theorem singularChainComplex_d_one_eq_zero_punit
    (E : (TopCat.of PUnit.{u + 1}).Sheaf (ModuleCat.{u} K)) {Z : TopCat.{u}} [DiscreteTopology Z]
    (ψ : Z ⟶ TopCat.of PUnit.{u + 1}) : (E.singularChainComplex ψ).d 1 0 = 0 := by
  refine ModuleCat.hom_ext (DFinsupp.lhom_ext' fun p => LinearMap.ext fun s => ?_)
  change ((E.singularChainComplex ψ).d 1 0).hom (DFinsupp.single p s) = 0
  rw [singularChainComplex_d_one_single]
  refine (sub_eq_zero (G := E.singularChains ψ ⦋0⦌)).2 ?_
  have hσ : ∀ t t', p.1.1 t = p.1.1 t' := fun _ _ =>
    PreconnectedSpace.constant inferInstance p.1.1.continuous
  have hs : ∀ t t', (s.1 t : E.presheaf.stalk PUnit.unit) = s.1 t' := fun t t' =>
    _root_.IsLocallyConstant.apply_eq_of_preconnectedSpace
      ((_root_.IsLocallyConstant.iff_eventually_eq _).2
      (pullbackSections.eventually_eq_punit E p.1.2 s.1 s.2)) t t'
  refine single_eq_single_of_heq ?_ ?_
  · exact Subtype.ext (Prod.ext (ContinuousMap.ext fun _ => hσ _ _)
      (ContinuousMap.ext fun _ => rfl))
  · exact heq_of_eq (Subtype.ext (funext fun _ => hs _ _))

/-- (Degenerate) The empty complex has no cellular chains: `Cᶜᵉˡˡₙ(∅, E) = 0` in every degree.
Catches cellular chains with a contribution independent of the complex.
Catalogue: qt-con-cellular-chain-complex-with-local-coefficients. -/
theorem isZero_cellularChainModule_of_isEmpty (P : CellOver Y)
    [IsEmpty (toTop.{u}.obj P.left)] (n : ℕ) : IsZero (E.cellularChainModule P n) :=
  E.isZero_relHomology_of_isEmpty P.hom _ n

/-- (Degenerate) The point complex over `y` has no cellular chains in positive degree:
`Cᶜᵉˡˡₙ₊₁(pt, E) = Hₙ₊₁(pt, pt; E) = 0`. Catches an off-by-one pair of skeleta, for instance
`(X_{n-1}, X_{n-2})` in place of `(Xₙ, X_{n-1})`.
Catalogue: qt-con-cellular-chain-complex-with-local-coefficients. -/
theorem isZero_cellularChainModule_pointComplex_succ (p : toTop.obj pointComplex ⟶ Y) (n : ℕ) :
    IsZero (E.cellularChainModule (CostructuredArrow.mk p) (n + 1)) :=
  E.isZero_relHomology_of_eq p _ ((skeletonLTSet_pointComplex (by omega)).trans
    (skeletonLTSet_pointComplex (by omega)).symm) (n + 1)

/-- In a chain complex of modules, `x ↦ [x]` from `C₀` to `H₀`. -/
def homologyClassZero (C : ChainComplex (ModuleCat.{u} K) ℕ) : C.X 0 ⟶ C.homology 0 :=
  C.liftCycles (𝟙 _) 0 ChainComplex.next_nat_zero (by rw [C.shape 0 0 (by simp), comp_zero]) ≫
    C.homologyπ 0

theorem homologyClassZero_naturality {C D : ChainComplex (ModuleCat.{u} K) ℕ} (f : C ⟶ D) :
    homologyClassZero C ≫ HomologicalComplex.homologyMap f 0 = f.f 0 ≫ homologyClassZero D := by
  rw [homologyClassZero, homologyClassZero, Category.assoc,
    HomologicalComplex.homologyπ_naturality, HomologicalComplex.liftCycles_comp_cyclesMap_assoc,
    HomologicalComplex.comp_liftCycles_assoc]
  simp only [Category.id_comp, Category.comp_id]

theorem d_comp_homologyClassZero (C : ChainComplex (ModuleCat.{u} K) ℕ) :
    C.d 1 0 ≫ homologyClassZero C = 0 := by
  rw [homologyClassZero, HomologicalComplex.comp_liftCycles_assoc]
  exact C.liftCycles_homologyπ_eq_zero_of_boundary _ 0 ChainComplex.next_nat_zero (i' := 1)
    (𝟙 (C.X 1))
    (by rw [Category.comp_id, Category.id_comp])

theorem mono_homologyClassZero (C : ChainComplex (ModuleCat.{u} K) ℕ) (h : C.d 1 0 = 0) :
    Mono (homologyClassZero C) := by
  have : IsIso (C.homologyπ 0) := C.isIso_homologyπ 1 0 (ChainComplex.prev ℕ 0) h
  have : Mono (C.liftCycles (𝟙 _) 0 ChainComplex.next_nat_zero
      (by rw [C.shape 0 0 (by simp), comp_zero])) :=
    mono_of_mono_fac (C.liftCycles_i _ _ _ _)
  exact mono_comp _ _

open scoped Classical in
/-- The cellular differential `Cᶜᵉˡˡ₁ → Cᶜᵉˡˡ₀` of the interval over the point, with a nonzero
stalk, is nonzero: the connecting map sends the class of the `1`-cell to `[v₁] - [v₀] ≠ 0` in
`H₀(X₀) = C₀(X₀)` (`X₀` is discrete, so its `1`-simplices are constant), and `H₀(X₀) → H₀(X₀, ∅)`
is injective. Catches `cellularD := 0`.
Catalogue: qt-con-cellular-chain-complex-with-local-coefficients. -/
theorem cellularD_intervalComplex_ne_zero
    (E : (TopCat.of PUnit.{u + 1}).Sheaf (ModuleCat.{u} K))
    (v : E.presheaf.stalk PUnit.unit) (hv : v ≠ 0) :
    E.cellularD (CostructuredArrow.mk (TopCat.ofHom (ContinuousMap.const
      (toTop.{u}.obj intervalComplex) PUnit.unit)) : CellOver (TopCat.of PUnit.{u + 1})) 0 ≠ 0 := by
  let φ : toTop.{u}.obj intervalComplex ⟶ TopCat.of PUnit.{u + 1} :=
    TopCat.ofHom (ContinuousMap.const _ PUnit.unit)
  have hOA : skeletonLTSet.{u} intervalComplex 0 ⊆ skeletonLTSet intervalComplex 1 :=
    fun x hx => by rw [skeletonLTSet_zero] at hx; exact hx.elim
  have hAB : skeletonLTSet.{u} intervalComplex 1 ⊆ skeletonLTSet intervalComplex 2 :=
    fun x _ => mem_skeletonLTSet_intervalComplex_two x
  change E.relHomologyδ φ hAB 0 ≫ E.relHomologyπ φ hOA 0 ≠ 0
  intro h0
  have hπ : Function.Injective (E.relHomologyπ φ hOA 0).hom := by
    rw [← LinearMap.ker_eq_bot, ← range_homologyMap_subsetChainMap_eq_ker_relHomologyπ]
    have : IsEmpty (TopCat.of ↥(skeletonLTSet.{u} intervalComplex 0)) :=
      ⟨fun x => Set.eq_empty_iff_forall_notMem.1 (skeletonLTSet_zero intervalComplex) _ x.2⟩
    have hz : IsZero ((E.subsetChainComplex φ (skeletonLTSet intervalComplex 0)).homology 0) :=
      (HomologicalComplex.homologyFunctor _ _ 0).map_isZero
        (E.isZero_singularChainComplex_of_isEmpty _)
    rw [hz.eq_of_src (HomologicalComplex.homologyMap _ 0) 0, ModuleCat.hom_zero]
    exact LinearMap.range_zero
  have hδ : E.relHomologyδ φ hAB 0 = 0 := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => hπ ?_)
    have := congrArg (fun k => k.hom x) h0
    simpa using this
  have hi : Function.Injective
      (HomologicalComplex.homologyMap (E.subsetChainMap φ hAB) 0).hom := by
    rw [← LinearMap.ker_eq_bot]
    have hex := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).1
      ((E.pairShortComplex_shortExact φ hAB).homology_exact₁ 1 0 rfl)
    refine hex.symm.trans ?_
    change LinearMap.range (E.relHomologyδ φ hAB 0).hom = ⊥
    rw [hδ, ModuleCat.hom_zero]
    exact LinearMap.range_zero
  have : Finite ↥(skeletonLTSet.{u} intervalComplex 1) := by
    refine Set.Finite.to_subtype (Set.Finite.subset (Set.finite_range fun j : Fin 2 =>
      (⟨⟨Pi.single j 1, pi_single_mem_stdSimplex j⟩⟩ : toTop.{u}.obj intervalComplex)) ?_)
    intro x hx
    obtain ⟨j, hj⟩ := mem_skeletonLTSet_intervalComplex_one.1 hx
    exact ⟨j, ULift.ext _ _ (Subtype.ext hj.symm)⟩
  have : T2Space (toTop.{u}.obj intervalComplex) :=
    inferInstanceAs (T2Space (ULift.{u} intervalComplex.carrier))
  have : DiscreteTopology (TopCat.of ↥(skeletonLTSet.{u} intervalComplex 1)) :=
    (inferInstance : DiscreteTopology ↥(skeletonLTSet.{u} intervalComplex 1))
  have hdA : (E.subsetChainComplex φ (skeletonLTSet intervalComplex 1)).d 1 0 = 0 :=
    singularChainComplex_d_one_eq_zero_punit E _
  have hℓ : Function.Injective (homologyClassZero
      (E.subsetChainComplex φ (skeletonLTSet intervalComplex 1))).hom :=
    (ModuleCat.mono_iff_injective _).1 (mono_homologyClassZero _ hdA)
  obtain ⟨U, m, u, hu⟩ := Presheaf.exists_germ_eq E.presheaf v
  let σ₁ : C(toTop₀.obj ⦋1⦌, TopCat.of ↥(skeletonLTSet.{u} intervalComplex 2)) :=
    ⟨fun t => ⟨⟨⟨t.1, t.2⟩⟩, mem_skeletonLTSet_intervalComplex_two _⟩, by fun_prop⟩
  let p₁ : SingularSimplex (subsetInclusion (skeletonLTSet.{u} intervalComplex 2) ≫ φ) ⦋1⦌ :=
    ⟨(σ₁, ContinuousMap.const _ PUnit.unit), rfl⟩
  let s₁ : E.pullbackSections p₁.1.2 := ⟨_, pullbackSections.germ_mem E p₁.1.2 U (fun _ => m) u⟩
  let g : Fin 2 → C(toTop₀.obj ⦋0⦌, toTop₀.obj ⦋1⦌) := fun i => (toTop₀.map (δ i)).hom
  have hmem : ∀ i t, (σ₁ (g i t)).1 ∈ skeletonLTSet.{u} intervalComplex 1 := fun i t => by
    refine mem_skeletonLTSet_intervalComplex_one.2 ?_
    rw [Subsingleton.elim t (stdSimplex.vertex 0)]
    refine ⟨(ConcreteCategory.hom (δ i)) 0, ?_⟩
    change (stdSimplex.map _ (stdSimplex.vertex 0) : Fin 2 → ℝ) = _
    rw [stdSimplex.map_vertex, stdSimplex.vertex_coe]
  let τ : Fin 2 → C(toTop₀.obj ⦋0⦌, TopCat.of ↥(skeletonLTSet.{u} intervalComplex 1)) :=
    fun i => ⟨fun t => ⟨(σ₁ (g i t)).1, hmem i t⟩, by fun_prop⟩
  let q : Fin 2 → SingularSimplex (subsetInclusion (skeletonLTSet.{u} intervalComplex 1) ≫ φ) ⦋0⦌ :=
    fun i => ⟨(τ i, p₁.1.2.comp (g i)), rfl⟩
  let a : ∀ i, E.pullbackSections (q i).1.2 := fun i => pullbackSections.restrict E p₁.1.2 (g i) s₁
  let z : E.singularChains (subsetInclusion (skeletonLTSet.{u} intervalComplex 1) ≫ φ) ⦋0⦌ :=
    DFinsupp.single (q 0) (a 0) - DFinsupp.single (q 1) (a 1)
  have hq : q 0 ≠ q 1 := fun h => toTop₀_map_δ_ne default (Subtype.ext
    (congrArg (fun r : SingularSimplex (subsetInclusion (skeletonLTSet.{u} intervalComplex 1) ≫ φ)
      ⦋0⦌ => ((r.1.1 default).1.down.1 : Fin 2 → ℝ)) h))
  have hz : z ≠ 0 := fun h => by
    have h1 := congrArg (fun c : E.singularChains _ ⦋0⦌ => (c (q 0)).1 default) h
    simp only at h1
    rw [DFinsupp.sub_apply, DFinsupp.single_eq_same, DFinsupp.single_eq_of_ne hq,
      sub_zero, DFinsupp.zero_apply] at h1
    exact hv (hu.symm.trans h1)
  have hbd : ((E.subsetChainMap φ hAB).f 0).hom z =
      ((E.subsetChainComplex φ (skeletonLTSet intervalComplex 2)).d 1 0).hom
        (DFinsupp.single p₁ s₁) := by
    refine (map_sub _ _ _).trans ?_
    refine Eq.trans ?_ (singularChainComplex_d_one_single E _ p₁ s₁).symm
    exact congrArg₂ (fun x y : E.singularChains (subsetInclusion _ ≫ φ) ⦋0⦌ => x - y)
      (DFinsupp.lsum_single ℕ _ _ _) (DFinsupp.lsum_single ℕ _ _ _)
  apply hz
  apply hℓ
  apply hi
  have e1 := congrArg (fun k => k.hom z) (homologyClassZero_naturality (E.subsetChainMap φ hAB))
  have e2 := congrArg (fun k => k.hom (DFinsupp.single p₁ s₁))
    (d_comp_homologyClassZero (E.subsetChainComplex φ (skeletonLTSet intervalComplex 2)))
  have e1' : (HomologicalComplex.homologyMap (E.subsetChainMap φ hAB) 0).hom
      ((homologyClassZero (E.subsetChainComplex φ (skeletonLTSet intervalComplex 1))).hom z) =
    (homologyClassZero (E.subsetChainComplex φ (skeletonLTSet intervalComplex 2))).hom
      (((E.subsetChainMap φ hAB).f 0).hom z) := e1
  have e2' : (homologyClassZero (E.subsetChainComplex φ (skeletonLTSet intervalComplex 2))).hom
      (((E.subsetChainComplex φ (skeletonLTSet intervalComplex 2)).d 1 0).hom
        (DFinsupp.single p₁ s₁)) = 0 := e2
  have : (HomologicalComplex.homologyMap (E.subsetChainMap φ hAB) 0).hom
      ((homologyClassZero (E.subsetChainComplex φ (skeletonLTSet intervalComplex 1))).hom z) =
        0 := by
    rw [e1', hbd, e2']
  exact this.trans (by erw [LinearMap.map_zero, LinearMap.map_zero])

end TopCat.Sheaf

namespace TopCat.Sheaf

variable {K : Type u} [Field K] {Y : TopCat.{u}} (E : Y.Sheaf (ModuleCat.{u} K))

/-- `C_*(Y, E)` is the colimit (direct limit) of the cellular chain complexes over `Cell_Y`: it is
the vertex of a colimit cocone. Catches the inverse limit in place of the direct limit.
Catalogue: qt-con-the-chain-complex-c-y-e-as-a-colimit-of-cellular-chains. -/
theorem exists_isColimit_cellularColimitComplex :
    ∃ c : Cocone E.cellularChainFunctor,
      c.pt = E.cellularColimitComplex ∧ Nonempty (IsColimit c) :=
  ⟨colimit.cocone _, rfl, ⟨colimit.isColimit _⟩⟩

/-- (Degenerate) `C_*(∅, E) = 0`: every object of `Cell_∅` is an empty complex. Catches a colimit
with a contribution independent of `Y` (an augmentation).
Catalogue: qt-con-the-chain-complex-c-y-e-as-a-colimit-of-cellular-chains. -/
theorem isZero_cellularColimitComplex_of_isEmpty [IsEmpty Y] :
    IsZero E.cellularColimitComplex := by
  have hP : ∀ P : CellOver Y, IsZero (E.cellularChainFunctor.obj P) := fun P =>
    isZero_of_isZero_X _ fun n => by
      have := CellOver.isEmpty_left_of_isEmpty P
      exact E.isZero_cellularChainModule_of_isEmpty P n
  exact (IsZero.iff_id_eq_zero _).2 (colimit.hom_ext fun P => (hP P).eq_of_src _ _)

/-- The stalk maps of the identity sheaf map are the identity. -/
theorem HomOver.ofHom_id : HomOver.ofHom (𝟙 E) = HomOver.id E := by
  unfold HomOver.ofHom HomOver.id
  congr 1
  funext y
  change ((Presheaf.stalkFunctor (ModuleCat.{u} K) y).map (𝟙 E.presheaf)).hom = LinearMap.id
  rw [CategoryTheory.Functor.map_id]
  rfl

/-- `C_*(-, -)` preserves identities: the map induced by `𝟙 Y` and the identity of `E` is the
identity of `C_*(Y, E)`. Catches a map of colimit complexes in `Y` that is not induced by the maps
of cellular chains, for instance `cellularColimitMapOver := 0`.
Catalogue: qt-con-the-chain-complex-c-y-e-as-a-colimit-of-cellular-chains. -/
theorem cellularColimitMapOver_id : E.cellularColimitMapOver (HomOver.id E) = 𝟙 _ := by
  refine colimit.hom_ext fun P => ?_
  change colimit.ι E.cellularChainFunctor P ≫ colimMap (cellularChainNatTransOver (HomOver.id E)) ≫
      colimit.pre E.cellularChainFunctor (CostructuredArrow.map (𝟙 Y)) =
    colimit.ι E.cellularChainFunctor P ≫ 𝟙 (colimit E.cellularChainFunctor)
  rw [ι_colimMap_assoc, colimit.ι_pre, Category.comp_id]
  exact (congrArg (· ≫ colimit.ι E.cellularChainFunctor P)
    (E.cellularChainFunctor.map_id P)).trans (Category.id_comp _)

/-- `H'ₙ(Y, E)` vanishes exactly when `C_*(Y, E)` is exact in degree `n`. Catches chains or a
shifted degree in place of the homology in degree `n`.
Catalogue: qt-def-h-y-e-the-homology-of-c-y-e. -/
theorem isZero_cellularColimitHomology_iff (n : ℕ) :
    IsZero (E.cellularColimitHomology n) ↔ E.cellularColimitComplex.ExactAt n :=
  (E.cellularColimitComplex.exactAt_iff_isZero_homology n).symm

/-- (Degenerate) `H'ₙ(∅, E) = 0` in every degree. Catches a constant contribution.
Catalogue: qt-def-h-y-e-the-homology-of-c-y-e. -/
theorem isZero_cellularColimitHomology_of_isEmpty [IsEmpty Y] (n : ℕ) :
    IsZero (E.cellularColimitHomology n) :=
  (HomologicalComplex.homologyFunctor _ _ n).map_isZero E.isZero_cellularColimitComplex_of_isEmpty

end TopCat.Sheaf

namespace TopCat.Sheaf

variable {K : Type u} [Field K] {Y Y' Y'' : TopCat.{u}} {E : Y.Sheaf (ModuleCat.{u} K)}
  {E' : Y'.Sheaf (ModuleCat.{u} K)} {E'' : Y''.Sheaf (ModuleCat.{u} K)} {f : Y ⟶ Y'}
  {f' : Y' ⟶ Y''}

section Sections

variable {T T' : Type*} [TopologicalSpace T] [TopologicalSpace T']

/-- The map on sections applies the stalk maps pointwise. -/
theorem HomOver.mapSections_apply (g : E.HomOver E' f) (σ : C(T, Y)) (s : E.pullbackSections σ)
    (t : T) : (g.mapSections σ s).1 t = g.stalkMap (σ t) (s.1 t) :=
  rfl

/-- The identity of a sheaf induces the identity on sections of every pullback. -/
theorem HomOver.mapSections_id (σ : C(T, Y)) (s : E.pullbackSections σ) :
    (HomOver.id E).mapSections σ s = s :=
  rfl

/-- The map on sections of a composite is the composite of the maps on sections. -/
theorem HomOver.mapSections_comp (g : E.HomOver E' f) (g' : E'.HomOver E'' f') (σ : C(T, Y))
    (s : E.pullbackSections σ) :
    (g.comp g').mapSections σ s = g'.mapSections (f.hom.comp σ) (g.mapSections σ s) :=
  rfl

/-- The map on sections commutes with restriction along a continuous map. -/
theorem HomOver.mapSections_restrict (g : E.HomOver E' f) (σ : C(T, Y)) (h : C(T', T))
    (s : E.pullbackSections σ) :
    g.mapSections (σ.comp h) (pullbackSections.restrict E σ h s) =
      pullbackSections.restrict E' (f.hom.comp σ) h (g.mapSections σ s) :=
  rfl

/-- A map of sheaves on `Y` sends the family of germs of a section `u` to the family of germs of
its image. -/
theorem HomOver.mapSections_ofHom_germ {E₁ E₂ : Y.Sheaf (ModuleCat.{u} K)} (φ : E₁ ⟶ E₂)
    (σ : C(T, Y)) (U : Opens Y) (hU : ∀ t, σ t ∈ U) (u : E₁.presheaf.obj (op U)) (t : T) :
    ((HomOver.ofHom φ).mapSections σ
        ⟨_, pullbackSections.germ_mem E₁ σ U hU u⟩).1 t =
      (E₂.presheaf.germ U (σ t) (hU t)).hom (((sheafToPresheaf _ _).map φ).app (op U) u) :=
  Presheaf.stalkFunctor_map_germ_apply U (σ t) (hU t) _ u

/-- Multiplication by the scalar `c` on the sections of a sheaf of `K`-modules, as an
endomorphism of the sheaf. -/
def scalarEnd (E : Y.Sheaf (ModuleCat.{u} K)) (c : K) : E ⟶ E :=
  ⟨{ app := fun U => c • 𝟙 (E.presheaf.obj U)
     naturality := fun _ _ _ =>
       (Linear.comp_smul _ _ _ _ _ _).trans ((congrArg (c • ·) ((Category.comp_id _).trans
         (Category.id_comp _).symm)).trans (Linear.smul_comp _ _ _ _ _ _).symm) }⟩

/-- Value: the map on sections of pullbacks induced by multiplication by `c` on a sheaf is
multiplication by `c`. -/
theorem HomOver.mapSections_ofHom_scalarEnd (c : K) (σ : C(T, Y)) (s : E.pullbackSections σ) :
    (HomOver.ofHom (scalarEnd E c)).mapSections σ s = c • s := by
  refine Subtype.ext (funext fun t => ?_)
  obtain ⟨U, m, u, hu⟩ := Presheaf.exists_germ_eq E.presheaf (s.1 t)
  change ((Presheaf.stalkFunctor _ (σ t)).map ((sheafToPresheaf _ _).map (scalarEnd E c))).hom
    (s.1 t) = c • s.1 t
  rw [← hu, Presheaf.stalkFunctor_map_germ_apply U (σ t) m _ u]
  change (E.presheaf.germ U (σ t) m).hom (c • u) = _
  exact map_smul _ c u

/-- A map of sheaves that is zero on every stalk is zero on the sections of every pullback. -/
theorem HomOver.mapSections_eq_zero (g : E.HomOver E' f) (hg : ∀ y, g.stalkMap y = 0)
    (σ : C(T, Y)) : g.mapSections σ = 0 :=
  LinearMap.ext fun s => Subtype.ext (funext fun t =>
    (HomOver.mapSections_apply g σ s t).trans (congrArg (fun k => k (s.1 t)) (hg (σ t))))

/-- A map of sheaves that is injective on every stalk is injective on the sections of every
pullback. -/
theorem HomOver.mapSections_injective (g : E.HomOver E' f)
    (hg : ∀ y, Function.Injective (g.stalkMap y)) (σ : C(T, Y)) :
    Function.Injective (g.mapSections σ) := fun _ _ h =>
  Subtype.ext (funext fun t => hg (σ t) (congrArg (fun r : E'.pullbackSections _ => r.1 t) h))

end Sections

section Maps

variable {Z Z' Z'' : TopCat.{u}} {φ : Z ⟶ Y} {φ' : Z' ⟶ Y'} {φ'' : Z'' ⟶ Y''}

/-- The image of a singular simplex under a map of spaces over `f` is the pair of composites. -/
theorem SingularSimplex.map_fst {n : SimplexCategory} (p : SingularSimplex φ n) (G : Z ⟶ Z')
    (w : G ≫ φ' = φ ≫ f) :
    (p.map G w).1.1 = G.hom.comp p.1.1 ∧ (p.map G w).1.2 = f.hom.comp p.1.2 :=
  ⟨rfl, rfl⟩

/-- The identity map fixes every singular simplex. -/
theorem SingularSimplex.map_id {n : SimplexCategory} (p : SingularSimplex φ n)
    (w : 𝟙 Z ≫ φ = φ ≫ 𝟙 Y) : p.map (𝟙 Z) w = p :=
  rfl

/-- The image of a singular simplex under a composite is the image of its image. -/
theorem SingularSimplex.map_comp {n : SimplexCategory} (p : SingularSimplex φ n) (G : Z ⟶ Z')
    (G' : Z' ⟶ Z'') (w : G ≫ φ' = φ ≫ f) (w' : G' ≫ φ'' = φ' ≫ f')
    (w'' : (G ≫ G') ≫ φ'' = φ ≫ f ≫ f') :
    (p.map G w).map G' w' = p.map (G ≫ G') w'' :=
  rfl

/-- Taking the image of a singular simplex commutes with restriction to a face. -/
theorem SingularSimplex.map_restrict {n m : SimplexCategory} (p : SingularSimplex φ n)
    (θ : C(toTop₀.obj m, toTop₀.obj n)) (G : Z ⟶ Z') (w : G ≫ φ' = φ ≫ f) :
    (p.restrict θ).map G w = (p.map G w).restrict θ :=
  rfl

/-- An injective map of spaces is injective on singular simplices. -/
theorem SingularSimplex.map_injective {n : SimplexCategory} (G : Z ⟶ Z')
    (hG : Function.Injective G) (w : G ≫ φ' = φ ≫ f) :
    Function.Injective fun p : SingularSimplex φ n => p.map G w := fun p q h =>
  Subtype.ext (Prod.ext
    (ContinuousMap.ext fun t => hG (congrArg (fun r : SingularSimplex φ' n => r.1.1 t) h))
    (p.2.symm.trans ((congrArg φ.hom.comp (ContinuousMap.ext fun t =>
      hG (congrArg (fun r : SingularSimplex φ' n => r.1.1 t) h))).trans q.2)))

/-- A non-injective map identifies singular simplices: the two `0`-simplices of the two-point
discrete space have the same image in the point. -/
theorem SingularSimplex.map_not_injective :
    ¬ Function.Injective fun p : SingularSimplex (𝟙 (TopCat.of (ULift.{u} Bool))) ⦋0⦌ =>
      p.map (f := TopCat.ofHom (ContinuousMap.const _ PUnit.unit))
        (φ' := 𝟙 (TopCat.of PUnit.{u + 1}))
        (TopCat.ofHom (ContinuousMap.const _ PUnit.unit)) rfl := fun h => by
  have key := @h ⟨(ContinuousMap.const _ ⟨true⟩, ContinuousMap.const _ ⟨true⟩), rfl⟩
    ⟨(ContinuousMap.const _ ⟨false⟩, ContinuousMap.const _ ⟨false⟩), rfl⟩ rfl
  have h2 := congrArg (fun r : SingularSimplex (𝟙 (TopCat.of (ULift.{u} Bool))) ⦋0⦌ =>
    (r.1.1 default).down) key
  exact Bool.noConfusion h2

open scoped Classical in
/-- The map of simplicial modules sends the generator `(p, s)` to `(G ∘ p, g(s))`. -/
theorem mapSimplicial_app_single (G : Z ⟶ Z') (g : E.HomOver E' f) (w : G ≫ φ' = φ ≫ f)
    {n : SimplexCategory} (p : SingularSimplex φ n) (s : E.pullbackSections p.1.2) :
    ((mapSimplicial E φ E' φ' G g w).app (op n)).hom (DFinsupp.single p s) =
      DFinsupp.single (p.map G w) (g.mapSections p.1.2 s) := by
  change singularChainsMap (fun p : SingularSimplex φ n => p.map G w)
    (fun p => g.mapSections p.1.2) (DFinsupp.single p s) = _
  simp only [singularChainsMap, DFinsupp.lsum_single]
  rfl

open scoped Classical in
/-- The identity induces the identity of the simplicial module of chains. -/
theorem mapSimplicial_id (w : 𝟙 Z ≫ φ = φ ≫ 𝟙 Y) :
    mapSimplicial E φ E φ (𝟙 Z) (HomOver.id E) w = 𝟙 _ := by
  refine NatTrans.ext (funext fun n => ModuleCat.hom_ext
    (DFinsupp.lhom_ext' fun p => LinearMap.ext fun s => ?_))
  exact mapSimplicial_app_single (𝟙 Z) (HomOver.id E) w p s

open scoped Classical in
/-- The map of simplicial modules commutes with the faces: the `i`-th face of the image of a
generator is the image of its `i`-th face. -/
theorem mapSimplicial_δ (G : Z ⟶ Z') (g : E.HomOver E' f) (w : G ≫ φ' = φ ≫ f) {n : ℕ}
    (i : Fin (n + 2)) :
    (E.singularSimplicialModule φ).δ i ≫ (mapSimplicial E φ E' φ' G g w).app (op ⦋n⦌) =
      (mapSimplicial E φ E' φ' G g w).app (op ⦋n + 1⦌) ≫ (E'.singularSimplicialModule φ').δ i :=
  (mapSimplicial E φ E' φ' G g w).naturality (SimplexCategory.δ i).op

open scoped Classical in
/-- The chain map induced by a map of spaces with local systems is, in each degree, the map of
simplicial modules: on the generator `(p, s)` it is `(G ∘ p, g(s))`. -/
theorem mapChainMap_f_single (G : Z ⟶ Z') (g : E.HomOver E' f) (w : G ≫ φ' = φ ≫ f) {n : ℕ}
    (p : SingularSimplex φ ⦋n⦌) (s : E.pullbackSections p.1.2) :
    ((mapChainMap E φ E' φ' G g w).f n).hom (DFinsupp.single p s) =
      DFinsupp.single (p.map G w) (g.mapSections p.1.2 s) :=
  mapChainMap_single E φ E' φ' G g w p s

/-- The chain map of the identity is the identity. -/
theorem mapChainMap_id_eq (w : 𝟙 Z ≫ φ = φ ≫ 𝟙 Y) :
    mapChainMap E φ E φ (𝟙 Z) (HomOver.id E) w = 𝟙 _ :=
  mapChainMap_id E φ w

/-- The chain maps compose. -/
theorem mapChainMap_comp_eq (G : Z ⟶ Z') (G' : Z' ⟶ Z'') (g : E.HomOver E' f)
    (g' : E'.HomOver E'' f') (w : G ≫ φ' = φ ≫ f) (w' : G' ≫ φ'' = φ' ≫ f')
    (w'' : (G ≫ G') ≫ φ'' = φ ≫ f ≫ f') :
    mapChainMap E φ E' φ' G g w ≫ mapChainMap E' φ' E'' φ'' G' g' w' =
      mapChainMap E φ E'' φ'' (G ≫ G') (g.comp g') w'' :=
  mapChainMap_comp E φ E' φ' E'' φ'' G G' g g' (g.comp g') w w' w'' fun _ _ => rfl

/-- The chain map commutes with the boundary. -/
theorem mapChainMap_comm (G : Z ⟶ Z') (g : E.HomOver E' f) (w : G ≫ φ' = φ ≫ f) (n : ℕ) :
    (mapChainMap E φ E' φ' G g w).f (n + 1) ≫ (E'.singularChainComplex φ').d (n + 1) n =
      (E.singularChainComplex φ).d (n + 1) n ≫ (mapChainMap E φ E' φ' G g w).f n :=
  (mapChainMap E φ E' φ' G g w).comm (n + 1) n

end Maps

end TopCat.Sheaf

namespace TopCat.Sheaf

open Topology FiniteRegularCWComplex

variable {K : Type u} [Field K] {Y : TopCat.{u}} (E : Y.Sheaf (ModuleCat.{u} K))

section Push

variable {Z Z' Z'' : TopCat.{u}} (φ : Z ⟶ Y) {φ' : Z' ⟶ Y} {φ'' : Z'' ⟶ Y}

open scoped Classical in
/-- The map of chains induced by a map `G` of spaces over `Y` sends the generator `(p, s)` to
`(G ∘ p, s)`: the section is not changed. -/
theorem singularPushMap_f_single (G : Z ⟶ Z') (hG : G ≫ φ' = φ) (w : G ≫ φ' = φ ≫ 𝟙 Y) {n : ℕ}
    (p : SingularSimplex φ ⦋n⦌) (s : E.pullbackSections p.1.2) :
    ((E.singularPushMap φ G hG).f n).hom (DFinsupp.single p s) =
      DFinsupp.single (p.map G w) ((HomOver.id E).mapSections p.1.2 s) :=
  mapChainMap_single E φ E φ' G (HomOver.id E) w p s

/-- The identity of a space over `Y` induces the identity of its chains. -/
theorem singularPushMap_id : E.singularPushMap φ (𝟙 Z) (Category.id_comp φ) = 𝟙 _ :=
  mapChainMap_id E φ _

/-- The maps of chains induced by maps of spaces over `Y` compose. -/
theorem singularPushMap_comp (G : Z ⟶ Z') (G' : Z' ⟶ Z'') (hG : G ≫ φ' = φ) (hG' : G' ≫ φ'' = φ')
    (hGG' : (G ≫ G') ≫ φ'' = φ) :
    E.singularPushMap φ G hG ≫ E.singularPushMap φ' G' hG' = E.singularPushMap φ (G ≫ G') hGG' :=
  mapChainMap_comp E φ E φ' E φ'' G G' (HomOver.id E) (HomOver.id E) (HomOver.id E) _ _
    (hGG'.trans (by simp)) fun _ _ => rfl

/-- The map of chains induced by a map over `Y` is the chain map induced by the identity of the
sheaf. -/
theorem singularPushMap_eq_mapChainMap (G : Z ⟶ Z') (hG : G ≫ φ' = φ) (w : G ≫ φ' = φ ≫ 𝟙 Y) :
    E.singularPushMap φ G hG = mapChainMap E φ E φ' G (HomOver.id E) w :=
  rfl

end Push

section Relative

variable {Z : TopCat.{u}} (φ : Z ⟶ Y)

/-- Exactness of the pair sequence at `Hₙ(A; E)`: the image of the connecting map
`Hₙ₊₁(B, A; E) → Hₙ(A; E)` is the kernel of `Hₙ(A; E) → Hₙ(B; E)`. -/
theorem range_relHomologyδ_eq_ker_homologyMap_subsetChainMap {A B : Set Z} (h : A ⊆ B) (n : ℕ) :
    LinearMap.range (E.relHomologyδ φ h n).hom =
      LinearMap.ker (HomologicalComplex.homologyMap (E.subsetChainMap φ h) n).hom :=
  ((ShortComplex.moduleCat_exact_iff_range_eq_ker _).1
    ((E.pairShortComplex_shortExact φ h).homology_exact₁ (n + 1) n rfl))

/-- The quotient map followed by the connecting map is zero. -/
theorem relHomologyπ_comp_relHomologyδ {A B : Set Z} (h : A ⊆ B) (n : ℕ) :
    E.relHomologyπ φ h (n + 1) ≫ E.relHomologyδ φ h n = 0 :=
  (E.pairShortComplex_shortExact φ h).comp_δ (n + 1) n rfl

/-- The connecting map followed by the map induced by the inclusion is zero. -/
theorem relHomologyδ_comp_homologyMap_subsetChainMap {A B : Set Z} (h : A ⊆ B) (n : ℕ) :
    E.relHomologyδ φ h n ≫ HomologicalComplex.homologyMap (E.subsetChainMap φ h) n = 0 :=
  (E.pairShortComplex_shortExact φ h).δ_comp (n + 1) n rfl

end Relative

section RelativeMaps

variable {Z : TopCat.{u}} (φ : Z ⟶ Y)

open scoped Classical in
/-- The map of chains of a subspace induced by the identity is the identity. -/
theorem subsetMap_id (A : Set Z) (w : 𝟙 Z ≫ φ = φ ≫ 𝟙 Y) (hA : Set.MapsTo (𝟙 Z) A A) :
    E.subsetMap φ E φ (𝟙 Z) (HomOver.id E) w A A hA = 𝟙 _ := by
  refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext
    (DFinsupp.lhom_ext' fun p => LinearMap.ext fun s => ?_)
  exact mapChainMap_single E _ E _ _ _ _ p s

/-- The map of relative chains induced by the identity is the identity. -/
theorem relChainMap_id {A B : Set Z} (h : A ⊆ B) (w : 𝟙 Z ≫ φ = φ ≫ 𝟙 Y)
    (hA : Set.MapsTo (𝟙 Z) A A) (hB : Set.MapsTo (𝟙 Z) B B) :
    E.relChainMap φ E φ (𝟙 Z) (HomOver.id E) w h h hA hB = 𝟙 _ := by
  refine coequalizer.hom_ext ?_
  change cokernel.π _ ≫ _ = cokernel.π _ ≫ _
  exact (cokernel.π_desc _ _ _).trans ((congrArg (· ≫ cokernel.π (E.subsetChainMap φ h))
    (subsetMap_id E φ B w hB)).trans ((Category.id_comp _).trans (Category.comp_id _).symm))

/-- The identity of a pair induces the identity of its relative homology. -/
theorem relHomologyMap_id {A B : Set Z} (h : A ⊆ B) (n : ℕ) (w : 𝟙 Z ≫ φ = φ ≫ 𝟙 Y)
    (hA : Set.MapsTo (𝟙 Z) A A) (hB : Set.MapsTo (𝟙 Z) B B) :
    E.relHomologyMap φ E φ (𝟙 Z) (HomOver.id E) w h h hA hB n = 𝟙 _ :=
  (congrArg (fun k => HomologicalComplex.homologyMap k n) (relChainMap_id E φ h w hA hB)).trans
    (HomologicalComplex.homologyMap_id _ n)

/-- The identity of a pair induces the identity of its short exact sequence of chains. -/
theorem pairShortComplexMap_id {A B : Set Z} (h : A ⊆ B) (w : 𝟙 Z ≫ φ = φ ≫ 𝟙 Y)
    (hA : Set.MapsTo (𝟙 Z) A A) (hB : Set.MapsTo (𝟙 Z) B B) :
    E.pairShortComplexMap φ E φ (𝟙 Z) (HomOver.id E) w h h hA hB = 𝟙 _ :=
  ShortComplex.hom_ext _ _ (subsetMap_id E φ A w hA) (subsetMap_id E φ B w hB)
    (relChainMap_id E φ h w hA hB)

variable {Y' Z' : TopCat.{u}} (E' : Y'.Sheaf (ModuleCat.{u} K)) {f : Y ⟶ Y'} (φ' : Z' ⟶ Y')

/-- The map of short exact sequences of a pair induced by a map of pairs consists of the maps of
chains of the subspaces and of the relative chains; on homology its third component is the map
of relative homology. -/
theorem pairShortComplexMap_τ (G : Z ⟶ Z') (g : E.HomOver E' f) (w : G ≫ φ' = φ ≫ f)
    {A B : Set Z} {A' B' : Set Z'} (h : A ⊆ B) (h' : A' ⊆ B') (hA : Set.MapsTo G A A')
    (hB : Set.MapsTo G B B') (n : ℕ) :
    (E.pairShortComplexMap φ E' φ' G g w h h' hA hB).τ₁ = E.subsetMap φ E' φ' G g w A A' hA ∧
      (E.pairShortComplexMap φ E' φ' G g w h h' hA hB).τ₂ = E.subsetMap φ E' φ' G g w B B' hB ∧
      HomologicalComplex.homologyMap (E.pairShortComplexMap φ E' φ' G g w h h' hA hB).τ₃ n =
        E.relHomologyMap φ E' φ' G g w h h' hA hB n :=
  ⟨rfl, rfl, rfl⟩

/-- The maps of relative homology commute with the maps from the homology of the larger
subspaces. -/
theorem relHomologyπ_comp_relHomologyMap (G : Z ⟶ Z') (g : E.HomOver E' f)
    (w : G ≫ φ' = φ ≫ f) {A B : Set Z} {A' B' : Set Z'} (h : A ⊆ B) (h' : A' ⊆ B')
    (hA : Set.MapsTo G A A') (hB : Set.MapsTo G B B') (n : ℕ) :
    E.relHomologyπ φ h n ≫ E.relHomologyMap φ E' φ' G g w h h' hA hB n =
      HomologicalComplex.homologyMap (E.subsetMap φ E' φ' G g w B B' hB) n ≫
        E'.relHomologyπ φ' h' n :=
  (HomologicalComplex.homologyMap_comp _ _ _).symm.trans
    ((congrArg (fun k => HomologicalComplex.homologyMap k n) (cokernel.π_desc _ _ _)).trans
      (HomologicalComplex.homologyMap_comp _ _ _))

/-- The connecting maps are natural: they commute with the maps induced by a map of pairs. -/
theorem relHomologyδ_comp_homologyMap_subsetMap (G : Z ⟶ Z') (g : E.HomOver E' f)
    (w : G ≫ φ' = φ ≫ f) {A B : Set Z} {A' B' : Set Z'} (h : A ⊆ B) (h' : A' ⊆ B')
    (hA : Set.MapsTo G A A') (hB : Set.MapsTo G B B') (n : ℕ) :
    E.relHomologyδ φ h n ≫ HomologicalComplex.homologyMap (E.subsetMap φ E' φ' G g w A A' hA) n =
      E.relHomologyMap φ E' φ' G g w h h' hA hB (n + 1) ≫ E'.relHomologyδ φ' h' n :=
  HomologicalComplex.HomologySequence.δ_naturality
    (E.pairShortComplexMap φ E' φ' G g w h h' hA hB)
    (E.pairShortComplex_shortExact φ h) (E'.pairShortComplex_shortExact φ' h') (n + 1) n rfl

end RelativeMaps

section RelativePoint

variable (E : (TopCat.of PUnit.{u + 1}).Sheaf (ModuleCat.{u} K))

open scoped Classical in
/-- Over the point, for a sheaf with a nonzero stalk and a discrete space `Z`, the relative
homology `H₀(B, ∅; E)` of a nonempty subspace `B` of `Z` is not zero: the class of a point of `B`
with a nonzero germ is not a boundary. -/
theorem not_isZero_relHomology_empty_zero {Z : TopCat.{u}} [DiscreteTopology Z]
    (ψ : Z ⟶ TopCat.of PUnit.{u + 1}) (B : Set Z) (b : B) (v : E.presheaf.stalk PUnit.unit)
    (hv : v ≠ 0) : ¬ IsZero (E.relHomology ψ B ∅ (Set.empty_subset B) 0) := by
  have hπ : Function.Injective (E.relHomologyπ ψ (Set.empty_subset B) 0).hom := by
    rw [← LinearMap.ker_eq_bot, ← range_homologyMap_subsetChainMap_eq_ker_relHomologyπ]
    have : IsEmpty (TopCat.of ↥(∅ : Set Z)) := ⟨fun x => x.2⟩
    have hz : IsZero ((E.subsetChainComplex ψ (∅ : Set Z)).homology 0) :=
      (HomologicalComplex.homologyFunctor _ _ 0).map_isZero
        (E.isZero_singularChainComplex_of_isEmpty _)
    rw [hz.eq_of_src (HomologicalComplex.homologyMap _ 0) 0, ModuleCat.hom_zero]
    exact LinearMap.range_zero
  have : DiscreteTopology (TopCat.of ↥B) := (inferInstance : DiscreteTopology ↥B)
  have hd : (E.subsetChainComplex ψ B).d 1 0 = 0 := singularChainComplex_d_one_eq_zero_punit E _
  have hℓ : Function.Injective (homologyClassZero (E.subsetChainComplex ψ B)).hom :=
    (ModuleCat.mono_iff_injective _).1 (mono_homologyClassZero _ hd)
  obtain ⟨U, m, u, hu⟩ := Presheaf.exists_germ_eq E.presheaf v
  let q : SingularSimplex (subsetInclusion B ≫ ψ) ⦋0⦌ :=
    ⟨(ContinuousMap.const _ b, ContinuousMap.const _ PUnit.unit), rfl⟩
  let s : E.pullbackSections q.1.2 := ⟨_, pullbackSections.germ_mem E q.1.2 U (fun _ => m) u⟩
  have hz : (DFinsupp.single q s : E.singularChains _ ⦋0⦌) ≠ 0 := fun h => by
    have h1 := congrArg (fun c : E.singularChains _ ⦋0⦌ => (c q).1 default) h
    simp only at h1
    rw [DFinsupp.single_eq_same, DFinsupp.zero_apply] at h1
    exact hv (hu.symm.trans h1)
  intro hzero
  have := ModuleCat.subsingleton_of_isZero hzero
  exact hz (hℓ (hπ (Subsingleton.elim _ _)))

/-- The relative homology `H₀(pt, ∅; E)` of the point with respect to the empty subspace is not
zero when the stalk of `E` is not. -/
theorem not_isZero_relativeSingularHomology_empty_zero (v : E.presheaf.stalk PUnit.unit)
    (hv : v ≠ 0) : ¬ IsZero (E.relativeSingularHomology ∅ 0) :=
  not_isZero_relHomology_empty_zero E (𝟙 _) Set.univ ⟨PUnit.unit, Set.mem_univ _⟩ v hv

end RelativePoint

section RelativeSingular

/-- `Hₙ(Y, Y; E) = 0`: the relative homology of a space with respect to itself vanishes. -/
theorem isZero_relativeSingularHomology_univ (n : ℕ) :
    IsZero (E.relativeSingularHomology Set.univ n) :=
  E.isZero_relHomology_self (𝟙 Y) Set.univ n

/-- The relative homology of the empty space vanishes. -/
theorem isZero_relativeSingularHomology_of_isEmpty [IsEmpty Y] (Y' : Set Y) (n : ℕ) :
    IsZero (E.relativeSingularHomology Y' n) :=
  E.isZero_relHomology_of_isEmpty (𝟙 Y) _ n

/-- The relative groups `Hₙ(Y, Y'; E)` sit in the long exact sequence of the pair: at
`Hₙ₊₁(Y, Y'; E)` the image of the map from `Hₙ₊₁(Y; E)` is the kernel of the connecting map to
`Hₙ(Y'; E)`. -/
theorem range_relHomologyπ_eq_ker_relHomologyδ_relativeSingularHomology (Y' : Set Y) (n : ℕ) :
    LinearMap.range (E.relHomologyπ (𝟙 Y) (Set.subset_univ Y') (n + 1) :
        _ ⟶ E.relativeSingularHomology Y' (n + 1)).hom =
      LinearMap.ker (E.relHomologyδ (𝟙 Y) (Set.subset_univ Y') n).hom :=
  E.range_relHomologyπ_eq_ker_relHomologyδ (𝟙 Y) (Set.subset_univ Y') n

end RelativeSingular

section CellularChains

/-- In degree `n` the cellular chain complex is the relative homology `Hₙ(Xₙ, Xₙ₋₁; E)` of the
pair of skeleta, with `Xₙ` the union of the cells of dimension at most `n`. -/
theorem cellularChainComplex_X (P : CellOver Y) (n : ℕ)
    (h : skeletonLTSet P.left n ⊆ skeletonLTSet P.left (n + 1)) :
    (E.cellularChainComplex P).X n =
      E.relHomology P.hom (skeletonLTSet P.left (n + 1)) (skeletonLTSet P.left n) h n :=
  rfl

/-- The differential of the cellular chain complex is the cellular boundary map: the connecting
map `Hₙ₊₁(Xₙ₊₁, Xₙ; E) → Hₙ(Xₙ; E)` followed by the map `Hₙ(Xₙ; E) → Hₙ(Xₙ, Xₙ₋₁; E)`. -/
theorem cellularChainComplex_d (P : CellOver Y) (n : ℕ)
    (h : skeletonLTSet P.left n ⊆ skeletonLTSet P.left (n + 1))
    (h' : skeletonLTSet P.left (n + 1) ⊆ skeletonLTSet P.left (n + 1 + 1)) :
    (E.cellularChainComplex P).d (n + 1) n =
      E.relHomologyδ P.hom h' n ≫ E.relHomologyπ P.hom h n :=
  ChainComplex.of_d _ _ n

/-- The functor of cellular chains sends an object of `Cell_Y` to its cellular chain complex. -/
theorem cellularChainFunctor_obj (P : CellOver Y) :
    E.cellularChainFunctor.obj P = E.cellularChainComplex P :=
  rfl

/-- The functor of cellular chains sends a morphism of `Cell_Y` to the chain map that is, in
degree `n`, the map of relative homology of the pairs of skeleta induced by it, with the identity
on coefficients. -/
theorem cellularChainFunctor_map_f {P Q : CellOver Y} (α : P ⟶ Q) (n : ℕ)
    (w : toTop.map α.left ≫ Q.hom = P.hom ≫ 𝟙 Y)
    (h : skeletonLTSet P.left n ⊆ skeletonLTSet P.left (n + 1))
    (h' : skeletonLTSet Q.left n ⊆ skeletonLTSet Q.left (n + 1))
    (hA : Set.MapsTo (toTop.map α.left) (skeletonLTSet P.left n) (skeletonLTSet Q.left n))
    (hB : Set.MapsTo (toTop.map α.left) (skeletonLTSet P.left (n + 1))
      (skeletonLTSet Q.left (n + 1))) :
    (E.cellularChainFunctor.map α).f n =
      E.relHomologyMap P.hom E Q.hom (toTop.map α.left) (HomOver.id E) w h h' hA hB n :=
  rfl

/-- The empty complex has no cellular chains. -/
theorem isZero_cellularChainComplex_X_of_isEmpty (P : CellOver Y)
    [IsEmpty (toTop.{u}.obj P.left)] (n : ℕ) : IsZero ((E.cellularChainComplex P).X n) :=
  E.isZero_cellularChainModule_of_isEmpty P n

/-- The point complex has no cellular chains in positive degrees. -/
theorem isZero_cellularChainComplex_pointComplex_X_succ (p : toTop.obj pointComplex ⟶ Y)
    (n : ℕ) : IsZero ((E.cellularChainComplex (CostructuredArrow.mk p)).X (n + 1)) :=
  E.isZero_cellularChainModule_pointComplex_succ p n

end CellularChains

end TopCat.Sheaf

namespace TopCat.Sheaf

open Topology FiniteRegularCWComplex

variable {K : Type u} [Field K]

section Comp

variable {Y Y' Y'' : TopCat.{u}} (E : Y.Sheaf (ModuleCat.{u} K)) (E' : Y'.Sheaf (ModuleCat.{u} K))
  (E'' : Y''.Sheaf (ModuleCat.{u} K)) {f : Y ⟶ Y'} {f' : Y' ⟶ Y''}

/-- The maps of cellular chain complexes induced by maps of complexes that preserve
skeleta compose. -/
theorem cellularMapOver_comp_eq' {P : CellOver Y} {Q : CellOver Y'} {R : CellOver Y''}
    (G : toTop.obj P.left ⟶ toTop.obj Q.left) (G' : toTop.obj Q.left ⟶ toTop.obj R.left)
    (g : E.HomOver E' f) (g' : E'.HomOver E'' f') (g'' : E.HomOver E'' (f ≫ f'))
    (w : G ≫ Q.hom = P.hom ≫ f) (w' : G' ≫ R.hom = Q.hom ≫ f')
    (w'' : (G ≫ G') ≫ R.hom = P.hom ≫ f ≫ f')
    (hG : ∀ k, Set.MapsTo G (skeletonLTSet P.left k) (skeletonLTSet Q.left k))
    (hG' : ∀ k, Set.MapsTo G' (skeletonLTSet Q.left k) (skeletonLTSet R.left k))
    (hG'' : ∀ k, Set.MapsTo (G ≫ G') (skeletonLTSet P.left k) (skeletonLTSet R.left k))
    (hg : ∀ y x, g'.stalkMap (f y) (g.stalkMap y x) = g''.stalkMap y x) :
    E.cellularMapOver E' G g w hG ≫ E'.cellularMapOver E'' G' g' w' hG' =
      E.cellularMapOver E'' (G ≫ G') g'' w'' hG'' := by
  ext n : 1
  simp only [cellularMapOver, HomologicalComplex.comp_f, relHomologyMap]
  refine (HomologicalComplex.homologyMap_comp _ _ _).symm.trans ?_
  congr 1
  refine coequalizer.hom_ext ?_
  change cokernel.π _ ≫ _ = cokernel.π _ ≫ _
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (cokernel.π_desc _ _ _)).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (cokernel.π_desc _ _ _)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (mapChainMap_comp E _ E' _ E'' _ _ _ g g' g'' _ _
        (by ext a; exact congrArg (fun k : toTop.obj P.left ⟶ Y'' => k a.1) w'') hg)).trans
      (cokernel.π_desc _ _ _).symm)))))

end Comp

section Point

variable (E : (TopCat.of PUnit.{u + 1}).Sheaf (ModuleCat.{u} K))

/-- The point of the point complex. -/
def pointComplexPoint : toTop.{u}.obj pointComplex := ⟨⟨default, Set.mem_univ _⟩⟩

/-- The point complex over the point. -/
def pointOver : CellOver (TopCat.of PUnit.{u + 1}) :=
  CostructuredArrow.mk (TopCat.ofHom (ContinuousMap.const (toTop.{u}.obj pointComplex) PUnit.unit))

/-- The constant map of a complex to the point complex. -/
def toPointComplex (X : FiniteRegularCWComplex) : toTop.{u}.obj X ⟶ toTop.{u}.obj pointComplex :=
  TopCat.ofHom (ContinuousMap.const _ pointComplexPoint)

theorem toPointComplex_mapsTo (X : FiniteRegularCWComplex) (k : ℕ) :
    Set.MapsTo (toPointComplex.{u} X) (skeletonLTSet X k) (skeletonLTSet pointComplex k) := by
  intro x hx
  cases k with
  | zero => rw [skeletonLTSet_zero] at hx; exact hx.elim
  | succ k => rw [skeletonLTSet_pointComplex (Nat.succ_le_succ (Nat.zero_le k))]; trivial

/-- The map of cellular chain complexes induced by the constant map to the point complex. -/
def toPointChains (P : CellOver (TopCat.of PUnit.{u + 1})) :
    E.cellularChainFunctor.obj P ⟶ E.cellularChainFunctor.obj pointOver :=
  E.cellularMapOver E (P := P) (Q := pointOver) (toPointComplex P.left) (HomOver.id E) rfl
    (toPointComplex_mapsTo P.left)

/-- The map of cellular chain complexes depends only on the map of complexes. -/
theorem cellularMapOver_congr' {Y Y' : TopCat.{u}} (E₁ : Y.Sheaf (ModuleCat.{u} K))
    (E₂ : Y'.Sheaf (ModuleCat.{u} K)) {f : Y ⟶ Y'} {P : CellOver Y} {Q : CellOver Y'}
    {G G' : toTop.obj P.left ⟶ toTop.obj Q.left} (h : G = G') (g : E₁.HomOver E₂ f)
    (w : G ≫ Q.hom = P.hom ≫ f)
    (hG : ∀ k, Set.MapsTo G (skeletonLTSet P.left k) (skeletonLTSet Q.left k))
    (w' : G' ≫ Q.hom = P.hom ≫ f)
    (hG' : ∀ k, Set.MapsTo G' (skeletonLTSet P.left k) (skeletonLTSet Q.left k)) :
    E₁.cellularMapOver E₂ G g w hG = E₁.cellularMapOver E₂ G' g w' hG' := by
  subst h; rfl

theorem cellularChainFunctor_map_toPointChains {P P' : CellOver (TopCat.of PUnit.{u + 1})}
    (α : P ⟶ P') : E.cellularChainFunctor.map α ≫ toPointChains E P' = toPointChains E P := by
  have h : toTop.map α.left ≫ toPointComplex.{u} P'.left = toPointComplex P.left := rfl
  have w'' : (toTop.map α.left ≫ toPointComplex.{u} P'.left) ≫ pointOver.hom =
      P.hom ≫ 𝟙 _ ≫ 𝟙 _ := rfl
  have hG'' : ∀ k, Set.MapsTo (toTop.map α.left ≫ toPointComplex.{u} P'.left)
      (skeletonLTSet P.left k) (skeletonLTSet pointComplex k) := toPointComplex_mapsTo P.left
  refine (cellularMapOver_comp_eq' E E E (P := P) (Q := P') (R := pointOver) (toTop.map α.left)
    (toPointComplex P'.left) (HomOver.id E) (HomOver.id E) (HomOver.id E)
    ((CostructuredArrow.w α).trans (Category.comp_id _).symm) rfl w''
    _ (toPointComplex_mapsTo P'.left) hG'' fun _ _ => rfl).trans ?_
  exact cellularMapOver_congr' E E h (HomOver.id E) _ _ _ _

theorem toPointChains_pointOver : toPointChains E pointOver = 𝟙 _ := by
  have h : toPointComplex.{u} pointComplex = toTop.map (𝟙 pointComplex) := by
    ext x
    exact ULift.ext _ _ (Subtype.ext (Subsingleton.elim (α := Fin 0 → ℝ) _ _))
  exact (cellularMapOver_congr' E E h (HomOver.id E) _ _ _ _).trans
    (E.cellularChainFunctor.map_id pointOver)

/-- The cocone over the cellular chain functor of the point whose vertex is the cellular chain
complex of the point complex and whose legs are induced by the constant maps. -/
def pointCocone : Cocone E.cellularChainFunctor where
  pt := E.cellularChainFunctor.obj pointOver
  ι :=
    { app := toPointChains E
      naturality := fun _ _ α =>
        (cellularChainFunctor_map_toPointChains E α).trans (Category.comp_id _).symm }

/-- Over the point, with a nonzero stalk, the cellular chains of the point complex in degree `0`
are not zero: they are `H₀(pt, ∅; E)`. -/
theorem not_isZero_cellularChainModule_pointOver_zero (v : E.presheaf.stalk PUnit.unit)
    (hv : v ≠ 0) : ¬ IsZero (E.cellularChainModule pointOver 0) := by
  have : Subsingleton (toTop.{u}.obj pointComplex) :=
    ⟨fun a b => ULift.ext _ _ (Subtype.ext (Subsingleton.elim (α := Fin 0 → ℝ) _ _))⟩
  have hb : pointComplexPoint.{u} ∈ skeletonLTSet.{u} pointComplex 1 := by
    rw [skeletonLTSet_pointComplex le_rfl]; trivial
  have key : ∀ (A : Set (toTop.{u}.obj pointComplex)) (h : A ⊆ skeletonLTSet pointComplex 1),
      A = ∅ → ¬ IsZero (E.relHomology pointOver.hom (skeletonLTSet pointComplex 1) A h 0) := by
    rintro A h rfl
    exact not_isZero_relHomology_empty_zero (Z := toTop.{u}.obj pointComplex) E pointOver.hom _
      ⟨pointComplexPoint, hb⟩ v hv
  exact key _ _ (skeletonLTSet_zero pointComplex)

/-- The cellular chain complex of the point complex is a retract of `C_*(pt, E)`. -/
theorem colimit_ι_pointOver_desc :
    colimit.ι E.cellularChainFunctor pointOver ≫ colimit.desc _ (pointCocone E) = 𝟙 _ :=
  (colimit.ι_desc _ _).trans (toPointChains_pointOver E)

theorem not_isZero_cellularColimitComplex (v : E.presheaf.stalk PUnit.unit) (hv : v ≠ 0) :
    ¬ IsZero E.cellularColimitComplex := by
  intro hzero
  refine not_isZero_cellularChainModule_pointOver_zero E v hv ?_
  have h0 : 𝟙 (E.cellularChainFunctor.obj pointOver) = 0 := by
    rw [← colimit_ι_pointOver_desc]
    exact (congrArg (· ≫ _) (hzero.eq_of_tgt _ 0)).trans zero_comp
  have h1 : IsZero (E.cellularChainFunctor.obj pointOver) := (IsZero.iff_id_eq_zero _).2 h0
  exact (HomologicalComplex.eval _ _ 0).map_isZero h1

end Point

section CellularPoint

variable (E : (TopCat.of PUnit.{u + 1}).Sheaf (ModuleCat.{u} K))

/-- Over the point, for a sheaf with a nonzero stalk, the cellular chains of the point complex in
degree `0` are not zero. -/
theorem not_isZero_cellularChainComplex_pointOver_X_zero (v : E.presheaf.stalk PUnit.unit)
    (hv : v ≠ 0) : ¬ IsZero ((E.cellularChainComplex pointOver).X 0) :=
  not_isZero_cellularChainModule_pointOver_zero E v hv

/-- Value: over the point, the cellular chains of the point complex in degree `0` are the stalk
of the sheaf: `C₀ = H₀(pt, ∅; E) ≅ E_pt`. -/
theorem nonempty_cellularChainComplex_pointOver_X_zero_iso :
    Nonempty ((E.cellularChainComplex pointOver).X 0 ≅ E.presheaf.stalk PUnit.unit) := by
  have hb : pointComplexPoint.{u} ∈ skeletonLTSet.{u} pointComplex 1 := by
    rw [skeletonLTSet_pointComplex le_rfl]; trivial
  have : Unique (TopCat.of ↥(skeletonLTSet.{u} pointComplex 1)) :=
    { default := ⟨pointComplexPoint, hb⟩
      uniq := fun a => Subtype.ext (ULift.ext _ _ (Subtype.ext
        (Subsingleton.elim (α := Fin 0 → ℝ) _ _))) }
  have key : ∀ (A : Set (toTop.{u}.obj pointComplex)) (h : A ⊆ skeletonLTSet pointComplex 1),
      A = ∅ → Nonempty (E.relHomology pointOver.hom (skeletonLTSet pointComplex 1) A h 0 ≅
        E.presheaf.stalk PUnit.unit) := by
    rintro A h rfl
    have : IsEmpty (TopCat.of ↥(∅ : Set (toTop.{u}.obj pointComplex))) := ⟨fun x => x.2⟩
    have hf : E.subsetChainMap pointOver.hom h = 0 :=
      (E.isZero_singularChainComplex_of_isEmpty
        (subsetInclusion (∅ : Set (toTop.{u}.obj pointComplex)) ≫ pointOver.hom)).eq_of_src _ _
    have : IsIso (cokernel.π (E.subsetChainMap pointOver.hom h)) := by
      rw [hf]; infer_instance
    exact ⟨(asIso ((HomologicalComplex.homologyFunctor _ _ 0).map
        (cokernel.π (E.subsetChainMap pointOver.hom h)))).symm ≪≫
      (HomologicalComplex.homologyFunctor _ _ 0).mapIso
        (singularChainComplexIsoAlternatingConst E
          (subsetInclusion (skeletonLTSet.{u} pointComplex 1) ≫ pointOver.hom)) ≪≫
      ChainComplex.alternatingConstHomologyZero _⟩
  exact key _ _ (skeletonLTSet_zero pointComplex)

/-- Over the point, for a sheaf with a nonzero stalk, the cellular boundary map
`C₁ᶜᵉˡˡ → C₀ᶜᵉˡˡ` of the interval is not zero. -/
theorem cellularChainComplex_intervalComplex_d_ne_zero (v : E.presheaf.stalk PUnit.unit)
    (hv : v ≠ 0) :
    (E.cellularChainComplex (CostructuredArrow.mk (TopCat.ofHom (ContinuousMap.const
      (toTop.{u}.obj intervalComplex) PUnit.unit)) : CellOver (TopCat.of PUnit.{u + 1}))).d 1 0
        ≠ 0 := fun h =>
  cellularD_intervalComplex_ne_zero E v hv ((ChainComplex.of_d _ _ 0).symm.trans h)

/-- Over the point, the cellular chain complex of the point complex is a retract of `C_*(pt, E)`:
the colimit over `Cell_pt` does not collapse it. -/
theorem exists_retract_cellularColimitComplex :
    ∃ (i : E.cellularChainComplex pointOver ⟶ E.cellularColimitComplex)
      (r : E.cellularColimitComplex ⟶ E.cellularChainComplex pointOver), i ≫ r = 𝟙 _ :=
  ⟨colimit.ι E.cellularChainFunctor pointOver, colimit.desc _ (pointCocone E),
    colimit_ι_pointOver_desc E⟩

end CellularPoint

section ColimitMap

variable {Y Y' Y'' : TopCat.{u}} {E E₁ E₂ : Y.Sheaf (ModuleCat.{u} K)}
  {E' : Y'.Sheaf (ModuleCat.{u} K)} {E'' : Y''.Sheaf (ModuleCat.{u} K)} {f : Y ⟶ Y'}
  {f' : Y' ⟶ Y''}

/-- The maps of colimit complexes induced by maps over continuous maps compose. -/
theorem cellularColimitMapOver_comp (g : E.HomOver E' f) (g' : E'.HomOver E'' f') :
    cellularColimitMapOver (g.comp g') = cellularColimitMapOver g ≫ cellularColimitMapOver g' := by
  refine colimit.hom_ext fun P => ?_
  change colimit.ι E.cellularChainFunctor P ≫ colimMap (cellularChainNatTransOver (g.comp g')) ≫
      colimit.pre E''.cellularChainFunctor (CostructuredArrow.map (f ≫ f')) =
    colimit.ι E.cellularChainFunctor P ≫ (colimMap (cellularChainNatTransOver g) ≫
      colimit.pre E'.cellularChainFunctor (CostructuredArrow.map f)) ≫
      colimMap (cellularChainNatTransOver g') ≫
      colimit.pre E''.cellularChainFunctor (CostructuredArrow.map f')
  rw [ι_colimMap_assoc, colimit.ι_pre, Category.assoc, ι_colimMap_assoc, colimit.ι_pre_assoc,
    ι_colimMap_assoc, colimit.ι_pre, ← Category.assoc]
  refine congrArg (· ≫ colimit.ι E''.cellularChainFunctor _) ?_
  exact ((cellularMapOver_comp_eq' E E' E'' (P := P) (Q := (CostructuredArrow.map f).obj P)
    (R := (CostructuredArrow.map (f ≫ f')).obj P) (𝟙 _) (𝟙 _) g g' (g.comp g')
    (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)
    (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h) (fun _ _ => rfl)).trans
    (cellularMapOver_congr' E E'' (Category.comp_id _) _ _ _ _ _)).symm

end ColimitMap

end TopCat.Sheaf

/-!
## Singular chains on generators, and the point

The restriction of sections and of simplices, the maps of chains, the simplicial structure and
the boundary on the generators `(σ, s)`; then the point: sections over a simplex are constant,
the chain complex is `E_pt ←0- E_pt ←𝟙- E_pt ←0- ⋯`, and `H_n(pt; E)` is `E_pt` for `n = 0` and
`0` for `n > 0`.
-/

namespace TopCat.Sheaf

section SingularGenerators

variable {K : Type u} [Field K] {Y : TopCat.{u}} (E : Y.Sheaf (ModuleCat.{u} K))
  {Z : TopCat.{u}} (φ : Z ⟶ Y)

/-- The restriction of a section of `σ*E` along `g` is the family `t' ↦ s (g t')`. -/
theorem pullbackSections.restrict_apply {T T' : Type*} [TopologicalSpace T]
    [TopologicalSpace T'] (σ : C(T, Y)) (g : C(T', T)) (s : E.pullbackSections σ) (t' : T') :
    (pullbackSections.restrict E σ g s).1 t' = s.1 (g t') :=
  rfl

/-- Restriction of sections along the identity is the identity. -/
theorem pullbackSections.restrict_id {T : Type*} [TopologicalSpace T] (σ : C(T, Y))
    (s : E.pullbackSections σ) : pullbackSections.restrict E σ (ContinuousMap.id T) s = s :=
  rfl

/-- Restriction of sections is functorial: along `g` and then along `h` is along `g ∘ h`. -/
theorem pullbackSections.restrict_comp {T T' T'' : Type*} [TopologicalSpace T]
    [TopologicalSpace T'] [TopologicalSpace T''] (σ : C(T, Y)) (g : C(T', T)) (h : C(T'', T'))
    (s : E.pullbackSections σ) :
    pullbackSections.restrict E (σ.comp g) h (pullbackSections.restrict E σ g s) =
      pullbackSections.restrict E σ (g.comp h) s :=
  rfl

/-- A singular simplex of `φ : Z ⟶ Y` is a singular simplex `σ` of `Z` together with `φ ∘ σ`:
the first component is any continuous map `Δⁿ → Z`, and it determines the second. -/
theorem SingularSimplex.exists_equiv (n : SimplexCategory) :
    ∃ e : SingularSimplex φ n ≃ C(toTop₀.obj n, Z),
      ∀ p : SingularSimplex φ n, e p = p.1.1 ∧ p.1.2 = φ.hom.comp (e p) :=
  ⟨SingularSimplex.equiv φ n, fun p => ⟨rfl, p.2.symm⟩⟩

/-- The singular simplices of `φ : Z ⟶ Y` are as many as the singular simplices of `Z`: the
second component leaves no further choice. -/
theorem SingularSimplex.nonempty_equiv (n : SimplexCategory) :
    Nonempty (SingularSimplex φ n ≃ C(toTop₀.obj n, Z)) :=
  ⟨SingularSimplex.equiv φ n⟩

variable {φ} in
/-- The restriction of a singular simplex along `g : Δᵐ → Δⁿ` composes both components with
`g`. -/
theorem SingularSimplex.restrict_eq {n m : SimplexCategory} (p : SingularSimplex φ n)
    (g : C(toTop₀.obj m, toTop₀.obj n)) :
    (p.restrict g).1.1 = p.1.1.comp g ∧ (p.restrict g).1.2 = p.1.2.comp g :=
  ⟨rfl, rfl⟩

variable {φ} in
/-- Restriction of simplices along the identity is the identity. -/
theorem SingularSimplex.restrict_id {n : SimplexCategory} (p : SingularSimplex φ n) :
    p.restrict (ContinuousMap.id _) = p :=
  rfl

variable {φ} in
/-- Restriction of simplices is functorial. -/
theorem SingularSimplex.restrict_restrict {n m l : SimplexCategory} (p : SingularSimplex φ n)
    (g : C(toTop₀.obj m, toTop₀.obj n)) (h : C(toTop₀.obj l, toTop₀.obj m)) :
    (p.restrict g).restrict h = p.restrict (g.comp h) :=
  rfl

open scoped Classical in
/-- On a chain supported on one simplex, `singularChainsMap F g` moves the simplex by `F` and
the coefficient by `g`. -/
theorem singularChainsMap_single {Y' Z' : TopCat.{u}} {E' : Y'.Sheaf (ModuleCat.{u} K)}
    {φ' : Z' ⟶ Y'} {n m : SimplexCategory} (F : SingularSimplex φ n → SingularSimplex φ' m)
    (g : ∀ p : SingularSimplex φ n,
      E.pullbackSections p.1.2 →ₗ[K] E'.pullbackSections (F p).1.2)
    (p : SingularSimplex φ n) (s : E.pullbackSections p.1.2) :
    singularChainsMap F g (DFinsupp.single p s) =
      (DFinsupp.single (F p) (g p s) : E'.singularChains φ' m) :=
  singularChainsMap_apply_single F g p s

open scoped Classical in
/-- `singularChainsMap` is additive in the chain: it is determined by its values on the
generators, and on a sum of two generators it is the sum of their images. -/
theorem singularChainsMap_single_add {Y' Z' : TopCat.{u}} {E' : Y'.Sheaf (ModuleCat.{u} K)}
    {φ' : Z' ⟶ Y'} {n m : SimplexCategory} (F : SingularSimplex φ n → SingularSimplex φ' m)
    (g : ∀ p : SingularSimplex φ n,
      E.pullbackSections p.1.2 →ₗ[K] E'.pullbackSections (F p).1.2)
    (p q : SingularSimplex φ n) (s : E.pullbackSections p.1.2) (t : E.pullbackSections q.1.2) :
    singularChainsMap F g (DFinsupp.single p s + DFinsupp.single q t) =
      (DFinsupp.single (F p) (g p s) + DFinsupp.single (F q) (g q t) :
        E'.singularChains φ' m) := by
  rw [map_add, singularChainsMap_apply_single, singularChainsMap_apply_single]

open scoped Classical in
/-- `singularChainsMap` of the identity of simplices and of coefficients is the identity. -/
theorem singularChainsMap_id {n : SimplexCategory} :
    singularChainsMap (E := E) (φ := φ) (n := n) (fun p => p) (fun _ => LinearMap.id) =
      LinearMap.id :=
  DFinsupp.lhom_ext fun p s => singularChainsMap_apply_single _ _ p s

open scoped Classical in
/-- `singularChainsMap` is compatible with composition. -/
theorem singularChainsMap_comp {Y' Z' Y'' Z'' : TopCat.{u}} {E' : Y'.Sheaf (ModuleCat.{u} K)}
    {φ' : Z' ⟶ Y'} {E'' : Y''.Sheaf (ModuleCat.{u} K)} {φ'' : Z'' ⟶ Y''}
    {n m l : SimplexCategory} (F : SingularSimplex φ n → SingularSimplex φ' m)
    (g : ∀ p : SingularSimplex φ n,
      E.pullbackSections p.1.2 →ₗ[K] E'.pullbackSections (F p).1.2)
    (F' : SingularSimplex φ' m → SingularSimplex φ'' l)
    (g' : ∀ p : SingularSimplex φ' m,
      E'.pullbackSections p.1.2 →ₗ[K] E''.pullbackSections (F' p).1.2) :
    (singularChainsMap F' g').comp (singularChainsMap F g) =
      singularChainsMap (fun p => F' (F p)) fun p => (g' (F p)).comp (g p) := by
  refine DFinsupp.lhom_ext fun p s => ?_
  rw [LinearMap.comp_apply, singularChainsMap_apply_single, singularChainsMap_apply_single,
    singularChainsMap_apply_single]
  rfl

open scoped Classical in
/-- The simplicial module of singular chains has the chains `C_n(Z; E)` in degree `n`, and
`θ : m ⟶ n` acts on a generator by restricting the simplex and its section along `Δ^m → Δ^n`. -/
theorem singularSimplicialModule_map_single {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m)
    (p : SingularSimplex φ n.unop) (s : E.pullbackSections p.1.2) :
    (E.singularSimplicialModule φ).obj n = ModuleCat.of K (E.singularChains φ n.unop) ∧
    ((E.singularSimplicialModule φ).map θ).hom (DFinsupp.single p s) =
      (DFinsupp.single (p.restrict (toTop₀.map θ.unop).hom)
        (pullbackSections.restrict E p.1.2 (toTop₀.map θ.unop).hom s) :
        E.singularChains φ m.unop) :=
  ⟨rfl, singularChainsMap_apply_single _ _ p s⟩

open scoped Classical in
/-- The `i`-th face of a generator is its restriction to the `i`-th face of the simplex. -/
theorem singularSimplicialModule_δ_single {n : ℕ} (i : Fin (n + 2))
    (p : SingularSimplex φ ⦋n + 1⦌) (s : E.pullbackSections p.1.2) :
    ((E.singularSimplicialModule φ).δ i).hom (DFinsupp.single p s) =
      (DFinsupp.single (p.restrict (toTop₀.map (δ i)).hom)
        (pullbackSections.restrict E p.1.2 (toTop₀.map (δ i)).hom s) :
        E.singularChains φ ⦋n⦌) :=
  singularChainsMap_apply_single _ _ p s

open scoped Classical in
/-- The boundary of a generator in every degree: `∂(σ, s) = ∑ᵢ (-1)ⁱ (σ ∘ δᵢ, s ∘ δᵢ)`, in the
chains `C_n(Z; E)` that are the terms of the singular chain complex. -/
theorem singularChainComplex_d_single (n : ℕ) (p : SingularSimplex φ ⦋n + 1⦌)
    (s : E.pullbackSections p.1.2) :
    (E.singularChainComplex φ).X n = ModuleCat.of K (E.singularChains φ ⦋n⦌) ∧
    ((E.singularChainComplex φ).d (n + 1) n).hom (DFinsupp.single p s) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        (DFinsupp.single (p.restrict (toTop₀.map (δ i)).hom)
          (pullbackSections.restrict E p.1.2 (toTop₀.map (δ i)).hom s) :
          E.singularChains φ ⦋n⦌) :=
  ⟨rfl, (alternatingFaceMapComplex_d_apply (E.singularSimplicialModule φ) n _).trans
    (Finset.sum_congr rfl fun i _ =>
      congrArg _ (singularSimplicialModule_δ_single E φ i p s))⟩

end SingularGenerators

section SingularPoint

variable {K : Type u} [Field K] (E : (TopCat.of PUnit.{u + 1}).Sheaf (ModuleCat.{u} K))

/-- Over the point, the sections of `σ*E` over a preconnected space `T` are the constant
families: evaluation at any `t₀` is a linear equivalence with the stalk `E_pt`, and a section
takes the same value at all points. -/
theorem pullbackSections.exists_linearEquiv_stalk {T : Type*} [TopologicalSpace T]
    [PreconnectedSpace T] (σ : C(T, TopCat.of PUnit.{u + 1})) (t₀ : T) :
    ∃ e : E.pullbackSections σ ≃ₗ[K] E.presheaf.stalk PUnit.unit,
      ∀ (s : E.pullbackSections σ) (t : T), e s = s.1 t :=
  ⟨pullbackSections.evalEquiv E σ t₀, fun s t =>
    pullbackSections.apply_eq_of_preconnectedSpace E σ s t₀ t⟩

open scoped Classical in
/-- Non-example: over the point, on a preconnected space with two distinct points `x ≠ y`, the
family equal to `v ≠ 0` at `x` and to `0` elsewhere is not a section of `σ*E`: sections are
locally constant. -/
theorem pullbackSections.update_not_mem {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    (σ : C(T, TopCat.of PUnit.{u + 1})) {x y : T} (hxy : x ≠ y)
    {v : E.presheaf.stalk PUnit.unit} (hv : v ≠ 0) :
    (Function.update (0 : ∀ t, E.presheaf.stalk (σ t)) x v) ∉ E.pullbackSections σ := fun h =>
  hv (by
    have e := pullbackSections.apply_eq_of_preconnectedSpace E σ ⟨_, h⟩ x y
    simpa [Function.update_of_ne hxy.symm] using e)

/-- Example of a section that is only locally the germ family of a section of `E`: over the
point, on the discrete space of two points, the family equal to `v ≠ 0` at one point and to `0`
at the other is a section of `σ*E`, and no single section `u` of `E` over an open set has it as
its family of germs (compare `pullbackSections.update_not_mem` on a preconnected space). -/
theorem pullbackSections.update_mem_bool (σ : C(Bool, TopCat.of PUnit.{u + 1}))
    {v : E.presheaf.stalk PUnit.unit} (hv : v ≠ 0) :
    (Function.update (0 : ∀ t, E.presheaf.stalk (σ t)) true v) ∈ E.pullbackSections σ ∧
      ¬ ∃ (U : Opens (TopCat.of PUnit.{u + 1})) (u : E.presheaf.obj (op U)), ∀ t,
        ∃ h : σ t ∈ U, Function.update (0 : ∀ t, E.presheaf.stalk (σ t)) true v t =
          (E.presheaf.germ U (σ t) h).hom u := by
  refine ⟨by rw [pullbackSections.eq_top_of_discreteTopology]; exact Submodule.mem_top, ?_⟩
  rintro ⟨U, u, h⟩
  obtain ⟨h₁, e₁⟩ := h true
  obtain ⟨h₀, e₀⟩ := h false
  rw [Function.update_self] at e₁
  rw [Function.update_of_ne (by decide), Pi.zero_apply] at e₀
  exact hv (e₁.trans e₀.symm)

open scoped Classical in
/-- The singular chains of the point in each degree are the stalk: `C_n(pt; E) ≅ E_pt`, the
generator `(σ, s)` going to the value of `s`. -/
theorem singularChains_punit_exists_linearEquiv (n : SimplexCategory) :
    ∃ e : E.singularChains (𝟙 (TopCat.of PUnit.{u + 1})) n ≃ₗ[K] E.presheaf.stalk PUnit.unit,
      ∀ (p : SingularSimplex (𝟙 (TopCat.of PUnit.{u + 1})) n) (s : E.pullbackSections p.1.2)
        (t : toTop₀.obj n), e (DFinsupp.single p s) = s.1 t :=
  ⟨LinearEquiv.ofBijective _ (singularChainsEval_bijective E (𝟙 _) n), fun p s t =>
    singularChainsEval_single E (𝟙 _) n p s t⟩

/-- Example: over the point, for a countable discrete space `Z` and a sheaf with countable stalk
(the constant sheaf `ℚ`, say), the chains `C_n(Z; E)` are countable: they are the direct sum over
the simplices of the sections, not the product. -/
theorem countable_singularChains_of_discrete [Countable (E.presheaf.stalk PUnit.unit)]
    {Z : TopCat.{u}} [Countable Z] [DiscreteTopology Z] (ψ : Z ⟶ TopCat.of PUnit.{u + 1})
    (n : SimplexCategory) : Countable (E.singularChains ψ n) :=
  countable_singularChains E ψ n

/-- The singular chains of the point form the constant simplicial module on the stalk `E_pt`. -/
theorem nonempty_singularSimplicialModule_punit_iso :
    Nonempty (E.singularSimplicialModule (𝟙 (TopCat.of PUnit.{u + 1})) ≅
      (Functor.const _).obj (E.presheaf.stalk PUnit.unit)) :=
  ⟨singularSimplicialModuleIsoConst E (𝟙 _)⟩

/-- The singular chain complex of the point is `E_pt ←0- E_pt ←𝟙- E_pt ←0- ⋯`, the alternating
face map complex of the constant simplicial module on the stalk. -/
theorem nonempty_singularChainComplex_punit_iso :
    Nonempty (E.singularChainComplex (𝟙 (TopCat.of PUnit.{u + 1})) ≅
      ChainComplex.alternatingConst.obj (E.presheaf.stalk PUnit.unit)) :=
  ⟨singularChainComplexIsoAlternatingConst E (𝟙 _)⟩

/-- Value: `H_n(pt; E) = 0` for `n > 0`. -/
theorem isZero_singularHomology_punit_succ (n : ℕ) : IsZero (E.singularHomology (n + 1)) :=
  ((ChainComplex.alternatingConst_exactAt (E.presheaf.stalk PUnit.unit) (n + 1)
    n.succ_ne_zero).isZero_homology).of_iso
    ((HomologicalComplex.homologyFunctor _ _ (n + 1)).mapIso
      (singularChainComplexIsoAlternatingConst E (𝟙 _)))

/-- Value: `H_0(pt; E) ≅ E_pt`. -/
theorem nonempty_singularHomology_zero_punit_iso :
    Nonempty (E.singularHomology 0 ≅ E.presheaf.stalk PUnit.unit) :=
  ⟨singularHomologyZeroIsoStalk E⟩

end SingularPoint

/-!
## The maps of the long exact sequence on classes

The map to the relative homology sends the class of a cycle to the class of its image among the
relative chains, and the connecting map sends the class of a relative cycle to the class of the
boundary of a chain that lifts it.
-/

section Classes

variable {K : Type u} [Field K] {Y : TopCat.{u}} (E : Y.Sheaf (ModuleCat.{u} K))
  {Z : TopCat.{u}} (φ : Z ⟶ Y)

/-- The map `H_n(B; E) → H_n(B, A; E)` on classes: the class of a cycle of `B` goes to the class
of its image among the relative chains. -/
theorem homologyπ_comp_relHomologyπ {A B : Set Z} (h : A ⊆ B) (n : ℕ) :
    (E.subsetChainComplex φ B).homologyπ n ≫ E.relHomologyπ φ h n =
      HomologicalComplex.cyclesMap (cokernel.π (E.subsetChainMap φ h)) n ≫
        (E.relChainComplex φ h).homologyπ n :=
  HomologicalComplex.homologyπ_naturality _ n

/-- The connecting map on classes: for a family `x₂` of `(n + 1)`-chains of `B` whose boundary is
the image of a family `x₁` of `n`-chains of `A`, the class of `x₂` modulo the chains of `A` goes
to the class of `x₁`. -/
theorem relHomologyδ_eq {A B : Set Z} (h : A ⊆ B) (n : ℕ) {M : ModuleCat.{u} K}
    (x₂ : M ⟶ (E.subsetChainComplex φ B).X (n + 1)) (x₁ : M ⟶ (E.subsetChainComplex φ A).X n)
    (hx : x₁ ≫ (E.subsetChainMap φ h).f n = x₂ ≫ (E.subsetChainComplex φ B).d (n + 1) n)
    (k : ℕ) (hk : (ComplexShape.down ℕ).next n = k)
    (hx₃ : (x₂ ≫ (cokernel.π (E.subsetChainMap φ h)).f (n + 1)) ≫
      (E.relChainComplex φ h).d (n + 1) n = 0)
    (hx₁ : x₁ ≫ (E.subsetChainComplex φ A).d n k = 0) :
    (E.relChainComplex φ h).liftCycles (x₂ ≫ (cokernel.π (E.subsetChainMap φ h)).f (n + 1)) n
        (ChainComplex.next_nat_succ n) hx₃ ≫
      (E.relChainComplex φ h).homologyπ (n + 1) ≫ E.relHomologyδ φ h n =
      (E.subsetChainComplex φ A).liftCycles x₁ k hk hx₁ ≫
        (E.subsetChainComplex φ A).homologyπ n :=
  (E.pairShortComplex_shortExact φ h).δ_eq (n + 1) n rfl
    (x₂ ≫ (cokernel.π (E.subsetChainMap φ h)).f (n + 1)) hx₃ x₂ rfl x₁ hx k hk

end Classes

/-!
## The stalks along the map to the base

The chains of a space over `Y` are built from the stalks of the sheaf at the points of the image:
they vanish when these stalks do, and the cellular `0`-chains of the point over `y` vanish
exactly when the stalk at `y` does.
-/

section StalkAlongTheMap

variable {K : Type u} [Field K] {Y : TopCat.{u}} (E : Y.Sheaf (ModuleCat.{u} K))
  {Z : TopCat.{u}} (φ : Z ⟶ Y)

/-- The chains see the coefficients through the stalks at the points of the image of `φ` only:
if these stalks are zero, the complex of singular chains of `Z` with coefficients in `E` along
`φ` is zero, whatever the sheaf is elsewhere on `Y`. -/
theorem isZero_singularChainComplex_of_subsingleton_stalk
    (hφ : ∀ z, Subsingleton (E.presheaf.stalk (φ z))) : IsZero (E.singularChainComplex φ) :=
  isZero_of_isZero_X _ fun n => @ModuleCat.isZero_of_subsingleton _ _ _
    ⟨fun a b : E.singularChains φ ⦋n⦌ => DFinsupp.ext fun p => Subtype.ext (funext fun t => by
      have : Subsingleton (E.presheaf.stalk (p.1.2 t)) := by
        rw [← show φ (p.1.1 t) = p.1.2 t from DFunLike.congr_fun p.2 t]
        exact hφ _
      exact Subsingleton.elim _ _)⟩

/-- If the stalks of `E` at the points of the image of `φ` are zero, the relative homology of
every pair of subspaces of `Z`, with coefficients in `E` along `φ`, is zero. -/
theorem isZero_relHomology_of_subsingleton_stalk
    (hφ : ∀ z, Subsingleton (E.presheaf.stalk (φ z))) {A B : Set Z} (h : A ⊆ B) (n : ℕ) :
    IsZero (E.relHomology φ B A h n) := by
  have hepi : Epi (E.pairShortComplex φ h).g := (E.pairShortComplex_shortExact φ h).epi_g
  exact (HomologicalComplex.homologyFunctor _ _ n).map_isZero
    (@IsZero.of_epi _ _ _ _ _ _ hepi
      (E.isZero_singularChainComplex_of_subsingleton_stalk _ fun z => hφ z.1))

/-- The germs of one section at two equal points correspond. -/
theorem germ_heq (U : Opens Y) (u : E.presheaf.obj (op U)) {y y' : Y} (e : y = y') (h : y ∈ U)
    (h' : y' ∈ U) : (E.presheaf.germ U y h).hom u ≍ (E.presheaf.germ U y' h').hom u := by
  subst e; rfl

/-- A section of the pullback of `E` along a map `σ` with one value, over a preconnected space,
has the same germ at all points. -/
theorem pullbackSections.heq_of_preconnectedSpace {T : Type*} [TopologicalSpace T]
    [PreconnectedSpace T] (σ : C(T, Y)) (hσ : ∀ t t', σ t = σ t') (s : E.pullbackSections σ)
    (t t' : T) : s.1 t ≍ s.1 t' := by
  have key : ∀ t₀ : T, _root_.IsLocallyConstant fun t => cast (congrArg
      (fun y => ((E.presheaf.stalk y : ModuleCat.{u} K) : Type u)) (hσ t t₀)) (s.1 t) := fun t₀ => (_root_.IsLocallyConstant.iff_eventually_eq _).2 fun t => by
    obtain ⟨U, u, W, hW, h⟩ := (pullbackSections.mem_iff E σ s.1).1 s.2 t
    obtain ⟨hU, e⟩ := h t (mem_of_mem_nhds hW)
    filter_upwards [hW] with t₁ ht₁
    obtain ⟨hU₁, e₁⟩ := h t₁ ht₁
    refine eq_of_heq ((cast_heq _ _).trans (HEq.trans ?_ (cast_heq _ _).symm))
    rw [e₁, e]
    exact germ_heq E U u (hσ t₁ t) hU₁ hU
  have h := (key t').apply_eq_of_preconnectedSpace t t'
  exact (cast_heq _ _).symm.trans ((heq_of_eq h).trans (cast_heq _ _))

open scoped Classical in
/-- The singular complex of a discrete space, with coefficients along any map, has zero
differential in degree one: every `1`-simplex is constant, and so is every section over it. -/
theorem singularChainComplex_d_one_eq_zero_of_discreteTopology [DiscreteTopology Z] :
    (E.singularChainComplex φ).d 1 0 = 0 := by
  refine ModuleCat.hom_ext (DFinsupp.lhom_ext' fun p => LinearMap.ext fun s => ?_)
  change ((E.singularChainComplex φ).d 1 0).hom (DFinsupp.single p s) = 0
  rw [singularChainComplex_d_one_single]
  refine (sub_eq_zero (G := E.singularChains φ ⦋0⦌)).2 ?_
  have hσ : ∀ t t', p.1.1 t = p.1.1 t' := fun _ _ =>
    PreconnectedSpace.constant inferInstance p.1.1.continuous
  have hσ' : ∀ t t', p.1.2 t = p.1.2 t' := fun t t' =>
    (DFunLike.congr_fun p.2 t).symm.trans ((congrArg φ (hσ t t')).trans (DFunLike.congr_fun p.2 t'))
  have hq : p.restrict (toTop₀.map (δ 0)).hom = p.restrict (toTop₀.map (δ 1)).hom :=
    Subtype.ext (Prod.ext (ContinuousMap.ext fun _ => hσ _ _) (ContinuousMap.ext fun _ => hσ' _ _))
  have hs : ∀ {q q' : SingularSimplex φ ⦋0⦌} (_ : q = q') (a : E.pullbackSections q.1.2)
      (a' : E.pullbackSections q'.1.2), (∀ x, a.1 x ≍ a'.1 x) → a ≍ a' := by
    rintro q _ rfl a a' h
    exact heq_of_eq (Subtype.ext (funext fun x => eq_of_heq (h x)))
  exact single_eq_single_of_heq hq (hs hq _ _ fun x =>
    pullbackSections.heq_of_preconnectedSpace E p.1.2 hσ' s _ _)

open scoped Classical in
/-- For a discrete space `Z` over `Y` and a point `b` of a subspace `B` such that the stalk of
`E` at the image of `b` is not zero, the relative homology `H₀(B, ∅; E)` is not zero: the class
of the point `b` with a nonzero germ is not a boundary. -/
theorem not_isZero_relHomology_empty_zero_of_discreteTopology [DiscreteTopology Z] (B : Set Z)
    (b : B) (v : E.presheaf.stalk (φ b)) (hv : v ≠ 0) :
    ¬ IsZero (E.relHomology φ B ∅ (Set.empty_subset B) 0) := by
  have hπ : Function.Injective (E.relHomologyπ φ (Set.empty_subset B) 0).hom := by
    rw [← LinearMap.ker_eq_bot, ← range_homologyMap_subsetChainMap_eq_ker_relHomologyπ]
    have : IsEmpty (TopCat.of ↥(∅ : Set Z)) := ⟨fun x => x.2⟩
    have hz : IsZero ((E.subsetChainComplex φ (∅ : Set Z)).homology 0) :=
      (HomologicalComplex.homologyFunctor _ _ 0).map_isZero
        (E.isZero_singularChainComplex_of_isEmpty _)
    rw [hz.eq_of_src (HomologicalComplex.homologyMap _ 0) 0, ModuleCat.hom_zero]
    exact LinearMap.range_zero
  have : DiscreteTopology (TopCat.of ↥B) := (inferInstance : DiscreteTopology ↥B)
  have hd : (E.subsetChainComplex φ B).d 1 0 = 0 :=
    singularChainComplex_d_one_eq_zero_of_discreteTopology E _
  have hℓ : Function.Injective (homologyClassZero (E.subsetChainComplex φ B)).hom :=
    (ModuleCat.mono_iff_injective _).1 (mono_homologyClassZero _ hd)
  obtain ⟨U, m, u, hu⟩ := Presheaf.exists_germ_eq E.presheaf v
  let q : SingularSimplex (subsetInclusion B ≫ φ) ⦋0⦌ :=
    ⟨(ContinuousMap.const _ b, ContinuousMap.const _ (φ b)), rfl⟩
  let s : E.pullbackSections q.1.2 := ⟨_, pullbackSections.germ_mem E q.1.2 U (fun _ => m) u⟩
  have hz : (DFinsupp.single q s : E.singularChains _ ⦋0⦌) ≠ 0 := fun h => by
    have h1 := congrArg (fun c : E.singularChains _ ⦋0⦌ => (c q).1 default) h
    simp only at h1
    rw [DFinsupp.single_eq_same, DFinsupp.zero_apply] at h1
    exact hv (hu.symm.trans h1)
  intro hzero
  have := ModuleCat.subsingleton_of_isZero hzero
  exact hz (hℓ (hπ (Subsingleton.elim _ _)))

open scoped Classical in
/-- A concrete class fixes the sign of `H₀(B; E) → H₀(B, A; E)`: for a discrete `Z`, `A` empty
and coefficients in characteristic zero, the class of the point `b` with a nonzero germ goes to
the relative class of that point, and not to the relative class of its negative. -/
theorem relHomologyπ_point_eq_and_ne_neg [CharZero K] [DiscreteTopology Z] (B : Set Z) (b : B)
    (s : E.pullbackSections (ContinuousMap.const (toTop₀.obj ⦋0⦌) (φ b))) (hs : s ≠ 0) :
    let x : (E.subsetChainComplex φ B).X 0 :=
      DFinsupp.single (⟨(ContinuousMap.const _ b, ContinuousMap.const _ (φ b)), rfl⟩ :
        SingularSimplex (subsetInclusion B ≫ φ) ⦋0⦌) s
    let rel := (cokernel.π (E.subsetChainMap φ (Set.empty_subset B))).f 0
    (E.relHomologyπ φ (Set.empty_subset B) 0).hom
        ((homologyClassZero (E.subsetChainComplex φ B)).hom x) =
        (homologyClassZero (E.relChainComplex φ (Set.empty_subset B))).hom (rel.hom x) ∧
      (E.relHomologyπ φ (Set.empty_subset B) 0).hom
        ((homologyClassZero (E.subsetChainComplex φ B)).hom x) ≠
        (homologyClassZero (E.relChainComplex φ (Set.empty_subset B))).hom (rel.hom (-x)) := by
  intro x rel
  have hnat : ∀ y : (E.subsetChainComplex φ B).X 0,
      (E.relHomologyπ φ (Set.empty_subset B) 0).hom
        ((homologyClassZero (E.subsetChainComplex φ B)).hom y) =
        (homologyClassZero (E.relChainComplex φ (Set.empty_subset B))).hom (rel.hom y) :=
    fun y => congrArg (fun k => k.hom y)
      (homologyClassZero_naturality (cokernel.π (E.subsetChainMap φ (Set.empty_subset B))))
  refine ⟨hnat x, fun h => ?_⟩
  have hπ : Function.Injective (E.relHomologyπ φ (Set.empty_subset B) 0).hom := by
    rw [← LinearMap.ker_eq_bot, ← range_homologyMap_subsetChainMap_eq_ker_relHomologyπ]
    have : IsEmpty (TopCat.of ↥(∅ : Set Z)) := ⟨fun x => x.2⟩
    have hz : IsZero ((E.subsetChainComplex φ (∅ : Set Z)).homology 0) :=
      (HomologicalComplex.homologyFunctor _ _ 0).map_isZero
        (E.isZero_singularChainComplex_of_isEmpty _)
    rw [hz.eq_of_src (HomologicalComplex.homologyMap _ 0) 0, ModuleCat.hom_zero]
    exact LinearMap.range_zero
  have : DiscreteTopology (TopCat.of ↥B) := (inferInstance : DiscreteTopology ↥B)
  have hd : (E.subsetChainComplex φ B).d 1 0 = 0 :=
    singularChainComplex_d_one_eq_zero_of_discreteTopology E _
  have hℓ : Function.Injective (homologyClassZero (E.subsetChainComplex φ B)).hom :=
    (ModuleCat.mono_iff_injective _).1 (mono_homologyClassZero _ hd)
  have hx : x = -x := hℓ (hπ (h.trans (hnat (-x)).symm))
  have h2 : (2 : K) • x = 0 := by
    rw [two_smul]
    nth_rewrite 2 [hx]
    exact add_neg_cancel x
  exact hs (DFinsupp.single_eq_zero.1 ((smul_eq_zero.1 h2).resolve_left two_ne_zero))

end StalkAlongTheMap

section CellularStalk

open Topology FiniteRegularCWComplex

variable {K : Type u} [Field K] {Y : TopCat.{u}} (E : Y.Sheaf (ModuleCat.{u} K))

/-- Local coefficients are seen through the stalks along the map to `Y`: for a complex `X` over
`Y` such that the stalks of `E` at the points of the image of `X → Y` are zero, the cellular
chains of `X` with coefficients in `E` are zero in every degree, whatever the sheaf is elsewhere
on `Y`. -/
theorem isZero_cellularChainComplex_X_of_subsingleton_stalk (P : CellOver Y)
    (hP : ∀ x, Subsingleton (E.presheaf.stalk (P.hom x))) (n : ℕ) :
    IsZero ((E.cellularChainComplex P).X n) :=
  E.isZero_relHomology_of_subsingleton_stalk P.hom hP _ n

/-- The cellular `0`-chains of the point complex over a point `y` of `Y` are zero exactly when
the stalk of `E` at `y` is zero: the chains of a complex over `Y` are built from the stalks of
`E` at the points of its image, not from the sections of `E` over `Y` or from a stalk at another
point. For a sheaf with stalk zero at `y₁` and not zero at `y₀`, the point over `y₁` has no
cellular chains and the point over `y₀` has some. -/
theorem isZero_cellularChainComplex_pointComplex_X_zero_iff (p : toTop.obj pointComplex ⟶ Y) :
    IsZero ((E.cellularChainComplex (CostructuredArrow.mk p)).X 0) ↔
      Subsingleton (E.presheaf.stalk (p pointComplexPoint)) := by
  have hsub : Subsingleton (toTop.{u}.obj pointComplex) :=
    ⟨fun a b => ULift.ext _ _ (Subtype.ext (Subsingleton.elim (α := Fin 0 → ℝ) _ _))⟩
  refine ⟨fun hzero => not_nontrivial_iff_subsingleton.1 fun hnt => ?_, fun h =>
    E.isZero_cellularChainComplex_X_of_subsingleton_stalk (CostructuredArrow.mk p) (fun x => by
      obtain rfl : x = pointComplexPoint := hsub.elim _ _
      exact h) 0⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : E.presheaf.stalk (p pointComplexPoint))
  have hb : pointComplexPoint.{u} ∈ skeletonLTSet.{u} pointComplex 1 := by
    rw [skeletonLTSet_pointComplex le_rfl]; trivial
  have key : ∀ (A : Set (toTop.{u}.obj pointComplex)) (h : A ⊆ skeletonLTSet pointComplex 1),
      A = ∅ → ¬ IsZero (E.relHomology p (skeletonLTSet pointComplex 1) A h 0) := by
    rintro A h rfl
    exact not_isZero_relHomology_empty_zero_of_discreteTopology E p _
      ⟨pointComplexPoint, hb⟩ v hv
  exact key _ _ (skeletonLTSet_zero pointComplex) hzero

end CellularStalk

end TopCat.Sheaf

/-!
## Faces of a singular simplex

The restriction of a singular simplex along the face inclusions, on vertices: the `i`-th face
is the face opposite the `i`-th vertex, and the faces of the identity simplex of the interval
are its end and its start.
-/

namespace TopCat.Sheaf

section SingularFaces

variable {Y : TopCat.{u}} {Z : TopCat.{u}} {φ : Z ⟶ Y}

/-- The vertices of a face. The restriction of a singular `(n+1)`-simplex `p` along the `i`-th
face inclusion `Δⁿ → Δⁿ⁺¹` sends the `j`-th vertex of `Δⁿ` to the image under `p` of the vertex
`i.succAbove j` of `Δⁿ⁺¹`: its vertices are those of `p` other than the `i`-th, in their order,
so that the `i`-th face is the face opposite the `i`-th vertex. -/
theorem SingularSimplex.restrict_δ_vertex {n : ℕ} (p : SingularSimplex φ ⦋n + 1⦌)
    (i : Fin (n + 2)) (j : Fin (n + 1)) :
    (p.restrict (toTop₀.map (δ i)).hom).1.1 (stdSimplex.vertex j) =
      p.1.1 (stdSimplex.vertex (i.succAbove j)) := by
  change p.1.1 (stdSimplex.map _ (stdSimplex.vertex j)) = _
  rw [stdSimplex.map_vertex]
  rfl

/-- The two faces of the identity simplex of the interval `Δ¹`, computed: the `0`-th face is the
`0`-simplex at the vertex `1`, the end of the interval, and the `1`-st face is the `0`-simplex at
the vertex `0`, its start. -/
theorem SingularSimplex.restrict_δ_id_one (x : toTop₀.obj ⦋0⦌) :
    (SingularSimplex.restrict (φ := 𝟙 (toTop₀.obj ⦋1⦌)) (n := ⦋1⦌)
        ⟨(ContinuousMap.id _, ContinuousMap.id _), rfl⟩ (toTop₀.map (δ 0)).hom).1.1 x =
      stdSimplex.vertex (1 : Fin 2) ∧
    (SingularSimplex.restrict (φ := 𝟙 (toTop₀.obj ⦋1⦌)) (n := ⦋1⦌)
        ⟨(ContinuousMap.id _, ContinuousMap.id _), rfl⟩ (toTop₀.map (δ 1)).hom).1.1 x =
      stdSimplex.vertex (0 : Fin 2) := by
  rw [Subsingleton.elim x (stdSimplex.vertex 0)]
  constructor
  · change stdSimplex.map _ (stdSimplex.vertex 0) = _
    rw [stdSimplex.map_vertex]
    rfl
  · change stdSimplex.map _ (stdSimplex.vertex 0) = _
    rw [stdSimplex.map_vertex]
    rfl

end SingularFaces

end TopCat.Sheaf

/-!
## Discrete spaces

On a discrete space every singular simplex is constant, so the boundary from degree one
vanishes and `H₀(Y; E)` is the direct sum of the stalks of `E` over the points of `Y`: the groups
of the source are read off the sheaf at every point, not at a base point. Every sheaf on a
discrete space is locally constant, with stalks that may differ from point to point.
-/

namespace TopCat.Sheaf

section DiscreteBase

variable {K : Type u} [Field K] {Y : TopCat.{u}} (E : Y.Sheaf (ModuleCat.{u} K))

/-- In a chain complex of modules with zero differential from degree one, the map
`x ↦ [x]` from `C₀` to `H₀` is an isomorphism. -/
theorem isIso_homologyClassZero (C : ChainComplex (ModuleCat.{u} K) ℕ) (h : C.d 1 0 = 0) :
    IsIso (homologyClassZero C) := by
  have : IsIso (C.homologyπ 0) := C.isIso_homologyπ 1 0 (ChainComplex.prev ℕ 0) h
  have : IsIso (C.liftCycles (𝟙 _) 0 ChainComplex.next_nat_zero
      (by rw [C.shape 0 0 (by simp), comp_zero])) := by
    have hi : IsIso (C.iCycles 0) := C.isIso_iCycles 0 0 ChainComplex.next_nat_zero
      (C.shape 0 0 (by simp))
    have e : C.liftCycles (𝟙 _) 0 ChainComplex.next_nat_zero
        (by rw [C.shape 0 0 (by simp), comp_zero]) ≫ C.iCycles 0 = 𝟙 _ :=
      C.liftCycles_i _ _ _ _
    have : IsIso (C.liftCycles (𝟙 _) 0 ChainComplex.next_nat_zero
        (by rw [C.shape 0 0 (by simp), comp_zero]) ≫ C.iCycles 0) := by rw [e]; infer_instance
    exact IsIso.of_isIso_comp_right _ (C.iCycles 0)
  unfold homologyClassZero
  infer_instance

/-- Value off a point: on a discrete space `Y` the boundary from degree one vanishes, so
`H₀(Y; E)` is the module `C₀(Y; E)` of chains of degree zero. -/
theorem nonempty_singularHomology_zero_iso_of_discreteTopology [DiscreteTopology Y] :
    Nonempty ((E.singularChainComplex (𝟙 Y)).X 0 ≅ E.singularHomology 0) :=
  ⟨@asIso _ _ _ _ (homologyClassZero (E.singularChainComplex (𝟙 Y)))
    (isIso_homologyClassZero _ (singularChainComplex_d_one_eq_zero_of_discreteTopology E (𝟙 Y)))⟩

open scoped Classical in
/-- On a discrete space `Y` the group `H₀(Y; E)` vanishes exactly when all the stalks of `E` do:
it sees the coefficients at every point of `Y`. -/
theorem isZero_singularHomology_zero_iff_of_discreteTopology [DiscreteTopology Y] :
    IsZero (E.singularHomology 0) ↔ ∀ y : Y, Subsingleton (E.presheaf.stalk y) := by
  refine ⟨fun h y => ⟨fun v w => ?_⟩, fun h => (HomologicalComplex.homologyFunctor _ _ 0).map_isZero
    (E.isZero_singularChainComplex_of_subsingleton_stalk (𝟙 Y) h)⟩
  obtain ⟨e⟩ := nonempty_singularHomology_zero_iso_of_discreteTopology E
  have hsub : Subsingleton (E.singularChains (𝟙 Y) ⦋0⦌) :=
    ModuleCat.subsingleton_of_isZero (h.of_iso e)
  obtain ⟨U, m, u, hu⟩ := Presheaf.exists_germ_eq E.presheaf (v - w)
  let q : SingularSimplex (𝟙 Y) ⦋0⦌ := ⟨(ContinuousMap.const _ y, ContinuousMap.const _ y), rfl⟩
  let s : E.pullbackSections q.1.2 := ⟨_, pullbackSections.germ_mem E q.1.2 U (fun _ => m) u⟩
  have h1 := congrArg (fun c : E.singularChains (𝟙 Y) ⦋0⦌ => (c q).1 default)
    (hsub.elim (DFinsupp.single q s) 0)
  beta_reduce at h1
  rw [DFinsupp.single_eq_same, DFinsupp.zero_apply] at h1
  exact sub_eq_zero.1 (hu.symm.trans h1)

open scoped Classical in
/-- Value: the chains of degree zero are the direct sum of the stalks over the points of `Y`. A
`0`-simplex is a point of `Y` and a section over it is an element of the stalk there; the
generator carried by the simplex `p` with the section `s` goes to the value of `s`, in the
summand of the point of `p`. -/
theorem exists_singularChains_zero_linearEquiv :
    ∃ e : E.singularChains (𝟙 Y) ⦋0⦌ ≃ₗ[K] Π₀ y : Y, E.presheaf.stalk y,
      ∀ (p : SingularSimplex (𝟙 Y) ⦋0⦌) (s : E.pullbackSections p.1.2),
        e (DFinsupp.single p s) = DFinsupp.single (p.1.2 default) (s.1 default) := by
  let ev : ∀ p : SingularSimplex (𝟙 Y) ⦋0⦌,
      E.pullbackSections p.1.2 →ₗ[K] E.presheaf.stalk (p.1.2 default) :=
    fun p => (LinearMap.proj default).comp (Submodule.subtype _)
  let F : E.singularChains (𝟙 Y) ⦋0⦌ →ₗ[K] Π₀ y : Y, E.presheaf.stalk y :=
    DFinsupp.lsum ℕ fun p => (DFinsupp.lsingle (p.1.2 default)).comp (ev p)
  let pt : Y → SingularSimplex (𝟙 Y) ⦋0⦌ := fun y =>
    ⟨(ContinuousMap.const _ y, ContinuousMap.const _ y), rfl⟩
  have mem : ∀ (y : Y) (v : E.presheaf.stalk y),
      (fun _ => v : ∀ t, E.presheaf.stalk ((pt y).1.2 t)) ∈ E.pullbackSections (pt y).1.2 := by
    intro y v
    obtain ⟨U, m, u, rfl⟩ := Presheaf.exists_germ_eq E.presheaf v
    exact pullbackSections.germ_mem E (pt y).1.2 U (fun _ => m) u
  let gm : ∀ y : Y, E.presheaf.stalk y →ₗ[K] E.pullbackSections (pt y).1.2 := fun y =>
    { toFun := fun v => ⟨fun _ => v, mem y v⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let G : (Π₀ y : Y, E.presheaf.stalk y) →ₗ[K] E.singularChains (𝟙 Y) ⦋0⦌ :=
    DFinsupp.lsum ℕ fun y => (DFinsupp.lsingle (pt y)).comp (gm y)
  have hF : ∀ (p : SingularSimplex (𝟙 Y) ⦋0⦌) (s : E.pullbackSections p.1.2),
      F (DFinsupp.single p s) = DFinsupp.single (p.1.2 default) (s.1 default) :=
    fun p s => DFinsupp.lsum_single _ _ _ _
  have hG : ∀ (y : Y) (v : E.presheaf.stalk y),
      G (DFinsupp.single y v) = DFinsupp.single (pt y) (gm y v) :=
    fun y v => DFinsupp.lsum_single _ _ _ _
  refine ⟨LinearEquiv.ofLinearMap F G ?_ ?_, hF⟩
  · refine DFinsupp.lhom_ext' fun y => LinearMap.ext fun v => ?_
    change F (G (DFinsupp.single y v)) = DFinsupp.single y v
    rw [hG, hF]
    rfl
  · refine DFinsupp.lhom_ext' fun p => LinearMap.ext fun s => ?_
    change G (F (DFinsupp.single p s)) = DFinsupp.single p s
    rw [hF, hG]
    have hp : pt (p.1.2 default) = p :=
      Subtype.ext (Prod.ext
        (ContinuousMap.ext fun t => by
          rw [Unique.eq_default t]; exact (DFunLike.congr_fun p.2 default).symm)
        (ContinuousMap.ext fun t => by rw [Unique.eq_default t]; rfl))
    have hs : ∀ {q q' : SingularSimplex (𝟙 Y) ⦋0⦌} (_ : q = q') (a : E.pullbackSections q.1.2)
        (a' : E.pullbackSections q'.1.2), (∀ x, a.1 x ≍ a'.1 x) → a ≍ a' := by
      rintro q _ rfl a a' h
      exact heq_of_eq (Subtype.ext (funext fun x => eq_of_heq (h x)))
    exact single_eq_single_of_heq hp (hs hp _ _ fun x => by rw [Unique.eq_default x]; rfl)

/-- Value off a point: for a discrete space `Y` the group `H₀(Y; E)` is the direct sum of the
stalks of `E` over the points of `Y`. -/
theorem nonempty_singularHomology_zero_linearEquiv_of_discreteTopology [DiscreteTopology Y] :
    Nonempty (E.singularHomology 0 ≃ₗ[K] Π₀ y : Y, E.presheaf.stalk y) := by
  obtain ⟨e⟩ := nonempty_singularHomology_zero_iso_of_discreteTopology E
  obtain ⟨e', -⟩ := exists_singularChains_zero_linearEquiv E
  exact ⟨e.symm.toLinearEquiv.trans e'⟩

/-- Value off a point: for a finite discrete space `Y` and a sheaf `E` with stalks of dimension
one, the dimension of `H₀(Y; E)` is the number of points of `Y`: `H₀` of two points is `K²`. -/
theorem finrank_singularHomology_zero_of_discreteTopology [DiscreteTopology Y] [Fintype Y]
    (h : ∀ y : Y, Module.finrank K (E.presheaf.stalk y) = 1) :
    Module.finrank K (E.singularHomology 0) = Fintype.card Y := by
  classical
  obtain ⟨e⟩ := nonempty_singularHomology_zero_linearEquiv_of_discreteTopology E
  have : ∀ y : Y, Module.Finite K (E.presheaf.stalk y) := fun y =>
    Module.finite_of_finrank_pos (by rw [h y]; exact one_pos)
  rw [e.finrank_eq, (DFinsupp.linearEquivFunOnFintype (R := K)
    (M := fun y : Y => E.presheaf.stalk y)).finrank_eq, Module.finrank_pi_fintype]
  simp [h]

/-- The relative group `H₀(Y, ∅; E)` of a discrete space `Y` is not zero as soon as one stalk of
`E` is not: the relative homology of the source is read off the sheaf at every point of `Y`, not
at a base point. -/
theorem not_isZero_relativeSingularHomology_empty_zero_of_discreteTopology [DiscreteTopology Y]
    (y : Y) (v : E.presheaf.stalk y) (hv : v ≠ 0) : ¬ IsZero (E.relativeSingularHomology ∅ 0) :=
  not_isZero_relHomology_empty_zero_of_discreteTopology E (𝟙 Y) Set.univ ⟨y, Set.mem_univ y⟩ v hv

/-- If all the stalks of `E` are zero, so is the relative homology of every pair `(Y, Y')`. -/
theorem isZero_relativeSingularHomology_of_subsingleton_stalk
    (h : ∀ y : Y, Subsingleton (E.presheaf.stalk y)) (Y' : Set Y) (n : ℕ) :
    IsZero (E.relativeSingularHomology Y' n) :=
  isZero_relHomology_of_subsingleton_stalk E (𝟙 Y) h _ n

end DiscreteBase

end TopCat.Sheaf

/-!
## Composition of the maps of relative homology
-/

namespace TopCat.Sheaf

section RelativeMapsComp

variable {K : Type u} [Field K] {Y Y' Y'' : TopCat.{u}} (E : Y.Sheaf (ModuleCat.{u} K))
  (E' : Y'.Sheaf (ModuleCat.{u} K)) (E'' : Y''.Sheaf (ModuleCat.{u} K)) {f : Y ⟶ Y'}
  {f' : Y' ⟶ Y''} {Z Z' Z'' : TopCat.{u}} (φ : Z ⟶ Y) (φ' : Z' ⟶ Y') (φ'' : Z'' ⟶ Y'')
  (G : Z ⟶ Z') (G' : Z' ⟶ Z'') (g : E.HomOver E' f) (g' : E'.HomOver E'' f')
  (w : G ≫ φ' = φ ≫ f) (w' : G' ≫ φ'' = φ' ≫ f') (w'' : (G ≫ G') ≫ φ'' = φ ≫ f ≫ f')

open scoped Classical in
/-- The maps of chains of subspaces compose. -/
theorem subsetMap_comp {A : Set Z} {A' : Set Z'} {A'' : Set Z''} (hA : Set.MapsTo G A A')
    (hA' : Set.MapsTo G' A' A'') (hA'' : Set.MapsTo (G ≫ G') A A'') :
    E.subsetMap φ E' φ' G g w A A' hA ≫ E'.subsetMap φ' E'' φ'' G' g' w' A' A'' hA' =
      E.subsetMap φ E'' φ'' (G ≫ G') (g.comp g') w'' A A'' hA'' :=
  mapChainMap_comp E _ E' _ E'' _ _ _ g g' (g.comp g') _ _ _ fun _ _ => rfl

/-- The maps of relative chains compose. -/
theorem relChainMap_comp {A B : Set Z} {A' B' : Set Z'} {A'' B'' : Set Z''} (h : A ⊆ B)
    (h' : A' ⊆ B') (h'' : A'' ⊆ B'') (hA : Set.MapsTo G A A') (hB : Set.MapsTo G B B')
    (hA' : Set.MapsTo G' A' A'') (hB' : Set.MapsTo G' B' B'')
    (hA'' : Set.MapsTo (G ≫ G') A A'') (hB'' : Set.MapsTo (G ≫ G') B B'') :
    E.relChainMap φ E' φ' G g w h h' hA hB ≫ E'.relChainMap φ' E'' φ'' G' g' w' h' h'' hA' hB' =
      E.relChainMap φ E'' φ'' (G ≫ G') (g.comp g') w'' h h'' hA'' hB'' := by
  have e₁ : cokernel.π (E.subsetChainMap φ h) ≫ E.relChainMap φ E' φ' G g w h h' hA hB =
      E.subsetMap φ E' φ' G g w B B' hB ≫ cokernel.π (E'.subsetChainMap φ' h') :=
    cokernel.π_desc _ _ _
  have e₂ : cokernel.π (E'.subsetChainMap φ' h') ≫
      E'.relChainMap φ' E'' φ'' G' g' w' h' h'' hA' hB' =
      E'.subsetMap φ' E'' φ'' G' g' w' B' B'' hB' ≫ cokernel.π (E''.subsetChainMap φ'' h'') :=
    cokernel.π_desc _ _ _
  have e₃ : cokernel.π (E.subsetChainMap φ h) ≫
      E.relChainMap φ E'' φ'' (G ≫ G') (g.comp g') w'' h h'' hA'' hB'' =
      E.subsetMap φ E'' φ'' (G ≫ G') (g.comp g') w'' B B'' hB'' ≫
        cokernel.π (E''.subsetChainMap φ'' h'') :=
    cokernel.π_desc _ _ _
  refine coequalizer.hom_ext ?_
  change cokernel.π (E.subsetChainMap φ h) ≫ _ = cokernel.π (E.subsetChainMap φ h) ≫ _
  exact (Category.assoc _ _ _).symm.trans ((congrArg
    (· ≫ E'.relChainMap φ' E'' φ'' G' g' w' h' h'' hA' hB') e₁).trans
    ((Category.assoc _ _ _).trans ((congrArg (E.subsetMap φ E' φ' G g w B B' hB ≫ ·) e₂).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ cokernel.π (E''.subsetChainMap φ'' h''))
        (subsetMap_comp E E' E'' φ φ' φ'' G G' g g' w w' w'' hB hB' hB'')).trans e₃.symm)))))

/-- The maps of relative homology compose: the map induced by a composite of maps of pairs, with
the composite of the morphisms of sheaves, is the composite of the induced maps. -/
theorem relHomologyMap_comp {A B : Set Z} {A' B' : Set Z'} {A'' B'' : Set Z''} (h : A ⊆ B)
    (h' : A' ⊆ B') (h'' : A'' ⊆ B'') (hA : Set.MapsTo G A A') (hB : Set.MapsTo G B B')
    (hA' : Set.MapsTo G' A' A'') (hB' : Set.MapsTo G' B' B'')
    (hA'' : Set.MapsTo (G ≫ G') A A'') (hB'' : Set.MapsTo (G ≫ G') B B'') (n : ℕ) :
    E.relHomologyMap φ E' φ' G g w h h' hA hB n ≫
        E'.relHomologyMap φ' E'' φ'' G' g' w' h' h'' hA' hB' n =
      E.relHomologyMap φ E'' φ'' (G ≫ G') (g.comp g') w'' h h'' hA'' hB'' n :=
  (HomologicalComplex.homologyMap_comp _ _ n).symm.trans
    (congrArg (fun k => HomologicalComplex.homologyMap k n)
      (relChainMap_comp E E' E'' φ φ' φ'' G G' g g' w w' w'' h h' h'' hA hB hA' hB' hA'' hB''))

end RelativeMapsComp

end TopCat.Sheaf

/-!
## The boundary of a path

The orientation of the boundary in the lowest degree, stated with the two ends of the interval
and no face maps.
-/

namespace TopCat.Sheaf

section SingularEnds

variable {K : Type u} [Field K] {Y : TopCat.{u}} (E : Y.Sheaf (ModuleCat.{u} K))
  {Z : TopCat.{u}} (φ : Z ⟶ Y)

/-- The `0`-th face inclusion of the interval `Δ¹` is the constant map at the vertex `1`, its
end, and the `1`-st is the constant map at the vertex `0`, its start. -/
theorem toTop₀_map_δ_eq_const :
    (toTop₀.map (δ (0 : Fin 2))).hom =
        ContinuousMap.const (toTop₀.obj ⦋0⦌) (stdSimplex.vertex (1 : Fin 2) : toTop₀.obj ⦋1⦌) ∧
      (toTop₀.map (δ (1 : Fin 2))).hom =
        ContinuousMap.const (toTop₀.obj ⦋0⦌) (stdSimplex.vertex (0 : Fin 2) : toTop₀.obj ⦋1⦌) := by
  constructor <;> refine ContinuousMap.ext fun x => ?_ <;>
    rw [Subsingleton.elim x (stdSimplex.vertex 0)] <;>
    change stdSimplex.map _ (stdSimplex.vertex 0) = _ <;>
    rw [stdSimplex.map_vertex] <;> rfl

open scoped Classical in
/-- The boundary of a path is its end minus its start: the boundary of the generator carried by
a singular `1`-simplex `p` with a section `s` along it is the point `p(1)` with the value of `s`
there, minus the point `p(0)` with the value of `s` there. Here `1` and `0` are the vertices of
the interval `Δ¹`, and a point is the simplex and the section restricted along the constant map
of `Δ⁰` at the vertex. -/
theorem singularChainComplex_d_one_single_eq_end_sub_start (p : SingularSimplex φ ⦋1⦌)
    (s : E.pullbackSections p.1.2) :
    ((E.singularChainComplex φ).d 1 0).hom (DFinsupp.single p s) =
      DFinsupp.single
          (p.restrict (ContinuousMap.const (toTop₀.obj ⦋0⦌)
            (stdSimplex.vertex (1 : Fin 2) : toTop₀.obj ⦋1⦌)))
          (pullbackSections.restrict E p.1.2 (ContinuousMap.const (toTop₀.obj ⦋0⦌)
            (stdSimplex.vertex (1 : Fin 2) : toTop₀.obj ⦋1⦌)) s) -
        DFinsupp.single
          (p.restrict (ContinuousMap.const (toTop₀.obj ⦋0⦌)
            (stdSimplex.vertex (0 : Fin 2) : toTop₀.obj ⦋1⦌)))
          (pullbackSections.restrict E p.1.2 (ContinuousMap.const (toTop₀.obj ⦋0⦌)
            (stdSimplex.vertex (0 : Fin 2) : toTop₀.obj ⦋1⦌)) s) := by
  have key : ∀ g₀ g₁ : C(toTop₀.obj ⦋0⦌, toTop₀.obj ⦋1⦌), (toTop₀.map (δ (0 : Fin 2))).hom = g₀ →
      (toTop₀.map (δ (1 : Fin 2))).hom = g₁ →
      ((E.singularChainComplex φ).d 1 0).hom (DFinsupp.single p s) =
        DFinsupp.single (p.restrict g₀) (pullbackSections.restrict E p.1.2 g₀ s) -
          DFinsupp.single (p.restrict g₁) (pullbackSections.restrict E p.1.2 g₁ s) := by
    rintro _ _ rfl rfl
    exact singularChainComplex_d_one_single E φ p s
  exact key _ _ toTop₀_map_δ_eq_const.1 toTop₀_map_δ_eq_const.2

end SingularEnds

end TopCat.Sheaf

/-!
## The whole space as a subspace

The long exact sequence of the pair `(Y, Y')` is stated with the homology of the subspace `univ`
of `Y`; it is the singular homology of `Y`.
-/

namespace TopCat.Sheaf

section WholeSpace

variable {K : Type u} [Field K] {Y : TopCat.{u}} (E : Y.Sheaf (ModuleCat.{u} K))

/-- The chains of the subspace `univ` of `Y` are the chains of `Y`: the inclusion of `univ` and
the map `y ↦ y` from `Y` to `univ` induce inverse isomorphisms of complexes. -/
theorem nonempty_subsetChainComplex_univ_iso :
    Nonempty (E.subsetChainComplex (𝟙 Y) Set.univ ≅ E.singularChainComplex (𝟙 Y)) := by
  let i : TopCat.of (Set.univ : Set Y) ⟶ Y := subsetInclusion Set.univ
  let j : Y ⟶ TopCat.of (Set.univ : Set Y) :=
    TopCat.ofHom ⟨fun y => ⟨y, Set.mem_univ y⟩, by fun_prop⟩
  have hi : i ≫ 𝟙 Y = subsetInclusion Set.univ ≫ 𝟙 Y := rfl
  have hj : j ≫ (subsetInclusion Set.univ ≫ 𝟙 Y) = 𝟙 Y := rfl
  exact ⟨{
    hom := E.singularPushMap (subsetInclusion Set.univ ≫ 𝟙 Y) i hi
    inv := E.singularPushMap (𝟙 Y) j hj
    hom_inv_id := (singularPushMap_comp E _ i j hi hj rfl).trans (singularPushMap_id E _)
    inv_hom_id := (singularPushMap_comp E _ j i hj hi rfl).trans (singularPushMap_id E _) }⟩

/-- The middle group of the long exact sequence of the pair `(Y, Y')`, the homology of the
subspace `univ`, is the singular homology `H_n(Y; E)`. -/
theorem nonempty_singularHomology_iso_homology_univ (n : ℕ) :
    Nonempty (E.singularHomology n ≅ (E.subsetChainComplex (𝟙 Y) Set.univ).homology n) := by
  obtain ⟨e⟩ := nonempty_subsetChainComplex_univ_iso E
  exact ⟨((HomologicalComplex.homologyFunctor _ _ n).mapIso e).symm⟩

end WholeSpace

end TopCat.Sheaf

/-!
## The interval relative to its end points

A relative group in positive degree, off a point: `H₁(Δ¹, ∂Δ¹; E)` is not zero for a sheaf `E` on
the interval with a section whose germ at an end is not zero, for instance a constant sheaf. The
homology of the interval modulo the homology of its end points would vanish in degree one.
-/

namespace TopCat.Sheaf

section RelativeCycle

variable {K : Type u} [Field K] {Y : TopCat.{u}} (E : Y.Sheaf (ModuleCat.{u} K))
  {Z : TopCat.{u}} (φ : Z ⟶ Y)

open scoped Classical in
/-- A relative cycle with a nonzero boundary gives a nonzero class. Let `A ⊆ B` be subspaces of
`Z` with `A` discrete. If the boundary of a `1`-chain `x` of `B` is the image of a nonzero
`0`-chain `z` of `A`, then `H₁(B, A; E)` is not zero: otherwise the connecting map would vanish
and `H₀(A; E) → H₀(B; E)` would be injective, while it sends the nonzero class of `z` to the
class of a boundary. -/
theorem not_isZero_relHomology_one_of_boundary {A B : Set Z} (h : A ⊆ B) [DiscreteTopology ↥A]
    (x : E.singularChains (subsetInclusion B ≫ φ) ⦋1⦌)
    (z : E.singularChains (subsetInclusion A ≫ φ) ⦋0⦌) (hz : z ≠ 0)
    (hbd : ((E.subsetChainMap φ h).f 0).hom z = ((E.subsetChainComplex φ B).d 1 0).hom x) :
    ¬ IsZero (E.relHomology φ B A h 1) := by
  intro hzero
  have hδ : E.relHomologyδ φ h 0 = 0 := hzero.eq_of_src _ _
  have hi : Function.Injective
      (HomologicalComplex.homologyMap (E.subsetChainMap φ h) 0).hom := by
    rw [← LinearMap.ker_eq_bot]
    have hex := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).1
      ((E.pairShortComplex_shortExact φ h).homology_exact₁ 1 0 rfl)
    refine hex.symm.trans ?_
    change LinearMap.range (E.relHomologyδ φ h 0).hom = ⊥
    rw [hδ, ModuleCat.hom_zero]
    exact LinearMap.range_zero
  have : DiscreteTopology (TopCat.of ↥A) := (inferInstance : DiscreteTopology ↥A)
  have hdA : (E.subsetChainComplex φ A).d 1 0 = 0 :=
    singularChainComplex_d_one_eq_zero_of_discreteTopology E _
  have hℓ : Function.Injective (homologyClassZero (E.subsetChainComplex φ A)).hom :=
    (ModuleCat.mono_iff_injective _).1 (mono_homologyClassZero _ hdA)
  apply hz
  apply hℓ
  apply hi
  have e1 := congrArg (fun k => k.hom z) (homologyClassZero_naturality (E.subsetChainMap φ h))
  have e2 := congrArg (fun k => k.hom x) (d_comp_homologyClassZero (E.subsetChainComplex φ B))
  have e1' : (HomologicalComplex.homologyMap (E.subsetChainMap φ h) 0).hom
      ((homologyClassZero (E.subsetChainComplex φ A)).hom z) =
    (homologyClassZero (E.subsetChainComplex φ B)).hom (((E.subsetChainMap φ h).f 0).hom z) := e1
  have e2' : (homologyClassZero (E.subsetChainComplex φ B)).hom
      (((E.subsetChainComplex φ B).d 1 0).hom x) = 0 := e2
  have : (HomologicalComplex.homologyMap (E.subsetChainMap φ h) 0).hom
      ((homologyClassZero (E.subsetChainComplex φ A)).hom z) = 0 := by
    rw [e1', hbd, e2']
  exact this.trans (by erw [LinearMap.map_zero, LinearMap.map_zero])

end RelativeCycle

section IntervalPair

variable {K : Type u} [Field K]

open scoped Classical in
/-- Value off a point: the relative group `H₁(Δ¹, ∂Δ¹; E)` of the interval and its two end points
is not zero, for every sheaf `E` on the interval with a section over the whole interval whose
germ at the end point `1` is not zero (a constant sheaf with a nonzero stalk, say). The interval
with that section is a relative cycle, and its boundary, the end `1` minus the end `0`, is not
zero in `H₀` of the two end points. -/
theorem not_isZero_relativeSingularHomology_interval_ends
    (E : (toTop.{u}.obj ⦋1⦌).Sheaf (ModuleCat.{u} K)) (s : E.presheaf.obj (op ⊤))
    (hs : (E.presheaf.germ ⊤ (ULift.up (stdSimplex.vertex (1 : Fin 2)) : toTop.{u}.obj ⦋1⦌)
      _root_.trivial).hom s ≠ 0) :
    ¬ IsZero (E.relativeSingularHomology
      (Set.range fun i : Fin 2 => (ULift.up (stdSimplex.vertex i) : toTop.{u}.obj ⦋1⦌)) 1) := by
  let Y : TopCat.{u} := toTop.{u}.obj ⦋1⦌
  let A : Set Y := Set.range fun i : Fin 2 => (ULift.up (stdSimplex.vertex i) : Y)
  have : T2Space Y := inferInstanceAs (T2Space (ULift.{u} (stdSimplex ℝ (Fin 2))))
  have : Finite ↥A := Set.Finite.to_subtype (Set.finite_range _)
  have : DiscreteTopology ↥A := inferInstance
  let σ₁ : C(toTop₀.obj ⦋1⦌, TopCat.of ↥(Set.univ : Set Y)) :=
    ⟨fun t => ⟨ULift.up t, Set.mem_univ _⟩, by fun_prop⟩
  let p₁ : SingularSimplex (subsetInclusion (Set.univ : Set Y) ≫ 𝟙 Y) ⦋1⦌ :=
    ⟨(σ₁, ⟨ULift.up, continuous_uliftUp⟩), rfl⟩
  let s₁ : E.pullbackSections p₁.1.2 :=
    ⟨_, pullbackSections.germ_mem E p₁.1.2 ⊤ (fun _ => _root_.trivial) s⟩
  let g : Fin 2 → C(toTop₀.obj ⦋0⦌, toTop₀.obj ⦋1⦌) := fun i => (toTop₀.map (δ i)).hom
  have hmem : ∀ i t, (σ₁ (g i t)).1 ∈ A := fun i t => by
    rw [Subsingleton.elim t (stdSimplex.vertex 0)]
    refine ⟨(ConcreteCategory.hom (δ i)) 0, congrArg ULift.up ?_⟩
    change _ = stdSimplex.map _ (stdSimplex.vertex 0)
    rw [stdSimplex.map_vertex]
  let τ : Fin 2 → C(toTop₀.obj ⦋0⦌, TopCat.of ↥A) :=
    fun i => ⟨fun t => ⟨(σ₁ (g i t)).1, hmem i t⟩, by fun_prop⟩
  let q : Fin 2 → SingularSimplex (subsetInclusion A ≫ 𝟙 Y) ⦋0⦌ :=
    fun i => ⟨(τ i, p₁.1.2.comp (g i)), rfl⟩
  let a : ∀ i, E.pullbackSections (q i).1.2 := fun i => pullbackSections.restrict E p₁.1.2 (g i) s₁
  let z : E.singularChains (subsetInclusion A ≫ 𝟙 Y) ⦋0⦌ :=
    DFinsupp.single (q 0) (a 0) - DFinsupp.single (q 1) (a 1)
  have hq : q 0 ≠ q 1 := fun h => toTop₀_map_δ_ne default
    (congrArg (fun r : SingularSimplex (subsetInclusion A ≫ 𝟙 Y) ⦋0⦌ => (r.1.1 default).1.down) h)
  have hz : z ≠ 0 := fun h => by
    have h1 := congrArg (fun c : E.singularChains _ ⦋0⦌ => (c (q 0)).1 default) h
    simp only at h1
    rw [DFinsupp.sub_apply, DFinsupp.single_eq_same, DFinsupp.single_eq_of_ne hq,
      sub_zero, DFinsupp.zero_apply] at h1
    have key : ∀ (y y' : Y) (_ : y = y'), (E.presheaf.germ ⊤ y _root_.trivial).hom s = 0 →
        (E.presheaf.germ ⊤ y' _root_.trivial).hom s = 0 := by
      rintro y _ rfl h
      exact h
    exact hs (key _ _ (congrArg ULift.up (DFunLike.congr_fun toTop₀_map_δ_eq_const.1 default)) h1)
  have hbd : ((E.subsetChainMap (𝟙 Y) (Set.subset_univ A)).f 0).hom z =
      ((E.subsetChainComplex (𝟙 Y) Set.univ).d 1 0).hom (DFinsupp.single p₁ s₁) := by
    refine (map_sub _ _ _).trans ?_
    refine Eq.trans ?_ (singularChainComplex_d_one_single E _ p₁ s₁).symm
    exact congrArg₂ (fun x y : E.singularChains (subsetInclusion _ ≫ 𝟙 Y) ⦋0⦌ => x - y)
      (DFinsupp.lsum_single ℕ _ _ _) (DFinsupp.lsum_single ℕ _ _ _)
  exact not_isZero_relHomology_one_of_boundary E (𝟙 Y) (Set.subset_univ A) _ z hz hbd

attribute [local instance] IsFiltered.isConnected in
/-- The constant sheaf with a nonzero value `V` has a section over the whole space whose
germ at a given point is not zero: the image of a nonzero element of `V`. -/
theorem exists_section_germ_ne_zero_constantSheaf (Y : TopCat.{u}) (V : ModuleCat.{u} K)
    [Nontrivial V] (y : Y) :
    ∃ s : (TopCat.Sheaf.presheaf ((constantSheaf (Opens.grothendieckTopology Y)
        (ModuleCat.{u} K)).obj V)).obj (op ⊤),
      ((TopCat.Sheaf.presheaf ((constantSheaf (Opens.grothendieckTopology Y)
        (ModuleCat.{u} K)).obj V)).germ ⊤ y (Opens.mem_top y)).hom s ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let P : Y.Presheaf (ModuleCat.{u} K) := (Functor.const _).obj V
  have hiso := Presheaf.stalkFunctor_map_unit_toSheafify_isIso y (ModuleCat.{u} K) P
  let f := (Presheaf.stalkFunctor (ModuleCat.{u} K) y).map
    (toSheafify (Opens.grothendieckTopology Y) P)
  refine ⟨((toSheafify (Opens.grothendieckTopology Y) P).app (op ⊤)).hom v, fun h => hv ?_⟩
  have e1 : (P.germ ⊤ y (Opens.mem_top y) ≫ f).hom v = 0 := by
    rw [Presheaf.stalkFunctor_map_germ]
    exact h
  have hinj : Function.Injective f.hom := (ModuleCat.mono_iff_injective f).1 inferInstance
  have e2 : (P.germ ⊤ y (Opens.mem_top y)).hom v = 0 := hinj (e1.trans (map_zero _).symm)
  let c : P.stalk y ≅ V := colimit.isoColimitCocone ⟨constCocone _ V, isColimitConstCocone _ V⟩
  have e3 : P.germ ⊤ y (Opens.mem_top y) ≫ c.hom = 𝟙 V := colimit.isoColimitCocone_ι_hom _ _
  have e4 := congrArg (fun k => k.hom v) e3
  exact e4.symm.trans ((congrArg c.hom.hom e2).trans (map_zero _))

/-- Example: for the constant sheaf with a nonzero value `V` on the interval, the relative group
`H₁(Δ¹, ∂Δ¹; V)` of the interval and its two end points is not zero. -/
theorem not_isZero_relativeSingularHomology_interval_ends_constantSheaf (V : ModuleCat.{u} K)
    [Nontrivial V] :
    ¬ IsZero (TopCat.Sheaf.relativeSingularHomology
      ((constantSheaf (Opens.grothendieckTopology (toTop.{u}.obj ⦋1⦌)) (ModuleCat.{u} K)).obj V)
      (Set.range fun i : Fin 2 => (ULift.up (stdSimplex.vertex i) : toTop.{u}.obj ⦋1⦌)) 1) := by
  obtain ⟨s, hs⟩ := exists_section_germ_ne_zero_constantSheaf (toTop.{u}.obj ⦋1⦌) V
    (ULift.up (stdSimplex.vertex (1 : Fin 2)))
  exact not_isZero_relativeSingularHomology_interval_ends _ s hs

/-- Value off a point, for a constant local system: on the discrete space of two points the group
`H₀` with coefficients in the constant sheaf `K` has dimension two. -/
theorem finrank_singularHomology_zero_constantSheaf_two_points :
    Module.finrank K (TopCat.Sheaf.singularHomology
      ((constantSheaf (Opens.grothendieckTopology (TopCat.of (ULift.{u} Bool)))
        (ModuleCat.{u} K)).obj (ModuleCat.of K K)) 0) = 2 := by
  have h := finrank_singularHomology_zero_of_discreteTopology
    (Y := TopCat.of (ULift.{u} Bool))
    ((constantSheaf (Opens.grothendieckTopology (TopCat.of (ULift.{u} Bool)))
      (ModuleCat.{u} K)).obj (ModuleCat.of K K))
    (fun y => ((TopCat.constantSheafStalkIso (TopCat.of (ULift.{u} Bool)) (ModuleCat.of K K)
      y).toLinearEquiv.finrank_eq).trans (Module.finrank_self K))
  rw [h]
  simp

end IntervalPair

end TopCat.Sheaf
