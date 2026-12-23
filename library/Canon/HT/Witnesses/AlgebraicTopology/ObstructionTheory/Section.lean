import Canon.AlgebraicTopology.ObstructionTheory.Section
import Canon.AlgebraicTopology.ObstructionTheory.Section.Sanity
import Mathlib.Topology.CWComplex.Classical.Finite

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.ObstructionTheory.Section

open Set Metric Real unitInterval Topology Topology.RelCWComplex ObstructionTheory.SectionSanity

/-- A point `x` of `ℝ¹ = Fin 1 → ℝ` lies in the open unit ball iff `|x 0| < 1`. -/
theorem mem_ball_fin_one {x : Fin 1 → ℝ} : x ∈ ball (0 : Fin 1 → ℝ) 1 ↔ |x 0| < 1 := by
  rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one, Fin.forall_fin_one, Real.norm_eq_abs]

/-- A point `x` of `ℝ¹ = Fin 1 → ℝ` lies in the closed unit ball iff `|x 0| ≤ 1`. -/
theorem mem_closedBall_fin_one {x : Fin 1 → ℝ} :
    x ∈ closedBall (0 : Fin 1 → ℝ) 1 ↔ |x 0| ≤ 1 := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one, Fin.forall_fin_one,
    Real.norm_eq_abs]

/-- The unique point of `ℝ⁰` lies in the open unit ball. -/
theorem mem_zero_ball : ![] ∈ ball (0 : Fin 0 → ℝ) 1 := by
  rw [Subsingleton.elim ![] 0]
  exact mem_ball_self zero_lt_one

/-- The unique point of `ℝ⁰` lies in the closed unit ball. -/
theorem mem_zero_closedBall : ![] ∈ closedBall (0 : Fin 0 → ℝ) 1 :=
  ball_subset_closedBall mem_zero_ball

/-- The characteristic map of the edge of the interval: `x ↦ x₀` on `D¹ = [-1, 1]`. -/
def intervalCellMap : PartialEquiv (Fin 1 → ℝ) ℝ where
  toFun x := x 0
  invFun y := fun _ ↦ y
  source := ball 0 1
  target := Ioo (-1) 1
  map_source' x hx := abs_lt.1 (mem_ball_fin_one.1 hx)
  map_target' y hy := mem_ball_fin_one.2 (abs_lt.2 hy)
  left_inv' x _ := by funext i; rw [Fin.fin_one_eq_zero i]
  right_inv' _ _ := rfl

/-- The cells of the interval: two vertices (`true ↦ 1`, `false ↦ -1`), one edge. -/
def intervalCell : ℕ → Type
  | 0 => Bool
  | 1 => Unit
  | _ + 2 => PEmpty

/-- The vertex `±1` of the interval indexed by `b`. -/
def intervalVertex (b : Bool) : ℝ := if b then 1 else -1

/-- The characteristic maps of the interval: the points `±1`, and `intervalCellMap`. -/
noncomputable def intervalMap : (n : ℕ) → intervalCell n → PartialEquiv (Fin n → ℝ) ℝ
  | 0, b => PartialEquiv.single ![] (intervalVertex b)
  | 1, _ => intervalCellMap
  | _ + 2, i => PEmpty.elim i

/-- The image of the open ball under the characteristic map of a vertex is that vertex. -/
theorem intervalMap_zero_image (b : intervalCell 0) :
    intervalMap 0 b '' ball 0 1 = {intervalVertex b} :=
  Set.Nonempty.image_const ⟨_, mem_zero_ball⟩ _

/-- The image of the open ball under the characteristic map of the edge is `(-1, 1)`. -/
theorem intervalMap_one_image (i : intervalCell 1) :
    intervalMap 1 i '' ball 0 1 = Ioo (-1) 1 := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact intervalCellMap.map_source hx
  · intro hy
    exact ⟨fun _ ↦ y, intervalCellMap.map_target hy, rfl⟩

/-- The CW structure on the interval `[-1, 1] ⊆ ℝ`: vertices `±1`, one edge. -/
@[instance_reducible]
noncomputable def intervalCWComplex : _root_.Topology.CWComplex (Icc (-1 : ℝ) 1) :=
  _root_.Topology.CWComplex.mkFinite (Icc (-1 : ℝ) 1) intervalCell intervalMap
    (eventually_isEmpty_cell := Filter.eventually_atTop.2 ⟨2, fun n hn ↦ by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      exact (inferInstance : IsEmpty PEmpty.{1})⟩)
    (finite_cell := fun n ↦ match n with
      | 0 => (inferInstance : Finite Bool)
      | 1 => (inferInstance : Finite Unit)
      | _ + 2 => (inferInstance : Finite PEmpty.{1}))
    (source_eq := fun n i ↦ match n, i with
      | 0, _ => by simp [intervalMap, ball, Matrix.empty_eq, eq_univ_iff_forall]
      | 1, _ => rfl
      | _ + 2, i => PEmpty.elim i)
    (continuousOn := fun n i ↦ match n, i with
      | 0, _ => continuousOn_const
      | 1, _ => (continuous_apply 0).continuousOn
      | _ + 2, i => PEmpty.elim i)
    (continuousOn_symm := fun n i ↦ match n, i with
      | 0, _ => continuousOn_const
      | 1, _ => (continuous_pi fun _ ↦ continuous_id).continuousOn
      | _ + 2, i => PEmpty.elim i)
    (pairwiseDisjoint' := by
      rintro ⟨n, i⟩ - ⟨m, j⟩ - hne
      rw [Function.onFun]
      rcases n with _ | _ | n <;> rcases m with _ | _ | m
      · rw [intervalMap_zero_image, intervalMap_zero_image, disjoint_singleton]
        intro h
        refine hne ?_
        cases i <;> cases j <;> first | rfl | norm_num [intervalVertex] at h
      · rw [intervalMap_zero_image, intervalMap_one_image, disjoint_singleton_left]
        cases i <;> norm_num [intervalVertex]
      · exact PEmpty.elim j
      · rw [intervalMap_zero_image, intervalMap_one_image, disjoint_singleton_right]
        cases j <;> norm_num [intervalVertex]
      · obtain ⟨⟩ := i; obtain ⟨⟩ := j; exact (hne rfl).elim
      · exact PEmpty.elim j
      all_goals exact PEmpty.elim i)
    (mapsTo_iff_image_subset := fun n i ↦ match n, i with
      | 0, _ => by simp [sphere_eq_empty_of_subsingleton one_ne_zero]
      | 1, _ => by
        intro x hx
        have hx' : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
        have h1 : |x 0| = 1 := le_antisymm
          (mem_closedBall_fin_one.1 (mem_closedBall_zero_iff.2 hx'.le))
          (not_lt.1 fun h ↦ (mem_ball_zero_iff.1 (mem_ball_fin_one.2 h)).ne hx')
        simp only [mem_iUnion, mem_image]
        refine ⟨0, zero_lt_one, (show intervalCell 0 from decide (0 < x 0)), ![],
          mem_zero_closedBall, ?_⟩
        change intervalVertex _ = x 0
        rcases abs_eq (zero_le_one' ℝ) |>.1 h1 with h | h <;> rw [h] <;>
          norm_num [intervalVertex]
      | _ + 2, i => PEmpty.elim i)
    (union' := by
      ext y
      simp only [mem_iUnion, mem_image]
      constructor
      · rintro ⟨n, i, x, hx, rfl⟩
        match n, i with
        | 0, b =>
          change intervalVertex b ∈ Icc (-1 : ℝ) 1
          cases b <;> norm_num [intervalVertex]
        | 1, _ => exact abs_le.1 (mem_closedBall_fin_one.1 hx)
        | _ + 2, i => exact PEmpty.elim i
      · intro hy
        exact ⟨1, (show intervalCell 1 from ()), fun _ ↦ y,
          mem_closedBall_fin_one.2 (abs_le.2 hy), rfl⟩)

section General

variable {X : Type*} [TopologicalSpace X] [T2Space X] (C : Set X) {D : Set X} [RelCWComplex C D]

/-- `(1 - t) • x` lies in the closed unit ball for `x` in the closed unit ball. -/
theorem smul_mem_closedBall {m : ℕ} (t : I) {x : Fin m → ℝ} (hx : x ∈ closedBall 0 1) :
    (1 - (t : ℝ)) • x ∈ closedBall (0 : Fin m → ℝ) 1 := by
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 t.2.2)]
  exact mul_le_one₀ (by linarith [t.2.1]) (norm_nonneg _) (mem_closedBall_zero_iff.1 hx)

omit [T2Space X] in
/-- The radial nullhomotopy `(t, x) ↦ Φⱼ((1 - t)x)` of a characteristic map, on any subset of
the closed disk. -/
theorem continuous_radial {m : ℕ} (j : cell C m) {S : Set (Fin m → ℝ)}
    (hS : S ⊆ closedBall 0 1) :
    Continuous fun q : I × S ↦ map m j ((1 - (q.1 : ℝ)) • (q.2 : Fin m → ℝ)) :=
  (continuousOn m j).comp_continuous ((continuous_const.sub (continuous_subtype_val.comp
    continuous_fst)).smul (continuous_subtype_val.comp continuous_snd))
    fun q ↦ smul_mem_closedBall q.1 (hS q.2.2)

/-- Hatcher's lift for the graph section of `f` in the product bundle `X × Y → X`: the base point
runs along `Φⱼ((1 - t)x)`, the fibre coordinate stays at `f(Φⱼ x)`. -/
def graphObstructionLift {Y : Type*} [TopologicalSpace Y] {n : ℕ}
    (f : C(skeletonLT C (n + 1 : ℕ), Y)) (j : cell C (n + 1)) :
    SectionObstructionLift C (Prod.fst : X × Y → X) (graphSection C f) j where
  toFun q := (map (n + 1) j ((1 - (q.1 : ℝ)) • (q.2 : Fin (n + 1) → ℝ)),
    f ⟨map (n + 1) j q.2, cellFrontier_subset_skeletonLT _ j ⟨q.2, q.2.2, rfl⟩⟩)
  continuous_toFun := (continuous_radial C j sphere_subset_closedBall).prodMk
    (f.continuous.comp (((continuousOn (n + 1) j).comp_continuous
      (continuous_subtype_val.comp continuous_snd)
      fun q ↦ sphere_subset_closedBall q.2.2).subtype_mk _))
  apply_zero x := by simp; rfl
  proj_apply _ _ := rfl

/-- Hatcher's lift for the graph sections of `f, f'` in `X × Y → X` (`Y` a real normed space),
`f = f'` on `Xⁿ⁻¹ ∪ A`: the base point runs along `Φⱼ((1 - t)x)`, the fibre coordinate stays at the
interpolation `f(Φⱼ x) + τ (f'(Φⱼ x) - f(Φⱼ x))`, which is `f` on `Dⁿ × 0 ∪ ∂Dⁿ × I` and `f'` on
`Dⁿ × 1`. -/
def graphDifferenceLift {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ}
    (f f' : C(skeletonLT C (n + 1 : ℕ), Y))
    (hff' : ∀ (x : X) (hx : x ∈ skeletonLT C (n : ℕ)),
      f ⟨x, skeletonLT_mono (by exact_mod_cast n.le_succ) hx⟩ =
        f' ⟨x, skeletonLT_mono (by exact_mod_cast n.le_succ) hx⟩)
    (j : cell C n) :
    SectionDifferenceLift C (Prod.fst : X × Y → X) (graphSection C f) (graphSection C f') j where
  toFun q := (map n j ((1 - (q.1 : ℝ)) • q.2.1.1),
    f ⟨map n j q.2.1.1, closedCell_subset_skeletonLT n j ⟨_, q.2.2.1, rfl⟩⟩ +
      (q.2.1.2 : ℝ) • (f' ⟨map n j q.2.1.1, closedCell_subset_skeletonLT n j ⟨_, q.2.2.1, rfl⟩⟩ -
        f ⟨map n j q.2.1.1, closedCell_subset_skeletonLT n j ⟨_, q.2.2.1, rfl⟩⟩))
  continuous_toFun := by
    have hΦ : Continuous fun q : I × prismBoundary n ↦ map n j q.2.1.1 :=
      (continuousOn n j).comp_continuous
        (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)) fun q ↦ q.2.2.1
    have hF : ∀ g : C(skeletonLT C (n + 1 : ℕ), Y), Continuous fun q : I × prismBoundary n ↦
        g ⟨map n j q.2.1.1, closedCell_subset_skeletonLT n j ⟨_, q.2.2.1, rfl⟩⟩ :=
      fun g ↦ g.continuous.comp (hΦ.subtype_mk _)
    refine Continuous.prodMk ?_ ((hF f).add (((continuous_subtype_val.comp continuous_snd).comp
      (continuous_subtype_val.comp continuous_snd)).smul ((hF f').sub (hF f))))
    exact ((continuousOn n j).comp_continuous ((continuous_const.sub (continuous_subtype_val.comp
      continuous_fst)).smul (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))
      fun q ↦ smul_mem_closedBall q.1 q.2.2.1)
  apply_zero_of_left y hy := by
    refine Prod.ext (by simp; rfl) ?_
    change _ = f _
    rcases hy with hs | h0
    · have := hff' _ (cellFrontier_subset_skeletonLT n j ⟨_, hs, rfl⟩)
      dsimp only
      rw [show f' _ = f _ from this.symm, sub_self, smul_zero, add_zero]
    · simp [h0]
  apply_zero_of_right y hy := by
    refine Prod.ext (by simp; rfl) ?_
    change _ = f' _
    simp [hy]
  proj_apply _ _ := rfl

end General

attribute [local instance] intervalCWComplex

/-- The `0`-skeleton of the interval is contained in its two vertices `{-1, 1}`. -/
theorem skeletonLT_one_subset :
    (skeletonLT (Icc (-1 : ℝ) 1) (1 : ℕ) : Set ℝ) ⊆ {-1, 1} := by
  intro x hx
  simp only [coe_skeletonLT, empty_union, mem_iUnion] at hx
  obtain ⟨m, hm, b, hb⟩ := hx
  obtain rfl : m = 0 := by exact_mod_cast Nat.lt_one_iff.1 (by exact_mod_cast hm)
  obtain ⟨y, -, rfl⟩ := hb
  change intervalVertex b ∈ ({-1, 1} : Set ℝ)
  cases b <;> simp [intervalVertex]

instance : Finite (skeletonLT (Icc (-1 : ℝ) 1) (0 + 1 : ℕ)) :=
  ((toFinite {-1, 1}).subset skeletonLT_one_subset).to_subtype

/-- The sign of the vertices `±1` of the interval, a continuous map on the (finite, hence
discrete) `0`-skeleton. -/
def vertexSign : C(skeletonLT (Icc (-1 : ℝ) 1) (0 + 1 : ℕ), Bool) :=
  ⟨fun x ↦ decide (0 < (x : ℝ)), continuous_of_discreteTopology⟩

/-- The edge of the interval. -/
def intervalEdge : cell (Icc (-1 : ℝ) 1) (0 + 1) := (show intervalCell 1 from ())

/-- Hatcher's lift of the radial nullhomotopy for the section `±1 ↦ (±1, decide (0 < ±1))` of
the product bundle `[-1, 1] × Bool → [-1, 1]` over the `0`-skeleton, on the edge: the base point
runs from `±1` to `0`, the fibre coordinate is `false` over `-1`, `true` over `1`. Hatcher, *Vector
Bundles and K-Theory*, §3.3, p. 99-100; the section does not extend over the edge. -/
def intervalSignObstructionLift :
    SectionObstructionLift (Icc (-1 : ℝ) 1) (Prod.fst : ℝ × Bool → ℝ)
      (graphSection (Icc (-1 : ℝ) 1) vertexSign) intervalEdge :=
  graphObstructionLift _ vertexSign intervalEdge

/-- The section `x ↦ (x, 0)` of `[-1, 1] × ℝ` over the `1`-skeleton (the whole interval). -/
def zeroSection : C(skeletonLT (Icc (-1 : ℝ) 1) (1 + 1 : ℕ), ℝ) := ContinuousMap.const _ 0

/-- The section `x ↦ (x, 1 - x²)` of `[-1, 1] × ℝ` over the `1`-skeleton, zero at the vertices. -/
def bumpSection : C(skeletonLT (Icc (-1 : ℝ) 1) (1 + 1 : ℕ), ℝ) :=
  ⟨fun x ↦ 1 - (x : ℝ) ^ 2, by fun_prop⟩

/-- `0` and `1 - x²` agree on the vertices `±1`. -/
theorem zeroSection_eq_bumpSection (x : ℝ) (hx : x ∈ skeletonLT (Icc (-1 : ℝ) 1) (1 : ℕ)) :
    zeroSection ⟨x, skeletonLT_mono (by exact_mod_cast (1 : ℕ).le_succ) hx⟩ =
      bumpSection ⟨x, skeletonLT_mono (by exact_mod_cast (1 : ℕ).le_succ) hx⟩ := by
  rcases skeletonLT_one_subset hx with rfl | rfl <;> norm_num [zeroSection, bumpSection]

/-- The edge of the interval, as a `1`-cell. -/
def intervalEdge' : cell (Icc (-1 : ℝ) 1) 1 := (show intervalCell 1 from ())

/-- Hatcher's lift for the difference of the sections `x ↦ (x, 0)` and `x ↦ (x, 1 - x²)` of the
product line bundle `[-1, 1] × ℝ → [-1, 1]` (agreeing on the vertices), on the edge: the base point
runs along `(1 - t)x`, the fibre coordinate interpolates `0` (on `D¹ × 0 ∪ ∂D¹ × I`) and `1 - x²`
(on `D¹ × 1`). Hatcher, *Vector Bundles and K-Theory*, §3.3, p. 101 (proof of Prop. 3.19). -/
def intervalBumpDifferenceLift :
    SectionDifferenceLift (Icc (-1 : ℝ) 1) (Prod.fst : ℝ × ℝ → ℝ)
      (graphSection (Icc (-1 : ℝ) 1) zeroSection) (graphSection (Icc (-1 : ℝ) 1) bumpSection)
      intervalEdge' :=
  graphDifferenceLift _ zeroSection bumpSection zeroSection_eq_bumpSection intervalEdge'

end HT.Witnesses.AlgebraicTopology.ObstructionTheory.Section

end
