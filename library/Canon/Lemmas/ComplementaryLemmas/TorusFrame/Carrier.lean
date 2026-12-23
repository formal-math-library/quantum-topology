/-
The torus without `n` open discs, as a surface with boundary.
-/
import Canon.Lemmas.ComplementaryLemmas.TorusFrame.HalfPlane
import Canon.Lemmas.ComplementaryLemmas.TorusFrame.Squeeze
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# The torus without `n` open discs

The discs of radius `1/4` about the points `1, …, n` of the plane become discs of the torus
`(ℝ/ℤ)²` through `ComplementaryLemmas.TorusFrame.plane`.  The torus without these open discs is a compact
surface whose boundary consists of the `n` circles around them.

## Main definitions

* `ComplementaryLemmas.TorusFrame.Holed n`: the torus without `n` open discs.
* `ComplementaryLemmas.TorusFrame.charted n`: its charts with values in the half-plane.

## Main results

* `ComplementaryLemmas.TorusFrame.mem_boundary_iff`: the boundary consists of the circles.
-/

open Set Topology TorusWinding
open scoped Manifold

noncomputable section

namespace ComplementaryLemmas.TorusFrame

variable {n : ℕ}

/-- The `n` open discs of the torus. -/
def holes (n : ℕ) : Set T2 := plane '' {z | ∃ k : Fin n, ‖z - ((k : ℕ) + 1 : ℂ)‖ < 1 / 4}

/-- The `n` closed discs of the torus. -/
def closedHoles (n : ℕ) : Set T2 := plane '' {z | ∃ k : Fin n, ‖z - ((k : ℕ) + 1 : ℂ)‖ ≤ 1 / 4}

/-- The torus without `n` open discs. -/
abbrev Holed (n : ℕ) : Type := ((holes n)ᶜ : Set T2)

/-- The open discs form an open subset of the torus. -/
theorem isOpen_holes : IsOpen (holes n) := by
  refine isOpenEmbedding_plane.isOpenMap _ ?_
  simp only [ofPred_exists]
  exact isOpen_iUnion fun k => isOpen_lt (by fun_prop) continuous_const

/-- The closed discs form a closed subset of the torus. -/
theorem isClosed_closedHoles : IsClosed (closedHoles n) := by
  refine IsCompact.isClosed (IsCompact.image ?_ isOpenEmbedding_plane.continuous)
  simp only [ofPred_exists]
  refine isCompact_iUnion fun k => ?_
  have : {z : ℂ | ‖z - ((k : ℕ) + 1 : ℂ)‖ ≤ 1 / 4} =
      Metric.closedBall ((k : ℕ) + 1 : ℂ) (1 / 4) := by
    ext z
    simp [dist_eq_norm]
  rw [this]
  exact isCompact_closedBall _ _

/-- The torus without `n` open discs is compact. -/
instance : CompactSpace (Holed n) :=
  isCompact_iff_compactSpace.1 isOpen_holes.isClosed_compl.isCompact

/-- A point of the plane lies outside the open discs of the torus when it has distance at least
`1/4` to their centres. -/
theorem plane_mem_compl_iff {z : ℂ} :
    plane z ∈ (holes n)ᶜ ↔ ∀ k : Fin n, 1 / 4 ≤ ‖z - ((k : ℕ) + 1 : ℂ)‖ := by
  rw [mem_compl_iff, holes, isOpenEmbedding_plane.injective.mem_set_image]
  simp

/-- A point of the plane lies in one of the closed discs of the torus when it has distance at most
`1/4` to one of their centres. -/
theorem plane_mem_closedHoles_iff {z : ℂ} :
    plane z ∈ closedHoles n ↔ ∃ k : Fin n, ‖z - ((k : ℕ) + 1 : ℂ)‖ ≤ 1 / 4 := by
  rw [closedHoles, isOpenEmbedding_plane.injective.mem_set_image]
  rfl

/-- A map into the torus without discs is an open embedding when it is an embedding in the torus and
its image is cut out by an open subset of the torus. -/
theorem isOpenEmbedding_of {X : Type*} [TopologicalSpace X] {f : X → Holed n}
    (hf : IsEmbedding fun x => (f x : T2)) {O : Set T2} (hO : IsOpen O)
    (h : range f = Subtype.val ⁻¹' O) : IsOpenEmbedding f :=
  ⟨IsEmbedding.of_comp (hf.continuous.subtype_mk _) continuous_subtype_val hf,
    h ▸ hO.preimage continuous_subtype_val⟩

/-- A map into the torus without discs is an open embedding when it is an open embedding in the
torus. -/
theorem isOpenEmbedding_of_val {X : Type*} [TopologicalSpace X] {f : X → Holed n}
    (hf : IsOpenEmbedding fun x => (f x : T2)) : IsOpenEmbedding f :=
  isOpenEmbedding_of hf.isEmbedding hf.isOpen_range <| by
    ext p
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, rfl⟩
    · rintro ⟨x, hx⟩
      exact ⟨x, Subtype.ext hx⟩

/-- The open discs lie in the closed ones. -/
theorem holes_subset : holes n ⊆ closedHoles n :=
  image_mono fun _ ⟨k, hk⟩ => ⟨k, hk.le⟩

/-- Off the closed discs the surface has charts with values in the open half-plane. -/
theorem exists_chart_interior (p : Holed n) (hp : (p : T2) ∉ closedHoles n) :
    ∃ e : OpenPartialHomeomorph (Holed n) (EuclideanHalfSpace 2), p ∈ e.source ∧ (e p).1 0 ≠ 0 := by
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective p.1.1
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective p.1.2
  let h : ℂ ≃ₜ ℝ × ℝ := Complex.equivRealProdCLM.toHomeomorph.trans
    ((Homeomorph.addLeft (x - 1)).prodCongr (Homeomorph.addLeft y))
  let g : ℂ → T2 := fun z =>
    (((x - 1 + z.re : ℝ) : UnitAddCircle), ((y + z.im : ℝ) : UnitAddCircle))
  have hg : Continuous g := by fun_prop
  have hgo : IsOpenMap g := (QuotientAddGroup.isOpenMap_coe.prodMap
    QuotientAddGroup.isOpenMap_coe).comp h.isOpenMap
  let W : Set ℂ := {z | |z.re - 1| < 1 / 2} ∩ ({z | |z.im| < 1 / 2} ∩ g ⁻¹' (closedHoles n)ᶜ)
  have hW : IsOpen W := (isOpen_lt (by fun_prop) continuous_const).inter
    ((isOpen_lt (by fun_prop) continuous_const).inter
      (isClosed_closedHoles.isOpen_compl.preimage hg))
  have hWm (z : ℂ) : z ∈ W ↔ (|z.re - 1| < 1 / 2 ∧ |z.im| < 1 / 2 ∧ g z ∉ closedHoles n) := Iff.rfl
  let f : {z : {z : ℂ // 0 ≤ z.re} // z.1 ∈ W} → Holed n :=
    fun z => ⟨g z.1.1, fun h => z.2.2.2 (holes_subset h)⟩
  have hv : IsOpenEmbedding fun z : {z : {z : ℂ // 0 ≤ z.re} // z.1 ∈ W} => (z.1.1 : ℂ) := by
    refine ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal, ?_⟩
    convert hW
    ext z
    constructor
    · rintro ⟨z, rfl⟩
      exact z.2
    · intro hz
      exact ⟨⟨⟨z, by linarith [(abs_lt.1 ((hWm z).1 hz).1).1]⟩, hz⟩, rfl⟩
  have hf : IsOpenEmbedding f := by
    refine isOpenEmbedding_of_val (.of_continuous_injective_isOpenMap (hg.comp hv.continuous) ?_
      (hgo.comp hv.isOpenMap))
    intro z w hzw
    obtain ⟨hz1, hz2, -⟩ := (hWm _).1 z.2
    obtain ⟨hw1, hw2, -⟩ := (hWm _).1 w.2
    rw [abs_lt] at hz1 hz2 hw1 hw2
    have h1 := eq_of_coe_eq (congrArg Prod.fst hzw) (by linarith [hz1.2, hw1.1])
      (by linarith [hz1.1, hw1.2])
    have h2 := eq_of_coe_eq (congrArg Prod.snd hzw) (by linarith [hz2.2, hw2.1])
      (by linarith [hz2.1, hw2.2])
    exact hv.injective (Complex.ext (by linarith) (by linarith))
  have h1 : g 1 = p := by
    refine Prod.ext ?_ ?_
    · rw [← hx]
      simp [g]
    · rw [← hy]
      simp [g]
  have hz : (1 : ℂ) ∈ W := (hWm 1).2 ⟨by norm_num, by norm_num, by rwa [h1]⟩
  obtain ⟨e, he, he0⟩ := exists_chart hW hf ⟨⟨1, by norm_num⟩, hz⟩
  have hp' : f ⟨⟨1, by norm_num⟩, hz⟩ = p := Subtype.ext h1
  rw [hp'] at he he0
  exact ⟨e, he, by rw [he0]; norm_num⟩

/-- The centres of two different discs have distance at least one. -/
theorem one_le_norm_sub {k l : ℕ} (h : k ≠ l) : 1 ≤ ‖((k : ℂ) + 1) - (l + 1)‖ := by
  have h1 : ((k : ℂ) + 1) - (l + 1) = ((k - l : ℤ) : ℂ) := by push_cast; ring
  rw [h1, Complex.norm_intCast]
  have h2 : (1 : ℤ) ≤ |(k : ℤ) - l| := Int.one_le_abs (by omega)
  exact_mod_cast h2

/-- A point of the plane whose distance to the centre of a disc is at least `1/4` and less than
`3/4` lies outside all open discs. -/
theorem plane_mem_compl_of_norm {z : ℂ} {k : ℕ} (h1 : 1 / 4 ≤ ‖z - ((k : ℕ) + 1 : ℂ)‖)
    (h2 : ‖z - ((k : ℕ) + 1 : ℂ)‖ ≤ 3 / 4) : plane z ∈ (holes n)ᶜ := by
  refine plane_mem_compl_iff.2 fun l => ?_
  rcases eq_or_ne k l with rfl | h
  · exact h1
  · have h3 := one_le_norm_sub h
    have h4 : ((k : ℂ) + 1) - ((l : ℕ) + 1) = (z - ((l : ℕ) + 1)) - (z - ((k : ℕ) + 1)) := by ring
    rw [h4] at h3
    linarith [norm_sub_le (z - ((l : ℕ) + 1 : ℂ)) (z - ((k : ℕ) + 1))]

/-- At a point of a boundary circle the surface has a chart with values in the half-plane that
carries the point to the boundary of the half-plane. -/
theorem exists_chart_boundary (p : Holed n) (hp : (p : T2) ∈ closedHoles n) :
    ∃ e : OpenPartialHomeomorph (Holed n) (EuclideanHalfSpace 2), p ∈ e.source ∧ (e p).1 0 = 0 := by
  obtain ⟨z₀, ⟨k, hk⟩, hz₀⟩ := hp
  have hk' : 1 / 4 ≤ ‖z₀ - ((k : ℕ) + 1 : ℂ)‖ :=
    plane_mem_compl_iff.1 (by rw [hz₀]; exact p.2) k
  have hk0 : ‖z₀ - ((k : ℕ) + 1 : ℂ)‖ = 1 / 4 := le_antisymm hk hk'
  have hne : z₀ - ((k : ℕ) + 1 : ℂ) ≠ 0 := norm_pos_iff.1 (by rw [hk0]; norm_num)
  have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  let A : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ _ hne).trans (Homeomorph.addRight ((k : ℕ) + 1 : ℂ))
  have hA (w : ℂ) : ‖A w - ((k : ℕ) + 1 : ℂ)‖ = 1 / 4 * ‖w‖ := by
    show ‖(z₀ - ((k : ℕ) + 1 : ℂ)) * w + ((k : ℕ) + 1 : ℂ) - ((k : ℕ) + 1 : ℂ)‖ = _
    rw [add_sub_cancel_right, norm_mul, hk0]
  let W : Set ℂ := {z | z.re < 1} ∩ Complex.expOpenPartialHomeomorph.source
  have hW : IsOpen W := (isOpen_lt (by fun_prop) continuous_const).inter
    Complex.expOpenPartialHomeomorph.open_source
  have hnorm (z : {z : {z : ℂ // 0 ≤ z.re} // z.1 ∈ W}) :
      1 ≤ ‖Complex.exp z.1.1‖ ∧ ‖Complex.exp z.1.1‖ < Real.exp 1 := by
    rw [Complex.norm_exp]
    exact ⟨Real.one_le_exp z.1.2, Real.exp_lt_exp.2 z.2.1⟩
  let f : {z : {z : ℂ // 0 ≤ z.re} // z.1 ∈ W} → Holed n := fun z =>
    ⟨plane (A (Complex.exp z.1.1)), plane_mem_compl_of_norm (k := k)
      (by rw [hA]; linarith [(hnorm z).1]) (by rw [hA]; linarith [(hnorm z).2])⟩
  let i : {z : {z : ℂ // 0 ≤ z.re} // z.1 ∈ W} → Complex.expOpenPartialHomeomorph.source :=
    fun z => ⟨z.1.1, z.2.2⟩
  have hv : IsEmbedding fun z : {z : {z : ℂ // 0 ≤ z.re} // z.1 ∈ W} => (z.1.1 : ℂ) :=
    IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have hi : IsEmbedding i :=
    IsEmbedding.of_comp (hv.continuous.subtype_mk _) continuous_subtype_val hv
  have hf : IsOpenEmbedding f := by
    refine isOpenEmbedding_of (isOpenEmbedding_plane.isEmbedding.comp (A.isEmbedding.comp
      (Complex.expOpenPartialHomeomorph.isOpenEmbedding_restrict.isEmbedding.comp hi)))
      (O := plane '' (A '' (Complex.slitPlane ∩ {w | ‖w‖ < Real.exp 1})))
      (isOpenEmbedding_plane.isOpenMap _ (A.isOpenMap _
        (Complex.isOpen_slitPlane.inter (isOpen_lt (by fun_prop) continuous_const)))) ?_
    ext q
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨_, ⟨_, ⟨Complex.expOpenPartialHomeomorph.map_source z.2.2, (hnorm z).2⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨w, ⟨hw, hw'⟩, rfl⟩, hq⟩
      have h0 : w ≠ 0 := Complex.slitPlane_ne_zero hw
      have h1 : 1 ≤ ‖w‖ := by
        have := plane_mem_compl_iff.1 (show plane (A w) ∈ (holes n)ᶜ by rw [hq]; exact q.2) k
        rw [hA] at this
        linarith
      have h2 : 0 ≤ (Complex.log w).re := by
        rw [Complex.log_re]
        exact Real.log_nonneg h1
      have h3 : (Complex.log w).re < 1 := by
        rw [Complex.log_re]
        exact (Real.log_lt_iff_lt_exp (by linarith)).2 hw'
      refine ⟨⟨⟨Complex.log w, h2⟩, h3, Complex.expOpenPartialHomeomorph.map_target hw⟩,
        Subtype.ext ?_⟩
      show plane (A (Complex.exp (Complex.log w))) = q
      rw [Complex.exp_log h0, hq]
  have hz : (0 : ℂ) ∈ W := ⟨by norm_num, by
    show (0 : ℂ).im ∈ Ioo (-Real.pi) Real.pi
    simp [Real.pi_pos]⟩
  obtain ⟨e, he, he0⟩ := exists_chart hW hf ⟨⟨0, le_rfl⟩, hz⟩
  have hp' : f ⟨⟨0, le_rfl⟩, hz⟩ = p := by
    refine Subtype.ext ?_
    show plane ((z₀ - ((k : ℕ) + 1 : ℂ)) * Complex.exp 0 + ((k : ℕ) + 1 : ℂ)) = p
    rw [Complex.exp_zero, mul_one, sub_add_cancel, hz₀]
  rw [hp'] at he he0
  exact ⟨e, he, he0⟩

/-- Every point has a chart with values in the half-plane, which carries it to the boundary of the
half-plane exactly when it lies on one of the circles. -/
theorem exists_chartAt (p : Holed n) :
    ∃ e : OpenPartialHomeomorph (Holed n) (EuclideanHalfSpace 2), p ∈ e.source ∧
      ((e p).1 0 = 0 ↔ (p : T2) ∈ closedHoles n) := by
  by_cases hp : (p : T2) ∈ closedHoles n
  · obtain ⟨e, h1, h2⟩ := exists_chart_boundary p hp
    exact ⟨e, h1, iff_of_true h2 hp⟩
  · obtain ⟨e, h1, h2⟩ := exists_chart_interior p hp
    exact ⟨e, h1, iff_of_false h2 hp⟩

/-- The torus without `n` open discs, as a surface with boundary. -/
@[reducible] def charted (n : ℕ) : ChartedSpace (EuclideanHalfSpace 2) (Holed n) where
  atlas := range fun p : Holed n => (exists_chartAt p).choose
  chartAt p := (exists_chartAt p).choose
  mem_chart_source p := (exists_chartAt p).choose_spec.1
  chart_mem_atlas p := ⟨p, rfl⟩

attribute [local instance] charted

/-- The boundary of the torus without `n` open discs consists of the circles around the discs. -/
theorem mem_boundary_iff {p : Holed n} :
    p ∈ (𝓡∂ 2).boundary (Holed n) ↔ (p : T2) ∈ closedHoles n := by
  rw [← (exists_chartAt p).choose_spec.2]
  show (𝓡∂ 2).IsBoundaryPoint p ↔ _
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
  exact eq_comm

end ComplementaryLemmas.TorusFrame
