/-
A half-plane with infinitely many corners.
-/
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Canon.Lemmas.FactorizationHomology.CornerPoint
import Canon.Lemmas.Manifold.Orientation.OfFraming
import Canon.Lemmas.Manifold.TangentFramingContinuous

/-!
# A half-plane with infinitely many corners

The region of the plane above the graph of `x ↦ |sin x|` is homeomorphic to a closed half-plane.
It is a surface with corners: near `(kπ, 0)` the functions `y + sin (x - kπ)` and
`y - sin (x - kπ)` are coordinates in which it is the quadrant, and over an interval between two
neighbouring zeros of the sine the functions `x - mπ` and `y - sin (x - mπ)` are coordinates in
which it is a half-plane.  It has a corner at every `(kπ, 0)`.

## Main definitions and results

* `FactorizationHomology.Surface.wavy s`: this surface, framed or oriented.
* `FactorizationHomology.Surface.nonempty_homeomorph_wavy`: it is a half-plane topologically.
* `FactorizationHomology.Surface.infinite_setOf_isCornerPoint_wavy`: it has infinitely many
  corners.
-/

universe u

open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FactorizationHomology

/-- The region of the plane above the graph of `x ↦ |sin x|`, in the universe `u`. -/
def WavyHalfPlane : Type u :=
  ULift.{u} {p : EuclideanSpace ℝ (Fin 2) // |Real.sin (p 0)| ≤ p 1}

namespace WavyHalfPlane

instance : TopologicalSpace WavyHalfPlane.{u} :=
  inferInstanceAs (TopologicalSpace (ULift.{u} _))

/-- The point of the plane that a point of the region is. -/
def pos (p : WavyHalfPlane.{u}) : EuclideanSpace ℝ (Fin 2) :=
  (ULift.down p).1

theorem abs_sin_le (p : WavyHalfPlane.{u}) : |Real.sin (pos p 0)| ≤ pos p 1 :=
  (ULift.down p).2

theorem isClosedEmbedding_pos : Topology.IsClosedEmbedding pos.{u} :=
  ((isClosed_le (Real.continuous_sin.comp (EuclideanSpace.proj (0 : Fin 2)).continuous).abs
    (EuclideanSpace.proj (1 : Fin 2)).continuous).isClosedEmbedding_subtypeVal).comp
    Homeomorph.ulift.isClosedEmbedding

theorem continuous_pos : Continuous pos.{u} :=
  isClosedEmbedding_pos.continuous

instance : T2Space WavyHalfPlane.{u} :=
  isClosedEmbedding_pos.isEmbedding.t2Space

instance : ParacompactSpace WavyHalfPlane.{u} :=
  isClosedEmbedding_pos.paracompactSpace

theorem pos_injective : Function.Injective pos.{u} :=
  isClosedEmbedding_pos.injective

/-- The origin of the region. -/
def origin : WavyHalfPlane.{u} :=
  ULift.up ⟨0, by simp⟩

/-- The point of the region over a point of the plane, the origin when there is none. -/
def lift (y : EuclideanSpace ℝ (Fin 2)) : WavyHalfPlane.{u} :=
  if h : |Real.sin (y 0)| ≤ y 1 then ULift.up ⟨y, h⟩ else origin

theorem pos_lift {y : EuclideanSpace ℝ (Fin 2)} (h : |Real.sin (y 0)| ≤ y 1) :
    pos (lift.{u} y) = y := by
  exact congrArg pos (dif_pos h)

theorem lift_pos (p : WavyHalfPlane.{u}) : lift (pos p) = p :=
  pos_injective (pos_lift (abs_sin_le p))

/-! ### The coordinates -/

/-- The multiple of `π` at which the coordinates named by the index are centred: `kπ` for the
corner `k`, `mπ` for the edge to the right of it. -/
def centre : ℤ ⊕ ℤ → ℝ
  | .inl k => k * π
  | .inr m => m * π

/-- The coordinates of the plane named by an index: at a corner `y + sin (x - kπ)` and
`y - sin (x - kπ)`, on an edge `x - mπ` and `y - sin (x - mπ)`. -/
def coordMap : ℤ ⊕ ℤ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)
  | .inl k, y => !₂[y 1 + Real.sin (y 0 - k * π), y 1 - Real.sin (y 0 - k * π)]
  | .inr m, y => !₂[y 0 - m * π, y 1 - Real.sin (y 0 - m * π)]

/-- The inverse of `coordMap`. -/
def coordInv : ℤ ⊕ ℤ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)
  | .inl k, q => !₂[k * π + Real.arcsin ((q 0 - q 1) / 2), (q 0 + q 1) / 2]
  | .inr m, q => !₂[m * π + q 0, q 1 + Real.sin (q 0)]

/-- The open part of the plane on which the coordinates named by an index are coordinates. -/
def coordSource : ℤ ⊕ ℤ → Set (EuclideanSpace ℝ (Fin 2))
  | .inl k => {y | y 0 - k * π ∈ Ioo (-(π / 2)) (π / 2)}
  | .inr m => {y | y 0 - m * π ∈ Ioo 0 π}

/-- The open part of the plane that the coordinates named by an index fill. -/
def coordTarget : ℤ ⊕ ℤ → Set (EuclideanSpace ℝ (Fin 2))
  | .inl _ => {q | (q 0 - q 1) / 2 ∈ Ioo (-1 : ℝ) 1}
  | .inr _ => {q | q 0 ∈ Ioo 0 π}

theorem isOpen_coordSource (a : ℤ ⊕ ℤ) : IsOpen (coordSource a) := by
  rcases a with k | m <;> exact isOpen_Ioo.preimage (by fun_prop)

theorem isOpen_coordTarget (a : ℤ ⊕ ℤ) : IsOpen (coordTarget a) := by
  rcases a with k | m <;> exact isOpen_Ioo.preimage (by fun_prop)

theorem contDiff_coordMap (a : ℤ ⊕ ℤ) : ContDiff ℝ ∞ (coordMap a) := by
  rcases a with k | m <;> rw [contDiff_euclidean] <;> intro i <;> fin_cases i <;>
    simp [coordMap] <;> fun_prop

theorem contDiffOn_coordInv (a : ℤ ⊕ ℤ) : ContDiffOn ℝ ∞ (coordInv a) (coordTarget a) := by
  have h0 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 2) => (q 0 - q 1) / 2 := by fun_prop
  rcases a with k | m
  · rw [contDiffOn_euclidean]
    intro i
    fin_cases i
    · refine (contDiffOn_const (c := (k : ℝ) * π)).add ?_
      exact Real.contDiffOn_arcsin.comp h0.contDiffOn fun q hq => by
        simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
        exact ⟨hq.1.ne', hq.2.ne⟩
    · simp [coordInv]
      fun_prop
  · rw [contDiffOn_euclidean]
    intro i
    fin_cases i <;> simp [coordInv] <;> fun_prop

theorem coordMap_mem_target {a : ℤ ⊕ ℤ} {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ coordSource a) :
    coordMap a y ∈ coordTarget a := by
  rcases a with k | m
  · obtain ⟨h1, h2⟩ := hy
    change ((y 1 + Real.sin (y 0 - k * π)) - (y 1 - Real.sin (y 0 - k * π))) / 2 ∈ Ioo (-1 : ℝ) 1
    rw [show ((y 1 + Real.sin (y 0 - k * π)) - (y 1 - Real.sin (y 0 - k * π))) / 2 =
      Real.sin (y 0 - k * π) by ring]
    refine ⟨?_, ?_⟩
    · rw [show (-1 : ℝ) = Real.sin (-(π / 2)) by rw [Real.sin_neg, Real.sin_pi_div_two]]
      exact Real.sin_lt_sin_of_lt_of_le_pi_div_two le_rfl h2.le h1
    · rw [← Real.sin_pi_div_two]
      exact Real.sin_lt_sin_of_lt_of_le_pi_div_two h1.le le_rfl h2
  · exact hy

theorem coordInv_coordMap {a : ℤ ⊕ ℤ} {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ coordSource a) :
    coordInv a (coordMap a y) = y := by
  rcases a with k | m
  · have h : ((y 1 + Real.sin (y 0 - k * π)) - (y 1 - Real.sin (y 0 - k * π))) / 2 =
        Real.sin (y 0 - k * π) := by ring
    refine PiLp.ext fun i => ?_
    fin_cases i
    · change k * π + Real.arcsin
        (((y 1 + Real.sin (y 0 - k * π)) - (y 1 - Real.sin (y 0 - k * π))) / 2) = y 0
      rw [h, Real.arcsin_sin hy.1.le hy.2.le]
      ring
    · change ((y 1 + _) + (y 1 - _)) / 2 = y 1
      ring
  · refine PiLp.ext fun i => ?_
    fin_cases i
    · change m * π + (y 0 - m * π) = y 0
      ring
    · change y 1 - Real.sin (y 0 - m * π) + Real.sin (y 0 - m * π) = y 1
      ring

theorem coordMap_coordInv {a : ℤ ⊕ ℤ} {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ coordTarget a) :
    coordMap a (coordInv a q) = q := by
  rcases a with k | m
  · have h : Real.sin (k * π + Real.arcsin ((q 0 - q 1) / 2) - k * π) = (q 0 - q 1) / 2 := by
      rw [add_sub_cancel_left, Real.sin_arcsin hq.1.le hq.2.le]
    refine PiLp.ext fun i => ?_
    fin_cases i
    · change (q 0 + q 1) / 2 + Real.sin (k * π + Real.arcsin ((q 0 - q 1) / 2) - k * π) = q 0
      rw [h]; ring
    · change (q 0 + q 1) / 2 - Real.sin (k * π + Real.arcsin ((q 0 - q 1) / 2) - k * π) = q 1
      rw [h]; ring
  · refine PiLp.ext fun i => ?_
    fin_cases i
    · change m * π + q 0 - m * π = q 0
      ring
    · change q 1 + Real.sin (q 0) - Real.sin (m * π + q 0 - m * π) = q 1
      rw [add_sub_cancel_left]; ring

theorem coordInv_mem_source {a : ℤ ⊕ ℤ} {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ coordTarget a) :
    coordInv a q ∈ coordSource a := by
  rcases a with k | m
  · change k * π + Real.arcsin _ - k * π ∈ Ioo (-(π / 2)) (π / 2)
    rw [add_sub_cancel_left]
    exact ⟨Real.neg_pi_div_two_lt_arcsin.2 hq.1, Real.arcsin_lt_pi_div_two.2 hq.2⟩
  · change m * π + q 0 - m * π ∈ Ioo 0 π
    rw [add_sub_cancel_left]
    exact hq

/-- The absolute value of the sine does not change under a translation by a multiple of `π`. -/
theorem abs_sin_sub_int_mul_pi (x : ℝ) (k : ℤ) : |Real.sin (x - k * π)| = |Real.sin x| := by
  rw [Real.sin_sub_int_mul_pi, abs_mul]
  rcases Int.even_or_odd k with h | h
  · rw [h.neg_one_zpow, abs_one, one_mul]
  · rw [h.neg_one_zpow, abs_neg, abs_one, one_mul]

/-- On the source of its coordinates the region is the quadrant. -/
theorem coordMap_nonneg_iff {a : ℤ ⊕ ℤ} {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ coordSource a) :
    (∀ i : Fin 2, 0 ≤ coordMap a y i) ↔ |Real.sin (y 0)| ≤ y 1 := by
  rw [Fin.forall_fin_two]
  rcases a with k | m
  · rw [← abs_sin_sub_int_mul_pi (y 0) k, abs_le]
    change 0 ≤ y 1 + _ ∧ 0 ≤ y 1 - _ ↔ _
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  · have hpos := Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2
    rw [← abs_sin_sub_int_mul_pi (y 0) m, abs_of_pos hpos]
    change 0 ≤ y 0 - m * π ∧ 0 ≤ y 1 - _ ↔ _
    exact ⟨fun h => by linarith [h.2], fun h => ⟨hy.1.le, by linarith⟩⟩

/-! ### The atlas -/

/-- The chart of the region named by an index. -/
def chart (a : ℤ ⊕ ℤ) :
    OpenPartialHomeomorph WavyHalfPlane.{u} (Orthant (Finset.univ : Finset (Fin 2))) where
  toFun p := (orthantCorners Finset.univ).symm (coordMap a (pos p))
  invFun q := lift (coordInv a q.val)
  source := pos ⁻¹' coordSource a
  target := Orthant.val ⁻¹' coordTarget a
  map_source' p hp := by
    change orthantCorners _ ((orthantCorners _).symm _) ∈ coordTarget a
    rw [(orthantCorners _).right_inv]
    · exact coordMap_mem_target hp
    · rw [range_orthantCorners]
      exact fun i _ => (coordMap_nonneg_iff hp).2 (abs_sin_le p) i
  map_target' q hq := by
    change pos (lift _) ∈ coordSource a
    rw [pos_lift]
    · exact coordInv_mem_source hq
    · refine (coordMap_nonneg_iff (coordInv_mem_source hq)).1 fun i => ?_
      rw [coordMap_coordInv hq]
      exact q.2 i (Finset.mem_univ i)
  left_inv' p hp := by
    change lift (coordInv a (orthantCorners _ ((orthantCorners _).symm _))) = p
    rw [(orthantCorners _).right_inv, coordInv_coordMap hp, lift_pos]
    rw [range_orthantCorners]
    exact fun i _ => (coordMap_nonneg_iff hp).2 (abs_sin_le p) i
  right_inv' q hq := by
    rw [pos_lift, coordMap_coordInv hq]
    · exact (orthantCorners _).left_inv q
    · refine (coordMap_nonneg_iff (coordInv_mem_source hq)).1 fun i => ?_
      rw [coordMap_coordInv hq]
      exact q.2 i (Finset.mem_univ i)
  open_source := (isOpen_coordSource a).preimage continuous_pos
  open_target := (isOpen_coordTarget a).preimage Orthant.continuous_val
  continuousOn_toFun := ((orthantCorners _).continuous_symm.comp
    ((contDiff_coordMap a).continuous.comp continuous_pos)).continuousOn
  continuousOn_invFun := by
    rw [isClosedEmbedding_pos.isEmbedding.isInducing.continuousOn_iff]
    refine ((contDiffOn_coordInv a).continuousOn.comp Orthant.continuous_val.continuousOn
      fun q hq => hq).congr fun q hq => ?_
    refine pos_lift ((coordMap_nonneg_iff (coordInv_mem_source hq)).1 fun i => ?_)
    rw [coordMap_coordInv hq]
    exact q.2 i (Finset.mem_univ i)

/-- The index of the preferred coordinates at a point. -/
def index (p : WavyHalfPlane.{u}) : ℤ ⊕ ℤ :=
  if Real.sin (pos p 0) = 0 then .inl ⌊pos p 0 / π⌋ else .inr ⌊pos p 0 / π⌋

theorem pos_mem_source_index (p : WavyHalfPlane.{u}) : pos p ∈ coordSource (index p) := by
  have hπ := Real.pi_pos
  have h1 : (⌊pos p 0 / π⌋ : ℝ) * π ≤ pos p 0 := by
    rw [← le_div_iff₀ hπ]
    exact Int.floor_le _
  have h2 : pos p 0 < ((⌊pos p 0 / π⌋ : ℝ) + 1) * π := by
    rw [← div_lt_iff₀ hπ]
    exact Int.lt_floor_add_one _
  by_cases h : Real.sin (pos p 0) = 0
  · rw [index, if_pos h]
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h
    have hf : ⌊pos p 0 / π⌋ = n := by
      rw [← hn, mul_div_cancel_right₀ _ hπ.ne', Int.floor_intCast]
    change pos p 0 - _ ∈ Ioo (-(π / 2)) (π / 2)
    rw [hf, ← hn, sub_self]
    exact ⟨by linarith, by linarith⟩
  · rw [index, if_neg h]
    refine ⟨?_, by linarith⟩
    rcases h1.eq_or_lt with h3 | h3
    · exact absurd (h3 ▸ Real.sin_int_mul_pi _) h
    · linarith

instance : ChartedSpace (Orthant (Finset.univ : Finset (Fin 2))) WavyHalfPlane.{u} where
  atlas := range chart
  chartAt p := chart (index p)
  mem_chart_source p := pos_mem_source_index p
  chart_mem_atlas _ := mem_range_self _

/-- On the target of a chart the change to another chart is the change of coordinates of the
plane. -/
theorem pos_chart_symm {a : ℤ ⊕ ℤ} {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ coordTarget a) (hy' : y ∈ range (orthantCorners (Finset.univ : Finset (Fin 2)))) :
    pos ((chart.{u} a).symm ((orthantCorners Finset.univ).symm y)) = coordInv a y := by
  change pos (lift (coordInv a (orthantCorners Finset.univ ((orthantCorners Finset.univ).symm y))))
    = _
  rw [(orthantCorners Finset.univ).right_inv hy']
  refine pos_lift ((coordMap_nonneg_iff (coordInv_mem_source hy)).1 fun i => ?_)
  rw [coordMap_coordInv hy]
  rw [range_orthantCorners] at hy'
  exact hy' i (Finset.mem_univ i)

instance : IsManifold (orthantCorners (Finset.univ : Finset (Fin 2))) ∞ WavyHalfPlane.{u} := by
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
  refine (((contDiff_coordMap b).comp_contDiffOn (contDiffOn_coordInv a)).mono ?_).congr ?_
  · rintro y ⟨⟨hy, -⟩, hy'⟩
    have := (orthantCorners Finset.univ).right_inv hy'
    exact this ▸ hy
  · rintro y ⟨⟨hy, hy2⟩, hy'⟩
    have h0 : y ∈ coordTarget a := (orthantCorners Finset.univ).right_inv hy' ▸ hy
    change orthantCorners _ ((orthantCorners _).symm (coordMap b
      (pos ((chart.{u} a).symm ((orthantCorners Finset.univ).symm y))))) = _
    rw [(orthantCorners _).right_inv, pos_chart_symm h0 hy']
    · rfl
    · rw [range_orthantCorners]
      exact fun i _ => (coordMap_nonneg_iff hy2).2 (abs_sin_le _) i

/-- The derivative of the preferred coordinates at a point. -/
def coordDeriv (p : WavyHalfPlane.{u}) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  fderiv ℝ (coordMap (index p)) (pos p)

/-- The derivative of the inverse coordinates inverts that of the coordinates. -/
theorem fderiv_coordInv_coordDeriv (p : WavyHalfPlane.{u}) (v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (coordInv (index p)) (coordMap (index p) (pos p)) (coordDeriv p v) = v := by
  have hp := pos_mem_source_index p
  have hG : DifferentiableAt ℝ (coordInv (index p)) (coordMap (index p) (pos p)) :=
    ((contDiffOn_coordInv (index p)).differentiableOn (by simp)).differentiableAt
      ((isOpen_coordTarget _).mem_nhds (coordMap_mem_target hp))
  have hF : DifferentiableAt ℝ (coordMap (index p)) (pos p) :=
    ((contDiff_coordMap (index p)).differentiable (by simp)).differentiableAt
  have h : coordInv (index p) ∘ coordMap (index p) =ᶠ[𝓝 (pos p)] id :=
    mem_of_superset ((isOpen_coordSource _).mem_nhds hp) fun _ hy => coordInv_coordMap hy
  have hc := fderiv_comp (pos p) hG hF
  rw [h.fderiv_eq, fderiv_id] at hc
  exact (DFunLike.congr_fun hc v).symm

/-- The coordinate vectors of the plane, in the preferred coordinates at a point. -/
def frame (p : WavyHalfPlane.{u}) :
    EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] TangentSpace (orthantCorners Finset.univ) p :=
  LinearEquiv.ofInjectiveEndo (coordDeriv p : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _)
    fun v w h => (fderiv_coordInv_coordDeriv p v).symm.trans
      ((congrArg _ h).trans (fderiv_coordInv_coordDeriv p w))

/-- The change from the preferred coordinates at `p` to those at `p₀` carries the frame at `p`
to the derivative of the coordinates at `p₀`. -/
theorem tangentCoordChange_frame {p₀ p : WavyHalfPlane.{u}}
    (hp : pos p ∈ coordSource (index p₀)) (v : EuclideanSpace ℝ (Fin 2)) :
    tangentCoordChange (orthantCorners Finset.univ) p p₀ p (frame p v) =
      fderiv ℝ (coordMap (index p₀)) (pos p) v := by
  have hpp := pos_mem_source_index p
  set I := orthantCorners (Finset.univ : Finset (Fin 2))
  set q := coordMap (index p) (pos p) with hq
  have hqT : q ∈ coordTarget (index p) := coordMap_mem_target hpp
  have hqr : q ∈ range I := by
    rw [range_orthantCorners]
    exact fun i _ => (coordMap_nonneg_iff hpp).2 (abs_sin_le p) i
  have hext : extChartAt I p p = q := I.right_inv hqr
  have hG : DifferentiableAt ℝ (coordInv (index p)) q :=
    ((contDiffOn_coordInv (index p)).differentiableOn (by simp)).differentiableAt
      ((isOpen_coordTarget _).mem_nhds hqT)
  have hGq : coordInv (index p) q = pos p := coordInv_coordMap hpp
  have hF : DifferentiableAt ℝ (coordMap (index p₀)) (coordInv (index p) q) :=
    ((contDiff_coordMap (index p₀)).differentiable (by simp)).differentiableAt
  have hev : extChartAt I p₀ ∘ (extChartAt I p).symm =ᶠ[𝓝[range I] q]
      coordMap (index p₀) ∘ coordInv (index p) := by
    have h1 : ∀ᶠ y in 𝓝[range I] q, y ∈ coordTarget (index p) ∧
        coordInv (index p) y ∈ coordSource (index p₀) :=
      nhdsWithin_le_nhds <| (((isOpen_coordTarget _).eventually_mem hqT)).and
        (hG.continuousAt.eventually_mem ((isOpen_coordSource _).mem_nhds (by rw [hGq]; exact hp)))
    filter_upwards [h1, self_mem_nhdsWithin] with y hy hyr
    change I (I.symm (coordMap (index p₀) (pos ((chart (index p)).symm (I.symm y))))) = _
    rw [pos_chart_symm hy.1 hyr]
    refine I.right_inv ?_
    rw [range_orthantCorners]
    refine fun i _ => (coordMap_nonneg_iff hy.2).2 ?_ i
    rw [← pos_chart_symm.{u} hy.1 hyr]
    exact abs_sin_le _
  rw [tangentCoordChange_def, hext, hev.fderivWithin_eq_of_mem hqr,
    (hF.comp q hG).fderivWithin (I.uniqueDiffOn _ hqr), fderiv_comp q hF hG]
  change fderiv ℝ (coordMap (index p₀)) _ (fderiv ℝ (coordInv (index p)) _ (coordDeriv p v)) = _
  rw [hq, fderiv_coordInv_coordDeriv, ← hq, hGq]

/-- The coordinate vectors of the plane are a framing of the region. -/
theorem isTangentFraming_frame : Manifold.IsTangentFraming frame.{u} := by
  refine Manifold.IsTangentFraming.of_continuous (continuous_iff_continuousAt.2 fun z => ?_)
  refine (FiberBundle.continuousAt_totalSpace _ _).2 ⟨continuousAt_fst, ?_⟩
  have h1 : Continuous fun w : WavyHalfPlane.{u} × EuclideanSpace ℝ (Fin 2) =>
      fderiv ℝ (coordMap (index z.1)) (pos w.1) w.2 :=
    (((contDiff_coordMap (index z.1)).continuous_fderiv (by simp)).comp
      (continuous_pos.comp continuous_fst)).clm_apply continuous_snd
  refine h1.continuousAt.congr ?_
  have h2 : ∀ᶠ w in 𝓝 z, pos w.1 ∈ coordSource (index z.1) :=
    ((isOpen_coordSource _).preimage (continuous_pos.comp continuous_fst)).mem_nhds
      (pos_mem_source_index z.1)
  filter_upwards [h2] with w hw
  exact (tangentCoordChange_frame hw w.2).symm

/-- The inclusion of the region in the plane is differentiable, and its differential inverts
the derivative of the coordinates. -/
theorem hasMFDerivAt_pos (p : WavyHalfPlane.{u}) :
    HasMFDerivAt (orthantCorners Finset.univ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) pos p
      (fderiv ℝ (coordInv (index p)) (coordMap (index p) (pos p))) := by
  have hpp := pos_mem_source_index p
  set I := orthantCorners (Finset.univ : Finset (Fin 2))
  set q := coordMap (index p) (pos p) with hq
  have hqT : q ∈ coordTarget (index p) := coordMap_mem_target hpp
  have hqr : q ∈ range I := by
    rw [range_orthantCorners]
    exact fun i _ => (coordMap_nonneg_iff hpp).2 (abs_sin_le p) i
  refine ⟨continuous_pos.continuousAt, ?_⟩
  have hext : extChartAt I p p = q := I.right_inv hqr
  rw [hext]
  refine (((contDiffOn_coordInv (index p)).differentiableOn (by simp)).differentiableAt
    ((isOpen_coordTarget _).mem_nhds hqT)).hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq
      ?_ (pos_chart_symm.{u} hqT hqr)
  filter_upwards [nhdsWithin_le_nhds ((isOpen_coordTarget _).mem_nhds hqT), self_mem_nhdsWithin]
    with y hy hyr
  change pos ((chart.{u} (index p)).symm (I.symm y)) = _
  exact pos_chart_symm hy hyr

end WavyHalfPlane

open WavyHalfPlane

namespace Surface

/-- A framing or an orientation of the region above the graph of `x ↦ |sin x|`: the coordinate
vector fields, or an orientation that they give. -/
def wavyTangential : (s : Bool) →
    TangentialDatum s (orthantCorners (Finset.univ : Finset (Fin 2))) WavyHalfPlane.{u}
  | true => ⟨frame, isTangentFraming_frame⟩
  | false => Classical.choice isTangentFraming_frame.nonempty_orientation

/-- The region above the graph of `x ↦ |sin x|`, a surface with infinitely many corners. -/
def wavy (s : Bool) : Surface.{u} s where
  carrier := WavyHalfPlane.{u}
  model := Orthant Finset.univ
  corners := orthantCorners Finset.univ
  range_corners := ⟨Finset.univ, range_orthantCorners _⟩
  tangential := wavyTangential s

variable (s : Bool)

/-- The region is homeomorphic to a closed half-plane, by `(x, y) ↦ (y - |sin x|, x)`. -/
theorem nonempty_homeomorph_wavy :
    Nonempty (wavy.{u} s ≃ₜ EuclideanHalfSpace 2) :=
  ⟨Homeomorph.ulift.trans
    { toFun := fun p => ⟨!₂[p.1 1 - |Real.sin (p.1 0)|, p.1 0], sub_nonneg.2 p.2⟩
      invFun := fun q => ⟨!₂[q.1 1, q.1 0 + |Real.sin (q.1 1)|], by
        change |Real.sin (q.1 1)| ≤ q.1 0 + |Real.sin (q.1 1)|
        linarith [q.2]⟩
      left_inv := fun p => by
        refine Subtype.ext (PiLp.ext fun i => ?_)
        fin_cases i <;> simp
      right_inv := fun q => by
        refine Subtype.ext (PiLp.ext fun i => ?_)
        fin_cases i <;> simp
      continuous_toFun := by
        refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
        fin_cases i <;> simp <;> fun_prop
      continuous_invFun := by
        refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
        fin_cases i <;> simp <;> fun_prop }⟩

/-- The point `(kπ, 0)` is a corner of the region: along a differentiable curve in it both
`y + sin x` and `y - sin x` have a minimum there, so that the velocity vanishes. -/
theorem isCornerPoint_wavy (k : ℤ) :
    (wavy.{u} s).IsCornerPoint (lift.{u} !₂[(k : ℝ) * π, 0]) := by
  have hpos : pos (lift.{u} !₂[(k : ℝ) * π, 0]) = !₂[(k : ℝ) * π, 0] :=
    pos_lift (by simp [Real.sin_int_mul_pi])
  intro c hc0 hc
  let c' : ℝ → WavyHalfPlane.{u} := c
  have hc' : MDifferentiableAt 𝓘(ℝ) (orthantCorners Finset.univ) c' 0 := hc
  have hγ := (hasMFDerivAt_pos (c' 0)).comp 0 hc'.hasMFDerivAt
  rw [hasMFDerivAt_iff_hasFDerivAt] at hγ
  set L := fderiv ℝ (coordInv (index (c' 0))) (coordMap (index (c' 0)) (pos (c' 0)))
  let A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv 𝓘(ℝ) (orthantCorners (Finset.univ : Finset (Fin 2))) c' 0
  have hγ' : HasFDerivAt (fun r => pos (c' r)) (L.comp A) 0 := hγ
  have hd : HasDerivAt (fun r => pos (c' r)) (L (A 1)) 0 := hγ'.hasDerivAt
  have hd0 : HasDerivAt (fun r => pos (c' r) 0) (L (A 1) 0) 0 :=
    ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
      |>.comp_hasDerivAt 0 hd :)
  have hd1 : HasDerivAt (fun r => pos (c' r) 1) (L (A 1) 1) 0 :=
    ((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
      |>.comp_hasDerivAt 0 hd :)
  have hsin : HasDerivAt (fun r => Real.sin (pos (c' r) 0))
      (Real.cos (pos (c' 0) 0) * L (A 1) 0) 0 :=
    ((Real.hasDerivAt_sin (pos (c' 0) 0)).comp (0 : ℝ) (h := fun r => pos (c' r) 0) hd0 :)
  have h0 : pos (c' 0) = !₂[(k : ℝ) * π, 0] := by
    rw [show c' 0 = lift !₂[(k : ℝ) * π, 0] from hc0, hpos]
  have h00 : pos (c' 0) 1 = 0 ∧ Real.sin (pos (c' 0) 0) = 0 := by
    simp [h0, Real.sin_int_mul_pi]
  have h1 : L (A 1) 1 + Real.cos (pos (c' 0) 0) * L (A 1) 0 = 0 := by
    refine IsLocalMin.hasDerivAt_eq_zero (Eventually.of_forall fun r => ?_) (hd1.add hsin)
    change pos (c' 0) 1 + Real.sin (pos (c' 0) 0) ≤ pos (c' r) 1 + Real.sin (pos (c' r) 0)
    linarith [h00.1, h00.2, neg_abs_le (Real.sin (pos (c' r) 0)), abs_sin_le (c' r)]
  have h2 : L (A 1) 1 - Real.cos (pos (c' 0) 0) * L (A 1) 0 = 0 := by
    refine IsLocalMin.hasDerivAt_eq_zero (Eventually.of_forall fun r => ?_) (hd1.sub hsin)
    change pos (c' 0) 1 - Real.sin (pos (c' 0) 0) ≤ pos (c' r) 1 - Real.sin (pos (c' r) 0)
    linarith [h00.1, h00.2, le_abs_self (Real.sin (pos (c' r) 0)), abs_sin_le (c' r)]
  have hcos : Real.cos (pos (c' 0) 0) ≠ 0 := fun h => by
    have := Real.sin_sq_add_cos_sq (pos (c' 0) 0)
    rw [h, h00.2] at this
    norm_num at this
  have hL : L (A 1) = 0 := PiLp.ext fun i => by
    fin_cases i
    · exact (mul_eq_zero.1 (by linarith :
        Real.cos (pos (c' 0) 0) * L (A 1) 0 = 0)).resolve_left hcos
    · change L (A 1) 1 = 0
      linarith
  have hinj : Function.Injective L := by
    have hsurj : Function.Surjective
        (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
      fun v => ⟨coordDeriv (c' 0) v, fderiv_coordInv_coordDeriv (c' 0) v⟩
    exact LinearMap.injective_iff_surjective.2 hsurj
  have hA : A = 0 := ContinuousLinearMap.ext_ring (hinj (hL.trans (map_zero L).symm))
  exact hA

/-- The region has infinitely many corners. -/
theorem infinite_setOf_isCornerPoint_wavy :
    {p : wavy.{u} s | (wavy.{u} s).IsCornerPoint p}.Infinite := by
  refine infinite_of_injective_forall_mem (f := fun k : ℤ => lift.{u} !₂[(k : ℝ) * π, 0])
    (fun k l h => ?_) (isCornerPoint_wavy s)
  have h' := congrArg (fun p => pos p 0) h
  simp only [pos_lift (y := !₂[(k : ℝ) * π, 0]) (by simp [Real.sin_int_mul_pi]),
    pos_lift (y := !₂[(l : ℝ) * π, 0]) (by simp [Real.sin_int_mul_pi])] at h'
  simpa [Real.pi_pos.ne'] using h'

end Surface

end FactorizationHomology
