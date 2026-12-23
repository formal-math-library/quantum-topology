/-
The explicit saddle is the abstract saddle at a crossing.
-/
import Canon.BarNatan.PlanarComposition
import Canon.Lemmas.BarNatan.ArcDrawing.Contraction
import Canon.Lemmas.BarNatan.LoopIso
import Canon.Lemmas.BarNatan.Underlying.Functor

/-!
# The saddle between the two smoothings of a crossing

Forgetting how they lie in the disc and in the cylinder, the hyperbolas with a positive and with a
negative parameter become the two smoothings of a crossing, and the explicit saddle between them
becomes the abstract saddle.

## Main results

* `RefinedNotions.mem_connectedComponentIn_hyperbola`: the two arcs of a hyperbola.
* `RefinedNotions.nonempty_iso_smoothing_hyperbola`: the smoothings of a crossing.
* `RefinedNotions.isUnderlying_saddleSurface`: the saddle.
-/

open Set Metric BarNatan CylinderCobordism EmbeddedCob3 Underlying

noncomputable section

namespace RefinedNotions

/-! ### The arcs of a hyperbola -/

/-- The right branch of a hyperbola is connected. -/
theorem isPreconnected_branch {c : ℝ} (h0 : 0 < c) (h1 : c < 1) :
    IsPreconnected {z | z ∈ hyperbola c ∧ 0 ≤ z.re} := by
  have h : {z | z ∈ hyperbola c ∧ 0 ≤ z.re} =
      (fun y : ℝ => (⟨√((c + (1 - c) * y ^ 2) / (1 + c)), y⟩ : ℂ)) ''
        {y | y ∈ univ ∧ y ^ 2 ≤ 1 / 2} := by
    have h2 : ∀ y : ℝ, 0 ≤ (c + (1 - c) * y ^ 2) / (1 + c) := fun y => by
      have : 0 < 1 - c := by linarith
      positivity
    ext z
    have h3 : ‖z‖ ≤ 1 ↔ z.re ^ 2 + z.im ^ 2 ≤ 1 := by
      rw [← sq_norm_eq, sq_le_one_iff₀ (norm_nonneg _)]
    rw [mem_ofPred_eq, mem_hyperbola_iff, h3]
    constructor
    · rintro ⟨⟨ha, hb⟩, hc⟩
      have h4 : z.re ^ 2 = (c + (1 - c) * z.im ^ 2) / (1 + c) := by
        field_simp
        linarith
      exact ⟨z.im, ⟨trivial, by nlinarith⟩,
        Complex.ext (by simp only [← h4, Real.sqrt_sq hc]) rfl⟩
    · rintro ⟨y, ⟨-, hy⟩, rfl⟩
      simp only [Real.sq_sqrt (h2 y)]
      refine ⟨⟨?_, by field_simp; ring⟩, Real.sqrt_nonneg _⟩
      rw [div_add' _ _ _ (by positivity), div_le_one (by positivity)]
      nlinarith
  rw [h]
  exact (even_two.convexOn_pow.convex_le (1 / 2 : ℝ)).isPreconnected.image _
    (Complex.equivRealProdCLM.symm.continuous.comp (f := fun y : ℝ =>
      (√((c + (1 - c) * y ^ 2) / (1 + c)), y)) (by fun_prop)).continuousOn

/-- **Two points on one arc** of a hyperbola: they are on one side of the imaginary axis if the
parameter is positive, and on one side of the real axis if it is negative. -/
theorem mem_connectedComponentIn_hyperbola {c : ℝ} (h1 : |c| < 1) {z w : ℂ}
    (hz : z ∈ hyperbola c) (hw : w ∈ hyperbola c)
    (h : 0 < c ∧ 0 ≤ z.re * w.re ∨ c < 0 ∧ 0 ≤ z.im * w.im) :
    w ∈ connectedComponentIn (hyperbola c) z := by
  obtain ⟨ha, hb⟩ := abs_lt.1 h1
  -- a quarter turn or a half turn carries the arc to a right branch
  have key : ∀ (u : ℂ) (ε : ℝ), ‖u‖ = 1 → ε ^ 2 = 1 → u ^ 2 = ε → ε * c ∈ Ioo (0 : ℝ) 1 →
      0 ≤ (u * z).re → 0 ≤ (u * w).re → w ∈ connectedComponentIn (hyperbola c) z := by
    intro u ε hu hε hu2 hc hz' hw'
    have hu0 : u ≠ 0 := fun h => by simp [h] at hu
    have hε0 : ε ≠ 0 := fun h => by simp [h] at hε
    have hm : ∀ v : ℂ, u * v ∈ hyperbola (ε * c) ↔ v ∈ hyperbola c := fun v => by
      simp only [hyperbola, mem_ofPred_eq, norm_mul, hu, one_mul, mul_pow, hu2,
        Complex.re_ofReal_mul, mul_assoc, mul_right_inj' hε0]
    refine ((isPreconnected_branch hc.1 hc.2).image (fun v => u⁻¹ * v)
      (continuous_const.mul continuous_id).continuousOn).subset_connectedComponentIn (x := z)
      ⟨u * z, ⟨(hm z).2 hz, hz'⟩, inv_mul_cancel_left₀ hu0 z⟩ ?_
      ⟨u * w, ⟨(hm w).2 hw, hw'⟩, inv_mul_cancel_left₀ hu0 w⟩
    rintro _ ⟨v, ⟨hv, -⟩, rfl⟩
    rw [← hm, mul_inv_cancel_left₀ hu0]
    exact hv
  rcases h with ⟨hc, h⟩ | ⟨hc, h⟩ <;> rcases mul_nonneg_iff.1 h with h | h
  · exact key 1 1 (by simp) (by simp) (by simp) (by simp [hc, hb]) (by simpa using h.1)
      (by simpa using h.2)
  · exact key (-1) 1 (by simp) (by simp) (by simp) (by simp [hc, hb]) (by simpa using h.1)
      (by simpa using h.2)
  · exact key (-Complex.I) (-1) (by simp) (by simp) (by simp) ⟨by linarith, by linarith⟩
      (by simpa using h.1) (by simpa using h.2)
  · exact key Complex.I (-1) (by simp) (by simp) (by simp) ⟨by linarith, by linarith⟩
      (by simpa using h.1) (by simpa using h.2)

/-! ### The abstract smoothings and the abstract saddle -/

variable {b : Fin 4 → ℂ} (hb : StrictMono fun i => (b i).arg)

/-- **The smoothings of a crossing.**  The boundary points are numbered counterclockwise from the
one with negative real and imaginary part.  The hyperbola with a positive parameter is the
`0`-smoothing if the strand through the points `0` and `2` passes over. -/
theorem nonempty_iso_smoothing_hyperbola (hre : ∀ i, 0 < (b i).re ↔ i = 1 ∨ i = 2)
    (him : ∀ i, 0 < (b i).im ↔ i = 2 ∨ i = 3) {c : ℝ} (h1 : |c| < 1)
    (hS : IsSmoothing (range b) (hyperbola c)) {o s : Bool} (h : 0 < c ∧ o = s ∨ c < 0 ∧ o ≠ s) :
    Nonempty ((crossingSmoothing o s).Iso (smoothing hb hS)) := by
  have hmem : ∀ i, b i ∈ hyperbola c := fun i => (mem_of_isSmoothing hS i).1
  have hsame : ∀ x y : ℝ, (0 < x ↔ 0 < y) → 0 ≤ x * y := fun x y h => by
    rcases le_or_gt x 0 with hx | hx
    · exact mul_nonneg_of_nonpos_of_nonpos hx (not_lt.1 fun hy => hx.not_gt (h.2 hy))
    · exact mul_nonneg hx.le (h.1 hx).le
  have hcross : ∀ (o s : Bool) (i : Fin 4),
      (o = s → (i = 1 ∨ i = 2 ↔ (crossingSmoothing o s).pair i = 1 ∨
        (crossingSmoothing o s).pair i = 2)) ∧
      (o ≠ s → (i = 2 ∨ i = 3 ↔ (crossingSmoothing o s).pair i = 2 ∨
        (crossingSmoothing o s).pair i = 3)) := by decide
  have hpair : ∀ i, b ((crossingSmoothing o s).pair i) ∈ connectedComponentIn (hyperbola c) (b i) :=
    fun i => mem_connectedComponentIn_hyperbola h1 (hmem i) (hmem _)
      (h.imp (And.imp_right fun h => hsame _ _ (by rw [hre, hre]; exact (hcross o s i).1 h))
        (And.imp_right fun h => hsame _ _ (by rw [him, him]; exact (hcross o s i).2 h)))
  -- every component has an end
  have hloop : IsEmpty (smoothing hb hS).Loop := ⟨fun ⟨K, ⟨z, hz, hK⟩, hd⟩ => by
    have key : ∀ i, ¬(0 < c ∧ (0 < z.re ↔ 0 < (b i).re) ∨ c < 0 ∧ (0 < z.im ↔ 0 < (b i).im)) :=
      fun i hi => disjoint_left.1 hd (hK ▸ mem_connectedComponentIn_hyperbola h1 hz (hmem i)
        (hi.imp (And.imp_right (hsame _ _)) (And.imp_right (hsame _ _))))
        (mem_sphere_zero_iff_norm.2 (mem_of_isSmoothing hS i).2)
    rcases h with ⟨hc, -⟩ | ⟨hc, -⟩
    · by_cases h0 : 0 < z.re
      exacts [key 1 (Or.inl ⟨hc, by simp [h0, hre]⟩), key 0 (Or.inl ⟨hc, by simp [h0, hre]⟩)]
    · by_cases h0 : 0 < z.im
      exacts [key 2 (Or.inr ⟨hc, by simp [h0, him]⟩), key 0 (Or.inr ⟨hc, by simp [h0, him]⟩)]⟩
  have hi := injective_of_strictMono_arg hb
  exact ⟨⟨fun i => ((mem_component_iff hi hS).1 (hpair i)).resolve_left
    ((crossingSmoothing o s).pair_ne i), Equiv.equivOfIsEmpty (Fin 0) _⟩⟩

/-- **The explicit saddle is the abstract saddle** between the two smoothings of a crossing. -/
theorem isUnderlying_saddleSurface {c : ℝ → ℝ} (hc : Continuous c) (h1 : ∀ t, |c t| < 1)
    (h0 : c 0 * c 1 ≤ 0) (hm : MonotoneOn c (Icc 0 1) ∨ AntitoneOn c (Icc 0 1))
    (hC : IsCobordism (range b) (hyperbola (c 0)) (hyperbola (c 1)) (saddleSurface c)) {o s : Bool}
    (a : (crossingSmoothing o s).Iso (smoothing hb hC.2.1))
    (a' : (crossingSmoothing o !s).Iso (smoothing hb hC.1)) :
    IsUnderlying hb hC.2.1 hC.1 (saddleSurface c) ((crossingCob o s !s).transport a a') := by
  have := contractibleSpace_saddleSurface hc h1 h0 hm
  have hconn : IsPreconnected (saddleSurface c) :=
    isPreconnected_iff_preconnectedSpace.2 inferInstance
  have hcomp : ∀ x, component (saddleSurface c) (edge hb hC.2.1 hC.1 x) = saddleSurface c :=
    fun x => by
      have he := isConnected_edge hb hC.2.1 hC.1 x
      obtain ⟨p, hp⟩ := he.nonempty
      rw [component_eq he.isPreconnected (edge_subset hb _ hC x) hp,
        hconn.connectedComponentIn (edge_subset hb _ hC x hp)]
  have hrel : ∀ o s x y, (crossingCob o s !s).rel.r x y := by decide
  have hgenus : ∀ o s x, (crossingCob o s !s).genus x = 0 := by decide
  have hclosed : ∀ o s, (crossingCob o s !s).closed = 0 := by decide
  have hcount : ∀ o s x, circleCount (crossingSmoothing o s) (crossingSmoothing o !s)
    ((crossingCob o s !s).cls x) = 1 := by decide
  refine ⟨fun x y => ?_, fun x => ?_, fun g => ?_⟩
  · rw [hcomp, hcomp]
    exact iff_of_true (hrel o s _ _) rfl
  · rw [hcomp, Cobordism.transport_cls, circleCount_map, hcount, Cobordism.transport_genus, hgenus,
      Geometry.SimplicialComplex.eulerCharacteristic_eq_one_of_contractibleSpace]
    norm_num
  · have h2 : closedPieces (saddleSurface c) = ∅ := eq_empty_of_forall_notMem fun P hP => by
      obtain ⟨p, hp, rfl⟩ := hP.1
      have h3 := component_edge_notMem_closedPieces (hS' := hC.1) hb hC.2.1 hC (Sum.inl 0)
      rw [hcomp] at h3
      rw [hconn.connectedComponentIn hp] at hP
      exact h3 hP
    simp [Cobordism.transport_closed, hclosed, h2]

end RefinedNotions

end
