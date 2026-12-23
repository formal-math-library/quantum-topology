/-
Discs and annuli in a solid torus.
-/
import Canon.Lemmas.FloerAnalysis.DualCore.Crossing

/-!
# Discs and annuli in a solid torus

The solid torus of the points `(x, u)` of `ℂ × S¹` with `‖x‖ ≤ 1` has the core `x = 0`.  Its flat
discs meet the annulus from the core to a parallel in radii, so that the core is dual to each
meridian.

## Main definitions

* `FloerAnalysis.DualCore.disc`: the flat discs.
* `FloerAnalysis.DualCore.coreAnnulus`: the annulus from the core to a parallel.
* `FloerAnalysis.DualCore.annulus`: the annulus over a curve on the torus.

## Main results

* `FloerAnalysis.DualCore.frontier_solidTorus`, `FloerAnalysis.DualCore.mem_frontier_bulge` and
  `FloerAnalysis.DualCore.mem_frontier_shell`: the boundaries of the solid torus, of the solid torus
  with a bulge and of a shell.
* `FloerAnalysis.DualCore.exists_core`: the disc and the annulus of the core.
-/

open Set Filter Topology Metric Manifold3
open scoped Real

noncomputable section

namespace FloerAnalysis.DualCore

/-- Close angles with one exponential are equal. -/
theorem eq_of_exp_eq {s t : ℝ} (hs : |s - t| ≤ 2) (h : Circle.exp s = Circle.exp t) : s = t := by
  obtain ⟨m, rfl⟩ := Circle.exp_eq_exp.1 h
  obtain ⟨h1, h2⟩ := abs_le.1 hs
  have h3 : (m : ℝ) < 1 := by nlinarith [Real.two_le_pi]
  have h4 : (-1 : ℝ) < m := by nlinarith [Real.two_le_pi]
  have h3' : m < 1 := by exact_mod_cast h3
  have h4' : -1 < m := by exact_mod_cast h4
  obtain rfl : m = 0 := by omega
  simp

/-- The flat disc of the solid torus at the level `c`. -/
def disc (c : Circle) (z : closedBall (0 : ℂ) 1) : ℂ × Circle := ((z : ℂ), c)

/-- The annulus from the core of the solid torus to a parallel. -/
def coreAnnulus (p : unitInterval × Circle) : ℂ × Circle := (((p.1 : ℝ) : ℂ), p.2)

/-- The annulus over the curve `(a, b)` on the torus, from half the radius to the torus. -/
def annulus (a b : Circle → Circle) (p : unitInterval × Circle) : ℂ × Circle :=
  (((1 + (p.1 : ℝ)) / 2 : ℝ) * (a p.2 : ℂ), b p.2)

/-- The flat discs are embedded. -/
theorem isEmbedding_disc (c : Circle) : IsEmbedding (disc c) :=
  (isEmbedding_prodMkLeft c).comp IsEmbedding.subtypeVal

/-- The annulus to a parallel is embedded. -/
theorem isEmbedding_coreAnnulus : IsEmbedding coreAnnulus :=
  (Complex.isometry_ofReal.isEmbedding.comp IsEmbedding.subtypeVal).prodMap IsEmbedding.id

/-- The distance of a point of the annulus from the core. -/
theorem norm_annulus (a b : Circle → Circle) (p : unitInterval × Circle) :
    ‖(annulus a b p).1‖ = (1 + (p.1 : ℝ)) / 2 := by
  have := p.1.2.1
  rw [annulus, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by linarith)]

/-- The annulus over a simple closed curve is embedded. -/
theorem isEmbedding_annulus {a b : Circle → Circle} (ha : Continuous a) (hb : Continuous b)
    (h : ∀ u w, a u = a w → b u = b w → u = w) : IsEmbedding (annulus a b) := by
  have hc : Continuous (annulus a b) := by
    unfold annulus
    fun_prop
  refine (hc.isClosedEmbedding ?_).isEmbedding
  rintro ⟨r, u⟩ ⟨s, w⟩ e
  have hn := congrArg (fun x : ℂ × Circle => ‖x.1‖) e
  simp only [norm_annulus] at hn
  obtain rfl : r = s := Subtype.ext (by linarith)
  have hr := r.2.1
  have h1 : (((1 + (r : ℝ)) / 2 : ℝ) : ℂ) * (a u : ℂ) = ((1 + (r : ℝ)) / 2 : ℝ) * (a w : ℂ) :=
    congrArg Prod.fst e
  rw [h u w (Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by linarith)) h1))
    (congrArg Prod.snd e)]

/-- The boundary of the solid torus is the torus. -/
theorem frontier_solidTorus : frontier {x : ℂ × Circle | ‖x.1‖ ≤ 1} = {x | ‖x.1‖ = 1} := by
  have h : {x : ℂ × Circle | ‖x.1‖ ≤ 1} = closedBall (0 : ℂ) 1 ×ˢ univ := by
    ext x
    simp
  rw [h, frontier_prod_univ_eq, frontier_closedBall _ one_ne_zero]
  ext x
  simp

/-- The solid torus with a bulge around its back half: near the front half of its boundary it is the
solid torus. -/
theorem mem_frontier_bulge {x : ℂ × Circle} (hx : 0 < (x.2 : ℂ).re) :
    x ∈ frontier {x : ℂ × Circle | ‖x.1‖ ≤ 1 ∨ (x.2 : ℂ).re ≤ 0} ↔ ‖x.1‖ = 1 := by
  have ht : IsOpen {x : ℂ × Circle | 0 < (x.2 : ℂ).re} := isOpen_lt continuous_const (by fun_prop)
  have h := frontier_inter_open_inter (s := {x : ℂ × Circle | ‖x.1‖ ≤ 1}) ht
  have h' := frontier_inter_open_inter (s := {x : ℂ × Circle | ‖x.1‖ ≤ 1 ∨ (x.2 : ℂ).re ≤ 0}) ht
  rw [show {x : ℂ × Circle | ‖x.1‖ ≤ 1 ∨ (x.2 : ℂ).re ≤ 0} ∩ {x | 0 < (x.2 : ℂ).re} =
    {x | ‖x.1‖ ≤ 1} ∩ {x | 0 < (x.2 : ℂ).re} from by
      ext x
      simp only [mem_inter_iff, mem_ofPred_eq, and_congr_left_iff]
      exact fun h => or_iff_left (not_le.2 h), h] at h'
  have := Set.ext_iff.1 h' x
  rw [frontier_solidTorus] at this
  simpa [hx] using this.symm

/-- The outer boundary of a shell in the solid torus. -/
theorem mem_frontier_shell {x : ℂ × Circle} (hx : 1 / 2 < ‖x.1‖) :
    x ∈ frontier {x : ℂ × Circle | 1 / 2 ≤ ‖x.1‖ ∧ ‖x.1‖ ≤ 1} ↔ ‖x.1‖ = 1 := by
  have ht : IsOpen {x : ℂ × Circle | 1 / 2 < ‖x.1‖} := isOpen_lt continuous_const (by fun_prop)
  have h := frontier_inter_open_inter (s := {x : ℂ × Circle | ‖x.1‖ ≤ 1}) ht
  have h' := frontier_inter_open_inter (s := {x : ℂ × Circle | 1 / 2 ≤ ‖x.1‖ ∧ ‖x.1‖ ≤ 1}) ht
  rw [show {x : ℂ × Circle | 1 / 2 ≤ ‖x.1‖ ∧ ‖x.1‖ ≤ 1} ∩ {x | 1 / 2 < ‖x.1‖} =
    {x | ‖x.1‖ ≤ 1} ∩ {x | 1 / 2 < ‖x.1‖} from by
      ext x
      simp only [mem_inter_iff, mem_ofPred_eq, and_congr_left_iff]
      exact fun h => and_iff_right h.le, h] at h'
  have := Set.ext_iff.1 h' x
  rw [frontier_solidTorus] at this
  simp only [mem_inter_iff, mem_ofPred_eq, hx, and_true] at this
  exact this.symm

/-- The disc meets the annulus to a parallel in a radius. -/
theorem range_disc_inter_range_coreAnnulus (c : Circle) :
    range (disc c) ∩ range coreAnnulus = range fun r => coreAnnulus (r, c) := by
  refine subset_antisymm ?_ (range_subset_iff.2 fun r => ⟨⟨⟨((r : ℝ) : ℂ), ?_⟩, rfl⟩, _, rfl⟩)
  · rintro _ ⟨⟨z, rfl⟩, ⟨r, u⟩, h⟩
    obtain rfl : u = c := congrArg Prod.snd h
    exact ⟨r, h⟩
  · rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg r.2.1]
    exact r.2.2

/-- The disc meets the annulus over a curve in a radius for each point of the curve at the level of
the disc. -/
theorem annulus_mem_range_disc_iff {a b : Circle → Circle} {c : Circle}
    {p : unitInterval × Circle} : annulus a b p ∈ range (disc c) ↔ b p.2 = c := by
  refine ⟨?_, fun h => ⟨⟨_, mem_closedBall_zero_iff.2 ((norm_annulus a b p).trans_le ?_)⟩,
    Prod.ext rfl h.symm⟩⟩
  · rintro ⟨z, h⟩
    exact (congrArg Prod.snd h).symm
  · linarith [p.1.2.2]

/-- The parallel where the annulus ends. -/
theorem mem_range_coreAnnulus_one {x : ℂ × Circle} :
    (x ∈ range fun u => coreAnnulus (1, u)) ↔ x.1 = 1 :=
  ⟨by rintro ⟨u, rfl⟩; simp [coreAnnulus], fun h => ⟨x.2, Prod.ext (by simp [coreAnnulus, h]) rfl⟩⟩

/-- The meridian of the level `c`. -/
theorem mem_range_meridian {β : Circle → ℂ × Circle} {c : Circle} (h : ∀ u, β u = ((u : ℂ), c))
    {x : ℂ × Circle} : x ∈ range β ↔ ‖x.1‖ = 1 ∧ x.2 = c := by
  refine ⟨?_, fun hx => ⟨⟨x.1, mem_sphere_zero_iff_norm.2 hx.1⟩,
    (h _).trans (Prod.ext rfl hx.2.symm)⟩⟩
  rintro ⟨u, rfl⟩
  rw [h]
  exact ⟨Circle.norm_coe u, rfl⟩

/-- **The core is dual to the meridian**: the disc of the meridian and the annulus to a parallel. -/
theorem exists_core {β : Fin 1 → Circle → ℂ × Circle} (c : Circle)
    (h : ∀ u, β 0 u = ((u : ℂ), c)) :
    ∃ (F : Fin 1 → closedBall (0 : ℂ) 1 → ℂ × Circle) (A : unitInterval × Circle → ℂ × Circle),
      (∀ i, IsEmbedding (F i) ∧ range (F i) ⊆ {x | ‖x.1‖ ≤ 1} ∧
        ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F i z = β i u) ∧
      IsEmbedding A ∧ range A ⊆ {x | ‖x.1‖ ≤ 1} ∧ (range fun u => A (0, u)) = {x | x.1 = 0} ∧
      (range fun u => A (1, u)) ⊆ frontier {x | ‖x.1‖ ≤ 1} ∧
      ∃ i₀ v, (∀ i, i ≠ i₀ → Disjoint (range (F i)) (range A)) ∧
        range (F i₀) ∩ range A = (range fun r => A (r, v)) ∧
        ∃ ch, IsCrossingChart (frontier {x | ‖x.1‖ ≤ 1}) (range (β i₀)) (range fun u => A (1, u))
          (A (1, v)) ch := by
  refine ⟨fun _ => disc c, coreAnnulus, fun i => ⟨isEmbedding_disc c, ?_, fun z u hz => ?_⟩,
    isEmbedding_coreAnnulus, ?_, ?_, ?_, 0, c, fun i hi => absurd (Subsingleton.elim i 0) hi,
    range_disc_inter_range_coreAnnulus c, ?_⟩
  · rintro _ ⟨z, rfl⟩
    exact mem_closedBall_zero_iff.1 z.2
  · rw [Subsingleton.elim i 0, h]
    exact Prod.ext hz rfl
  · rintro _ ⟨p, rfl⟩
    have := p.1.2.2
    simpa [coreAnnulus, abs_of_nonneg p.1.2.1] using this
  · ext x
    exact ⟨by rintro ⟨u, rfl⟩; simp [coreAnnulus],
      fun h => ⟨x.2, Prod.ext (by simpa [coreAnnulus] using h.symm) rfl⟩⟩
  · rw [frontier_solidTorus]
    rintro x hx
    simp [mem_range_coreAnnulus_one.1 hx]
  · have := exists_isCrossingChart (S := frontier {x : ℂ × Circle | ‖x.1‖ ≤ 1}) (A := range (β 0))
      (B := range fun u => coreAnnulus (1, u)) (w := 1) (v := c)
      (fun x _ _ => by rw [frontier_solidTorus]; rfl)
      (Eventually.of_forall fun x hx => by simp [mem_range_meridian h, hx])
      (Eventually.of_forall fun x _ => by rw [mem_range_coreAnnulus_one, Circle.coe_one])
    simpa [coreAnnulus] using this

end FloerAnalysis.DualCore

end
