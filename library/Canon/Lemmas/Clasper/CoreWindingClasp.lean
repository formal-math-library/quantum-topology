/-
The winding function of the core of the standard solid torus along the parallel of the other
solid torus of its edge: the two cores of an edge are clasped.
-/
import Canon.Clasper.Graph
import Canon.Lemmas.Topology.CircleDegree
import Canon.Lemmas.Clasper.CoreLinking
import Canon.Lemmas.Clasper.ClaspSweep
import Canon.Lemmas.Clasper.CoreWinding

/-!
# The winding around a core along the parallel of the clasped solid torus

The two solid tori of an edge of the standard model of a graph clasper are clasped: the winding
function `Clasper.coreWinding` of the core of one of them has degree `-1` along the parallel of
the other, and degree `1` if the band of the edge is turned over.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Clasper

/-- The half turn of the band which turns it over carries the point of the standard solid torus
with the parameters `(arg z⁻¹, 1)` to the image of the point with the parameters `(arg z, 1)`
under the other half turn of the band. -/
theorem stdFlip_true_stdTube_arg_inv (z : Circle) :
    stdFlip true (stdTube (((z⁻¹ : Circle) : ℂ).arg, 1)) =
      stdFlip false (stdTube ((z : ℂ).arg, 1)) := by
  have hz : ((z⁻¹ : Circle) : ℂ) = (starRingEnd ℂ) (z : ℂ) := by
    rw [Circle.coe_inv, Complex.inv_eq_conj (Circle.norm_coe z)]
  rw [stdTube_arg, stdTube_arg, hz, stdFlip_false_apply]
  have h3 : ((starRingEnd ℂ) (z : ℂ) ^ 3).im = -((z : ℂ) ^ 3).im := by
    rw [← map_pow, Complex.conj_im]
  simp only [stdFlip, if_true, h3]
  refine Prod.ext ?_ ?_
  · simp only [Complex.one_im, zero_div, sub_zero, neg_neg]
    ring
  · simp only [Complex.one_re, one_div, Complex.ofReal_add, Complex.ofReal_ofNat,
      Complex.ofReal_inv, map_add, map_one, map_mul, Complex.conj_ofNat, map_inv₀,
      RingHomCompTriple.comp_apply, RingHom.id_apply]

/-- The winding function of the core has degree `-1` along the parallel of the other solid torus
of the edge: the parallel moves through that solid torus to its inner parallel, which the sweep
of the clasp carries to a meridian of the core run backwards. -/
theorem degree_coreWinding_stdFlip_false_parallel (f : C(Circle, Circle))
    (hf : ∀ z : Circle, f z = coreWinding (stdFlip false (stdTube ((z : ℂ).arg, 1)))) :
    Circle.degree f = -1 := by
  -- the family of the parallels of the flipped solid torus
  have hflip : stdFlip false = fun p : ℝ × ℂ => (p.1, (26 / 5 : ℂ) - p.2) :=
    funext stdFlip_false_apply
  have hH1 : Continuous fun q : ℝ × Circle =>
      stdFlip false (stdTube ((q.2 : ℂ).arg, ((1 - 2 * q.1 : ℝ) : ℂ))) := by
    simp only [stdTube_arg, hflip]
    fun_prop
  have hcore1 : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ (z : Circle) (t : ℝ),
      stdFlip false (stdTube ((z : ℂ).arg, ((1 - 2 * u : ℝ) : ℂ))) ≠ stdTube (t, 0) := by
    intro u hu z t
    refine (stdTube_ne_stdFlip_stdTube false t _ (by simp) ?_).symm
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hu.1, hu.2]
  -- the sweep of the clasp
  have hH2 : Continuous fun q : ℝ × Circle => claspSweep (q.1, (q.2 : ℂ)) :=
    continuous_claspSweep.comp (by fun_prop)
  have hcore2 : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ (z : Circle) (t : ℝ),
      claspSweep (u, (z : ℂ)) ≠ stdTube (t, 0) := fun u hu z t =>
    (claspSweep_mem_claspChamber hu (Circle.norm_coe z)).2 t
  -- the winding function along the two ends of the sweep
  let g₁ : C(Circle, Circle) := ⟨fun z => coreWinding (claspSweep (0, (z : ℂ))),
    continuous_coreWinding_comp (continuous_claspSweep.comp (by fun_prop))
      (hcore2 0 ⟨le_rfl, zero_le_one⟩)⟩
  let g₂ : C(Circle, Circle) := ⟨fun z => coreWinding (claspSweep (1, (z : ℂ))),
    continuous_coreWinding_comp (continuous_claspSweep.comp (by fun_prop))
      (hcore2 1 ⟨zero_le_one, le_rfl⟩)⟩
  have e1 : Circle.degree f = Circle.degree g₁ := by
    refine degree_coreWinding_eq_of_family hH1 hcore1 f g₁ (fun z => ?_) (fun z => ?_)
    · rw [hf]
      norm_num
    · show coreWinding (claspSweep (0, (z : ℂ))) = _
      rw [claspSweep_zero (Circle.norm_coe z)]
      norm_num
  have e2 : Circle.degree g₁ = Circle.degree g₂ :=
    degree_coreWinding_eq_of_family hH2 hcore2 g₁ g₂ (fun _ => rfl) (fun _ => rfl)
  -- the meridian
  let inv : C(Circle, Circle) := ⟨fun z : Circle => z ^ (-1 : ℤ), continuous_zpow (-1)⟩
  have hinv : ∀ z : Circle, inv z = z⁻¹ := fun z => zpow_neg_one z
  have e3 : Circle.degree (g₂.comp inv) = 1 := by
    refine degree_coreWinding_meridian one_pos le_rfl _ (fun z => ?_)
    show coreWinding (claspSweep (1, ((inv z : Circle) : ℂ))) = _
    rw [claspSweep_one (Circle.norm_coe _), hinv, Circle.coe_inv, inv_inv, Complex.ofReal_one,
      one_mul]
  have e4 : g₂ = (g₂.comp inv).comp inv := by
    ext z
    simp only [ContinuousMap.comp_apply, hinv, inv_inv]
  rw [e1, e2, e4, Circle.degree_comp, e3, Circle.degree_zpow]
  norm_num

/-- The winding function of the core has degree `-1` along the parallel of the other solid torus
of the edge, and degree `1` if the band of the edge is turned over. -/
theorem degree_coreWinding_stdFlip_parallel (b : Bool) (f : C(Circle, Circle))
    (hf : ∀ z : Circle, f z = coreWinding (stdFlip b (stdTube ((z : ℂ).arg, 1)))) :
    Circle.degree f = if b then 1 else -1 := by
  cases b with
  | false => simpa using degree_coreWinding_stdFlip_false_parallel f hf
  | true =>
    let inv : C(Circle, Circle) := ⟨fun z : Circle => z ^ (-1 : ℤ), continuous_zpow (-1)⟩
    have hinv : ∀ z : Circle, inv z = z⁻¹ := fun z => zpow_neg_one z
    have h0 : Circle.degree (f.comp inv) = -1 := by
      refine degree_coreWinding_stdFlip_false_parallel _ (fun z => ?_)
      rw [ContinuousMap.comp_apply, hf, hinv, stdFlip_true_stdTube_arg_inv]
    have e : f = (f.comp inv).comp inv := by
      ext z
      simp only [ContinuousMap.comp_apply, hinv, inv_inv]
    rw [e, Circle.degree_comp, h0, Circle.degree_zpow]
    norm_num

end Clasper
