/-
A triple diagram of genus one on the torus of two angles.
-/
import Canon.FloerAnalysis.MultiDiagram
import Canon.Lemmas.FloerAnalysis.Diagram.GenusOne
import Canon.Lemmas.FloerAnalysis.Diagram.TorusCircles
import Canon.Lemmas.FloerAnalysis.Triangle.TorusClass
import Canon.Lemmas.FloerAnalysis.Triangle.TorusTripleCurves
import Canon.Lemmas.Surface.TorusType

/-!
# A triple diagram on the torus

The meridian `y = 0`, the longitude `x = 0` and the antidiagonal `x + y = π` of the torus of two
angles, with any basepoint off the three circles and the families in any order.

## Main results

* `FloerAnalysis.TorusTripleDiagram.diagram`: the triple diagram.
* `FloerAnalysis.TorusTripleDiagram.exists_triangleClass`: a triangle that avoids a basepoint.
-/

open scoped Manifold ContDiff Real Topology
open Set HeegaardFloer

noncomputable section

namespace FloerAnalysis.TorusTripleDiagram

open TorusCircles

/-- The three circles of `FloerAnalysis.TorusTriple`, the meridian first. -/
def curve (i : Fin 3) (_ : Fin 1) : Circle → AngleTorus :=
  TorusTriple.curve (Equiv.swap 0 1 i)

/-- The points of the third circle. -/
theorem range_antidiagonalCurve (m : Fin 1) :
    range (curve 2 m) = {q : AngleTorus | q.1 * q.2 = Circle.exp π} := by
  ext q
  refine ⟨fun ⟨u, h⟩ => h ▸ ?_, fun h => ⟨q.1, Prod.ext rfl ?_⟩⟩
  · show u * (Circle.exp π * u⁻¹) = _
    rw [mul_comm u, inv_mul_cancel_right]
  · show Circle.exp π * q.1⁻¹ = q.2
    rw [← (h : q.1 * q.2 = Circle.exp π), mul_inv_cancel_comm]

/-- The torus without the third circle is connected. -/
theorem mem_compl_antidiagonal {p q : AngleTorus} (hp : p.1 * p.2 ≠ Circle.exp π)
    (hq : q.1 * q.2 ≠ Circle.exp π) :
    p ∈ connectedComponentIn (⋃ m, range (curve 2 m))ᶜ q := by
  refine ((isPreconnected_univ.prod (isPreconnected_circle_compl (Circle.exp π))).image
    (fun a : Circle × Circle => AngleTorus.mk a.1 (a.2 * a.1⁻¹))
    (AngleTorus.continuous_mk _root_.continuous_fst
      (_root_.continuous_snd.mul _root_.continuous_fst.inv)).continuousOn
    ).subset_connectedComponentIn ⟨(q.1, q.1 * q.2), ⟨mem_univ _, hq⟩, ?_⟩ ?_
    ⟨(p.1, p.1 * p.2), ⟨mem_univ _, hp⟩, ?_⟩
  · exact Prod.ext rfl (mul_inv_cancel_comm q.1 q.2)
  · rintro _ ⟨a, ⟨-, ha⟩, rfl⟩ h
    obtain ⟨m, hm⟩ := mem_iUnion.1 h
    rw [range_antidiagonalCurve] at hm
    have hm' : a.1 * (a.2 * a.1⁻¹) = Circle.exp π := hm
    rw [mul_comm, inv_mul_cancel_right] at hm'
    exact ha hm'
  · exact Prod.ext rfl (mul_inv_cancel_comm p.1 p.2)

/-- A point of the `i`-th circle satisfies its equation. -/
theorem eq_of_mem_range {i : Fin 3} {m : Fin 1} {q : AngleTorus} (h : q ∈ range (curve i m)) :
    (i = 0 → q.2 = 1) ∧ (i = 1 → q.1 = 1) ∧ (i = 2 → q.1 * q.2 = Circle.exp π) := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · exact (mem_range_meridianCurve (i := m)).1 h
  · exact (mem_range_longitudeCurve (i := m)).1 h
  · exact (range_antidiagonalCurve m ▸ h :)

/-- A point off the three circles is on none of them. -/
theorem notMem_range {p : AngleTorus}
    (hp : p.2 ≠ 1 ∧ p.1 ≠ 1 ∧ p.1 * p.2 ≠ Circle.exp π) (i : Fin 3) (m : Fin 1) :
    p ∉ range (curve i m) := fun h => by
  obtain ⟨h0, h1, h2⟩ := eq_of_mem_range h
  fin_cases i
  · exact hp.1 (h0 rfl)
  · exact hp.2.1 (h1 rfl)
  · exact hp.2.2 (h2 rfl)

/-- The three circles have no common point. -/
theorem no_common_point {i j l : Fin 3} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    {m m' m'' : Fin 1} {q : AngleTorus} (h : q ∈ range (curve i m))
    (h' : q ∈ range (curve j m')) (h'' : q ∈ range (curve l m'')) : False := by
  have e : ∀ k, q ∈ range (TorusTriple.curve (Equiv.swap 0 1 k)) := fun k => by
    obtain rfl | rfl | rfl : k = i ∨ k = j ∨ k = l := by omega
    exacts [h, h', h'']
  exact TorusTriple.notMem_range_curve_two (e 1) (e 0) (e 2)

/-- The triple diagram with the basepoint `p`, its families taken in the order `σ`. -/
abbrev diagram (σ : Equiv.Perm (Fin 3)) (p : AngleTorus)
    (hp : p.2 ≠ 1 ∧ p.1 ≠ 1 ∧ p.1 * p.2 ≠ Circle.exp π) : MultiDiagram 3 where
  two_le := by omega
  genus := 1
  k := 1
  d := 1
  d_add_one := rfl
  d_pos := one_pos
  Surface := AngleTorus
  riemannSurface := { toIsManifold := inferInstance, toT2Space := inferInstance }
  nonemptySurface := ⟨AngleTorus.mk 1 1⟩
  isOfType := Surface.isOfType_torus
  curve := curve ∘ σ
  w := fun _ => p
  curve_isSmoothEmbedding := fun _ _ => TorusTriple.isSmoothEmbedding_curve _
  curve_disjoint := fun _ m m' h => absurd (Subsingleton.elim m m') h
  transverse := fun i j hij m m' s t _ => by
    simp only [Function.comp_apply, curve, TorusTriple.velocity_curve]
    have h := (Equiv.swap (0 : Fin 3) 1).injective.ne (σ.injective.ne hij)
    generalize Equiv.swap (0 : Fin 3) 1 (σ i) = i, Equiv.swap (0 : Fin 3) 1 (σ j) = j at h ⊢
    fin_cases i <;> fin_cases j <;> simp at h <;> simp
  no_triple_point := fun i j l hij hjl hil m m' m'' => by
    refine eq_empty_of_forall_notMem fun q ⟨⟨h, h'⟩, h''⟩ => ?_
    exact no_common_point (σ.injective.ne hij) (σ.injective.ne hjl) (σ.injective.ne hil) h h' h''
  w_injective := fun i j _ => Subsingleton.elim i j
  w_notMem := fun _ i h => by
    obtain ⟨m, hm⟩ := mem_iUnion.1 h
    exact notMem_range hp (σ i) m hm
  component := fun i q hq => by
    refine ⟨0, ?_, fun _ _ => Subsingleton.elim _ _⟩
    revert hq
    show q ∉ ⋃ c, range (curve (σ i) c) →
      p ∈ connectedComponentIn (⋃ c, range (curve (σ i) c))ᶜ q
    generalize σ i = i
    intro hq
    fin_cases i
    · exact mem_compl_meridian hp.1 fun h => hq (mem_meridian.2 h)
    · exact mem_compl_longitude hp.2.1 fun h => hq (mem_longitude.2 h)
    · exact mem_compl_antidiagonal hp.2.2 fun h =>
        hq (mem_iUnion.2 ⟨0, (range_antidiagonalCurve 0).symm ▸ h⟩)

/-- The point outside the triangle that serves as basepoint. -/
def hexagonPoint : AngleTorus := AngleTorus.proj (π * ⟨3 / 2, 1 / 2⟩)

/-- The point inside the triangle. -/
def trianglePoint : AngleTorus := AngleTorus.proj (π * ⟨1 / 4, 1 / 4⟩)

/-- The point inside the other triangle. -/
def secondTrianglePoint : AngleTorus := AngleTorus.proj (π * ⟨7 / 4, 7 / 4⟩)

/-- A point with both angles strictly between `0` and `2π` and their sum not `π` modulo `2π` is on
no circle. -/
theorem proj_spec {z : ℂ} (hx : z.re ∈ Ioo 0 (2 * π)) (hy : z.im ∈ Ioo 0 (2 * π))
    (hne : Circle.exp (z.re + z.im) ≠ Circle.exp π) :
    (AngleTorus.proj z).2 ≠ 1 ∧ (AngleTorus.proj z).1 ≠ 1 ∧
      (AngleTorus.proj z).1 * (AngleTorus.proj z).2 ≠ Circle.exp π := by
  refine ⟨?_, ?_, ?_⟩
  · exact Circle.exp_zero ▸ GenusOneDiagrams.exp_ne_exp hy.1.ne'
      (by rw [sub_zero, abs_of_pos hy.1]; exact hy.2)
  · exact Circle.exp_zero ▸ GenusOneDiagrams.exp_ne_exp hx.1.ne'
      (by rw [sub_zero, abs_of_pos hx.1]; exact hx.2)
  · show Circle.exp z.re * Circle.exp z.im ≠ _
    rw [← Circle.exp_add]
    exact hne

/-- The basepoint is on no circle. -/
theorem hexagonPoint_spec : hexagonPoint.2 ≠ 1 ∧ hexagonPoint.1 ≠ 1 ∧
    hexagonPoint.1 * hexagonPoint.2 ≠ Circle.exp π := by
  have := Real.pi_pos
  refine proj_spec ?_ ?_ (GenusOneDiagrams.exp_ne_exp ?_ ?_) <;> simp [abs_lt] <;> try constructor
  all_goals linarith

/-- The point inside the triangle is on no circle. -/
theorem trianglePoint_spec : trianglePoint.2 ≠ 1 ∧ trianglePoint.1 ≠ 1 ∧
    trianglePoint.1 * trianglePoint.2 ≠ Circle.exp π := by
  have := Real.pi_pos
  refine proj_spec ?_ ?_ (GenusOneDiagrams.exp_ne_exp ?_ ?_) <;> simp [abs_lt] <;> try constructor
  all_goals linarith

/-- The point inside the other triangle is on no circle. -/
theorem secondTrianglePoint_spec : secondTrianglePoint.2 ≠ 1 ∧ secondTrianglePoint.1 ≠ 1 ∧
    secondTrianglePoint.1 * secondTrianglePoint.2 ≠ Circle.exp π := by
  have := Real.pi_pos
  refine proj_spec ?_ ?_ ?_ <;> try (simp; constructor <;> linarith)
  rw [show (π * ⟨7 / 4, 7 / 4⟩ : ℂ).re + (π * ⟨7 / 4, 7 / 4⟩ : ℂ).im = 3 * π / 2 + 2 * π by
    simp; ring, Circle.exp_add, Circle.exp_two_pi, mul_one]
  exact GenusOneDiagrams.exp_ne_exp (by linarith) (by rw [abs_lt]; constructor <;> linarith)

/-- The triangle does not reach the other one. -/
theorem isTriangleMultiplicity_secondTrianglePoint :
    IsTriangleMultiplicity secondTrianglePoint TorusTriangle.triangleClass 0 := by
  have hπ := Real.pi_pos
  refine ⟨_, TorusTriangle.isWhitneyTriangle_torusDisk, rfl,
    TorusTriangle.hasMultiplicity_torusSym_iff.2 ⟨∅, fun _ => 0, fun z hz => ?_, by simp, by simp⟩⟩
  simp only [Finset.notMem_empty, iff_false]
  rintro ⟨p, rfl, k, hk⟩
  rw [TorusTriangle.diskExtension_torusDisk hz] at hk
  obtain ⟨⟨r0, r1⟩, i0, i1⟩ := TorusTriangle.triangleMap_mem hz
  have e : diskExtension PlaneTriangle.triangleDisk z = PlaneTriangle.triangleMap z := dif_pos hz
  rw [e] at hk
  have := congrArg Complex.re (mul_left_cancel₀ (by exact_mod_cast hπ.ne')
    (TorusTriangle.eq_of_proj_eq (by rw [abs_lt]; constructor <;> simp <;> nlinarith)
      (by rw [abs_lt]; constructor <;> simp <;> nlinarith) hk))
  simp at this
  linarith

/-- The diagram with the basepoint outside the triangle. -/
abbrev hexagonDiagram (σ : Equiv.Perm (Fin 3)) : MultiDiagram 3 :=
  diagram σ hexagonPoint hexagonPoint_spec

/-- The three circles are those of the triangle on the torus. -/
theorem range_comp_curve : range ∘ curve 0 = TriangleModel.single TorusTriangle.meridian ∧
    range ∘ curve 1 = TriangleModel.single TorusTriangle.longitude ∧
      range ∘ curve 2 = TriangleModel.single TorusTriangle.antidiagonal :=
  ⟨funext fun m => Set.ext fun _ => mem_range_meridianCurve (i := m),
    funext fun m => Set.ext fun _ => mem_range_longitudeCurve (i := m),
    funext range_antidiagonalCurve⟩

/-- The triangle connects common points of the three tori, avoids the basepoint and has
multiplicity one inside. -/
theorem exists_triangleClass {a b c : Fin 1 → Set AngleTorus} (ha : a = range ∘ curve 0)
    (hb : b = range ∘ curve 1) (hc : c = range ∘ curve 2) :
    ∃ (x : ↥(torus a ∩ torus b)) (y : ↥(torus b ∩ torus c)) (v : ↥(torus a ∩ torus c))
      (ψ : TriangleClass (torus a) (torus b) (torus c) x.1 y.1 v.1),
      IsWFreeTriangle (fun _ : Fin 1 => hexagonPoint) ψ ∧
        (∀ m, IsTriangleMultiplicity trianglePoint ψ m ↔ m = 1) ∧
        IsTriangleMultiplicity secondTrianglePoint ψ 0 := by
  obtain ⟨ea, eb, ec⟩ := range_comp_curve
  rw [ea] at ha
  rw [eb] at hb
  rw [ec] at hc
  subst ha hb hc
  obtain ⟨hx, hy, hv, hA, hB, hC⟩ := TorusTriangle.isWhitneyTriangle_torusDisk
  have hI : ‖Complex.I‖ = 1 := Complex.norm_I
  let p : Metric.closedBall (0 : ℂ) 1 := ⟨-Complex.I, by simp⟩
  let q : Metric.closedBall (0 : ℂ) 1 := ⟨-1, by simp⟩
  let r : Metric.closedBall (0 : ℂ) 1 := ⟨Complex.I, by simp⟩
  exact ⟨⟨_, (hx p rfl).subst (hA p (by simp [p]) (by simp [p])),
      (hx p rfl).subst (hB p (by simp [p]) (by simp [p]) (by simp [p]))⟩,
    ⟨_, (hy q rfl).subst (hB q (by simp [q]) (by simp [q]) (by simp [q])),
      (hy q rfl).subst (hC q (by simp [q]) (by simp [q]) (by simp [q]))⟩,
    ⟨_, (hv r rfl).subst (hA r (by simp [r]) (by simp [r])),
      (hv r rfl).subst (hC r (by simp [r]) (by simp [r]) (by simp [r]))⟩,
    TorusTriangle.triangleClass, fun _ _ => TorusTriangle.isTriangleMultiplicity_outside,
    fun _ => TorusTriangle.isTriangleMultiplicity_inside,
    isTriangleMultiplicity_secondTrianglePoint⟩

end FloerAnalysis.TorusTripleDiagram

end
