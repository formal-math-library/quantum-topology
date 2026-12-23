/-
A half twist of the Riemann sphere that moves a circle of each family of a diagram.
-/
import Canon.Lemmas.FloerApplications.Signs.Marked.DiffeotopyOrientation
import Canon.Lemmas.FloerAnalysis.Diagram.SphereHalfTwist

/-!
# A diffeomorphism of diagrams that no other move replaces

On the sphere with the basepoints `0`, `1`, `5` and the further point `∞` take two circles about
`0` in each family, of radii `1 / 4` and `3` and of radii `1 / 8` and `4`.  The half twist that
exchanges `0` and `1` carries this diagram to one whose small circles lie about `1`.  Only the
identity is a biholomorphism that keeps the marked points, and a circle that does not go round `0`
does not become one that does, so the two diagrams are not isotopic; as both families change, they
do not differ by a handleslide either.

## Main definitions and results

* `FloerAnalysis.SphereHalfTwist.coaxialDiagram`, `movedDiagram`: the two diagrams.
* `FloerAnalysis.SphereHalfTwist.areDiffeomorphic_movedDiagram`: the half twist carries the second
  to the first.
* `FloerAnalysis.SphereHalfTwist.not_isIsotopic_movedDiagram`, `not_isHandleslide_movedDiagram`:
  no isotopy and no handleslide does so.
-/

open Set
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.SphereHalfTwist

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

open PlaneCircles SphereDiagrams PointedDiagram

/-- Genus zero, three basepoints: lower circles of radii `1 / 4` and `3`, upper circles of radii
`1 / 8` and `4`, all about `0`. -/
abbrev coaxialDiagram : PointedDiagram where
  genus := 0
  k := 3
  d := 2
  d_add_one := rfl
  d_pos := Nat.two_pos
  Surface := OnePoint ℂ
  isOfType := Surface.isOfType_onePoint_complex
  lower := ![planeCircle 0 (1 / 4), planeCircle 0 3]
  upper := ![planeCircle 0 (1 / 8), planeCircle 0 4]
  w m := (threePoints m : OnePoint ℂ)
  lower_isSmoothEmbedding := isSmoothEmbedding_pair (by norm_num) (by norm_num)
  upper_isSmoothEmbedding := isSmoothEmbedding_pair (by norm_num) (by norm_num)
  lower_disjoint := nestedDiagram.lower_disjoint
  upper_disjoint := pairwise_disjoint_pair (by norm_num) (by norm_num) fun z a b => by
    simp only [sub_zero] at a b
    linarith
  transverse i j := by
    fin_cases i <;> fin_cases j <;>
      exact velocity_independent (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  w_injective := injective_threePoints
  w_notMem := threePoints_notMem (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    fun m => by fin_cases m <;> norm_num [threePoints]
  lower_component := nestedDiagram.lower_component
  upper_component := existsUnique_component_concentric (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- The same with the small circle of each family about `1`. -/
abbrev movedDiagram : PointedDiagram where
  genus := 0
  k := 3
  d := 2
  d_add_one := rfl
  d_pos := Nat.two_pos
  Surface := OnePoint ℂ
  isOfType := Surface.isOfType_onePoint_complex
  lower := ![planeCircle 1 (1 / 4), planeCircle 0 3]
  upper := ![planeCircle 1 (1 / 8), planeCircle 0 4]
  w m := (threePoints m : OnePoint ℂ)
  lower_isSmoothEmbedding := isSmoothEmbedding_pair (by norm_num) (by norm_num)
  upper_isSmoothEmbedding := isSmoothEmbedding_pair (by norm_num) (by norm_num)
  lower_disjoint := twistedDiagram.lower_disjoint
  upper_disjoint := pairwise_disjoint_pair (by norm_num) (by norm_num) fun z a b => by
    have := norm_sub_norm_le z 1
    rw [norm_one] at this
    simp only [sub_zero] at b
    linarith
  transverse i j := by
    fin_cases i <;> fin_cases j <;>
      exact velocity_independent (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  w_injective := injective_threePoints
  w_notMem := threePoints_notMem (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    fun m => by fin_cases m <;> norm_num [threePoints]
  lower_component := twistedDiagram.lower_component
  upper_component := existsUnique_component_shifted (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- The half twist carries a small circle about `1` to one about `0` and keeps a large one. -/
theorem range_halfTwist_pair {r R : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 4) (hR : 2 ≤ R) (i : Fin 2) :
    range (halfTwist ∘ ![planeCircle 1 r, planeCircle 0 R] i) =
      range (![planeCircle 0 r, planeCircle 0 R] i) := by
  fin_cases i
  · exact (range_halfTwist_comp_of_near hr (by norm_num; linarith)).trans (by rw [sub_self]; rfl)
  · exact congrArg range (halfTwist_comp_of_far hR)

/-- The half twist is a diffeomorphism of the two diagrams. -/
theorem areDiffeomorphic_movedDiagram :
    AreDiffeomorphic movedDiagram {OnePoint.infty} coaxialDiagram {OnePoint.infty} := by
  refine ⟨halfTwist, ⟨FarFloer.Signs.isOrientationPreservingOn_of_diffeotopy sphereTurn
    contMDiff_sphereTurn sphereTurn_zero _,
    congrArg range (funext (range_halfTwist_pair (by norm_num) (by norm_num) (by norm_num))),
    congrArg range (funext (range_halfTwist_pair (by norm_num) (by norm_num) (by norm_num))), ?_⟩,
    image_singleton⟩
  rw [← range_comp]
  exact (congrArg range (funext halfTwist_threePoints)).trans
    ((Equiv.swap (0 : Fin 3) 1).surjective.range_comp coaxialDiagram.w)

/-- No isotopy leads from one diagram to the other: the small circle about `1` does not go round
`0`, and the circles of `coaxialDiagram` do. -/
theorem not_isIsotopic_movedDiagram :
    ¬ IsIsotopic movedDiagram {OnePoint.infty} coaxialDiagram {OnePoint.infty} := by
  rintro ⟨e, hw, hz, ⟨F, hF, h0, h1, ht⟩, -⟩
  have he : (e : OnePoint ℂ → OnePoint ℂ) = id := funext (eq_self_of_threePoints e hw hz)
  obtain ⟨i, hi⟩ := (h0.symm ▸ mem_range_self (0 : Fin 2) :
    range (e ∘ movedDiagram.lower 0) ∈ range fun i => range fun u => F i (0, u))
  obtain ⟨j, hj⟩ := (h1 ▸ mem_range_self i :
    range (fun u => F i (1, u)) ∈ range (range ∘ coaxialDiagram.lower))
  rw [he] at hi
  have key : ∀ R : ℝ, 0 < R → range (planeCircle 0 R) = range (fun u => F i (1, u)) → False :=
    fun R hR h => false_of_family (a := 0) (c := 1) (c' := 0) (r := 1 / 4) (R := R) (by norm_num)
      (by norm_num) (by simpa using hR)
      (F := fun p : unitInterval × Circle => F i ((p.1 : ℝ), p.2))
      ((hF i).continuous.comp (by fun_prop))
      (fun p hp => disjoint_left.1 ((ht _ p.1.2).1 i).2 (mem_range_self p.2)
        (hp.imp (fun h => ⟨0, h.symm⟩) id))
      hi ((ht 0 (by norm_num)).1 i).1.isEmbedding h.symm ((ht 1 (by norm_num)).1 i).1.isEmbedding
  fin_cases j
  · exact key (1 / 4) (by norm_num) hj
  · exact key 3 (by norm_num) hj

/-- Both families of circles change, so the diagrams do not differ by a handleslide. -/
theorem not_isHandleslide_movedDiagram :
    ¬ IsHandleslide movedDiagram {OnePoint.infty} coaxialDiagram {OnePoint.infty} := by
  rintro ⟨e, hw, hz, h⟩
  have he : (e : OnePoint ℂ → OnePoint ℂ) = id := funext (eq_self_of_threePoints e hw hz)
  have key : ∀ {r R : ℝ}, 0 < r → 1 + r < R →
      range (fun i => range (e ∘ ![planeCircle 1 r, planeCircle 0 R] i)) ≠
        range (range ∘ ![planeCircle 0 r, planeCircle 0 R]) := fun {r R} hr hR h => by
    obtain ⟨j, hj⟩ := (h ▸ mem_range_self (0 : Fin 2) :
      range (e ∘ planeCircle 1 r) ∈ range (range ∘ ![planeCircle 0 r, planeCircle 0 R]))
    have hmem : ((1 + r : ℝ) : ℂ) ∈ {z : ℂ | (z : OnePoint ℂ) ∈ range (e ∘ planeCircle 1 r)} := by
      rw [he]
      exact (coe_mem_range_planeCircle hr).2 (by simp [abs_of_pos hr])
    rw [← hj] at hmem
    have hn : ‖((1 + r : ℝ) : ℂ)‖ = 1 + r := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    fin_cases j
    · have := (coe_mem_range_planeCircle hr).1 hmem
      rw [sub_zero, hn] at this
      linarith
    · have := (coe_mem_range_planeCircle (by linarith)).1 hmem
      rw [sub_zero, hn] at this
      linarith
  rcases h with ⟨h, -⟩ | ⟨h, -⟩
  · exact key (by norm_num) (by norm_num) h
  · exact key (by norm_num) (by norm_num) h

end FloerAnalysis.SphereHalfTwist

end
