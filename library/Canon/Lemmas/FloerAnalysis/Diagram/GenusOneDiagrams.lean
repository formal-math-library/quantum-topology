/-
Admissible and inadmissible pointed diagrams of genus one on the torus of two angles.
-/
import Canon.FloerAnalysis.Diagram
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.FloerAnalysis.Diagram.TorusBigon
import Canon.Lemmas.FloerAnalysis.Diagram.TorusCircles
import Canon.Lemmas.FloerAnalysis.Diagram.TorusCross
import Canon.Lemmas.FloerAnalysis.Diagram.GenusOneDiagrams.Basic

/-!
# Genus one pointed diagrams

Diagrams with one circle of each family on the torus.  Nothing here mentions moves.

* `FloerAnalysis.GenusOneDiagrams.crossDiagram a`: a meridian and the longitude at the angle `a`.
* `FloerAnalysis.GenusOneDiagrams.parallelDiagram`: two longitudes, not admissible;
  `FloerAnalysis.GenusOneDiagrams.bigonDiagram`: two bigons without basepoint, admissible.
-/

open scoped Manifold ContDiff Real Topology
open Set HeegaardFloer

namespace FloerAnalysis.GenusOneDiagrams

open TorusCircles TorusCross

/-- The crossed diagram is admissible. -/
theorem isAdmissible_crossDiagram (a : ℝ) (ha : Circle.exp a ≠ 1) :
    (crossDiagram a ha).IsAdmissible :=
  isAdmissibleDiagram_cross (w := AngleTorus.mk 1 (Circle.exp (-(π / 2)))) (fun h => ha h.symm)
    (fun h => by
      have h' := congrArg (fun u : Circle => (u : ℂ).im) h
      simp [AngleTorus.mk, Circle.coe_exp] at h')
    ⟨0, rfl⟩

/-- The angle `3π/4` is not `0`. -/
theorem exp_three_quarters_ne_one : Circle.exp (3 * π / 4) ≠ 1 :=
  Circle.exp_zero ▸ exp_ne_exp ((div_pos (mul_pos zero_lt_three Real.pi_pos) zero_lt_four).ne')
    (by rw [sub_zero, abs_of_pos (by positivity)]; linarith [Real.pi_pos])

/-- The point `(π / 2, 0)` as a basepoint off the two longitudes at `0` and `π`. -/
theorem secondPoint_ne {x : ℝ} (h : π / 2 ≠ x) (h' : |π / 2 - x| < 2 * π) :
    secondPoint.1 ≠ Circle.exp x :=
  exp_ne_exp h h'

/-- The first angle of `(π / 2, 0)` is not `0`. -/
theorem secondPoint_ne_one : secondPoint.1 ≠ 1 :=
  Circle.exp_zero ▸ secondPoint_ne ((div_pos Real.pi_pos zero_lt_two).ne')
    (by rw [sub_zero, abs_of_pos (by positivity)]; linarith [Real.pi_pos])

/-- The first angle of `(π / 2, 0)` is not `π`. -/
theorem secondPoint_ne_exp_pi : secondPoint.1 ≠ Circle.exp π :=
  secondPoint_ne ((half_lt_self Real.pi_pos).ne)
    (by rw [abs_of_neg (sub_neg.2 (half_lt_self Real.pi_pos))]; linarith [Real.pi_pos])

/-- The two longitudes at `0` and `π` with the basepoint `(π / 2, 0)`: a diagram of `S² × S¹`
with an annulus without basepoint. -/
noncomputable abbrev parallelDiagram : PointedDiagram where
  genus := 1
  k := 1
  d := 1
  d_add_one := rfl
  d_pos := one_pos
  Surface := AngleTorus
  riemannSurface := riemannSurface_angleTorus
  nonemptySurface := ⟨AngleTorus.mk 1 1⟩
  isOfType := Surface.isOfType_torus
  lower := longitudeCurve 1
  upper := longitudeCurve (Circle.exp π)
  w := fun _ => secondPoint
  lower_isSmoothEmbedding := isSmoothEmbedding_longitudeCurve _
  upper_isSmoothEmbedding := isSmoothEmbedding_longitudeCurve _
  lower_disjoint := fun i j h => absurd (Subsingleton.elim i j) h
  upper_disjoint := fun i j h => absurd (Subsingleton.elim i j) h
  transverse := fun _ _ _ _ h => absurd (congrArg Prod.fst h).symm exp_pi_ne_one
  w_injective := fun i j _ => Subsingleton.elim i j
  w_notMem := fun _ h => h.elim (fun h => secondPoint_ne_one (mem_longitude.1 h))
    (fun h => secondPoint_ne_exp_pi (mem_longitude.1 h))
  lower_component := fun _ hp => ⟨0, mem_compl_longitude (p := secondPoint) secondPoint_ne_one
    (fun h => hp (mem_longitude.2 h)), fun _ _ => Subsingleton.elim _ _⟩
  upper_component := fun _ hp => ⟨0, mem_compl_longitude (p := secondPoint) secondPoint_ne_exp_pi
    (fun h => hp (mem_longitude.2 h)), fun _ _ => Subsingleton.elim _ _⟩

/-- The basepoint `(π / 2, 0)` lies off the circle `x = sin y`. -/
theorem secondPoint_notMem_upper :
    secondPoint ∉ Manifold3.circleSet TorusBigon.upperCurve := fun h => by
  have h' := TorusBigon.mem_circleSet_upper.1 h
  simp only [TorusBigon.angle, TorusBigon.height, secondPoint, AngleTorus.mk] at h'
  rw [Circle.arg_exp (by linarith [Real.pi_pos]) (half_le_self Real.pi_pos.le)] at h'
  simp at h'

/-- The circles `x = 0` and `x = sin y` with the basepoint `(π / 2, 0)`: a diagram of `S² × S¹`
whose two bigons have no basepoint. -/
noncomputable abbrev bigonDiagram : PointedDiagram where
  genus := 1
  k := 1
  d := 1
  d_add_one := rfl
  d_pos := one_pos
  Surface := AngleTorus
  riemannSurface := riemannSurface_angleTorus
  nonemptySurface := ⟨AngleTorus.mk 1 1⟩
  isOfType := Surface.isOfType_torus
  lower := TorusBigon.lowerCurve
  upper := TorusBigon.upperCurve
  w := fun _ => secondPoint
  lower_isSmoothEmbedding := TorusBigon.isSmoothEmbedding_lowerCurve
  upper_isSmoothEmbedding := TorusBigon.isSmoothEmbedding_upperCurve
  lower_disjoint := fun i j h => absurd (Subsingleton.elim i j) h
  upper_disjoint := fun i j h => absurd (Subsingleton.elim i j) h
  transverse := fun i j _ _ h => TorusBigon.velocity_cross i j h
  w_injective := fun i j _ => Subsingleton.elim i j
  w_notMem := fun _ h => h.elim (fun h => secondPoint_ne_one (mem_longitude.1 h))
    secondPoint_notMem_upper
  lower_component := fun p hp => ⟨0, mem_compl_longitude (p := secondPoint) secondPoint_ne_one
    (fun h => hp (mem_longitude.2 h)), fun _ _ => Subsingleton.elim _ _⟩
  upper_component := fun p hp => by
    refine ⟨0, ?_, fun _ _ => Subsingleton.elim _ _⟩
    show secondPoint ∈ connectedComponentIn (Manifold3.circleSet TorusBigon.upperCurve)ᶜ p
    rw [connectedComponentIn_eq (TorusBigon.basepoint_mem_compl_upper hp),
      ← connectedComponentIn_eq (TorusBigon.basepoint_mem_compl_upper secondPoint_notMem_upper)]
    exact mem_connectedComponentIn secondPoint_notMem_upper

/-- The diagram with two bigons is admissible: its basepoint shares its region with `(π, 0)`. -/
theorem isAdmissible_bigonDiagram : bigonDiagram.IsAdmissible := by
  intro φ hφ hpos
  refine TorusBigon.isAdmissibleDiagram φ ⟨hφ.1, ?_, hφ.2.2⟩ hpos
  rintro _ rfl
  rw [← hφ.2.1 secondPoint ⟨0, rfl⟩]
  have hc : Continuous fun x : ℝ => AngleTorus.mk (Circle.exp x) 1 :=
    AngleTorus.continuous_mk Circle.exp.continuous continuous_const
  have hsub : (fun x : ℝ => AngleTorus.mk (Circle.exp x) 1) '' Icc (π / 2) π ⊆
      univ \ (Manifold3.circleSet TorusBigon.lowerCurve ∪
        Manifold3.circleSet TorusBigon.upperCurve) := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨trivial, ?_⟩
    rw [mem_union, TorusBigon.mem_circleSet_lower, TorusBigon.mem_circleSet_upper]
    simp only [TorusBigon.angle, TorusBigon.height, AngleTorus.mk]
    rw [Circle.arg_exp (by linarith [hx.1, Real.pi_pos]) hx.2]
    simp only [Circle.coe_one, Complex.one_im]
    rintro (h | h) <;> exact hx.1.not_gt (h.trans_lt (div_pos Real.pi_pos zero_lt_two))
  refine hφ.1 secondPoint (hsub ⟨π / 2, ⟨le_rfl, half_le_self Real.pi_pos.le⟩, rfl⟩) _ ?_
  exact (isPreconnected_Icc.image _ hc.continuousOn).subset_connectedComponentIn
    ⟨π / 2, ⟨le_rfl, half_le_self Real.pi_pos.le⟩, rfl⟩ hsub
    ⟨π, ⟨half_le_self Real.pi_pos.le, le_rfl⟩, rfl⟩

/-- The diagram with two parallel circles is not admissible. -/
theorem not_isAdmissible_parallelDiagram : ¬ parallelDiagram.IsAdmissible := fun h => by
  refine TorusCircles.not_isAdmissibleDiagram ?_
  simpa [PointedDiagram.IsAdmissible, secondPoint] using h

end FloerAnalysis.GenusOneDiagrams
