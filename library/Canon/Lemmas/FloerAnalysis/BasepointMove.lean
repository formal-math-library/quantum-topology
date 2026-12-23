/-
Two standard diagrams of the three-sphere that differ in the basepoint alone.
-/
import Canon.HeegaardFloer.Holomorphic.AnalyticDiagram
import Canon.Lemmas.FloerAnalysis.Diagram.TorusData
import Canon.Lemmas.HeegaardFloer.CliffordData
import Canon.Lemmas.Manifold.SphereIsometry
import Mathlib.Tactic

/-!
# Moving the basepoint of the standard diagram

The complement of the circles in the standard diagram of genus one is connected, so the basepoint
may be put anywhere off the circles.

## Main results

* `Manifold3.IsPointedHeegaardDiagram.move_basepoint`: with one basepoint, any point of the
  surface off the circles may serve as the basepoint.
* `FloerAnalysis.exists_map_moving_lower_circle`: a diffeomorphism that keeps all but the lower
  circle of a diagram of the three-sphere.
* `FloerAnalysis.exists_diagrams_ne_basepoint`: two diagrams of the three-sphere with one surface,
  the same handlebodies and circles and different basepoints.
-/

namespace Manifold3

open Set

/-- With one basepoint, any point of the surface off the circles may serve as the basepoint. -/
theorem IsPointedHeegaardDiagram.move_basepoint {M : Type*} [TopologicalSpace M] [T2Space M]
    {g : ℕ} {H₁ H₂ : Set M} {α β : Fin (g + 1 - 1) → Circle → M} {w w' : Fin 1 → M}
    (h : IsPointedHeegaardDiagram g 1 H₁ H₂ α β w)
    (hw' : w' 0 ∈ (H₁ ∩ H₂) \ (circleSet α ∪ circleSet β)) :
    IsPointedHeegaardDiagram g 1 H₁ H₂ α β w' := by
  have key : ∀ {A : Set M}, w' 0 ∈ A →
      (∀ x ∈ A, ∃! i, w i ∈ connectedComponentIn A x) →
      ∀ x ∈ A, ∃! i, w' i ∈ connectedComponentIn A x := by
    intro A hA hw x hx
    obtain ⟨i, hi, -⟩ := hw x hx
    obtain ⟨j, hj, -⟩ := hw _ hA
    obtain rfl : j = i := Subsingleton.elim j i
    refine ⟨0, ?_, fun i _ => Subsingleton.elim i 0⟩
    rw [connectedComponentIn_eq hi, ← connectedComponentIn_eq hj]
    exact mem_connectedComponentIn hA
  exact { h with
    basepoint_injective := Function.injective_of_subsingleton _
    basepoint_mem := fun i => by rw [Subsingleton.elim i 0]; exact hw'
    lower_component := key ⟨hw'.1, fun h' => hw'.2 (Or.inl h')⟩ h.lower_component
    upper_component := key ⟨hw'.1, fun h' => hw'.2 (Or.inr h')⟩ h.upper_component }

end Manifold3

namespace FloerAnalysis

open scoped Manifold ContDiff Real
open Metric HeegaardFloer TorusSphereMaps

/-- The pairs of angles with both cosines above minus one half, as tuples of one point. -/
def awayFromCircles : Set (Fin 1 → AngleTorus) :=
  {p | -(1 / 2) < ((p 0).1 : ℂ).re ∧ -(1 / 2) < ((p 0).2 : ℂ).re}

/-- A cosine of minus one half or more is not that of the angle `π`. -/
theorem ne_exp_pi {u : Circle} (hu : -(1 / 2) ≤ (u : ℂ).re) : u ≠ Circle.exp π := by
  rintro rfl
  rw [TorusData.coe_exp_pi] at hu
  norm_num at hu

/-- A point away from the circles, with its neighbourhood and the flat metric, gives data whose
open set has closure off the two tori. -/
theorem data_awayFromCircles {y : AngleTorus} (hy : (fun _ => y) ∈ awayFromCircles) :
    (∃ J, IsNearlySymmetric (Set.range ∘ lowerCircle) (Set.range ∘ upperCircle) {y}
      ((SymmetricProductSpace.mk : (Fin 1 → AngleTorus) → SymmetricProductSpace AngleTorus 1) ''
        awayFromCircles) AngleTorus.flatMetric J) ∧
    MeetsEveryRegion (Set.range ∘ lowerCircle) (Set.range ∘ upperCircle) {y} ∧
    Disjoint
      (closure ((SymmetricProductSpace.mk :
        (Fin 1 → AngleTorus) → SymmetricProductSpace AngleTorus 1) '' awayFromCircles))
      (torus (Set.range ∘ lowerCircle) ∪ torus (Set.range ∘ upperCircle)) :=
  have hc₁ : Continuous fun p : Fin 1 → AngleTorus => ((p 0).1 : ℂ).re :=
    Complex.continuous_re.comp
      (continuous_subtype_val.comp (AngleTorus.continuous_fst.comp (continuous_apply 0)))
  have hc₂ : Continuous fun p : Fin 1 → AngleTorus => ((p 0).2 : ℂ).re :=
    Complex.continuous_re.comp
      (continuous_subtype_val.comp (AngleTorus.continuous_snd.comp (continuous_apply 0)))
  TorusData.data_of_subset
    (P := {p | -(1 / 2) ≤ ((p 0).1 : ℂ).re ∧ -(1 / 2) ≤ ((p 0).2 : ℂ).re})
    ((isOpen_lt continuous_const hc₁).inter (isOpen_lt continuous_const hc₂))
    ((isClosed_le continuous_const hc₁).inter (isClosed_le continuous_const hc₂))
    (fun _ hp => ⟨hp.1.le, hp.2.le⟩) hy (fun _ hp => ne_exp_pi hp.1) fun _ hp => ne_exp_pi hp.2

variable {ι : AngleTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {z : AngleTorus}

/-- The standard diagram of the three-sphere with its basepoint put at a point away from the
circles. -/
noncomputable def diagramAt
    (hz : IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) 1 1 H₁ H₂
      (fun i => ι ∘ lowerCircle i) (fun i => ι ∘ upperCircle i) (fun _ => ι z) ι)
    (y : AngleTorus) (hy : (fun _ => y) ∈ awayFromCircles) :
    AnalyticDiagram (Manifold.sphereOrientation 3) where
  genus := 1
  lowerBody := H₁
  upperBody := H₂
  Surface := AngleTorus
  nonemptySurface := ⟨y⟩
  inclusion := ι
  lower := lowerCircle
  upper := upperCircle
  basepoint := y
  isDiagram := { hz with isPointed := hz.isPointed.move_basepoint (by
    have hsc := hz.complexStructure
    refine ⟨hsc.range_eq ▸ Set.mem_range_self _, ?_⟩
    rintro (h | h) <;> obtain ⟨k, u, hu⟩ := Set.mem_iUnion.1 h <;>
      have h' := hsc.isEmbedding.injective hu
    · exact ne_exp_pi hy.2.le (congrArg Prod.snd h').symm
    · exact ne_exp_pi hy.1.le (congrArg Prod.fst h').symm) }
  sphere_eq_const := fun u v hu hv huv _ =>
    have : Nonempty AngleTorus := ⟨y⟩
    sphere_eq_const hu hv huv
  marked := {y}
  nearDiagonal :=
    (SymmetricProductSpace.mk : (Fin 1 → AngleTorus) → SymmetricProductSpace AngleTorus 1) ''
      awayFromCircles
  metric := AngleTorus.flatMetric
  exists_isNearlySymmetric := (data_awayFromCircles hy).1
  meetsEveryRegion := (data_awayFromCircles hy).2.1
  basepoint_mem_marked := rfl
  disjoint_closure := (data_awayFromCircles hy).2.2

/-- Two diagrams of the three-sphere with one surface, the same handlebodies and circles and
different basepoints. -/
theorem exists_diagrams_ne_basepoint :
    ∃ (D D' : AnalyticDiagram (Manifold.sphereOrientation 3)) (h : D.Surface ≃ₜ D'.Surface),
      D.genus = 1 ∧ D'.genus = D.genus ∧ D'.lowerBody = D.lowerBody ∧ D'.upperBody = D.upperBody ∧
      D'.inclusion ∘ h = D.inclusion ∧
      (Set.range fun i => Set.range (D'.inclusion ∘ D'.lower i)) =
        (Set.range fun i => Set.range (D.inclusion ∘ D.lower i)) ∧
      (Set.range fun i => Set.range (D'.inclusion ∘ D'.upper i)) =
        (Set.range fun i => Set.range (D.inclusion ∘ D.upper i)) ∧
      h D.basepoint ≠ D'.basepoint := by
  obtain ⟨ι, H₁, H₂, z, hz⟩ := CliffordData.exists_isComplexHeegaardDiagram
  have h₁ : (fun _ => AngleTorus.mk 1 1) ∈ awayFromCircles := by
    refine ⟨?_, ?_⟩ <;>
    · show -(1 / 2) < ((1 : Circle) : ℂ).re
      norm_num
  have h₂ : (fun _ => AngleTorus.mk 1 (Circle.exp (π / 2))) ∈ awayFromCircles := by
    refine ⟨?_, ?_⟩
    · show -(1 / 2) < ((1 : Circle) : ℂ).re
      norm_num
    · show -(1 / 2) < ((Circle.exp (π / 2) : Circle) : ℂ).re
      simp [Circle.coe_exp]
  refine ⟨diagramAt hz _ h₁, diagramAt hz _ h₂, Homeomorph.refl AngleTorus, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, fun h => ?_⟩
  have h' : (1 : Circle) = Circle.exp (π / 2) := congrArg Prod.snd h
  have h'' := congrArg (fun u : Circle => (u : ℂ).re) h'
  simp [Circle.coe_exp] at h''

/-- The shear `(z₁, z₂) ↦ (z₁, exp (a (Im z₁) i) z₂)` of `ℝ⁴ = ℂ²` depends smoothly on the
point. -/
theorem contDiff_shear (a : ℝ) : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 4) =>
    Manifold.rotLastTwo (Circle.exp (a * x 1)) x := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [Circle.coe_exp, Complex.exp_re, Complex.exp_im] <;> fun_prop

/-- The shear `(z₁, z₂) ↦ (z₁, exp (a (Im z₁) i) z₂)` of the three-sphere, a diffeomorphism that
keeps both moduli. -/
noncomputable def sphereShear (a : ℝ) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  haveI := Manifold.fact_finrank_euclideanSpace_succ 3
  have smooth (b : ℝ) : ContMDiff (𝓡 3) (𝓡 3) ∞
      fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        Manifold.sphereEquiv (Manifold.rotLastTwo (Circle.exp (b * x.1 1))) x :=
    ((contDiff_shear b).contMDiff.comp
      (contMDiff_coe_sphere (n := 3) (E := EuclideanSpace ℝ (Fin 4)) (m := ∞))).codRestrict_sphere _
  have inverse (b c : ℝ) (h : b + c = 0) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      Manifold.sphereEquiv (Manifold.rotLastTwo (Circle.exp (c *
        (Manifold.sphereEquiv (Manifold.rotLastTwo (Circle.exp (b * x.1 1))) x).1 1)))
        (Manifold.sphereEquiv (Manifold.rotLastTwo (Circle.exp (b * x.1 1))) x) = x := by
    refine Subtype.ext ?_
    show Manifold.rotLastTwo (Circle.exp (c * Manifold.rotLastTwo (Circle.exp (b * x.1 1)) x.1 1))
      (Manifold.rotLastTwo (Circle.exp (b * x.1 1)) x.1) = x.1
    rw [Manifold.rotLastTwo_apply_one, ← Manifold.rotLastTwo_mul_apply, ← Circle.exp_add,
      show c * x.1 1 + b * x.1 1 = 0 by rw [← add_mul, add_comm c b, h, zero_mul],
      Circle.exp_zero, Manifold.rotLastTwo_one_apply]
  { toFun := fun x => Manifold.sphereEquiv (Manifold.rotLastTwo (Circle.exp (a * x.1 1))) x
    invFun := fun x => Manifold.sphereEquiv (Manifold.rotLastTwo (Circle.exp (-a * x.1 1))) x
    left_inv := inverse a (-a) (add_neg_cancel a)
    right_inv := inverse (-a) a (neg_add_cancel a)
    contMDiff_toFun := smooth a
    contMDiff_invFun := smooth (-a) }

/-- The image of a set under a bijection is the set when it has the same members. -/
theorem image_eq_of_forall_mem_iff {α : Type*} (e : α ≃ α) {s : Set α}
    (h : ∀ x, e x ∈ s ↔ x ∈ s) : e '' s = s := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [e.injective.mem_set_image, h]

/-- A diagram of the three-sphere and a diffeomorphism of the sphere that preserves the
handlebodies, the surface, the upper circle and the basepoint, but not the lower circle. -/
theorem exists_map_moving_lower_circle :
    ∃ (D : AnalyticDiagram (Manifold.sphereOrientation 3))
      (d : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (h : D.Surface ≃ₜ D.Surface) (i : Fin (D.genus + 1 - 1)) (p : Circle),
      d '' D.lowerBody = D.lowerBody ∧ d '' D.upperBody = D.upperBody ∧
      D.inclusion ∘ h = d ∘ D.inclusion ∧
      (Set.range fun i => d '' Set.range (D.inclusion ∘ D.upper i)) =
        (Set.range fun i => Set.range (D.inclusion ∘ D.upper i)) ∧
      h D.basepoint = D.basepoint ∧ ∀ j, h (D.lower i p) ∉ Set.range (D.lower j) := by
  classical
  obtain ⟨ι, z, hι, hz⟩ := CliffordData.exists_isComplexHeegaardDiagram_coordinates
  have h₁ : (fun _ => AngleTorus.mk 1 1) ∈ awayFromCircles := by
    refine ⟨?_, ?_⟩ <;>
    · show -(1 / 2) < ((1 : Circle) : ℂ).re
      norm_num
  let g : Circle → Circle := fun u => Circle.exp (u : ℂ).im
  have hg : Continuous g :=
    Circle.exp.continuous.comp (Complex.continuous_im.comp continuous_subtype_val)
  let h : AngleTorus ≃ₜ AngleTorus :=
    { toFun := fun q => AngleTorus.mk q.1 (q.2 * g q.1)
      invFun := fun q => AngleTorus.mk q.1 (q.2 * (g q.1)⁻¹)
      left_inv := fun q => Prod.ext rfl (mul_inv_cancel_right q.2 (g q.1))
      right_inv := fun q => Prod.ext rfl (inv_mul_cancel_right q.2 (g q.1))
      continuous_toFun := (AngleTorus.continuous_fst.prodMk
        (AngleTorus.continuous_snd.mul (hg.comp AngleTorus.continuous_fst)) :
          Continuous fun q : AngleTorus => (q.1, q.2 * g q.1))
      continuous_invFun := (AngleTorus.continuous_fst.prodMk
        (AngleTorus.continuous_snd.mul (hg.comp AngleTorus.continuous_fst).inv) :
          Continuous fun q : AngleTorus => (q.1, q.2 * (g q.1)⁻¹)) }
  let e := sphereShear √2
  have he : ∀ q, e (ι q) = ι (h q) := fun q => by
    refine Subtype.ext ?_
    show Manifold.rotLastTwo (Circle.exp (√2 * (ι (AngleTorus.mk q.1 q.2)).1 1))
      (ι (AngleTorus.mk q.1 q.2)).1 = (ι (AngleTorus.mk q.1 (q.2 * g q.1))).1
    have h2 : √2 * ((q.1 : ℂ).im / √2) = (q.1 : ℂ).im :=
      mul_div_cancel₀ _ (by positivity)
    rw [hι, hι]
    ext i
    fin_cases i <;> simp [g, h2, Circle.coe_exp, Complex.exp_re, Complex.exp_im] <;> ring
  have hmem : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (e x).1 0 ^ 2 + (e x).1 1 ^ 2 = x.1 0 ^ 2 + x.1 1 ^ 2 ∧
      (e x).1 2 ^ 2 + (e x).1 3 ^ 2 = x.1 2 ^ 2 + x.1 3 ^ 2 := fun x => by
    have hc := Real.cos_sq_add_sin_sq (√2 * x.1 1)
    show (Manifold.rotLastTwo _ x.1) 0 ^ 2 + (Manifold.rotLastTwo _ x.1) 1 ^ 2 = _ ∧
      (Manifold.rotLastTwo _ x.1) 2 ^ 2 + (Manifold.rotLastTwo _ x.1) 3 ^ 2 = _
    constructor <;> simp [Circle.coe_exp, Complex.exp_re, Complex.exp_im]
    linear_combination (x.1 2 ^ 2 + x.1 3 ^ 2) * hc
  have hup : ∀ u, h (upperCircle 0 u) = upperCircle 0 u := by
    intro u
    refine Prod.ext rfl ?_
    show u * Circle.exp ((Circle.exp π : Circle) : ℂ).im = u
    rw [TorusData.coe_exp_pi]
    simp
  refine ⟨diagramAt hz _ h₁, e, h, (0 : Fin 1), Circle.exp (π / 2), ?_, ?_,
    funext fun q => (he q).symm, ?_, ?_, ?_⟩
  · refine image_eq_of_forall_mem_iff e.toEquiv fun x => ?_
    show (e x).1 0 ^ 2 + (e x).1 1 ^ 2 ≤ (e x).1 2 ^ 2 + (e x).1 3 ^ 2 ↔ _
    rw [(hmem x).1, (hmem x).2]
    rfl
  · refine image_eq_of_forall_mem_iff e.toEquiv fun x => ?_
    show (e x).1 2 ^ 2 + (e x).1 3 ^ 2 ≤ (e x).1 0 ^ 2 + (e x).1 1 ^ 2 ↔ _
    rw [(hmem x).1, (hmem x).2]
    rfl
  · refine congrArg Set.range (funext fun (i : Fin 1) => ?_)
    rw [Subsingleton.elim i 0]
    show e '' Set.range (ι ∘ upperCircle 0) = _
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun u => (he _).trans (congrArg ι (hup u)))
  · refine Prod.ext rfl ?_
    show (1 : Circle) * Circle.exp ((1 : Circle) : ℂ).im = 1
    simp
  · rintro j ⟨u, hu⟩
    have h' : Circle.exp π = Circle.exp π * Circle.exp ((Circle.exp (π / 2) : Circle) : ℂ).im :=
      congrArg Prod.snd hu
    have h'' := congrArg (fun u : Circle => (u : ℂ).im) h'
    simp [Circle.coe_exp] at h''
    have : (0 : ℝ) < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by
      linarith [Real.pi_gt_three])
    simp [Complex.exp_im] at h''
    linarith

end FloerAnalysis
