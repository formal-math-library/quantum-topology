/-
The part of one degree of a map of fields.
-/
import Canon.Lemmas.FieldTheory.BV.EllipticRetraction.LocalParametrix

/-!
# The part of one degree of a map of fields

A proper map of fields has a part of each degree, which is again proper.  A homotopy on a complex
of fields can be replaced by its part of degree `-1`.

## Main definitions

* `BVTheory.degreePartMap`: the part of a map of fields.

## Main results

* `BVTheory.IsProperFieldMap.degreePartMap`: the part is proper.
* `BVTheory.homotopyRemainder_degreePartMap`: the remainder of the part of degree `-1`.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {A Q H : FieldOp E} {d : ℤ}

/-- The components of degree `p` of a map. -/
def componentsOfDegree (E : FieldBundle n M) (p : ℤ) (u : M → Fin E.size → ℝ) :
    M → Fin E.size → ℝ :=
  fun y b => if E.degree b = p then u y b else 0

/-- The part of degree `d` of a map of fields. -/
def degreePartMap (d : ℤ) (A : FieldOp E) : FieldOp E :=
  fun u x a => A (componentsOfDegree E (E.degree a - d) u) x a

theorem contMDiff_componentsOfDegree (p : ℤ) {u : M → Fin E.size → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u) :
    ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ (componentsOfDegree E p u) :=
  contMDiff_pi_space.2 fun b => by
    simp only [componentsOfDegree]
    split_ifs
    exacts [contMDiff_pi_space.1 hu b, contMDiff_const]

theorem componentsOfDegree_projectField (p : ℤ) (u : M → Fin E.size → ℝ) :
    componentsOfDegree E p (E.projectField u) = E.projectField (componentsOfDegree E p u) := by
  funext y b
  simp only [componentsOfDegree, FieldBundle.projectField, Matrix.mulVec, dotProduct]
  split_ifs with h
  · refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : E.degree c = p
    · rw [if_pos hc]
    · rw [if_neg hc, E.proj_eq_zero y b c (by omega), zero_mul, zero_mul]
  · refine (Finset.sum_eq_zero fun c _ => ?_).symm
    split_ifs with hc
    · rw [E.proj_eq_zero y b c (by omega), zero_mul]
    · rw [mul_zero]

theorem componentsOfDegree_eventuallyEq {p : ℤ} {u : M → Fin E.size → ℝ} {x : M}
    (h : u =ᶠ[𝓝 x] 0) : componentsOfDegree E p u =ᶠ[𝓝 x] 0 := by
  filter_upwards [h] with y hy
  funext b
  simp [componentsOfDegree, hy]

/-- **The part of one degree of a proper map is proper.** -/
theorem IsProperFieldMap.degreePartMap (hA : IsProperFieldMap A) (d : ℤ) :
    IsProperFieldMap (degreePartMap d A) := by
  refine ⟨fun u v hu hv => ?_, fun c u hu => ?_, fun m Φ hΦ => ?_, fun u hu => ?_, fun u hu => ?_,
    fun C hC => ?_, fun C hC => ?_⟩
  · funext x a
    have h := hA.map_add _ _ (contMDiff_componentsOfDegree (E.degree a - d) hu)
      (contMDiff_componentsOfDegree (E.degree a - d) hv)
    refine Eq.trans (congrFun (congrFun (congrArg A ?_) x) a) (congrFun (congrFun h x) a)
    funext y b
    simp only [componentsOfDegree, Pi.add_apply]
    split_ifs <;> simp
  · funext x a
    have h := hA.map_smul c _ (contMDiff_componentsOfDegree (E.degree a - d) hu)
    refine Eq.trans (congrFun (congrFun (congrArg A ?_) x) a) (congrFun (congrFun h x) a)
    funext y b
    simp only [componentsOfDegree, Pi.smul_apply]
    split_ifs <;> simp
  · refine contMDiff_pi_space.2 fun a => contMDiff_pi_space.1 (hA.contMDiff_family m
      (fun t => componentsOfDegree E (E.degree a - d) (Φ t)) (contMDiff_pi_space.2 fun b => ?_)) a
    simp only [componentsOfDegree]
    split_ifs
    exacts [contMDiff_pi_space.1 hΦ b, contMDiff_const]
  · funext x a
    simp only [BVTheory.degreePartMap, componentsOfDegree_projectField]
    rw [hA.apply_projectField _ (contMDiff_componentsOfDegree _ hu)]
  · funext x a
    have h := congrFun (congrFun (hA.projectField_apply _
      (contMDiff_componentsOfDegree (E.degree a - d) hu)) x) a
    simp only [FieldBundle.projectField, Matrix.mulVec, dotProduct] at h ⊢
    refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_) h
    by_cases hb : E.degree a = E.degree b
    · rw [BVTheory.degreePartMap, hb]
    · simp [E.proj_eq_zero x a b hb]
  · obtain ⟨C', hC', h⟩ := hA.exists_input C hC
    exact ⟨C', hC', fun u hu h0 x hx => funext fun a => congrFun (h _
      (contMDiff_componentsOfDegree _ hu) (fun y hy => componentsOfDegree_eventuallyEq (h0 y hy))
        x hx) a⟩
  · obtain ⟨C', hC', h⟩ := hA.exists_output C hC
    refine ⟨C', hC', fun u hu h0 x hx => funext fun a => congrFun (h _
      (contMDiff_componentsOfDegree _ hu) (fun y hy => ?_) x hx) a⟩
    by_contra hy'
    exact notMem_tsupport_iff_eventuallyEq.2 (componentsOfDegree_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.1 fun h' => hy' (h0 h'))) hy

/-- The part of degree `d` has that degree. -/
theorem isHomogeneousFieldMap_degreePartMap (hA : IsProperFieldMap A) (d : ℤ) :
    IsHomogeneousFieldMap d (degreePartMap d A) := fun u _ a x h => by
  have h0 : componentsOfDegree E (E.degree a - d) u = 0 := by
    funext y b
    simp only [componentsOfDegree, Pi.zero_apply]
    split_ifs with hb
    exacts [h y b (by omega), rfl]
  rw [degreePartMap, h0, hA.map_zero]
  rfl

/-- A map of degree `d` commutes with taking components. -/
theorem IsHomogeneousFieldMap.apply_componentsOfDegree (hQ : IsHomogeneousFieldMap d Q)
    (hQ' : IsProperFieldMap Q) {u : M → Fin E.size → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u) (p : ℤ) :
    Q (componentsOfDegree E p u) = componentsOfDegree E (p + d) (Q u) := by
  funext x a
  simp only [componentsOfDegree]
  split_ifs with h
  · have h0 := hQ (componentsOfDegree E p u - u) ((contMDiff_componentsOfDegree p hu).sub hu) a x
      fun y c hc => by simp [componentsOfDegree, show E.degree c = p by omega]
    rw [hQ'.map_sub (contMDiff_componentsOfDegree p hu) hu] at h0
    exact sub_eq_zero.1 h0
  · exact hQ _ (contMDiff_componentsOfDegree p hu) a x fun y c hc => if_neg (by omega)

/-- **The remainder of the part of degree `-1` of a homotopy.** -/
theorem homotopyRemainder_degreePartMap (hQ : IsHomogeneousFieldMap 1 Q) (hQ' : IsProperFieldMap Q)
    (hH : IsProperFieldMap H) {u : M → Fin E.size → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u) (x : M) (a : Fin E.size) :
    homotopyRemainder Q (degreePartMap (-1) H) u x a =
      homotopyRemainder Q H (componentsOfDegree E (E.degree a) u) x a := by
  have hc := contMDiff_componentsOfDegree (E.degree a) hu
  have h1 : Q (degreePartMap (-1) H u) x a = Q (H (componentsOfDegree E (E.degree a) u)) x a := by
    have hd := (hH.degreePartMap (-1)).contMDiff_apply hu
    have h0 := hQ _ (hd.sub (hH.contMDiff_apply hc)) a x fun y b hb => by
      simp [degreePartMap, show E.degree b + 1 = E.degree a from hb]
    rw [show (fun x => degreePartMap (-1) H u x - H (componentsOfDegree E (E.degree a) u) x) =
      degreePartMap (-1) H u - H (componentsOfDegree E (E.degree a) u) from rfl,
      hQ'.map_sub hd (hH.contMDiff_apply hc)] at h0
    exact sub_eq_zero.1 h0
  simp only [homotopyRemainder, Pi.sub_apply, h1]
  rw [← componentsOfDegree_projectField, hQ.apply_componentsOfDegree hQ' hu]
  simp [degreePartMap, componentsOfDegree]

end BVTheory
