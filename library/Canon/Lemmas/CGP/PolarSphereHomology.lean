/-
The values of the polar class on the homology of the sphere minus its two poles.
-/
import Canon.Lemmas.CGP.SphereLoop
import Canon.Lemmas.SingularCohomology.Kronecker
import Canon.Lemmas.SingularHomology.Basic
import Canon.Lemmas.SingularHomology.HurewiczCovering

/-!
# The polar class on the homology of the sphere minus its two poles

The sphere minus its two poles `(1, 0, 0)` and `(-1, 0, 0)` retracts by deformation onto the great
circle across the first axis: the longitude is a homotopy equivalence to the circle.  So the
first integral homology of the sphere minus the poles is infinite cyclic, and the value of the
polar class of value `a` on a non-zero homology class is, up to a non-zero integer factor, a
non-zero integer multiple of `a`.

## Main definitions and results

* `CGP.polarPoint P hP k hk h0`: the points of the sphere in the directions of a continuous
  family of vectors of space off the first axis, as a map to the complement of a set `P` of
  poles.
* `CGP.equator P hP`: the great circle across the first axis, as a map from the circle.
* `CGP.equatorRetraction hR hL hP`: the homotopy from the longitude followed by the great circle
  to the identity of the sphere minus the poles.
* `CGP.exists_zsmul_kronecker_polarClass`: for a non-zero homology class `x` of the sphere minus
  the poles, a multiple of the value of the polar class on `x` is a non-zero multiple of `a`.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB CategoryTheory

noncomputable section

namespace CGP

/-- The point `(0, Re z, Im z)` of space, for a complex number `z`. -/
def equatorVec (z : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  z.re • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
    z.im • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

/-- The part of the point `(0, Re z, Im z)` across the first axis is `z`. -/
theorem transverse_equatorVec (z : ℂ) : transverse (equatorVec z) = z := by
  rw [transverse_apply]
  apply Complex.ext <;> simp [equatorVec]

/-- The point `(0, Re z, Im z)` of space depends continuously on `z`. -/
theorem continuous_equatorVec : Continuous equatorVec := by
  unfold equatorVec
  fun_prop

/-- The norm of the point `(0, Re z, Im z)` of space is the modulus of `z`. -/
theorem norm_equatorVec (z : ℂ) : ‖equatorVec z‖ = ‖z‖ := by
  rw [EuclideanSpace.norm_eq, Complex.norm_eq_sqrt_sq_add_sq, Fin.sum_univ_three]
  simp [equatorVec]

variable {P : Set (ClosedOrientedManifold.sphere 2).carrier}

/-- The points of the sphere in the directions of a continuous family `k` of vectors of space
that lie off the first axis, as a map to the complement of a set `P` of poles. -/
def polarPoint {α : Type*} [TopologicalSpace α] (P : Set (ClosedOrientedManifold.sphere 2).carrier)
    (hP : ∀ x ∈ P, x = rightPole ∨ x = leftPole) (k : α → EuclideanSpace ℝ (Fin 3))
    (hk : Continuous k) (h0 : ∀ a, transverse (k a) ≠ 0) : C(α, ↥Pᶜ) where
  toFun a := ⟨⟨‖k a‖⁻¹ • k a, by
    have hne : ‖k a‖ ≠ 0 := norm_ne_zero_iff.2 fun h => h0 a (by rw [h, map_zero])
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hne]⟩, fun h => by
    have hne : ‖k a‖ ≠ 0 := norm_ne_zero_iff.2 fun h => h0 a (by rw [h, map_zero])
    have h1 := (transverse_eq_zero_iff _).2 (hP _ h)
    change transverse (‖k a‖⁻¹ • k a) = 0 at h1
    rw [map_smul, smul_eq_zero] at h1
    exact h1.elim (inv_ne_zero hne) (h0 a)⟩
  continuous_toFun := by
    have hne : ∀ a, ‖k a‖ ≠ 0 := fun a => norm_ne_zero_iff.2 fun h => h0 a (by rw [h, map_zero])
    exact (((hk.norm.inv₀ hne).smul hk).subtype_mk _).subtype_mk _

/-- The point of the sphere in the direction of a vector `k a` is `k a` divided by its norm. -/
theorem coe_polarPoint {α : Type*} [TopologicalSpace α]
    (hP : ∀ x ∈ P, x = rightPole ∨ x = leftPole) (k : α → EuclideanSpace ℝ (Fin 3))
    (hk : Continuous k) (h0 : ∀ a, transverse (k a) ≠ 0) (a : α) :
    (polarPoint P hP k hk h0 a).1.1 = ‖k a‖⁻¹ • k a :=
  rfl

/-- The great circle of the sphere across the first axis, as a map from the circle to the
complement of a set `P` of poles: the point `z` goes to `(0, Re z, Im z)`. -/
def equator (P : Set (ClosedOrientedManifold.sphere 2).carrier)
    (hP : ∀ x ∈ P, x = rightPole ∨ x = leftPole) : C(Circle, ↥Pᶜ) :=
  polarPoint P hP (fun z : Circle => equatorVec (z : ℂ))
    (continuous_equatorVec.comp continuous_subtype_val)
    (fun z => by rw [transverse_equatorVec]; exact Circle.coe_ne_zero z)

/-- The point of the great circle across the first axis over `z` is `(0, Re z, Im z)`. -/
theorem coe_equator (hP : ∀ x ∈ P, x = rightPole ∨ x = leftPole) (z : Circle) :
    (equator P hP z).1.1 = equatorVec (z : ℂ) := by
  change ‖equatorVec (z : ℂ)‖⁻¹ • equatorVec (z : ℂ) = _
  rw [norm_equatorVec, Circle.norm_coe, inv_one, one_smul]

/-- On the segment from the point of the great circle with the longitude of `x` to `x`, the
part across the first axis does not vanish. -/
theorem transverse_segment_ne_zero (hR : rightPole ∈ P) (hL : leftPole ∈ P) (t : unitInterval)
    (x : ↥Pᶜ) :
    transverse ((1 - (t : ℝ)) • equatorVec (longitude P hR hL x : ℂ) + (t : ℝ) • x.1.1) ≠ 0 := by
  have hx : transverse x.1.1 ≠ 0 := fun h => x.2 (by
    rcases (transverse_eq_zero_iff x.1).1 h with h | h
    · rw [h]; exact hR
    · rw [h]; exact hL)
  have hu : (longitude P hR hL x : ℂ) ≠ 0 := Circle.coe_ne_zero _
  have hτ : transverse x.1.1 = (‖transverse x.1.1‖ : ℝ) * (longitude P hR hL x : ℂ) :=
    Circle.norm_mul_unitVector _ hx
  rw [map_add, map_smul, map_smul, transverse_equatorVec]
  intro h
  rw [hτ] at h
  have h2 : (((1 - (t : ℝ)) + (t : ℝ) * ‖transverse x.1.1‖ : ℝ) : ℂ) *
      (longitude P hR hL x : ℂ) = 0 := by
    rw [← h]
    simp only [Complex.real_smul]
    push_cast
    ring
  rcases mul_eq_zero.1 h2 with h3 | h3
  · have h4 : (1 - (t : ℝ)) + (t : ℝ) * ‖transverse x.1.1‖ = 0 := by exact_mod_cast h3
    have h5 : 0 ≤ 1 - (t : ℝ) := by linarith [t.2.2]
    have h6 : 0 ≤ (t : ℝ) * ‖transverse x.1.1‖ := mul_nonneg t.2.1 (norm_nonneg _)
    have h7 : (t : ℝ) = 1 := by linarith
    have h8 : (t : ℝ) * ‖transverse x.1.1‖ = 0 := by linarith
    rw [h7, one_mul] at h8
    exact hx (norm_eq_zero.1 h8)
  · exact hu h3

/-- The sphere minus its two poles retracts by deformation onto the great circle across the
first axis: the homotopy, along the arcs of great circles through the poles, from the longitude
followed by the great circle to the identity. -/
def equatorRetraction (hR : rightPole ∈ P) (hL : leftPole ∈ P)
    (hP : ∀ x ∈ P, x = rightPole ∨ x = leftPole) :
    ContinuousMap.Homotopy ((equator P hP).comp (longitude P hR hL)) (ContinuousMap.id ↥Pᶜ) where
  toContinuousMap := polarPoint P hP
    (fun p : unitInterval × ↥Pᶜ =>
      (1 - (p.1 : ℝ)) • equatorVec (longitude P hR hL p.2 : ℂ) + (p.1 : ℝ) • p.2.1.1)
    (by
      have h1 : Continuous fun p : unitInterval × ↥Pᶜ => (p.1 : ℝ) :=
        continuous_subtype_val.comp continuous_fst
      have h2 : Continuous fun p : unitInterval × ↥Pᶜ => (longitude P hR hL p.2 : ℂ) :=
        continuous_subtype_val.comp ((longitude P hR hL).continuous.comp continuous_snd)
      have h0 : Continuous fun x : ↥Pᶜ => x.1.1 :=
        continuous_subtype_val.comp continuous_subtype_val
      have h3 : Continuous fun p : unitInterval × ↥Pᶜ => p.2.1.1 := h0.comp continuous_snd
      exact ((continuous_const.sub h1).smul (continuous_equatorVec.comp h2)).add (h1.smul h3))
    (fun p => transverse_segment_ne_zero hR hL p.1 p.2)
  map_zero_left x := by
    apply Subtype.ext
    apply Subtype.ext
    change (polarPoint P hP _ _ _ (0, x)).1.1 = (equator P hP (longitude P hR hL x)).1.1
    rw [coe_polarPoint, coe_equator]
    simp [norm_equatorVec, Circle.norm_coe]
  map_one_left x := by
    apply Subtype.ext
    apply Subtype.ext
    change (polarPoint P hP _ _ _ (1, x)).1.1 = x.1.1
    rw [coe_polarPoint]
    have hx : ‖x.1.1‖ = 1 := mem_sphere_zero_iff_norm.1 x.1.2
    simp [hx]

section Homology

universe v

variable {A : Type v} [AddCommGroup A]

/-- The longitude is injective on the first homology of the sphere minus its two poles. -/
theorem map_longitude_injective (hR : rightPole ∈ P) (hL : leftPole ∈ P)
    (hP : ∀ x ∈ P, x = rightPole ∨ x = leftPole) :
    Function.Injective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (longitude P hR hL))).hom := by
  have hid : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (longitude P hR hL)) ≫
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (equator P hP)) = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_id]
    exact singularHomologyFunctor_map_eq_of_homotopic _ 1 ⟨equatorRetraction hR hL hP⟩
  intro x y hxy
  have h := congrArg (fun f => f.hom x) hid
  have h' := congrArg (fun f => f.hom y) hid
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply]
    at h h'
  rw [← h, ← h', hxy]

/-- On the first homology of the sphere minus its two poles, the polar class of value `a` takes
on a non-zero class a value of which an integer multiple is a non-zero integer multiple of
`a`. -/
theorem exists_zsmul_kronecker_polarClass (hR : rightPole ∈ P) (hL : leftPole ∈ P)
    (hP : ∀ x ∈ P, x = rightPole ∨ x = leftPole) (T : Set ↥Pᶜ) (hT : T.Subsingleton) (a : A)
    {x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of ↥Pᶜ)} (hx : x ≠ 0) :
    ∃ n : ℤ, n ≠ 0 ∧ ∃ m : ℤ, m • singularCohomologyB.kronecker ℤ ↥Pᶜ A 1
      (relativeCohomology.forget ℤ ↥Pᶜ A T 1 (polarClass P hR hL T hT a)) x = n • a := by
  have hcirc : circleCochain A a ∈ singularCocyclesB ℤ Circle A 1 := by
    rw [singularCocycles_one_eq]
    exact circleCochain_mem_oneCocycles A a
  obtain ⟨c, hclass⟩ : ∃ c : singularCohomologyB ℤ Circle A 1,
      relativeCohomology.forget ℤ ↥Pᶜ A T 1 (polarClass P hR hL T hT a) =
        singularCohomologyB.map ℤ A 1 (longitude P hR hL) c :=
    ⟨Submodule.Quotient.mk ⟨circleCochain A a, hcirc⟩, rfl⟩
  -- the first homology of the circle is infinite cyclic
  let E := Hurewicz.circleHomologyOneEquiv (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv
  have hval : ∀ y, singularCohomologyB.kronecker ℤ ↥Pᶜ A 1
      (relativeCohomology.forget ℤ ↥Pᶜ A T 1 (polarClass P hR hL T hT a)) y =
      E ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (longitude P hR hL))).hom y) •
        singularCohomologyB.kronecker ℤ Circle A 1 c (E.symm 1) := by
    intro y
    rw [hclass, singularCohomologyB.kronecker_map, ← map_zsmul]
    congr 1
    apply E.injective
    rw [map_zsmul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  -- the value on the meridian of the pole `(1, 0, 0)`
  have hfin : P.Finite := Set.Finite.subset (Set.toFinite {rightPole, leftPole})
    fun z hz => by
      rcases hP z hz with h | h
      · exact Or.inl h
      · exact Or.inr h
  obtain ⟨y, γ, -, hγ⟩ := exists_loop_polarClass_right hR hL T hT a hfin
  obtain ⟨φ, hφ⟩ := Submodule.Quotient.mk_surjective _ (polarClass P hR hL T hT a)
  obtain ⟨z, -, hz⟩ := singularCohomologyB.kronecker_mk_ofPath ℤ
    (Submodule.inclusion (inf_le_right : relativeCocycles ℤ _ _ _ 1 ≤ _) φ) γ
  rw [← hφ] at hγ
  have hmer : singularCohomologyB.kronecker ℤ ↥Pᶜ A 1
      (relativeCohomology.forget ℤ ↥Pᶜ A T 1 (polarClass P hR hL T hT a))
      (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of ↥Pᶜ)).homologyπ 1).hom z) = a := by
    rw [← hφ]
    exact hz.trans hγ
  refine ⟨E ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (longitude P hR hL))).hom x),
    fun h0 => hx (map_longitude_injective hR hL hP ?_),
    E ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (longitude P hR hL))).hom
        (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of ↥Pᶜ)).homologyπ 1).hom z)), ?_⟩
  · rw [map_zero]
    exact E.injective (h0.trans (map_zero E).symm)
  · have h2 := hval _ ▸ hmer
    rw [hval x, smul_comm]
    exact congrArg _ h2

end Homology

end CGP
