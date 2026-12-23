/-
Tests for the cohomology of a space with complex coefficients.
-/
import Canon.AlgebraicGeometry.Moduli.ComplexCohomology
import Canon.AlgebraicTopology.CohomologyRing.Sanity
import Canon.Lemmas.SingularCohomology.RingMap
import Canon.Lemmas.SingularCohomology.SphereClass
import Canon.Lemmas.SingularCohomology.SphereTorusStep
import Canon.Lemmas.SingularCohomology.TotallyDisconnected

/-!
# Tests for `ComplexCohomology`

* a point has `ℂ`, two points have `ℂ²`, all in degree zero, the sphere has a class of degree two
  (`nonempty_linearEquiv_point`, `nontrivial_point`, `not_countable_point`, `nonempty_linearEquiv_two_points`,
  `exists_component_two_ne_zero`);
* homotopy equivalent spaces have isomorphic rings, and the product adds degrees and commutes up
  to sign (`nonempty_algEquiv_homotopyEquiv`, `exists_mul_comm_sign`);
* the product of the classes of two cocycles is given by the front face and back face formula,
  the unit is the class of the cocycle `1`, the algebra is the library's cohomology ring degree
  by degree, and a map of spaces pulls back products (`of_mk_mul_of_mk`, `one_eq_of_mk`,
  `exists_algEquiv_singularCohomologyRing`, `exists_algHom_pullback`);
* values of products: on two points it is the pointwise product of functions, on the sphere the
  class of degree two squares to zero, and on the torus two classes of degree one have a product
  that is not zero and changes sign with the order (`exists_algEquiv_two_points`,
  `exists_sphere_mul_self_eq_zero`, `exists_torus_degree_one_product`,
  `exists_torus_mul_ne_comm`).
-/

noncomputable section

open AlgebraicTopology DirectSum

namespace ComplexCohomologySanity

/-- Value. The cohomology of a point is the line. -/
theorem nonempty_linearEquiv_point : Nonempty (ℂ ≃ₗ[ℂ] ComplexCohomology PUnit.{1}) :=
  ⟨(AlgEquiv.ofBijective (Algebra.ofId ℂ (ComplexCohomology PUnit.{1}))
    (CohomologyRingSanity.bijective_algebraMap (R := ℂ) (X := PUnit.{1}))).toLinearEquiv⟩

/-- Value. A point has cohomology: the unit of the ring is not zero. -/
theorem nontrivial_point : Nontrivial (ComplexCohomology PUnit.{1}) := by
  obtain ⟨e⟩ := nonempty_linearEquiv_point
  exact e.injective.nontrivial

/-- Value. A point has uncountably many classes: the coefficients are complex numbers. -/
theorem not_countable_point : ¬ Countable (ComplexCohomology PUnit.{1}) := fun h => by
  obtain ⟨e⟩ := nonempty_linearEquiv_point
  exact not_countable_complex (Set.countable_univ_iff.2 (e.injective : Function.Injective e).countable)

/-- Value. The cohomology of two points is the plane, all of it in degree zero. -/
theorem nonempty_linearEquiv_two_points :
    Nonempty (ComplexCohomology Bool ≃ₗ[ℂ] (Bool → ℂ)) := by
  let F : ComplexCohomology Bool →ₗ[ℂ] (Bool → ℂ) :=
    (singularCohomologyZeroEquivFun ℂ Bool ℂ
      eq_of_joined_of_totallyDisconnectedSpace).toLinearMap.comp (DirectSum.component ℂ ℕ _ 0)
  refine ⟨LinearEquiv.ofBijective F ⟨fun a b h => ?_, fun v => ?_⟩⟩
  · refine DirectSum.ext_component ℂ fun n => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact (singularCohomologyZeroEquivFun ℂ Bool ℂ
        eq_of_joined_of_totallyDisconnectedSpace).injective h
    · exact (subsingleton_singularCohomology_of_totallyDisconnectedSpace ℂ Bool ℂ
        hn.ne').elim _ _
  · refine ⟨DirectSum.lof ℂ ℕ (fun i => singularCohomologyB ℂ Bool ℂ i) 0
      ((singularCohomologyZeroEquivFun ℂ Bool ℂ
        eq_of_joined_of_totallyDisconnectedSpace).symm v), ?_⟩
    simp [F]

/-- Value. The sphere has a class with a non-zero part in degree two. -/
theorem exists_component_two_ne_zero :
    ∃ a : ComplexCohomology (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      DirectSum.component ℂ ℕ _ 2 a ≠ 0 := by
  obtain ⟨x, e, hx⟩ := exists_isSphereClass_sphere ℂ 2
  refine ⟨DirectSum.lof ℂ ℕ (fun i => singularCohomologyB ℂ _ ℂ i) 2 x, fun h => ?_⟩
  rw [DirectSum.component.lof_self] at h
  subst h
  have h1 := hx.unique PUnit 0 0 (GradedMonoid.GOne.one : singularCohomologyB ℂ PUnit ℂ 0)
    (by simp only [map_zero, zero_add])
  refine one_ne_zero (α := ℂ) (CohomologyRingSanity.injective_algebraMap (X := PUnit) ?_)
  rw [map_one, map_zero]
  show DirectSum.of (fun k => singularCohomologyB ℂ PUnit ℂ k) 0 GradedMonoid.GOne.one = 0
  rw [h1, map_zero]

/-- Property. Homotopy equivalent spaces have isomorphic cohomology rings. -/
theorem nonempty_algEquiv_homotopyEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) :
    Nonempty (ComplexCohomology Y ≃ₐ[ℂ] ComplexCohomology X) :=
  ⟨AlgEquiv.ofBijective _ (singularCohomologyRingMap_bijective ℂ e)⟩

/-- Property. The product adds degrees and is commutative up to the sign of the degrees. -/
theorem exists_mul_comm_sign {X : Type} [TopologicalSpace X] {k l : ℕ}
    (α : singularCohomologyB ℂ X ℂ k) (β : singularCohomologyB ℂ X ℂ l) :
    DirectSum.of (fun i => singularCohomologyB ℂ X ℂ i) k α *
        DirectSum.of (fun i => singularCohomologyB ℂ X ℂ i) l β =
      ((-1 : ℤ) ^ (k * l) • (DirectSum.of (fun i => singularCohomologyB ℂ X ℂ i) l β *
        DirectSum.of (fun i => singularCohomologyB ℂ X ℂ i) k α) : ComplexCohomology X) :=
  CohomologyRingSanity.of_mul_of_comm α β

section Product

open CategoryTheory Simplicial Opposite

variable {X : Type} [TopologicalSpace X]

/-- Value. The product of the classes of two cocycles is the class of each cocycle whose value on
a simplex is the value of the first on the front face times that of the second on the back face. -/
theorem of_mk_mul_of_mk {k l : ℕ} (φ : singularCocyclesB ℂ X ℂ k) (ψ : singularCocyclesB ℂ X ℂ l)
    (χ : singularCocyclesB ℂ X ℂ (k + l))
    (hχ : ∀ s, (χ : singularCochain X ℂ (k + l)) s =
      (φ : singularCochain X ℂ k)
          ((TopCat.toSSet.obj (TopCat.of X)).map (frontFace k (k + l)).op s) *
        (ψ : singularCochain X ℂ l)
          ((TopCat.toSSet.obj (TopCat.of X)).map (backFace l (k + l)).op s)) :
    (DirectSum.of (fun i => singularCohomologyB ℂ X ℂ i) k (Submodule.Quotient.mk φ) *
        DirectSum.of (fun i => singularCohomologyB ℂ X ℂ i) l (Submodule.Quotient.mk ψ) :
          ComplexCohomology X) =
      DirectSum.of (fun i => singularCohomologyB ℂ X ℂ i) (k + l) (Submodule.Quotient.mk χ) :=
  CohomologyRingSanity.of_mk_mul_of_mk φ ψ χ hχ

/-- Value. The unit is the class in degree zero of the cocycle with the value `1` at each
point. -/
theorem one_eq_of_mk (u : singularCocyclesB ℂ X ℂ 0)
    (hu : ∀ v, (u : singularCochain X ℂ 0) v = 1) :
    (1 : ComplexCohomology X) =
      DirectSum.of (fun i => singularCohomologyB ℂ X ℂ i) 0 (Submodule.Quotient.mk u) :=
  CohomologyRingSanity.one_eq_of_mk u hu

/-- Linking. The algebra is the cohomology ring of the library with complex coefficients, by an
isomorphism that is the identity on every class. -/
theorem exists_algEquiv_singularCohomologyRing :
    ∃ e : ComplexCohomology X ≃ₐ[ℂ] singularCohomologyRing ℂ X, ∀ (k : ℕ)
      (α : singularCohomologyB ℂ X ℂ k),
      e (DirectSum.of (fun i => singularCohomologyB ℂ X ℂ i) k α) =
        CohomologyRingSanity.ofDegree ℂ X k α :=
  ⟨AlgEquiv.refl, fun _ _ => rfl⟩

/-- Property. A map of spaces pulls classes back degree by degree by a homomorphism of
algebras, so it respects products. -/
theorem exists_algHom_pullback {Y : Type} [TopologicalSpace Y] (f : C(X, Y)) :
    ∃ F : ComplexCohomology Y →ₐ[ℂ] ComplexCohomology X, ∀ (k : ℕ)
      (α : singularCohomologyB ℂ Y ℂ k),
      F (DirectSum.of (fun i => singularCohomologyB ℂ Y ℂ i) k α) =
        DirectSum.of (fun i => singularCohomologyB ℂ X ℂ i) k
          (singularCohomologyB.map ℂ ℂ k f α) :=
  ⟨singularCohomologyRingMap ℂ f, singularCohomologyRingMap_of ℂ f⟩

end Product

section Values

/-- Value. The algebra of two points is the algebra of functions on them, with the pointwise
product. -/
theorem exists_algEquiv_two_points :
    Nonempty (ComplexCohomology Bool ≃ₐ[ℂ] (Bool → ℂ)) := by
  let E := singularCohomologyZeroEquivFun ℂ Bool ℂ eq_of_joined_of_totallyDisconnectedSpace
  have hdeg : ∀ a : ComplexCohomology Bool,
      a = DirectSum.of (fun i => singularCohomologyB ℂ Bool ℂ i) 0
        (DirectSum.component ℂ ℕ _ 0 a) := fun a => by
    refine DirectSum.ext_component ℂ fun n => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact (DirectSum.component.lof_self ℂ (M := fun i => singularCohomologyB ℂ Bool ℂ i) 0
        _).symm
    · exact (subsingleton_singularCohomology_of_totallyDisconnectedSpace ℂ Bool ℂ
        hn.ne').elim _ _
  let F : (Bool → ℂ) →ₗ[ℂ] ComplexCohomology Bool :=
    (DirectSum.lof ℂ ℕ (fun i => singularCohomologyB ℂ Bool ℂ i) 0).comp E.symm.toLinearMap
  have hF : Function.Bijective F := by
    refine ⟨fun v w h => ?_, fun a => ⟨E (DirectSum.component ℂ ℕ _ 0 a), ?_⟩⟩
    · exact E.symm.injective
        (DirectSum.of_injective (β := fun i => singularCohomologyB ℂ Bool ℂ i) 0 h)
    · refine Eq.trans ?_ (hdeg a).symm
      simp only [F, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
      rfl
  have hmk : ∀ φ : singularCocyclesB ℂ Bool ℂ 0,
      F (fun x => (φ : singularCochain Bool ℂ 0) (SingularSimplex.vertexAt x)) =
        DirectSum.of (fun i => singularCohomologyB ℂ Bool ℂ i) 0 (Submodule.Quotient.mk φ) :=
    fun φ => congrArg (DirectSum.lof ℂ ℕ (fun i => singularCohomologyB ℂ Bool ℂ i) 0)
      (E.symm_apply_eq.2 (funext fun x =>
        (singularCohomologyZeroEquivFun_mk _ φ x).symm))
  have hone : F 1 = 1 := by
    refine Eq.trans ?_ (one_eq_of_mk (constantCocycle ℂ Bool (1 : ℂ)) fun _ => rfl).symm
    exact hmk (constantCocycle ℂ Bool (1 : ℂ))
  have hmul : ∀ v w, F (v * w) = F v * F w := fun v w => by
    obtain ⟨φ, hφ⟩ := singularCohomologyB.exists_mk_eq (E.symm v)
    obtain ⟨ψ, hψ⟩ := singularCohomologyB.exists_mk_eq (E.symm w)
    have hv : v = fun x => (φ : singularCochain Bool ℂ 0) (SingularSimplex.vertexAt x) := by
      funext x
      rw [← singularCohomologyZeroEquivFun_mk eq_of_joined_of_totallyDisconnectedSpace φ x, hφ]
      exact (congrFun (E.apply_symm_apply v) x).symm
    have hw : w = fun x => (ψ : singularCochain Bool ℂ 0) (SingularSimplex.vertexAt x) := by
      funext x
      rw [← singularCohomologyZeroEquivFun_mk eq_of_joined_of_totallyDisconnectedSpace ψ x, hψ]
      exact (congrFun (E.apply_symm_apply w) x).symm
    let χ : singularCocyclesB ℂ Bool ℂ (0 + 0) :=
      ⟨cochainCup (LinearMap.mul ℂ ℂ) 0 0 φ ψ,
        cochainCup_mem_singularCocycles _ φ.2 ψ.2⟩
    have hprod := of_mk_mul_of_mk φ ψ χ fun _ => rfl
    rw [hv, hw, hmk, hmk, hprod]
    exact hmk χ
  exact ⟨(AlgEquiv.ofBijective (AlgHom.ofLinearMap F hone hmul) hF).symm⟩

/-- Value. The sphere has a class of degree two that is not zero and whose square is zero. -/
theorem exists_sphere_mul_self_eq_zero :
    ∃ a : ComplexCohomology (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      DirectSum.component ℂ ℕ _ 2 a ≠ 0 ∧ a * a = 0 := by
  obtain ⟨x, e, hx⟩ := exists_isSphereClass_sphere ℂ 2
  refine ⟨DirectSum.of (fun i => singularCohomologyB ℂ _ ℂ i) 2 x, fun h => ?_,
    hx.of_mul_of_self two_ne_zero⟩
  have h0 : x = 0 :=
    (DirectSum.component.lof_self ℂ (M := fun i => singularCohomologyB ℂ _ ℂ i) 2 x).symm.trans h
  subst h0
  have h1 := hx.unique PUnit 0 0 (GradedMonoid.GOne.one : singularCohomologyB ℂ PUnit ℂ 0)
    (by simp only [map_zero, zero_add])
  refine one_ne_zero (α := ℂ) (CohomologyRingSanity.injective_algebraMap (X := PUnit) ?_)
  rw [map_one, map_zero]
  show DirectSum.of (fun k => singularCohomologyB ℂ PUnit ℂ k) 0 GradedMonoid.GOne.one = 0
  rw [h1, map_zero]

/-- Value. On the torus two classes of degree one have a product that is not zero, and the
product in the other order is its negative. -/
theorem exists_torus_degree_one_product :
    ∃ a b : singularCohomologyB ℂ
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ℂ 1,
      (DirectSum.of (fun i => singularCohomologyB ℂ _ ℂ i) 1 a *
          DirectSum.of (fun i => singularCohomologyB ℂ _ ℂ i) 1 b : ComplexCohomology _) ≠ 0 ∧
        (DirectSum.of (fun i => singularCohomologyB ℂ _ ℂ i) 1 b *
            DirectSum.of (fun i => singularCohomologyB ℂ _ ℂ i) 1 a : ComplexCohomology _) =
          -(DirectSum.of (fun i => singularCohomologyB ℂ _ ℂ i) 1 a *
            DirectSum.of (fun i => singularCohomologyB ℂ _ ℂ i) 1 b) := by
  obtain ⟨x, e, hx⟩ := exists_isSphereClass_sphere ℂ 1
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
  refine ⟨singularCohomologyB.map ℂ ℂ 1 (prodProjFst S S) x,
    singularCohomologyB.map ℂ ℂ 1 (prodProjSnd S S) x, fun h => ?_, ?_⟩
  · have hx0 : x = 0 := by
      refine hx.unique S 1 0 x ?_
      rw [map_zero, zero_add]
      exact DirectSum.of_injective (β := fun i => singularCohomologyB ℂ (S × S) ℂ i) (1 + 1)
        (((DirectSum.of_mul_of _ _).symm.trans h).trans (map_zero _).symm)
    subst hx0
    have h1 := hx.unique PUnit 0 0 (GradedMonoid.GOne.one : singularCohomologyB ℂ PUnit ℂ 0)
      (by simp only [map_zero, zero_add])
    refine one_ne_zero (α := ℂ) (CohomologyRingSanity.injective_algebraMap (X := PUnit) ?_)
    rw [map_one, map_zero]
    show DirectSum.of (fun k => singularCohomologyB ℂ PUnit ℂ k) 0 GradedMonoid.GOne.one = 0
    rw [h1, map_zero]
  · refine (exists_mul_comm_sign _ _).trans ?_
    simp

/-- Value. The cohomology of the torus is not commutative. -/
theorem exists_torus_mul_ne_comm :
    ∃ a b : ComplexCohomology (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1), a * b ≠ b * a := by
  obtain ⟨a, b, h0, hneg⟩ := exists_torus_degree_one_product
  refine ⟨DirectSum.of (fun i => singularCohomologyB ℂ _ ℂ i) 1 a,
    DirectSum.of (fun i => singularCohomologyB ℂ _ ℂ i) 1 b, fun h => h0 ?_⟩
  rw [hneg] at h
  have h2 := add_eq_zero_iff_eq_neg.2 h
  rw [← two_smul ℂ] at h2
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

end Values

end ComplexCohomologySanity

end
