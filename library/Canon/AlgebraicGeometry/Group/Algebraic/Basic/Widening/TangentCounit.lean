import Canon.AlgebraicGeometry.Group.Algebraic.Basic

universe u

noncomputable section

namespace AlgebraicGeometry.AffineGroupScheme.TangentCounit

open CategoryTheory AlgebraicGeometry.FunctorOfPoints Polynomial

variable (K : Type u) [Field K]

/-- The `K`-algebra isomorphism `K[ε] ≃ K[X]/(X²)` of the dual numbers with the truncated
polynomial ring, sending `a + bε` to `a + bX`.
Catalogue: nt-def-tangent-space-of-an-algebraic-group. -/
def dualNumberAlgEquivQuotient : DualNumber K ≃ₐ[K] K[X] ⧸ Ideal.span {(X : K[X]) ^ 2} :=
  AlgEquiv.ofAlgHom
    (DualNumber.lift ⟨(Algebra.ofId K _, Ideal.Quotient.mk _ X), by
        rw [← map_mul, ← pow_two, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span rfl, fun _ => Commute.all _ _⟩)
    (Ideal.Quotient.liftₐ _ (aeval (DualNumber.eps : DualNumber K)) fun p hp => by
        obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp hp
        simp [pow_two, DualNumber.eps_mul_eps])
    (Ideal.Quotient.algHom_ext _ (algHom_ext (by simp; erw [Ideal.Quotient.lift_mk]; simp)))
    (DualNumber.algHom_ext (by simp; erw [Ideal.Quotient.lift_mk]; simp))

/-- Module `AlgebraicGeometry.Group.Algebraic.Basic`: the isomorphism
`K[ε] ≃ₐ[K] K[X]/(X²)` sends `a + bε` to the class of `a + bX`.
Catalogue: nt-def-tangent-space-of-an-algebraic-group. -/
theorem dualNumberAlgEquivQuotient_apply (a b : K) :
    dualNumberAlgEquivQuotient K (TrivSqZeroExt.inl a + b • DualNumber.eps) =
      Ideal.Quotient.mk (Ideal.span {(X : K[X]) ^ 2}) (C a + C b * X) := by
  simp only [dualNumberAlgEquivQuotient, AlgEquiv.ofAlgHom_apply]
  rw [DualNumber.lift_apply_apply, map_add, map_mul, ← algebraMap_eq]
  simp
  rfl

variable (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) [(G ⋙ forget GrpCat).IsCorepresentable]

/-- For a corepresentable group functor `G`, the tangent bundle `T(G) = G(K[ε])` is in bijection
with the `K`-algebra maps `O(G) → K[X]/(X²)`: corepresentability at `R = K[ε]`, followed by
the isomorphism `K[ε] ≃ₐ[K] K[X]/(X²)`.
Catalogue: nt-def-tangent-space-of-an-algebraic-group. -/
def tangentBundleAlgHomEquiv :
    tangentBundle G ≃
      (ringOfFunctions (C := CommAlgCat.{u} K) (G ⋙ forget GrpCat) →ₐ[K]
        K[X] ⧸ Ideal.span {(X : K[X]) ^ 2}) :=
  ((G ⋙ forget GrpCat).corepresentableBy.homEquiv (Y := .of K (DualNumber K))).symm.trans
    { toFun := fun f => (dualNumberAlgEquivQuotient K).toAlgHom.comp f.hom
      invFun := fun φ => CommAlgCat.ofHom ((dualNumberAlgEquivQuotient K).symm.toAlgHom.comp φ)
      left_inv := fun _ => CommAlgCat.hom_ext
        (AlgHom.ext fun _ => (dualNumberAlgEquivQuotient K).symm_apply_apply _)
      right_inv := fun _ => AlgHom.ext fun _ => (dualNumberAlgEquivQuotient K).apply_symm_apply _ }

/-- Module `AlgebraicGeometry.Group.Algebraic.Basic`: the bijection
`T(G) ≃ (O(G) →ₐ[K] K[X]/(X²))` sends `x` to the `K`-algebra map corepresenting `x`,
followed by `K[ε] ≃ₐ[K] K[X]/(X²)`.
Catalogue: nt-def-tangent-space-of-an-algebraic-group. -/
theorem tangentBundleAlgHomEquiv_apply (x : tangentBundle G) :
    tangentBundleAlgHomEquiv K G x =
      (dualNumberAlgEquivQuotient K).toAlgHom.comp
        ((G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm x).hom :=
  rfl

/-- Module `AlgebraicGeometry.Group.Algebraic.Basic`: for corepresentable `G`, the map
`T(G) → (O(G) →ₐ[K] K[X]/(X²))`, `x ↦ (a + bε ↦ a + bX) ∘ e⁻¹(x)`, is a bijection.
Catalogue: nt-def-tangent-space-of-an-algebraic-group. -/
theorem bijective_tangentBundle_toAlgHom_quotient :
    Function.Bijective fun x : tangentBundle G =>
      ((dualNumberAlgEquivQuotient K).toAlgHom.comp
        ((G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm x).hom :
        ringOfFunctions (C := CommAlgCat.{u} K) (G ⋙ forget GrpCat) →ₐ[K]
          K[X] ⧸ Ideal.span {(X : K[X]) ^ 2}) :=
  (tangentBundleAlgHomEquiv K G).bijective

/-- Module `AlgebraicGeometry.Group.Algebraic.Basic`: `e⁻¹(1)` is the counit of `O(G)`.
A `K`-point `ε' : O(G) → K` equals `e⁻¹(1)` iff it satisfies the two-sided counit law against the
comultiplication, i.e. for every `R` and `φ : O(G) → R`, convolving `φ` (through the group law of
`G(R)`) with `ε'` followed by `K → R`, on either side, gives back `φ`.
Catalogue: nt-def-tangent-space-of-an-algebraic-group. -/
theorem eq_homEquiv_symm_one_iff
    (ε' : ringOfFunctions (C := CommAlgCat.{u} K) (G ⋙ forget GrpCat) ⟶ CommAlgCat.of K K) :
    ε' = (G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm (1 : G.obj (.of K K)) ↔
      ∀ (R : CommAlgCat.{u} K)
        (φ : ringOfFunctions (C := CommAlgCat.{u} K) (G ⋙ forget GrpCat) ⟶ R),
        (G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm
            (((G ⋙ forget GrpCat).corepresentableBy.homEquiv
                (ε' ≫ CommAlgCat.ofHom (Algebra.ofId K R)) : G.obj R) *
              (G ⋙ forget GrpCat).corepresentableBy.homEquiv φ) = φ ∧
        (G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm
            (((G ⋙ forget GrpCat).corepresentableBy.homEquiv φ : G.obj R) *
              (G ⋙ forget GrpCat).corepresentableBy.homEquiv
                (ε' ≫ CommAlgCat.ofHom (Algebra.ofId K R))) = φ := by
  constructor
  · rintro rfl R φ
    have h1 : ((G ⋙ forget GrpCat).corepresentableBy.homEquiv
        ((G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm (1 : G.obj (.of K K)) ≫
          CommAlgCat.ofHom (Algebra.ofId K R)) : G.obj R) = 1 := by
      rw [Functor.CorepresentableBy.homEquiv_comp, Equiv.apply_symm_apply]
      exact map_one (G.map (CommAlgCat.ofHom (Algebra.ofId K R))).hom
    rw [h1, one_mul, mul_one, Equiv.symm_apply_apply]
    exact ⟨rfl, rfl⟩
  · intro h
    have hι : ε' ≫ CommAlgCat.ofHom (Algebra.ofId K K) = ε' :=
      CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)
    have h2 := (h (.of K K) ((G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm 1)).1
    rw [hι, Equiv.apply_symm_apply, mul_one, Equiv.symm_apply_apply] at h2
    exact h2

/-- Module `AlgebraicGeometry.Group.Algebraic.Basic`: `T_1(G)` is the set of tangent vectors over
the counit. If `ε' : O(G) → K` satisfies the (left) counit law against the comultiplication, then
`x ∈ T(G)` lies in `tangentSpaceAt G 1` iff `e⁻¹(x)` followed by `a + bε ↦ a` is `ε'`.
Catalogue: nt-def-tangent-space-of-an-algebraic-group. -/
theorem mem_tangentSpaceAt_one_iff_of_counit
    (ε' : ringOfFunctions (C := CommAlgCat.{u} K) (G ⋙ forget GrpCat) ⟶ CommAlgCat.of K K)
    (hε : ∀ (R : CommAlgCat.{u} K)
        (φ : ringOfFunctions (C := CommAlgCat.{u} K) (G ⋙ forget GrpCat) ⟶ R),
        (G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm
            (((G ⋙ forget GrpCat).corepresentableBy.homEquiv
                (ε' ≫ CommAlgCat.ofHom (Algebra.ofId K R)) : G.obj R) *
              (G ⋙ forget GrpCat).corepresentableBy.homEquiv φ) = φ)
    (x : tangentBundle G) :
    x ∈ tangentSpaceAt G 1 ↔
      (G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm x ≫
        CommAlgCat.ofHom (TrivSqZeroExt.fstHom K K K) = ε' := by
  have hι : ε' ≫ CommAlgCat.ofHom (Algebra.ofId K K) = ε' :=
    CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)
  have h2 := hε (.of K K) ((G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm 1)
  rw [hι, Equiv.apply_symm_apply, mul_one, Equiv.symm_apply_apply] at h2
  rw [h2, Functor.CorepresentableBy.homEquiv_symm_comp, Equiv.apply_eq_iff_eq]
  rfl

end AlgebraicGeometry.AffineGroupScheme.TangentCounit
