import Canon.AlgebraicGeometry.Group.Algebraic.AdjointPoints

noncomputable section

namespace AlgebraicGroup.AdjointAtExample

open CategoryTheory MonoidalCategory Polynomial TensorProduct

/-- The group functor `GL_2` on `ℚ`-algebras, `R ↦ GL_2(R)`.

See more: getz-hahn, Example 2.4, pdf p. 7.
Catalogue: nt-def-adjoint-representation. -/
def gl2 : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} where
  obj R := GrpCat.of (Matrix.GeneralLinearGroup (Fin 2) R)
  map φ := GrpCat.ofHom (Matrix.GeneralLinearGroup.map φ.hom.toRingHom)
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

/-- The `ℚ`-algebra `ℚ[X]`, used as the test algebra `S = ℚ[X]` for the `S`-valued points in the
source.

Original citation: Poonen (2017), Rational points on varieties, Remark 5.6.24.
See more: Gille, Introduction to reductive group schemes over rings, §8.2, Remark 8.2.4 and Lemma
8.2.5.
Catalogue: nt-def-adjoint-representation. -/
abbrev polyAlg : CommAlgCat.{0} ℚ := CommAlgCat.of ℚ ℚ[X]

/-- The map `R → ℚ[ε] ⊗ R` sends `r` to `1 ⊗ r`.

Original citation: Poonen (2017), Rational points on varieties, Remark 5.6.24.
See more: Gille, Introduction to reductive group schemes over rings, Remark 8.2.4 and Lemma 8.2.5;
Wernli, Lecture Notes on Spin Geometry, arXiv:1911.09766.
Catalogue: nt-def-adjoint-representation. -/
theorem iota_apply (r : ℚ[X]) :
    ((λ_ polyAlg).inv ≫ (CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom ℚ ℚ ℚ) ▷ polyAlg)).hom r =
      (1 : DualNumber ℚ) ⊗ₜ[ℚ] r := by
  have h : (λ_ polyAlg).inv.hom r = (1 : ℚ) ⊗ₜ[ℚ] r := rfl
  simp [h]

/-- `ε ⊗ p ∈ ℚ[ε] ⊗ ℚ[X]`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
abbrev epsT (p : ℚ[X]) : DualNumber ℚ ⊗[ℚ] ℚ[X] := (DualNumber.eps : DualNumber ℚ) ⊗ₜ[ℚ] p

/-- `1 + (ε ⊗ 1)E₂₁ ∈ GL_2(ℚ[ε] ⊗ ℚ[X])`, with inverse `1 - (ε ⊗ 1)E₂₁`.

See more: getz-hahn, Example 2.4, pdf p. 7.
Catalogue: nt-def-adjoint-representation. -/
def lieElt : gl2.obj (CommAlgCat.of ℚ (DualNumber ℚ) ⊗ polyAlg) :=
  show Matrix.GeneralLinearGroup (Fin 2) (DualNumber ℚ ⊗[ℚ] ℚ[X]) from
  ⟨!![1, 0; epsT 1, 1], !![1, 0; -epsT 1, 1],
    by
      refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by
      refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- The unipotent `g = [[1, X], [0, 1]] ∈ GL_2(ℚ[X])`, with inverse `[[1, -X], [0, 1]]`: an
`R`-point of `GL_2` for `R = ℚ[X]` that is not a `ℚ`-point.

Original citation: Poonen (2017), Rational points on varieties, Remark 5.6.24.
See more: Gille, Introduction to reductive group schemes over rings, §8.2, Remark 8.2.4 and Lemma
8.2.5.
Catalogue: nt-def-adjoint-representation. -/
def gX : gl2.obj polyAlg := show Matrix.GeneralLinearGroup (Fin 2) ℚ[X] from
  ⟨!![1, X; 0, 1], !![1, -X; 0, 1],
    by
      refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by
      refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- `1 + (ε ⊗ 1)E₂₁` lies in `𝔤(ℚ[X]) = ker(GL_2(ℚ[ε] ⊗ ℚ[X]) → GL_2(ℚ[X]))`.
See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem lieElt_mem : lieElt ∈ lieAlgebraPoints gl2 polyAlg := by
  refine MonoidHom.mem_ker.mpr (Matrix.GeneralLinearGroup.ext fun i j => ?_)
  change ((CommAlgCat.ofHom (TrivSqZeroExt.fstHom ℚ ℚ ℚ) ▷ polyAlg) ≫ (λ_ polyAlg).hom).hom
    (Units.val (α := Matrix (Fin 2) (Fin 2) (DualNumber ℚ ⊗[ℚ] ℚ[X])) lieElt i j) =
    (1 : Matrix (Fin 2) (Fin 2) ℚ[X]) i j
  fin_cases i <;> fin_cases j <;> simp [lieElt]

/-- Non-example: the image `1 ⊗ g` of `g = [[1, X], [0, 1]]` in `GL_2(ℚ[ε] ⊗ ℚ[X])` is not in
`𝔤(ℚ[X])`. Catches a `𝔤(R)` taken as all of `G(k[ε] ⊗ R)`.
See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem gX_not_mem :
    (gl2.map ((λ_ polyAlg).inv ≫ (CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom ℚ ℚ ℚ) ▷ polyAlg))).hom
      gX ∉ lieAlgebraPoints gl2 polyAlg := by
  intro h
  have h1 := congrArg (fun A : Matrix.GeneralLinearGroup (Fin 2) ℚ[X] =>
    (A : Matrix (Fin 2) (Fin 2) ℚ[X]) 0 1) (MonoidHom.mem_ker.mp h)
  change ((CommAlgCat.ofHom (TrivSqZeroExt.fstHom ℚ ℚ ℚ) ▷ polyAlg) ≫ (λ_ polyAlg).hom).hom
    (((λ_ polyAlg).inv ≫ (CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom ℚ ℚ ℚ) ▷ polyAlg)).hom X) =
      (1 : Matrix (Fin 2) (Fin 2) ℚ[X]) 0 1 at h1
  have e : (λ_ polyAlg).hom.hom ((1 : ℚ) ⊗ₜ[ℚ] X) = X := by
    change Algebra.TensorProduct.lid ℚ ℚ[X] ((1 : ℚ) ⊗ₜ[ℚ] X) = _
    simp
  rw [iota_apply] at h1
  simp [e] at h1

/-- `Ad` at the `ℚ[X]`-point `g = [[1, X], [0, 1]]` of `GL_2`: `Ad(g)(1 + (ε ⊗ 1)E₂₁) =
1 + [[ε ⊗ X, -(ε ⊗ X²)], [ε ⊗ 1, -(ε ⊗ X)]]`. Catches conjugation by `g⁻¹` (which gives
`1 + [[-(ε ⊗ X), -(ε ⊗ X²)], [ε ⊗ 1, ε ⊗ X]]`) and a trivial `Ad`.
Original citation: Poonen (2017), Rational points on varieties, Remark 5.6.24.
See more: Gille, Introduction to reductive group schemes over rings, Remark 8.2.4 and Lemma 8.2.5 (the
adjoint representation, acting on the Lie algebra by conjugation by a point); Michor, Topics in
Differential Geometry; Wernli, Lecture Notes on Spin Geometry, arXiv:1911.09766.
Catalogue: nt-def-adjoint-representation. -/
theorem adjointAt_gX :
    Units.val (α := Matrix (Fin 2) (Fin 2) (DualNumber ℚ ⊗[ℚ] ℚ[X]))
        (adjointAt gl2 polyAlg gX ⟨lieElt, lieElt_mem⟩).1 =
      !![1 + epsT X, -epsT (X * X); epsT 1, 1 - epsT X] := by
  change (!![1, X; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ[X]).map
      (fun r => TrivSqZeroExt.inl (1 : ℚ) ⊗ₜ[ℚ] r) *
      !![1, 0; epsT 1, 1] * (!![1, -X; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ[X]).map
      (fun r => TrivSqZeroExt.inl (1 : ℚ) ⊗ₜ[ℚ] r) = _
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ← Algebra.TensorProduct.one_def, add_mul,
      TensorProduct.tmul_neg, sub_eq_add_neg] <;> abel

/-- The additive group `𝔾_a` on `ℚ`-algebras, `R ↦ (R, +)`, written multiplicatively.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
def ga : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} where
  obj R := GrpCat.of (Multiplicative R)
  map φ := GrpCat.ofHom (AddMonoidHom.toMultiplicative φ.hom.toRingHom.toAddMonoidHom)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The adjoint action of `𝔾_a` is trivial: on `R`-points, for every `ℚ`-algebra `R`,
`adjointAt ga R g x = x`.
See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem adjointAt_ga (R : CommAlgCat.{0} ℚ) (g : ga.obj R) (x : lieAlgebraPoints ga R) :
    adjointAt ga R g x = x := by
  refine Subtype.ext ?_
  rw [adjointAt_val]
  exact mul_inv_cancel_comm (G := Multiplicative (DualNumber ℚ ⊗[ℚ] R)) _ _

/-- `Ad_R` is multiplicative in the group variable:
`Ad_R(g₁ g₂) x = Ad_R(g₁) (Ad_R(g₂) x)`.
See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem adjointAt_mul (G : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}) (R : CommAlgCat.{0} ℚ)
    (g₁ g₂ : G.obj R) (x : lieAlgebraPoints G R) :
    adjointAt G R (g₁ * g₂) x = adjointAt G R g₁ (adjointAt G R g₂ x) := by
  rw [map_mul]
  rfl

/-- `Ad_R` commutes with inverses: `(Ad_R g)⁻¹ = Ad_R g⁻¹`.
See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem adjointAt_inv (G : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}) (R : CommAlgCat.{0} ℚ)
    (g : G.obj R) : (adjointAt G R g)⁻¹ = adjointAt G R g⁻¹ :=
  (map_inv _ _).symm

/-- At `R = ℚ` the `GL_2` case of `Ad_R` is the standing `adjoint`, read through
`ℚ[ε] ⊗ ℚ ≅ ℚ[ε]`, for every `g ∈ GL_2(ℚ)` and every `x ∈ 𝔤(ℚ)`.
See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem adjointAt_unit_gl2 (g : gl2.obj (𝟙_ (CommAlgCat.{0} ℚ)))
    (x : lieAlgebraPoints gl2 (𝟙_ (CommAlgCat.{0} ℚ))) :
    (gl2.map (ρ_ (CommAlgCat.of ℚ (DualNumber ℚ))).hom).hom (adjointAt gl2 _ g x).1 =
      (AlgebraicGeometry.AffineGroupScheme.adjoint gl2 g ⟨_, map_rightUnitor_mem gl2 x⟩).1 :=
  adjointAt_unit gl2 g x

end AlgebraicGroup.AdjointAtExample
