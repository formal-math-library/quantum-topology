import Canon.AlgebraicGeometry.Group.Algebraic.AdjointPoints.Linear
import Mathlib.Algebra.Group.MinimalAxioms

noncomputable section

namespace AlgebraicGroup.LieVecAtExample

open CategoryTheory MonoidalCategory Polynomial TensorProduct

/-- The `ℚ`-algebra `ℚ[X]`, used as the test algebra `S = ℚ[X]` for the `S`-valued points in the
source.

Original citation: Poonen (2017), Rational points on varieties, Remark 5.6.24.
See more: Stacks Project, Tag 01J5.
Catalogue: nt-def-adjoint-representation. -/
abbrev polyAlg : CommAlgCat.{0} ℚ := CommAlgCat.of ℚ ℚ[X]

/-- `ε ⊗ p ∈ ℚ[ε] ⊗ ℚ[X]`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
abbrev epsT (p : ℚ[X]) : DualNumber ℚ ⊗[ℚ] ℚ[X] := (DualNumber.eps : DualNumber ℚ) ⊗ₜ[ℚ] p

/-- The `ε`-part of `(3 + ε) ⊗ X² + ε ⊗ X` is `X² + X`. Catches the constant part taken for the
`ε`-part (which gives `3X²`).
Original citation: Poonen (2017), Rational points on varieties, Remark 5.6.24.
See more: Stacks Project, Tag 01J5.
Catalogue: nt-def-adjoint-representation. -/
theorem epsPart_value :
    epsPart polyAlg ((TrivSqZeroExt.inl (3 : ℚ) + DualNumber.eps) ⊗ₜ[ℚ] (X ^ 2 : ℚ[X]) +
      epsT X) = X ^ 2 + X := by
  rw [map_add, epsPart_tmul, epsPart_tmul]
  simp

/-- `μ_X (ε ⊗ X) = ε ⊗ X²` and `μ_X (1 ⊗ X) = 1 ⊗ X`: `μ_r` scales the `ε`-part only. Catches a
`μ_r` that multiplies every tensor by `1 ⊗ r`.
Original citation: Poonen (2017), Rational points on varieties, Remark 5.6.24.
See more: Stacks Project, Tag 01J5.
Catalogue: nt-def-adjoint-representation. -/
theorem epsScale_value :
    (epsScale polyAlg (X : ℚ[X])).hom (epsT X) = epsT (X * X) ∧
      (epsScale polyAlg (X : ℚ[X])).hom ((1 : DualNumber ℚ) ⊗ₜ[ℚ] (X : ℚ[X])) =
        (1 : DualNumber ℚ) ⊗ₜ[ℚ] (X : ℚ[X]) := by
  refine ⟨?_, ?_⟩
  · rw [epsScale_tmul]
    simp
  · rw [epsScale_tmul]
    simp

/-- The additive group `𝔾_a` on `ℚ`-algebras, `R ↦ (R, +)`, written multiplicatively.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
def ga : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} where
  obj R := GrpCat.of (Multiplicative R)
  map φ := GrpCat.ofHom (AddMonoidHom.toMultiplicative φ.hom.toRingHom.toAddMonoidHom)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `Spec ℚ[X]` corepresents `𝔾_a`: `Hom_ℚ(ℚ[X], R) ≃ R`, `f ↦ f(X)`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
def gaCorep : (ga ⋙ forget GrpCat).CorepresentableBy (CommAlgCat.of ℚ ℚ[X]) where
  homEquiv {Y} :=
    { toFun := fun f => (Multiplicative.ofAdd (f.hom X) : Multiplicative Y)
      invFun := fun y => CommAlgCat.ofHom (aeval (Multiplicative.toAdd (y : Multiplicative Y)))
      left_inv := fun f => CommAlgCat.hom_ext (Polynomial.algHom_ext (by simp))
      right_inv := fun y => by simp; rfl }
  homEquiv_comp _ _ := rfl

/-- `𝔾_a` is corepresentable.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
instance instIsCorepresentableGa : (ga ⋙ forget GrpCat).IsCorepresentable :=
  gaCorep.isCorepresentable

/-- The universal coordinate `t ∈ O(𝔾_a)` of the chosen corepresentation: the universal point.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
def coord : (ga ⋙ forget GrpCat).coreprX :=
  Multiplicative.toAdd (show Multiplicative (ga ⋙ forget GrpCat).coreprX from
    (ga ⋙ forget GrpCat).corepresentableBy.homEquiv (𝟙 _))

/-- The map `O(𝔾_a) → Y` of a point `w ∈ 𝔾_a(Y)` sends the coordinate to `w`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem homEquiv_symm_coord (Y : CommAlgCat.{0} ℚ) (w : ga.obj Y) :
    ((ga ⋙ forget GrpCat).corepresentableBy.homEquiv.symm w).hom coord =
      Multiplicative.toAdd (show Multiplicative Y from w) := by
  have h := (ga ⋙ forget GrpCat).corepresentableBy.homEquiv_comp
    ((ga ⋙ forget GrpCat).corepresentableBy.homEquiv.symm w) (𝟙 _)
  rw [Category.id_comp, Equiv.apply_symm_apply] at h
  exact (congrArg (fun v : ga.obj Y => Multiplicative.toAdd (show Multiplicative Y from v)) h).symm

/-- The point `1 + ε p` of `𝔤_a(ℚ[X]) ⊆ 𝔾_a(ℚ[ε] ⊗ ℚ[X])`, i.e. `ε ⊗ p`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
def gaPt (p : ℚ[X]) : lieAlgebraPoints ga polyAlg :=
  ⟨Multiplicative.ofAdd (epsT p), by
    refine MonoidHom.mem_ker.mpr ?_
    change Multiplicative.ofAdd (((CommAlgCat.ofHom (TrivSqZeroExt.fstHom ℚ ℚ ℚ) ▷ polyAlg) ≫
      (λ_ polyAlg).hom).hom (epsT p)) = 1
    rw [constPart_tmul]
    simp⟩

/-- `d_x(t) = X² + 1` for `x = 1 + ε(X² + 1) ∈ 𝔤_a(ℚ[X])`. Catches a tangent map that reads
the constant part (`0`) or forgets `R` (a scalar).
Original citation: Poonen (2017), Rational points on varieties, Remark 5.6.24.
See more: Stacks Project, Tag 01J5.
Catalogue: nt-def-adjoint-representation. -/
theorem tangentDerivAt_gaPt (p : ℚ[X]) :
    tangentDerivAt ga polyAlg (gaPt p) coord = p := by
  rw [tangentDerivAt_apply, homEquiv_symm_coord]
  change epsPart polyAlg (epsT p) = p
  rw [epsPart_tmul]
  simp

/-- The named instance of `tangentDerivAt_gaPt`: `d_x(t) = X² + 1`.
Original citation: Poonen (2017), Rational points on varieties, Remark 5.6.24.
See more: Stacks Project, Tag 01J5.
Catalogue: nt-def-adjoint-representation. -/
theorem tangentDerivAt_gaPt_value :
    tangentDerivAt ga polyAlg (gaPt (X ^ 2 + 1)) coord = X ^ 2 + 1 :=
  tangentDerivAt_gaPt _

/-- The scalar `X` acts on `𝔤_a(ℚ[X])` as `ε ↦ Xε`: `X • (1 + εp) = 1 + εXp`.
Original citation: Poonen (2017), Rational points on varieties, Remark 5.6.24.
See more: Stacks Project, Tag 01J5.
Catalogue: nt-def-adjoint-representation. -/
theorem lieSMulAt_gaPt (p : ℚ[X]) : lieSMulAt ga polyAlg X (gaPt p) = gaPt (X * p) := by
  refine Subtype.ext ?_
  change Multiplicative.ofAdd ((epsScale polyAlg X).hom (epsT p)) =
    Multiplicative.ofAdd (epsT (X * p))
  rw [epsScale_tmul]
  simp

/-- In the `R`-module `LieVecAt 𝔾_a ℚ[X]`: `d_{X • v + w}(t) = X (X² + 1) + X` for
`v = 1 + ε(X² + 1)`, `w = 1 + εX`. Catches a scalar action that ignores `r`, or a trivial one.
Original citation: Poonen (2017), Rational points on varieties, Remark 5.6.24.
See more: Stacks Project, Tag 01J5.
Catalogue: nt-def-adjoint-representation. -/
theorem tangentAddHom_smul_add :
    LieVecAt.tangentAddHom ga polyAlg
        ((LieVecAt.instSMul ga polyAlg).smul X
            (show LieVecAt ga polyAlg from Additive.ofMul (gaPt (X ^ 2 + 1))) +
          (show LieVecAt ga polyAlg from Additive.ofMul (gaPt X))) coord =
      X * (X ^ 2 + 1) + X := by
  rw [map_add, LinearMap.add_apply]
  change tangentDerivAt ga polyAlg (lieSMulAt ga polyAlg X (gaPt (X ^ 2 + 1))) coord +
    tangentDerivAt ga polyAlg (gaPt X) coord = _
  rw [tangentDerivAt_lieSMulAt, LinearMap.smul_apply, tangentDerivAt_gaPt, tangentDerivAt_gaPt,
    smul_eq_mul]

/-- Non-example: `1 + (1 ⊗ X)` (the image of the `ℚ[X]`-point `X`) is not in `𝔤_a(ℚ[X])`.
See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem one_tmul_not_mem :
    (Multiplicative.ofAdd ((1 : DualNumber ℚ) ⊗ₜ[ℚ] (X : ℚ[X])) :
      ga.obj (CommAlgCat.of ℚ (DualNumber ℚ) ⊗ polyAlg)) ∉ lieAlgebraPoints ga polyAlg := by
  intro h
  have h1 : Multiplicative.ofAdd (((CommAlgCat.ofHom (TrivSqZeroExt.fstHom ℚ ℚ ℚ) ▷ polyAlg) ≫
    (λ_ polyAlg).hom).hom ((1 : DualNumber ℚ) ⊗ₜ[ℚ] (X : ℚ[X]))) =
      Multiplicative.ofAdd (0 : ℚ[X]) := h
  rw [constPart_tmul] at h1
  simp at h1

/-- `Ad_R` on `𝔾_a` is the identity at every `ℚ[X]`-point (`𝔾_a` is commutative).
See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem adjointLinearAt_ga (g : ga.obj polyAlg) (v : LieVecAt ga polyAlg) :
    adjointLinearAt ga polyAlg g v = v := by
  change Additive.ofMul (adjointAt ga polyAlg g (Additive.toMul v)) = v
  refine congrArg Additive.ofMul (Subtype.ext ?_)
  rw [adjointAt_val]
  exact mul_inv_cancel_comm (G := Multiplicative (DualNumber ℚ ⊗[ℚ] ℚ[X])) _ _

/-- `Ad_R` is multiplicative: `Ad(g₁ g₂) = Ad(g₁) ∘ Ad(g₂)`, i.e. `adjointLinearAt G R (g₁ * g₂)`
is the composite of `adjointLinearAt G R g₂` followed by `adjointLinearAt G R g₁`.
See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem adjointLinearAt_mul (G : CommAlgCat.{0} ℚ ⥤ GrpCat.{0})
    [(G ⋙ forget GrpCat).IsCorepresentable] (R : CommAlgCat.{0} ℚ) (g₁ g₂ : G.obj R) :
    adjointLinearAt G R (g₁ * g₂) = (adjointLinearAt G R g₂).trans (adjointLinearAt G R g₁) := by
  rw [map_mul]
  rfl

/-- The group functor `GL_2` on `ℚ`-algebras, `R ↦ GL_2(R)`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394 (`GL_n`).
Catalogue: nt-def-adjoint-representation. -/
def gl2 : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} where
  obj R := GrpCat.of (Matrix.GeneralLinearGroup (Fin 2) R)
  map φ := GrpCat.ofHom (Matrix.GeneralLinearGroup.map φ.hom.toRingHom)
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

/-- `1 + (ε ⊗ 1)E₂₁ ∈ GL_2(ℚ[ε] ⊗ ℚ[X])`, with inverse `1 - (ε ⊗ 1)E₂₁`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394 (`GL_n`).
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

/-- `1 + (ε ⊗ 1)E₂₁` lies in `𝔤(ℚ[X]) = ker(GL_2(ℚ[ε] ⊗ ℚ[X]) → GL_2(ℚ[X]))`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem lieElt_mem : lieElt ∈ lieAlgebraPoints gl2 polyAlg := by
  refine MonoidHom.mem_ker.mpr (Matrix.GeneralLinearGroup.ext fun i j => ?_)
  change ((CommAlgCat.ofHom (TrivSqZeroExt.fstHom ℚ ℚ ℚ) ▷ polyAlg) ≫ (λ_ polyAlg).hom).hom
    (Units.val (α := Matrix (Fin 2) (Fin 2) (DualNumber ℚ ⊗[ℚ] ℚ[X])) lieElt i j) =
    (1 : Matrix (Fin 2) (Fin 2) ℚ[X]) i j
  fin_cases i <;> fin_cases j <;> simp [lieElt]

/-- On `GL_2`, with no corepresentation needed: `X • (1 + (ε ⊗ 1)E₂₁) = 1 + (ε ⊗ X)E₂₁` in
`𝔤(ℚ[X])`. Catches a scalar action by conjugation or by multiplying every entry by `1 ⊗ X`.
Original citation: Poonen (2017), Rational points on varieties, Remark 5.6.24.
See more: Stacks Project, Tag 01J5.
Catalogue: nt-def-adjoint-representation. -/
theorem lieSMulAt_gl2 :
    Units.val (α := Matrix (Fin 2) (Fin 2) (DualNumber ℚ ⊗[ℚ] ℚ[X]))
        (lieSMulAt gl2 polyAlg X ⟨lieElt, lieElt_mem⟩).1 = !![1, 0; epsT X, 1] := by
  change (!![1, 0; epsT 1, 1] : Matrix (Fin 2) (Fin 2) (DualNumber ℚ ⊗[ℚ] ℚ[X])).map
    (epsScale polyAlg X).hom = _
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j
  · simp
  · simp
  · change (epsScale polyAlg X).hom ((DualNumber.eps : DualNumber ℚ) ⊗ₜ[ℚ] (1 : ℚ[X])) = _
    rw [epsScale_tmul]
    simp
  · simp

/-- The unipotent `g = [[1, X], [0, 1]] ∈ GL_2(ℚ[X])`, with inverse `[[1, -X], [0, 1]]`: an
`R`-point of `GL_2` for `R = ℚ[X]` that is not a `ℚ`-point.

Original citation: Poonen (2017), Rational points on varieties, Remark 5.6.24.
See more: Stacks Project, Tag 01J5.
Catalogue: nt-def-adjoint-representation. -/
def gX : gl2.obj polyAlg := show Matrix.GeneralLinearGroup (Fin 2) ℚ[X] from
  ⟨!![1, X; 0, 1], !![1, -X; 0, 1],
    by
      refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by
      refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- `Ad_R` as an `R`-linear map, on `GL_2` (taken as corepresentable, which it is; the
corepresentation is not built here) at the `ℚ[X]`-point `g = [[1, X], [0, 1]]`:
`Ad(g)(1 + (ε ⊗ 1)E₂₁) = 1 + [[ε ⊗ X, -(ε ⊗ X²)], [ε ⊗ 1, -(ε ⊗ X)]]`. Catches conjugation by
`g⁻¹` and a trivial `Ad`.
Original citation: Poonen (2017), Rational points on varieties, Remark 5.6.24.
See more: Stacks Project, Tag 01J5.
Catalogue: nt-def-adjoint-representation. -/
theorem adjointLinearAt_gX [(gl2 ⋙ forget GrpCat).IsCorepresentable] :
    Units.val (α := Matrix (Fin 2) (Fin 2) (DualNumber ℚ ⊗[ℚ] ℚ[X]))
        (Additive.toMul (adjointLinearAt gl2 polyAlg gX
          (Additive.ofMul ⟨lieElt, lieElt_mem⟩ : LieVecAt gl2 polyAlg))).1 =
      !![1 + epsT X, -epsT (X * X); epsT 1, 1 - epsT X] := by
  change (!![1, X; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ[X]).map
      (fun r => TrivSqZeroExt.inl (1 : ℚ) ⊗ₜ[ℚ] r) *
      !![1, 0; epsT 1, 1] * (!![1, -X; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ[X]).map
      (fun r => TrivSqZeroExt.inl (1 : ℚ) ⊗ₜ[ℚ] r) = _
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ← Algebra.TensorProduct.one_def, add_mul,
      TensorProduct.tmul_neg, sub_eq_add_neg] <;> abel

/-- The Heisenberg group on `R³`: `(a, b, c)(a', b', c') = (a + a', b + b', c + c' + a b')`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394 (a linear algebraic group).
Catalogue: nt-def-adjoint-representation. -/
def Heis (R : Type) : Type := R × R × R

/-- The law of `Heis R`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
instance instMulHeis (R : Type) [CommRing R] : Mul (Heis R) :=
  ⟨fun x y => ((x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2 + x.1 * y.2.1) : R × R × R)⟩

/-- The unit `(0, 0, 0)` of `Heis R`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
instance instOneHeis (R : Type) [CommRing R] : One (Heis R) := ⟨((0, 0, 0) : R × R × R)⟩

/-- The inverse `(a, b, c)⁻¹ = (-a, -b, -c + a b)` in `Heis R`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
instance instInvHeis (R : Type) [CommRing R] : Inv (Heis R) :=
  ⟨fun x => ((-x.1, -x.2.1, -x.2.2 + x.1 * x.2.1) : R × R × R)⟩

/-- The product of `Heis R`, unfolded.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem heis_mul_def {R : Type} [CommRing R] (x y : Heis R) :
    x * y = ((x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2 + x.1 * y.2.1) : R × R × R) := rfl

/-- The inverse of `Heis R`, unfolded.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem heis_inv_def {R : Type} [CommRing R] (x : Heis R) :
    x⁻¹ = ((-x.1, -x.2.1, -x.2.2 + x.1 * x.2.1) : R × R × R) := rfl

/-- `Heis R` is a group.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
instance instGroupHeis (R : Type) [CommRing R] : Group (Heis R) :=
  Group.ofLeftAxioms
    (fun x y z => Prod.ext (add_assoc _ _ _) (Prod.ext (add_assoc _ _ _) (by
      change x.2.2 + y.2.2 + x.1 * y.2.1 + z.2.2 + (x.1 + y.1) * z.2.1 =
        x.2.2 + (y.2.2 + z.2.2 + y.1 * z.2.1) + x.1 * (y.2.1 + z.2.1)
      ring)))
    (fun x => Prod.ext (zero_add _) (Prod.ext (zero_add _) (by
      change 0 + x.2.2 + 0 * x.2.1 = x.2.2
      ring)))
    (fun x => Prod.ext (neg_add_cancel _) (Prod.ext (neg_add_cancel _) (by
      change -x.2.2 + x.1 * x.2.1 + x.2.2 + -x.1 * x.2.1 = 0
      ring)))

/-- The Heisenberg group functor on `ℚ`-algebras, `R ↦ Heis R`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
def heis : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} where
  obj R := GrpCat.of (Heis R)
  map φ := GrpCat.ofHom
    { toFun := fun x => ((φ.hom x.1, φ.hom x.2.1, φ.hom x.2.2) : _ × _ × _)
      map_one' := Prod.ext (map_zero _) (Prod.ext (map_zero _) (map_zero _))
      map_mul' := fun x y => Prod.ext (map_add _ _ _) (Prod.ext (map_add _ _ _) (by
        change φ.hom (x.2.2 + y.2.2 + x.1 * y.2.1) =
          φ.hom x.2.2 + φ.hom y.2.2 + φ.hom x.1 * φ.hom y.2.1
        simp)) }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `Spec ℚ[x, y, z]` corepresents the Heisenberg group: `f ↦ (f x, f y, f z)`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
def heisCorep :
    (heis ⋙ forget GrpCat).CorepresentableBy (CommAlgCat.of ℚ (MvPolynomial (Fin 3) ℚ)) where
  homEquiv {Y} :=
    { toFun := fun f => (show Heis Y from
        (f.hom (MvPolynomial.X 0), f.hom (MvPolynomial.X 1), f.hom (MvPolynomial.X 2)))
      invFun := fun y => CommAlgCat.ofHom (MvPolynomial.aeval
        ![(show Heis Y from y).1, (show Heis Y from y).2.1, (show Heis Y from y).2.2])
      left_inv := fun f => CommAlgCat.hom_ext (MvPolynomial.algHom_ext fun i => by
        fin_cases i <;> simp)
      right_inv := fun y => by
        change ((MvPolynomial.aeval _ (MvPolynomial.X 0), MvPolynomial.aeval _ (MvPolynomial.X 1),
          MvPolynomial.aeval _ (MvPolynomial.X 2)) : Y × Y × Y) = (show Heis Y from y)
        simp
        rfl }
  homEquiv_comp _ _ := rfl

/-- The Heisenberg group is corepresentable.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
instance instIsCorepresentableHeis : (heis ⋙ forget GrpCat).IsCorepresentable :=
  heisCorep.isCorepresentable

/-- The `ℚ[X]`-point `g = (0, X, 0)` of the Heisenberg group (not a `ℚ`-point).

Original citation: Poonen (2017), Rational points on varieties, Remark 5.6.24.
See more: Druţu and Kapovich, Geometric Group Theory, Examples 13.36; Löh, Group Cohomology & Bounded
Cohomology. Here the point is given directly as the triple `(0, X, 0)` in `Heis ℚ[X]`.
Catalogue: nt-def-adjoint-representation. -/
def gH : heis.obj polyAlg := show Heis ℚ[X] from (0, X, 0)

/-- The point `x = (ε ⊗ 1, 0, 0)` of `Heis(ℚ[ε] ⊗ ℚ[X])`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
def xH : heis.obj (CommAlgCat.of ℚ (DualNumber ℚ) ⊗ polyAlg) :=
  show Heis (DualNumber ℚ ⊗[ℚ] ℚ[X]) from (epsT 1, 0, 0)

/-- `x = (ε ⊗ 1, 0, 0)` lies in `𝔥(ℚ[X])`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem xH_mem : xH ∈ lieAlgebraPoints heis polyAlg := by
  refine MonoidHom.mem_ker.mpr ?_
  change ((((CommAlgCat.ofHom (TrivSqZeroExt.fstHom ℚ ℚ ℚ) ▷ polyAlg) ≫
      (λ_ polyAlg).hom).hom (epsT 1), _, _) : ℚ[X] × ℚ[X] × ℚ[X]) = ((0, 0, 0) : ℚ[X] × ℚ[X] × ℚ[X])
  rw [constPart_tmul]
  simp [xH]

/-- `Ad_R` as an `R`-linear map on the Heisenberg group, at the `ℚ[X]`-point `g = (0, X, 0)`:
`Ad(g)(ε ⊗ 1, 0, 0) = (ε ⊗ 1, 0, -(ε ⊗ X))`. A closed test on a non-commutative group: catches a
trivial `Ad` and conjugation by `g⁻¹` (which gives `+ε ⊗ X`).

Original citation: Poonen (2017), Rational points on varieties, Remark 5.6.24.
See more: Gille, Introduction to reductive group schemes over rings, §8.2, Lemma 8.2.1 to Remark 8.2.4
and following, for the Heisenberg group; Ciappara and Williamson, Lectures on the geometry and
modular representation theory of algebraic groups, arXiv:2004.14791; the computation is carried out
here for the specific points `gH` and `xH`.
See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem adjointLinearAt_heis :
    (show Heis (DualNumber ℚ ⊗[ℚ] ℚ[X]) from (Additive.toMul (adjointLinearAt heis polyAlg gH
        (Additive.ofMul ⟨xH, xH_mem⟩ : LieVecAt heis polyAlg))).1) =
      ((epsT 1, 0, -epsT X) : _ × _ × _) := by
  have hX : ((λ_ polyAlg).inv ≫
      (CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom ℚ ℚ ℚ) ▷ polyAlg)).hom X =
      (1 : DualNumber ℚ) ⊗ₜ[ℚ] (X : ℚ[X]) := by
    change Algebra.TensorProduct.map (TrivSqZeroExt.inlAlgHom ℚ ℚ ℚ) (AlgHom.id ℚ ℚ[X])
      ((1 : ℚ) ⊗ₜ[ℚ] X) = _
    simp
  change (show Heis (DualNumber ℚ ⊗[ℚ] ℚ[X]) from
      ((((λ_ polyAlg).inv ≫ (CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom ℚ ℚ ℚ) ▷ polyAlg)).hom 0,
        ((λ_ polyAlg).inv ≫ (CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom ℚ ℚ ℚ) ▷ polyAlg)).hom X,
        ((λ_ polyAlg).inv ≫ (CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom ℚ ℚ ℚ) ▷ polyAlg)).hom 0) :
        _ × _ × _)) * (show Heis (DualNumber ℚ ⊗[ℚ] ℚ[X]) from xH) *
      (show Heis (DualNumber ℚ ⊗[ℚ] ℚ[X]) from
      ((((λ_ polyAlg).inv ≫ (CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom ℚ ℚ ℚ) ▷ polyAlg)).hom 0,
        ((λ_ polyAlg).inv ≫ (CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom ℚ ℚ ℚ) ▷ polyAlg)).hom X,
        ((λ_ polyAlg).inv ≫ (CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom ℚ ℚ ℚ) ▷ polyAlg)).hom 0) :
        _ × _ × _))⁻¹ = _
  rw [map_zero, hX, heis_mul_def, heis_mul_def, heis_inv_def]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [xH]
  · simp [xH]
  · simp only [xH, zero_add, zero_mul, add_zero, neg_zero]
    rw [← TensorProduct.tmul_neg, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
      TensorProduct.tmul_neg]

end AlgebraicGroup.LieVecAtExample
