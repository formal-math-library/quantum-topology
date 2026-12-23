/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.Idempotents
import Canon.Lemmas.KTheory.NonUnitalMap
import Mathlib.Algebra.SkewMonoidAlgebra.Basic

/-!
# Equivariant `K_0` of a finite group and the skew group algebra

Let a finite group `G` act on a complex algebra `R`.  A module over `R` with a compatible action
of `G` is a module over the skew group algebra `R ⋊ G`, whose elements are the sums `∑ r_g g`
with `g r = g(r) g`.  So the equivariant `K_0` of `R` is `K_0` of the algebra `R ⋊ G`, as Green
and Julg proved for compact groups.  Here `K_0` of an algebra is the equivariant `K_0` of the
trivial group.

In terms of matrices, an idempotent `e` with a representation `ρ` goes to the idempotent
`|G|⁻¹ ∑ e ρ(g) g`, and an idempotent over `R ⋊ G` goes to the matrix over `R` of its left
multiplication on the copies of `R ⋊ G = R ⊗ ℂ[G]`.

## Main results

* `Checks.GreenJulg.addEquiv`: the isomorphism from the equivariant `K_0` to `K_0` of the skew
  group algebra.
* `Checks.GreenJulg.addEquiv_of`: its value at the class of an equivariant idempotent.
* `Checks.GreenJulg.addEquiv_map`: it commutes with the equivariant maps of algebras.
* `Checks.GreenJulg.map_ker`: so it takes the kernel of such a map to the kernel of the map of
  `K_0` of the skew group algebras.
-/

noncomputable section

open KTheory Matrix

namespace Checks.GreenJulg

variable {G R ι κ τ : Type*} [Semiring R]

/-! ### Matrices over the skew group algebra -/

/-- The matrix of the coefficients at `g` of a matrix over the skew group algebra. -/
def coeffs (M : Matrix κ ι (SkewMonoidAlgebra R G)) (g : G) : Matrix κ ι R :=
  M.map fun a => a.coeff g

/-- A matrix over the skew group algebra is determined by its coefficients. -/
theorem ext_coeffs {M N : Matrix κ ι (SkewMonoidAlgebra R G)}
    (h : ∀ g, coeffs M g = coeffs N g) : M = N :=
  Matrix.ext fun i j => SkewMonoidAlgebra.ext fun g => congrFun (congrFun (h g) i) j

/-- The matrix over `R` of the left multiplication by a matrix over the skew group algebra. -/
def induced [Group G] [SMul G R] (M : Matrix κ ι (SkewMonoidAlgebra R G)) :
    Matrix (κ × G) (ι × G) R :=
  of fun p q => p.2 • (M p.1 q.1).coeff (p.2⁻¹ * q.2)

section Mul

variable [Group G] [MulSemiringAction G R] [Fintype G] [Fintype ι]

omit [Fintype ι] in
/-- The coefficients of a product in the skew group algebra of a finite group. -/
theorem coeff_mul (a b : SkewMonoidAlgebra R G) (k : G) :
    (a * b).coeff k = ∑ g, a.coeff g * g • b.coeff (g⁻¹ * k) :=
  (SkewMonoidAlgebra.coeff_mul_left _ _ k).trans (Finsupp.sum_fintype _ _ fun _ => zero_mul _)

/-- The coefficients of a product of matrices over the skew group algebra. -/
theorem coeffs_mul (M : Matrix κ ι (SkewMonoidAlgebra R G))
    (N : Matrix ι τ (SkewMonoidAlgebra R G)) (k : G) :
    coeffs (M * N) k = ∑ g, coeffs M g * (coeffs N (g⁻¹ * k)).map (g • ·) := by
  ext i j
  rw [Matrix.sum_apply]
  simp only [coeffs, map_apply, mul_apply]
  rw [Finset.sum_comm]
  refine (map_sum (SkewMonoidAlgebra.coeffAddEquiv (k := R) (G := G)) _ _ ▸
    Finsupp.finsetSum_apply _ _ k : _).trans (Finset.sum_congr rfl fun l _ => coeff_mul _ _ k)

/-- The matrix of the left multiplication by a product is the product of the matrices. -/
theorem induced_mul (M : Matrix κ ι (SkewMonoidAlgebra R G))
    (N : Matrix ι τ (SkewMonoidAlgebra R G)) : induced (M * N) = induced M * induced N := by
  ext p q
  have h : ∀ k, ((M * N) p.1 q.1).coeff k =
      ∑ g, ∑ l, (M p.1 l).coeff g * g • (N l q.1).coeff (g⁻¹ * k) := fun k => by
    have h := congrFun (congrFun (coeffs_mul M N k) p.1) q.1
    rw [Matrix.sum_apply] at h
    simpa only [coeffs, map_apply, mul_apply] using h
  simp only [induced, of_apply, h, Finset.smul_sum, smul_mul']
  rw [mul_apply, Fintype.sum_prod_type_right]
  refine Fintype.sum_equiv (Equiv.mulLeft p.2) _ _ fun g => Finset.sum_congr rfl fun l _ => ?_
  simp [smul_smul, mul_assoc]

/-- The matrix of the left multiplication by an idempotent is idempotent. -/
theorem isIdempotentElem_induced {e : Matrix ι ι (SkewMonoidAlgebra R G)}
    (he : IsIdempotentElem e) : IsIdempotentElem (induced e) :=
  (induced_mul e e).symm.trans (congrArg _ he.eq)

end Mul

/-! ### The average of an equivariant matrix -/

section Average

variable [Algebra ℂ R] [Fintype G] [Fintype ι]

/-- The matrix `|G|⁻¹ ∑ u ρ(g) g` over the skew group algebra. -/
def average (ρ : G → Matrix ι ι ℂ) (u : Matrix κ ι R) : Matrix κ ι (SkewMonoidAlgebra R G) :=
  of fun i j => ⟨Finsupp.equivFunOnFinite.symm fun g =>
    ((Fintype.card G : ℂ)⁻¹ • (u * (ρ g).map (algebraMap ℂ R))) i j⟩

/-- The coefficients of the average. -/
theorem coeffs_average (ρ : G → Matrix ι ι ℂ) (u : Matrix κ ι R) (g : G) :
    coeffs (average ρ u) g = (Fintype.card G : ℂ)⁻¹ • (u * (ρ g).map (algebraMap ℂ R)) :=
  rfl

variable [Group G] [DecidableEq ι] [Fintype κ]

/-- The average of a block diagonal matrix is block diagonal. -/
theorem average_blockRep [DecidableEq κ] (ρ : G →* Matrix ι ι ℂ) (σ : G →* Matrix κ κ ℂ)
    (e : Matrix ι ι R) (f : Matrix κ κ R) :
    average (blockRep ρ σ) (fromBlocks e 0 0 f) =
      fromBlocks (average ρ e) 0 0 (average σ f) := by
  refine ext_coeffs fun g => ?_
  rw [coeffs_average, blockRep_apply, fromBlocks_map, fromBlocks_multiply, fromBlocks_smul]
  ext (i | i) (j | j) <;> simp [coeffs, average, Matrix.map_zero _ (map_zero _)]

variable [MulSemiringAction G R] {α : G →* (R →ₐ[ℂ] R)} (hα : ∀ g r, α g r = g • r)

include hα

/-- The average respects the products of equivariant matrices. -/
theorem average_mul {ρ : G →* Matrix ι ι ℂ} {σ : G → Matrix κ κ ℂ} {u : Matrix κ ι R}
    (hu : Intertwines α σ ρ u) (v : Matrix τ κ R) :
    average σ v * average ρ u = average ρ (v * u) := by
  refine ext_coeffs fun k => ?_
  simp only [coeffs_mul, coeffs_average]
  have h : ∀ g, ((Fintype.card G : ℂ)⁻¹ • (v * (σ g).map (algebraMap ℂ R))) *
      ((Fintype.card G : ℂ)⁻¹ • (u * (ρ (g⁻¹ * k)).map (algebraMap ℂ R))).map (g • ·) =
      (Fintype.card G : ℂ)⁻¹ • (Fintype.card G : ℂ)⁻¹ • (v * u * (ρ k).map (algebraMap ℂ R)) := by
    intro g
    have hs : ((ρ (g⁻¹ * k)).map (algebraMap ℂ R)).map (α g) =
        (ρ (g⁻¹ * k)).map (algebraMap ℂ R) := by
      ext i j
      simp only [map_apply, AlgHom.commutes]
    rw [← (funext (hα g) : ⇑(α g) = (g • ·)), Matrix.map_smul (α g) _ (map_smul (α g) _),
      Matrix.map_mul, hs, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc v,
      ← Matrix.mul_assoc _ (u.map (α g)), hu g, Matrix.mul_assoc u, ← Matrix.map_mul, ← map_mul,
      mul_inv_cancel_left, Matrix.mul_assoc v]
  rw [Finset.sum_congr rfl fun g _ => h g, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]

omit [Fintype κ] in
/-- The average of an equivariant idempotent is idempotent. -/
theorem isIdempotentElem_average {ρ : G →* Matrix ι ι ℂ} {e : Matrix ι ι R}
    (he : IsIdempotentElem e) (hρ : Intertwines α ρ ρ e) : IsIdempotentElem (average ρ e) :=
  (average_mul hα hρ e).trans (congrArg _ he.eq)

end Average

/-! ### Maps of algebras -/

section Map

variable {S : Type*} [Semiring S] [Algebra ℂ R] [Algebra ℂ S] [Group G] [Fintype G]
  [MulSemiringAction G R] [MulSemiringAction G S] [SMulCommClass G ℂ R] [SMulCommClass G ℂ S]
  (f : R →ₐ[ℂ] S) (hf : ∀ (g : G) r, f (g • r) = g • f r)

/-- The map of skew group algebras given by an equivariant map of algebras. -/
def skewMap : SkewMonoidAlgebra R G →ₐ[ℂ] SkewMonoidAlgebra S G where
  toFun a := ⟨a.coeff.mapRange f (map_zero f)⟩
  map_one' := by
    classical
    ext g
    simp [Finsupp.single_apply]
  map_mul' a b := by
    ext k
    simp [coeff_mul, hf]
  map_zero' := by
    ext g
    simp
  map_add' a b := by
    ext g
    simp
  commutes' z := by
    classical
    ext g
    simp [SkewMonoidAlgebra.coe_algebraMap]

/-- The average commutes with an equivariant map of algebras. -/
theorem average_map [Fintype ι] (ρ : G → Matrix ι ι ℂ) (u : Matrix κ ι R) :
    (average ρ u).map (skewMap f hf) = average ρ (u.map f) := by
  refine ext_coeffs fun g => ?_
  have h : ((ρ g).map (algebraMap ℂ R)).map f = (ρ g).map (algebraMap ℂ S) := by
    ext i j
    simp
  rw [coeffs_average, ← h, ← Matrix.map_mul, ← Matrix.map_smul f _ (map_smul f _)]
  rfl

end Map

/-- Every action by algebra maps is given by an action that commutes with the scalars. -/
theorem exists_smul_eq [Group G] [Algebra ℂ R] (α : G →* (R →ₐ[ℂ] R)) :
    ∃ _ : MulSemiringAction G R, SMulCommClass G ℂ R ∧ ∀ g r, α g r = g • r :=
  let _ : MulSemiringAction G R :=
    { smul := fun g r => α g r
      one_smul := fun r => DFunLike.congr_fun (map_one α) r
      mul_smul := fun g h r => DFunLike.congr_fun (map_mul α g h) r
      smul_zero := fun g => map_zero (α g)
      smul_add := fun g => map_add (α g)
      smul_one := fun g => map_one (α g)
      smul_mul := fun g => map_mul (α g) }
  ⟨_, ⟨fun g z r => map_smul (α g) z r⟩, fun _ _ => rfl⟩

/-! ### The regular representation -/

section Regular

variable [Group G]

/-- The permutation of the copies of `G` given by the left multiplication by `g`. -/
@[simps]
def shift (ι : Type*) (g : G) : ι × G ≃ ι × G where
  toFun p := (p.1, g * p.2)
  invFun p := (p.1, g⁻¹ * p.2)
  left_inv p := by simp
  right_inv p := by simp

variable [Fintype G] [DecidableEq G]

/-- The sum of the copies of the regular representation of `G` that are numbered by `ι`. -/
def regular (ι : Type*) [Fintype ι] [DecidableEq ι] : G →* Matrix (ι × G) (ι × G) ℂ where
  toFun g := (1 : Matrix (ι × G) (ι × G) ℂ).submatrix (shift ι g).symm (Equiv.refl _)
  map_one' := by
    ext p q
    simp [one_apply]
  map_mul' g h := by
    rw [one_submatrix_mul]
    ext p q
    simp [one_apply, mul_assoc]

variable [Algebra ℂ R] [Fintype ι] [DecidableEq ι]

/-- The regular representation as matrices over an algebra. -/
theorem regular_map (g : G) :
    (regular ι g).map (algebraMap ℂ R) =
      (1 : Matrix (ι × G) (ι × G) R).submatrix (shift ι g).symm (Equiv.refl _) := by
  rw [← Matrix.map_one (algebraMap ℂ R) (map_zero _) (map_one _)]
  rfl

/-- The matrix of the left multiplication is equivariant for the regular representation. -/
theorem intertwines_induced [Fintype κ] [DecidableEq κ] [MulSemiringAction G R]
    {α : G →* (R →ₐ[ℂ] R)} (hα : ∀ g r, α g r = g • r) (M : Matrix κ ι (SkewMonoidAlgebra R G)) :
    Intertwines α (regular κ) (regular ι) (induced M) := by
  intro g
  rw [regular_map, regular_map, one_submatrix_mul, mul_submatrix_one]
  ext p q
  simp [induced, hα, smul_smul, mul_assoc]

end Regular

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-! ### Classes in `K_0` of an algebra -/

section Unit

variable {S : Type*} [Semiring S] [Algebra ℂ S]

/-- For the trivial group every matrix is equivariant. -/
theorem intertwines_unit (σ : Unit →* Matrix κ κ ℂ) (ρ : Unit →* Matrix ι ι ℂ)
    (u : Matrix κ ι S) : Intertwines (1 : Unit →* (S →ₐ[ℂ] S)) σ ρ u := fun g => by
  rw [Subsingleton.elim g 1, map_one, map_one, map_one,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.one_mul, Matrix.mul_one]
  rfl

/-- The class in `K_0` of a complex algebra of an idempotent matrix. -/
def classOf (e : Matrix ι ι S) (he : IsIdempotentElem e) :
    equivariantK0 (1 : Unit →* (S →ₐ[ℂ] S)) :=
  idemClass _ (1 : Unit →* Matrix ι ι ℂ) continuous_const e he (intertwines_unit _ _ e)

/-- Idempotent matrices `v u` and `u v` have the same class. -/
theorem classOf_congr {e : Matrix ι ι S} {f : Matrix κ κ S} (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) (u : Matrix κ ι S) (v : Matrix ι κ S) (hvu : v * u = e)
    (huv : u * v = f) : classOf e he = classOf f hf :=
  idemClass_congr continuous_const continuous_const he hf _ _
    ⟨u, v, hvu, huv, intertwines_unit _ _ u, intertwines_unit _ _ v⟩

/-- An equivariant idempotent of the trivial group has the class of its matrix. -/
theorem classOf_matrix (Q : EquivariantIdempotent (1 : Unit →* (S →ₐ[ℂ] S))) :
    classOf Q.matrix Q.isIdempotentElem = equivariantK0.of Q :=
  (idemClass_congr continuous_const Q.continuous_rep _ _ _ _
    ⟨_, _, Q.isIdempotentElem, Q.isIdempotentElem, intertwines_unit _ _ _,
      intertwines_unit _ _ _⟩).trans (idemClass_matrix Q)

/-- The class of a block diagonal matrix is the sum of the classes of the blocks. -/
theorem classOf_fromBlocks {e : Matrix ι ι S} {f : Matrix κ κ S} (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) :
    classOf (fromBlocks e 0 0 f) (isIdempotentElem_fromBlocks he hf) =
      classOf e he + classOf f hf := by
  let ρ : Unit →* Matrix ι ι ℂ := 1
  let σ : Unit →* Matrix κ κ ℂ := 1
  have hM := isIdempotentElem_fromBlocks he hf
  exact (idemClass_congr continuous_const (continuous_blockRep (ρ := ρ) (π := σ) continuous_const
    continuous_const) hM hM _ (intertwines_unit _ _ _)
      ⟨_, _, hM.eq, hM.eq, intertwines_unit _ _ _, intertwines_unit _ _ _⟩).trans
    (idemClass_fromBlocks (ρ := ρ) (π := σ) continuous_const continuous_const he hf
      (intertwines_unit _ _ e) (intertwines_unit _ _ f))

omit [DecidableEq ι] in
/-- The image of an idempotent matrix under a map of algebras is idempotent. -/
theorem isIdempotentElem_map {T : Type*} [Semiring T] [Algebra ℂ T] {e : Matrix ι ι S}
    (he : IsIdempotentElem e) (f : S →ₐ[ℂ] T) : IsIdempotentElem (e.map f) :=
  (Matrix.map_mul (f := f)).symm.trans (congrArg (fun M : Matrix ι ι S => M.map f) he.eq)

/-- A map of algebras takes the class of a matrix to the class of its image. -/
theorem map_classOf {T : Type*} [Semiring T] [Algebra ℂ T] (f : S →ₐ[ℂ] T) {e : Matrix ι ι S}
    (he : IsIdempotentElem e) :
    equivariantK0.map f (fun _ _ => rfl) (classOf e he) =
      classOf (e.map f) (isIdempotentElem_map he f) :=
  equivariantK0.lift_of _ _ _ _

end Unit

/-! ### The isomorphism -/

variable [Group G] [Fintype G] [TopologicalSpace G] [Algebra ℂ R] [MulSemiringAction G R]
  {α : G →* (R →ₐ[ℂ] R)} (hα : ∀ g r, α g r = g • r)

section ToSkew

variable [SMulCommClass G ℂ R]

omit [TopologicalSpace G] in
/-- The averages of equivalent equivariant idempotents have the same class. -/
theorem classOf_average_congr {ρ : G →* Matrix ι ι ℂ} {σ : G →* Matrix κ κ ℂ}
    {e : Matrix ι ι R} {f : Matrix κ κ R} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hρ : Intertwines α ρ ρ e) (hσ : Intertwines α σ σ f) (h : IdemEquiv α ρ e σ f) :
    classOf (average ρ e) (isIdempotentElem_average hα he hρ) =
      classOf (average σ f) (isIdempotentElem_average hα hf hσ) := by
  obtain ⟨u, v, hvu, huv, hu, hv⟩ := h
  exact classOf_congr _ _ (average ρ u) (average σ v)
    ((average_mul hα hu v).trans (congrArg _ hvu)) ((average_mul hα hv u).trans (congrArg _ huv))

/-- The homomorphism from the equivariant `K_0` to `K_0` of the skew group algebra. -/
def toSkew : equivariantK0 α →+
    equivariantK0 (1 : Unit →* (SkewMonoidAlgebra R G →ₐ[ℂ] SkewMonoidAlgebra R G)) :=
  equivariantK0.lift
    (fun P => classOf (average P.rep P.matrix)
      (isIdempotentElem_average hα P.isIdempotentElem P.equivariant))
    (fun P Q => classOf_average_congr hα P.isIdempotentElem Q.isIdempotentElem P.equivariant
      Q.equivariant)
    (fun P Q => by
      have hM := isIdempotentElem_fromBlocks P.isIdempotentElem Q.isIdempotentElem
      have hρ : Intertwines α (blockRep P.rep Q.rep) (blockRep P.rep Q.rep)
          (fromBlocks P.matrix 0 0 Q.matrix) :=
        Intertwines.fromBlocks P.equivariant intertwines_zero intertwines_zero Q.equivariant
      refine (classOf_average_congr hα (P.sum Q).isIdempotentElem hM (P.sum Q).equivariant hρ
        (idemEquiv_submatrix finSumFinEquiv.symm hM hρ).symm).trans ?_
      simp only [average_blockRep]
      exact classOf_fromBlocks _ _)

/-- The value at the class of an equivariant idempotent. -/
theorem toSkew_of (P : EquivariantIdempotent α) :
    toSkew hα (equivariantK0.of P) = classOf (average P.rep P.matrix)
      (isIdempotentElem_average hα P.isIdempotentElem P.equivariant) :=
  equivariantK0.lift_of _ _ _ P

/-- The value at the class of an equivariant idempotent matrix on any finite index type. -/
theorem toSkew_idemClass {ρ : G →* Matrix ι ι ℂ} (hρ : Continuous ρ) {e : Matrix ι ι R}
    (he : IsIdempotentElem e) (heq : Intertwines α ρ ρ e) :
    toSkew hα (idemClass α ρ hρ e he heq) =
      classOf (average ρ e) (isIdempotentElem_average hα he heq) :=
  (toSkew_of hα _).trans (classOf_average_congr hα
    (numbered α ρ hρ e he heq).isIdempotentElem he (numbered α ρ hρ e he heq).equivariant heq
    (idemEquiv_numbered α hρ he heq).symm)

end ToSkew

variable [DecidableEq G] [DiscreteTopology G]

/-- The equivariant class of an idempotent matrix over the skew group algebra. -/
def inducedClass (e : Matrix ι ι (SkewMonoidAlgebra R G)) (he : IsIdempotentElem e) :
    equivariantK0 α :=
  idemClass α (regular ι) continuous_of_discreteTopology (induced e) (isIdempotentElem_induced he)
    (intertwines_induced hα e)

/-- Idempotent matrices `v u` and `u v` have the same equivariant class. -/
theorem inducedClass_congr {e : Matrix ι ι (SkewMonoidAlgebra R G)}
    {f : Matrix κ κ (SkewMonoidAlgebra R G)} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (u : Matrix κ ι (SkewMonoidAlgebra R G)) (v : Matrix ι κ (SkewMonoidAlgebra R G))
    (hvu : v * u = e) (huv : u * v = f) : inducedClass hα e he = inducedClass hα f hf :=
  idemClass_congr _ _ _ _ _ _ ⟨induced u, induced v, (induced_mul v u).symm.trans (congrArg _ hvu),
    (induced_mul u v).symm.trans (congrArg _ huv), intertwines_induced hα u,
    intertwines_induced hα v⟩

/-- The equivariant class of a block diagonal matrix is the sum of those of the blocks. -/
theorem inducedClass_fromBlocks {e : Matrix ι ι (SkewMonoidAlgebra R G)}
    {f : Matrix κ κ (SkewMonoidAlgebra R G)} (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    inducedClass hα (fromBlocks e 0 0 f) (isIdempotentElem_fromBlocks he hf) =
      inducedClass hα e he + inducedClass hα f hf := by
  have hM := isIdempotentElem_fromBlocks (isIdempotentElem_induced he) (isIdempotentElem_induced hf)
  have hρ := (intertwines_induced hα e).fromBlocks intertwines_zero intertwines_zero
    (intertwines_induced hα f)
  refine Eq.trans (idemClass_congr _ (continuous_blockRep continuous_of_discreteTopology
    continuous_of_discreteTopology) _ hM _ hρ ?_) (idemClass_fromBlocks _ _ _ _ _ _)
  have h := (idemEquiv_submatrix (Equiv.sumProdDistrib ι κ G) hM hρ).symm
  convert h using 1
  · ext g ⟨i | i, k⟩ ⟨j | j, l⟩ <;> simp [regular, one_apply]
  · ext ⟨i | i, k⟩ ⟨j | j, l⟩ <;> simp [induced]

/-- The idempotent `|G|⁻¹ ∑ e ρ(g) g` has the equivariant class of `e`. -/
theorem inducedClass_average {ρ : G →* Matrix ι ι ℂ} (hρ : Continuous ρ) {e : Matrix ι ι R}
    (he : IsIdempotentElem e) (heq : Intertwines α ρ ρ e) :
    inducedClass hα (average ρ e) (isIdempotentElem_average hα he heq) =
      idemClass α ρ hρ e he heq := by
  let s : G → Matrix ι ι R := fun g => (ρ g).map (algebraMap ℂ R)
  have hs : ∀ g h, s g * s h = s (g * h) := fun g h => by
    simp only [s, ← Matrix.map_mul, map_mul]
  have hs1 : s 1 = 1 := by simp [s, Matrix.map_one _ (map_zero _) (map_one _)]
  have hsα : ∀ g h, (s h).map (α g) = s h := fun g h => by
    ext i j
    simp [s]
  have hse : ∀ g, s g * e.map (α g) = e * s g := heq
  let u : Matrix ι (ι × G) R := of fun i q => (Fintype.card G : ℂ)⁻¹ • (e * s q.2) i q.1
  let v : Matrix (ι × G) ι R := of fun p j => (s p.2⁻¹ * e) p.1 j
  refine idemClass_congr _ _ _ _ _ _ ⟨u, v, ?_, ?_, fun g => ?_, fun g => ?_⟩
  · ext p q
    have h : (v * u) p q = (Fintype.card G : ℂ)⁻¹ • (s p.2⁻¹ * e * (e * s q.2)) p.1 q.1 := by
      rw [mul_apply, mul_apply, Finset.smul_sum]
      simp only [u, v, of_apply, mul_smul_comm]
    have h' : induced (average ρ e) p q =
        (Fintype.card G : ℂ)⁻¹ • ((e * s (p.2⁻¹ * q.2)).map (α p.2)) p.1 q.1 := by
      rw [map_apply, ← map_smul, hα]
      rfl
    have h'' : e.map (α p.2) = s p.2⁻¹ * e * s p.2 := by
      rw [Matrix.mul_assoc, ← hse, ← Matrix.mul_assoc, hs, inv_mul_cancel, hs1, Matrix.one_mul]
    rw [h, h', Matrix.map_mul, hsα, h'', Matrix.mul_assoc _ (s p.2), hs, mul_inv_cancel_left,
      ← Matrix.mul_assoc _ e (s q.2), Matrix.mul_assoc _ e e, he.eq]
  · ext i j
    have h : ∀ g, ∑ l, u i (l, g) * v (l, g) j = (Fintype.card G : ℂ)⁻¹ • e i j := fun g => by
      have h : (e * s g) * (s g⁻¹ * e) = e := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (s g), hs, mul_inv_cancel, hs1, Matrix.one_mul,
          he.eq]
      conv_rhs => rw [← h, mul_apply, Finset.smul_sum]
      simp only [u, v, of_apply, smul_mul_assoc]
    rw [mul_apply, Fintype.sum_prod_type_right, Finset.sum_congr rfl fun g _ => h g,
      Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
      smul_inv_smul₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  · rw [regular_map, mul_submatrix_one]
    ext i q
    have h : s g * (e * s q.2).map (α g) = e * s (g * q.2) := by
      rw [Matrix.map_mul, hsα, ← Matrix.mul_assoc, hse, Matrix.mul_assoc, hs]
    have h' := congrArg ((Fintype.card G : ℂ)⁻¹ • ·) (congrFun (congrFun h i) q.1)
    simp only [mul_apply (M := s g), Finset.smul_sum] at h'
    rw [mul_apply]
    simpa [u, s] using h'
  · rw [regular_map, one_submatrix_mul]
    ext p j
    have h : (s (g⁻¹ * p.2)⁻¹ * e).map (α g) = s p.2⁻¹ * e * s g := by
      rw [Matrix.map_mul, hsα, _root_.mul_inv_rev, inv_inv, ← hs, Matrix.mul_assoc, hse,
        Matrix.mul_assoc]
    refine (congrFun (congrFun h p.1) j).trans ?_
    rw [mul_apply, mul_apply]
    rfl

variable [SMulCommClass G ℂ R]

omit [TopologicalSpace G] [DiscreteTopology G] in
/-- The average of the matrix of the left multiplication by `e` has the class of `e`. -/
theorem classOf_average_induced {e : Matrix ι ι (SkewMonoidAlgebra R G)}
    (he : IsIdempotentElem e) :
    classOf (average (regular ι) (induced e)) (isIdempotentElem_average hα
      (isIdempotentElem_induced he) (intertwines_induced hα e)) = classOf e he := by
  have hsum : ∀ i j, ∑ l, e i l * e l j = e i j := fun i j => by
    rw [← mul_apply, he.eq]
  let u : Matrix ι (ι × G) (SkewMonoidAlgebra R G) :=
    of fun i q => e i q.1 * SkewMonoidAlgebra.single q.2⁻¹ 1
  let v : Matrix (ι × G) ι (SkewMonoidAlgebra R G) :=
    of fun p j => (Fintype.card G : ℂ)⁻¹ • (SkewMonoidAlgebra.single p.2 1 * e p.1 j)
  refine classOf_congr _ _ u v ?_ ?_
  · have h : v * u = of fun p q => (Fintype.card G : ℂ)⁻¹ • (SkewMonoidAlgebra.single p.2 1 *
        (e p.1 q.1 * SkewMonoidAlgebra.single q.2⁻¹ 1)) := by
      ext1 p q
      rw [mul_apply, of_apply, ← hsum p.1 q.1, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum]
      simp only [u, v, of_apply, smul_mul_assoc, mul_assoc]
    refine ext_coeffs fun g => ?_
    rw [h, coeffs_average, regular_map, mul_submatrix_one]
    ext p q
    simp [coeffs, induced, mul_assoc]
  · ext1 i j
    have h : ∀ g l, u i (l, g) * v (l, g) j = (Fintype.card G : ℂ)⁻¹ • (e i l * e l j) := by
      intro g l
      simp only [u, v, of_apply, mul_smul_comm, mul_assoc]
      rw [← mul_assoc (SkewMonoidAlgebra.single g⁻¹ 1), SkewMonoidAlgebra.single_mul_single]
      simp
    simp only [mul_apply, Fintype.sum_prod_type_right, h, ← Finset.smul_sum, hsum]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
      inv_smul_smul₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]

/-- The homomorphism from `K_0` of the skew group algebra to the equivariant `K_0`. -/
def ofSkew : equivariantK0 (1 : Unit →* (SkewMonoidAlgebra R G →ₐ[ℂ] SkewMonoidAlgebra R G)) →+
    equivariantK0 α :=
  equivariantK0.lift (fun Q => inducedClass hα Q.matrix Q.isIdempotentElem)
    (fun P Q ⟨u, v, hvu, huv, _, _⟩ => inducedClass_congr hα _ _ u v hvu huv)
    (fun P Q => by
      have hM := isIdempotentElem_fromBlocks P.isIdempotentElem Q.isIdempotentElem
      obtain ⟨u, v, hvu, huv, -⟩ := idemEquiv_submatrix finSumFinEquiv.symm hM
        (intertwines_unit (blockRep P.rep Q.rep) (blockRep P.rep Q.rep) _)
      exact (inducedClass_congr hα _ hM v u huv hvu).trans (inducedClass_fromBlocks hα _ _))

/-- The value at the class of an idempotent matrix over the skew group algebra. -/
theorem ofSkew_classOf {e : Matrix ι ι (SkewMonoidAlgebra R G)} (he : IsIdempotentElem e) :
    ofSkew hα (classOf e he) = inducedClass hα e he := by
  obtain ⟨u, v, hvu, huv, -⟩ := idemEquiv_numbered 1 (ρ := (1 : Unit →* Matrix ι ι ℂ))
    continuous_const he (intertwines_unit _ _ e)
  exact (equivariantK0.lift_of _ _ _ _).trans (inducedClass_congr hα _ he v u huv hvu)

/-- The theorem of Green and Julg for a finite group: the equivariant `K_0` of a complex algebra
`R` on which a finite group `G` acts is `K_0` of the skew group algebra `R ⋊ G`. -/
def addEquiv : equivariantK0 α ≃+
    equivariantK0 (1 : Unit →* (SkewMonoidAlgebra R G →ₐ[ℂ] SkewMonoidAlgebra R G)) :=
  (toSkew hα).toAddEquiv (ofSkew hα)
    (equivariantK0.hom_ext fun P => by
      rw [AddMonoidHom.comp_apply, toSkew_of, ofSkew_classOf]
      exact (inducedClass_average hα P.continuous_rep P.isIdempotentElem P.equivariant).trans
        (idemClass_matrix P))
    (equivariantK0.hom_ext fun Q => by
      have h : ofSkew hα (equivariantK0.of Q) = _ := equivariantK0.lift_of _ _ _ Q
      rw [AddMonoidHom.comp_apply, h, inducedClass, toSkew_idemClass]
      exact (classOf_average_induced hα Q.isIdempotentElem).trans (classOf_matrix Q))

/-- The isomorphism takes the class of an idempotent `e` with a representation `ρ` to the class of
`|G|⁻¹ ∑ e ρ(g) g`. -/
theorem addEquiv_of (P : EquivariantIdempotent α) :
    addEquiv hα (equivariantK0.of P) = classOf (average P.rep P.matrix)
      (isIdempotentElem_average hα P.isIdempotentElem P.equivariant) :=
  toSkew_of hα P

/-- The isomorphism commutes with the maps induced by an equivariant map of algebras. -/
theorem addEquiv_map {S : Type*} [Semiring S] [Algebra ℂ S] [MulSemiringAction G S]
    [SMulCommClass G ℂ S] {β : G →* (S →ₐ[ℂ] S)} (hβ : ∀ g s, β g s = g • s) (f : R →ₐ[ℂ] S)
    (hf : ∀ (g : G) r, f (g • r) = g • f r) (hf' : ∀ g r, f (α g r) = β g (f r))
    (x : equivariantK0 α) :
    addEquiv hβ (equivariantK0.map f hf' x) =
      equivariantK0.map (skewMap f hf) (fun _ _ => rfl) (addEquiv hα x) := by
  have h : (addEquiv hβ).toAddMonoidHom.comp (equivariantK0.map f hf') =
      (equivariantK0.map (skewMap f hf) fun _ _ => rfl).comp (addEquiv hα).toAddMonoidHom :=
    equivariantK0.hom_ext fun P => by
      have h : equivariantK0.map f hf' (equivariantK0.of P) = _ := equivariantK0.lift_of _ _ _ P
      simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, h, addEquiv_of, map_classOf,
        average_map]
      rfl
  exact DFunLike.congr_fun h x

/-- The isomorphism takes the kernel of the homomorphism of an equivariant map of algebras to the
kernel of that of the map of skew group algebras. -/
theorem map_ker {S : Type*} [Semiring S] [Algebra ℂ S] [MulSemiringAction G S]
    [SMulCommClass G ℂ S] {β : G →* (S →ₐ[ℂ] S)} (hβ : ∀ g s, β g s = g • s) (f : R →ₐ[ℂ] S)
    (hf : ∀ (g : G) r, f (g • r) = g • f r) (hf' : ∀ g r, f (α g r) = β g (f r)) :
    (equivariantK0.map f hf').ker.map (addEquiv hα).toAddMonoidHom =
      (equivariantK0.map (β := (1 : Unit →* _)) (skewMap f hf) fun _ _ => rfl).ker := by
  ext y
  obtain ⟨x, rfl⟩ := (addEquiv hα).surjective y
  rw [AddMonoidHom.mem_ker, ← addEquiv_map hα hβ f hf hf',
    map_eq_zero_iff _ (addEquiv hβ).injective]
  refine ⟨fun ⟨x', hx', he⟩ => ?_, fun hx => ⟨x, hx, rfl⟩⟩
  rwa [← (addEquiv hα).injective he]

end Checks.GreenJulg
