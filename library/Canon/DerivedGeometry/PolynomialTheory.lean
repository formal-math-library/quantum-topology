import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Data.Matrix.Basic
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Functor.Category

/-!
# Polynomial algebras and free modules over them

The two categories from which animated algebras and their connective modules are generated: the
category of polynomial algebras in finitely many variables, and the category of pairs of such an
algebra and a finitely generated free module over it.

## Main definitions

* `DerivedGeometry.PolynomialAlgebraCat k`: polynomial `k`-algebras in finitely many variables.
* `DerivedGeometry.PolynomialModuleCat k`: pairs of such an algebra and a free module of finite
  rank over it.
* `DerivedGeometry.PolynomialModuleCat.differentials`: the functor that takes a polynomial
  algebra to the pair of itself and its module of differentials, free on the differentials of
  the variables.
-/

universe u

open CategoryTheory MvPolynomial

namespace DerivedGeometry

variable (k : Type u) [CommRing k]

/-- The category of polynomial `k`-algebras in finitely many variables: an object is a number
`n` of variables, standing for `k[x_1, …, x_n]`, and a morphism is a map of `k`-algebras.

See more: lurie-sag, Construction 25.1.1.1 -/
structure PolynomialAlgebraCat (k : Type u) [CommRing k] where
  /-- The number of variables. -/
  arity : ℕ

namespace PolynomialAlgebraCat

variable {k}

/-- The polynomial algebra of an object.

See more: lurie-sag, Construction 25.1.1.1 -/
abbrev Ring (R : PolynomialAlgebraCat k) : Type u :=
  MvPolynomial (Fin R.arity) k

noncomputable instance : Category.{u} (PolynomialAlgebraCat k) where
  Hom R S := R.Ring →ₐ[k] S.Ring
  id R := AlgHom.id k R.Ring
  comp f g := g.comp f

/-- The coproduct of two polynomial algebras: the variables are put side by side. -/
abbrev sum (R S : PolynomialAlgebraCat k) : PolynomialAlgebraCat k :=
  ⟨R.arity + S.arity⟩

/-- The inclusion of the first summand of a coproduct. -/
noncomputable def inl (R S : PolynomialAlgebraCat k) : R ⟶ R.sum S :=
  rename (Fin.castAdd S.arity)

/-- The inclusion of the second summand of a coproduct. -/
noncomputable def inr (R S : PolynomialAlgebraCat k) : S ⟶ R.sum S :=
  rename (Fin.natAdd R.arity)

/-- The presheaf of sets of points of a commutative algebra on polynomial algebras: the algebra
maps from a polynomial algebra, acting by composition.

See more: lurie-sag, Remark 25.1.1.3 -/
noncomputable def points (A : Type u) [CommRing A] [Algebra k A] :
    (PolynomialAlgebraCat k)ᵒᵖ ⥤ Type u where
  obj R := R.unop.Ring →ₐ[k] A
  map f := ↾fun φ => φ.comp f.unop

end PolynomialAlgebraCat

/-- The category of pairs of a polynomial `k`-algebra in finitely many variables and a free
module of finite rank over it. An object is a pair of numbers, of variables and of basis
vectors; a morphism to another pair is a map of algebras `f` together with a map of the modules
that is linear along `f`, recorded by the matrix of the images of the basis vectors.

See more: lurie-sag, Notation 25.2.1.1 -/
structure PolynomialModuleCat (k : Type u) [CommRing k] where
  /-- The algebra. -/
  algebra : PolynomialAlgebraCat k
  /-- The rank of the free module. -/
  rank : ℕ

namespace PolynomialModuleCat

variable {k}

/-- A morphism of pairs: a map of algebras and the matrix of a semilinear map along it, whose
rows are the images of the basis vectors. -/
@[ext]
structure Hom (P Q : PolynomialModuleCat k) where
  /-- The map of algebras. -/
  algebraMap : P.algebra.Ring →ₐ[k] Q.algebra.Ring
  /-- The images of the basis vectors, in coordinates. -/
  matrix : Matrix (Fin P.rank) (Fin Q.rank) Q.algebra.Ring

noncomputable instance : Category.{u} (PolynomialModuleCat k) where
  Hom := Hom
  id P := { algebraMap := AlgHom.id k P.algebra.Ring, matrix := 1 }
  comp f g := ⟨g.algebraMap.comp f.algebraMap, f.matrix.map g.algebraMap * g.matrix⟩
  id_comp f := by
    refine Hom.ext (AlgHom.comp_id _) ?_
    change (1 : Matrix _ _ _).map f.algebraMap * f.matrix = f.matrix
    rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
  comp_id f := by
    refine Hom.ext (AlgHom.id_comp _) ?_
    change f.matrix.map id * 1 = f.matrix
    rw [Matrix.map_id, Matrix.mul_one]
  assoc f g h := by
    refine Hom.ext (AlgHom.comp_assoc _ _ _).symm ?_
    change (f.matrix.map g.algebraMap * g.matrix).map h.algebraMap * h.matrix =
      f.matrix.map (h.algebraMap ∘ g.algebraMap) *
        (g.matrix.map h.algebraMap * h.matrix)
    rw [Matrix.map_mul, Matrix.map_map, Matrix.mul_assoc]

@[ext]
theorem hom_ext {P Q : PolynomialModuleCat k} {f g : P ⟶ Q}
    (h₁ : f.algebraMap = g.algebraMap) (h₂ : f.matrix = g.matrix) : f = g :=
  Hom.ext h₁ h₂

@[simp]
theorem id_algebraMap (P : PolynomialModuleCat k) :
    (𝟙 P : P ⟶ P).algebraMap = AlgHom.id k P.algebra.Ring :=
  rfl

@[simp]
theorem id_matrix (P : PolynomialModuleCat k) : (𝟙 P : P ⟶ P).matrix = 1 :=
  rfl

@[simp]
theorem comp_algebraMap {P Q R : PolynomialModuleCat k} (f : P ⟶ Q) (g : Q ⟶ R) :
    (f ≫ g).algebraMap = g.algebraMap.comp f.algebraMap :=
  rfl

@[simp]
theorem comp_matrix {P Q R : PolynomialModuleCat k} (f : P ⟶ Q) (g : Q ⟶ R) :
    (f ≫ g).matrix = f.matrix.map g.algebraMap * g.matrix :=
  rfl

/-- The coproduct of two pairs: variables and basis vectors are put side by side. -/
abbrev sum (P Q : PolynomialModuleCat k) : PolynomialModuleCat k :=
  ⟨P.algebra.sum Q.algebra, P.rank + Q.rank⟩

/-- The inclusion of the first summand of a coproduct. -/
noncomputable def inl (P Q : PolynomialModuleCat k) : P ⟶ P.sum Q :=
  { algebraMap := P.algebra.inl Q.algebra,
    matrix := Matrix.of fun i j => if j = Fin.castAdd Q.rank i then 1 else 0 }

/-- The inclusion of the second summand of a coproduct. -/
noncomputable def inr (P Q : PolynomialModuleCat k) : Q ⟶ P.sum Q :=
  { algebraMap := P.algebra.inr Q.algebra,
    matrix := Matrix.of fun i j => if j = Fin.natAdd P.rank i then 1 else 0 }

variable (k)

/-- The functor that takes an algebra to the pair of itself and the zero module.

See more: lurie-sag, Notation 25.2.1.1 -/
noncomputable def zeroModule : PolynomialAlgebraCat k ⥤ PolynomialModuleCat k where
  obj R := { algebra := R, rank := 0 }
  map f := { algebraMap := f, matrix := 0 }
  map_id _ := hom_ext rfl (Matrix.ext fun i => i.elim0)
  map_comp _ _ := hom_ext rfl (Matrix.ext fun i => i.elim0)

variable {k}

/-- The Jacobian matrix of a map of polynomial algebras. -/
noncomputable def jacobian {R S : PolynomialAlgebraCat k} (f : R.Ring →ₐ[k] S.Ring) :
    Matrix (Fin R.arity) (Fin S.arity) S.Ring :=
  Matrix.of fun i j => pderiv j (f (X i))

/-- The chain rule: a partial derivative of the image of `p` under a map of polynomial
algebras is the sum over the variables of the image of the partial derivative of `p` times the
derivative of the image of the variable. -/
theorem pderiv_algHom_apply {n m : ℕ}
    (f : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin m) k) (j : Fin m)
    (p : MvPolynomial (Fin n) k) :
    pderiv j (f p) = ∑ l, f (pderiv l p) * pderiv j (f (X l)) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp [← algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, pderiv_mul, hp, pderiv_X, map_add, add_mul, Finset.sum_mul,
      Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun l _ => by ring
    · rw [Finset.sum_eq_single i]
      · simp
      · intro l _ hl
        simp [Pi.single_eq_of_ne (Ne.symm hl)]
      · simp

theorem jacobian_id (R : PolynomialAlgebraCat k) : jacobian (AlgHom.id k R.Ring) = 1 := by
  classical
  refine Matrix.ext fun i j => ?_
  change pderiv j (X i) = _
  rw [pderiv_X, Matrix.one_apply, Pi.single_apply]

/-- The Jacobian matrix of a map that renames variables. -/
theorem jacobian_rename {R S : PolynomialAlgebraCat k} (e : Fin R.arity → Fin S.arity) :
    jacobian (R := R) (S := S) (rename e) = Matrix.of fun i j => if j = e i then 1 else 0 := by
  classical
  refine Matrix.ext fun i j => ?_
  change pderiv j (rename e (X i)) = _
  rw [rename_X, pderiv_X, Pi.single_apply, Matrix.of_apply]
  exact if_congr eq_comm rfl rfl

theorem jacobian_comp {R S T : PolynomialAlgebraCat k} (f : R.Ring →ₐ[k] S.Ring)
    (g : S.Ring →ₐ[k] T.Ring) : jacobian (g.comp f) = (jacobian f).map g * jacobian g :=
  Matrix.ext fun i j => pderiv_algHom_apply g j (f (X i))

variable (k)

/-- The functor that takes a polynomial algebra `R` to the pair of `R` and its module of
differentials relative to `k`, free on the differentials of the variables; a map acts on these
by its Jacobian matrix.

See more: lurie-sag, Construction 25.3.1.6 -/
noncomputable def differentials : PolynomialAlgebraCat k ⥤ PolynomialModuleCat k where
  obj R := { algebra := R, rank := R.arity }
  map f := { algebraMap := f, matrix := jacobian f }
  map_id R := hom_ext rfl (jacobian_id R)
  map_comp f g := hom_ext rfl (jacobian_comp f g)

/-- The natural map from the pair with zero module to the pair with the differentials. -/
noncomputable def toDifferentials : zeroModule k ⟶ differentials k where
  app R := { algebraMap := AlgHom.id k R.Ring, matrix := 0 }
  naturality _ _ f := hom_ext ((AlgHom.id_comp f).trans (AlgHom.comp_id f).symm) (by simp)

/-- The natural map that sends every differential to zero. -/
noncomputable def ofDifferentials : differentials k ⟶ zeroModule k where
  app R := { algebraMap := AlgHom.id k R.Ring, matrix := 0 }
  naturality _ _ f := hom_ext ((AlgHom.id_comp f).trans (AlgHom.comp_id f).symm) (by simp)

theorem toDifferentials_comp_ofDifferentials :
    toDifferentials k ≫ ofDifferentials k = 𝟙 (zeroModule k) := by
  ext R : 2
  exact hom_ext (AlgHom.comp_id _) (Matrix.ext fun i => i.elim0)

variable {k}

section points

variable (A : Type u) [CommRing A] [Algebra k A] (M : Type u) [AddCommGroup M] [Module A M]

/-- The presheaf of sets of points of an algebra and a module on pairs of a polynomial algebra
and a free module: a map of algebras with the images of the basis vectors, on which a morphism of
pairs acts by composition and by its matrix.

See more: lurie-sag, Notation 25.2.1.1 -/
noncomputable def points : (PolynomialModuleCat k)ᵒᵖ ⥤ Type u where
  obj P := (P.unop.algebra.Ring →ₐ[k] A) × (Fin P.unop.rank → M)
  map f := ↾fun x => (x.1.comp f.unop.algebraMap,
    fun i => ∑ j, x.1 (f.unop.matrix i j) • x.2 j)
  map_id P := by
    apply ConcreteCategory.hom_ext
    intro (x : (P.unop.algebra.Ring →ₐ[k] A) × (Fin P.unop.rank → M))
    refine Prod.ext (AlgHom.comp_id x.1) (funext fun i => ?_)
    change (∑ j, x.1 ((1 : Matrix _ _ _) i j) • x.2 j) = x.2 i
    simp [Matrix.one_apply, apply_ite x.1, ite_smul]
  map_comp {P Q R} f g := by
    apply ConcreteCategory.hom_ext
    intro (x : (P.unop.algebra.Ring →ₐ[k] A) × (Fin P.unop.rank → M))
    refine Prod.ext (AlgHom.comp_assoc _ _ _).symm (funext fun i => ?_)
    change (∑ j, x.1 ((g.unop.matrix.map f.unop.algebraMap * f.unop.matrix) i j) • x.2 j) =
      ∑ l, x.1 (f.unop.algebraMap (g.unop.matrix i l)) • ∑ j, x.1 (f.unop.matrix l j) • x.2 j
    simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul, Finset.sum_smul,
      Finset.smul_sum, smul_smul]
    exact Finset.sum_comm

end points

end PolynomialModuleCat

end DerivedGeometry
