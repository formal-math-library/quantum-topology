import Canon.AlgebraicGeometry.FunctorOfPoints.BaseChange

universe u

open CategoryTheory TensorProduct

noncomputable section

namespace CategoryTheory.Functor.CorepresentableBy.Sanity

variable (K L : Type u) [CommRing K] [CommRing L] [Algebra K L]

/-- Row 1: the demanded statement, for any `X : CommAlgCat K ⥤ Type u`. -/
example {X : CommAlgCat.{u} K ⥤ Type u} {A : CommAlgCat.{u} K} (e : X.CorepresentableBy A) :
    (CommAlgCat.restrictScalarsAlgebraMap K L ⋙ X).CorepresentableBy
      (CommAlgCat.of L (L ⊗[K] A)) :=
  e.baseChange K L

/-- Row 2: the group case is recovered with `X = G ⋙ forget GrpCat`, in the type of the standing
`CommAlgCat.corepresentableByBaseChange`. -/
example {G : CommAlgCat.{u} K ⥤ GrpCat.{u}} {A : CommAlgCat.{u} K}
    (e : (G ⋙ forget GrpCat).CorepresentableBy A) :
    ((CommAlgCat.restrictScalarsAlgebraMap K L ⋙ G) ⋙ forget GrpCat).CorepresentableBy
      (CommAlgCat.of L (L ⊗[K] A)) :=
  e.baseChange K L

/-- Row 3: on the group case it agrees with the standing group form, by `rfl`. -/
example {G : CommAlgCat.{u} K ⥤ GrpCat.{u}} {A : CommAlgCat.{u} K}
    (e : (G ⋙ forget GrpCat).CorepresentableBy A) (B : CommAlgCat.{u} L) :
    (e.baseChange K L).homEquiv (Y := B) =
      (CommAlgCat.corepresentableByBaseChange K L e).homEquiv := rfl

/-- Row 4: `X_L` is corepresentable when `X` is. -/
example {X : CommAlgCat.{u} K ⥤ Type u} [X.IsCorepresentable] :
    (CommAlgCat.restrictScalarsAlgebraMap K L ⋙ X).IsCorepresentable :=
  (X.corepresentableBy.baseChange K L).isCorepresentable

/-- Row 5: the source's formula `X_{k'}(R') = X(R')` holds on points by `rfl`. -/
example (X : CommAlgCat.{u} K ⥤ Type u) (B : CommAlgCat.{u} L) :
    (CommAlgCat.restrictScalarsAlgebraMap K L ⋙ X).obj B =
      X.obj ((CommAlgCat.restrictScalarsAlgebraMap K L).obj B) := rfl

/-- Row 6: an inhabitant, `𝔾_m` over `K` (Torus.lean), base-changed to `L`. -/
example : ((CommAlgCat.restrictScalarsAlgebraMap K L ⋙
      AlgebraicGeometry.AffineGroupScheme.multiplicativeGroup K) ⋙ forget GrpCat).CorepresentableBy
      (CommAlgCat.of L (L ⊗[K] MonoidAlgebra K (Multiplicative ℤ))) :=
  (AlgebraicGeometry.AffineGroupScheme.multiplicativeGroupCorepresentableBy K).baseChange K L

/-- `a ↦ 1 ⊗ a`, that is `Algebra.TensorProduct.includeRight`, as a morphism of `K`-algebras from
`A` to `L ⊗_K A` viewed as a `K`-algebra through `K → L`. Not in the source.
Catalogue: nt-con-base-change-of-affine-schemes. -/
def includeRightHom (A : CommAlgCat.{u} K) :
    A ⟶ (CommAlgCat.restrictScalarsAlgebraMap K L).obj (CommAlgCat.of L (L ⊗[K] A)) :=
  let f : A →+* L ⊗[K] A := (Algebra.TensorProduct.includeRight (R := K) (A := L) (B := A))
  letI : Algebra K (L ⊗[K] A) := Algebra.compHom _ (algebraMap K L)
  CommAlgCat.ofHom
    { toRingHom := f
      commutes' := fun r => by
        change (1 : L) ⊗ₜ[K] (algebraMap K A r) = (algebraMap K L r) ⊗ₜ[K] (1 : A)
        rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
          Algebra.algebraMap_eq_smul_one] }

example {X : CommAlgCat.{u} K ⥤ Type u} {A : CommAlgCat.{u} K} (e : X.CorepresentableBy A) :
    (e.baseChange K L).homEquiv (𝟙 (CommAlgCat.of L (L ⊗[K] A))) =
      X.map (includeRightHom K L A) (e.homEquiv (𝟙 A)) := by
  rw [← e.homEquiv_eq]
  exact congrArg e.homEquiv rfl

end CategoryTheory.Functor.CorepresentableBy.Sanity

#print axioms CategoryTheory.Functor.CorepresentableBy.baseChange
