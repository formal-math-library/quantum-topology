import Canon.AlgebraicGeometry.Group.Linear.Torus

universe u

open CategoryTheory TensorProduct

noncomputable section

namespace CategoryTheory.Functor.CorepresentableBy

open CommAlgCat

variable (K L : Type u) [CommRing K] [CommRing L] [Algebra K L]

/-- `X_L := restrictScalarsAlgebraMap K L ⋙ X` is corepresented by `L ⊗_K A` when
`X : CommAlgCat K ⥤ Type u` is corepresented by `A`: `Hom_L(L ⊗_K A, R) ≃ Hom_K(A, R) ≃ X(R)`
for every `L`-algebra `R`, viewed as a `K`-algebra through `K → L`. `K`, `L`, `A` and the test
algebras are commutative and lie in one universe `u`; `X` takes values in any type of that
universe (no group structure is asked). The group form is `CommAlgCat.corepresentableByBaseChange`
of `Canon.AlgebraicGeometry.Group.Linear.Torus`, the case `X = G ⋙ forget GrpCat`; on that case
the two agree by `rfl`.

This is a corepresentability witness for `X_L`, that is, the affineness of `X_{k'}` implied in
the source by its target `AffSch_{k'}`. It is not the source's base change functor: the source
gives that functor only on objects, `X_{k'}(R') = X(R')` (here the composite
`restrictScalarsAlgebraMap K L ⋙ X`, no new declaration), and does not mention `L ⊗_k A`.
See more: Getz–Hahn, p. 8, unnumbered prose (the definition of the base change `X_{k'}` of an
affine scheme along `k → k'`).
Catalogue: nt-con-base-change-of-affine-schemes. -/
def baseChange {X : CommAlgCat.{u} K ⥤ Type u} {A : CommAlgCat.{u} K}
    (e : X.CorepresentableBy A) :
    (restrictScalarsAlgebraMap K L ⋙ X).CorepresentableBy (of L (L ⊗[K] A)) where
  homEquiv {B} :=
    letI : Algebra K B := Algebra.compHom B (algebraMap K L)
    haveI : IsScalarTower K L B := .of_algebraMap_eq' rfl
    (Equiv.mk Hom.hom ofHom (fun _ => rfl) fun _ => rfl).trans <|
      (AlgHom.liftEquiv K L _ B).symm.trans <| (Equiv.mk ofHom Hom.hom (fun _ => rfl)
        fun _ => rfl).trans e.homEquiv
  homEquiv_comp := fun {Y _} g f => by
    let : Algebra K Y := Algebra.compHom Y (algebraMap K L)
    have : IsScalarTower K L Y := .of_algebraMap_eq' rfl
    exact e.homEquiv_comp ((restrictScalarsAlgebraMap K L).map g)
      (ofHom ((AlgHom.liftEquiv K L _ Y).symm f.hom))

end CategoryTheory.Functor.CorepresentableBy
