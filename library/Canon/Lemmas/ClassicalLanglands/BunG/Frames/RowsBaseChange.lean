import Canon.Lemmas.ClassicalLanglands.BunG.Family
import Canon.Lemmas.ClassicalLanglands.BunG.Frames.RowsExtension
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.CechBaseChange

/-!
# The associated bundle of a base-changed torsor

An equivariant map of torsor algebras over a map `B → B'` of the bases exhibits the sections of
an associated bundle of the target as the extension of scalars of those of the source.  For a map
of the parameter rings `R → R'` of a chart this extension is along `R → R'`.

* `HopfAlgebra.AffineTorsor.Hom.exists_rowsEquiv`: base change along the parameters
  of a chart.
-/

noncomputable section

open TensorProduct
open ClassicalLanglands.Picard (chartAlgebra chartEquiv chartEquiv_tmul smulCommClass_chart)

universe u

namespace HopfAlgebra.AffineTorsor

variable {k H B B' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  [CommRing B'] [Algebra k B'] {P : AffineTorsor k H B} {P' : AffineTorsor k H B'}
  {n : ℕ} {c : Fin n → Fin n → H}

/-- The sections of an associated bundle over a chart as a module over the parameters. -/
@[reducible]
def rowsModule {R A : Type u} [CommRing R] [Algebra k R] [CommRing A] [Algebra k A]
    (P : AffineTorsor k H (R ⊗[k] A)) : Module R (P.rows c) :=
  Module.compHom _ (algebraMap R (R ⊗[k] A))

attribute [local instance] rowsModule

/-- The action of the parameters on the sections over a chart. -/
theorem isScalarTower_rows {R A : Type u} [CommRing R] [Algebra k R] [CommRing A] [Algebra k A]
    (P : AffineTorsor k H (R ⊗[k] A)) : IsScalarTower R (R ⊗[k] A) (P.rows c) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- On a chart the sections of an associated bundle of a base-changed torsor are the extension of
scalars along the parameters. -/
theorem Hom.exists_rowsEquiv {R R' A : Type u} [CommRing R] [Algebra k R] [CommRing R']
    [Algebra k R'] [CommRing A] [Algebra k A] [Algebra R R'] [IsScalarTower k R R']
    {P : AffineTorsor k H (R ⊗[k] A)} {P' : AffineTorsor k H (R' ⊗[k] A)}
    (f : Hom (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k R R') (AlgHom.id k A)) P P')
    (hc : FDComod.IsComatrix (k := k) c) :
    ∃ e : R' ⊗[R] P.rows c ≃ₗ[R'] P'.rows c,
      ∀ s v, e (s ⊗ₜ v) = (s ⊗ₜ[k] (1 : A)) • f.mapRows v := by
  let := chartAlgebra (k := k) (R := R) R' A
  have := smulCommClass_chart (k := k) (R := R) R' A
  have := P.isScalarTower_rows (c := c)
  have := P'.isScalarTower_rows (c := c)
  let : Algebra (R ⊗[k] A) P' :=
    ((algebraMap (R' ⊗[k] A) P').comp (algebraMap (R ⊗[k] A) (R' ⊗[k] A))).toAlgebra
  have : IsScalarTower (R ⊗[k] A) (R' ⊗[k] A) P' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let g : P.rows c →ₗ[R ⊗[k] A] P'.rows c :=
    { toFun := f.mapRows
      map_add' := map_add f.mapRows
      map_smul' := fun b v ↦ (f.mapRows_smul b v).trans (algebraMap_smul (R' ⊗[k] A) b _) }
  let e := LinearEquiv.ofBijective _ (f.bijective_liftBaseChange_rows (fun _ ↦ rfl) hc g fun _ ↦ rfl)
  refine ⟨chartEquiv (k := k) (A := A) R' ≪≫ₗ e.restrictScalars R', fun s v ↦ ?_⟩
  simp only [LinearEquiv.trans_apply, chartEquiv_tmul, LinearEquiv.restrictScalars_apply]
  simp [e, g]

end HopfAlgebra.AffineTorsor
