import Canon.AlgebraicGeometry.IndCoh.SingularSupport.EndomorphismAlgebra
import Canon.AlgebraicGeometry.DModule.ShiftedDifferential
import Canon.AlgebraicGeometry.Prestack.QuasiCoherent.Pushforward

universe w' w u

open CategoryTheory Simplicial

namespace AlgebraicGeometry

variable {V : SSet.{u + 1}} {μV : V.MonoidalData} {Q : AffineQCoh.{w} V μV}
  {D : AffineIndCoh.{w} AffineScheme.{u} V μV}

/-- The input of `D(f)` for `f : Y → Z` with `Z` perfect: `Flat(Y/Z)` as a module for `H(Z)`, whose
carrier is the category of relative flat connections of `f` and whose forgetful functor is the one
to `QC(Y)`, and the induction `Ind : QC(Y) → Flat(Y/Z)` left adjoint to it; `O_Y` is the unit of
`QC(Y)`. The monoidal structure `μ` of `H(Z)` and the action of `H(Z)` on `Flat(Y/Z)` are data.
This is the printed D(f) only if μ is the convolution structure of H(Z) and the action of flat is
that of §18.1.8; both are free here, tied to f by nothing.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, Definition 18.1.9.
Catalogue: rt-def-enhanced-relative-differential-operators. -/
structure RelativeFlatDataAlong (A : AffineQCohAction Q D) (ω : D.DualizingSheaf)
    {Y Z : AffineScheme.{u}ᵒᵖ ⥤ Type u} (f : Y ⟶ Z)
    (μ : SSet.MonoidalData (A.shiftedDifferentialOperators ω Z)) where
  /-- `Z` is a perfect stack. -/
  perfect : Q.IsPerfectStack Z
  /-- `Flat(Y/Z)` as a module for `H(Z)`. -/
  flat : SSet.DGCat.{w'} _ μ
  /-- The carrier of `flat` is the category `Flat(Y/Z)` of relative flat connections of `f`. -/
  flatIso : flat.carrier ≅ A.relativeFlat ω f
  /-- The induction functor `Ind : QC(Y) → Flat(Y/Z)`. -/
  ind : Q.qcoh Y ⟶ flat.carrier
  ind_adj : ∃ (h₁ : (Q.qcoh Y).Quasicategory) (h₂ : flat.carrier.Quasicategory),
    Nonempty (Bicategory.Adjunction (ObjectProperty.homMk ind : (⟨Q.qcoh Y, h₁⟩ : SSet.QCat) ⟶
      ⟨flat.carrier, h₂⟩)
      (ObjectProperty.homMk (flatIso.hom ≫ AffineQCohAction.relativeFlat.oblv A ω f)))

namespace RelativeFlatDataAlong

variable {A : AffineQCohAction Q D} {ω : D.DualizingSheaf} {Y Z : AffineScheme.{u}ᵒᵖ ⥤ Type u}
  {f : Y ⟶ Z} {μ : SSet.MonoidalData (A.shiftedDifferentialOperators ω Z)}

/-- The abstract bundle of `F`, with `QC(Y) := Q.qcoh Y`, the forgetful functor of
`Flat(Y/Z)`, and `O_Y := Q.unit Y`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, Definition 18.1.9.
Catalogue: rt-def-enhanced-relative-differential-operators. -/
noncomputable def toRelativeFlatData (F : RelativeFlatDataAlong.{w'} A ω f μ) :
    RelativeFlatData.{w'} μ where
  flat := F.flat
  qcoh := Q.qcoh Y
  oblv := F.flatIso.hom ≫ AffineQCohAction.relativeFlat.oblv A ω f
  ind := F.ind
  ind_adj := F.ind_adj
  structureSheaf := Q.unit Y

/-- The enhanced relative differential operators `D(f) ∈ Alg(H(Z))` along `f : Y → Z`: the
internal endomorphism algebra of `Ind(O_Y)` in the `H(Z)`-module `Flat(Y/Z)` (the type of its
realisations). To first order: an algebra object of `H(Z)` up to 2-simplices, with no higher
coherences, universal among objects acting on `Ind(O_Y)` on edges, up to homotopy.
This is the printed D(f) only if μ is the convolution structure of H(Z) and the action of flat is
that of §18.1.8; both are free here, tied to f by nothing.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, Definition 18.1.9.
Catalogue: rt-def-enhanced-relative-differential-operators. -/
abbrev EnhancedDiffOpsAlong (F : RelativeFlatDataAlong.{w'} A ω f μ) : Type (u + 1) :=
  μ.EndomorphismAlgebraObject F.flat (F.ind.app _ (Q.unit Y))

end RelativeFlatDataAlong

end AlgebraicGeometry
