import Canon.AlgebraicGeometry.IndCoh.SingularSupport
import Canon.CategoryTheory.Presentable.DGCategory.Objects

universe w u' v u

open CategoryTheory Limits Opposite Simplicial TopologicalSpace

namespace SSet.MonoidalData
open CartesianMonoidalCategory
variable {C : SSet.{u}} {μ : MonoidalData C}

/-- The internal endomorphism algebra `End(c)` of `c` in a DG category over a monoidal
(not necessarily symmetric) `(C, μ)`: an algebra object `E` acting on `c` (`(ab)·c ≃ a·(b·c)`,
`1·c ≃ c`) through which every `v · c → c` factors as `v → E`, uniquely up to homotopy (the
analogue of `EndomorphismAlgebra` with no symmetric structure).
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, Definition 18.1.9.
Catalogue: rt-def-enhanced-relative-differential-operators. -/
structure EndomorphismAlgebraObject (D : DGCat.{w} C μ) (c : D.carrier _⦋0⦌) where
  /-- The algebra object `End(c)`. -/
  alg : μ.AlgebraObject
  /-- The action `End(c) · c → c`. -/
  act : Edge (D.action.act.app _ (alg.X, c)) c
  mul_act : ∃ h k : D.carrier _⦋1⦌, IsComposite ((D.action.actOn c).app _ alg.mul.edge) act.edge h ∧
    IsComposite ((lift (const alg.X) (𝟙 _) ≫ D.action.act).app _ act.edge) act.edge k ∧
    IsComposite (D.action.associator.component (alg.X, alg.X, c)).edge k h
  one_act : IsComposite ((D.action.actOn c).app _ alg.one.edge) act.edge
    (D.action.unitor.component c).edge
  factor (v : C _⦋0⦌) (f : Edge (D.action.act.app _ (v, c)) c) :
    ∃ g : Edge v alg.X, IsComposite ((D.action.actOn c).app _ g.edge) act.edge f.edge
  unique (v : C _⦋0⦌) (f : Edge (D.action.act.app _ (v, c)) c) (g g' : Edge v alg.X) :
    IsComposite ((D.action.actOn c).app _ g.edge) act.edge f.edge →
    IsComposite ((D.action.actOn c).app _ g'.edge) act.edge f.edge →
    IsComposite g.edge (Edge.id alg.X).edge g'.edge

end SSet.MonoidalData

namespace AlgebraicGeometry
/-- Auxiliary: an abstract parameter bundle, tied to no morphism `f : Y → Z`: a DG category `flat`
over a monoidal `(H, μ)`, a simplicial set `qcoh`, an adjoint pair `ind ⊣ oblv` between them and a
vertex `structureSheaf` of `qcoh`, all free. The input of `D(f)` for `f` is `RelativeFlatDataAlong`,
whose `toRelativeFlatData` is such a bundle.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, Definition 18.1.9 (auxiliary;
the printed notion is AlgebraicGeometry.RelativeFlatDataAlong).
Catalogue: rt-def-enhanced-relative-differential-operators. -/
structure RelativeFlatData {H : SSet.{u}} (μ : SSet.MonoidalData H) where
  /-- A DG category over `(H, μ)` (`Flat(Y/Z)` in `RelativeFlatDataAlong`). -/
  flat : SSet.DGCat.{w} H μ
  /-- A simplicial set (`QC(Y)` in `RelativeFlatDataAlong`). -/ qcoh : SSet.{u}
  /-- A map `flat → qcoh` (the forgetful functor in `RelativeFlatDataAlong`). -/
  oblv : flat.carrier ⟶ qcoh
  /-- A map `qcoh → flat` (`Ind` in `RelativeFlatDataAlong`). -/
  ind : qcoh ⟶ flat.carrier
  ind_adj : ∃ (h₁ : qcoh.Quasicategory) (h₂ : flat.carrier.Quasicategory),
    Nonempty (Bicategory.Adjunction (ObjectProperty.homMk ind : (⟨qcoh, h₁⟩ : SSet.QCat) ⟶
      ⟨flat.carrier, h₂⟩) (ObjectProperty.homMk oblv))
  /-- A vertex of `qcoh` (`O_Y` in `RelativeFlatDataAlong`). -/
  structureSheaf : qcoh _⦋0⦌

/-- Auxiliary: the internal endomorphism algebra of `Ind(x)` for abstract data `F`, `x` the vertex
`F.structureSheaf`: the type of realisations of `End(F.ind x)` in `F.flat`, an associative algebra
object of `(H, μ)` to first order (up to 2-simplices, universal on edges up to homotopy). It is
`D(f)` only on the bundle of a `RelativeFlatDataAlong`, where it is `EnhancedDiffOpsAlong`.
The printed D(f) only when μ is the convolution structure of H(Z) and the action of flat is that
of §18.1.8; both are free here.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, Definition 18.1.9 (auxiliary;
the printed notion is AlgebraicGeometry.RelativeFlatDataAlong.EnhancedDiffOpsAlong).
Catalogue: rt-def-enhanced-relative-differential-operators. -/
abbrev RelativeFlatData.EnhancedDiffOps {H : SSet.{u}} {μ : SSet.MonoidalData H}
    (F : RelativeFlatData.{w} μ) : Type u :=
  μ.EndomorphismAlgebraObject F.flat (F.ind.app _ F.structureSheaf)
end AlgebraicGeometry
