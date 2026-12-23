import Canon.AlgebraicGeometry.Prestack.SheafOfCategories
import Canon.AlgebraicGeometry.Prestack.QuasiCoherent.Laft
import Canon.AlgebraicGeometry.IndCoh.Basic

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite Simplicial SSet

noncomputable section

namespace SSet.DGCat

variable {V : SSet.{u}} {μ : MonoidalData V}

def IsModulesOver (C : DGCat.{w} V μ) (c : C.carrier _⦋0⦌) (A : μ.AlgebraObject) : Prop :=
  IsCompactObject.{w} c ∧
    ∃ (M : μ.ModuleCategory.{w} A) (Φ : C.carrier ⟶ M.cat.carrier) (Ψ : M.cat.carrier ⟶ C.carrier),
      IsNatEquiv (Φ ≫ Ψ) (𝟙 _) ∧ IsNatEquiv (Ψ ≫ Φ) (𝟙 _) ∧
      IsNatEquiv (C.action.act ≫ Φ) (V ◁ Φ ≫ M.cat.action.act) ∧
      ∃ e : Edge (Φ.app _ c) M.point, Nonempty e.InvStruct

end SSet.DGCat

namespace AlgebraicGeometry

namespace AffineQCoh

variable {V : SSet.{u + 1}} {μ : V.MonoidalData} {Q : AffineQCoh.{w} V μ}
  {Y : AffineScheme.{u}ᵒᵖ ⥤ Type u}

def IsAsGoodAsAffine (D : Q.DGStructure Y) : Prop :=
  ∃ A : μ.AlgebraObject, D.cat.toDGCat.IsModulesOver D.cat.monoidal.unit A

end AffineQCoh

end AlgebraicGeometry
