import Canon.AlgebraicTopology.Quasicategory.Stable.Spectrum
import Canon.Models.FinalPoint.AmbientTail
import Canon.Models.FinalPoint.Square
import Canon.Models.FinalPoint.Empty

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits
  SimplicialCategory

noncomputable section

namespace SSet

def BasepointMem : Prop :=
  idPt.{u} ∈ (pointedObjectCategory Spc.{u}).obj (Opposite.op ⦋0⦌)

def basepoint (hm : BasepointMem.{u}) : infinityCategoryOfPointedSpaces.{u} _⦋0⦌ :=
  ⟨idPt, hm⟩

def PointedHomSpaceIso : Type (u + 1) :=
  ∀ v w : infinityCategoryOfPointedSpaces.{u} _⦋0⦌,
    homSpace infinityCategoryOfPointedSpaces.{u} v w ≅ homSpace ((ihom Δ[1]).obj Spc.{u}) v.1 w.1

def AmbientBasepointSubsingleton (hm : BasepointMem.{u}) : Prop :=
  ∀ (v : infinityCategoryOfPointedSpaces.{u} _⦋0⦌) (n : ℕ),
    Subsingleton ((homSpace ((ihom Δ[1]).obj Spc.{u}) v.1 (basepoint hm).1) _⦋n⦌)

def AmbientBasepointVertex (hm : BasepointMem.{u}) : Type (u + 1) :=
  ∀ v : infinityCategoryOfPointedSpaces.{u} _⦋0⦌,
    (homSpace ((ihom Δ[1]).obj Spc.{u}) v.1 (basepoint hm).1) _⦋0⦌

def BasepointInitial (hm : BasepointMem.{u}) : Prop :=
  IsHomInitial infinityCategoryOfPointedSpaces.{u} (basepoint hm)

def sphereSpectrum_pt [infinityCategoryOfSpaces.{u}.Quasicategory]
    [infinityCategoryOfPointedSpaces.{u}.Quasicategory]
    [infinityCategoryOfSpectra.{u}.Quasicategory]
    {plus : (⟨infinityCategoryOfSpaces.{u}, ‹_›⟩ : QCat.{u + 1}) ⟶
      ⟨infinityCategoryOfPointedSpaces, ‹_›⟩}
    (P : Bicategory.Adjunction plus
      (ObjectProperty.homMk (pointedObjectCategory.forget infinityCategoryOfSpaces.{u})))
    (Sig : SuspensionSpectrumAdjunction infinityCategoryOfPointedSpaces.{u} 0) :
    infinityCategoryOfSpectra.{u} _⦋0⦌ :=
  sphereSpectrum P Sig isHomTerminal_pt

end SSet
