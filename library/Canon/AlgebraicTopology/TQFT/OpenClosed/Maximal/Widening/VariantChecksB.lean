import Canon.AlgebraicTopology.TQFT.OpenClosed.Algebraic
import Canon.CategoryTheory.Preadditive.Graded
import Mathlib.CategoryTheory.Idempotents.Biproducts
import Mathlib.CategoryTheory.Idempotents.Karoubi
import Mathlib.CategoryTheory.Preadditive.Mat
import Mathlib.RingTheory.GradedAlgebra.Basic
import Canon.AlgebraicTopology.TQFT.OpenClosed.Maximal


open CategoryTheory CategoryTheory.Idempotents

noncomputable section

universe u v w

namespace OpenSectorAlgebra
variable {K : Type w} [Field K] {B₀ : Type v} (A : OpenSectorAlgebra.{u} K B₀)

def IsMaximalOld : Prop := A.toCompletion.EssSurj

end OpenSectorAlgebra

namespace MaximalVariantChecks

abbrev lineSector (K : Type) [Field K] (B₀ : Type) (c : B₀ → K) (hc : ∀ a, c a ≠ 0) :
    OpenSectorAlgebra.{0} K B₀ where
  O _ _ := K
  addCommGroup _ _ := inferInstance
  module _ _ := inferInstance
  mul _ _ _ := LinearMap.mul K K
  one _ := 1
  mul_assoc _ _ _ _ x y z := by simp [mul_assoc]
  one_mul _ _ x := by simp
  mul_one _ _ x := by simp
  trace a := c a • LinearMap.id
  finite _ := inferInstance
  nondegenerate a :=
    ⟨fun x hx => by simpa [hc a] using hx 1, fun y hy => by simpa [hc a] using hy 1⟩

abbrev unitSector : OpenSectorAlgebra.{0} ℚ Unit :=
  lineSector ℚ Unit (fun _ => 1) fun _ => one_ne_zero

abbrev emptySector : OpenSectorAlgebra.{0} ℚ Empty :=
  lineSector ℚ Empty Empty.elim fun a => a.elim

abbrev zeroSector : OpenSectorAlgebra.{0} ℚ Unit where
  O _ _ := PUnit
  addCommGroup _ _ := inferInstance
  module _ _ := inferInstance
  mul _ _ _ := 0
  one _ := PUnit.unit
  mul_assoc _ _ _ _ _ _ _ := rfl
  one_mul _ _ _ := rfl
  mul_one _ _ _ := rfl
  trace _ := 0
  finite _ := inferInstance
  nondegenerate _ := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem emptySector_not_isMaximal_old : ¬ emptySector.IsMaximalOld := by
  intro h
  have : emptySector.toCompletion.EssSurj := h
  obtain ⟨a, -⟩ := Functor.EssSurj.mem_essImage emptySector.toCompletion
    ((toKaroubi _).obj { ι := Empty, X := Empty.elim })
  exact a.elim

theorem unitSector_not_isMaximal_old : ¬ unitSector.IsMaximalOld := by
  intro h
  have : unitSector.toCompletion.EssSurj := h
  let Z : unitSector.Completion := ⟨(Mat_.embedding _).obj (), 0, by simp⟩
  obtain ⟨a, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage unitSector.toCompletion Z
  have hZ : 𝟙 Z = 0 := Karoubi.hom_ext _ _ rfl
  have h0 : unitSector.toCompletion.map (𝟙 a) = unitSector.toCompletion.map 0 := by
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero, ← e.hom_inv_id,
      ← Category.id_comp e.inv, hZ, Limits.zero_comp, Limits.comp_zero]
  exact one_ne_zero (α := ℚ) (unitSector.toCompletion.map_injective h0)

theorem zeroSector_isMaximal_old : zeroSector.IsMaximalOld := by
  show zeroSector.toCompletion.EssSurj
  exact ⟨fun Y => ⟨(), ⟨Iso.mk 0 0 (Karoubi.hom_ext _ _ rfl) (Karoubi.hom_ext _ _ rfl)⟩⟩⟩

end MaximalVariantChecks
