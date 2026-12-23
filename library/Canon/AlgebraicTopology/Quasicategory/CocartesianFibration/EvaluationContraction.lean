import Canon.AlgebraicTopology.TQFT.Extended.SkeletalSequence

universe u

namespace SSet

open CategoryTheory MonoidalCategory Simplicial

variable {B : SSet.{u}} {μ : B ⊗ B ⟶ B}

def DualizabilityData.contractionHom (D : DualizabilityData B μ)
    [@BraidedCategory _ _ D.monoidal] (X Y Z : B _⦋0⦌) :
    letI := D.monoidal
    (vertexHoObj (D.dual X) ⊗ vertexHoObj Y) ⊗ (vertexHoObj (D.dual Y) ⊗ vertexHoObj Z) ⟶
      vertexHoObj (D.dual X) ⊗ vertexHoObj Z :=
  letI := D.monoidal
  letI := D.exactPairing Y
  (α_ _ _ _).hom ≫ (_ ◁ (α_ _ _ _).inv) ≫
    (_ ◁ (((β_ _ _).hom ≫ ε_ (vertexHoObj Y) (vertexHoObj (D.dual Y))) ▷ _)) ≫
    (_ ◁ (λ_ _).hom)

theorem DualizabilityData.contract_src_hoObj (D : DualizabilityData B μ) (X Y Z : B _⦋0⦌) :
    letI := D.monoidal
    vertexHoObj (μ.app _ (μ.app _ (D.dual X, Y), μ.app _ (D.dual Y, Z))) =
      (vertexHoObj (D.dual X) ⊗ vertexHoObj Y) ⊗ (vertexHoObj (D.dual Y) ⊗ vertexHoObj Z) := by
  let _ := D.monoidal
  rw [D.tensorObj_mk (D.dual X) Y, D.tensorObj_mk (D.dual Y) Z, D.tensorObj_mk]

theorem DualizabilityData.contractionHom_eq_ev (D : DualizabilityData B μ)
    [@BraidedCategory _ _ D.monoidal] (X Y Z : B _⦋0⦌) :
    letI := D.monoidal
    D.contractionHom X Y Z = (α_ _ _ _).hom ≫ (_ ◁ (α_ _ _ _).inv) ≫
      (_ ◁ (((β_ _ _).hom ≫ eqToHom (D.tensorObj_mk (D.dual Y) Y) ≫
        edgeHoHom (Edge.mk (D.ev Y) (D.ev_src Y) (D.ev_tgt Y)) ≫
        eqToHom D.tensorUnit_eq.symm) ▷ _)) ≫ (_ ◁ (λ_ _).hom) := by
  let _ := D.monoidal
  simp only [DualizabilityData.contractionHom, D.evaluation_eq]

structure SymmetricDualizabilityData (B : SSet.{u}) (μ : B ⊗ B ⟶ B) extends
    DualizabilityData B μ where
  [symmetric : @SymmetricCategory _ _ toDualizabilityData.monoidal]
  contract_eq (X Y Z : B _⦋0⦌) : letI := toDualizabilityData.monoidal
    edgeHoHom (Edge.mk (contract X Y Z) (contract_src X Y Z) (contract_tgt X Y Z)) =
      eqToHom (toDualizabilityData.contract_src_hoObj X Y Z) ≫
        toDualizabilityData.contractionHom X Y Z ≫ eqToHom (tensorObj_mk _ _)

attribute [local instance] SymmetricDualizabilityData.symmetric

theorem SymmetricDualizabilityData.edgeHoHom_contract_eq (D D' : SymmetricDualizabilityData B μ)
    (hunit : D.unit = D'.unit) (hdual : D.dual = D'.dual) (hev : D.ev = D'.ev)
    (hmon : D.monoidal = D'.monoidal) (hsym : HEq D.symmetric D'.symmetric) (X Y Z : B _⦋0⦌) :
    edgeHoHom (Edge.mk (D.contract X Y Z) (D.contract_src X Y Z) (D.contract_tgt X Y Z)) =
      eqToHom (by rw [hdual]) ≫
        edgeHoHom (Edge.mk (D'.contract X Y Z) (D'.contract_src X Y Z) (D'.contract_tgt X Y Z)) ≫
        eqToHom (by rw [hdual]) := by
  obtain @⟨D₀, sym, h⟩ := D
  obtain @⟨D₁, mon, tm, th, tu, ep, ceq, eeq⟩ := D₀
  obtain ⟨u, d, ev, evs, evt, co, cos, cot, c, cs, ct⟩ := D₁
  obtain @⟨D₀', sym', h'⟩ := D'
  obtain @⟨D₁', mon', tm', th', tu', ep', ceq', eeq'⟩ := D₀'
  obtain ⟨u', d', ev', evs', evt', co', cos', cot', c', cs', ct'⟩ := D₁'
  dsimp only at hunit hdual hev hmon hsym ⊢
  subst hunit hdual hev hmon
  obtain rfl := eq_of_heq hsym
  rw [h X Y Z, h' X Y Z, DualizabilityData.contractionHom_eq_ev,
    DualizabilityData.contractionHom_eq_ev]
  simp

end SSet
