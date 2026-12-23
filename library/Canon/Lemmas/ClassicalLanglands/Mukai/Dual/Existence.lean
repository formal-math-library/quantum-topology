import Canon.Lemmas.ClassicalLanglands.Mukai.Dual.UniversalPoints
import Canon.Lemmas.ClassicalLanglands.Mukai.Dual.Universality

/-!
# Existence of the dual abelian variety

Over an algebraically closed field of characteristic zero every abelian variety has a dual: the
quotient by the finite group `K(L)` of a suitable line bundle `L`, with the descended Mumford
bundle, attains every bundle in `Pic⁰` at exactly one rational point, so it is universal.

## Main results

* `AlgebraicGeometry.exists_isDualAbelianVariety`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj

noncomputable section

namespace AlgebraicGeometry

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {A : Over (Spec (CommRingCat.of k))} [GrpObj A] [IsAbelianVariety A]

/-- **Every abelian variety has a dual**, with addition the tensor product of bundles and the
Poincaré bundle trivial on `A × 0`. -/
theorem exists_isDualAbelianVariety {g : ℕ} (hg : topologicalKrullDim A.left = g) :
    ∃ (B : Over (Spec (CommRingCat.of k))) (_ : GrpObj B) (P : RigidifiedLineBundle η[A] B),
      IsDualAbelianVariety A B P ∧ P.IsTensorLaw ∧ IsAbelianVariety B ∧
        Nonempty ((Scheme.Modules.pullback (lift (𝟙 A) (toUnit A ≫ η[B])).left).obj P.bundle.1 ≅
          SheafOfModules.unit A.left.ringCatSheaf) := by
  obtain ⟨B, grp, P, hB, hpic, hT, hdim, hzero, hpts⟩ :=
    exists_poincareBundle_surjective_on_points A
  exact ⟨B, grp, P, isDualAbelianVariety_of_forall_point hpic hT hzero hg (hdim.trans hg) hpts, hT,
    hB, hT.nonempty_pullback_axis_iso_unit⟩

end AlgebraicGeometry
