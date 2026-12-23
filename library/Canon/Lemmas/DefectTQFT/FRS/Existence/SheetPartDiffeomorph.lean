/-
Diffeomorphisms of a world sheet as parts.
-/
import Canon.Lemmas.DefectTQFT.FRS.Existence.SheetPart

/-!
# Diffeomorphisms as parts

An orientation preserving diffeomorphism of a world sheet which fixes the boundary and is the
identity near every insertion is an identification of the whole sheet with itself.

## Main definitions

* `DefectTQFT.FRS.SheetPart.ofDiffeomorph`: this identification.
-/

open CategoryTheory MonoidalCategory MonObj Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X : WorldSheet k A} (Φ : X.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ X.carrier)

/-- A diffeomorphism which fixes the boundary and is the identity near the insertions, as an
identification of the sheet with itself. -/
def SheetPart.ofDiffeomorph (ho : X.orientation.Preserves X.orientation Φ)
    (hbd : ∀ x ∈ (𝓡∂ 2).boundary X.carrier, Φ x = x)
    (hbulk : ∀ b, Φ =ᶠ[𝓝 (X.bulkPt b)] id) (hbdry : ∀ b, Φ =ᶠ[𝓝 (X.bdryPt b)] id) :
    SheetPart X X where
  toPart := Φ.toHomeomorph.toOpenPartialHomeomorph
  isSmoothPart := ⟨Φ.contMDiff.contMDiffOn, Φ.symm.contMDiff.contMDiffOn⟩
  preserves x _ := ho x
  boundary_iff x _ := (IsLocalDiffeomorphAt.isBoundaryPoint_iff (by simp)
    (Φ.isLocalDiffeomorph x)).symm
  boundary_source := subset_univ _
  boundary_target := subset_univ _
  bulk := id
  bulk_injective := Function.injective_id
  bulk_source _ := mem_univ _
  bulk_pt b := (hbulk b).self_of_nhds.symm
  bulk_vec b := ⟨1, one_pos, by
    change _ = (1 : ℝ) • (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ (X.bulkPt b) (X.bulkVec b) :
      EuclideanSpace ℝ (Fin 2))
    rw [(hbulk b).mfderiv_eq, mfderiv_id]
    exact (one_smul ℝ _).symm⟩
  bulk_left _ := rfl
  bulk_right _ := rfl
  bulk_field _ := rfl
  bdry := (Equiv.refl X.Bdry).subtypeEquiv fun _ => iff_of_true (mem_univ _) (mem_univ _)
  bdry_pt b := (hbdry b.1).self_of_nhds.symm
  bdry_vec b := ⟨1, one_pos, by
    change _ = (1 : ℝ) • (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ (X.bdryPt b.1) (X.bdryVec b.1) :
      EuclideanSpace ℝ (Fin 2))
    rw [(hbdry b.1).mfderiv_eq, mfderiv_id]
    exact (one_smul ℝ _).symm⟩
  bdry_colour _ := rfl
  bdry_source _ := rfl
  bdry_target _ := rfl
  bdry_field _ := rfl
  segment x y _ h := by
    rw [show x = y from Subtype.ext ((hbd x.1 x.2.1).symm.trans h)]

end DefectTQFT.FRS

end
