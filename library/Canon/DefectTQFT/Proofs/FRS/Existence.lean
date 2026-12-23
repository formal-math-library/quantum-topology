/-
Networks of the prescription exist.
-/
import Canon.DefectTQFT.Proofs.FRS.Existence.Redrawing
import Canon.Lemmas.DefectTQFT.FRS.Existence.Sites

/-!
# Existence of networks of the prescription

The network of a layout, with the ribbons at bulk insertions lifted to columns and the legs of
negative boundary germs turned, is a network of the prescription, and some cobordism of the
construction carries it.

## Main results

* `DefectTQFT.FRS.exists_isFRS`: networks of the prescription exist.
* `DefectTQFT.FRS.exists_isFRSCobordism`: cobordisms of the construction exist.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB Bundle
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

/-- **Networks of the prescription exist.**  There is one in a collar, with smooth framings, its
columns starting vertically in the directions of the marks and its turned legs vertically. -/
theorem exists_isFRS (D : Double X) : ∃ (c : BoundaryCollar X.carrier) (N : Network X),
    N.IsFRS D ∧ N.IsShiftedBoundary c.depth c.proj ∧
    (∀ r, ∀ s ∈ Icc (0 : ℝ) 1, HasSmoothFramingAt N r s) ∧
    (∀ p above r, N.IsVertical p above r → ∀ m ∈ D.surface.marks,
      D.incl m.pt = N.strand r 0 → ∀ᶠ s in 𝓝[Icc 0 1] (0 : ℝ),
        (N.strand r s).1 = X.bulkPt p ∧ ∃ β > (0 : ℝ), (N.framing r s).1 =
          β • (mfderiv (𝓡 2) (𝓡∂ 2) (fun z => (D.incl z).1) m.pt m.vec :
            EuclideanSpace ℝ (Fin 2))) ∧
    ∀ b r, N.IsBoundaryLeg b r →
      ¬ IsBoundaryPositive X.orientation (X.bdryPt b) (X.bdryVec b) →
        ∀ᶠ s in 𝓝[Icc 0 1] (0 : ℝ), (N.framing r s).1 = 0 := by
  obtain ⟨c, L, Φ, O, hΦd, hΦ, hcols, htw⟩ := exists_layout D
  exact ⟨c, L.exists_isFRS hΦd hΦ hcols htw⟩

/-- **Cobordisms of the construction exist.** -/
theorem exists_isFRSCobordism (D : Double X) : ∃ M, IsFRSCobordism D M := by
  obtain ⟨c, N, hN, hd, hsmooth, hcolumn, hnegative⟩ := exists_isFRS D
  exact exists_isFRSCobordism_of_collar hN c hd hsmooth hcolumn hnegative

end DefectTQFT.FRS

end
