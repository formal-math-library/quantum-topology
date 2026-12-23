/-
Deformations of a network of the prescription into its triangulation.
-/
import Canon.Lemmas.DefectTQFT.FRS.Triangulation.Basic

/-!
# Deformations of a network into its triangulation

## Main definitions

* `DefectTQFT.FRS.Network.IsFitting N d π H`: the deformation `H` takes the coupons of the network
  `N` to their places.
-/

open CategoryTheory MonoidalCategory Set Filter
open RibbonGraphB (unitSquare)
open scoped Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.Network

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

/-- The deformation `H` shrinks the coupons of `N` to points, those on the boundary and at bulk
insertions to their own.

* `bdryTrack`: a coupon on the boundary goes along the collar to its vertex.
* `bulkTrack`: the field of a bulk insertion stays in a disc around the vertical ribbons.
* `germ`: the ribbons of `A` at a bulk field, `r` entering and `r'` leaving, go along the germ. -/
structure IsFitting (N : Network X) (d : X.carrier → ℝ) (π : X.carrier → X.carrier)
    (H : ℝ → X.carrier → X.carrier) : Prop where
  isShrinking : N.IsShrinking d H
  bdryTrack : ∀ c y, ((∃ y' : ↥((𝓡∂ 2).boundary X.carrier \ range X.bdryPt),
      N.kind c = .boundaryVertex y' ∧ y = y'.1) ∨
      ∃ b, N.kind c = .boundaryField b ∧ y = X.bdryPt b) →
    ∃ x ∈ N.plaque c '' unitSquare, d x = 1 ∧ H 1 x = y ∧
      ∀ s ∈ Icc (0 : ℝ) 1, H s x ∈ collarLine d π y
  bulkPt : ∀ c b, N.kind c = .bulkField b → ∀ q ∈ unitSquare, H 1 (N.plaque c q) = X.bulkPt b
  bulkTrack : ∀ b, ∃ U : Set X.carrier, IsOpen U ∧ Nonempty (U ≃ₜ ℝ × ℝ) ∧
    U ∩ range X.bulkPt = {X.bulkPt b} ∧
    (∀ above r, N.IsVertical b above r → ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).1 ∈ U) ∧
    ∀ c, N.kind c = .bulkField b → ∀ s ∈ Icc (0 : ℝ) 1, H s '' (N.plaque c '' unitSquare) ⊆ U
  germ : ∀ b r r', N.EndsAtBulk b r → (∃ c, N.kind c = .bulkField b ∧
      (r', false) ∈ N.graph.legs c true) → ∃ f, IsBulkArc b f ∧
    (∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ s ∈ Ico (0 : ℝ) (1 / 2), H 1 (N.strand r' s).1 = f t) ∧
    ∀ᶠ t in 𝓝[<] (0 : ℝ), ∃ s ∈ Ioc (1 / 2 : ℝ) 1, H 1 (N.strand r s).1 = f t

end DefectTQFT.FRS.Network

end
