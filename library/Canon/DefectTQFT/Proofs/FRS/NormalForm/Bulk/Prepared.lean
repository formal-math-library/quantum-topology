/-
Networks which are clear around their bulk fields.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Settled
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.Frame
import Canon.Lemmas.DefectTQFT.FRS.Realisation.InRegion

/-!
# Prepared networks

On the way to standard bulk insertions a network of the prescription gets frames at the insertions
in which, apart from the two vertical ribbons, it shows only the field and the straight line
through the middle of the field; then the vertical ribbons are standard near the double, and at
last everywhere.

## Main definitions

* `DefectTQFT.FRS.Network.IsClearAt`: one frame.
* `DefectTQFT.FRS.Network.IsPrepared`: clear networks.
* `DefectTQFT.FRS.Network.HasStandardStarts`, `DefectTQFT.FRS.Network.HasStandardColumns`:
  standard vertical ribbons near the double, and everywhere.
-/

open CategoryTheory Set
open scoped Manifold

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

namespace Network

variable (N : Network X)

/-- In the frame `F` the network shows the field, affinely, the line through the middle of it,
and the two vertical ribbons of its insertion, which do not wind. -/
structure IsClearAt (h : X.carrier → ℝ) {b : X.Bulk} (F : BulkFrame X b) : Prop where
  field : ∀ c, N.kind c = .bulkField b →
    ∀ q ∈ RibbonGraphB.unitSquare, N.plaque c q = F (4 * q.1, 1 + q.2)
  coupon : ∀ c, N.kind c ≠ .bulkField b →
    Disjoint (N.plaque c '' RibbonGraphB.unitSquare) (F '' frameRect)
  shadow : ∀ q ∈ frameRect, F q ∈ N.shadow ↔ q ∈ fieldRect ∨ q.1 = 2
  vertical : ∀ b' above r, N.IsVertical b' above r → ∀ s ∈ Icc (0 : ℝ) 1,
    (N.strand r s).1 ∈ F '' frameRect → b' = b
  column : ∀ above r, N.IsVertical b above r →
    IsPlainColumn h F above (N.strand r) (N.framing r)

/-- A network of the prescription after isotopies, clear in disjoint frames at the bulk
insertions, all deeper than the collar. -/
structure IsPrepared (D : Double X) (depth : X.carrier → ℝ) (proj : X.carrier → X.carrier)
    (F : ∀ b, BulkFrame X b) : Prop where
  assembled : N.IsAssembled
  isCollar : IsCollar depth proj
  shifted : N.IsShiftedBoundary depth proj
  faces : HasDiscFaces depth N.shadow
  slice : ∀ r, N.IsPlanar r → ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).2 = 0
  inside : ∀ r, N.IsPlanar r → ∀ s ∈ Ioc (0 : ℝ) 1,
    (N.strand r s).1 ∈ (𝓡∂ 2).interior X.carrier
  framing : ∀ r, N.IsPlanar r →
    (∀ b, N.IsBoundaryLeg b r → IsBoundaryPositive X.orientation (X.bdryPt b) (X.bdryVec b)) →
      ∀ s ∈ Ioo (0 : ℝ) 1, N.framing r s = (0, 1)
  leg : ∀ b r, N.IsBoundaryLeg b r → N.strand r 0 = (X.bdryPt b, 0) ∧
    (¬ IsBoundaryPositive X.orientation (X.bdryPt b) (X.bdryVec b) → ∀ s ∈ Ioo (0 : ℝ) 1,
      (N.framing r s).1 = 0 ∨ IsPositivePair X.orientation (N.strand r s).1 (N.framing r s).1
        (curveVelocity (N.strand r) s).1)
  deep : ∀ b, ∀ q ∈ frameRect, 1 < depth (F b q)
  disjoint : ∀ b b', b ≠ b' → Disjoint (F b '' (F b).dom) (F b' '' (F b').dom)
  region : N.IsInRegion D
  clear : ∀ b, N.IsClearAt D.height (F b)

/-- The vertical ribbons begin as the standard ones of bounds `m` and slopes `a`, over the
insertions and above the heights `m`. -/
def HasStandardStarts (D : Double X) (F : ∀ b, BulkFrame X b) (m a : X.Bulk → ℝ) : Prop :=
  ∀ b above r, N.IsVertical b above r → ∃ s₁ ∈ Ioo (0 : ℝ) (1 / 2), ∀ s ∈ Icc 0 s₁,
    N.strand r s = (F b).columnStrand (Real.sqrt (D.height (X.bulkPt b))) (m b) above s ∧
      N.framing r s = (F b).columnFraming (a b) above s

/-- The vertical ribbons are the standard ones of bounds `m` and slopes `a`. -/
def HasStandardColumns (D : Double X) (F : ∀ b, BulkFrame X b) (m a : X.Bulk → ℝ) : Prop :=
  ∀ b above r, N.IsVertical b above r → ∀ s ∈ Icc (0 : ℝ) 1,
    N.strand r s = (F b).columnStrand (Real.sqrt (D.height (X.bulkPt b))) (m b) above s ∧
      N.framing r s = (F b).columnFraming (a b) above s

/-- The constants fit the frames: the slopes are those of the marks and the bounds are below the
double over the frames. -/
structure _root_.DefectTQFT.FRS.IsColumnData (D : Double X) (F : ∀ b, BulkFrame X b)
    (m a : X.Bulk → ℝ) : Prop where
  disjoint : ∀ b b', b ≠ b' → Disjoint (F b '' (F b).dom) (F b' '' (F b').dom)
  pos : ∀ b, 0 < m b
  below : ∀ b, ∀ q ∈ frameRect, m b ^ 2 < D.height (F b q)
  slope : ∀ b, (F b).IsMarkSlope D (a b)

variable {N}

/-- A ribbon stands over one bulk insertion on one side only. -/
theorem IsVertical.unique {b b' : X.Bulk} {above above' : Bool} {r : Fin N.graph.ribbons}
    (h : N.IsVertical b above r) (h' : N.IsVertical b' above' r) : b = b' ∧ above = above' := by
  obtain ⟨c, hc, hget⟩ := h
  obtain ⟨c', hc', hget'⟩ := h'
  obtain rfl := (N.graph.eq_of_mem_legs (List.mem_of_getElem? hget)
    (List.mem_of_getElem? hget')).1
  obtain rfl : b = b' := by simpa [hc'] using hc.symm
  obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.1 hget
  obtain ⟨hlt', he'⟩ := List.getElem?_eq_some_iff.1 hget'
  have := (List.Nodup.getElem_inj_iff (N.graph.legs_nodup c false)).1 (he.trans he'.symm)
  exact ⟨rfl, by cases above <;> cases above' <;> simp_all⟩

end Network

end DefectTQFT.FRS

end
