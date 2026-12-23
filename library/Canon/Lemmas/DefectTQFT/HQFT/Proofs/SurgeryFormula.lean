/-
The surgery invariant of a closed 3-manifold with a map to a space `K(G, 1)` by formula.
-/
import Canon.Lemmas.DefectTQFT.HQFT.Proofs.SurgeryInvariant
import Canon.Lemmas.FurtherTheory.GraphHQFT.AnomalyFreeTheory

/-!
# The surgery invariant by formula

The surgery invariant of a closed connected oriented 3-manifold with a map to a space `K(G, 1)` is
the value of any of its surgery presentations.  For an anomaly free category and its canonical rank
`Δ` this is `Δ^(-m-1) ∑_λ (∏_c dim λ(c)) F(L, λ)`, as in Turaev and Virelizier.

## Main results

* `DefectTQFT.isXSurgeryInvariant_iff_eq_xSurgeryValue`: any category and rank.
* `DefectTQFT.isXSurgeryInvariant_canonicalRank_iff`: the formula of an anomaly free category.
-/

open CategoryTheory MonoidalCategory TensorCat HQFT Manifold
open FurtherTheory (IsAnomalyFree)
open PivotalCategoryB (scalarDim)

universe w' v' v

noncomputable section

namespace DefectTQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type v} [Field k] [IsAlgClosed k]
  {G : Type w'} [Group G] (T : PointedEilenbergMacLaneOne G X x) {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] {S : BraidedGCrossed k G C}
  (M : BordismB.ClosedOrientedManifold 3) [ConnectedSpace M.carrier] (g : C(M.carrier, X))
  {N : G → ℕ} {R : ∀ a, Fin (N a) → C} (hR : ∀ a, S.grading.IsRepresentativeSimples k a (R a))
  {n : ℕ} {w : List (Fin (n - 1) × Bool)} {t : Fin n → G} {d : ReshetikhinTuraev.Component w → G}
  (h : IsXBraidSurgery T.fundamentalGroupEquiv w t d M.orientation g) (z : k)

/-- **The surgery invariant is the value of any surgery presentation**, for a `G`-modular category
and a square root of the dimension of its neutral component. -/
theorem isXSurgeryInvariant_iff_eq_xSurgeryValue (hS : S.IsGModular) {D : k}
    (hD : IsNeutralRank S D) :
    IsXSurgeryInvariant k S D T.fundamentalGroupEquiv M.orientation g z ↔
      z = xSurgeryValue k S D N R (fun a => (hR a).mem) w t d h.1 := by
  obtain ⟨z₀, hz₀, hu⟩ := existsUnique_isXSurgeryInvariant T hS hD M g
  have h₀ := (hz₀ _).1 ⟨N, R, hR, n, w, t, d, h, hS, hD, ‹_›, rfl⟩
  exact ⟨fun hz => (hu z hz).trans h₀.symm, fun hz => (hz.trans h₀) ▸ hz₀⟩

/-- **The formula of Turaev and Virelizier.**  For an anomaly free category with the canonical rank
`Δ` the surgery invariant of a manifold presented by a labelled link `L` with `m` components is
`Δ^(-m-1) ∑_λ (∏_c dim λ(c)) F(L, λ)`, the sum over the colourings `λ` of the components by simple
objects of their degrees. -/
theorem isXSurgeryInvariant_canonicalRank_iff [Limits.HasFiniteBiproducts C]
    (hS : IsAnomalyFree S) :
    IsXSurgeryInvariant k S hS.canonicalRank T.fundamentalGroupEquiv M.orientation g z ↔
      z = hS.canonicalRank ^ (-(Fintype.card (ReshetikhinTuraev.Component w) : ℤ) - 1) *
        ∑ l : ∀ c, Fin (N (d c)), (∏ c, scalarDim k (R (d c) (l c))) *
          colouredBraidTrace S w t d (fun c => R (d c) (l c)) (fun c => (hR (d c)).mem (l c))
            h.1 := by
  rw [isXSurgeryInvariant_iff_eq_xSurgeryValue T M g hR h z hS.isModularGraded.isGModular
      (isNeutralRank_canonicalRank hS), xSurgeryValue,
    hS.neutralGaussSum_eq_canonicalRank (hR 1) false, ← zpow_add₀ (canonicalRank_ne_zero hS)]
  congr! 3
  ring

end DefectTQFT
