/-
Networks nice in a half disc with the same linking give the same vector.
-/
import Canon.DefectTQFT.Proofs.FRS.Cube.Disc
import Canon.DefectTQFT.Proofs.FRS.Half.Chart
import Canon.DefectTQFT.Proofs.FRS.Half.Normal
import Canon.DefectTQFT.Proofs.FRS.Realisation.BoundaryMove
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Half.StripValue

/-!
# The half disc move

Two networks which are nice in a half disc centred on the boundary, agree outside it and link the
points of the half circle alike give the same vector: in one column chart over the half disc and
the collar below it they show strips with a line, which in normal position have one value.

## Main results

* `DefectTQFT.FRS.fillingVector_eq_of_halfStrip`: networks with a line in one chart.
* `DefectTQFT.FRS.fillingVector_eq_of_halfDisc`: networks in one half disc.
* `DefectTQFT.FRS.isHalfDiscInvariant`: the invariance in half discs.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj Set Function DGGPR
open RibbonGraphB (unitSquare openSquare Diagram)
open scoped ContDiff Manifold Topology

noncomputable section

universe v

namespace DefectTQFT.FRS

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} (Z : RTTheory k θ d)
  (hθ : TensorCat.IsModular k θ) (hd : d ^ 2 = TensorCat.premodularDim k θ)
  {A : C} [FrobeniusObj A] (hs : TensorCat.IsSymmetricAlgebra A θ ε[A])
  (hμΔ : Δ[A] ≫ μ[A] = 𝟙 A) {X : WorldSheet k A} {D : Double X}

include hθ hd hs hμΔ in
/-- **Networks with a line in one chart.** -/
theorem fillingVector_eq_of_halfStrip {Γ : ColumnChart X} {N N' : Network X} {n m : ℕ}
    {a : Fin n → ℝ} {b : Fin m → ℝ} {ℓ : ℝ} {src tgt : Mod C A}
    (h : IsHalfStrip Γ N a b ℓ src tgt) (h' : IsHalfStrip Γ N' a b ℓ src tgt)
    (hfield : ∀ β, HasFieldIn Γ N β ↔ HasFieldIn Γ N' β)
    (hagree : Network.AgreeOn D.height N N' (Γ '' openSquare)ᶜ)
    (hlink : ∀ i j,
      ((a j, (1 : ℝ)) ∈ connectedComponentIn (Γ ⁻¹' N.trace ∩ unitSquare) (a i, 1) ↔
        (a j, (1 : ℝ)) ∈ connectedComponentIn (Γ ⁻¹' N'.trace ∩ unitSquare) (a i, 1)))
    {M M' : DecoratedCobordism DecoratedSurface.empty D.surface} (hM : IsCarried D N M)
    (hM' : IsCarried D N' M') :
    fillingVector Z.map Z.unit M = fillingVector Z.map Z.unit M' := by
  obtain ⟨N₁, h₁, hag₁, hv₁, hf₁, hl₁⟩ := exists_normalStrip Z (D := D) h
  obtain ⟨N₁', h₁', hag₁', hv₁', hf₁', hl₁'⟩ := exists_normalStrip Z (D := D) h'
  obtain ⟨M₁, hM₁⟩ := hv₁.carried_iff.1 ⟨M, hM⟩
  obtain ⟨M₁', hM₁'⟩ := hv₁'.carried_iff.1 ⟨M', hM'⟩
  rw [hv₁.vector_eq M M₁ hM hM₁, hv₁'.vector_eq M' M₁' hM' hM₁']
  have hag := (hag₁.symm.trans hagree).trans hag₁'
  obtain ⟨cola, εa, colb, εb, ht, hb, ht', hb'⟩ := exists_isEdgeHeading h₁.strip hag
  exact fillingVector_eq_of_stripPart Z hθ hd h₁.strip h₁.upright h₁'.strip h₁'.upright ht hb ht'
    hb' hag (fun T T' hT hT' => presentedVal_eq_of_normalStrip hθ.1.2 hs hμΔ h₁ h₁'
      (fun β => (hf₁ β).trans ((hfield β).trans (hf₁' β).symm)) hb
      (fun i j => (hl₁ i j).trans ((hlink i j).trans (hl₁' i j).symm)) hT hT') hM₁ hM₁'

include hθ hd hs hμΔ in
/-- **The half disc move.**  Networks nice in a half disc centred on the boundary which agree
outside it and link the points of the half circle alike give one vector. -/
theorem fillingVector_eq_of_halfDisc {P : Model D} (W : Net.Disc X.carrier)
    (hW : W.centre 0 = 0) (hmark : markSet X ∩ W.carrier ⊆ {W.centrePt}) {N N' : Network X}
    (h : IsHalfDiscPart P N W) (h' : IsHalfDiscPart P N' W)
    (hagree : Network.AgreeOn D.height N N' (P.reach W.openPart)ᶜ)
    (hiff : ∀ p ∈ P.push ⁻¹' N.trace ∩ W.rim, ∀ p' ∈ P.push ⁻¹' N.trace ∩ W.rim,
      Net.Linked (P.push ⁻¹' N.trace) W p p' ↔ Net.Linked (P.push ⁻¹' N'.trace) W p p')
    {M M' : DecoratedCobordism DecoratedSurface.empty D.surface} (hM : IsCarried D N M)
    (hM' : IsCarried D N' M') :
    fillingVector Z.map Z.unit M = fillingVector Z.map Z.unit M' := by
  obtain ⟨Γ, n, m, a, b, ℓ, src, tgt, hS, hS', hfield, hag, hlink⟩ :=
    exists_halfChart P hW hmark h h' hagree hiff
  exact fillingVector_eq_of_halfStrip Z hθ hd hs hμΔ hS hS' hfield hag hlink hM hM'

include hθ hd hs hμΔ in
/-- **The invariance in half discs.** -/
theorem isHalfDiscInvariant (P : Model D) : IsHalfDiscInvariant Z P :=
  fun W hW hmark _ _ h h' hagree hiff _ _ hM hM' =>
    fillingVector_eq_of_halfDisc Z hθ hd hs hμΔ W hW hmark h h' hagree hiff hM hM'

end DefectTQFT.FRS

end
