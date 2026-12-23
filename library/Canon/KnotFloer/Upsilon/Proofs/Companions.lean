/-
Companions of blown grids with Alexander polynomial one and top state as high as one likes.
-/
import Canon.KnotFloer.Upsilon.Proofs.CompanionFamily
import Canon.Lemmas.Alexander.ClosedBraid
import Canon.Lemmas.Grid.Torsion.BlockSumKnot
import Canon.Lemmas.FurtherProofs.UpsilonSplit.CompanionBlocks

/-!
# Companions

The braids of the two blocks have unit Alexander polynomial, so their knots have Alexander
polynomial one, and block sums of them are companions.

## Main results

* `Knot.exists_companions`: for every bound a companion of framing zero in the corner form, as
  `Knot.exists_bending_of_companions` needs.
-/

open scoped Manifold LaurentPolynomial
open Metric Grid FurtherProofs.UpsilonSplit

namespace Knot

/-- A diagram of a knot whose braid has unit Alexander polynomial presents a knot of Alexander
polynomial one. -/
private theorem exists_presents_isAlexanderPolynomial_one {n : ℕ} [NeZero n] (G : Diagram n)
    (hG : ∀ i j, G.comp i = G.comp j)
    (hu : IsUnit (Burau.alexander (Braid.BraidGroup.mk G.braidStrands
      (FreeGroup.mk G.braidWord)))) :
    ∃ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      G.Presents K ∧ Alexander.IsAlexanderPolynomial ↥K.complement (1 : ℤ[T;T⁻¹]) := by
  have hstart : Function.Bijective (G.comp ∘ ![(0 : Fin n)]) :=
    ⟨fun a b _ => Subsingleton.elim a b, fun y => ⟨0, by
      obtain ⟨i, rfl⟩ := G.comp_surjective y
      exact hG _ _⟩⟩
  set L := G.gridLink ![(0 : Fin n)] hstart.1
  have hgrid : G.IsGridLink L ![(0 : Fin n)] :=
    ⟨hstart, Diagram.isGridCurve_gridLink _ _ hstart.1⟩
  have hiff := Alexander.isAlexanderPolynomial_iff_of_isClosure (K := L.toSphere)
    (Link.IsotopicB.refl _) (Diagram.isClosure_of_isGridLink hgrid)
  exact ⟨L.toSphere, (Diagram.presentsAt_toSphere hstart hgrid.2).presents,
    ((hiff _).2 ⟨0, Or.inl rfl⟩).of_associated (by simpa using associated_one_iff_isUnit.2 hu)⟩

/-- **Companions**: for every bound a companion grid in the corner form, of framing zero, of a
knot with Alexander polynomial one, with top value above the bound. -/
theorem exists_companions (m : ℕ) :
    ∃ (L : ℕ) (cp rp : Equiv.Perm (Fin (L + 1))), 2 ≤ L ∧ cp 0 = 1 ∧
      cp (Fin.last L) = 0 ∧ rp (Fin.last L) = 0 ∧ rp (Fin.last L - 1) < rp 0 ∧
      blownFraming cp rp = 0 ∧
      ∃ (H : Diagram (L + 1)) (K₀ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
        (∀ i, H.O (cp i) = rp (i - 1)) ∧ (∀ i, H.X (cp i) = rp i) ∧ H.Presents K₀ ∧
          Alexander.IsAlexanderPolynomial ↥K₀.complement (1 : ℤ[T;T⁻¹]) ∧
          (m : ℤ) ≤ H.totalAlexander H.topState := by
  obtain ⟨K₀, hK₀, hΔ₀⟩ := exists_presents_isAlexanderPolynomial_one firstDiagram
    firstDiagram_comp_eq isUnit_alexander_firstDiagram
  obtain ⟨J, hJ, hΔJ⟩ := exists_presents_isAlexanderPolynomial_one blockDiagram
    blockDiagram_comp_eq isUnit_alexander_blockDiagram
  obtain ⟨L, cp, rp, H, K, hL, hO, hX, hc0, hcL, hrL, hr, hk, hH, hΔ, hm⟩ :=
    exists_companions_of_blocks (L := 13) (k := 12) (by norm_num) firstDiagram blockDiagram
      (by decide +kernel : firstDiagram.X (Fin.last 13) = Fin.last 13)
      (by decide +kernel : blockDiagram.X 0 = 0 ∧ blockDiagram.X (Fin.last 12) = Fin.last 12 ∧
        blockDiagram.O (Fin.last 12) = 0)
      (by decide +kernel : blockDiagram.X (Fin.last 12) = Fin.last 12)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) firstDiagram_framing
      blockDiagram_framing one_le_totalAlexander_blockDiagram hK₀ hJ hΔ₀ hΔJ m
  exact ⟨L, cp, rp, hL, hc0, hcL, hrL, hr, hk, H, K, hO, hX, hH, hΔ, hm⟩

end Knot
