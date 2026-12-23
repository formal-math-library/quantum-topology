/-
A list cut along one bounded disc, listed again with boundedly many tetrahedra.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.CompressibleDisc
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.CutModel
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.CutTransfer
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.TargetLinks
import Canon.Lemmas.LowDimensionalTopology.MoveBound.TowerArith
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.BaseModelExists
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.FlatDisc

/-!
# The small cut

The cut of an irreducible list along a flat essential disc off its scars has a bundle of parallel
cells over a base with boundedly many special cells, components and defect.  Over a small model of
that base the cut is listed again with a number of tetrahedra that is a power of the number of the
list alone; the numbers of the disc enter only the number of affine pieces.

## Main results

* `LowDimensionalTopology.Tower.exists_small_cut`: the small cut.
-/

open Set Function Topology
open Canon Manifold3 NormalSurface NormalSurfaces NormalSurfaces.Haken
open NormalSurfaces.Retriangulate NormalSurfaces.Haken.Hierarchy Diagram

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A factor below a power is one more exponent. -/
theorem mul_pow_le_pow_add {c n b : ℕ} (a : ℕ) (h : c ≤ n ^ b) : c * n ^ a ≤ n ^ (a + b) := by
  rw [pow_add, mul_comm (n ^ a)]
  exact Nat.mul_le_mul_right _ h

/-- The numerals of the small cut. -/
theorem smallCut_numerals {t b w F c s K o : ℕ} (hF : F ≤ 2 ^ 80 * (t + 1) ^ 2 + 4)
    (hc : c ≤ 64 * (t * w)) (ho : o ≤ F) (hs : s ≤ 10000 * (3 * F + 1))
    (hK : K ≤ (c + 2) ^ 60) :
    o + 6 * s ≤ (t + b + 2) ^ 101 ∧
      (c * s + 1) * (729 * K + 1) ≤ iteratedExp 3 (t + b + w + 10) := by
  obtain ⟨X, hX⟩ : ∃ X, X = t + b + w + 10 := ⟨_, rfl⟩
  have key : ∀ n, 2 ≤ n → t + 1 ≤ n → F ≤ n ^ 98 ∧ s ≤ n ^ 98 := fun n hn ht => by
    have h₁ : 2 ^ 80 * (t + 1) ^ 2 ≤ n ^ 82 :=
      (Nat.mul_le_mul (Nat.pow_le_pow_left hn 80) (Nat.pow_le_pow_left ht 2)).trans_eq
        (pow_add n 80 2).symm
    have h₂ : 32 ≤ n ^ 82 :=
      le_trans (by norm_num : 32 ≤ 2 ^ 5) ((Nat.pow_le_pow_left hn 5).trans
        (Nat.pow_le_pow_right (by omega) (by norm_num)))
    have h₃ : 65536 * n ^ 82 ≤ n ^ 98 :=
      mul_pow_le_pow_add (b := 16) 82 (le_trans (by norm_num) (Nat.pow_le_pow_left hn 16))
    omega
  constructor
  · obtain ⟨hFn, hsn⟩ := key (t + b + 2) (by omega) (by omega)
    have h₁ : 8 * (t + b + 2) ^ 98 ≤ (t + b + 2) ^ 101 := mul_pow_le_pow_add (b := 3) 98
      (le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 2 ≤ t + b + 2) 3))
    omega
  · rw [← hX]
    have hX10 : 10 ≤ X := by omega
    obtain ⟨-, hsX⟩ := key X (by omega) (by omega)
    have hcX : c ≤ X ^ 4 := hc.trans <| by
      calc 64 * (t * w) ≤ X ^ 2 * (X * X) := by
            gcongr
            · exact le_trans (by norm_num) (Nat.pow_le_pow_left hX10 2)
            · omega
            · omega
        _ = X ^ 4 := by ring
    have hcs : c * s + 1 ≤ X ^ 103 := by
      have h₁ : c * s ≤ X ^ 102 := (Nat.mul_le_mul hcX hsX).trans_eq (pow_add X 4 98).symm
      have h₂ : 1 ≤ X ^ 102 := Nat.one_le_pow _ _ (by omega)
      have h₃ : 2 * X ^ 102 ≤ X ^ 103 := mul_pow_le_pow_add (b := 1) 102 (by rw [pow_one]; omega)
      omega
    have hcK : c + 2 ≤ X ^ 5 := by
      have h₁ : 1 ≤ X ^ 4 := Nat.one_le_pow _ _ (by omega)
      have h₂ : 3 * X ^ 4 ≤ X ^ 5 := mul_pow_le_pow_add (b := 1) 4 (by rw [pow_one]; omega)
      omega
    have hKX : 729 * K + 1 ≤ X ^ 303 := by
      have h₁ : K ≤ X ^ 300 :=
        hK.trans ((Nat.pow_le_pow_left hcK 60).trans_eq (pow_mul X 5 60).symm)
      have h₂ : 1 ≤ X ^ 300 := Nat.one_le_pow _ _ (by omega)
      have h₃ : 730 * X ^ 300 ≤ X ^ 303 :=
        mul_pow_le_pow_add (b := 3) 300 (le_trans (by norm_num) (Nat.pow_le_pow_left hX10 3))
      omega
    have htwo : 9 + X ≤ 2 ^ X := by
      have h₁ := (Nat.lt_two_pow_self (n := X - 1))
      have h₂ : 2 ^ X = 2 ^ (X - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      omega
    calc (c * s + 1) * (729 * K + 1) ≤ X ^ 103 * X ^ 303 := Nat.mul_le_mul hcs hKX
      _ = X ^ 406 := (pow_add ..).symm
      _ ≤ (2 ^ X) ^ 406 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2 ^ (X * 406) := (pow_mul ..).symm
      _ ≤ 2 ^ 2 ^ 2 ^ X := Nat.pow_le_pow_right two_pos <| by
          calc X * 406 ≤ 2 ^ X * 2 ^ 9 := Nat.mul_le_mul Nat.lt_two_pow_self.le (by norm_num)
            _ = 2 ^ (9 + X) := by rw [← pow_add, add_comm]
            _ ≤ 2 ^ 2 ^ X := Nat.pow_le_pow_right two_pos htwo
      _ = iteratedExp 3 X := rfl

variable {d : ℕ × List (List ℕ)} {G : Finset (Finset (Fin (d.1 + 1)))}
  {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
  {y : Fin (tetraList d).length × Fin 10 → ℕ} {w : ℕ}

/-- **The small cut.**  An irreducible list in space cut along a bounded flat essential disc off its
scars is the image of a list with boundedly many tetrahedra, whatever the numbers of the disc are,
by a map with boundedly many pieces, and discs retreat into it. -/
theorem exists_small_cut (hd : IsTetrahedronList d)
    (hman : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace d))
    (hirr : Manifold3.IsIrreducible (tetrahedraSpace d))
    (hemb : ∃ e : tetrahedraSpace d → EuclideanSpace ℝ (Fin 3), IsEmbedding e)
    (hG : IsScarring d G)
    (hV : ∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b)
    (hy : IsLabelledNumbers V y) (hw : ∀ t, ∑ k : Fin 10, y (t, k) ≤ w)
    (hD : IsEssentialDisc (flatSet V y)) (hS : Canon.IsProperlyEmbeddedSurface (flatSet V y))
    (hoff : Disjoint (flatSet V y) (scarSet d G)) :
    ∃ (d' : ℕ × List (List ℕ)) (G' : Finset (Finset (Fin (d'.1 + 1))))
      (E : (Fin (d'.1 + 1) → ℝ) → Fin (d.1 + 1) → ℝ),
      IsTetrahedronList d' ∧ (tetraList d').length ≤ ((tetraList d).length + d.1 + 2) ^ 2000 ∧
      d'.1 ≤ ((tetraList d).length + d.1 + 2) ^ 2000 ∧
      TopManifold.IsTopologicalManifold 3 (tetrahedraSpace d') ∧
      Manifold3.IsIrreducible (tetrahedraSpace d') ∧ IsScarring d' G' ∧
      ContinuousOn E (tetrahedraSpace d') ∧ InjOn E (tetrahedraSpace d') ∧
      HasPiecesOn (iteratedExp 3 ((tetraList d).length + d.1 + w + 10)) E (tetrahedraSpace d') ∧
      E '' tetrahedraSpace d' = cutComplement V y ∧
      (∀ u : tetrahedraSpace d', u ∈ scarSet d' G' ↔
        E u ∈ placedBand V y {r | |r| = 1 / 4} ∪ Subtype.val '' scarSet d G) ∧
      Canon.Chartwise.DiscsRetreat univ
        (Subtype.val ⁻¹' cutComplement V y : Set (tetrahedraSpace d)) := by
  classical
  have : CompactSpace (tetrahedraSpace d) :=
    compactSpace_tetrahedraSpace
  obtain ⟨e, he⟩ := hemb
  obtain ⟨φ, L, q, G', hcentre, hd', -, -, hφ, -, hsupp, hor, hirr', -, -, hret, hG', hscar,
    hband, -⟩ := exists_scarCut hd (isOrientableManifold_of_isEmbedding hman he) hirr he hG hV hy
      hw hD hS hoff
  obtain ⟨Φ, hΦ, B, P, hP, hcard, hout, hspec, -, hcomp, heul, hends, hlevel, hbdry⟩ :=
    exists_flat_base hV hy (isTriangleAtMostTwo_of_manifold hd hV hman)
      (isEdgeLinked_of_manifold hd hV hman)
  let _ : Fintype B.CellPoint := Fintype.ofFinite _
  obtain ⟨s, K, M, hs, hK, hM, -⟩ := Bundle.exists_baseModel hP hbdry
  obtain ⟨d₂, h, g, F, hd₂, hlen, hlab, hg, -, hgK, hF⟩ := exists_marked_model hd hV hy hoff
    (fun a k l => by rw [hcentre]; exact hends a k l)
    (fun a k l l' i => by rw [hcentre, hcentre]; exact hlevel a k l l' i)
    hcentre hd' hφ hsupp hband hscar hP M hM
  obtain ⟨G₂, hman₂, hirr₂, hG₂, hEc, hEi, hEp, hEim, hset⟩ :=
    exists_transfer hy hφ hor hirr' hG' hscar hband h hg hgK F hF
  have hflat : flatBound V y ≤ 2 ^ 80 * ((tetraList d).length + 1) ^ 2 + 4 := by
    rw [flatBound, Fintype.card_fin]
    exact Nat.add_le_add_left (flatDefect_le_four_of_isEssentialDisc hd hV hy hD) _
  have hΦc : Nat.card Φ ≤ 64 * ((tetraList d).length * w) :=
    hcard.trans (Nat.mul_le_mul_left _ ((Finset.sum_le_sum fun t _ => hw t).trans_eq (by simp)))
  obtain ⟨hsmall, hpieces⟩ := smallCut_numerals (b := d.1) hflat
    (Fintype.card_eq_nat_card.trans_le hΦc) le_rfl
    (hs.trans (Nat.mul_le_mul_left _ (by omega))) hK
  set n := (tetraList d).length + d.1 + 2
  have hn : 2 ≤ n := by omega
  have hd₂len : d₂.2.length ≤ n ^ 101 := hlen.trans ((Nat.add_le_add_right hout _).trans hsmall)
  have hgrow : ∀ a ≤ 103, n ^ a ≤ n ^ 2000 := fun a ha =>
    Nat.pow_le_pow_right (by omega) (ha.trans (by norm_num))
  have hfour : 4 * n ^ 101 ≤ n ^ 103 :=
    mul_pow_le_pow_add (b := 2) 101 (Nat.pow_le_pow_left hn 2)
  exact ⟨d₂, G₂, L ∘ g, hd₂, (length_tetraList_le d₂).trans (hd₂len.trans (hgrow _ (by norm_num))),
    (hlab.trans (Nat.mul_le_mul_left 4 hd₂len)).trans (hfour.trans (hgrow _ le_rfl)),
    hman₂, hirr₂, hG₂, hEc, hEi, hEp.mono hpieces, hEim, hset, hret⟩

end LowDimensionalTopology.Tower
