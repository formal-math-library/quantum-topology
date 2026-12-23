/-
A bounded system of discs that leaves an incompressible boundary.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.BandImage
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.BoundaryWeight
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.CompressibleDisc
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.DiscSystem
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.DiscWeight
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.FlatBandFamily
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.LevelTransport
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.SmallCut

/-!
# Iterated cuts along discs

While the boundary of what a system of discs leaves is compressible, one more bounded disc lowers
the weight of that boundary.  There are at most polynomially many cuts, the list grows by a fixed
power at each and the pieces by a fixed power once a tower of fixed height is allowed, so the last
system is within thirty storeys of the size of the target.

## Main results

* `LowDimensionalTopology.Tower.IsDiscSystem.exists_step`: one more disc, of smaller weight.
* `LowDimensionalTopology.Tower.exists_discSystem_of_compressible`: **the last system**.

This file contains auxiliary lemmas only.
-/

open Set Function Topology Diagram NormalSurface NormalSurfaces NormalSurfaces.Retriangulate
open NormalSurfaces.Haken NormalSurfaces.Haken.Hierarchy Manifold3 Canon.Chartwise

noncomputable section

namespace LowDimensionalTopology.Tower

variable {dY d : ℕ × List (List ℕ)} {T K : ℕ} {G : Finset (Finset (Fin (d.1 + 1)))}
  {E : (Fin (d.1 + 1) → ℝ) → Fin (dY.1 + 1) → ℝ} {S : Set (tetrahedraSpace dY)}
  {c : S × ℝ → tetrahedraSpace dY}

/-- **One more bounded disc.**  It lowers the weight of the boundary that is left. -/
theorem IsDiscSystem.exists_step (h : IsDiscSystem T K dY d G E S c)
    (hman : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace dY))
    (hemb : ∃ e : tetrahedraSpace dY → EuclideanSpace ℝ (Fin 3), IsEmbedding e)
    (hcomp : ¬ DiscsRetreat univ (edgeSet (univ : Set (tetrahedraSpace d)))) {A : ℕ}
    (hA : iteratedExp 3 (2 * T + 10 * 2 ^ (20 * (T + 1)) + 10) ≤ A) :
    ∃ (d' : ℕ × List (List ℕ)) (G' : Finset (Finset (Fin (d'.1 + 1))))
      (E' : (Fin (d'.1 + 1) → ℝ) → Fin (dY.1 + 1) → ℝ) (S' : Set (tetrahedraSpace dY))
      (c' : S' × ℝ → tetrahedraSpace dY),
      IsDiscSystem ((2 * T + 2) ^ 2000) (3 * (A + K + dY.1 + 10) ^ 62) dY d' G' E' S' c' ∧
        S'.Nonempty ∧ Canon.surfaceWeight (TopManifold.boundary 3 (tetrahedraSpace d')) <
          Canon.surfaceWeight (TopManifold.boundary 3 (tetrahedraSpace d)) := by
  classical
  obtain ⟨e, he, -, -⟩ := h.exists_embedding
  obtain ⟨f, hf⟩ := hemb
  have hemb' : ∃ g : tetrahedraSpace d → EuclideanSpace ℝ (Fin 3), IsEmbedding g :=
    ⟨f ∘ e, hf.comp he⟩
  have : CompactSpace (tetrahedraSpace d) := compactSpace_tetrahedraSpace
  obtain ⟨V, y, hV, hy, hle, hD, hS, hoff⟩ := exists_disc_of_compressible h.isList h.isManifold
    h.isIrreducible hemb' h.isScarring hcomp
  have hT := h.card_tetraList_le
  have hl := h.card_label_le
  set w := 10 * 2 ^ (20 * (T + 1)) with hw
  have hsum : ∀ t, ∑ k : Fin 10, y (t, k) ≤ w := fun t =>
    (Finset.sum_le_card_nsmul _ _ _ fun k _ => (hle (t, k)).trans
      (Nat.pow_le_pow_right two_pos (by omega : 20 * ((tetraList d).length + 1) ≤ 20 * (T + 1))))
      |>.trans_eq (by simp [hw])
  have hA' : iteratedExp 3 ((tetraList d).length + d.1 + w + 10) ≤ A :=
    (iteratedExp_mono_right 3 (by omega)).trans hA
  obtain ⟨b, hb, hrest, hends⟩ :=
    exists_bandFamily_flat h.isList h.isManifold hV hy hsum hD
  obtain ⟨d', G', E', hd', hlen', hlab', hman', hirr', hG', hc', hi', hp', himage, hscar, hr⟩ :=
    exists_small_cut h.isList h.isManifold h.isIrreducible hemb' h.isScarring hV hy hsum hD hS hoff
  obtain ⟨F, hF, hF4, hFim, hFh⟩ :=
    (hb.mono hA').exists_image h.continuousOn h.injOn h.pieces
  -- the band is off the scars
  have hoff' : Disjoint (b '' {p | |p.2| ≤ 1}) (scarSet d G) := by
    refine disjoint_left.2 fun p hp hps => ?_
    have hpb : (p : Fin (d.1 + 1) → ℝ) ∈ placedBand V y {r | |r| ≤ 1 / 4} := by
      by_cases hend : p ∈ b '' {q | |q.2| = 1}
      · obtain ⟨t, v, ⟨k, j, hj, hr⟩, hv⟩ := mem_iUnion.1 (hends.subset ⟨p, hend, rfl⟩)
        exact mem_iUnion.2 ⟨t, v, ⟨k, j, hj, le_of_eq (Set.mem_ofPred.1 hr)⟩, hv⟩
      · have hnot : (p : Fin (d.1 + 1) → ℝ) ∉ cutComplement V y := by
          rw [← hrest, Subtype.val_injective.mem_set_image]
          obtain ⟨q, hq, hqp⟩ := hp
          exact fun hpc => hpc ⟨q, lt_of_le_of_ne hq fun he => hend ⟨q, he, hqp⟩, hqp⟩
        obtain ⟨t, v, hv⟩ := mem_iUnion.1
          ((iUnion_placeMap_eq_space h.isList hV).superset p.2)
        by_contra hband
        refine hnot (mem_iUnion.2 ⟨t, ⟨v, hv.1⟩, fun ⟨k, j, hj, hr⟩ => hband ?_, hv.2⟩)
        exact mem_iUnion.2 ⟨t, ⟨v, hv.1⟩, ⟨k, j, hj, le_of_lt (Set.mem_ofPred.1 hr)⟩, hv.2⟩
    obtain ⟨q, hq, hqp⟩ := exists_mem_flatSet_of_mem_band hV h.isList hy hpb
    obtain ⟨s, hs, hps⟩ := hps
    exact disjoint_left.1 hoff hq ⟨s, hs, fun i hi => hps i (hqp i hi)⟩
  have hpre : (Subtype.val ⁻¹' cutComplement V y : Set (tetrahedraSpace d)) =
      (b '' {p | |p.2| < 1})ᶜ := by
    rw [← hrest, preimage_image_eq _ Subtype.val_injective]
  have hKL : K * iteratedExp 3 ((tetraList d).length + d.1 + w + 10) ≤
      3 * (A + K + dY.1 + 10) ^ 62 := by
    refine (Nat.mul_le_mul_left K hA').trans ((Nat.mul_le_mul (by omega : K ≤ A + K + dY.1 + 10)
      (by omega : A ≤ A + K + dY.1 + 10)).trans ?_)
    rw [← pow_two]
    exact (Nat.pow_le_pow_right (by omega) (by norm_num)).trans
      (Nat.le_mul_of_pos_left _ (by omega))
  have hKM : K + (A + K + dY.1 + 10) ^ 61 ≤ 3 * (A + K + dY.1 + 10) ^ 62 := by
    have h1 := Nat.pow_le_pow_right (show 0 < A + K + dY.1 + 10 by omega) (show 61 ≤ 62 by norm_num)
    have h2 := Nat.le_self_pow (show 62 ≠ 0 by norm_num) (A + K + dY.1 + 10)
    omega
  have hn : ((tetraList d).length + d.1 + 2) ^ 2000 ≤ (2 * T + 2) ^ 2000 :=
    Nat.pow_le_pow_left (by omega) _
  obtain ⟨S', c', hsys, hne⟩ := h.exists_cut hman (hb.mono (hA'.trans
      ((by omega : A ≤ A + K + dY.1 + 10).trans (Nat.le_self_pow (by norm_num) _)))) hD hoff'
    ⟨F, hF, hF4, hFim, hFh⟩ hd' (hlen'.trans hn) (hlab'.trans hn) hman' hirr' hG' hc' hi'
    hp' (himage.trans hrest.symm) (by rwa [hends]) (hpre ▸ hr) hKL hKM
  refine ⟨d', G', E ∘ E', S', c', hsys, hne, ?_⟩
  -- the weight falls
  have hcpt := NormalSurfaces.compactSpace_tetrahedraSpace (d := d')
  have hmaps : ∀ u : tetrahedraSpace d', E' u ∈ cutComplement V y := fun u =>
    himage.subset ⟨u, u.2, rfl⟩
  have hX : TopManifold.IsTopologicalManifold 3 ↥(b '' {p | |p.2| < 1})ᶜ := by
    let g : tetrahedraSpace d' → cutComplement V y := fun u => ⟨E' u, hmaps u⟩
    have hg : Continuous g :=
      (hc'.comp_continuous continuous_subtype_val fun u => u.2).subtype_mk _
    let φ := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g
      ⟨fun u v huv => Subtype.ext (hi' u.2 v.2 (congrArg Subtype.val huv)),
        fun q => ((himage.superset q.2).elim fun u hu =>
          ⟨⟨u, hu.1⟩, Subtype.ext hu.2⟩)⟩) hg
    exact hman'.of_homeomorph (φ.trans ((Homeomorph.setCongr hrest.symm).trans
      (IsEmbedding.subtypeVal.homeomorphImage _).symm))
  refine lt_of_eq_of_lt ?_ (surfaceWeight_boundary_lt_of_cut h.isManifold hD hb.isCutAlong hX)
  let g : tetrahedraSpace d' → ↥(b '' {p | |p.2| < 1})ᶜ := fun u =>
    ⟨⟨E' u, cutComplement_subset_space h.isList hV y (hmaps u)⟩,
      hpre.subset (show E' u ∈ cutComplement V y from hmaps u)⟩
  have hg : Continuous g :=
    (((hc'.comp_continuous continuous_subtype_val fun u => u.2).subtype_mk _)).subtype_mk _
  let φ : tetrahedraSpace d' ≃ₜ ↥(b '' {p | |p.2| < 1})ᶜ :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g
      ⟨fun u v huv => Subtype.ext (hi' u.2 v.2
        (congrArg (fun q : ↥(b '' {p | |p.2| < 1})ᶜ => q.1.1) huv)),
        fun q => ((himage.superset (hpre.superset q.2)).elim fun u hu =>
          ⟨⟨u, hu.1⟩, Subtype.ext (Subtype.ext hu.2)⟩)⟩) hg
  exact Canon.surfaceWeight_congr ((φ.image _).trans
    (Homeomorph.setCongr (TopManifold.image_boundary φ)))

/-- **The last system.**  A compressible target has a bounded system of discs that leaves an
incompressible boundary. -/
theorem exists_discSystem_of_compressible (s : ℕ) (dY : ℕ × List (List ℕ))
    (hdY : IsTetrahedronList dY) (hs : (tetraList dY).length ≤ s) (hl : dY.1 ≤ s)
    (hman : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace dY))
    (hirr : Manifold3.IsIrreducible (tetrahedraSpace dY))
    (hemb : ∃ e : tetrahedraSpace dY → EuclideanSpace ℝ (Fin 3), IsEmbedding e)
    (hcomp : ¬ DiscsRetreat univ (edgeSet (univ : Set (tetrahedraSpace dY)))) :
    ∃ T K d G E S c, IsDiscSystem T K dY d G E S c ∧ K ≤ iteratedExp 30 (s + 10) ∧ S.Nonempty ∧
      DiscsRetreat univ (edgeSet (univ : Set (tetrahedraSpace d))) := by
  set X := s + 10 with hX
  set N := (s + 2) ^ 5 with hN
  set B := 2 * X with hB
  -- the list after `n` cuts, and one bound for the discs of all cuts
  set Tmax := B ^ 4000 ^ N with hTmax
  set A := iteratedExp 3 (2 * Tmax + 10 * 2 ^ (20 * (Tmax + 1)) + 10) + X + 10 with hA
  suffices key : ∀ m n d G E S c, IsDiscSystem (B ^ 4000 ^ n) (A ^ 200 ^ n) dY d G E S c →
      Canon.surfaceWeight (TopManifold.boundary 3 (tetrahedraSpace d)) ≤ m → n + m ≤ N →
      (S.Nonempty ∨ ¬ DiscsRetreat univ (edgeSet (univ : Set (tetrahedraSpace d)))) →
      ∃ n ≤ N, ∃ d G E S c, IsDiscSystem (B ^ 4000 ^ n) (A ^ 200 ^ n) dY d G E S c ∧
        S.Nonempty ∧ DiscsRetreat univ (edgeSet (univ : Set (tetrahedraSpace d))) by
    obtain ⟨c₀, h₀⟩ := exists_isDiscSystem_empty (T := B ^ 4000 ^ 0) (K := A ^ 200 ^ 0) hdY
      (by simp only [pow_zero, pow_one]; omega) (by simp only [pow_zero, pow_one]; omega) hman hirr
      (by simp only [pow_zero, pow_one]; omega)
    obtain ⟨n, hn, d, G, E, S, c, hsys, hne, hinc⟩ :=
      key N 0 dY ∅ id ∅ c₀ h₀ (surfaceWeight_boundary_le hman hl) (by omega) (.inr hcomp)
    refine ⟨_, _, d, G, E, S, c, hsys, ?_, hne, hinc⟩
    -- the tower
    have hXpos : 0 < X := by omega
    have hup : ∀ {j k a : ℕ}, a ≤ iteratedExp j X → j ≤ k → a ≤ iteratedExp k X :=
      fun ha hjk => ha.trans (iteratedExp_le_iteratedExp hjk le_rfl)
    have hsmall : ∀ a : ℕ, a ≤ 4000 → a ≤ iteratedExp 2 X := fun a ha => by
      refine ha.trans (le_trans ?_ (iteratedExp_mono_right 2 (show 4 ≤ X by omega)))
      show 4000 ≤ 2 ^ 2 ^ 4
      norm_num
    have hNle : N ≤ iteratedExp 5 X :=
      iteratedExp_pow_le hXpos (hup (show s + 2 ≤ iteratedExp 0 X by simp [hX]) (Nat.zero_le _))
        (hsmall 5 (by norm_num))
    have hpow : 4000 ^ N ≤ iteratedExp 8 X :=
      iteratedExp_pow_le hXpos (hup (hsmall 4000 le_rfl) (by norm_num)) hNle
    have hBle : B ≤ iteratedExp 8 X :=
      hup (show B ≤ iteratedExp 1 X from two_mul_iteratedExp_le 0 hXpos) (by norm_num)
    have hTle : Tmax ≤ iteratedExp 11 X := iteratedExp_pow_le hXpos hBle hpow
    have hlin : 20 * Tmax + 20 ≤ iteratedExp 14 X :=
      iteratedExp_linear_le hXpos (hup (hsmall 20 (by norm_num)) (by norm_num)) hTle
        (hup (hsmall 20 (by norm_num)) (by norm_num))
    have hexp : 2 ^ (20 * (Tmax + 1)) ≤ iteratedExp 15 X := by
      rw [iteratedExp_succ]
      exact Nat.pow_le_pow_right two_pos (by omega)
    have htwo : ∀ k, 2 * iteratedExp k X ≤ iteratedExp (k + 1) X := fun k =>
      two_mul_iteratedExp_le k hXpos
    have hten : 10 * 2 ^ (20 * (Tmax + 1)) + 10 ≤ iteratedExp 18 X :=
      iteratedExp_linear_le hXpos (hup (hsmall 10 (by norm_num)) (by norm_num)) hexp
        (hup (hsmall 10 (by norm_num)) (by norm_num))
    have hin : 2 * Tmax + 10 * 2 ^ (20 * (Tmax + 1)) + 10 ≤ iteratedExp 19 X := by
      have h₁ : 2 * Tmax ≤ iteratedExp 18 X :=
        hup ((Nat.mul_le_mul_left 2 hTle).trans (htwo 11)) (by norm_num)
      have : 2 * iteratedExp 18 X ≤ iteratedExp 19 X := htwo 18
      omega
    have hAle : A ≤ iteratedExp 23 X := by
      have h₁ : iteratedExp 3 (2 * Tmax + 10 * 2 ^ (20 * (Tmax + 1)) + 10) ≤ iteratedExp 22 X :=
        (iteratedExp_mono_right 3 hin).trans_eq (iteratedExp_add 3 19 X).symm
      have h₂ : X + 10 ≤ iteratedExp 22 X := hup (show X + 10 ≤ iteratedExp 1 X from
        ((by omega : X + 10 ≤ 2 * X)).trans (two_mul_iteratedExp_le 0 hXpos)) (by norm_num)
      have : 2 * iteratedExp 22 X ≤ iteratedExp 23 X := htwo 22
      omega
    have hpow' : 200 ^ N ≤ iteratedExp 8 X :=
      (Nat.pow_le_pow_left (by norm_num) N).trans hpow
    calc A ^ 200 ^ n ≤ A ^ 200 ^ N :=
          Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by norm_num) hn)
      _ ≤ iteratedExp 26 X := iteratedExp_pow_le hXpos hAle (hup hpow' (by norm_num))
      _ ≤ iteratedExp 30 X := iteratedExp_le_iteratedExp (by norm_num) le_rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro n d G E S c h hm hnm hor
    by_cases hinc : DiscsRetreat univ (edgeSet (univ : Set (tetrahedraSpace d)))
    · exact ⟨n, by omega, d, G, E, S, c, h, hor.resolve_right (not_not_intro hinc), hinc⟩
    have hT : B ^ 4000 ^ n ≤ Tmax :=
      Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by norm_num) (by omega))
    set T := B ^ 4000 ^ n with hTdef
    set K := A ^ 200 ^ n with hKdef
    obtain ⟨d', G', E', S', c', h', hne, hlt⟩ := h.exists_step hman hemb hinc
      (A := A) (by
        have h₁ := Nat.pow_le_pow_right (show 0 < 2 by norm_num)
          (show 20 * (T + 1) ≤ 20 * (Tmax + 1) by omega)
        have h₂ := iteratedExp_mono_right 3 (show 2 * T + 10 * 2 ^ (20 * (T + 1)) + 10 ≤
          2 * Tmax + 10 * 2 ^ (20 * (Tmax + 1)) + 10 by omega)
        omega)
    have hT4 : 4 ≤ T := le_trans (by omega : 4 ≤ B) (Nat.le_self_pow (by positivity) B)
    have hKA : A ≤ K := Nat.le_self_pow (by positivity) A
    have hmono : ∀ {T₁ T₂ K₁ K₂}, T₁ ≤ T₂ → K₁ ≤ K₂ → IsDiscSystem T₁ K₁ dY d' G' E' S' c' →
        IsDiscSystem T₂ K₂ dY d' G' E' S' c' := fun hTT hKK h₁ =>
      { h₁ with
        card_tetraList_le := h₁.card_tetraList_le.trans hTT
        card_label_le := h₁.card_label_le.trans hTT
        isBandFamily := h₁.isBandFamily.mono hKK
        pieces := h₁.pieces.mono hKK }
    refine ih (Canon.surfaceWeight (TopManifold.boundary 3 (tetrahedraSpace d'))) (by omega)
      (n + 1) d' G' E' S' c' (hmono ?_ ?_ h') le_rfl (by omega) (.inl hne)
    · calc (2 * T + 2) ^ 2000 ≤ (T * T) ^ 2000 :=
            Nat.pow_le_pow_left
              ((by omega : 2 * T + 2 ≤ 4 * T).trans (Nat.mul_le_mul_right _ hT4)) _
        _ = T ^ 4000 := by rw [← pow_two, ← pow_mul]
        _ = B ^ 4000 ^ (n + 1) := by rw [hTdef, ← pow_mul, pow_succ]
    · have h4 : A + K + dY.1 + 10 ≤ K * K :=
        (by omega : A + K + dY.1 + 10 ≤ 4 * K).trans (Nat.mul_le_mul_right _ (by omega))
      calc 3 * (A + K + dY.1 + 10) ^ 62 ≤ K * (K * K) ^ 62 :=
            Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left h4 _)
        _ = K ^ 125 := by ring
        _ ≤ K ^ 200 := Nat.pow_le_pow_right (by omega) (by norm_num)
        _ = A ^ 200 ^ (n + 1) := by rw [hKdef, ← pow_mul, pow_succ]

end LowDimensionalTopology.Tower
