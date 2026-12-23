/-
The Euler characteristic of the bundle part of a characteristic submanifold.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Alternating.Facial
import Canon.Knot.StateSurfaceGuts.Proofs.BundleCount.Count
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Engulf.Engulf
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realisation
import Canon.Knot.StateSurfaceGuts.Proofs.Position.NormalPosition
import Canon.Lemmas.SkeinStructure.Guts.PieceMonotone

/-!
# The bundle part of a characteristic submanifold

A characteristic submanifold and a submanifold that realises the chords of a prime disc system lie
in each other up to isotopy.  So their bundle parts have the same Euler characteristic, which is
found from the gaps of the discs and the pairs of faces of the strips.

## Main results

* `SkeinStructure.Guts.neg_eulerCharacteristic_intervalBundlePart_eq_of_isLabelled`
-/

open Set Topology Metric Manifold3 AlgebraicTopology TopManifold
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

variable {X : Type} [TopologicalSpace X] [T2Space X] {P C C' : Set X} {m : ℕ}

/-- A fibred submanifold that holds the image of another has no greater Euler characteristic of
bundle part, when every boundary component carries a loop of infinite order. -/
theorem eulerCharacteristic_intervalBundlePart_le_of_image_subset (hX : IsPared P)
    (μ : ROrientation ℤ 3 ↥(boundary 3 X)ᶜ)
    (hloop : ∀ x : boundary 3 X, ∃ y ∈ connectedComponent x,
      ∃ γ : FundamentalGroup (boundary 3 X) y,
        ¬ IsOfFinOrder (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ y γ))
    (hC : IsFibredSubmanifold P C) (hC' : IsFibredSubmanifold P C') (e : X ≃ₜ X)
    (hsub : e '' C' ⊆ C) :
    eulerCharacteristic ↥(intervalBundlePart P C) ≤
      eulerCharacteristic ↥(intervalBundlePart P C') := by
  have := hX.compactSpace
  obtain ⟨k, c, hc, hinj⟩ := exists_isCollaredPiece_of_isFibredSubmanifold hC
  obtain ⟨k', c', hc', hinj'⟩ := exists_isCollaredPiece_of_isFibredSubmanifold hC'
  rw [eulerCharacteristic_intervalBundlePart_eq hX.isManifold μ hc hC.2.2.1,
    eulerCharacteristic_intervalBundlePart_eq hX.isManifold μ hc' hC'.2.2.1,
    eulerCharacteristic_eq_of_homeomorph (e.image C')]
  refine (hc'.image e).eulerCharacteristic_le_of_subset hX.isManifold μ hloop (fun i => ?_) hc hinj
    hsub
  simpa [← range_comp, Function.comp_def] using (hinj' i).image e

/-- **The bundle part of a characteristic submanifold** counts the gaps and the pairs of faces of a
labelled prime system. -/
theorem neg_eulerCharacteristic_intervalBundlePart_eq_of_isLabelled (hX : IsPared P)
    (hP : IsIncompressiblePair P) (hm : 0 < m) {D : DiscSystem P m} (hD : D.IsPrime)
    (h2 : D.HasTwoSides) {α S φ β V N : Type*} {slot : (Σ i, Fin (D.sides i)) ≃ S}
    {down : Fin m → Bool} {K : Clusters α φ β V N} {e : S → α} {next : Equiv.Perm S}
    {across : S → S} {τ : α → α} {up : S → S → Prop} (he : Function.Injective e)
    (hnext : ∀ x, e (next x) = K.succ (e x))
    (hL : DiscSystem.IsLabelled D slot down (fun x => K.lo (e x)) next across up)
    (hK : K.IsBanded τ)
    (hdisc : ∀ x y, K.disc (e x) = K.disc (e y) ↔ (slot.symm x).1 = (slot.symm y).1)
    (hblock : ∀ x y, DiscSystem.SameBlock next across x y → K.block (e x) = K.block (e y))
    (hup : ∀ x y, Relation.EqvGen up x y → K.UpRel (e x) (e y))
    (hC : IsCharacteristicSubmanifold P C) :
    -eulerCharacteristic ↥(intervalBundlePart P C) =
      (D.gapEdges.ncard : ℤ) - (D.stripFaces '' (parabolic P ∩ D.cut)).ncard := by
  obtain ⟨hM, -, ⟨o⟩, -⟩ := id hP
  obtain ⟨μ⟩ := o.nonempty_rOrientation
  have hloop := D.exists_loop_boundary hX (fun i => (two_pos.trans_le (hD.two_le_sides i)).ne') hm
  obtain ⟨C₀, h₀, hr, hstrip⟩ := DiscSystem.exists_isNormalFibred_realises hX hP hD h2
  -- the characteristic submanifold and this one lie in each other up to isotopy
  have hle := eulerCharacteristic_intervalBundlePart_le hC hloop h₀.isFibred
  have hge : eulerCharacteristic ↥(intervalBundlePart P C₀) ≤
      eulerCharacteristic ↥(intervalBundlePart P C) := by
    obtain ⟨h, -, hh, -, hn, -⟩ := exists_keepsSet_isNormalFibred_of_normalisation hX D
      (fun H hqA => exists_keepsSet_isNormal hX hP D hD H hqA) hC.2.1
      (fun j : Fin 0 => j.elim0) ⟨fun i => i.elim0, fun j => j.elim0, fun j => j.elim0,
        fun i => i.elim Fin.elim0 Fin.elim0⟩ (fun j => j.elim0) fun j => j.elim0
    obtain ⟨k, hk, hsub⟩ := exists_keepsSet_subset_of_realises hX hP hm D hD h2 h₀ hr hn
    exact eulerCharacteristic_intervalBundlePart_le_of_image_subset hX μ hloop h₀.isFibred hC.2.1
      ((h 1).trans (k 1)) ((image_comp (k 1) (h 1) C).subset.trans hsub)
  rw [hle.antisymm hge]
  refine DiscSystem.neg_eulerCharacteristic_intervalBundlePart_eq hX hP hm hD h2 h₀ hr
    (fun _ _ _ _ hd hp ⟨_, _, hp₀⟩ =>
      hL.isFacial_of_facial_partner hK he hnext hdisc hblock hup hd hp hp₀) fun x hx h0 => ?_
  -- a bundle component off the parabolic part has cyclic words
  by_contra hne
  rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hne
  obtain ⟨hxC, hWb⟩ := hx
  obtain ⟨x', hx', hx'P⟩ : (connectedComponentIn C₀ x ∩ P).Nonempty := by
    obtain ⟨τ, g, -, -, -, -, -, -, hr'⟩ := id hWb
    obtain ⟨⟨a, -⟩, -⟩ := hr'.symm.subset (mem_connectedComponentIn hxC)
    exact ⟨a, a.2⟩
  rw [connectedComponentIn_eq hx'] at hne h0 hWb
  obtain ⟨g, hg⟩ := DiscSystem.exists_word_mem_zpowers_of_intervalBundle hX hD h₀ hWb hne
    fun c hc => DiscSystem.subsingleton_partners_of_mem_stripChords hX hD h₀ hWb hne
      (fun d hd b hs =>
        hL.isFacial_of_two_le_ncard_partners hK he hnext hdisc hblock hup hd (b := b)
        (one_lt_ncard_iff_nontrivial.2 (not_subsingleton_iff.1 hs))) hstrip hc
  exact h0.not_ge (D.eulerCharacteristic_component_nonneg hX h₀.isFibred
    (connectedComponentIn_subset C₀ x hx') (hX.subset_boundary hx'P) g hg)

end SkeinStructure.Guts

end
