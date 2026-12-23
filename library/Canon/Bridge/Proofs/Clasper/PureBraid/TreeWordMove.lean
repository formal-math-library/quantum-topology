/-
Replacements of braids of trees in balls are `C_k`-equivalences of links with star chart claspers.
-/
import Canon.Bridge.Proofs.Clasper.LinkIsotopy
import Canon.Bridge.Proofs.Clasper.PureBraid.ChartLinks
import Canon.Bridge.Proofs.Clasper.PureBraid.RealisedMove
import Canon.Bridge.Proofs.Clasper.StringLink.BoxSoundness
import Canon.Other.Proofs.Lemmas.FiniteType.Goussarov.PkPrimeCk
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.RealisationBrunnian

/-!
# Tree words in balls are moves

The second definition generates `C_k`-equivalence by replacing, in a ball, straight strands by the
braid of a tree on `k + 1` strands.  Read through a chart of the ball such a replacement is an
insertion in the slab, so it is made of insertions of Brunnian braids and their inverses, which
are realised by trees and hence are simple moves along claspers in star charts.  As
`P'_k`-equivalent links are `C_k`-equivalent in the sense of the second definition, they are so in
that of the first.

The maps between the models of the claspers of the two constructions are hypotheses.

## Main results

* `Clasper.Link.cEquivalent_of_replacesBraid`
* `Clasper.Link.cEquivalent_of_isCkEquivalent`
* `Clasper.Link.cEquivalent_of_isPkPrimeEquivalent`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff

namespace Clasper.Link

open Canon (IsSlabChart BraidWord SlabTangle)
open Canon.BraidWord (strand box thinTangle IsTreeWord)
open Canon.SlabTangle (slotBox slot IsInsertion IsInserted)

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold J ∞ M]
  {a c n N : ℕ} {P : Fin a × Bool → M} {o : Manifold.Orientation J M}

/-- Isotopic links of the second definition give equivalent links. -/
theorem equivalent_ofProperLink (γ : Link J M P c) {L L' : Canon.ProperLink J M c a}
    (hi : L.IsIsotopic L') (h : ∀ i b, L.arc i (fromEnd b 0) = P (i, b))
    (h' : ∀ i b, L'.arc i (fromEnd b 0) = P (i, b)) :
    (γ.ofProperLink L h).Equivalent (γ.ofProperLink L' h') :=
  .of_isIsotopic (.trans _ _ _ (isIsotopic_toProperLink_ofProperLink γ L h)
    (.trans _ _ _ hi (.symm _ _ (isIsotopic_toProperLink_ofProperLink γ L' h'))))

/-- A tangle in the slab of a chart keeps the ends of the link. -/
theorem arc_end_linkOf {e : (EuclideanSpace ℝ (Fin 3)) → M} {L : Canon.ProperLink J M c a}
    (hch : IsSlabChart o.toOther n e L) (hL : ∀ i b, L.arc i (fromEnd b 0) = P (i, b))
    (X : SlabTangle n 0) (i : Fin a) (b : Bool) :
    (hch.linkOf X).arc i (fromEnd b 0) = P (i, b) := by
  show IsSlabChart.place e X (L.arc i (fromEnd b 0)) = _
  rw [hch.place_of_isBoundaryPoint X ((L.isProperLinkFamily.arc_boundary i _
    (fromEnd_mem_Icc (left_mem_Icc.2 zero_le_one))).2 (fromEnd_zero_mem b)), hL]

/-- **Insertions of realised braids in the slab of a chart are moves.** -/
theorem relatesInsertions_cEquivalent (m : StarModel)
    {μ : Canon.Clasper.Constituent → SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ)}
    (hm : m.IsCarrying μ)
    (haxis : ∀ p ∈ m.body .diskLeaf,
      (m.bodyMap .diskLeaf p 0 = 0 ∧ m.bodyMap .diskLeaf p 1 = 0) ↔ p.2 = 0)
    (S : ForthModel) (γ₀ : Link J M P c) {e : (EuclideanSpace ℝ (Fin 3)) → M} {L : Canon.ProperLink
        J M c a}
    (hch : IsSlabChart o.toOther n e L) (hL : ∀ i b, L.arc i (fromEnd b 0) = P (i, b))
    {b : BraidWord (N + 2)} (hb : SlabTangle.IsRealised N b) :
    SlabTangle.RelatesInsertions (fun X Y : SlabTangle n 0 =>
      (γ₀.ofProperLink (hch.linkOf X) (arc_end_linkOf hch hL X)).CEquivalent o (N + 1)
        (γ₀.ofProperLink (hch.linkOf Y) (arc_end_linkOf hch hL Y))) b := by
  intro obst hobst
  obtain rfl | ⟨p, hp⟩ := obst.eq_empty_or_nonempty
  swap
  · -- no fixed line passes a box, so no slot is an obstacle
    obtain ⟨X, -, -, hX, -⟩ := hb.exists_insertion hobst
    refine ⟨X, hX, fun e' γ γ' hI => ?_⟩
    obtain ⟨⟨j, -⟩, -⟩ := hI.2.2.1.symm.subset
      (mem_image_of_mem e' (mem_iUnion₂.2 ⟨p, hp, 0, by norm_num, rfl⟩))
    exact j.elim0
  obtain ⟨Φ, hΦ, hmove⟩ := exists_isSimpleCMove_of_isRealised (J := J) (P := P) (c := c) (o := o)
    m hm haxis S hb
  refine ⟨fun p => Φ '' (strand b p '' Icc (-1) 2),
    ⟨b, Φ, rfl, hΦ, fun p => rfl, by simp⟩, fun e' X Y hI => ?_⟩
  obtain ⟨hpos, hheight, -, hX, hY, hout⟩ := hI
  simp only [Finset.notMem_empty, not_false_eq_true, iUnion_true] at hX hY
  set j : (EuclideanSpace ℝ (Fin 3)) → M := e ∘ e' with hj
  have hjpos : Canon.Skein.IsPositiveEmbedding o.toOther j :=
    Canon.Skein.isPositiveEmbedding_of_isOrientationPreserving
      (hch.isPositiveEmbedding.2.1.comp hpos.2.1)
      (hch.isPositiveEmbedding.1.injective.comp hpos.1.injective)
      (hch.isPositiveEmbedding.isOrientationPreserving.comp hpos.isOrientationPreserving
        (hch.isPositiveEmbedding.2.1.mdifferentiable (by simp))
        (hpos.2.1.mdifferentiable (by simp)))
  have hor : (Manifold.Orientation.euclidean 3).Preserves o j := fun x => by
    refine ((Manifold.Orientation.euclidean 3).preservesAt_iff_other o _ _).2 ?_
    have := hjpos.isOrientationPreserving x
    rw [← Manifold.Orientation.toOther_euclidean 3] at this
    exact this
  have hslab : e' '' slotBox (N + 2) ⊆ {p : (EuclideanSpace ℝ (Fin 3)) | p 2 ∈ Icc (0 : ℝ) 1} := by
    rintro _ ⟨x, hx, rfl⟩
    exact Ioo_subset_Icc_self (hheight x hx)
  have hei := hch.isPositiveEmbedding.1.injective
  set G := γ₀.ofProperLink (hch.linkOf X) (arc_end_linkOf hch hL X)
  -- the part of the first link in the ball
  have hmeet : G.carrier ∩ j '' slotBox (N + 2) = j '' ⋃ p : Fin (N + 2), slot p := by
    simp only [G, carrier_ofProperLink, hj, image_comp]
    rw [← hX, image_inter hei]
    refine Subset.antisymm (fun y hy => ⟨?_, hy.2⟩) fun y hy => ⟨?_, hy.2⟩
    · exact (hch.linkOf_inter_slab X).subset ⟨hy.1, image_mono hslab hy.2⟩
    · exact ((hch.linkOf_inter_slab X).symm.subset hy.1).1
  obtain ⟨γ₁, ⟨T, γ₂, hT, hS, -, hdeg, hsurg, heq⟩, hcar, harc, hcirc⟩ :=
    hmove hjpos.1 hjpos.2.1 hor G hmeet
  refine .trans _ γ₁ _ (.rel _ _ (.inl ⟨T, γ₂, hT, hS, hdeg, hsurg, heq⟩))
    (.rel _ _ (.inr (.of_isIsotopic (.trans _ _ _ ?_
      (.symm _ _ (isIsotopic_toProperLink_ofProperLink γ₀ _ _))))))
  -- the first link runs like the given one off the box of the segments
  have hbox : j '' slotBox (N + 2) ⊆ e '' {p : (EuclideanSpace ℝ (Fin 3)) | p 2 ∈ Icc (0 : ℝ) 1} :=
      by
    rw [hj, image_comp]
    exact image_mono hslab
  have hoff : ∀ x ∈ L.image, x ∉ e '' box n →
      IsSlabChart.place e X x = x ∧ x ∉ j '' slotBox (N + 2) := fun x hx hb =>
    ⟨IsSlabChart.place_of_notMem X (hch.notMem_slab hx hb),
      fun hm => hch.notMem_slab hx hb (hbox hm)⟩
  refine hch.isIsotopic_linkOf_of_image_eq ?_ (fun i t ht => ?_) fun i t htI ht => ?_
  · have himg : X.image \ e' '' slotBox (N + 2) = Y.image \ e' '' slotBox (N + 2) := by
      simp only [SlabTangle.image, iUnion_sdiff]
      exact iUnion_congr hout
    have hYimg : Y.image = X.image \ e' '' slotBox (N + 2) ∪
        e' '' ⋃ p, Φ '' (strand b p '' Icc (-1) 2) := by
      rw [himg, ← hY, sdiff_union_inter]
    rw [image_toProperLink, hcar, carrier_ofProperLink, hch.linkOf_image_eq,
      hch.linkOf_image_eq, hYimg, image_union, image_sdiff hei, hj, image_comp, image_comp,
      union_sdiff_distrib, union_assoc]
    congr 1
    exact (disjoint_left.2 fun y hy hy' => hy.2 (image_mono hslab hy')).sdiff_eq_left
  · obtain ⟨h₁, h₂⟩ := hoff _ (Canon.BraidWord.circle_mem_image L i t) ht
    have hG : G.toFun i (2 * Real.pi * t) = L.circle i t := by
      show IsSlabChart.place e X (L.circle i ((2 * Real.pi)⁻¹ * (2 * Real.pi * t))) = _
      rw [inv_mul_cancel_left₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0), h₁]
    rw [toProperLink_circle, hcirc i _ (hG.symm ▸ h₂), hG]
  · obtain ⟨h₁, h₂⟩ := hoff _ (Canon.BraidWord.arc_mem_image L i htI) ht
    have hG : G.arc i (projIcc 0 1 zero_le_one t) = L.arc i t := by
      show IsSlabChart.place e X (L.arc i (projIcc 0 1 zero_le_one t : Icc (0 : ℝ) 1)) = _
      rw [projIcc_of_mem _ htI, h₁]
    rw [toProperLink_arc, harc i _ (hG.symm ▸ h₂), hG]

/-- **Replacing the braid of a tree by straight strands is a `C_(N+1)`-equivalence.** -/
theorem cEquivalent_of_replacesBraid (m : StarModel)
    {μ : Canon.Clasper.Constituent → SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ)}
    (hm : m.IsCarrying μ)
    (haxis : ∀ p ∈ m.body .diskLeaf,
      (m.bodyMap .diskLeaf p 0 = 0 ∧ m.bodyMap .diskLeaf p 1 = 0) ↔ p.2 = 0)
    (S : ForthModel) (γ₀ : Link J M P c) {w : BraidWord (N + 2)} (ht : IsTreeWord N w)
    {g g' : Canon.ProperLink J M c a} (hr : g.ReplacesBraid o.toOther w g')
    (hg : ∀ i b, g.arc i (fromEnd b 0) = P (i, b))
    (hg' : ∀ i b, g'.arc i (fromEnd b 0) = P (i, b)) :
    (γ₀.ofProperLink g hg).CEquivalent o (N + 1) (γ₀.ofProperLink g' hg') := by
  have hw := ht.isPure
  obtain ⟨e, hch, hgY⟩ := hr.exists_isSlabChart hw
  -- the insertion of the word is made of insertions of Brunnian braids
  let R : SlabTangle (N + 2) 0 → SlabTangle (N + 2) 0 → Prop := fun X Y =>
    (γ₀.ofProperLink (hch.linkOf X) (arc_end_linkOf hch hg' X)).CEquivalent o (N + 1)
      (γ₀.ofProperLink (hch.linkOf Y) (arc_end_linkOf hch hg' Y))
  have hR : Equivalence R :=
    ⟨fun X => .refl _, fun h => .symm _ _ h, fun h h' => .trans _ _ _ h h'⟩
  have key : R _ (thinTangle w hw) := SlabTangle.rel_of_treeWord ht
    (fun h => absurd (Finset.mem_univ (0 : Fin (N + 2))) (h ▸ Finset.notMem_empty _))
    (⟨w, Diffeomorph.refl (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞, rfl, fun _ _ => rfl, fun p => by
        simp, by simp⟩ :
      IsInsertion ∅ (Canon.BraidGroup.ofWord w) fun p => strand w p '' Icc (-1) 2)
    (Canon.BraidWord.isInserted_thinTangle w hw) hR
    (fun hi => .rel _ _ (.inr (equivalent_ofProperLink γ₀ (hch.isIsotopic_linkOf hi) _ _)))
    (relatesInsertions_cEquivalent m hm haxis S γ₀ hch hg'
      (SlabTangle.isRealised_brunnianWord N))
    (relatesInsertions_cEquivalent m hm haxis S γ₀ hch hg'
      (SlabTangle.isRealised_invWord_brunnianWord N))
  exact .trans _ _ _ (.rel _ _ (.inr (equivalent_ofProperLink γ₀ hgY hg _)))
    (.trans _ _ _ (.symm _ _ key)
      (.rel _ _ (.inr (equivalent_ofProperLink γ₀ hch.isIsotopic_linkOf_thinTangle_nil _ hg'))))

/-- Isotopic links have the same ends. -/
theorem arc_end_eq_of_isIsotopic {L L' : Canon.ProperLink J M c a} (h : L.IsIsotopic L')
    (i : Fin a) (b : Bool) : L.arc i (fromEnd b 0) = L'.arc i (fromEnd b 0) := by
  induction h with
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  | rel L L' h =>
    obtain ⟨Φ, Ψ, -, -, -, hend, -, h01⟩ := h
    have ht : fromEnd b 0 ∈ Icc (0 : ℝ) 1 := fromEnd_mem_Icc (left_mem_Icc.2 zero_le_one)
    refine Eq.trans ?_ (h01 i _ ht).2
    rcases fromEnd_zero_mem b with e | e
    · rw [e]; exact (hend i 1).1.symm
    · rw [mem_singleton_iff.1 e]; exact (hend i 1).2.symm

/-- **`C_k`-equivalent links of the second construction are `C_k`-equivalent.** -/
theorem cEquivalent_of_isCkEquivalent (m : StarModel)
    {μ : Canon.Clasper.Constituent → SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ)}
    (hm : m.IsCarrying μ)
    (haxis : ∀ p ∈ m.body .diskLeaf,
      (m.bodyMap .diskLeaf p 0 = 0 ∧ m.bodyMap .diskLeaf p 1 = 0) ↔ p.2 = 0)
    (S : ForthModel) {k : ℕ} (hk : 1 ≤ k) {γ γ' : Link J M P c}
    (h : γ.toProperLink.IsCkEquivalent o.toOther k γ'.toProperLink) : γ.CEquivalent o k γ' := by
  have key : ∀ L L', Canon.ProperLink.IsCkEquivalent o.toOther k L L' →
      ((∀ i b, L.arc i (fromEnd b 0) = P (i, b)) ↔
        ∀ i b, L'.arc i (fromEnd b 0) = P (i, b)) ∧
      ∀ hL hL', (γ.ofProperLink L hL).CEquivalent o k (γ.ofProperLink L' hL') := by
    intro L L' h
    induction h with
    | refl => exact ⟨Iff.rfl, fun _ _ => .refl _⟩
    | symm _ _ _ ih => exact ⟨ih.1.symm, fun hL hL' => .symm _ _ (ih.2 hL' hL)⟩
    | trans _ _ _ _ _ ih ih' =>
      exact ⟨ih.1.trans ih'.1, fun hL hL' =>
        .trans _ _ _ (ih.2 hL (ih.1.1 hL)) (ih'.2 (ih.1.1 hL) hL')⟩
    | rel A B h =>
      rcases h with ⟨g, g', hg, hg', w, hw, hr⟩ | h
      swap
      · refine ⟨forall₂_congr fun i b => by rw [arc_end_eq_of_isIsotopic h i b], fun hL hL' => ?_⟩
        exact .rel _ _ (.inr (equivalent_ofProperLink γ h hL hL'))
      have hends : ∀ i b, g.arc i (fromEnd b 0) = g'.arc i (fromEnd b 0) := fun i b => by
        rcases hr with ⟨_, -, -, -, hag⟩ | ⟨_, -, -, -, hag⟩ <;>
          rcases fromEnd_zero_mem b with e | e
        · rw [e]; exact (hag.2 i).2.1
        · rw [mem_singleton_iff.1 e]; exact (hag.2 i).2.2.1
        · rw [e]; exact (hag.2 i).2.1.symm
        · rw [mem_singleton_iff.1 e]; exact (hag.2 i).2.2.1.symm
      have hAg := arc_end_eq_of_isIsotopic hg
      have hgB := arc_end_eq_of_isIsotopic hg'
      refine ⟨forall₂_congr fun i b => by rw [hAg i b, hends i b, hgB i b], fun hL hL' => ?_⟩
      have h₁ : ∀ i b, g.arc i (fromEnd b 0) = P (i, b) := fun i b => (hAg i b).symm.trans (hL i b)
      have h₂ : ∀ i b, g'.arc i (fromEnd b 0) = P (i, b) := fun i b => (hgB i b).trans (hL' i b)
      obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' hk
      refine .trans _ _ _ (.rel _ _ (.inr (equivalent_ofProperLink γ hg hL h₁)))
        (.trans _ _ _ ?_ (.rel _ _ (.inr (equivalent_ofProperLink γ hg' h₂ hL'))))
      rcases hr with hr | hr
      · exact cEquivalent_of_replacesBraid m hm haxis S γ hw hr h₁ h₂
      · exact .symm _ _ (cEquivalent_of_replacesBraid m hm haxis S γ hw hr h₂ h₁)
  have hends : ∀ (δ : Link J M P c) i b, δ.toProperLink.arc i (fromEnd b 0) = P (i, b) := by
    intro δ i b
    cases b <;> simp [fromEnd, projIcc_left, projIcc_right, δ.arc_zero, δ.arc_one]
  have hback : ∀ δ : Link J M P c,
      δ.Equivalent (γ.ofProperLink δ.toProperLink (hends δ)) := fun δ =>
    .of_isIsotopic (.symm _ _ (isIsotopic_toProperLink_ofProperLink γ _ _))
  exact .trans _ _ _ (.rel _ _ (.inr (hback γ)))
    (.trans _ _ _ ((key _ _ h).2 (hends γ) (hends γ'))
      (.symm _ _ (.rel _ _ (.inr (hback γ')))))

/-- **`P'_k`-equivalent links of the second construction are `C_k`-equivalent**, given maps of the
models of the claspers of the two constructions. -/
theorem cEquivalent_of_isPkPrimeEquivalent (m : StarModel)
    {μ : Canon.Clasper.Constituent → SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ)}
    (hm : m.IsCarrying μ)
    (haxis : ∀ p ∈ m.body .diskLeaf,
      (m.bodyMap .diskLeaf p 0 = 0 ∧ m.bodyMap .diskLeaf p 1 = 0) ↔ p.2 = 0)
    (S : ForthModel) {k : ℕ} (hk : 1 ≤ k) {γ γ' : Link J M P c}
    (h : γ.toProperLink.IsPkPrimeEquivalent o.toOther k γ'.toProperLink) :
    γ.CEquivalent o k γ' :=
  cEquivalent_of_isCkEquivalent m hm haxis S hk h.isCkEquivalent

end Clasper.Link
