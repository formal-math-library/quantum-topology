/-
The number of curves of a pants decomposition.
-/
import Canon.Bridge.Proofs.BHMV.ConformalBlocks.PantsFamily
import Canon.Bridge.Proofs.Surface.EulerChar
import Canon.Lemmas.Checks.SurfaceCurves.PieceRegion
import Canon.Lemmas.Checks.SurfaceCurves.Proofs.ParallelCurves
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Surface.CurveSystem

/-!
# The number of curves of a pants decomposition

Korinman's survey (p. 40) remarks that a closed surface of genus `g` has `3 g - 3` curves in a pants
decomposition if `g ≥ 2`, and one if `g = 1`.  The definition `Surface.IsPantsDecomposition` is a
maximal family of disjoint essential curves without isotopic members and does not mention this.
Here the number is proved, and shown to characterise the maximal families.

## Main statements

* `Checks.le_three_of_isPantsDecomposition`: the pieces have genus zero and at most three ends.
* `Checks.finite_and_ncard_eq_of_isPantsDecomposition`: the number of curves.
* `Checks.isPantsDecomposition_iff_ncard_eq`: a family of essential, disjoint and pairwise
  non-isotopic curves is a pants decomposition exactly when it has this number of members.
-/

open Set Function Topology Surface FurtherTheory.CutPieces
open scoped Manifold ContDiff

noncomputable section

namespace Checks

/-- Homeomorphisms take pants decompositions to pants decompositions. -/
private theorem isPantsDecomposition_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {P : Set (Set X)} (hP : IsPantsDecomposition P) :
    IsPantsDecomposition ((fun c => e '' c) '' P) := by
  obtain ⟨⟨g, hg⟩, ⟨hmem, hpair⟩, hmax⟩ := hP
  refine ⟨⟨g, hg.of_homeomorph e⟩, ⟨?_, ?_⟩, fun Q hQ hPQ d hd => ?_⟩
  · rintro _ ⟨c, hc, rfl⟩
    exact ⟨(isSimpleClosedCurve_image_homeomorph e c).2 (hmem c hc).1, fun h =>
      (hmem c hc).2 ((isContractibleCurve_image_homeomorph e c).1 h)⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    have h1 := hpair ha hb fun h => hab (congrArg (fun c => e '' c) h)
    refine ⟨(disjoint_image_iff e.injective).2 h1.1, fun h => h1.2 ?_⟩
    simpa [image_image] using h.image e.symm
  · have h1 := hmax (y := {c | e '' c ∈ Q}) ⟨fun c hc => ?_, fun a ha b hb hab => ?_⟩
      fun c hc => hPQ ⟨c, hc, rfl⟩
    · refine ⟨e.symm '' d, h1 ?_, by simp [image_image]⟩
      show e '' (e.symm '' d) ∈ Q
      simpa [image_image] using hd
    · exact ⟨(isSimpleClosedCurve_image_homeomorph e c).1 (hQ.1 _ hc).1, fun h =>
        (hQ.1 _ hc).2 ((isContractibleCurve_image_homeomorph e c).2 h)⟩
    · have h2 := hQ.2 ha hb fun h => hab (e.injective.image_injective h)
      exact ⟨(disjoint_image_iff e.injective).1 h2.1, fun h => h2.2 (h.image e)⟩

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [CompactSpace F] [T2Space F] [IsManifold (𝓡 2) ∞ F]

/-- Essential simple closed curves of a closed surface of genus `g` that are disjoint and not
isotopic to each other are at most `3 g - 3` in number, or one on the torus. -/
theorem card_le_of_pairwise (o : Manifold.Orientation (𝓡 2) F) {g : ℕ} (hg : IsOfType F g 0 0)
    {n : ℕ} {c : Fin n → Set F} (hc : ∀ i, IsSimpleClosedCurve (c i) ∧ ¬ IsContractibleCurve (c i))
    (hp : Pairwise fun i j => Disjoint (c i) (c j) ∧ ¬ Knot.AmbientIsotopic (c i) (c j)) :
    n ≤ max 1 (3 * g - 3) := by
  have := hg.connectedSpace
  obtain ⟨h, L, hL⟩ := exists_homeomorph_link o (fun i => (hc i).1) fun i j hij => (hp hij).1
  have hr : ∀ i, (Export.componentCurve L i).range = h '' c i := fun i =>
    (Export.range_componentCurve L i).trans (hL i)
  have := (Canon.SimpleDiagram.finite_of_pairwise o.toOther (by simpa using hg.hasEulerChar)
    (Export.componentCurve L) (fun i hi => ?_) (fun i j hij => ?_) fun i j hij hA => ?_).2
  · simpa using this
  · have h1 : BoundsDisk (h '' c i) := hr i ▸ hi
    exact (hc i).2 ((boundsDisk_image_homeomorph h _).1 h1).isContractibleCurve
  · show Disjoint (Export.componentCurve L i).range (Export.componentCurve L j).range
    rw [hr, hr]
    exact (disjoint_image_iff h.injective).2 (hp hij).1
  · have h1 : CoboundAnnulus (h '' c i) (h '' c j) := hr i ▸ hr j ▸ hA
    exact (hp hij).2 ((ambientIsotopic_iff_coboundAnnulus o (hc i).1 (hc j).1 (hp hij).1
      (hc i).2).2 ((coboundAnnulus_image_homeomorph h _ _).1 h1))

/-- **The pieces of a pants decomposition.**  A piece of a closed surface cut along a pants
decomposition has genus zero and at most three ends. -/
theorem le_three_of_isPantsDecomposition (o : Manifold.Orientation (𝓡 2) F) {P : Set (Set F)}
    (hP : IsPantsDecomposition P) {K : Set F} {h n : ℕ}
    (hK : ∀ x ∈ K, connectedComponentIn (⋃₀ P)ᶜ x = K) (hKo : IsOpen K) (hKt : IsOfType ↥K h 0 n) :
    h = 0 ∧ n ≤ 3 := by
  obtain ⟨⟨g, hg⟩, hmax⟩ := hP
  obtain ⟨hmem, hpair⟩ := hmax.prop
  by_contra hn
  obtain ⟨C, hCK, hCs, hCn, hCa⟩ := exists_curve_of_piece hg.isPlanarAt hmem
    (hpair.mono' fun a b hab => hab.1) hK hKo hKt (by omega)
  obtain ⟨x, hCx⟩ : C.Nonempty := by
    obtain ⟨γ, -, rfl⟩ := hCs
    exact range_nonempty γ
  have hKP : K ⊆ (⋃₀ P)ᶜ := hK x (hCK hCx) ▸ connectedComponentIn_subset _ _
  have hCP : ∀ c ∈ P, Disjoint C c := fun c hc =>
    disjoint_left.2 fun y hy hyc => hKP (hCK hy) ⟨c, hc, hyc⟩
  have hCi : ∀ c ∈ P, ¬ Knot.AmbientIsotopic C c := fun c hc h => by
    obtain ⟨c', hc', hne, hA⟩ := hCa c hc ((ambientIsotopic_iff_coboundAnnulus o hCs (hmem c hc).1
      (hCP c hc) hCn).1 h)
    exact (hpair hc' hc hne).2 ((ambientIsotopic_iff_coboundAnnulus o (hmem c' hc').1 (hmem c hc).1
      (hpair hc' hc hne).1 (hmem c' hc').2).2 hA)
  have h1 : C ∈ P := hmax.le_of_ge (y := insert C P) ⟨forall_mem_insert.2 ⟨⟨hCs, hCn⟩, hmem⟩,
    pairwise_insert.2 ⟨hpair, fun c hc _ => ⟨⟨hCP c hc, hCi c hc⟩,
      ⟨(hCP c hc).symm, fun h => hCi c hc h.symm⟩⟩⟩⟩ (subset_insert C P) (mem_insert C P)
  exact disjoint_left.1 (hCP C h1) hCx hCx

/-- **The number of curves of a pants decomposition.**  A pants decomposition of a closed surface
of genus `g` has `3 g - 3` curves if `g` is at least two, one if `g` is one and none on the
sphere. -/
theorem finite_and_ncard_eq_of_isPantsDecomposition {X : Type*} [TopologicalSpace X]
    {P : Set (Set X)} (hP : IsPantsDecomposition P) {g : ℕ} (hg : IsOfType X g 0 0) :
    P.Finite ∧ P.ncard = if g ≤ 1 then g else 3 * g - 3 := by
  have hs : IsOfType (standard g) g 0 0 := isOfType_of_homeomorph_standard (.refl _)
  have : CompactSpace (standard g) := isCompact_iff_compactSpace.1 (isCompact_standard g)
  let o := standardOrientation g
  obtain ⟨e⟩ := nonempty_homeomorph_of_isOfType hg hs
  set Q := (fun c => e '' c) '' P with hQ
  have hQP : IsPantsDecomposition Q := isPantsDecomposition_image e hP
  have hi : Injective fun c : Set X => e '' c := e.injective.image_injective
  rw [← finite_image_iff hi.injOn, ← ncard_image_of_injective P hi, ← hQ, ← Nat.card_coe_set_eq]
  obtain ⟨hmem, hpair⟩ := hQP.2.prop
  have key : ∀ n (c : Fin n ↪ Q), n ≤ max 1 (3 * g - 3) := fun n c =>
    card_le_of_pairwise o hs (fun i => hmem _ (c i).2) fun i j hij =>
      hpair (c i).2 (c j).2 fun h => hij (c.injective (Subtype.ext h))
  have hfin : Finite Q := Finite.of_not_infinite fun h =>
    (key (max 1 (3 * g - 3) + 1) (Fin.valEmbedding.trans (Infinite.natEmbedding Q))).not_gt
      (Nat.lt_succ_self _)
  refine ⟨toFinite Q, ?_⟩
  have hle := key _ (Finite.equivFin Q).symm.toEmbedding
  obtain rfl | hg0 := Nat.eq_zero_or_pos g
  · -- the sphere is simply connected
    have : SimplyConnectedSpace (standard 0) := by
      rw [standard_zero_eq_sphere]
      exact EuclideanSpace.simplyConnectedSpace_sphere le_rfl
    have : IsEmpty Q := ⟨fun c =>
      (hmem c c.2).2 (CurveSystem.isContractibleCurve_of_simplyConnectedSpace (hmem c c.2).1)⟩
    simp
  -- the pieces
  obtain ⟨b, hb, hbd, hbc⟩ := exists_annuli hs (c := fun i : Q => (i : Set (standard g)))
    (fun i => (hmem i i.2).1) fun i j hij => (hpair i.2 j.2 fun h => hij (Subtype.ext h)).1
  obtain ⟨J, hJ, K, h, n, hKo, hKd, hKu, hKt, hn, hh⟩ := exists_pieces hs hb hbd
  simp only [hbc, ← sUnion_eq_iUnion] at hKu
  have hle3 : ∀ j, h j = 0 ∧ n j ≤ 3 := fun j => by
    have := (hKt j).connectedSpace
    exact le_three_of_isPantsDecomposition o hQP (fun x hx => hKu ▸
      connectedComponentIn_iUnion hKo hKd (isPreconnected_iff_preconnectedSpace.2 inferInstance) hx)
      (hKo j) (hKt j)
  have hJc : (Fintype.card J : ℤ) = 1 - g + Nat.card Q := by simpa [hle3] using hh
  have h3 : 2 * Nat.card Q ≤ Fintype.card J * 3 := by
    rw [← hn]
    exact Finset.sum_le_card_nsmul _ _ _ fun j _ => (hle3 j).2
  have h1 : 0 < Nat.card Q := by
    have := hs.connectedSpace
    by_contra h0
    have : IsEmpty Q := (Finite.card_eq_zero_iff (α := Q)).1 (by omega)
    obtain ⟨x⟩ : Nonempty (standard g) := inferInstance
    obtain ⟨j, -⟩ : ∃ j, x ∈ K j :=
      mem_iUnion.1 (hKu.ge fun ⟨c, hc, _⟩ => isEmptyElim (⟨c, hc⟩ : Q))
    have := Fintype.card_pos_iff.2 ⟨j⟩
    omega
  split_ifs <;> omega

/-- **Pants decompositions by their number.**  On a closed surface of genus `g` the pants
decompositions are the families of disjoint essential simple closed curves, no two of them isotopic,
with `3 g - 3` members, or one on the torus and none on the sphere. -/
theorem isPantsDecomposition_iff_ncard_eq {X : Type*} [TopologicalSpace X] {g : ℕ}
    (hg : IsOfType X g 0 0) (P : Set (Set X)) :
    IsPantsDecomposition P ↔ (∀ c ∈ P, IsSimpleClosedCurve c ∧ ¬ IsContractibleCurve c) ∧
      (P.Pairwise fun a b => Disjoint a b ∧ ¬ Knot.AmbientIsotopic a b) ∧
      P.Finite ∧ P.ncard = if g ≤ 1 then g else 3 * g - 3 := by
  refine ⟨fun h => ⟨h.2.prop.1, h.2.prop.2, finite_and_ncard_eq_of_isPantsDecomposition h hg⟩,
    fun ⟨h1, h2, h3, h4⟩ => ?_⟩
  obtain ⟨Q, hPQ, hQ⟩ := CurveSystem.exists_maximal_pairwise_superset _ _ h1 h2
  have hQ' : IsPantsDecomposition Q := ⟨⟨g, hg⟩, hQ⟩
  obtain ⟨h5, h6⟩ := finite_and_ncard_eq_of_isPantsDecomposition hQ' hg
  exact (eq_of_subset_of_ncard_le hPQ (h6.trans h4.symm).le h5) ▸ hQ'

end Checks
