/-
A matched piece over a subdivided target.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.PulledBackList

/-!
# Matched pieces over subdivided targets

A matched piece over a target is one over every subdivision of the target: the subdivision pulls
back to the frontier, the piece is coned relative to it, and the walks are composed with those of
the two subdivisions, moved along tracks so that the map is simplicial on the frontier.

## Main results

* `LowDimensionalTopology.Tower.exists_matched_subdivided`: **matched pieces subdivide**.
-/

open Set Function NormalSurfaces Manifold3
open Diagram (iteratedExp)
open NormalSurfaces.Conjugacy (faceSet mem_faceSet convex_faceSet)

noncomputable section

namespace LowDimensionalTopology.Tower

variable {s : ℕ} {dY dZ : ℕ × List (List ℕ)}
  {R : (Fin (dZ.1 + 1) → ℝ) →ₗ[ℝ] Fin (dY.1 + 1) → ℝ}

namespace IsSubdividedTarget

variable (hR : IsSubdividedTarget s dY dZ R)
include hR

/-- The inverse of a subdivision has a piece for every tetrahedron. -/
theorem hasPiecesOn_inverse :
    HasPiecesOn s (invFunOn R (tetrahedraSpace dZ)) (tetrahedraSpace dY) := by
  classical
  have hB : ∀ t : Fin (tetraList dZ).length, ∃ B : (Fin (dY.1 + 1) → ℝ) →ᵃ[ℝ] (Fin (dZ.1 + 1) → ℝ),
      ∀ u ∈ faceSet dZ.1 (tetraList dZ)[(t : ℕ)], B (R u) = u := fun t => by
    obtain ⟨l, hl, he⟩ := mem_tetraList.1 (List.getElem_mem t.isLt)
    rw [show (tetraList dZ)[(t : ℕ)] = sortLabels dZ.1 l from he.symm, faceSet_sortLabels]
    exact exists_affine_leftInverse (convex_faceSet dZ.1 l) R.toAffineMap
      (hR.injOn.mono (faceSet_member_subset hl))
  choose B hB using hB
  refine HasPiecesOn.mono ⟨B, fun x hx => ?_⟩ hR.card_tetraList_le
  obtain ⟨u, hu, rfl⟩ := hR.image_eq.superset hx
  obtain ⟨l, hl, hul⟩ := mem_space_iff_faceSet.1 hu
  obtain ⟨t, ht, hte⟩ := List.getElem_of_mem (mem_tetraList.2 ⟨l, hl, rfl⟩)
  refine ⟨⟨t, ht⟩, ?_⟩
  rw [hR.injOn.leftInvOn_invFunOn hu, hB ⟨t, ht⟩ u]
  show u ∈ faceSet dZ.1 (tetraList dZ)[t]
  rw [hte, faceSet_sortLabels]
  exact hul

/-- A subdivision is an embedding of the space. -/
theorem isEmbedding : Topology.IsEmbedding ((tetrahedraSpace dZ).domRestrict R) := by
  have : CompactSpace (tetrahedraSpace dZ) := compactSpace_tetrahedraSpace
  exact ((R.continuous_of_finiteDimensional.comp continuous_subtype_val).isClosedEmbedding
    (fun a b e => Subtype.ext (hR.injOn a.2 b.2 e))).isEmbedding

/-- The inverse of a subdivision is continuous. -/
theorem continuousOn_inverse :
    ContinuousOn (invFunOn R (tetrahedraSpace dZ)) (tetrahedraSpace dY) := by
  obtain ⟨φ, hφ⟩ := exists_homeomorph_image hR.isEmbedding
  rw [← hR.image_eq, continuousOn_iff_continuous_domRestrict]
  have he : (R '' tetrahedraSpace dZ).domRestrict (invFunOn R (tetrahedraSpace dZ)) =
      Subtype.val ∘ φ.symm := funext fun x => by
    obtain ⟨u, rfl⟩ := φ.surjective x
    rw [Function.comp_apply, φ.symm_apply_apply, Set.domRestrict_apply, hφ]
    exact hR.injOn.leftInvOn_invFunOn u.2
  rw [he]
  exact continuous_subtype_val.comp φ.symm.continuous

/-- The inverse of a subdivision carries the boundary to the boundary. -/
theorem bijOn_inverse : BijOn (invFunOn R (tetrahedraSpace dZ)) (edgeSet (tetrahedraSpace dY))
    (edgeSet (tetrahedraSpace dZ)) := by
  have he : edgeSet (tetrahedraSpace dY) = R '' edgeSet (tetrahedraSpace dZ) := by
    rw [← hR.image_eq, edgeSet_image hR.isEmbedding]
  have hinj := hR.injOn.mono (edgeSet_subset (tetrahedraSpace dZ))
  rw [he]
  refine ⟨?_, ?_, fun u hu => ⟨R u, mem_image_of_mem R hu,
    hR.injOn.leftInvOn_invFunOn (edgeSet_subset _ hu)⟩⟩
  · rintro _ ⟨u, hu, rfl⟩
    rwa [hR.injOn.leftInvOn_invFunOn (edgeSet_subset _ hu)]
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ e
    rw [hR.injOn.leftInvOn_invFunOn (edgeSet_subset _ hu),
      hR.injOn.leftInvOn_invFunOn (edgeSet_subset _ hv)] at e
    rw [e]

/-- A smaller support gives a smaller support of the image. -/
theorem apply_eq_zero_of_support {u v : Fin (dZ.1 + 1) → ℝ} (hu : u ∈ tetrahedraSpace dZ)
    (huv : ∀ i, u i = 0 → v i = 0) {j : Fin (dY.1 + 1)} (hj : R u j = 0) : R v j = 0 := by
  obtain ⟨l, hl, hul⟩ := mem_space_iff_faceSet.1 hu
  rw [linearMap_eq_sum R v, Finset.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : u i = 0
  · simp [huv i hi]
  have h := hR.mul_single_le hu i j
  rw [hj] at h
  simp [(nonpos_of_mul_nonpos_right h ((hul.1.1 i).lt_of_ne' hi)).antisymm
    ((hR.single_mem_stdSimplex
      (List.mem_flatten.2 ⟨l, hl, mem_of_mem_faceSet hul hi⟩)).1 j)]

end IsSubdividedTarget

/-- The map of a matched piece on the vertices of a frontier simplex of a subdivision. -/
theorem exists_frontierValue {d d' : ℕ × List (List ℕ)} {X : Set (EuclideanSpace ℝ (Fin 3))}
    {g : EuclideanSpace ℝ (Fin 3) → Fin (dY.1 + 1) → ℝ}
    {P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)}
    {f : Fin (d.1 + 1) → Fin (dY.1 + 1)}
    {π : Fin (d.1 + 1) → Fin (d.1 + 1) → List (Fin (dY.1 + 1))}
    {R₁ : (Fin (d'.1 + 1) → ℝ) →ₗ[ℝ] Fin (d.1 + 1) → ℝ} {s' : ℕ}
    (hp : IsMatchedPiece s dY X g d P f π) (hR : IsSubdividedTarget s dY dZ R)
    (hR₁ : IsSubdividedTarget s' d d' R₁)
    (hfront : ∀ u ∈ tetrahedraSpace d', P (R₁ u) ∈ frontier X → ∃ L ∈ dZ.2, ∀ i, u i ≠ 0 →
      ∃ z : Fin (dZ.1 + 1), (z : ℕ) ∈ L ∧ g (P (R₁ (Pi.single i 1))) = R (Pi.single z 1))
    {z : Fin (d'.1 + 1) → Fin (dZ.1 + 1)}
    (hz : ∀ i, (∃ w : Fin (dZ.1 + 1), (w : ℕ) ∈ dZ.2.flatten ∧
        g (P (R₁ (Pi.single i 1))) = R (Pi.single w 1)) →
      (z i : ℕ) ∈ dZ.2.flatten ∧ g (P (R₁ (Pi.single i 1))) = R (Pi.single (z i) 1))
    {u : Fin (d'.1 + 1) → ℝ} (hu : u ∈ tetrahedraSpace d') (hfr : P (R₁ u) ∈ frontier X) :
    (∀ i, u i ≠ 0 → P (R₁ (Pi.single i 1)) ∈ frontier X ∧
      (z i : ℕ) ∈ dZ.2.flatten ∧ g (P (R₁ (Pi.single i 1))) = R (Pi.single (z i) 1)) ∧
    ∃ L ∈ dZ.2, (∀ i, u i ≠ 0 → (z i : ℕ) ∈ L) ∧
      (∑ i, u i • Pi.single (z i) 1) ∈ faceSet dZ.1 L ∧
      g (P (R₁ u)) = R (∑ i, u i • Pi.single (z i) 1) := by
  classical
  obtain ⟨l, hl, hul⟩ := mem_space_iff_faceSet.1 hu
  obtain ⟨L, hL, hLu⟩ := hfront u hu hfr
  have hR₁space : ∀ v ∈ tetrahedraSpace d', R₁ v ∈ tetrahedraSpace d := fun v hv =>
    hR₁.image_eq.subset (mem_image_of_mem R₁ hv)
  have hesp : ∀ i, u i ≠ 0 → (Pi.single i 1 : Fin (d'.1 + 1) → ℝ) ∈ tetrahedraSpace d' :=
    fun i hi => faceSet_member_subset hl (single_mem_faceSet (mem_of_mem_faceSet hul hi))
  have hefr : ∀ i, u i ≠ 0 → P (R₁ (Pi.single i 1)) ∈ frontier X := fun i hi =>
    hp.frontier_faces _ (hR₁space u hu) _ (hR₁space _ (hesp i hi))
      (fun k hk => hR₁.apply_eq_zero_of_support hu
        (fun j hj => Pi.single_eq_of_ne (M := fun _ => ℝ)
          (fun e : j = i => hi (by rw [← e]; exact hj)) _) hk) hfr
  have hzL : ∀ i, u i ≠ 0 → (z i : ℕ) ∈ L ∧ (z i : ℕ) ∈ dZ.2.flatten ∧
      g (P (R₁ (Pi.single i 1))) = R (Pi.single (z i) 1) := by
    intro i hi
    obtain ⟨w, hwL, hw⟩ := hLu i hi
    obtain ⟨hzf, hzg⟩ := hz i ⟨w, List.mem_flatten.2 ⟨L, hL, hwL⟩, hw⟩
    obtain ⟨L', hL', hzL'⟩ := List.mem_flatten.1 hzf
    have he := hR.injOn (faceSet_member_subset hL (single_mem_faceSet hwL))
      (faceSet_member_subset hL' (single_mem_faceSet hzL')) (hw.symm.trans hzg)
    have : w = z i := by
      by_contra hne
      simpa [hne] using congrFun he w
    exact ⟨this ▸ hwL, hzf, hzg⟩
  refine ⟨fun i hi => ⟨hefr i hi, (hzL i hi).2⟩, L, hL, fun i hi => (hzL i hi).1, ?_, ?_⟩
  · rw [← Finset.sum_filter_of_ne (p := fun i => u i ≠ 0)
      (fun i _ h h0 => h (by rw [h0, zero_smul]))]
    exact (convex_faceSet dZ.1 L).sum_mem (fun i _ => hul.1.1 i)
      (by rw [Finset.sum_filter_ne_zero]; exact hul.1.2)
      fun i hi => single_mem_faceSet (hzL i (Finset.mem_filter.1 hi).2).1
  · obtain ⟨G₀, hG₀, -⟩ := hp.exists_frontierLinear
    rw [hG₀ _ (hR₁space u hu) hfr, linearMap_eq_sum R₁ u, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : u i = 0
    · simp [hi]
    · rw [map_smul, map_smul, ← hG₀ _ (hR₁space _ (hesp i hi)) (hefr i hi), (hzL i hi).2.2]

/-- The bound on the walks of a matched piece over a subdivision. -/
theorem matchedSubdivided_bound_le {s K : ℕ} (hK : K ≤ iteratedExp 3 (s + 10)) :
    2 * s * K + 20 * (K + s) + 40 ≤ iteratedExp 20 (s + 10) ∧
      s * s ≤ iteratedExp 20 (s + 10) ∧ iteratedExp 3 (s + 10) ≤ iteratedExp 20 (s + 10) := by
  set N := iteratedExp 3 (s + 10) with hN
  have hs : s + 10 ≤ N := LowDimensionalTopology.self_le_iteratedExp 3 (s + 10)
  have h4 : N ^ 4 ≤ iteratedExp 20 (s + 10) :=
    (LowDimensionalTopology.iteratedExp_pow_le (k := 3) (by omega) le_rfl
      ((show 4 ≤ s + 10 by omega).trans hs)).trans
      (LowDimensionalTopology.iteratedExp_le_iteratedExp (by norm_num) le_rfl)
  have h2 : N ^ 2 * 100 ≤ N ^ 4 := by
    have : 100 ≤ N ^ 2 := by nlinarith
    nlinarith
  refine ⟨le_trans ?_ h4, le_trans ?_ h4,
    LowDimensionalTopology.iteratedExp_le_iteratedExp (by norm_num) le_rfl⟩
  · nlinarith [Nat.mul_le_mul (show s ≤ N by omega) hK]
  · nlinarith [Nat.mul_le_mul (show s ≤ N by omega) (show s ≤ N by omega)]

/-- **Matched pieces subdivide.**  A matched piece over a target is a matched piece over every
subdivision of the target, in boundedly more tetrahedra. -/
theorem exists_matched_subdivided {d : ℕ × List (List ℕ)}
    {X : Set (EuclideanSpace ℝ (Fin 3))} {g : EuclideanSpace ℝ (Fin 3) → Fin (dY.1 + 1) → ℝ}
    {P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)}
    {f : Fin (d.1 + 1) → Fin (dY.1 + 1)}
    {π : Fin (d.1 + 1) → Fin (d.1 + 1) → List (Fin (dY.1 + 1))}
    (hlab : dY.1 ≤ s) (hR : IsSubdividedTarget s dY dZ R) (hp : IsMatchedPiece s dY X g d P f π) :
    ∃ g' : EuclideanSpace ℝ (Fin 3) → Fin (dZ.1 + 1) → ℝ, EqOn g (R ∘ g') (frontier X) ∧
      ∃ d' P' f' π', IsMatchedPiece (iteratedExp 20 (s + 10)) dZ X g' d' P' f' π' := by
  classical
  obtain ⟨d', R₁, hR₁, hfront⟩ := exists_pulledBackList hp hR
  obtain ⟨θ, ρ, τ, K, hK, hθw, hθe, hτ, hedge⟩ := exists_subdivisionWalks hlab hR
  obtain ⟨c, hc⟩ := hR₁.exists_supportLabel
  obtain ⟨hcw, hce⟩ := hR₁.collapse hc
  obtain ⟨hbound, hpieces, hsize⟩ := matchedSubdivided_bound_le hK
  have hss : s ≤ iteratedExp 20 (s + 10) :=
    (Nat.le_add_right s 10).trans (LowDimensionalTopology.self_le_iteratedExp _ _)
  -- the composed map
  have hw₁ := hcw.comp hp.isWalkMap
  have he₁ := hce.comp isFaceRel_listFace isFaceRel_listFace isFaceRel_listFace hcw
    hp.isPathEquivalence hp.isWalkMap
  have hw₂ := hw₁.comp hθw
  have he₂ := he₁.comp isFaceRel_listFace isFaceRel_listFace isFaceRel_listFace hw₁ hθe hθw
  set π₂ := fun a b => walkImage θ ρ (walkImage f π (if a = b then [c a] else [c a, c b]))
  -- the vertices over the subdivision
  let Front : Fin (d'.1 + 1) → Prop := fun i => (i : ℕ) ∈ d'.2.flatten ∧
    P (R₁ (Pi.single i 1)) ∈ frontier X
  let z : Fin (d'.1 + 1) → Fin (dZ.1 + 1) := fun i => Classical.epsilon fun w =>
    (w : ℕ) ∈ dZ.2.flatten ∧ g (P (R₁ (Pi.single i 1))) = R (Pi.single w 1)
  have hz : ∀ i, (∃ w : Fin (dZ.1 + 1), (w : ℕ) ∈ dZ.2.flatten ∧
      g (P (R₁ (Pi.single i 1))) = R (Pi.single w 1)) →
      (z i : ℕ) ∈ dZ.2.flatten ∧ g (P (R₁ (Pi.single i 1))) = R (Pi.single (z i) 1) :=
    fun i h => Classical.epsilon_spec h
  let f' : Fin (d'.1 + 1) → Fin (dZ.1 + 1) := fun i =>
    if Front i then z i else θ (f (c i))
  have hval := fun {u : Fin (d'.1 + 1) → ℝ} hu hfr =>
    exists_frontierValue hp hR hR₁ hfront hz (u := u) hu hfr
  have hFront : ∀ {u}, u ∈ tetrahedraSpace d' → P (R₁ u) ∈ frontier X → ∀ i, u i ≠ 0 →
      Front i ∧ f' i = z i := by
    intro u hu hfr i hi
    obtain ⟨l, hl, hul⟩ := mem_space_iff_faceSet.1 hu
    have h : Front i :=
      ⟨List.mem_flatten.2 ⟨l, hl, mem_of_mem_faceSet hul hi⟩, ((hval hu hfr).1 i hi).1⟩
    exact ⟨h, if_pos h⟩
  -- labels of the target near a frontier vertex
  have hR₁space : ∀ v ∈ tetrahedraSpace d', R₁ v ∈ tetrahedraSpace d := fun v hv =>
    hR₁.image_eq.subset (mem_image_of_mem R₁ hv)
  have hlabel : ∀ {u}, u ∈ tetrahedraSpace d' → P (R₁ u) ∈ frontier X → ∀ i, u i ≠ 0 →
      g (P (R₁ u)) (f (c i)) ≠ 0 ∧ R₁ u (c i) ≠ 0 := by
    intro u hu hfr i hi
    obtain ⟨l, hl, hul⟩ := mem_space_iff_faceSet.1 hu
    have hif := List.mem_flatten.2 ⟨l, hl, mem_of_mem_faceSet hul hi⟩
    have hne : R₁ u (c i) ≠ 0 :=
      ((mul_pos ((hul.1.1 i).lt_of_ne' hi) (((hR₁.single_mem_stdSimplex hif).1 _).lt_of_ne'
        (hc i hif))).trans_le (hR₁.mul_single_le hu i _)).ne'
    exact ⟨hp.approximates _ (hR₁space u hu) hfr _ hne, hne⟩
  let σ : Fin (d'.1 + 1) → List (Fin (dZ.1 + 1)) := fun i =>
    if Front i then τ (z i) (f (c i)) else [θ (f (c i))]
  have hσ : ∀ i, IsTrack (listFace dZ) (K + 1) (σ i) (f' i) (θ (f (c i))) := by
    intro i
    by_cases h : Front i
    · simp only [σ, f', if_pos h]
      obtain ⟨l, hl, hil⟩ := List.mem_flatten.1 h.1
      have hu := faceSet_member_subset hl (single_mem_faceSet hil)
      obtain ⟨-, hzf, hzg⟩ := (hval hu h.2).1 i (by simp)
      refine (hτ _ _ hzf ?_).mono (Nat.le_succ K)
      rw [← hzg]
      exact (hlabel hu h.2 i (by simp)).1
    · simp only [σ, f', if_neg h]
      exact (IsTrack.refl _).mono (by omega)
  have hmaps : ∀ a, listFace d' a a a → listFace dZ (f' a) (f' a) (f' a) := by
    intro a ha
    by_cases h : Front a
    · simp only [f', if_pos h]
      obtain ⟨l, hl, hil⟩ := List.mem_flatten.1 h.1
      exact listFace_self_iff.2
        ((hval (faceSet_member_subset hl (single_mem_faceSet hil)) h.2).1 a (by simp)).2.1
    · simp only [f', if_neg h]
      exact he₂.maps_vertex a ha
  let Pair : Fin (d'.1 + 1) → Fin (d'.1 + 1) → Prop := fun a b =>
    ∃ u ∈ tetrahedraSpace d', P (R₁ u) ∈ frontier X ∧ u a ≠ 0 ∧ u b ≠ 0
  let π' : Fin (d'.1 + 1) → Fin (d'.1 + 1) → List (Fin (dZ.1 + 1)) := fun a b =>
    if a = b then [f' a] else if Pair a b then [f' a, f' b] else σ a ++ π₂ a b ++ (σ b).reverse
  -- on the frontier the composed walks are those of the labels
  have hfrontier : ∀ a b, a ≠ b → Pair a b → listFace dZ (f' a) (f' a) (f' b) ∧
      MovesWithin (listFace dZ) K [f' a, f' b] (σ a ++ π₂ a b ++ (σ b).reverse) := by
    rintro a b hab ⟨u, hu, hfr, ha, hb⟩
    obtain ⟨hFa, hfa⟩ := hFront hu hfr a ha
    obtain ⟨hFb, hfb⟩ := hFront hu hfr b hb
    obtain ⟨hvert, L, hL, hzL, hζ, hgζ⟩ := hval hu hfr
    refine ⟨by rw [hfa, hfb]; exact ⟨L, hL, hzL a ha, hzL a ha, hzL b hb⟩, ?_⟩
    simp only [σ, if_pos hFa, if_pos hFb, hfa, hfb]
    obtain ⟨hya, hca⟩ := hlabel hu hfr a ha
    obtain ⟨hyb, hcb⟩ := hlabel hu hfr b hb
    have hπ₂ : π₂ a b = ρ (f (c a)) (f (c b)) := by
      obtain ⟨t, ht⟩ := exists_eq_cons (hθw.ends (f (c a)) (f (c b))).1
      simp only [π₂, if_neg hab]
      by_cases hcc : c a = c b
      · simp [hcc, walkImage, hp.isWalkMap.self, hθw.self]
      · have hπ := hp.walk_frontier _ (hR₁space u hu) hfr _ _ hca hcb hcc
        simp [walkImage, hπ]
    obtain ⟨m, hm, hgm⟩ := mem_space_iff_faceSet.1 (edgeSet_subset _ (hp.bijOn.mapsTo hfr))
    have hzm : ∀ i, u i ≠ 0 → R (Pi.single (z i) 1) ∈ faceSet dY.1 m := fun i hi => by
      obtain ⟨l, -, hul⟩ := mem_space_iff_faceSet.1 hu
      exact hR.single_mem_of_image (faceSet_member_subset hL hζ)
        (combination_ne_zero hul.1.1 z hi) (hgζ ▸ hgm)
    rw [hπ₂]
    exact hedge _ _ _ _ L hL (hzL a ha) (hzL b hb) m hm (hzm a ha) (hzm b hb)
      (mem_of_mem_faceSet hgm hya) (mem_of_mem_faceSet hgm hyb)
  set K' := 3 * K + 4 with hK'
  have hnear : ∀ a b, listFace d' a a b →
      MovesWithin (listFace dZ) K' (π' a b) (σ a ++ π₂ a b ++ (σ b).reverse) := by
    intro a b _
    by_cases hab : a = b
    · subst hab
      have h₁ := (hσ a).moves_append_reverse.symm
      have h₂ := MovesWithin.repeat_join (F := listFace dZ) (hσ a).last (σ a).reverse
      have hπ₂ : π₂ a a = [θ (f (c a))] := by simp [π₂, walkImage]
      simp only [π', if_true, hπ₂, List.append_assoc, List.singleton_append]
      exact (h₁.trans h₂).mono (by omega)
    by_cases hP : Pair a b
    · simp only [π', if_neg hab, if_pos hP]
      exact (hfrontier a b hab hP).2.mono (by omega)
    · simp only [π', if_neg hab, if_neg hP]
      exact .refl _ _
  have hwalk : IsWalkMap (listFace d') (listFace dZ) (iteratedExp 20 (s + 10))
      (2 * s * K + 3 * K' + 2 * (K + 1) + 3) f' π' := by
    refine IsWalkMap.of_tracks isFaceRel_listFace hw₂ hσ (fun a => if_pos rfl)
      (fun a b => ?_) (fun a b hab => ?_) hnear
    · by_cases h : a = b
      · simp [π', h]
      by_cases hP : Pair a b
      · simp [π', h, hP]
      simp only [π', if_neg h, if_neg hP]
      exact ⟨by rw [List.head?_append, List.head?_append, (hσ a).head]; rfl,
        by rw [List.getLast?_append, (hσ b).reverse.last]; rfl⟩
    · by_cases h : a = b
      · simp [π', h]
      by_cases hP : Pair a b
      · simp only [π', if_neg h, if_pos hP]
        exact ⟨List.IsChain.cons_cons (hfrontier a b h hP).1 (List.isChain_singleton _),
          by simp only [List.length_cons, List.length_nil]; omega⟩
      simp only [π', if_neg h, if_neg hP]
      obtain ⟨hπc, hπl⟩ := hw₂.walk a b hab
      have hFa := he₂.maps_vertex a (isFaceRel_listFace.dup hab)
      have hFb := he₂.maps_vertex b
        (isFaceRel_listFace.dup (isFaceRel_listFace.dup
          (isFaceRel_listFace.swap (isFaceRel_listFace.rot hab))))
      have htrack := ((hσ a).append (IsTrack.of_edges isFaceRel_listFace (hw₂.ends a b).1
        (hw₂.ends a b).2 hπc) hFa).append (hσ b).reverse hFb
      refine ⟨htrack.edges isFaceRel_listFace, htrack.length_le.trans ?_⟩
      have : K * (s * 1) = s * K := by ring
      have : 2 * s * K = 2 * (s * K) := by ring
      omega
  have hequiv := he₂.of_tracks isFaceRel_listFace isFaceRel_listFace hw₂ hwalk hσ hmaps hnear
  obtain ⟨-, hnull, hpre, hto⟩ := (isPathEquivalence_iff hwalk).1 hequiv
  -- the map of the frontier
  set g' := invFunOn R (tetrahedraSpace dZ) ∘ g
  have hg' : ∀ x ∈ frontier X, R (g' x) = g x := fun x hx =>
    invFunOn_eq (hR.image_eq.superset (edgeSet_subset _ (hp.bijOn.mapsTo hx)))
  have hgv : ∀ {u}, u ∈ tetrahedraSpace d' → P (R₁ u) ∈ frontier X →
      g' (P (R₁ u)) = ∑ i, u i • Pi.single (z i) 1 := fun {u} hu hfr => by
    obtain ⟨-, L, hL, -, hζ, hgζ⟩ := hval hu hfr
    simp only [g', Function.comp_apply, hgζ]
    exact hR.injOn.leftInvOn_invFunOn (faceSet_member_subset hL hζ)
  have hge : ∀ {u}, u ∈ tetrahedraSpace d' → P (R₁ u) ∈ frontier X → ∀ i, u i ≠ 0 →
      g' (P (R₁ (Pi.single i 1))) = Pi.single (z i) 1 := fun {u} hu hfr i hi => by
    obtain ⟨hif, hzf, hzg⟩ := (hval hu hfr).1 i hi
    obtain ⟨L, hL, hzL⟩ := List.mem_flatten.1 hzf
    simp only [g', Function.comp_apply, hzg]
    exact hR.injOn.leftInvOn_invFunOn (faceSet_member_subset hL (single_mem_faceSet hzL))
  refine ⟨g', fun x hx => (hg' x hx).symm, d', P.comp R₁, f', π', ⟨?_, ?_⟩⟩
  · refine
      { isList := hR₁.isList
        card_tetraList_le := hR₁.card_tetraList_le.trans hsize
        card_label_le := hR₁.card_label_le.trans hsize
        injOn := hp.injOn.comp hR₁.injOn hR₁space
        image_eq := by rw [LinearMap.coe_comp, image_comp, hR₁.image_eq, hp.image_eq]
        frontier_faces := fun u hu v hv huv hfr => hp.frontier_faces _ (hR₁space u hu) _
          (hR₁space v hv) (fun _ hk => hR₁.apply_eq_zero_of_support hu huv hk) hfr
        isPolyhedronWith := hp.isPolyhedronWith.mono hss
        subset_closure_interior := hp.subset_closure_interior
        isManifold := hp.isManifold
        isIrreducible := hp.isIrreducible
        pieces := (hR.hasPiecesOn_inverse.comp hp.pieces
          fun x hx => edgeSet_subset _ (hp.bijOn.mapsTo hx)).mono hpieces
        linear_frontier := fun u hu hfr => ?_
        continuousOn := hR.continuousOn_inverse.comp hp.continuousOn
          fun x hx => edgeSet_subset _ (hp.bijOn.mapsTo hx)
        bijOn := hR.bijOn_inverse.comp hp.bijOn
        isWalkMap := ⟨hwalk.self, hwalk.ends, hwalk.walk,
          fun a b e he => (hwalk.face a b e he).mono (by omega)⟩
        approximates := fun u hu hfr i hi => ?_
        walk_frontier := fun u hu hfr a b ha hb hab => by
          simp only [π', if_neg hab, if_pos (show Pair a b from ⟨u, hu, hfr, ha, hb⟩)]
        null_of_image := hnull
        exists_preimage := hpre
        exists_path_to := hto }
    · rw [LinearMap.comp_apply, hgv hu hfr]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : u i = 0
      · simp [hi]
      · rw [LinearMap.comp_apply, hge hu hfr i hi]
    · rw [LinearMap.comp_apply, hgv hu hfr, (hFront hu hfr i hi).2]
      obtain ⟨l, -, hul⟩ := mem_space_iff_faceSet.1 hu
      exact combination_ne_zero hul.1.1 z hi
  · intro u hu hfr i hi
    rw [LinearMap.comp_apply, hge hu hfr i hi, (hFront hu hfr i hi).2]

end LowDimensionalTopology.Tower
