/-
The map by walks of a piece subdivided to match a subdivision of its target.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.SubdivisionWalks

/-!
# The walks of a matched piece

On subdivisions of a piece and its target that match on the frontier, collapse the labels of the
piece, follow the walks of the piece and go back into the subdivided target: the map by walks is an
equivalence of edge paths.  Moving every frontier label along its track to its matching label makes
the walks single edges on the frontier.

## Main results

* `LowDimensionalTopology.Tower.IsPulledPiece.exists_matched_walks`: the map.
-/

open Set Function Manifold3
open Diagram (iteratedExp)
open NormalSurfaces.Conjugacy (faceSet mem_faceSet convex_faceSet)

noncomputable section

namespace LowDimensionalTopology.Tower

variable {s u : ℕ} {dY d dR e : ℕ × List (List ℕ)} {X : Set (EuclideanSpace ℝ (Fin 3))}
  {g : EuclideanSpace ℝ (Fin 3) → Fin (dY.1 + 1) → ℝ}
  {P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)}
  {f : Fin (d.1 + 1) → Fin (dY.1 + 1)} {π : Fin (d.1 + 1) → Fin (d.1 + 1) → List (Fin (dY.1 + 1))}
  {R : (Fin (dR.1 + 1) → ℝ) →ₗ[ℝ] Fin (dY.1 + 1) → ℝ}
  {Rs : (Fin (e.1 + 1) → ℝ) →ₗ[ℝ] Fin (d.1 + 1) → ℝ}

/-- Vertices over those of a point of the frontier combine to a point over it. -/
theorem IsPulledPiece.map_combination (h : IsPulledPiece s dY X g d P f π)
    {w : Fin (e.1 + 1) → ℝ} (hw : Rs w ∈ tetrahedraSpace d) (hfw : P (Rs w) ∈ frontier X)
    {ν : Fin (e.1 + 1) → Fin (dR.1 + 1)}
    (hν : ∀ i, w i ≠ 0 → Rs (Pi.single i 1) ∈ tetrahedraSpace d ∧
      P (Rs (Pi.single i 1)) ∈ frontier X ∧
      R (Pi.single (ν i) 1) = g (P (Rs (Pi.single i 1)))) :
    R (∑ i, w i • (Pi.single (ν i) 1 : Fin (dR.1 + 1) → ℝ)) = g (P (Rs w)) := by
  rw [h.linear_frontier _ hw hfw, linearMap_eq_sum Rs w, map_sum]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul, ← smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : w i = 0
  · simp [hi]
  · rw [map_smul, (hν i hi).2.2, ← Finset.smul_sum,
      ← h.linear_frontier _ (hν i hi).1 (hν i hi).2.1]

open scoped Classical in
/-- **The walks of a matched piece.** -/
theorem IsPulledPiece.exists_matched_walks (h : IsPulledPiece s dY X g d P f π)
    (hlab : dY.1 ≤ u) (hR : IsSubdividedTarget u dY dR R) (hRs : IsSubdividedTarget u d e Rs)
    (ν : Fin (e.1 + 1) → Fin (dR.1 + 1))
    (hν : ∀ w ∈ tetrahedraSpace e, P (Rs w) ∈ frontier X →
      (∀ i, w i ≠ 0 → Rs (Pi.single i 1) ∈ tetrahedraSpace d ∧
        P (Rs (Pi.single i 1)) ∈ frontier X ∧
        R (Pi.single (ν i) 1) = g (P (Rs (Pi.single i 1)))) ∧
      ∑ i, w i • (Pi.single (ν i) 1 : Fin (dR.1 + 1) → ℝ) ∈ tetrahedraSpace dR) :
    ∃ (φ : Fin (e.1 + 1) → Fin (dR.1 + 1))
      (ω : Fin (e.1 + 1) → Fin (e.1 + 1) → List (Fin (dR.1 + 1))),
      IsWalkMap (listFace e) (listFace dR) (30 * (s + 1) * iteratedExp 3 (u + 10))
        (30 * (s + 1) * iteratedExp 3 (u + 10)) φ ω ∧
      IsPathEquivalence (listFace e) (listFace dR) φ ω ∧
      ∀ w ∈ tetrahedraSpace e, P (Rs w) ∈ frontier X →
        (∀ i, w i ≠ 0 → φ i = ν i) ∧
        ∀ a b, w a ≠ 0 → w b ≠ 0 → a ≠ b → ω a b = [φ a, φ b] := by
  obtain ⟨θ, ρ, τ, K, hK, hρ, hρe, hτ, hnear⟩ := exists_subdivisionWalks hlab hR
  obtain ⟨ψ, hψ⟩ := hRs.exists_supportLabel
  obtain ⟨hψw, hψe⟩ := hRs.collapse hψ
  set πψ : Fin (e.1 + 1) → Fin (e.1 + 1) → List (Fin (d.1 + 1)) :=
    fun a b => if a = b then [ψ a] else [ψ a, ψ b] with hπψ
  set ω₁ := fun a b => walkImage f π (πψ a b) with hω₁
  have hw₁ := hψw.comp h.isWalkMap
  have he₁ := hψe.comp isFaceRel_listFace isFaceRel_listFace isFaceRel_listFace hψw
    h.isPathEquivalence h.isWalkMap
  set F := θ ∘ f ∘ ψ with hF
  set ω₀ := fun a b => walkImage θ ρ (ω₁ a b) with hω₀
  have hw₀ : IsWalkMap (listFace e) (listFace dR) (K * (s * 1)) (2 * s * K) F ω₀ := hw₁.comp hρ
  have he₀ : IsPathEquivalence (listFace e) (listFace dR) F ω₀ :=
    he₁.comp isFaceRel_listFace isFaceRel_listFace isFaceRel_listFace hw₁ hρe hρ
  -- the frontier
  let Front : Fin (e.1 + 1) → Prop := fun a =>
    ∃ w ∈ tetrahedraSpace e, P (Rs w) ∈ frontier X ∧ w a ≠ 0
  let Adj : Fin (e.1 + 1) → Fin (e.1 + 1) → Prop := fun a b =>
    ∃ w ∈ tetrahedraSpace e, P (Rs w) ∈ frontier X ∧ w a ≠ 0 ∧ w b ≠ 0
  have hflat : ∀ {w : Fin (e.1 + 1) → ℝ}, w ∈ tetrahedraSpace e → ∀ {i}, w i ≠ 0 →
      (i : ℕ) ∈ e.2.flatten := fun {w} hw {i} hi => by
    obtain ⟨l, hl, hwl⟩ := mem_space_iff_faceSet.1 hw
    exact List.mem_flatten.2 ⟨l, hl, mem_of_mem_faceSet hwl hi⟩
  -- a support label of a frontier point goes into the carrier of its image
  have hcar : ∀ {w : Fin (e.1 + 1) → ℝ}, w ∈ tetrahedraSpace e → ∀ {i}, w i ≠ 0 →
      Rs w (ψ i) ≠ 0 := fun {w} hw {i} hi => by
    obtain ⟨l, -, hwl⟩ := mem_space_iff_faceSet.1 hw
    exact ((mul_pos ((hwl.1.1 i).lt_of_ne' hi)
      (((hRs.single_mem_stdSimplex (hflat hw hi)).1 (ψ i)).lt_of_ne'
        (hψ i (hflat hw hi)))).trans_le (hRs.mul_single_le hw i (ψ i))).ne'
  set φ : Fin (e.1 + 1) → Fin (dR.1 + 1) := fun a => if Front a then ν a else F a with hφdef
  set σ : Fin (e.1 + 1) → List (Fin (dR.1 + 1)) :=
    fun a => if Front a then τ (ν a) (f (ψ a)) else [F a] with hσdef
  set ω : Fin (e.1 + 1) → Fin (e.1 + 1) → List (Fin (dR.1 + 1)) := fun a b =>
    if a = b then [φ a] else if Adj a b then [φ a, φ b] else σ a ++ ω₀ a b ++ (σ b).reverse
    with hωdef
  have hφν : ∀ {a}, Front a → φ a = ν a := fun ha => if_pos ha
  have hνflat : ∀ {a}, Front a → (ν a : ℕ) ∈ dR.2.flatten := by
    rintro a ⟨w, hw, hfw, ha⟩
    obtain ⟨l, hl, hwl⟩ := mem_space_iff_faceSet.1 hw
    obtain ⟨m, hm, hsum⟩ := mem_space_iff_faceSet.1 (hν w hw hfw).2
    exact List.mem_flatten.2
      ⟨m, hm, mem_of_mem_faceSet hsum (combination_ne_zero hwl.1.1 ν ha)⟩
  have hσ : ∀ a, IsTrack (listFace dR) (K + 1) (σ a) (φ a) (F a) := by
    intro a
    by_cases ha : Front a
    · simp only [σ, φ, if_pos ha]
      obtain ⟨w, hw, hfw, hwa⟩ := id ha
      obtain ⟨hmem, hfr, hR'⟩ := (hν w hw hfw).1 a hwa
      refine (hτ _ _ (hνflat ha) ?_).mono K.le_succ
      rw [hR']
      exact h.approximates _ hmem hfr _ (hψ a (hflat hw hwa))
    · simp only [σ, φ, if_neg ha]
      exact (IsTrack.refl _).mono K.succ_pos
  have hflatG : ∀ {a b}, listFace e a a b →
      (a : ℕ) ∈ e.2.flatten ∧ (b : ℕ) ∈ e.2.flatten := fun ⟨m, hm, ha, _, hb⟩ =>
    ⟨List.mem_flatten.2 ⟨m, hm, ha⟩, List.mem_flatten.2 ⟨m, hm, hb⟩⟩
  have hmaps : ∀ a, listFace e a a a → listFace dR (φ a) (φ a) (φ a) := by
    intro a ha
    by_cases hfr : Front a
    · rw [hφν hfr]
      exact listFace_self_iff.2 (hνflat hfr)
    · simp only [φ, if_neg hfr]
      exact he₀.maps_vertex a ha
  set N := 30 * (s + 1) * iteratedExp 3 (u + 10) with hN
  have hbig : 12 * (K + 1) + K * (s * 1) + 2 * s * K + 6 ≤ N := by
    have h1 : 1 ≤ iteratedExp 3 (u + 10) :=
      le_trans (by omega) (LowDimensionalTopology.self_le_iteratedExp _ _)
    rw [hN]
    nlinarith
  -- an edge of the frontier
  have hedge : ∀ a b, Adj a b → listFace dR (φ a) (φ a) (φ b) ∧
      MovesWithin (listFace dR) K [φ a, φ b] (σ a ++ ω₀ a b ++ (σ b).reverse) := by
    rintro a b ⟨w, hw, hfw, ha, hb⟩
    have hFa : Front a := ⟨w, hw, hfw, ha⟩
    have hFb : Front b := ⟨w, hw, hfw, hb⟩
    obtain ⟨hvert, hsum⟩ := hν w hw hfw
    set v : Fin (dR.1 + 1) → ℝ := ∑ i, w i • (Pi.single (ν i) 1 : Fin (dR.1 + 1) → ℝ) with hv
    obtain ⟨l, hl, hwl⟩ := mem_space_iff_faceSet.1 hw
    obtain ⟨lR, hlR, hvl⟩ := mem_space_iff_faceSet.1 hsum
    have hpos : ∀ i, w i ≠ 0 → v (ν i) ≠ 0 := fun i hi => combination_ne_zero hwl.1.1 ν hi
    have hRsw := hRs.image_eq.subset (mem_image_of_mem Rs hw)
    have hRv : R v = g (P (Rs w)) := h.map_combination hRsw hfw hvert
    obtain ⟨m, hm, hgm⟩ := mem_space_iff_faceSet.1
      (hRv ▸ hR.image_eq.subset (mem_image_of_mem R hsum) :
      g (P (Rs w)) ∈ tetrahedraSpace dY)
    have hla := mem_of_mem_faceSet hvl (hpos a ha)
    have hlb := mem_of_mem_faceSet hvl (hpos b hb)
    rw [hφν hFa, hφν hFb]
    refine ⟨⟨lR, hlR, hla, hla, hlb⟩, ?_⟩
    have hy : ω₀ a b = ρ (f (ψ a)) (f (ψ b)) := by
      have hne := And.intro (hcar hw ha) (hcar hw hb)
      have hedge2 : walkImage f π (πψ a b) = π (ψ a) (ψ b) := by
        by_cases hab : a = b
        · simp [πψ, hab, walkImage, h.isWalkMap.self]
        · simp [πψ, hab, walkImage]
      show walkImage θ ρ (walkImage f π (πψ a b)) = _
      rw [hedge2]
      by_cases hab : ψ a = ψ b
      · rw [hab, h.isWalkMap.self, walkImage, hρ.self]
      · rw [h.walk_frontier _ (hRs.image_eq.subset (mem_image_of_mem Rs hw)) hfw _ _ hne.1 hne.2
          hab]
        simp [walkImage]
    rw [hy]
    simp only [σ, if_pos hFa, if_pos hFb]
    exact hnear _ _ _ _ lR hlR hla hlb m hm
      (hR.single_mem_of_image hsum (hpos a ha) (hRv ▸ hgm))
      (hR.single_mem_of_image hsum (hpos b hb) (hRv ▸ hgm))
      (mem_of_mem_faceSet hgm (h.approximates _ hRsw hfw _ (hcar hw ha)))
      (mem_of_mem_faceSet hgm (h.approximates _ hRsw hfw _ (hcar hw hb)))
  have hends : ∀ a b, (ω a b).head? = some (φ a) ∧ (ω a b).getLast? = some (φ b) := by
    intro a b
    by_cases hab : a = b
    · subst hab; simp [ω]
    by_cases hadj : Adj a b
    · simp [ω, hab, hadj]
    simp only [ω, if_neg hab, if_neg hadj]
    exact ⟨by simp [List.head?_append, (hσ a).head],
      by simp [List.getLast?_append, (hσ b).reverse.last]⟩
  have hwalk : ∀ a b, listFace e a a b → (ω a b).IsChain (fun x y => listFace dR x x y) ∧
      (ω a b).length ≤ N + 1 := by
    intro a b hab'
    by_cases hab : a = b
    · simp [ω, hab]
    by_cases hadj : Adj a b
    · simp only [ω, if_neg hab, if_pos hadj]
      refine ⟨List.isChain_cons_cons.2 ⟨(hedge a b hadj).1, List.isChain_singleton _⟩, ?_⟩
      simp only [List.length_cons, List.length_nil]
      omega
    simp only [ω, if_neg hab, if_neg hadj]
    obtain ⟨hca, hcb⟩ := hflatG hab'
    have hva := he₀.maps_vertex a (listFace_self_iff.2 hca)
    have hvb := he₀.maps_vertex b (listFace_self_iff.2 hcb)
    have ht := ((hσ a).append (IsTrack.of_edges isFaceRel_listFace (hw₀.ends a b).1
      (hw₀.ends a b).2 (hw₀.walk a b hab').1) hva).append (hσ b).reverse hvb
    refine ⟨ht.edges isFaceRel_listFace, ht.length_le.trans ?_⟩
    have := (hw₀.walk a b hab').2
    omega
  have hnear' : ∀ a b, listFace e a a b → MovesWithin (listFace dR) (3 * (K + 1))
      (ω a b) (σ a ++ ω₀ a b ++ (σ b).reverse) := by
    intro a b _
    by_cases hab : a = b
    · subst hab
      simp only [ω, if_true, hw₀.self]
      have h₁ := (hσ a).moves_append_reverse.symm
      have h₂ := MovesWithin.repeat_join (F := listFace dR) (hσ a).last (σ a).reverse
      exact (h₁.trans (by simpa [List.append_assoc] using h₂)).mono (by omega)
    by_cases hadj : Adj a b
    · simp only [ω, if_neg hab, if_pos hadj]
      exact (hedge a b hadj).2.mono (by omega)
    simp only [ω, if_neg hab, if_neg hadj]
    exact .refl _ _
  have hself : ∀ a, ω a a = [φ a] := fun a => by simp [ω]
  have hmap := IsWalkMap.of_tracks isFaceRel_listFace hw₀ hσ hself hends hwalk hnear'
  refine ⟨φ, ω, { hmap with
      face := fun a b c habc => (hmap.face a b c habc).mono (by omega) },
    he₀.of_tracks isFaceRel_listFace isFaceRel_listFace hw₀ hmap hσ hmaps hnear',
    fun w hw hfw => ⟨fun i hi => hφν ⟨w, hw, hfw, hi⟩, fun a b ha hb hab => ?_⟩⟩
  simp [ω, hab, show Adj a b from ⟨w, hw, hfw, ha, hb⟩]

end LowDimensionalTopology.Tower
