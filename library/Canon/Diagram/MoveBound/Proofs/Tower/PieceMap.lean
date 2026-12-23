/-
The band map of a coned piece.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.LevelLift
import Canon.Diagram.MoveBound.Proofs.Tower.PieceConed
import Canon.Lemmas.LowDimensionalTopology.Tower.BandMap

/-!
# The band map of a coned piece

Homotopies on the marked parts of a coned piece, starting from a map of the truncation read on the
top levels, give a map of the piece with boundedly many pieces that ends with them on the marked
parts and is homotopic to the map of the truncation in barycentric coordinates.

## Main results

* `LowDimensionalTopology.Tower.IsConedPiece.exists_pieceMap`.
-/

open Hyperbolic Set AbstractSimplicialComplex Diagram Manifold3.Straighten
open scoped MatrixGroups

noncomputable section

namespace LowDimensionalTopology.Tower

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ} {C : CuspSystem S k}
  {q₀ : UpperHalfSpace} {R : ℝ} {Q : Set (EuclideanSpace ℝ (Fin 3))}
  {T : Finset (Finset (EuclideanSpace ℝ (Fin 3)))} {jQ : C(↥Q, X)}
  {comp : Fin k → Set (EuclideanSpace ℝ (Fin 3))} {n : ℕ} {K : AbstractSimplicialComplex (Fin n)}
  {A : Finset (Fin n)} {vtx : Fin n → EuclideanSpace ℝ (Fin 3)} {a : Fin k → Fin n}
  {bary : EuclideanSpace ℝ (Fin 3) → Fin n → ℝ} {j : (Fin n → ℝ) → X}
  {σ : Finset (Fin n) → (Fin n → ℝ) → UpperHalfSpace}
  {z : Finset (Fin n) → Fin n → Fin 4 → ℝ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The bound on the pieces of a band map read on a piece. -/
theorem pieceMap_bound (n N t : ℕ) :
    iteratedExp 6 (n + N + 4) * t ≤ iteratedExp 8 (n + N + t + 8) :=
  iteratedExp_mul_le (by omega) (iteratedExp_mono_right 6 (by omega))
    ((self_le_iteratedExp 6 t).trans (iteratedExp_mono_right 6 (by omega)))

/-- **The band map of a coned piece.** -/
theorem IsConedPiece.exists_pieceMap (hp : IsConedPiece C q₀ R Q T jQ comp K A vtx a bary j σ z)
    {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) {Y : Set W} {N : ℕ} {Φ : (Fin n → ℝ) → W}
    (hΦc : ContinuousOn Φ (truncation K A c)) (hΦm : MapsTo Φ (truncation K A c) Y)
    (hΦN : HasPiecesOn N Φ (truncation K A c))
    (G : Fin k → EuclideanSpace ℝ (Fin 3) × ℝ → W)
    (hGc : ∀ i, ContinuousOn (G i) (comp i ×ˢ Icc 0 1))
    (hGm : ∀ i, MapsTo (G i) (comp i ×ˢ Icc 0 1) Y)
    (hGN : ∀ i, HasPiecesOn N (G i) (comp i ×ˢ Icc 0 1))
    (hG0 : ∀ i, ∀ x ∈ comp i,
      G i (x, 0) = Φ (c • Pi.single (a i) (1 : ℝ) + (1 - c) • bary x)) :
    ∃ F : EuclideanSpace ℝ (Fin 3) → W, ContinuousOn F Q ∧ MapsTo F Q Y ∧
      HasPiecesOn (iteratedExp 8 (n + N + T.card + 8)) F Q ∧
      (∀ i, ∀ x ∈ comp i, x ∈ Q → F x = G i (x, 1)) ∧
      ∃ H : ℝ × EuclideanSpace ℝ (Fin 3) → W, ContinuousOn H (Icc 0 1 ×ˢ Q) ∧
        MapsTo H (Icc 0 1 ×ˢ Q) Y ∧ ∀ x ∈ Q, H (0, x) = Φ (bary x) ∧ H (1, x) = F x := by
  classical
  set P₀ := K.stdRealization ∩ {y | ∀ v ∈ A, y v = 0}
  have hAmem : ∀ i, a i ∈ A := fun i =>
    hp.lift.cone_eq ▸ Finset.mem_image_of_mem a (Finset.mem_univ i)
  -- the point of the piece under a point of a level
  let back : (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := Fintype.linearCombination ℝ vtx
  have hback : ∀ {x}, x ∈ Q → back (bary x) = x := fun {x} hx => hp.sum_bary x hx
  let proj : Fin k → (Fin n → ℝ) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) := fun i =>
    back.toAffineMap.comp ((1 - c)⁻¹ •
      (AffineMap.id ℝ (Fin n → ℝ) - AffineMap.const ℝ (Fin n → ℝ)
        (c • Pi.single (a i) (1 : ℝ) : Fin n → ℝ)))
  have hproj : ∀ i y, proj i y = back (levelBase (a i) c y) := fun i y => by
    simp [proj, levelBase]
  have hlevel : ∀ i, ∀ y ∈ truncation K A c ∩ {y | y (a i) = c},
      proj i y ∈ comp i ∩ Q ∧ c • Pi.single (a i) (1 : ℝ) + (1 - c) • bary (proj i y) = y := by
    rintro i y ⟨⟨hyK, -⟩, hya⟩
    obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 hyK
    have hai : a i ∈ s := mem_of_mem_closedFace_of_ne_zero hys (hya.trans_ne hc.1.ne')
    have hne := erase_nonempty_of_level hc.2 hys hya
    obtain ⟨hd, hf⟩ := hp.lift.face_erase hs hai hne
    have hb := levelBase_mem hc.2 hys hya
    obtain ⟨x, hxQ, hx⟩ := hp.bijOn_bary.surjOn (show levelBase (a i) c y ∈ P₀ from
      ⟨closedFace_subset_realization K hf hb,
        fun v hv => hb.2 v fun h => Finset.disjoint_left.1 hd h hv⟩)
    rw [hproj, ← hx, hback hxQ]
    refine ⟨⟨(hp.mem_comp_iff i x hxQ).2
      ⟨_, hf, hd, by rwa [Finset.insert_erase hai], hx ▸ hb⟩, hxQ⟩, ?_⟩
    rw [hx, levelBase, smul_smul, mul_inv_cancel₀ (sub_pos.2 hc.2).ne', one_smul, add_sub_cancel]
  let G' : Fin n → (Fin n → ℝ) × ℝ → W := fun v q =>
    if h : ∃ i, a i = v then G h.choose (proj h.choose q.1, q.2) else 0
  have hG' : ∀ i, G' (a i) = fun q => G i (proj i q.1, q.2) := fun i => funext fun q => by
    have h : ∃ i', a i' = a i := ⟨i, rfl⟩
    simp only [G', dif_pos h]
    rw [hp.lift.cone_injective h.choose_spec]
  have hmaps : ∀ i, MapsTo (fun q : (Fin n → ℝ) × ℝ => (proj i q.1, q.2))
      ((truncation K A c ∩ {y | y (a i) = c}) ×ˢ Icc 0 1) (comp i ×ˢ Icc 0 1) :=
    fun i q hq => ⟨(hlevel i q.1 hq.1).1.1, hq.2⟩
  have hof : ∀ v ∈ A, ∃ i, a i = v := fun v hv => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (hp.lift.cone_eq ▸ hv)
    exact ⟨i, rfl⟩
  obtain ⟨F₀, hFc, hFm, hFN, hFl, H₀, hHc, hHm, hH⟩ := exists_bandMap (G := G') K A
    hp.lift.card_inter_le hp.unique hc hΦc hΦm hΦN
    (fun v hv => by
      obtain ⟨i, rfl⟩ := hof v hv
      rw [hG']
      exact (hGc i).comp (((proj i).continuous_of_finiteDimensional.comp continuous_fst).prodMk
        continuous_snd).continuousOn (hmaps i))
    (fun v hv => by
      obtain ⟨i, rfl⟩ := hof v hv
      rw [hG']
      exact (hGm i).comp (hmaps i))
    (fun v hv => by
      obtain ⟨i, rfl⟩ := hof v hv
      rw [hG']
      exact ((hGN i).comp (hasPiecesOn_affine ((proj i).prodMap (AffineMap.id ℝ ℝ)) _)
        (hmaps i)).mono (mul_one N).le)
    (fun v hv y hy => by
      obtain ⟨i, rfl⟩ := hof v hv
      obtain ⟨hmem, heq⟩ := hlevel i y hy
      simp only [hG', hG0 i _ hmem.1, heq])
  refine ⟨fun x => F₀ (bary x), hFc.comp hp.continuousOn_bary hp.bijOn_bary.mapsTo,
    hFm.comp hp.bijOn_bary.mapsTo,
    (hFN.comp hp.pieces_bary hp.bijOn_bary.mapsTo).mono (pieceMap_bound n N T.card),
    fun i x hx hxQ => ?_, fun q => H₀ (q.1, bary q.2), ?_, ?_,
    fun x hx => hH _ (hp.bijOn_bary.mapsTo hx)⟩
  · obtain ⟨s, hs, hd, hi, hxs⟩ := (hp.mem_comp_iff i x hxQ).1 hx
    show F₀ (bary x) = _
    rw [hFl s hs hd _ (hAmem i) hi _ hxs, hG']
    simp only [hproj]
    rw [show levelBase (a i) c (c • Pi.single (a i) (1 : ℝ) + (1 - c) • bary x) = bary x by
      simp [levelBase, smul_smul, inv_mul_cancel₀ (sub_pos.2 hc.2).ne'], hback hxQ]
  · exact hHc.comp (continuous_fst.continuousOn.prodMk (hp.continuousOn_bary.comp
      continuous_snd.continuousOn fun q hq => hq.2)) fun q hq =>
        ⟨hq.1, hp.bijOn_bary.mapsTo hq.2⟩
  · exact fun q hq => hHm ⟨hq.1, hp.bijOn_bary.mapsTo hq.2⟩

end LowDimensionalTopology.Tower
