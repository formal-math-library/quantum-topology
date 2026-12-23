/-
The levels over the parts of a coned piece and charts of their images.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.PieceConed
import Canon.Lemmas.LowDimensionalTopology.Tower.Frustum
import Canon.Lemmas.LowDimensionalTopology.Tower.InversePieces
import Canon.Lemmas.LowDimensionalTopology.Tower.TorusLift
import Canon.Lemmas.LowDimensionalTopology.MoveBound.TowerArith

/-!
# Levels of parts and charts of images

A marked part of a coned piece sits on the top level of its cone vertex by a map with boundedly many
pieces.  A homeomorphism that has boundedly many pieces on a torus carries a chart of the torus to a
chart of its image.

## Main results

* `LowDimensionalTopology.Tower.IsConedPiece.levelPoint`: the level point of a part.
* `LowDimensionalTopology.Tower.IsConedPiece.levelMap`: a map with pieces at the level point.
* `LowDimensionalTopology.Tower.IsTorusChart.image_homeomorph`: the chart of the image.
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
  {z : Finset (Fin n) → Fin n → Fin 4 → ℝ}

/-- **The level point of a part.** -/
theorem IsConedPiece.levelPoint (hp : IsConedPiece C q₀ R Q T jQ comp K A vtx a bary j σ z)
    {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) (i : Fin k) (hsub : comp i ⊆ Q) :
    MapsTo (fun x => c • Pi.single (a i) (1 : ℝ) + (1 - c) • bary x) (comp i)
        (truncation K A c) ∧
      ContinuousOn (fun x => c • Pi.single (a i) (1 : ℝ) + (1 - c) • bary x) (comp i) ∧
      HasPiecesOn T.card (fun x => c • Pi.single (a i) (1 : ℝ) + (1 - c) • bary x) (comp i) := by
  have hAmem : a i ∈ A := hp.lift.cone_eq ▸ Finset.mem_image_of_mem a (Finset.mem_univ i)
  refine ⟨fun x hx => ?_, continuousOn_const.add
    ((hp.continuousOn_bary.mono hsub).const_smul (1 - c)), ?_⟩
  · obtain ⟨s, hs, hd, his, hxs⟩ := (hp.mem_comp_iff i x (hsub hx)).1 hx
    have hmem : c • Pi.single (a i) (1 : ℝ) + (1 - c) • bary x ∈ closedFace (insert (a i) s) :=
      convex_closedFace _ (single_mem_closedFace (Finset.mem_insert_self _ _))
        (closedFace_mono (Finset.subset_insert _ _) hxs) hc.1.le (sub_nonneg.2 hc.2.le) (by ring)
    refine ⟨closedFace_subset_realization K his hmem, fun v hv => ?_⟩
    rcases eq_or_ne v (a i) with rfl | hva
    · simp [hxs.2 (a i) fun h => Finset.disjoint_left.1 hd h hAmem]
    · refine (le_of_eq (hmem.2 v fun h => ?_)).trans hc.1.le
      exact (Finset.mem_insert.1 h).elim hva fun h => Finset.disjoint_left.1 hd h hv
  · let L : (Fin n → ℝ) →ᵃ[ℝ] Fin n → ℝ :=
      AffineMap.const ℝ (Fin n → ℝ) (c • Pi.single (a i) (1 : ℝ) : Fin n → ℝ) +
        (1 - c) • AffineMap.id ℝ (Fin n → ℝ)
    have h := (hasPiecesOn_affine L univ).comp (hp.pieces_bary.mono_set hsub) (mapsTo_univ _ _)
    exact (h.congr fun x _ => by simp [L]).mono (one_mul _).le

/-- A map with pieces on a truncation, read at the level point of a part. -/
theorem IsConedPiece.levelMap (hp : IsConedPiece C q₀ R Q T jQ comp K A vtx a bary j σ z)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {Φ : (Fin n → ℝ) → Y} {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {N M : ℕ} (hΦc : ContinuousOn Φ (truncation K A c))
    (hΦN : HasPiecesOn N Φ (truncation K A c)) (i : Fin k) (hsub : comp i ⊆ Q)
    (hM : N * T.card ≤ M) :
    ContinuousOn (fun x => Φ (c • Pi.single (a i) (1 : ℝ) + (1 - c) • bary x)) (comp i) ∧
      HasPiecesOn M (fun x => Φ (c • Pi.single (a i) (1 : ℝ) + (1 - c) • bary x)) (comp i) := by
  obtain ⟨hm, hcl, hNl⟩ := hp.levelPoint hc i hsub
  exact ⟨hΦc.comp hcl hm, (hΦN.comp hNl hm).mono hM⟩

/-- The bound on the pieces of a chart of an image. -/
theorem imageChart_bound (N M t : ℕ) :
    N * (t * 3 ^ (3 * M ^ 2)) ≤ iteratedExp 3 (N + M + t + 10) ∧
      M * N ≤ iteratedExp 3 (N + M + t + 10) := by
  set x := N + M + t + 10
  have hexp : 2 * x + 6 * x ^ 2 ≤ 2 ^ 2 ^ x := by
    have hx : 2 * x + 3 ≤ 2 ^ x := by
      obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le (show 10 ≤ x by omega)
      rw [hy, pow_add]
      have := Nat.lt_two_pow_self (n := y)
      omega
    calc 2 * x + 6 * x ^ 2 ≤ 8 * x ^ 2 := by nlinarith [show 1 ≤ x by omega]
      _ ≤ 2 ^ 3 * (2 ^ x) ^ 2 :=
          Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2)
      _ = 2 ^ (2 * x + 3) := by ring
      _ ≤ 2 ^ 2 ^ x := Nat.pow_le_pow_right two_pos hx
  have h3 : iteratedExp 3 x = 2 ^ 2 ^ 2 ^ x := by simp [iteratedExp_succ]
  have hle : ∀ m, m ≤ x → m ≤ 2 ^ x := fun m hm => hm.trans Nat.lt_two_pow_self.le
  rw [h3]
  constructor
  · calc N * (t * 3 ^ (3 * M ^ 2)) ≤ 2 ^ x * (2 ^ x * (2 ^ 2) ^ (3 * x ^ 2)) := by
          refine Nat.mul_le_mul (hle N (by omega)) (Nat.mul_le_mul (hle t (by omega)) ?_)
          exact (Nat.pow_le_pow_left (by norm_num) _).trans (Nat.pow_le_pow_right (by norm_num)
            (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (by omega) 2)))
      _ = 2 ^ (2 * x + 6 * x ^ 2) := by
          rw [← pow_mul, ← pow_add, ← pow_add]; ring_nf
      _ ≤ _ := Nat.pow_le_pow_right two_pos hexp
  · calc M * N ≤ 2 ^ x * 2 ^ x := Nat.mul_le_mul (hle M (by omega)) (hle N (by omega))
      _ = 2 ^ (2 * x) := by ring
      _ ≤ _ := Nat.pow_le_pow_right two_pos ((Nat.le_add_right _ _).trans hexp)

/-- **The chart of the image of a torus** under a homeomorphism with boundedly many pieces on it. -/
theorem IsTorusChart.image_homeomorph {U : Set (EuclideanSpace ℝ (Fin 3))} {N M : ℕ}
    {cc : ℂ → EuclideanSpace ℝ (Fin 3)} {dd : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hU : IsTorusChart N U cc dd) {T : Finset (Finset (EuclideanSpace ℝ (Fin 3)))}
    (hT : U = ⋃ s ∈ T, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))))
    (H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3))
    {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hg : HasPiecesOn M g U)
    (hgH : EqOn g H U) :
    IsTorusChart (iteratedExp 3 (N + M + T.card + 10)) (H '' U) (H ∘ cc) (dd ∘ H.symm) := by
  obtain ⟨hinv, hfwd⟩ := imageChart_bound N M T.card
  let P : Fin T.card → Set (EuclideanSpace ℝ (Fin 3)) := fun i =>
    convexHull ℝ ((T.equivFin.symm i).1 : Set (EuclideanSpace ℝ (Fin 3)))
  have hPU : (⋃ i, P i) = U := by
    rw [hT]
    ext x
    simp only [mem_iUnion, exists_prop]
    exact ⟨fun ⟨i, hi⟩ => ⟨_, (T.equivFin.symm i).2, hi⟩,
      fun ⟨s, hs, hx⟩ => ⟨T.equivFin ⟨s, hs⟩, by simpa [P] using hx⟩⟩
  have hHU : HasPiecesOn M H U := hg.congr hgH
  have hsymm : HasPiecesOn (T.card * 3 ^ (3 * M ^ 2)) H.symm (H '' U) := by
    have h := HasPiecesOn.invFunOn (P := P) (fun i => convex_convexHull ℝ _) (hPU.symm ▸ hHU)
      (fun i => H.continuous.continuousOn) H.injective.injOn
    simp only [finrank_euclideanSpace_fin, hPU] at h
    refine h.congr ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [H.injective.injOn.leftInvOn_invFunOn hx, H.symm_apply_apply]
  exact
    { continuous := H.continuous.comp hU.continuous
      range_eq := by rw [range_comp, hU.range_eq]
      eq_iff := fun z w => H.injective.eq_iff.trans (hU.eq_iff z w)
      piecesMap := ((hHU.comp hU.piecesMap
        fun z _ => hU.apply_mem z).mono hfwd)
      piecesSection := ((hU.piecesSection.comp hsymm fun _ ⟨x, hx, hxy⟩ => by
        rw [← hxy, H.symm_apply_apply]
        exact hx).mono hinv)
      section_spec := fun _ ⟨x, hx, hxy⟩ => by
        subst hxy
        simpa using hU.section_spec x hx }

end LowDimensionalTopology.Tower
