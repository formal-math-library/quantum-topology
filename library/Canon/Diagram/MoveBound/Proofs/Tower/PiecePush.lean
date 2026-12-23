/-
The frame of a piece and its image over one push into the interior.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.InteriorPush
import Canon.Diagram.MoveBound.Proofs.Tower.PieceShift
import Canon.Diagram.MoveBound.Proofs.Tower.PieceTransport

/-!
# The frame of a piece over one push

The frame of a piece and its image is found with any push of the piece into its interior; a second
push reaches every point off the horoballs of height one of that frame, and the lifts move along.

## Main results

* `LowDimensionalTopology.Tower.exists_pushed_frame`
-/

open Set Topology TopManifold Diagram Hyperbolic Hyperbolic.CompleteStructure
open Manifold3.Straighten
open scoped MatrixGroups

noncomputable section

namespace LowDimensionalTopology.Tower

/-- **The frame over one push.** -/
theorem exists_pushed_frame {P : Set (EuclideanSpace ℝ (Fin 3))}
    (H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3))
    (hM : IsTopologicalManifold 3 P) (hc : IsConnected P)
    {T T' : Finset (Finset (EuclideanSpace ℝ (Fin 3)))}
    (hT : ∀ s ∈ T, s.Nonempty ∧ s.card ≤ 4 ∧
      AffineIndependent ℝ ((↑) : s → EuclideanSpace ℝ (Fin 3)) ∧
      ∀ u ⊆ s, u.Nonempty → u ∈ T)
    (hint : ∀ s ∈ T, ∀ u ∈ T, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) ∩
      convexHull ℝ (u : Set _) ⊆ convexHull ℝ ((s : Set (EuclideanSpace ℝ (Fin 3))) ∩ u))
    (hP : P = ⋃ s ∈ T, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))))
    (hfr : ∀ x ∈ frontier P, ∃ s ∈ T, convexHull ℝ (s : Set _) ⊆ frontier P ∧
      x ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))))
    (htor : ∀ x ∈ frontier P, Nonempty (connectedComponentIn (frontier P) x ≃ₜ Circle × Circle))
    (hT' : ∀ s ∈ T', s.Nonempty ∧ s.card ≤ 4 ∧
      AffineIndependent ℝ ((↑) : s → EuclideanSpace ℝ (Fin 3)) ∧
      ∀ u ⊆ s, u.Nonempty → u ∈ T')
    (hint' : ∀ s ∈ T', ∀ u ∈ T', convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) ∩
      convexHull ℝ (u : Set _) ⊆ convexHull ℝ ((s : Set (EuclideanSpace ℝ (Fin 3))) ∩ u))
    (hP' : H '' P = ⋃ s ∈ T', convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))))
    {N : ℕ} {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hg : HasPiecesOn N g (frontier P)) (hgH : EqOn g H (frontier P))
    (S : CompleteStructure ↥(univ \ boundary 3 P : Set P)) (hS : S.volume < ⊤) :
    let D : ℕ := iteratedExp 40 (T.card + T'.card + N + 10)
    let incl : C(↥(univ \ boundary 3 P : Set P), P) := ⟨Subtype.val, continuous_subtype_val⟩
    ∃ (k : ℕ) (C : CuspSystem S k) (q₀ : UpperHalfSpace)
      (E : Fin k ≃ ConnectedComponents ↥(boundary 3 P))
      (j : C(P, ↥(univ \ boundary 3 P : Set P)))
      (x : P → UpperHalfSpace) (x' : ↥(H '' P) → UpperHalfSpace)
      (b : ∀ i, BoundaryPart (M := ↥P) (E i)) (d : Fin k → S.Γ),
      S.Γ ≤ orientationPreserving ∧ IsEmbedding j ∧
      (∀ U : Set P, IsOpen U → U ⊆ univ \ boundary 3 P → IsOpen (j '' U)) ∧
      (∀ p ∉ cuspRegion S C.g 1, p ∈ j '' (univ \ boundary 3 P)) ∧
      (∀ y ∈ boundary 3 P, j y ∈ cuspRegion S C.g 1) ∧
      (ContinuousMap.id P).Homotopic (incl.comp j) ∧
      (ContinuousMap.id ↥(univ \ boundary 3 P : Set P)).Homotopic (j.comp incl) ∧
      (∀ v, S.proj (x v) = j v) ∧ (∀ v, S.proj (x' v) = j ((H.image P).symm v)) ∧
      (∀ s ∈ T, ∀ (u v : P) (γ : Path u v),
        (∀ t, (γ t).1 ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3)))) →
        ∃ e : S.Γ, (∃ G : Path (x u) (e.1 (x v)), ∀ t, S.proj (G t) = j (γ t)) ∧
          dist (e.1 q₀) q₀ ≤ D) ∧
      (∀ s ∈ T', ∀ (u v : ↥(H '' P)) (γ : Path u v),
        (∀ t, (γ t).1 ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3)))) →
        ∃ e : S.Γ, (∃ G : Path (x' u) (e.1 (x' v)),
            ∀ t, S.proj (G t) = j ((H.image P).symm (γ t))) ∧
          dist (e.1 q₀) q₀ ≤ D) ∧
      (∀ i, ∃ s ∈ T, (b i).1.1.1 ∈ s) ∧
      (∀ i, ∃ γ₀ γ₁ : Path (b i) (b i),
        LiftsTo S (γ₀.map (j.comp (boundaryPartIncl (E i))).continuous)
          (x (boundaryPartIncl (E i) (b i))) (C.m i).1 ∧
        LiftsTo S (γ₁.map (j.comp (boundaryPartIncl (E i))).continuous)
          (x (boundaryPartIncl (E i) (b i))) (C.l i).1) ∧
      (∀ i, x' (H.image P (boundaryPartIncl (E i) (b i))) =
        (d i).1 (x (boundaryPartIncl (E i) (b i)))) ∧
      (∀ i, ∃ g₀ ∈ labels (distanceForm S.Γ q₀) (cuspVector (C.g i)),
        dist (g₀.1 q₀) q₀ ≤ D) ∧
      (∀ i, ∃ p q : ℤ, dist ((d i * (C.m i ^ p * C.l i ^ q)).1 q₀) q₀ ≤ D) ∧
      ∀ M : ℕ, ∃ F : Finset S.Γ, F.card ≤ iteratedExp 3 (D + M + 10) ∧
        ∀ γ : S.Γ, dist (γ.1 q₀) q₀ ≤ M → γ ∈ F := by
  classical
  intro D incl
  have hcpt : IsCompact P :=
    hP ▸ T.finite_toSet.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull ℝ
  have : CompactSpace P := isCompact_iff_compactSpace.1 hcpt
  obtain ⟨j₀, -, -, -, -, hj₀, hj₀'⟩ :=
    exists_interiorPush_around hM (isCompact_empty (X := ↥(univ \ boundary 3 P : Set P)))
  obtain ⟨k, gc, h, m, l, τ, i₀, w₀, E, x₀, x₀', b, d, hD, hor, -, hx, hx', hedge, hedge', hbv,
    hloop, hd, hlab, -, hshift, hcount⟩ :=
    exists_piece_transport H hM hc hT hint hP hfr htor hT' hint' hP' hg hgH S hS j₀ hj₀ hj₀'
  obtain ⟨C, hCg, -, -, hCm, hCl⟩ := exists_cuspSystem_of_isCuspData hD hor
  have hm : ∀ i, (otherGroupEquiv S.Γ).symm (m i) = C.m i := fun i => by
    rw [← hCm i, MulEquiv.symm_apply_apply]
  have hl : ∀ i, (otherGroupEquiv S.Γ).symm (l i) = C.l i := fun i => by
    rw [← hCl i, MulEquiv.symm_apply_apply]
  -- the compact part
  obtain ⟨K₀, hK₀, hcov⟩ := C.cover
  obtain ⟨j, hemb, hK, hbd, hopen, hj, hj'⟩ :=
    exists_interiorPush_around hM (hK₀.image S.proj_continuous)
  have hcore : ∀ p ∉ cuspRegion S C.g 1, p ∈ S.proj '' K₀ := fun p hp => by
    obtain ⟨r, rfl⟩ := S.proj_surj p
    obtain ⟨γ, hγ, h | h⟩ := hcov r
    · exact ⟨γ r, h, S.proj_apply_of_mem hγ r⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact absurd (show S.proj r ∈ cuspRegion S C.g 1 from
        mem_iUnion.2 ⟨i, γ r, hi, S.proj_apply_of_mem hγ r⟩) hp
  -- both pushes are homotopic
  obtain ⟨F⟩ : j₀.Homotopic j := by
    have h1 : j.Homotopic ((j.comp incl).comp j₀) := by
      rw [ContinuousMap.comp_assoc]
      conv_lhs => rw [← ContinuousMap.comp_id j]
      exact (ContinuousMap.Homotopic.refl j).comp hj₀
    refine (h1.trans ?_).symm
    conv_rhs => rw [← ContinuousMap.id_comp j₀]
    exact hj'.symm.comp (ContinuousMap.Homotopic.refl j₀)
  let Hs : C(↥(H '' P), P) := ⟨(H.image P).symm, (H.image P).symm.continuous⟩
  obtain ⟨x, hx₁, hV, hmove⟩ := exists_shifted_lifts F x₀ hx
  obtain ⟨x', hx₁', hV', hmove'⟩ := exists_shifted_lifts
    (S := S) (f := j₀.comp Hs) (f' := j.comp Hs) (F.comp (ContinuousMap.Homotopy.refl Hs)) x₀' hx'
  have hloop' : ∀ i (γ : Path (b i) (b i)) (e : S.Γ),
      LiftsTo S (γ.map (j₀.comp (boundaryPartIncl (E i))).continuous)
        (x₀ (boundaryPartIncl (E i) (b i))) e.1 →
      LiftsTo S (γ.map (j.comp (boundaryPartIncl (E i))).continuous)
        (x (boundaryPartIncl (E i) (b i))) e.1 := fun i γ e he =>
    hmove _ _ (γ.map (boundaryPartIncl (E i)).continuous) e he
  refine ⟨k, C, _, E, j, x, x', b, d, hor, hemb.isEmbedding, hopen,
    fun p hp => hK (hcore p hp),
    fun y hy => by_contra fun h =>
      disjoint_left.1 hbd (hcore _ h) (mem_image_of_mem j hy),
    hj, hj', hx₁, hx₁', fun s hs u v γ hγ => ?_, fun s hs u v γ hγ => ?_, hbv, fun i => ?_,
    fun i => ?_, fun i => ?_, fun i => ?_, hcount⟩
  · obtain ⟨e, hG, he⟩ := hedge s hs u v γ hγ
    exact ⟨e, hmove u v γ e hG, he⟩
  · obtain ⟨e, hG, he⟩ := hedge' s hs u v γ hγ
    exact ⟨e, hmove' u v γ e hG, he⟩
  · obtain ⟨γ₀, γ₁, -, h₀, h₁⟩ := hloop i
    exact ⟨γ₀, γ₁, hm i ▸ hloop' i γ₀ _ h₀, hl i ▸ hloop' i γ₁ _ h₁⟩
  · obtain ⟨V, hVp⟩ := hV (boundaryPartIncl (E i) (b i))
    obtain ⟨V', hVp'⟩ := hV' (H.image P (boundaryPartIncl (E i) (b i)))
    refine apply_eq_of_tracks V V' (fun s => ?_) (hd i)
    rw [hVp, hVp']
    exact congrArg (fun y => F (s, y)) ((H.image P).symm_apply_apply _).symm
  · obtain ⟨g₀, hg₀, hg₀D⟩ := hlab i
    exact ⟨g₀, hCg ▸ hg₀, hg₀D⟩
  · obtain ⟨p, q, hpq⟩ := hshift i
    refine ⟨p, q, ?_⟩
    rwa [map_mul, map_zpow, map_zpow, hm, hl] at hpq

end LowDimensionalTopology.Tower

end
