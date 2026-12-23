/-
The peripheral elements of both sides of a piece.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.PieceBoundary
import Canon.Diagram.MoveBound.Proofs.Tower.PieceSide
import Canon.Diagram.MoveBound.Proofs.Tower.PieceTransportLemmas

/-!
# The peripheral elements of both sides of a piece

On a boundary torus of a piece two loops at a vertex generate the group of the torus, and their
elements are short words of the piece; a bounded map of the frontier that is the restriction of a
homeomorphism makes their conjugates by the element between the two lifts of the vertex short words
of the image.

## Main results

* `LowDimensionalTopology.Tower.exists_periphery`
-/

noncomputable section

open Set Topology TopManifold Hyperbolic Hyperbolic.CompleteStructure
open scoped unitInterval

namespace LowDimensionalTopology.Tower

/-- A homeomorphism carries generators of the fundamental group to generators. -/
theorem mem_closure_map_of_generators {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {x : X} {γ : Fin 2 → Path x x}
    (h : ∀ z : FundamentalGroup X x, z ∈ Subgroup.closure
      ({FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ 0)),
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ 1))} : Set _))
    (z : FundamentalGroup Y (e x)) : z ∈ Subgroup.closure
      ({FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((γ 0).map e.continuous)),
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((γ 1).map e.continuous))} :
        Set _) := by
  obtain ⟨z, rfl⟩ := (FundamentalGroup.map_homeomorph_bijective e x).2 z
  have hz := Subgroup.mem_map_of_mem (FundamentalGroup.map (e : C(X, Y)) x) (h z)
  rwa [MonoidHom.map_closure, image_pair] at hz

/-- **The periphery of a piece.** -/
theorem exists_periphery {P : Set (EuclideanSpace ℝ (Fin 3))}
    (H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3))
    (hM : IsTopologicalManifold 3 P) (hcl : IsClosed P)
    {T T' : Finset (Finset (EuclideanSpace ℝ (Fin 3)))}
    (hT : ∀ s ∈ T, s.Nonempty ∧ s.card ≤ 4 ∧
      AffineIndependent ℝ ((↑) : s → EuclideanSpace ℝ (Fin 3)))
    (hint : ∀ s ∈ T, ∀ u ∈ T, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) ∩
      convexHull ℝ (u : Set _) ⊆ convexHull ℝ ((s : Set (EuclideanSpace ℝ (Fin 3))) ∩ u))
    (hfr : ∀ x ∈ frontier P, ∃ s ∈ T, convexHull ℝ (s : Set _) ⊆ frontier P ∧
      x ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))))
    (htor : ∀ x ∈ frontier P, Nonempty (connectedComponentIn (frontier P) x ≃ₜ Circle × Circle))
    (hP' : H '' P = ⋃ s ∈ T', convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))))
    {N : ℕ} {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hg : HasPiecesOn N g (frontier P)) (hgH : EqOn g H (frontier P))
    {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} (j : C(P, X))
    {n n' : ℕ} {a : P} {a' : ↥(H '' P)} {φ : FreeGroup (Fin n) →* FundamentalGroup P a}
    {φ' : FreeGroup (Fin n') →* FundamentalGroup ↥(H '' P) a'}
    {p : ∀ v : P, Path a v} {p' : ∀ v : ↥(H '' P), Path a' v}
    {ψ : FreeGroup (Fin n) →* otherGroup S.Γ} {ψ' : FreeGroup (Fin n') →* otherGroup S.Γ}
    {x : P → UpperHalfSpace} {x' : ↥(H '' P) → UpperHalfSpace}
    (hx : ∀ v, S.proj (x v) = j v) (hx' : ∀ v, S.proj (x' v) = j ((H.image P).symm v))
    (hp : ∀ s ∈ T, ∀ (u v : P) (γ : Path u v),
      (∀ t, (γ t).1 ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3)))) →
      ∃ w, w.toWord.length ≤ 3 * 2 ^ ((4 * T.card + 10) ^ 4) ∧ φ w = FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (((p u).trans γ).trans (p v).symm)))
    (hp' : ∀ s ∈ T', ∀ (u v : ↥(H '' P)) (γ : Path u v),
      (∀ t, (γ t).1 ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3)))) →
      ∃ w, w.toWord.length ≤ 3 * 2 ^ ((4 * T'.card + 10) ^ 4) ∧ φ' w = FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (((p' u).trans γ).trans (p' v).symm)))
    (hW : ∀ (u v : P) (γ : Path u v) (w : FreeGroup (Fin n)),
      φ w = FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (((p u).trans γ).trans (p v).symm)) →
      ∃ d : S.Γ, (∃ G : Path (x u) (d.1 (x v)), ∀ s, S.proj (G s) = j (γ s)) ∧
        otherGroupEquiv S.Γ d = ψ w⁻¹)
    (hW' : ∀ (u v : ↥(H '' P)) (γ : Path u v) (w : FreeGroup (Fin n')),
      φ' w = FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (((p' u).trans γ).trans (p' v).symm)) →
      ∃ d : S.Γ, (∃ G : Path (x' u) (d.1 (x' v)),
          ∀ s, S.proj (G s) = j ((H.image P).symm (γ s))) ∧
        otherGroupEquiv S.Γ d = ψ' w⁻¹)
    (c : ConnectedComponents ↥(boundary 3 P)) :
    ∃ (b : BoundaryPart c) (γ : Fin 2 → Path b b) (δ : S.Γ) (γe : Fin 2 → S.Γ)
      (μ : Fin 2 → FreeGroup (Fin n)) (μ' : Fin 2 → FreeGroup (Fin n')),
      (∃ s ∈ T, b.1.1.1 ∈ s) ∧
      (∀ z : FundamentalGroup (BoundaryPart c) b, z ∈ Subgroup.closure
        ({FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ 0)),
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ 1))} : Set _)) ∧
      (∀ i, LiftsTo S ((γ i).map (j.comp (boundaryPartIncl c)).continuous)
        (x (boundaryPartIncl c b)) (γe i).1) ∧
      x' (H.image P (boundaryPartIncl c b)) = δ.1 (x (boundaryPartIncl c b)) ∧
      (∀ i, ψ (μ i) = otherGroupEquiv S.Γ (γe i)) ∧
      (∀ i, ψ' (μ' i) = otherGroupEquiv S.Γ (δ * γe i * δ⁻¹)) ∧
      ∀ i, (μ i).toWord.length ≤ wordBound T.card T'.card N ∧
        (μ' i).toWord.length ≤ wordBound T.card T'.card N := by
  obtain ⟨Tc, U, e, hTc, hU, hUF, he, ⟨tor⟩, v, hv⟩ :=
    exists_boundary_complex hM hcl hfr htor c
  have hintc : ∀ s ∈ Tc, ∀ u ∈ Tc, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) ∩
      convexHull ℝ (u : Set _) ⊆ convexHull ℝ ((s : Set (EuclideanSpace ℝ (Fin 3))) ∩ u) :=
    fun s hs u hu => hint s (hTc hs) u (hTc hu)
  obtain ⟨γ, hgen, hshort⟩ :=
    exists_torus_generators (fun s hs => hT s (hTc hs)) hintc hU tor hv
  let f : C(U, P) := ⟨inclusion (hUF.trans hcl.frontier_subset), continuous_inclusion _⟩
  let f' : C(U, ↥(H '' P)) := (⟨H.image P, (H.image P).continuous⟩ : C(P, ↥(H '' P))).comp f
  -- the edges of the torus are short on both sides
  have hedge : ∀ s ∈ Tc, ∀ u w : U, u.1 ∈ s → w.1 ∈ s → ∀ δ : Path u w,
      (∀ t, (δ t).1 ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3)))) →
      ∃ z, z.toWord.length ≤ 3 * 2 ^ ((4 * T.card + 10) ^ 4) ∧ φ z = FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk
          (((p (f u)).trans (δ.map f.continuous)).trans (p (f w)).symm)) :=
    fun s hs u w _ _ δ hδ => hp s (hTc hs) _ _ (δ.map f.continuous) hδ
  have hedge' : ∀ s ∈ Tc, ∀ u w : U, u.1 ∈ s → w.1 ∈ s → ∀ δ : Path u w,
      (∀ t, (δ t).1 ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3)))) →
      ∃ z, z.toWord.length ≤ partBound N T'.card * (3 * 2 ^ ((4 * T'.card + 10) ^ 4)) ∧
        φ' z = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          (((p' (f' u)).trans (δ.map f'.continuous)).trans (p' (f' w)).symm)) := by
    intro s hs u w hu hw δ hδ
    obtain ⟨sg, hsg⟩ := exists_segment_path hU hs u w (subset_convexHull ℝ _ hu)
      (subset_convexHull ℝ _ hw)
    have hsgs : ∀ t, (sg t).1 ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) := fun t =>
      (hsg t).symm ▸ (convex_convexHull ℝ _).lineMap_mem (subset_convexHull ℝ _ hu)
        (subset_convexHull ℝ _ hw) t.2
    let A : ℝ →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) := AffineMap.lineMap u.1 w.1
    have hAF : MapsTo A (Icc 0 1) (frontier P) := fun t ht => hUF (hull_subset hU hs
      ((convex_convexHull ℝ _).lineMap_mem (subset_convexHull ℝ _ hu)
        (subset_convexHull ℝ _ hw) ht))
    have hpieces : HasPiecesOn N (H ∘ A) (Icc 0 1) :=
      (((hg.comp (hasPiecesOn_affine A (Icc 0 1)) hAF).mono (Nat.mul_one N).le)).congr
        fun t ht => hgH (hAF ht)
    obtain ⟨z, hz, hzφ⟩ := exists_word_of_pieces hP' φ' p' hp' (sg.map f'.continuous)
      (H.continuous.comp A.continuous_of_finiteDimensional).continuousOn hpieces fun t => by
        show H (sg t).1 = H (A t)
        rw [hsg t]
    refine ⟨z, hz, hzφ.trans (congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2 ?_))⟩
    exact Path.Homotopic.hcomp (Path.Homotopic.hcomp (Path.Homotopic.refl _)
      ((homotopic_of_mem_hull hU hs hsgs hδ).map f')) (Path.Homotopic.refl _)
  -- the element between the lifts
  obtain ⟨δ, hδ, hδx⟩ := S.proj_eq_iff_exists_mem.1
    ((hx (f v)).trans ((congrArg j ((H.image P).symm_apply_apply (f v))).symm.trans
      (hx' (f' v)).symm))
  have hb : boundaryPartIncl c (e.symm v) = f v :=
    Subtype.ext ((he _).symm.trans (congrArg Subtype.val (e.apply_symm_apply v)))
  have key : ∀ i, ∃ (d : S.Γ) (μ : FreeGroup (Fin n)) (μ' : FreeGroup (Fin n')),
      LiftsTo S (((γ i).map e.symm.continuous).map (j.comp (boundaryPartIncl c)).continuous)
        (x (f v)) d.1 ∧
      ψ μ = otherGroupEquiv S.Γ d ∧ ψ' μ' = otherGroupEquiv S.Γ (⟨δ, hδ⟩ * d * ⟨δ, hδ⟩⁻¹) ∧
      μ.toWord.length ≤ wordBound T.card T'.card N ∧
      μ'.toWord.length ≤ wordBound T.card T'.card N := fun i => by
    have hK : 2 ^ ((4 * Tc.card + 10) ^ 4) ≤ 2 ^ ((4 * T.card + 10) ^ 4) := by
      have := Finset.card_le_card hTc
      gcongr; omega
    obtain ⟨w, hw, hwφ⟩ := hshort f (fun u => p (f u)) φ hedge i
    obtain ⟨w', hw', hwφ'⟩ := hshort f' (fun u => p' (f' u)) φ' hedge' i
    obtain ⟨d, hd, hdψ⟩ := hW _ _ _ w hwφ
    obtain ⟨d', hd', hdψ'⟩ := hW' _ _ _ w' hwφ'
    have hloop : LiftsTo S (((γ i).map e.symm.continuous).map
        (j.comp (boundaryPartIncl c)).continuous) (x (f v)) d.1 := by
      refine LiftsTo.of_apply_eq (x := j (f v)) (ℓ := ((γ i).map f.continuous).map j.continuous)
        hd fun s => ?_
      show j (f (γ i s)) = j (boundaryPartIncl c (e.symm (γ i s)))
      exact congrArg j (Subtype.ext
        ((congrArg Subtype.val (e.apply_symm_apply _)).symm.trans (he _)))
    have hd'' : LiftsTo S (((γ i).map f.continuous).map j.continuous) (x' (f' v)) d'.1 :=
      LiftsTo.of_apply_eq
        (ℓ := ((γ i).map f'.continuous).map (j.continuous.comp (H.image P).symm.continuous)) hd'
        fun s => congrArg j ((H.image P).symm_apply_apply _)
    have heq : d' = ⟨δ, hδ⟩ * d * ⟨δ, hδ⟩⁻¹ := by
      have hc : LiftsTo S (((γ i).map f.continuous).map j.continuous) (x' (f' v))
          (δ * d.1 * δ⁻¹) := hδx ▸ LiftsTo.apply (S := S) hd hδ
      exact Subtype.ext (hd''.eq hc d'.2 (⟨δ, hδ⟩ * d * ⟨δ, hδ⟩⁻¹ : S.Γ).2)
    refine ⟨d, w⁻¹, w'⁻¹, hloop, hdψ.symm, heq ▸ hdψ'.symm,
      (FreeGroup.norm_inv_eq (x := w)).trans_le (hw.trans ?_),
      (FreeGroup.norm_inv_eq (x := w')).trans_le (hw'.trans ?_)⟩
    · exact le_trans (Nat.mul_le_mul hK (Nat.le_add_right _ _)) (Nat.le_add_right _ _)
    · exact le_trans (Nat.mul_le_mul hK (Nat.le_add_left _ _)) (Nat.le_add_right _ _)
  choose d μ μ' hd hμ hμ' hlen hlen' using key
  refine ⟨e.symm v, fun i => (γ i).map e.symm.continuous, ⟨δ, hδ⟩, d, μ, μ', ?_,
    mem_closure_map_of_generators e.symm hgen, fun i => hb ▸ hd i, ?_, hμ, hμ',
    fun i => ⟨hlen i, hlen' i⟩⟩
  · obtain ⟨s, hs, hvs⟩ := hv
    refine ⟨s, hTc hs, ?_⟩
    rwa [← he, e.apply_symm_apply]
  · rw [hb]
    exact hδx.symm

end LowDimensionalTopology.Tower

end
