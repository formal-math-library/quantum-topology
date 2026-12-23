/-
Pieces listed anew along a triangulation of their frontier.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.FittedList
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.PieceEquivalence
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.PlacedWeights
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.WalkEquivalence
import Canon.Lemmas.LowDimensionalTopology.MoveBound.TowerArith
import Canon.Lemmas.LowDimensionalTopology.Tower.Retrack
import Canon.Lemmas.LowDimensionalTopology.Tower.TrackSquares

/-!
# Relisted pieces

A piece placed by a list has a map of labels to a target, an equivalence of edge path groupoids,
and a map of the frontier that is affine on the triangles of a triangulation, with tracks from
vertices of the carriers of their corners.  A list fitted to the old members and to the triangles
gives a piece pulled from the target: the new labels map into the old complex, and on the frontier
they are moved along the tracks.

## Main results

* `LowDimensionalTopology.Tower.exists_relisted_piece`: the piece pulled from the target.

This file contains auxiliary lemmas only.
-/

open Set Function NormalSurfaces Manifold3 Diagram
open NormalSurfaces.Conjugacy (faceSet mem_faceSet faceSet_subset convex_faceSet)

noncomputable section

namespace LowDimensionalTopology.Tower

open scoped Classical in
/-- **A piece listed anew**: pulled from the target. -/
theorem exists_relisted_piece {w : ℕ} {dZ d : ℕ × List (List ℕ)}
    {X : Set (EuclideanSpace ℝ (Fin 3))}
    {g : EuclideanSpace ℝ (Fin 3) → Fin (dZ.1 + 1) → ℝ}
    {P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)}
    {f : Fin (d.1 + 1) → Fin (dZ.1 + 1)}
    {π : Fin (d.1 + 1) → Fin (d.1 + 1) → List (Fin (dZ.1 + 1))}
    (hd : IsTetrahedronList d) (hlen : (tetraList d).length ≤ w)
    (hinj : InjOn P (tetrahedraSpace d)) (himage : P '' tetrahedraSpace d = X)
    (hpoly : IsPolyhedronWith w X) (hreg : X ⊆ closure (interior X))
    (hman : TopManifold.IsTopologicalManifold 3 X) (hirr : Manifold3.IsIrreducible X)
    (hg : HasPiecesOn w g (frontier X)) (hgc : ContinuousOn g (frontier X))
    (hbij : BijOn g (frontier X) (edgeSet (tetrahedraSpace dZ)))
    (hπ : IsWalkMap (listFace d) (listFace dZ) w w f π)
    (hnull : ∀ (a : Fin (d.1 + 1)) (l : List (Fin (d.1 + 1))),
      (a :: l).IsChain (fun x y => listFace d x x y) → (a :: l).getLast? = some a →
      IsNullPath dZ (walkImage f π (a :: l)) → IsNullPath d (a :: l))
    (hlift : ∀ (a b : Fin (d.1 + 1)) (v : List (Fin (dZ.1 + 1))),
      (a : ℕ) ∈ d.2.flatten → (b : ℕ) ∈ d.2.flatten →
      (f a :: v).IsChain (fun x y => listFace dZ x x y) → (f a :: v).getLast? = some (f b) →
      ∃ l, (a :: l).IsChain (fun x y => listFace d x x y) ∧ (a :: l).getLast? = some b ∧
        ∃ n, MovesWithin (listFace dZ) n (walkImage f π (a :: l)) (f a :: v))
    (hto : ∀ z : Fin (dZ.1 + 1), (z : ℕ) ∈ dZ.2.flatten →
      ∃ (a : Fin (d.1 + 1)) (v : List (Fin (dZ.1 + 1))), (a : ℕ) ∈ d.2.flatten ∧
        (f a :: v).IsChain (fun x y => listFace dZ x x y) ∧ (f a :: v).getLast? = some z)
    (T : Finset (Finset (Fin (d.1 + 1) → ℝ))) (hT : T.card ≤ w)
    (κ : (Fin (d.1 + 1) → ℝ) → Fin (dZ.1 + 1)) (a : (Fin (d.1 + 1) → ℝ) → Fin (d.1 + 1))
    (τ : (Fin (d.1 + 1) → ℝ) → List (Fin (dZ.1 + 1)))
    (hcover : P '' (⋃ t ∈ T, convexHull ℝ (t : Set (Fin (d.1 + 1) → ℝ))) = frontier X)
    (hind : ∀ t ∈ T, t.card ≤ 3 ∧ AffineIndependent ℝ ((↑) : t → Fin (d.1 + 1) → ℝ))
    (hspace : ∀ t ∈ T, convexHull ℝ (t : Set (Fin (d.1 + 1) → ℝ)) ⊆ tetrahedraSpace d)
    (haff : ∀ t ∈ T, ∃ A : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] (Fin (dZ.1 + 1) → ℝ),
      EqOn g A (P '' convexHull ℝ (t : Set (Fin (d.1 + 1) → ℝ))))
    (hτ : ∀ t ∈ T, ∀ z ∈ t, z (a z) ≠ 0 ∧ g (P z) (κ z) ≠ 0 ∧
      IsTrack (listFace dZ) w (τ z) (κ z) (f (a z)))
    (hsquare : ∀ t ∈ T, ∀ t' ∈ T, ∀ z ∈ t, ∀ z' ∈ t',
      (∃ v ∈ convexHull ℝ (t : Set (Fin (d.1 + 1) → ℝ)),
        v ∈ convexHull ℝ (t' : Set (Fin (d.1 + 1) → ℝ)) ∧
        (z' ∈ t ∨ v ∉ convexHull ℝ ((t : Set (Fin (d.1 + 1) → ℝ)) \ {z}) ∧
          v ∉ convexHull ℝ ((t' : Set (Fin (d.1 + 1) → ℝ)) \ {z'}))) →
      MovesWithin (listFace dZ) w (τ z ++ (π (a z) (a z') ++ (τ z').reverse)) [κ z, κ z']) :
    ∃ d' P' f' π', IsPulledPiece (iteratedExp 32 (w + 10)) dZ X g d' P' f' π' := by
  -- the fitted list
  let 𝒮 := (tetraList d).toFinset.image (placedPoints P) ∪ T.image (Finset.image P)
  have hpts : ∀ m, placedPoints P (sortLabels d.1 m) = placedPoints P m := fun m => by
    ext x
    simp [placedPoints, mem_sortLabels, Nat.lt_succ_iff.1 (Fin.isLt _)]
  have h𝒮card : 𝒮.card ≤ 2 * w := by
    refine (Finset.card_union_le _ _).trans ?_
    have h1 := (Finset.card_image_le (s := (tetraList d).toFinset) (f := placedPoints P)).trans
      (List.toFinset_card_le _)
    have h2 := Finset.card_image_le (s := T) (f := Finset.image P)
    omega
  have h𝒮 : ∀ S ∈ 𝒮, S.card ≤ 4 := fun S hS => by
    rcases Finset.mem_union.1 hS with h | h
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 h
      obtain ⟨m, hm, rfl⟩ := mem_tetraList.1 (List.mem_toFinset.1 hk)
      rw [hpts]
      exact (card_placedPoints_le P m).trans (hd m hm).1.le
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 h
      exact Finset.card_image_le.trans ((hind t ht).1.trans (by omega))
  obtain ⟨e, Q, he, helen, helab, hQ, hQX, hQfr, hfit⟩ := exists_fitted_list hpoly hreg 𝒮 h𝒮card h𝒮
  -- the change of weights
  have hmember : ∀ l ∈ e.2, ∃ m ∈ d.2, ∀ u ∈ faceSet e.1 l, Q u ∈ P '' faceSet d.1 m := by
    intro l hl
    let s := Finset.univ.filter fun i : Fin (e.1 + 1) => (i : ℕ) ∈ l
    have hs : (s.card : ℝ) ≠ 0 := by
      obtain ⟨h4, -, hle⟩ := he l hl
      obtain ⟨v, r, rfl⟩ : ∃ v r, l = v :: r := by
        cases l with
        | nil => simp at h4
        | cons v r => exact ⟨v, r, rfl⟩
      exact Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem (a := ⟨v, Nat.lt_succ_of_le
        (hle v (by simp)).2⟩) (Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp⟩))
    let c₀ : Fin (e.1 + 1) → ℝ := fun i => if i ∈ s then (s.card : ℝ)⁻¹ else 0
    have hc₀ : c₀ ∈ faceSet e.1 l := mem_faceSet.2
      ⟨⟨fun i => by simp only [c₀]; split_ifs <;> positivity,
        by simp [c₀, Finset.sum_ite_mem, hs]⟩, fun i hi => if_neg (by simpa [s] using hi)⟩
    have hc₀e := faceSet_subset hl (List.Subset.refl l) hc₀
    obtain ⟨y, hy, hye⟩ := (himage.trans hQX.symm).symm.subset (mem_image_of_mem Q hc₀e)
    obtain ⟨m, hm, hym⟩ := Conjugacy.mem_tetrahedraSpace.1 hy
    refine ⟨m, hm, fun u hu => ?_⟩
    rw [image_faceSet_eq, ← hpts]
    refine hfit _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (List.mem_toFinset.2
      (mem_tetraList.2 ⟨m, hm, rfl⟩)))) c₀ hc₀e u (faceSet_subset hl (List.Subset.refl l) hu)
      (fun i hi => (mem_faceSet.1 hu).2 i fun hil => ?_) ?_
    · simp [c₀, s, hil] at hi
      exact hs (by simpa [s] using hi)
    · rw [hpts, ← image_faceSet_eq]
      exact ⟨y, mem_faceSet.2 hym, hye⟩
  obtain ⟨Φ, Ψ, hΨ, hΦ, hΦm⟩ := exists_weightsMap hinj hQ (hQX.trans himage.symm) hmember
  let y : Fin (e.1 + 1) → Fin (d.1 + 1) → ℝ := fun i => Φ (Pi.single i 1)
  have hsum : ∀ u, Φ u = ∑ i, u i • y i := fun u => by
    conv_lhs => rw [pi_eq_sum_univ' u]
    simp [y]
  have hsingle : ∀ u ∈ tetrahedraSpace e, ∀ i, u i ≠ 0 →
      (Pi.single i 1 : Fin (e.1 + 1) → ℝ) ∈ tetrahedraSpace e := fun u hu i hi => by
    obtain ⟨l, hl, _, hz⟩ := Conjugacy.mem_tetrahedraSpace.1 hu
    exact faceSet_subset hl (List.Subset.refl l)
      (single_mem_faceSet (not_not.1 fun h => hi (hz i h)))
  have hnonneg : ∀ u ∈ tetrahedraSpace e, ∀ i j, 0 ≤ u i * y i j := fun u hu i j => by
    by_cases hi : u i = 0
    · simp [hi]
    · exact mul_nonneg ((Conjugacy.mem_tetrahedraSpace.1 hu).choose_spec.2.1.1 i)
        ((Conjugacy.mem_tetrahedraSpace.1 (hΦ _ (hsingle u hu i hi)).1).choose_spec.2.1.1 j)
  have hsupp : ∀ u ∈ tetrahedraSpace e, ∀ i, u i ≠ 0 → ∀ j, y i j ≠ 0 → Φ u j ≠ 0 := by
    intro u hu i hi j hj
    rw [hsum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact (Finset.sum_pos' (fun k _ => hnonneg u hu k j) ⟨i, Finset.mem_univ i,
      (hnonneg u hu i j).lt_of_ne (mul_ne_zero hi hj).symm⟩).ne'
  let σ : Fin (e.1 + 1) → Fin (d.1 + 1) := fun i =>
    if h : ∃ j, y i j ≠ 0 then h.choose else 0
  have hσ : ∀ u ∈ tetrahedraSpace e, ∀ i, u i ≠ 0 → y i (σ i) ≠ 0 := fun u hu i hi => by
    have hex : ∃ j, y i j ≠ 0 := by
      by_contra! h
      simpa [y, funext h] using
        (Conjugacy.mem_tetrahedraSpace.1 (hΦ _ (hsingle u hu i hi)).1).choose_spec.2.1.2
    simp only [σ, dif_pos hex]
    exact hex.choose_spec
  have hσΦ : ∀ u ∈ tetrahedraSpace e, ∀ i, u i ≠ 0 → Φ u (σ i) ≠ 0 := fun u hu i hi =>
    hsupp u hu i hi _ (hσ u hu i hi)
  -- the map of labels into the old complex
  obtain ⟨hwσ, hσnull, hσlift, hσto⟩ := exists_walkMap_of_homotopic (d := e) (dY := d)
    (Ψ : C(tetrahedraSpace e, tetrahedraSpace d)) Ψ (ContinuousMap.Homotopic.refl _)
    (fun l hl => (hΦm l hl).imp fun m ⟨hm, h⟩ => ⟨hm, fun u hu j hj => by
      rw [show ((Ψ : C(tetrahedraSpace e, tetrahedraSpace d)) u).1 = Φ u.1 from hΨ u]
      exact (mem_faceSet.1 (h u.1 (mem_faceSet.2
        ⟨(Conjugacy.mem_tetrahedraSpace.1 u.2).choose_spec.2.1, hu⟩))).2 j hj⟩) σ
    fun u i hi => by
      rw [show ((Ψ : C(tetrahedraSpace e, tetrahedraSpace d)) u).1 = Φ u.1 from hΨ u]
      exact hσΦ u.1 u.2 i hi
  have hσface : ∀ i j k, listFace e i j k → listFace d (σ i) (σ j) (σ k) := by
    rintro i j k ⟨l, hl, hi, hj, hk⟩
    obtain ⟨m, hm, h⟩ := hΦm l hl
    have key : ∀ b : Fin (e.1 + 1), (b : ℕ) ∈ l → (σ b : ℕ) ∈ m := fun b hb => by
      by_contra hn
      exact hσ _ (faceSet_subset hl (List.Subset.refl l) (single_mem_faceSet hb)) b (by simp)
        ((mem_faceSet.1 (h _ (single_mem_faceSet hb))).2 _ hn)
    exact ⟨m, hm, key i hi, key j hj, key k hk⟩
  have h₁ := hπ.precomp hσface
  -- the frontier
  have hgnonneg : ∀ x ∈ frontier X, ∀ k, 0 ≤ g x k := fun x hx =>
    (Conjugacy.mem_tetrahedraSpace.1 (edgeSet_subset _ (hbij.mapsTo hx))).choose_spec.2.1.1
  have hPt : ∀ t ∈ T, ∀ z ∈ convexHull ℝ (t : Set (Fin (d.1 + 1) → ℝ)), P z ∈ frontier X :=
    fun t ht z hz => hcover ▸ mem_image_of_mem _ (mem_iUnion₂.2 ⟨t, ht, hz⟩)
  have htri : ∀ u ∈ tetrahedraSpace e, Q u ∈ frontier X →
      ∃ t ∈ T, ∀ i, u i ≠ 0 → y i ∈ convexHull ℝ (t : Set (Fin (d.1 + 1) → ℝ)) := by
    intro u hu hfr
    rw [← hcover] at hfr
    obtain ⟨z, hz, hzu⟩ := hfr
    obtain ⟨t, ht, hzt⟩ := mem_iUnion₂.1 hz
    refine ⟨t, ht, fun i hi => ?_⟩
    have h := hfit _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht)) u hu
      (Pi.single i 1) (hsingle u hu i hi) (fun j hj => Pi.single_eq_of_ne
        (fun h : j = i => hi (h ▸ hj)) _)
    rw [Finset.coe_image, ← LinearMap.image_convexHull] at h
    obtain ⟨z', hz', hz'e⟩ := h ⟨z, hzt, hzu⟩
    exact (hinj (hspace t ht hz') (hΦ _ (hsingle u hu i hi)).1
      (hz'e.trans (hΦ _ (hsingle u hu i hi)).2.symm) : z' = y i) ▸ hz'
  have hPy : ∀ u ∈ tetrahedraSpace e, ∀ i, u i ≠ 0 → P (y i) = Q (Pi.single i 1) :=
    fun u hu i hi => (hΦ _ (hsingle u hu i hi)).2
  have hlinear : ∀ u ∈ tetrahedraSpace e, Q u ∈ frontier X →
      g (Q u) = ∑ i, u i • g (Q (Pi.single i 1)) := by
    intro u hu hfr
    obtain ⟨t, ht, hyt⟩ := htri u hu hfr
    obtain ⟨A, hA⟩ := haff t ht
    have hu1 := (Conjugacy.mem_tetrahedraSpace.1 hu).choose_spec.2.1
    have hval : ∀ i, u i • g (Q (Pi.single i 1)) =
        u i • A.linear (Q (Pi.single i 1)) + u i • A 0 := fun i => by
      by_cases hi : u i = 0
      · simp [hi]
      · rw [← hPy u hu i hi, hA (mem_image_of_mem _ (hyt i hi)), ← smul_add]
        exact congrArg _ (congrFun A.decomp _)
    have hQu : Q u ∈ P '' convexHull ℝ (t : Set (Fin (d.1 + 1) → ℝ)) := by
      refine ⟨Φ u, ?_, (hΦ u hu).2⟩
      rw [hsum, ← Finset.sum_filter_of_ne fun i _ (h : u i • y i ≠ 0) =>
        show u i ≠ 0 from fun h0 => h (by rw [h0, zero_smul])]
      exact (convex_convexHull ℝ _).sum_mem (fun i _ => hu1.1 i)
        (by rw [Finset.sum_filter_ne_zero, hu1.2]) fun i hi => hyt i (Finset.mem_filter.1 hi).2
    rw [Finset.sum_congr rfl fun i _ => hval i, Finset.sum_add_distrib, ← Finset.sum_smul, hu1.2,
      one_smul, hA hQu, congrFun A.decomp (Q u), Pi.add_apply]
    conv_lhs => rw [pi_eq_sum_univ' u]
    simp
  let Fr : Fin (e.1 + 1) → Prop := fun i =>
    (Pi.single i 1 : Fin (e.1 + 1) → ℝ) ∈ tetrahedraSpace e ∧ Q (Pi.single i 1) ∈ frontier X
  have hpick : ∀ i, ∃ z t, Fr i → t ∈ T ∧ z ∈ t ∧
      y i ∈ convexHull ℝ (t : Set (Fin (d.1 + 1) → ℝ)) ∧
      y i ∉ convexHull ℝ ((t : Set (Fin (d.1 + 1) → ℝ)) \ {z}) := fun i => by
    by_cases hi : Fr i
    · obtain ⟨t, ht, hyt⟩ := htri _ hi.1 hi.2
      obtain ⟨z, hz, hzy⟩ := exists_notMem_convexHull_diff (hind t ht).2 (hyt i (by simp))
      exact ⟨z, t, fun _ => ⟨ht, hz, hyt i (by simp), hzy⟩⟩
    · exact ⟨0, ∅, fun h => absurd h hi⟩
  choose z t hzt using hpick
  -- a corner with positive weight at a point
  have hpos : ∀ s ∈ T, ∀ x ∈ s, ∀ v ∈ convexHull ℝ (s : Set (Fin (d.1 + 1) → ℝ)),
      v ∉ convexHull ℝ ((s : Set (Fin (d.1 + 1) → ℝ)) \ {x}) →
      v (a x) ≠ 0 ∧ g (P v) (κ x) ≠ 0 := by
    intro s hs x hx v hv hvx
    refine ⟨(pos_of_notMem_convexHull_diff hv hx hvx
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (d.1 + 1) => ℝ) (a x)).toAffineMap
      (fun q hq => (Conjugacy.mem_tetrahedraSpace.1
        (hspace s hs (subset_convexHull ℝ _ hq))).choose_spec.2.1.1 _) ?_).ne', ?_⟩
    · exact ((Conjugacy.mem_tetrahedraSpace.1 (hspace s hs (subset_convexHull ℝ _ hx))
        ).choose_spec.2.1.1 _).lt_of_ne (hτ s hs x hx).1.symm
    · obtain ⟨A, hA⟩ := haff s hs
      rw [hA (mem_image_of_mem P hv)]
      have hA' : ∀ q ∈ s, A (P q) = g (P q) := fun q hq =>
        (hA (mem_image_of_mem P (subset_convexHull ℝ _ hq))).symm
      have hfrq : ∀ q ∈ s, P q ∈ frontier X := fun q hq =>
        hPt s hs q (subset_convexHull ℝ _ hq)
      refine (pos_of_notMem_convexHull_diff hv hx hvx
        ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin (dZ.1 + 1) => ℝ) (κ x)).toAffineMap.comp
          (A.comp P.toAffineMap)) (fun q hq => ?_) ?_).ne'
      · simpa [hA' q hq] using hgnonneg _ (hfrq q hq) (κ x)
      · simpa [hA' x hx] using
          (hgnonneg _ (hfrq x hx) (κ x)).lt_of_ne (hτ s hs x hx).2.1.symm
  have happ : ∀ u ∈ tetrahedraSpace e, Q u ∈ frontier X → ∀ i, u i ≠ 0 →
      ∀ k, g (P (y i)) k ≠ 0 → g (Q u) k ≠ 0 := by
    intro u hu hfr i hi k hk
    have hfri : ∀ j, u j ≠ 0 → Q (Pi.single j 1) ∈ frontier X := fun j hj =>
      hQfr u hu _ (hsingle u hu j hj) (fun b hb => Pi.single_eq_of_ne
        (fun h : b = j => hj (h ▸ hb)) _) hfr
    have h0 : ∀ j, 0 ≤ u j * g (Q (Pi.single j 1)) k := fun j => by
      by_cases hj : u j = 0
      · simp [hj]
      · exact mul_nonneg ((Conjugacy.mem_tetrahedraSpace.1 hu).choose_spec.2.1.1 j)
          (hgnonneg _ (hfri j hj) k)
    rw [hlinear u hu hfr]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hPy u hu i hi] at hk
    exact (Finset.sum_pos' (fun j _ => h0 j) ⟨i, Finset.mem_univ i,
      (h0 i).lt_of_ne (mul_ne_zero hi hk).symm⟩).ne'
  have hocc : ∀ b : Fin (d.1 + 1), (b : ℕ) ∈ d.2.flatten → (f b : ℕ) ∈ dZ.2.flatten := by
    refine fun b => mem_flatten_of_tracks hinj himage hπ (w := w) fun u hu hfr => ?_
    rw [← hcover] at hfr
    obtain ⟨u', hu', he'⟩ := hfr
    obtain ⟨s, hs, hus⟩ := mem_iUnion₂.1 hu'
    obtain rfl := hinj (hspace s hs hus) hu he'
    obtain ⟨x, hx, hux⟩ := exists_notMem_convexHull_diff (hind s hs).2 hus
    obtain ⟨-, hk, hTx⟩ := hτ s hs x hx
    exact ⟨a x, κ x, τ x, (hpos s hs x hx _ hus hux).1, mem_flatten_of_ne_zero
      (edgeSet_subset _ (hbij.mapsTo (hPt s hs x (subset_convexHull ℝ _ hx)))) hk, hTx⟩
  have hrefl : ∀ b : Fin (d.1 + 1), (b : ℕ) ∈ d.2.flatten →
      listFace dZ (f b) (f b) (f b) := fun b hb => by
    obtain ⟨m, hm, h⟩ := List.mem_flatten.1 (hocc b hb)
    exact ⟨m, hm, h, h, h⟩
  -- tracks to the new values
  have hfr : ∀ i, Fr i → y i (a (z i)) ≠ 0 ∧ g (P (y i)) (κ (z i)) ≠ 0 ∧
      listFace d (a (z i)) (a (z i)) (σ i) ∧
      IsTrack (listFace dZ) w (τ (z i)) (κ (z i)) (f (a (z i))) := fun i hi => by
    obtain ⟨ht, hz, hy', hn⟩ := hzt i hi
    obtain ⟨p₁, p₂⟩ := hpos _ ht _ hz _ hy' hn
    exact ⟨p₁, p₂, listFace_of_ne_zero (hΦ _ hi.1).1 p₁ p₁ (hσ _ hi.1 i (by simp)),
      (hτ _ ht _ hz).2.2⟩
  let f' : Fin (e.1 + 1) → Fin (dZ.1 + 1) := fun i => if Fr i then κ (z i) else f (σ i)
  let ρ : Fin (e.1 + 1) → List (Fin (dZ.1 + 1)) := fun i =>
    if Fr i then τ (z i) ++ π (a (z i)) (σ i) else [f (σ i)]
  let single : Fin (e.1 + 1) → Fin (e.1 + 1) → Prop := fun i j =>
    ∃ u ∈ tetrahedraSpace e, Q u ∈ frontier X ∧ u i ≠ 0 ∧ u j ≠ 0
  have hρ : ∀ i, IsTrack (listFace dZ) (20 * w + 20) (ρ i) (f' i) (f (σ i)) := fun i => by
    by_cases hi : Fr i
    · obtain ⟨-, -, hl, hTi⟩ := hfr i hi
      obtain ⟨m, hm, ha', -, -⟩ := id hl
      simp only [ρ, f', if_pos hi]
      exact (hTi.append (hπ.isTrack isFaceRel_listFace hl)
        (hrefl _ (List.mem_flatten.2 ⟨m, hm, ha'⟩))).mono (by omega)
    · simp only [ρ, f', if_neg hi]
      exact (IsTrack.refl _).mono (by omega)
  have hsingle' : ∀ i j, single i j → i ≠ j → listFace dZ (f' i) (f' i) (f' j) ∧
      MovesWithin (listFace dZ) (20 * w + 20) (ρ i ++ (π (σ i) (σ j) ++ (ρ j).reverse))
        [f' i, f' j] := by
    rintro i j ⟨u, hu, hufr, hui, huj⟩ -
    have hFr : ∀ k, u k ≠ 0 → Fr k := fun k hk => ⟨hsingle u hu k hk, hQfr u hu _
      (hsingle u hu k hk) (fun b hb => Pi.single_eq_of_ne (fun h : b = k => hk (h ▸ hb)) _) hufr⟩
    obtain ⟨ht₁, hz₁, hy₁, hn₁⟩ := hzt i (hFr i hui)
    obtain ⟨ht₄, hz₄, hy₄, hn₄⟩ := hzt j (hFr j huj)
    obtain ⟨hA, hκ, hl₁, hT₁⟩ := hfr i (hFr i hui)
    obtain ⟨hB, hκ', hl₄, hT₄⟩ := hfr j (hFr j huj)
    obtain ⟨s, hs, hys⟩ := htri u hu hufr
    obtain ⟨z₂, hz₂, hn₂⟩ := exists_notMem_convexHull_diff (hind s hs).2 (hys i hui)
    obtain ⟨z₃, hz₃, hn₃⟩ := exists_notMem_convexHull_diff (hind s hs).2 (hys j huj)
    obtain ⟨hA₂, hκ₂⟩ := hpos s hs z₂ hz₂ _ (hys i hui) hn₂
    obtain ⟨hA₃, hκ₃⟩ := hpos s hs z₃ hz₃ _ (hys j huj) hn₃
    have hd' := (hΦ u hu).1
    have hZ' := edgeSet_subset _ (hbij.mapsTo hufr)
    have hF : ∀ {p q r}, g (Q u) p ≠ 0 → g (Q u) q ≠ 0 → g (Q u) r ≠ 0 → listFace dZ p q r :=
      fun hp hq hr => listFace_of_ne_zero hZ' hp hq hr
    have k₁ := happ u hu hufr i hui _ hκ
    have k₂ := happ u hu hufr i hui _ hκ₂
    have k₃ := happ u hu hufr j huj _ hκ₃
    have k₄ := happ u hu hufr j huj _ hκ'
    have a₁ := hsupp u hu i hui _ hA
    have a₂ := hsupp u hu i hui _ hA₂
    have a₃ := hsupp u hu j huj _ hA₃
    have a₄ := hsupp u hu j huj _ hB
    have sq₁ := hsquare _ ht₁ s hs (z i) hz₁ z₂ hz₂
      ⟨y i, hy₁, hys i hui, .inr ⟨hn₁, hn₂⟩⟩
    have sq₂ := hsquare s hs s hs z₂ hz₂ z₃ hz₃ ⟨y i, hys i hui, hys i hui, .inl hz₃⟩
    have sq₃ := hsquare s hs _ ht₄ z₃ hz₃ (z j) hz₄
      ⟨y j, hys j huj, hy₄, .inr ⟨hn₃, hn₄⟩⟩
    have sq₁₃ := hπ.movesWithin_square_join (hτ s hs z₂ hz₂).2.2
      (listFace_of_ne_zero hd' a₁ a₂ a₃) (hF k₁ k₂ k₃) sq₁ sq₂
    have sq := hπ.movesWithin_square_join (hτ s hs z₃ hz₃).2.2
      (listFace_of_ne_zero hd' a₁ a₃ a₄) (hF k₁ k₃ k₄) sq₁₃ (sq₃.mono (by omega))
    have si := hσΦ u hu i hui
    have sj := hσΦ u hu j huj
    have shift := hπ.movesWithin_square_shift (τa := τ (z i)) (τb := τ (z j))
      (hπ.isTrack isFaceRel_listFace hl₄) (listFace_of_ne_zero hd' a₁ si sj)
      (listFace_of_ne_zero hd' a₁ sj a₄) (listFace_of_ne_zero hd' sj a₄ sj)
    simp only [ρ, f', if_pos (hFr i hui), if_pos (hFr j huj)]
    exact ⟨hF k₁ k₁ k₄, (shift.trans sq).mono (by omega)⟩
  have hrefl' : ∀ i j, listFace e i i j → listFace dZ (f (σ i)) (f (σ i)) (f (σ i)) ∧
      listFace dZ (f (σ j)) (f (σ j)) (f (σ j)) := fun i j hij => by
    obtain ⟨m, hm, h₁, -, h₂⟩ := hσface i i j hij
    exact ⟨hrefl _ (List.mem_flatten.2 ⟨m, hm, h₁⟩), hrefl _ (List.mem_flatten.2 ⟨m, hm, h₂⟩)⟩
  have hwm := h₁.isWalkMap_retrack isFaceRel_listFace hρ hsingle' hrefl'
  have hmoves := h₁.exists_movesWithin_retrack hρ hsingle'
  -- sizes
  have hw : w + 2 * (20 * w + 20) + 1 ≤ iteratedExp 32 (w + 10) ∧
      w + 8 * (20 * w + 20) + 6 ≤ iteratedExp 32 (w + 10) ∧ w ≤ iteratedExp 32 (w + 10) ∧
      4 * (128 * w + 128 * (2 * w * 2 ^ (128 * (2 * w))) + 2) ^ 12 ≤ iteratedExp 32 (w + 10) := by
    have hx : 0 < w + 10 := by omega
    have hlin : 256 * w + 300 ≤ iteratedExp 1 (w + 10) := by
      simp only [iteratedExp_succ, iteratedExp_zero, pow_add]
      have := (Nat.lt_two_pow_self : w < 2 ^ w)
      norm_num
      omega
    have hbig : ∀ {q}, q ≤ 256 * w + 300 → q ≤ iteratedExp 32 (w + 10) := fun h =>
      (h.trans hlin).trans (iteratedExp_le_iteratedExp (by omega) le_rfl)
    refine ⟨hbig (by omega), hbig (by omega), hbig (by omega), ?_⟩
    have h₂ : 2 ^ (128 * (2 * w)) ≤ iteratedExp 2 (w + 10) := by
      rw [iteratedExp_succ 1]
      exact Nat.pow_le_pow_right (by norm_num) (le_trans (by omega) hlin)
    have h₄ := iteratedExp_mul_le (a := 2 * w) hx (le_trans (le_trans (by omega) hlin)
      (iteratedExp_le_iteratedExp (by omega) le_rfl)) h₂
    have hlin' : ∀ {q k}, 1 ≤ k → q ≤ 256 * w + 300 → q ≤ iteratedExp k (w + 10) := fun hk h =>
      (h.trans hlin).trans (iteratedExp_le_iteratedExp hk le_rfl)
    have h₇ := iteratedExp_linear_le (a := 128) (c := 128 * w + 2) hx
      (hlin' (by omega) (by omega)) h₄ (hlin' (by omega) (by omega))
    have h₁₀ := iteratedExp_pow_le (b := 12) hx h₇ (hlin' (by omega) (by omega))
    have h₁₂ := iteratedExp_mul_le (a := 4) hx (hlin' (by omega) (by omega)) h₁₀
    refine le_trans ?_ (iteratedExp_le_iteratedExp (show _ ≤ 32 by omega) le_rfl |>.trans' h₁₂)
    ring_nf
    rfl
  refine ⟨e, Q, f', retrack f' ρ single fun i j => π (σ i) (σ j), he,
    helen.trans ((Nat.le_mul_of_pos_left _ (by omega)).trans hw.2.2.2), helab.trans hw.2.2.2,
    hQ, hQX, hQfr, hpoly.mono hw.2.2.1, hreg, hman, hirr, hg.mono hw.2.2.1, hlinear, hgc, hbij,
    ⟨hwm.self, hwm.ends, fun i j h => ⟨(hwm.walk i j h).1,
      (hwm.walk i j h).2.trans (by omega)⟩, fun i j k h => (hwm.face i j k h).mono hw.2.1⟩,
    fun u hu hufr i hi => ?_, fun u hu hufr i j hi hj hij => ?_,
    fun i l hl hlast hnul => ?_, fun i j v hi hj hv hvlast => ?_, fun k hk => ?_⟩
  · have hFr : Fr i := ⟨hsingle u hu i hi, hQfr u hu _ (hsingle u hu i hi)
      (fun b hb => Pi.single_eq_of_ne (fun h : b = i => hi (h ▸ hb)) _) hufr⟩
    simp only [f', if_pos hFr]
    exact happ u hu hufr i hi _ (hfr i hFr).2.1
  · simp only [retrack, if_neg hij, if_pos (show single i j from ⟨u, hu, hufr, hi, hj⟩)]
  · obtain ⟨n, hn⟩ := hmoves i l i hlast
    obtain ⟨x, hx, n', hn'⟩ := hnul
    have hx' : x = f' i := by
      rw [hn.head?_eq, List.head?_append, (hρ i).head] at hx
      exact (Option.some.inj hx).symm
    subst hx'
    obtain ⟨p, hp⟩ := exists_eq_cons (h₁.head?_walkImage i l)
    obtain ⟨q, hq⟩ := List.getLast?_eq_some_iff.1 hlast
    have hlast₁ : (walkImage (f ∘ σ) (fun i j => π (σ i) (σ j)) (i :: l)).getLast? =
        some (f (σ i)) := hq ▸ h₁.getLast?_walkImage q i
    rw [IsWalkMap.walkImage_precomp, List.map_cons] at hn hlast₁
    -- between the tracks
    have e₁ := (((hρ i).moves_reverse_append.append_right
      (walkImage f π (σ i :: l.map σ) ++ ((ρ i).reverse ++ ρ i))))
    have e₂ := (hρ i).moves_reverse_append.append_left
      ([f (σ i)] ++ walkImage f π (σ i :: l.map σ))
    have e₃ := ((hn.symm.trans hn').congr (ρ i).reverse (ρ i))
    have e₄ : MovesWithin (listFace dZ) 1 ((ρ i).reverse ++ [f' i] ++ ρ i)
        ((ρ i).reverse ++ ρ i) := by
      simpa using ((MovesWithin.repeat_join (F := listFace dZ) (hρ i).reverse.last (ρ i)).symm)
    have e₅ : MovesWithin (listFace dZ) 2
        ([f (σ i)] ++ walkImage f π (σ i :: l.map σ) ++ [f (σ i)])
        (walkImage f π (σ i :: l.map σ)) := by
      obtain ⟨p', hp'⟩ := exists_eq_cons (hπ.head?_walkImage (σ i) (l.map σ))
      have r₁ := (MovesWithin.repeat_last (F := listFace dZ) hlast₁).symm.append_left [f (σ i)]
      have r₂ : MovesWithin (listFace dZ) 1 ([f (σ i)] ++ walkImage f π (σ i :: l.map σ))
          (walkImage f π (σ i :: l.map σ)) := by
        rw [hp']
        exact MovesWithin.of_move (.repeated [] p' _)
      simp only [List.append_assoc] at r₁ ⊢
      exact (r₁.trans r₂).mono le_rfl
    have hnulld : IsNullPath dZ (walkImage f π (σ i :: l.map σ)) := by
      refine ⟨f (σ i), hπ.head?_walkImage _ _, _, e₅.symm.trans (?_ : MovesWithin _
        (2 * (20 * w + 20) + (2 * (20 * w + 20)) + (n + n') + 1 + 2 * (20 * w + 20)) _ _)⟩
      have e₆ := (hρ i).moves_reverse_append
      simp only [List.append_assoc] at e₁ e₂ e₃ e₄ ⊢
      exact ((((e₂.symm.trans e₁.symm).trans (by simpa [List.append_assoc] using e₃)).trans
        e₄).trans e₆).mono (by omega)
    have hch : (σ i :: l.map σ).IsChain fun p q => listFace d p p q := by
      rw [← List.map_cons, List.isChain_map]
      exact hl.imp fun p q h => hσface p p q h
    have hlast' : (σ i :: l.map σ).getLast? = some (σ i) := by
      rw [← List.map_cons, List.getLast?_map, hlast]
      rfl
    obtain ⟨x, hxh, m, hm⟩ := hnull (σ i) _ hch hlast' hnulld
    obtain ⟨k, hk⟩ := exists_movesWithin_walkImage_map (dY := d) σ rfl i l
    exact hσnull i l hl hlast ⟨x, hk.head?_eq.trans hxh, k + m,
      hk.trans (by simpa using hm)⟩
  · obtain ⟨li, hli, hii⟩ := List.mem_flatten.1 hi
    obtain ⟨lj, hlj, hjj⟩ := List.mem_flatten.1 hj
    obtain ⟨mi, hmi, hσi, -, -⟩ := hσface i i i ⟨li, hli, hii, hii, hii⟩
    obtain ⟨mj, hmj, hσj, -, -⟩ := hσface j j j ⟨lj, hlj, hjj, hjj, hjj⟩
    have ho : ∀ p ∈ [(ρ i).reverse, f' i :: v, ρ j], p.IsChain fun x y => listFace dZ x x y := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨(hρ i).reverse.chain.imp fun _ _ h => isFaceRel_listFace.rot h.1, hv,
        (hρ j).chain.imp fun _ _ h => isFaceRel_listFace.rot h.1⟩
    have hfi : listFace dZ (f' i) (f' i) (f' i) := by
      have := (mem_flatten_iff_of_isChain ((hρ i).edges isFaceRel_listFace) (hρ i).head
        (hρ i).last).2
        (hocc _ (List.mem_flatten.2 ⟨mi, hmi, hσi⟩))
      obtain ⟨m, hm, h⟩ := List.mem_flatten.1 this
      exact ⟨m, hm, h, h, h⟩
    have hfj : listFace dZ (f' j) (f' j) (f' j) := by
      have := (mem_flatten_iff_of_isChain ((hρ j).edges isFaceRel_listFace) (hρ j).head
        (hρ j).last).2
        (hocc _ (List.mem_flatten.2 ⟨mj, hmj, hσj⟩))
      obtain ⟨m, hm, h⟩ := List.mem_flatten.1 this
      exact ⟨m, hm, h, h, h⟩
    obtain ⟨v₁, hv₁⟩ := exists_eq_cons
      (show ((ρ i).reverse ++ ((f' i :: v) ++ ρ j)).head? = some (f (σ i)) by
        rw [List.head?_append, (hρ i).reverse.head]; rfl)
    obtain ⟨m, hm, hmlast, n₁, hn₁⟩ := hlift (σ i) (σ j) v₁
      (List.mem_flatten.2 ⟨mi, hmi, hσi⟩) (List.mem_flatten.2 ⟨mj, hmj, hσj⟩)
      (by
        rw [← hv₁]
        refine (ho _ (by simp)).append ((ho _ (by simp)).append (ho _ (by simp)) ?_) ?_
        · intro p hp q hq
          rw [hvlast, Option.mem_def, Option.some.injEq] at hp
          rw [(hρ j).head, Option.mem_def, Option.some.injEq] at hq
          exact hp ▸ hq ▸ hfj
        · intro p hp q hq
          rw [(hρ i).reverse.last, Option.mem_def, Option.some.injEq] at hp
          rw [List.head?_append, List.head?_cons, Option.some_or, Option.mem_def,
            Option.some.injEq] at hq
          exact hp ▸ hq ▸ hfi)
      (by rw [← hv₁, ← List.append_assoc, List.getLast?_append, (hρ j).last]; rfl)
    obtain ⟨l, hl, hllast, n₂, hn₂⟩ := hσlift i j m hi hj hm hmlast
    refine ⟨l, hl, hllast, ?_⟩
    obtain ⟨k, hk⟩ := exists_movesWithin_walkImage_map (dY := d) σ rfl i l
    have hn₃ := hπ.movesWithin ((hk.symm.trans hn₂))
    obtain ⟨n, hn⟩ := hmoves i l j hllast
    rw [IsWalkMap.walkImage_precomp] at hn
    have e₁ := ((hn₃.trans hn₁).congr (ρ i) (ρ j).reverse)
    rw [← hv₁] at e₁
    have e₂ := (hρ i).moves_append_reverse.append_right ((f' i :: v) ++ (ρ j ++ (ρ j).reverse))
    have e₃ := (hρ j).moves_append_reverse.append_left ([f' i] ++ (f' i :: v))
    have e₄ : MovesWithin (listFace dZ) 2 ([f' i] ++ (f' i :: v) ++ [f' j]) (f' i :: v) := by
      rw [List.append_assoc]
      exact ((MovesWithin.repeat_last (F := listFace dZ) hvlast).symm.append_left [f' i]).trans
        (MovesWithin.of_move (.repeated [] v _))
    simp only [List.map_cons, List.append_assoc, List.cons_append, List.nil_append]
      at e₁ e₂ e₃ e₄ hn ⊢
    exact ⟨_, (((hn.trans e₁).trans e₂).trans e₃).trans e₄⟩
  · obtain ⟨b, v, hb, hv, hvlast⟩ := hto k hk
    obtain ⟨i, u, hi, hu, hulast⟩ := hσto b hb
    obtain ⟨li, hli, hii⟩ := List.mem_flatten.1 hi
    obtain ⟨mi, hmi, hσi, -, -⟩ := hσface i i i ⟨li, hli, hii, hii, hii⟩
    obtain ⟨q, hq⟩ := List.getLast?_eq_some_iff.1 hulast
    obtain ⟨v', hv'⟩ := exists_eq_cons
      (show (ρ i ++ (walkImage f π (σ i :: u) ++ (f b :: v))).head? = some (f' i) by
        rw [List.head?_append, (hρ i).head]; rfl)
    refine ⟨i, v', hi, ?_, ?_⟩
    · rw [← hv']
      refine ((hρ i).edges isFaceRel_listFace).append
        ((hπ.isChain_walkImage _ hu).append hv ?_) ?_
      · intro p hp r hr
        rw [hq, hπ.getLast?_walkImage, Option.mem_def, Option.some.injEq] at hp
        rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hr
        exact hp ▸ hr ▸ hrefl b hb
      · intro p hp r hr
        rw [(hρ i).last, Option.mem_def, Option.some.injEq] at hp
        rw [List.head?_append, hπ.head?_walkImage, Option.some_or, Option.mem_def,
          Option.some.injEq] at hr
        exact hp ▸ hr ▸ hrefl _ (List.mem_flatten.2 ⟨mi, hmi, hσi⟩)
    · rw [← hv', ← List.append_assoc, List.getLast?_append, hvlast]
      rfl

end LowDimensionalTopology.Tower
