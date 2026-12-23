/-
The certificate of a straightened map of the surface of a pulled cut.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.Glue
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.CertificateSquares
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.SheetWalks
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.SurfaceBinding
import Canon.Lemmas.LowDimensionalTopology.Tower.PolyhedralComplex

/-!
# The certificate

The pieces of a straightened map and the band faces have a common triangulation.  A point of the
surface gets its vertex on the first side, a slide walk along the sheet to the vertex of its nearby
surface vertex and on along the track to a crossed edge of its image.  All squares are checked in
the values of walks: they are those of the squares of the map of the surface.

## Main results

* `LowDimensionalTopology.Tower.IsPulledCut.exists_sheetSlide`: the slide walk of a walk of band vertices.
* `LowDimensionalTopology.Tower.IsPulledCut.walkProd_frontier`: the value of a walk in a frontier face.
* `LowDimensionalTopology.Tower.IsSurfaceBinding.exists_certificate`: **the certificate.**
-/

open Set Function NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Manifold3
open Canon Canon.TriangleSurface Canon.Chartwise

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A point of positive weight gives its carrier to a sum of points without negative
coordinates. -/
theorem sum_smul_apply_ne_zero {N : ℕ} {t : Finset (Fin N → ℝ)} {μ : (Fin N → ℝ) → ℝ}
    (hμ : ∀ p, 0 ≤ μ p) (hnn : ∀ p ∈ t, ∀ i, 0 ≤ p i) {p : Fin N → ℝ} (hp : p ∈ t)
    (hne : μ p ≠ 0) {i : Fin N} (hi : p i ≠ 0) : (∑ q ∈ t, μ q • q) i ≠ 0 := fun h0 => by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h0
  exact mul_ne_zero hne hi
    ((Finset.sum_eq_zero_iff_of_nonneg fun q hq => mul_nonneg (hμ q) (hnn q hq i)).1 h0 p hp)

/-- **A common triangulation** of two families of hulls with one union: each simplex lies in a
hull of either family. -/
theorem exists_common_refinement {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {U : Set E} {T₁ T₂ : Finset (Finset E)}
    (h₁ : ∀ t ∈ T₁, t.card ≤ 4) (h₂ : ∀ t ∈ T₂, t.card ≤ 4)
    (hU₁ : (⋃ t ∈ T₁, convexHull ℝ (t : Set E)) = U)
    (hU₂ : (⋃ t ∈ T₂, convexHull ℝ (t : Set E)) = U) :
    ∃ T : Finset (Finset E),
      T.card ≤ ((2 * ((T₁.card + T₂.card) * (2 ^ 4 * (Module.finrank ℝ E + 1))) + 1) ^
        Module.finrank ℝ E + 1) ^ (Module.finrank ℝ E + 1) ∧
      (⋃ t ∈ T, convexHull ℝ (t : Set E)) = U ∧
      (∀ t ∈ T, ∀ t' ∈ T, convexHull ℝ (t : Set E) ∩ convexHull ℝ (t' : Set E) ⊆
        convexHull ℝ ((t : Set E) ∩ t')) ∧
      ∀ t ∈ T, AffineIndependent ℝ ((↑) : t → E) ∧
        (∃ t₁ ∈ T₁, convexHull ℝ (t : Set E) ⊆ convexHull ℝ (t₁ : Set E)) ∧
        ∃ t₂ ∈ T₂, convexHull ℝ (t : Set E) ⊆ convexHull ℝ (t₂ : Set E) := by
  classical
  obtain ⟨C, hCcard, hC, hglue, -, hrefine, -⟩ := exists_complex_of_hulls
    (Sum.elim Subtype.val Subtype.val : T₁ ⊕ T₂ → Finset E)
    (d := 4) (by rintro (⟨t, ht⟩ | ⟨t, ht⟩); exacts [h₁ t ht, h₂ t ht])
    (fun i : Fin 0 => i.elim0)
  refine ⟨C.filter fun t : Finset E =>
    (∃ t₁ ∈ T₁, convexHull ℝ (t : Set E) ⊆ convexHull ℝ (t₁ : Set E)) ∧
      ∃ t₂ ∈ T₂, convexHull ℝ (t : Set E) ⊆ convexHull ℝ (t₂ : Set E),
    (Finset.card_filter_le _ _).trans (by
      simpa [Fintype.card_sum, Fintype.card_coe] using hCcard),
    subset_antisymm (iUnion₂_subset fun t ht p hp => ?_) fun p hp => ?_,
    fun t ht t' ht' => hglue t (Finset.mem_filter.1 ht).1 t' (Finset.mem_filter.1 ht').1,
    fun t ht => ⟨(hC t (Finset.mem_filter.1 ht).1).2.2.1, (Finset.mem_filter.1 ht).2⟩⟩
  · obtain ⟨-, ⟨t₁, ht₁, hsub⟩, -⟩ := Finset.mem_filter.1 ht
    exact hU₁ ▸ mem_biUnion ht₁ (hsub hp)
  · obtain ⟨t₁, ht₁, hp₁⟩ := mem_iUnion₂.1 (hU₁.symm ▸ hp)
    obtain ⟨t₂, ht₂, hp₂⟩ := mem_iUnion₂.1 (hU₂.symm ▸ hp)
    obtain ⟨s₁, hs₁, hsub₁, hps₁⟩ := hrefine (Sum.inl ⟨t₁, ht₁⟩) p hp₁
    obtain ⟨s₂, hs₂, hsub₂, hps₂⟩ := hrefine (Sum.inr ⟨t₂, ht₂⟩) p hp₂
    have hps : p ∈ convexHull ℝ ((s₁ ∩ s₂ : Finset E) : Set E) := by
      rw [Finset.coe_inter]
      exact hglue _ hs₁ _ hs₂ ⟨hps₁, hps₂⟩
    refine mem_iUnion₂.2 ⟨s₁ ∩ s₂, Finset.mem_filter.2 ⟨(hC s₁ hs₁).2.2.2.1 _
      Finset.inter_subset_left (Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨p, hps⟩)),
      ⟨t₁, ht₁, ?_⟩, t₂, ht₂, ?_⟩, hps⟩
    · exact (convexHull_mono (Finset.coe_subset.2 Finset.inter_subset_left)).trans hsub₁
    · exact (convexHull_mono (Finset.coe_subset.2 Finset.inter_subset_right)).trans hsub₂

variable {s w : ℕ} {dY d d₁ : ℕ × List (List ℕ)}
  {X : Set (EuclideanSpace ℝ (Fin 3))} {g : EuclideanSpace ℝ (Fin 3) → Fin (dY.1 + 1) → ℝ}
  {P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)}
  {f : Fin (d.1 + 1) → Fin (dY.1 + 1)}
  {π₀ : Fin (d.1 + 1) → Fin (d.1 + 1) → List (Fin (dY.1 + 1))}
  {V : Fin (tetraList dY).length → Fin 4 → Fin (dY.1 + 1)}
  {y : Fin (tetraList dY).length × Fin 10 → ℕ}
  {Vd : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
  {x : Fin (tetraList d).length × Fin 10 → ℕ}
  {L q : (Fin (d₁.1 + 1) → ℝ) →ₗ[ℝ] Fin (d.1 + 1) → ℝ}
  {f₁ : Fin (d₁.1 + 1) → Fin (dY.1 + 1)}
  {π₁ : Fin (d₁.1 + 1) → Fin (d₁.1 + 1) → List (Fin (dY.1 + 1))}
  {pos : Fin (dY.1 + 1) → Fin (dY.1 + 1) → Prop}
  {G : Type} [Group G] {σ : Fin (dY.1 + 1) → Fin (dY.1 + 1) → G}

/-- **The slide walk of a walk of band vertices**, with the value of its image on the left. -/
theorem IsPulledCut.exists_sheetSlide (hU : IsPulledCut w dY V y X d P f Vd x d₁ L q f₁ π₁)
    (hσ : IsWalkValue (listFace dY) σ) :
    ∀ {v : List (Fin (d₁.1 + 1))} {b b' e e' : Fin (d₁.1 + 1)}, v.head? = some b →
      v.getLast? = some e → v.IsChain (fun i i' => listFace d₁ i i i') →
      (∀ c ∈ v, q (Pi.single c 1) ∈ placedBand Vd x {0}) → (b : ℕ) ∈ d₁.2.flatten →
      (b' : ℕ) ∈ d₁.2.flatten → b ≠ b' → IsTwin q b b' →
      (e' : ℕ) ∈ d₁.2.flatten → e ≠ e' → IsTwin q e e' →
      ∃ k, k + w ≤ w * v.length ∧ ∃ l r,
        SlideWalk (listFace dY) (IsCrossed V y) (f₁ b, f₁ b') (f₁ e, f₁ e') k l r ∧
        walkProd σ l = walkProd (fun i i' => walkProd σ (π₁ i i')) v
  | [], _, _, _, _, h, _, _, _, _, _, _, _, _, _, _ => by simp at h
  | [c], b, b', e, e', hb, he, _, hS, hbf, hb', hne, htw, he', hne', htw' => by
    obtain rfl : c = b := by simpa using hb
    obtain rfl : c = e := by simpa using he
    obtain rfl := hU.twin_unique hbf (hS c (by simp)) hb' hne htw he' hne' htw'
    exact ⟨0, by simp, _, _, .single _ _ (hU.twin c b' hbf hb' hne htw).1,
      by rw [walkProd_singleton, walkProd_singleton]⟩
  | c :: c' :: v, b, b', e, e', hb, he, hch, hS, hbf, hb', hne, htw, he', hne', htw' => by
    obtain rfl : c = b := by simpa using hb
    obtain ⟨hcc, hch'⟩ := List.isChain_cons_cons.1 hch
    have hcf : (c' : ℕ) ∈ d₁.2.flatten := by
      obtain ⟨m, hm, -, -, hc'⟩ := hcc
      exact List.mem_flatten.2 ⟨m, hm, hc'⟩
    obtain ⟨c'', hc'', hn', ht', -⟩ := hU.exists_twin_vertex hcf (hS c' (by simp))
    obtain ⟨k, hk, l, r, hsl, hval, -⟩ := hU.exists_slide_value hσ hcc (hS c (by simp))
      (hS c' (by simp)) hb' hne htw hc'' hn' ht'
    obtain ⟨k', hk', l', r', hsl', hval'⟩ := IsPulledCut.exists_sheetSlide hU hσ
      (v := c' :: v) rfl (by simpa [List.getLast?_cons_cons] using he) hch'
      (fun z hz => hS z (List.mem_cons_of_mem _ hz)) hcf hc'' hn' ht' he' hne' htw'
    refine ⟨k + k', ?_, _, _, hsl.trans hsl', ?_⟩
    · simp only [List.length_cons, Nat.mul_succ] at hk' ⊢
      omega
    · rw [walkProd_join_tail σ hsl.ends.2.1 hsl'.ends.1, walkProd_cons_cons, hval, hval']

/-- **The value of a walk in a frontier face** is that of the edge of its ends. -/
theorem IsPulledCut.walkProd_frontier (hp : IsMatchedPiece s dY X g d P f π₀)
    (hU : IsPulledCut w dY V y X d P f Vd x d₁ L q f₁ π₁) (hσ : IsWalkValue (listFace dY) σ)
    {z : Fin (d.1 + 1) → ℝ} (hz : z ∈ tetrahedraSpace d) (hfr : P z ∈ frontier X)
    {v : List (Fin (d₁.1 + 1))} {a b : Fin (d₁.1 + 1)} (h₀ : v.head? = some a)
    (h₁ : v.getLast? = some b) (hv : v.IsChain fun i i' => listFace d₁ i i i')
    (hmem : ∀ c ∈ v, (c : ℕ) ∈ d₁.2.flatten ∧ ∀ i, q (Pi.single c 1) i ≠ 0 → z i ≠ 0) :
    walkProd (fun i i' => walkProd σ (π₁ i i')) v = σ (f₁ a) (f₁ b) ∧
      listFace dY (f₁ a) (f₁ a) (f₁ b) := by
  classical
  -- the images are in one member
  obtain ⟨l, hl, -, hl'⟩ := NormalSurfaces.Conjugacy.mem_tetrahedraSpace.1
    (edgeSet_subset _ (hp.bijOn.mapsTo hfr))
  have hLspace : ∀ {u}, u ∈ tetrahedraSpace d₁ → L u ∈ tetrahedraSpace d := fun {u} hu =>
    cutComplement_subset_space hp.isList hU.label x (hU.image_place ▸ mem_image_of_mem L hu)
  have hfront : ∀ {u}, u ∈ tetrahedraSpace d₁ → (∀ i, q u i ≠ 0 → z i ≠ 0) →
      P (L u) ∈ frontier X := fun {u} hu hsupp =>
    hp.frontier_faces z hz (L u) (hLspace hu)
      (fun i hi => by_contra fun h => hsupp i (fun h' => h ((hU.supp_collapse u hu i).1 h')) hi) hfr
  have himage : ∀ c ∈ v, (f₁ c : ℕ) ∈ l := fun c hc => by
    obtain ⟨hcf, hsupp⟩ := hmem c hc
    have hc' := single_mem_tetrahedraSpace hcf
    obtain ⟨i, hi, e⟩ := hU.approximates c hcf (hfront hc' hsupp)
    have hzi : z i ≠ 0 := hsupp i fun h => hi ((hU.supp_collapse _ hc' i).1 h)
    exact e ▸ not_not.1 fun h => hp.approximates z hz hfr i hzi (hl' _ h)
  have hstep : ∀ i j, i ∈ v → j ∈ v → listFace d₁ i i j →
      walkProd σ (π₁ i j) = σ (f₁ i) (f₁ j) := fun i j hi hj hij => by
    by_cases hne : i = j
    · subst hne
      rw [hU.isWalkMap.self, walkProd_singleton, hσ.self]
    obtain ⟨m, hm, him, -, hjm⟩ := hij
    set u : Fin (d₁.1 + 1) → ℝ := (1 / 2 : ℝ) • Pi.single i 1 + (1 / 2 : ℝ) • Pi.single j 1
    have hu : u ∈ tetrahedraSpace d₁ := NormalSurfaces.Conjugacy.mem_tetrahedraSpace.2
      ⟨m, hm, convex_stdSimplex ℝ _ (single_mem_stdSimplex ℝ i) (single_mem_stdSimplex ℝ j)
        (by norm_num) (by norm_num) (by norm_num), fun c hc => by
        simp [u, show c ≠ i from fun h => hc (h ▸ him), show c ≠ j from fun h => hc (h ▸ hjm)]⟩
    have hsupp : ∀ c, q u c ≠ 0 → z c ≠ 0 := fun c hc => by
      by_contra h0
      refine hc ?_
      simp only [u, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [by_contra fun h => (hmem i hi).2 c h h0, by_contra fun h => (hmem j hj).2 c h h0]
      simp
    rw [hU.walk_frontier u hu (hfront hu hsupp) i j (by simp [u, hne]) (by simp [u, Ne.symm hne])
      hne, walkProd_cons_cons, walkProd_singleton, mul_one]
  have hall : ∀ (u : List (Fin (d₁.1 + 1))), u.IsChain (fun i i' => listFace d₁ i i i') →
      (∀ c ∈ u, c ∈ v) →
      walkProd (fun i i' => walkProd σ (π₁ i i')) u = walkProd σ (u.map f₁) := by
    intro u
    induction u with
    | nil => intros; rfl
    | cons i u ih =>
      cases u with
      | nil => intros; simp [walkProd_singleton]
      | cons i' u =>
        intro hc hsub
        obtain ⟨h, hc'⟩ := List.isChain_cons_cons.1 hc
        have ih' := ih hc' fun c hc => hsub c (List.mem_cons_of_mem _ hc)
        simp only [List.map_cons] at ih' ⊢
        rw [walkProd_cons_cons, walkProd_cons_cons, ih',
          hstep i i' (hsub i (by simp)) (hsub i' (by simp)) h]
  refine ⟨?_, l, hl, himage a (List.mem_of_head? h₀), himage a (List.mem_of_head? h₀),
    himage b (List.mem_of_mem_getLast? h₁)⟩
  rw [hall v hv fun _ h => h]
  refine hσ.eq_filled (S := {p | (p : ℕ) ∈ l}) (fun p hp q hq r hr => ⟨l, hl, hp, hq, hr⟩) ?_
    (by rw [List.head?_map, h₀]; rfl) (by rw [List.getLast?_map, h₁]; rfl)
  intro p hp
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hp
  exact himage c hc

variable {T : Finset (Finset (Fin (d.1 + 1) → ℝ))} {R : Finset (Finset (Fin (dY.1 + 1) → ℝ))}
  {κ : (Fin (dY.1 + 1) → ℝ) → Fin (dY.1 + 1) × Fin (dY.1 + 1)}
  {A A' : (Fin (d.1 + 1) → ℝ) → Fin (d₁.1 + 1)}
  {F : (Fin (d.1 + 1) → ℝ) → Fin (dY.1 + 1) → ℝ}
  {π : (Fin (d.1 + 1) → ℝ) → (Fin (d.1 + 1) → ℝ) → List (Fin (dY.1 + 1) → ℝ)}

/-- The walk of band vertices and the slide walk of one vertex of the certificate. -/
theorem IsSurfaceBinding.exists_vertexWalk {B : ℕ}
    (hB : IsSurfaceBinding w dY d Vd (placedBand Vd x {0}) d₁ q f₁ π₁ pos σ T R κ A A' F π)
    (hσ : IsWalkValue (listFace dY) σ) (hU : IsPulledCut w dY V y X d P f Vd x d₁ L q f₁ π₁)
    (hwalk : ∀ v : List (Fin (dY.1 + 1) → ℝ), ∀ z z', triangleFill R z z z → v.head? = some z →
      v.getLast? = some z' → v.IsChain (fun p q => triangleFill R p p q) →
      ∃ k ≤ 2 * v.length, ∃ l r, SlideWalk (listFace dY) (IsCrossed V y) (κ z) (κ z') k l r ∧
        ∃ n, MovesWithin (listFace dY) n (v.map fun p => (κ p).1) l)
    {z az : Fin (d.1 + 1) → ℝ} {bz : Fin (dY.1 + 1) → ℝ} {τz : List (Fin (dY.1 + 1) → ℝ)}
    (hz : z ∈ placedBand Vd x {0}) (hazU : az ∈ placedBand Vd x {0})
    (hseg : segment ℝ z az ⊆ placedBand Vd x {0})
    (htr : IsTrack (triangleFill R) B τz bz (F az)) (hbz : triangleFill R bz bz bz) :
    ∃ (v : List (Fin (d₁.1 + 1))) (k : ℕ) (l r : List (Fin (dY.1 + 1))),
      IsSheetWalk d₁ q (placedBand Vd x {0}) f₁ pos {i | z i ≠ 0 ∨ az i ≠ 0} v (A z) (A az) ∧
      k ≤ 2 * ((w + 1) * (4 * w + 2) + B + 1) ∧
      SlideWalk (listFace dY) (IsCrossed V y) (f₁ (A z), f₁ (A' z)) (κ bz) k l r ∧
      walkProd σ l = walkProd (fun i i' => walkProd σ (π₁ i i')) v *
        (walkProd σ (τz.map fun p => (κ p).1))⁻¹ := by
  obtain ⟨hAf, hA'f, hAne, hAtw, -, -⟩ := hB.lift z hz
  obtain ⟨-, haA'f, haAne, haAtw, -, -⟩ := hB.lift az hazU
  obtain ⟨v, hv, hvlen⟩ := hB.connected z hz az hazU hseg
  obtain ⟨k₁, hk₁, l₁, r₁, hsl₁, hval₁⟩ := hU.exists_sheetSlide hσ hv.head hv.last
    hv.chain (fun c hc => (hv.sheet c hc).2.1) hAf hA'f hAne hAtw haA'f haAne haAtw
  have hRrel := isFaceRel_triangleFill R
  have hself := hRrel.self_of_mem htr.head hbz (htr.chain.imp fun p p' h =>
    hRrel.dup h.1) (F az) (List.mem_of_mem_getLast? htr.last)
  obtain ⟨k₂, hk₂, l₂, r₂, hsl₂, n, hn⟩ := hwalk τz.reverse (F az) bz hself
    htr.reverse.head htr.reverse.last (htr.reverse.chain.imp fun p p' h => hRrel.dup h.1)
  rw [hB.middle_pair az hazU] at hsl₂
  refine ⟨v, k₁ + k₂, _, _, hv, ?_, hsl₁.trans hsl₂, ?_⟩
  · have h1 : τz.reverse.length ≤ B := htr.reverse.length_le
    have h2 : w * v.length ≤ (w + 1) * (4 * w + 2) := Nat.mul_le_mul (Nat.le_succ w) hvlen
    omega
  · rw [walkProd_join_tail σ hsl₁.ends.2.1 hsl₂.ends.1, hval₁,
      ← walkProd_reverse σ hσ.inv, ← List.map_reverse]
    rw [hσ.eq_of_moves hn]

/-- The values of a null square of the surface. -/
theorem IsWalkValue.square_value (hσ : IsWalkValue (listFace dY) σ)
    (hface : ∀ z₁ z₂ z₃, triangleFill R z₁ z₂ z₃ → listFace dY (κ z₁).1 (κ z₂).1 (κ z₃).1)
    {B B' n : ℕ} {b b' e e' : Fin (dY.1 + 1) → ℝ} {t t' p : List (Fin (dY.1 + 1) → ℝ)}
    (ht : IsTrack (triangleFill R) B t b e) (ht' : IsTrack (triangleFill R) B' t' b' e')
    (hp : p.head? = some e ∧ p.getLast? = some e')
    (hn : MovesWithin (triangleFill R) n (t ++ (p ++ (t'.reverse ++ [b]))) [b]) :
    walkProd σ (t.map fun p => (κ p).1) * walkProd σ (p.map fun p => (κ p).1) *
      (walkProd σ (t'.map fun p => (κ p).1))⁻¹ = σ (κ b).1 (κ b').1 := by
  have h := hσ.eq_of_moves (hn.map (g := fun p => (κ p).1) hface)
  simp only [List.map_append, List.map_singleton, List.map_reverse] at h
  rw [hσ.walkProd_append (a := (κ e).1)
      (by simp [List.getLast?_map, ht.last])
      (by simp [List.head?_append, List.head?_map, hp.1]),
    hσ.walkProd_append (a := (κ e').1)
      (by simp [List.getLast?_map, hp.2])
      (by simp [List.head?_append, List.head?_reverse, List.getLast?_map, ht'.last]),
    walkProd_join σ (x := (κ b').1) [(κ b).1]
      (by simp [List.getLast?_reverse, List.head?_map, ht'.head]),
    walkProd_reverse σ hσ.inv, walkProd_cons_cons, walkProd_singleton, mul_one,
    hσ.inv (κ b).1 (κ b').1] at h
  exact mul_inv_eq_one.1 (by simpa [mul_assoc] using h)

/-- **The certificate.**  On a common triangulation of the pieces and the band faces every vertex
has a short slide walk from its twins to a crossed edge of its image, with squares of value one. -/
theorem IsSurfaceBinding.exists_certificate {N B : ℕ}
    {G₀ : (Fin (d.1 + 1) → ℝ) → Fin (dY.1 + 1) → ℝ}
    {Gx : EuclideanSpace ℝ (Fin 3) → Fin (dY.1 + 1) → ℝ}
    {T₂ : Finset (Finset (Fin (d.1 + 1) → ℝ))}
    {a : (Fin (d.1 + 1) → ℝ) → Fin (d.1 + 1) → ℝ}
    {b : (Fin (d.1 + 1) → ℝ) → Fin (dY.1 + 1) → ℝ}
    {τ : (Fin (d.1 + 1) → ℝ) → List (Fin (dY.1 + 1) → ℝ)}
    (hp : IsMatchedPiece s dY X g d P f π₀)
    (hswap : ∀ a b, IsCrossed V y a b → (pos b a ↔ ¬ pos a b))
    (hside : ∀ p r, IsSlide (listFace dY) (IsCrossed V y) p r → (pos p.1 p.2 ↔ pos r.1 r.2))
    (hU : IsPulledCut w dY V y X d P f Vd x d₁ L q f₁ π₁)
    (hσ : IsWalkValue (listFace dY) σ)
    (hB : IsSurfaceBinding w dY d Vd (placedBand Vd x {0}) d₁ q f₁ π₁ pos σ T R κ A A' F π)
    (hTcard : ∀ t ∈ T, t.card = 3)
    (hcover : (⋃ t ∈ T, convexHull ℝ (t : Set (Fin (d.1 + 1) → ℝ))) = placedBand Vd x {0})
    (htetra : ∀ t ∈ T, ∃ u : Fin (tetraList d).length, ∀ z ∈ t, ∀ i, z i ≠ 0 → i ∈ range (Vd u))
    (hRtetra : ∀ r ∈ R, ∃ u : Fin (tetraList dY).length, ∀ z ∈ r, ∀ i, z i ≠ 0 → i ∈ range (V u))
    (hface : ∀ z₁ z₂ z₃, triangleFill R z₁ z₂ z₃ → listFace dY (κ z₁).1 (κ z₂).1 (κ z₃).1)
    (hmid : ∀ r ∈ TriangleSurface.vertices R, r = edgeMiddle (κ r))
    (hwalk : ∀ v : List (Fin (dY.1 + 1) → ℝ), ∀ z z', triangleFill R z z z → v.head? = some z →
      v.getLast? = some z' → v.IsChain (fun p q => triangleFill R p p q) →
      ∃ k ≤ 2 * v.length, ∃ l r, SlideWalk (listFace dY) (IsCrossed V y) (κ z) (κ z') k l r ∧
        ∃ n, MovesWithin (listFace dY) n (v.map fun p => (κ p).1) l)
    (hT₂ : ∀ t ∈ T₂, AffineIndependent ℝ ((↑) : t → Fin (d.1 + 1) → ℝ))
    (hcover₂ : (⋃ t ∈ T₂, convexHull ℝ (t : Set (Fin (d.1 + 1) → ℝ))) = placedBand Vd x {0})
    (hpiece : ∀ t ∈ T₂, ∃ t' ∈ T, ∃ r ∈ R,
      convexHull ℝ (t : Set (Fin (d.1 + 1) → ℝ)) ⊆ convexHull ℝ (t' : Set _) ∧
        G₀ '' convexHull ℝ (t : Set (Fin (d.1 + 1) → ℝ)) ⊆ convexHull ℝ (r : Set _) ∧
        ∃ M : (Fin (d.1 + 1) → ℝ) →ᵃ[ℝ] (Fin (dY.1 + 1) → ℝ),
          EqOn G₀ M (convexHull ℝ (t : Set (Fin (d.1 + 1) → ℝ))))
    (ha : ∀ z ∈ placedBand Vd x {0}, ∃ t ∈ T, ∃ u, IsWeight t u ∧
      ∑ p ∈ t, u p • p = z ∧ 0 < u (a z))
    (hb : ∀ z ∈ placedBand Vd x {0}, ∃ r ∈ R, ∃ v, IsWeight r v ∧
      ∑ p ∈ r, v p • p = G₀ z ∧ 0 < v (b z))
    (hτ : ∀ z ∈ placedBand Vd x {0}, IsTrack (triangleFill R) B (τ z) (b z) (F (a z)))
    (hτb : ∀ z ∈ placedBand Vd x {0}, P z ∈ frontier X →
      b z = F (a z) ∧ τ z = [F (a z)])
    (hsq : ∀ t ∈ T₂, ∀ z ∈ convexHull ℝ (t : Set (Fin (d.1 + 1) → ℝ)),
      ∀ z' ∈ convexHull ℝ (t : Set (Fin (d.1 + 1) → ℝ)),
      (∃ t' ∈ T, a z ∈ t' ∧ a z' ∈ t') ∧ (∃ r ∈ R, b z ∈ r ∧ b z' ∈ r) ∧
      ∃ m, MovesWithin (triangleFill R) m
        (τ z ++ (π (a z) (a z') ++ ((τ z').reverse ++ [b z]))) [b z])
    (hG : ∀ z ∈ placedBand Vd x {0}, Gx (P z) = G₀ z)
    (hcard : ((2 * ((T₂.card + w) * (2 ^ 4 * (d.1 + 2))) + 1) ^ (d.1 + 1) + 1) ^ (d.1 + 2) ≤ N)
    (hlen : 2 * ((w + 1) * (4 * w + 2) + B + 1) ≤ N) :
    ∃ (T' : Finset (Finset (Fin (d.1 + 1) → ℝ)))
      (κ' : (Fin (d.1 + 1) → ℝ) → Fin (dY.1 + 1) × Fin (dY.1 + 1))
      (c c' : (Fin (d.1 + 1) → ℝ) → Fin (d₁.1 + 1))
      (l r : (Fin (d.1 + 1) → ℝ) → List (Fin (dY.1 + 1))),
    T'.card ≤ N ∧
    (⋃ t ∈ T', convexHull ℝ (t : Set (Fin (d.1 + 1) → ℝ))) = placedBand Vd x {0} ∧
    (∀ t ∈ T', t.card ≤ 3 ∧ AffineIndependent ℝ ((↑) : t → Fin (d.1 + 1) → ℝ) ∧
      ∃ m ∈ d₁.2, ∀ z ∈ t, ∃ u : Fin (d₁.1 + 1) → ℝ, u ∈ stdSimplex ℝ (Fin (d₁.1 + 1)) ∧
        (∀ i : Fin (d₁.1 + 1), (i : ℕ) ∉ m → u i = 0) ∧ q u = z ∧ u (c z) ≠ 0) ∧
    (∀ t ∈ T', ∀ t' ∈ T', convexHull ℝ (t : Set (Fin (d.1 + 1) → ℝ)) ∩ convexHull ℝ (t' : Set _) ⊆
      convexHull ℝ ((t : Set (Fin (d.1 + 1) → ℝ)) ∩ t')) ∧
    (∀ t ∈ T', ∃ M : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] (Fin (dY.1 + 1) → ℝ),
      EqOn Gx M (P '' convexHull ℝ (t : Set (Fin (d.1 + 1) → ℝ)))) ∧
    (∀ t ∈ T', ∃ e : Fin (tetraList dY).length, ∀ z ∈ t, ∀ i, Gx (P z) i ≠ 0 → i ∈ range (V e)) ∧
    (∀ t ∈ T', ∀ z ∈ t, Gx (P z) (κ' z).1 ≠ 0 ∧ Gx (P z) (κ' z).2 ≠ 0 ∧ c z ≠ c' z ∧
      IsTwin q (c z) (c' z) ∧ (c' z : ℕ) ∈ d₁.2.flatten ∧ ∃ k ≤ N,
        SlideWalk (listFace dY) (IsCrossed V y) (f₁ (c z), f₁ (c' z)) (κ' z) k (l z) (r z)) ∧
    (∀ t ∈ T', ∀ z ∈ t, ∀ z' ∈ t, ∃ n, MovesWithin (listFace dY) n
      ((l z).reverse ++ (π₁ (c z) (c z')).tail ++ (l z').tail) [(κ' z).1, (κ' z').1]) ∧
    ∀ t ∈ T', ∀ z ∈ t, P z ∈ frontier X →
      ∃ n, MovesWithin (listFace dY) n (l z) [f₁ (c z), (κ' z).1] := by
  classical
  obtain ⟨Tb, a₀, a₀', -, hTbcard, hcoverb, hliftb, hmemb, -, -⟩ := hU.exists_bandFaces hswap hside
  set U := placedBand Vd x {0} with hUdef
  have hsymm : ∀ {i i'}, listFace dY i i i' → listFace dY i' i' i := fun h =>
    hσ.isFaceRel.dup (hσ.isFaceRel.swap (hσ.isFaceRel.rot h))
  have hUd : ∀ z ∈ U, z ∈ tetrahedraSpace d := fun z hz => by
    obtain ⟨-, -, -, -, -, u, hu, rfl, -⟩ := hB.lift z hz
    exact hU.mapsTo_collapse hu.1
  have hnn : ∀ z ∈ U, ∀ i, 0 ≤ z i := fun z hz => (nonneg_of_mem_tetrahedraSpace (hUd z hz)).1
  have hTU : ∀ {t}, t ∈ T → ∀ {z}, z ∈ t → z ∈ U := fun {t} ht {z} hz =>
    hcover ▸ mem_biUnion ht (subset_convexHull ℝ _ hz)
  have hTbU : ∀ {t}, t ∈ Tb → ∀ z ∈ t, z ∈ U := fun {t} ht z hz =>
    hcoverb ▸ mem_biUnion ht (subset_convexHull ℝ _ hz)
  -- carriers
  have hcarrier : ∀ z ∈ U, a z ∈ U ∧ (∀ i, a z i ≠ 0 → z i ≠ 0) ∧ segment ℝ z (a z) ⊆ U := by
    intro z hz
    obtain ⟨t, ht, u, hu, hsum, hpos⟩ := ha z hz
    have hat : a z ∈ t := by_contra fun h => hpos.ne' (hu.support _ h)
    refine ⟨hTU ht hat, fun i hi => hsum ▸ sum_smul_apply_ne_zero hu.nonneg
      (fun p hp => hnn p (hTU ht hp)) hat hpos.ne' hi, fun p hp => ?_⟩
    exact hcover ▸ mem_biUnion ht ((convex_convexHull ℝ _).segment_subset
      (mem_convexHull_iff_exists_weight.2 ⟨u, hu, hsum⟩) (subset_convexHull ℝ _ hat) hp)
  have hbv : ∀ z ∈ U, triangleFill R (b z) (b z) (b z) ∧ G₀ z (κ (b z)).1 ≠ 0 ∧
      G₀ z (κ (b z)).2 ≠ 0 := by
    intro z hz
    obtain ⟨r, hr, v, hv, hsum, hpos⟩ := hb z hz
    have hbr : b z ∈ r := by_contra fun h => hpos.ne' (hv.support _ h)
    have hvert : ∀ p ∈ r, p ∈ TriangleSurface.vertices R := fun p hp =>
      TriangleSurface.mem_vertices.2 ⟨r, hr, hp⟩
    have hnn' : ∀ p ∈ r, ∀ i, 0 ≤ p i := fun p hp i => by
      rw [hmid p (hvert p hp)]
      simp only [edgeMiddle, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split_ifs <;> norm_num
    have hkey : ∀ i, b z i ≠ 0 → G₀ z i ≠ 0 := fun i hi =>
      hsum ▸ sum_smul_apply_ne_zero hv.nonneg hnn' hbr hpos.ne' hi
    refine ⟨⟨r, hr, hbr, hbr, hbr⟩, hkey _ ?_, hkey _ ?_⟩ <;>
      rw [congrFun (hmid _ (hvert _ hbr))] <;>
      simp only [edgeMiddle, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
        Pi.single_apply] <;> split_ifs <;> norm_num
  -- the walks
  have hdata : ∀ z, ∃ (v : List (Fin (d₁.1 + 1))) (k : ℕ) (l r : List (Fin (dY.1 + 1))), z ∈ U →
      IsSheetWalk d₁ q U f₁ pos {i | z i ≠ 0 ∨ a z i ≠ 0} v (A z) (A (a z)) ∧ k ≤ N ∧
      SlideWalk (listFace dY) (IsCrossed V y) (f₁ (A z), f₁ (A' z)) (κ (b z)) k l r ∧
      walkProd σ l = walkProd (fun i i' => walkProd σ (π₁ i i')) v *
        (walkProd σ ((τ z).map fun p => (κ p).1))⁻¹ := by
    intro z
    by_cases hz : z ∈ U
    · obtain ⟨hazU, -, hseg⟩ := hcarrier z hz
      obtain ⟨v, k, l, r, h⟩ := hB.exists_vertexWalk hσ hU hwalk hz hazU hseg
        (hτ z hz) (hbv z hz).1
      exact ⟨v, k, l, r, fun _ => ⟨h.1, h.2.1.trans hlen, h.2.2⟩⟩
    · exact ⟨[], 0, [], [], fun h => absurd h hz⟩
  choose sw kk ll rr hdat using hdata
  -- the triangulation
  have h₂ : ∀ t ∈ T₂, t.card ≤ 4 := fun t ht => by
    obtain ⟨t', ht', -, -, hsub, -⟩ := hpiece t ht
    refine ((hT₂ t ht).card_le_card_of_subset_affineSpan (t := t') fun p hp => ?_).trans
      (by rw [hTcard t' ht']; norm_num)
    exact convexHull_subset_affineSpan _ (hsub (subset_convexHull ℝ _ hp))
  have hb₄ : ∀ t ∈ Tb, t.card ≤ 4 := fun t ht => by
    obtain ⟨m, hm, ham⟩ := hmemb t ht
    refine (Finset.card_le_card_of_injOn (fun z => (a₀ z : ℕ)) (t := m.toFinset)
      (fun z hz => List.mem_toFinset.2 (ham z hz)) fun z hz z' hz' e => ?_).trans
      ((List.toFinset_card_le m).trans (hU.isList m hm).1.le)
    rw [← (hliftb t ht z hz).1, ← (hliftb t ht z' hz').1, Fin.ext e]
  obtain ⟨T', hT'card, hT'cover, hT'glue, hT'⟩ := exists_common_refinement h₂ hb₄ hcover₂ hcoverb
  have hT'U : ∀ {t}, t ∈ T' → convexHull ℝ (t : Set (Fin (d.1 + 1) → ℝ)) ⊆ U := fun {t} ht p hp =>
    hT'cover ▸ mem_biUnion ht hp
  have hmemU : ∀ {t}, t ∈ T' → ∀ {z}, z ∈ t → z ∈ U := fun {t} ht {z} hz =>
    hT'U ht (subset_convexHull ℝ _ hz)
  -- a lift of each vertex in one member
  have hmember : ∀ {t}, t ∈ T' → ∃ m ∈ d₁.2, ∀ z ∈ t, ∃ u : Fin (d₁.1 + 1) → ℝ,
      u ∈ stdSimplex ℝ (Fin (d₁.1 + 1)) ∧ (∀ i : Fin (d₁.1 + 1), (i : ℕ) ∉ m → u i = 0) ∧
        q u = z ∧ u (A z) ≠ 0 ∧ (A z : ℕ) ∈ m := fun {t} ht => by
    obtain ⟨-, -, tb, htb, hsub⟩ := hT' t ht
    obtain ⟨m, hm, ham⟩ := hmemb tb htb
    refine ⟨m, hm, fun z hz => ?_⟩
    obtain ⟨μ, hμ, hsum⟩ :=
      mem_convexHull_iff_exists_weight.1 (hsub (subset_convexHull ℝ _ hz))
    obtain ⟨hS, hqS⟩ := hU.sum_lift_mem_endSheet (hliftb tb htb) (hTbU htb) hm ham hμ
    obtain ⟨-, -, -, -, -, u, hu, hqu, hne⟩ := hB.lift z (hmemU ht hz)
    obtain ⟨_, -, huniq⟩ := hU.existsUnique_endSheet hside hswap (z := z) (hmemU ht hz)
    have he := (huniq u ⟨hu, hqu⟩).trans (huniq _ ⟨hS, hqS.trans hsum⟩).symm
    have hout : ∀ i : Fin (d₁.1 + 1), (i : ℕ) ∉ m → u i = 0 := fun i hi => by
      rw [he, Finset.sum_apply]
      exact Finset.sum_eq_zero fun p hp => by
        simp [Pi.single_eq_of_ne (M := fun _ => ℝ) (fun e : i = a₀ p => hi (e ▸ ham p hp))]
    obtain ⟨-, -, hu1, -⟩ := NormalSurfaces.Conjugacy.mem_tetrahedraSpace.1 hu.1
    exact ⟨u, hu1, hout, hqu, hne, not_not.1 fun h => hne (hout _ h)⟩
  refine ⟨T', fun z => κ (b z), A, A', ll, rr, ?_, ?_, fun t ht => ⟨?_, ?_, ?_⟩, ?_,
    fun t ht => ?_, fun t ht => ?_, fun t ht z hz => ?_, fun t ht z hz z' hz' => ?_,
    fun t ht z hz hfr => ?_⟩
  · refine hT'card.trans (le_trans ?_ hcard)
    simp only [Module.finrank_fin_fun]
    gcongr
  · exact hT'cover
  · obtain ⟨-, ⟨t₂, ht₂, hsub⟩, -⟩ := hT' t ht
    obtain ⟨t', ht', -, -, hsub', -⟩ := hpiece t₂ ht₂
    refine ((hT' t ht).1.card_le_card_of_subset_affineSpan (t := t') fun p hp => ?_).trans
      (hTcard t' ht').le
    exact convexHull_subset_affineSpan _ (hsub' (hsub (subset_convexHull ℝ _ hp)))
  · exact (hT' t ht).1
  · obtain ⟨m, hm, h⟩ := hmember ht
    exact ⟨m, hm, fun z hz => (h z hz).imp fun u hu => ⟨hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1⟩⟩
  · exact hT'glue
  · -- affine pieces
    obtain ⟨-, ⟨t₂, ht₂, hsub⟩, -⟩ := hT' t ht
    obtain ⟨-, -, -, -, -, -, M, hM⟩ := hpiece t₂ ht₂
    obtain ⟨Q, hQ⟩ := exists_affine_leftInverse (convex_convexHull ℝ (t : Set (Fin (d.1 + 1) → ℝ)))
      P.toAffineMap fun p₁ hp₁ p₂ hp₂ e => hp.injOn (hUd p₁ (hT'U ht hp₁))
        (hUd p₂ (hT'U ht hp₂)) e
    refine ⟨M.comp Q, ?_⟩
    rintro - ⟨p, hp', rfl⟩
    rw [hG p (hT'U ht hp'), hM (hsub hp'), AffineMap.comp_apply]
    exact congrArg M (hQ p hp').symm
  · obtain ⟨-, ⟨t₂, ht₂, hsub⟩, -⟩ := hT' t ht
    obtain ⟨-, -, r, hr, -, himage, -⟩ := hpiece t₂ ht₂
    obtain ⟨e, he⟩ := hRtetra r hr
    refine ⟨e, fun z hz i hi => ?_⟩
    obtain ⟨v, hv, hsum⟩ := mem_convexHull_iff_exists_weight.1
      (himage (mem_image_of_mem G₀ (hsub (subset_convexHull ℝ _ hz))))
    rw [hG z (hmemU ht hz), ← hsum, Finset.sum_apply] at hi
    obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
    exact he p hp i (right_ne_zero_of_mul hne)
  · have hzU := hmemU ht hz
    obtain ⟨-, hA'f, hne, htw, -, -⟩ := hB.lift z hzU
    obtain ⟨-, hk, hsl, -⟩ := hdat z hzU
    rw [hG z hzU]
    exact ⟨(hbv z hzU).2.1, (hbv z hzU).2.2, hne, htw, hA'f, kk z, hk, hsl⟩
  · -- squares
    obtain ⟨m, hm, hmv⟩ := hmember ht
    have hcc : listFace d₁ (A z) (A z) (A z') := by
      obtain ⟨-, -, -, -, -, h1⟩ := hmv z hz
      obtain ⟨-, -, -, -, -, h2⟩ := hmv z' hz'
      exact ⟨m, hm, h1, h1, h2⟩
    obtain ⟨-, ⟨t₂, ht₂, hsub⟩, -⟩ := hT' t ht
    have hzt := hsub (subset_convexHull ℝ _ hz)
    have hzt' := hsub (subset_convexHull ℝ _ hz')
    obtain ⟨⟨t', ht', hat, hat'⟩, ⟨r, hr, hbr, hbr'⟩, n, hn⟩ := hsq t₂ ht₂ z hzt z' hzt'
    have hzU := hmemU ht hz
    have hzU' := hmemU ht hz'
    obtain ⟨hsw, -, hsl, hval⟩ := hdat z hzU
    obtain ⟨hsw', -, hsl', hval'⟩ := hdat z' hzU'
    -- the walk of the band vertices between the two vertices of the surface
    obtain ⟨t₁, ht₁, -, -, hsub₁, -⟩ := hpiece t₂ ht₂
    obtain ⟨u, hu⟩ := htetra t₁ ht₁
    have hrange : ∀ p ∈ convexHull ℝ (t₂ : Set (Fin (d.1 + 1) → ℝ)), ∀ i, p i ≠ 0 →
        i ∈ range (Vd u) := fun p hp i hi => by
      obtain ⟨μ, hμ, hsum⟩ := mem_convexHull_iff_exists_weight.1 (hsub₁ hp)
      rw [← hsum, Finset.sum_apply] at hi
      obtain ⟨p', hp', hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
      exact hu p' hp' i (right_ne_zero_of_mul hne)
    have hr₁ : ∀ i, z i ≠ 0 ∨ a z i ≠ 0 → i ∈ range (Vd u) := fun i hi =>
      hrange z hzt i (hi.elim id ((hcarrier z hzU).2.1 i))
    have hr₂ : ∀ i, z' i ≠ 0 ∨ a z' i ≠ 0 → i ∈ range (Vd u) := fun i hi =>
      hrange z' hzt' i (hi.elim id ((hcarrier z' hzU').2.1 i))
    have hrev₀ : (sw z).reverse.head? = some (A (a z)) := by rw [List.head?_reverse, hsw.last]
    have hrev₁ : (sw z).reverse.getLast? = some (A z) := by rw [List.getLast?_reverse, hsw.head]
    have hwalk₂ : IsSheetWalk d₁ q U f₁ pos (range (Vd u)) ((sw z).reverse ++ sw z')
        (A (a z)) (A (a z')) := by
      refine ⟨by simp [List.head?_append, hrev₀], by simp [List.getLast?_append, hsw'.last],
        (List.isChain_reverse.2 (hsw.chain.imp fun i i' h => ?_)).append hsw'.chain ?_, ?_, ?_⟩
      · obtain ⟨m, hm, hi, -, hi'⟩ := h
        exact ⟨m, hm, hi', hi', hi⟩
      · intro i hi i' hi'
        rw [hrev₁, Option.mem_def, Option.some.injEq] at hi
        rw [hsw'.head, Option.mem_def, Option.some.injEq] at hi'
        exact hi ▸ hi' ▸ hcc
      · intro i hi
        rcases List.mem_append.1 hi with hi | hi
        exacts [hsw.sheet i (List.mem_reverse.1 hi), hsw'.sheet i hi]
      · intro i hi k hk
        rcases List.mem_append.1 hi with hi | hi
        exacts [hr₁ k (hsw.support i (List.mem_reverse.1 hi) k hk), hr₂ k (hsw'.support i hi k hk)]
    have hvalue := hB.value (a z) (a z') ⟨t', ht', hat, hat, hat'⟩ u _ (fun i hi => hi.elim
      (fun h => hr₁ i (.inr h)) fun h => hr₂ i (.inr h)) hwalk₂
    obtain ⟨tl, htl⟩ := exists_eq_cons hsw'.head
    rw [walkProd_join (fun i i' => walkProd σ (π₁ i i')) _ hrev₁, htl, walkProd_cons_cons,
      ← htl, hB.value_reverse _ hsw.chain] at hvalue
    -- the square of the surface
    obtain ⟨N₀, hπ⟩ := hB.isWalkMap
    have hsq' := hσ.square_value hface (hτ z hzU) (hτ z' hzU') (hπ.ends (a z) (a z'))
      hn
    -- the walk of the square
    have hch := hsl.isChain_left hσ.isFaceRel
    have hrch : (ll z).reverse.IsChain fun i i' => listFace dY i i i' :=
      List.isChain_reverse.2 (hch.imp fun _ _ h => hsymm h)
    have hπc : (π₁ (A z) (A z')).IsChain fun i i' => listFace dY i i i' :=
      (hU.isWalkMap.walk _ _ hcc).1.imp fun _ _ h => h.1
    have hl₁ : (ll z).reverse.getLast? = some (f₁ (A z)) := by
      rw [List.getLast?_reverse, hsl.ends.1]
    have hc₁ := isChain_join hrch hl₁ hπc (hU.isWalkMap.ends _ _).1
    have hm₁ := getLast?_join hl₁ (hU.isWalkMap.ends (A z) (A z')).1
      (hU.isWalkMap.ends _ _).2
    have hc₂ := isChain_join hc₁ hm₁ (hsl'.isChain_left hσ.isFaceRel) hsl'.ends.1
    have hm₂ := getLast?_join hm₁ hsl'.ends.1 hsl'.ends.2.1
    refine hσ.moves (hface _ _ _ ⟨r, hr, hbr, hbr, hbr⟩)
      (by simp [List.head?_append, List.head?_reverse, hsl.ends.2.1]) rfl hm₂ (by simp) hc₂
      (List.isChain_pair.2 (hface _ _ _ ⟨r, hr, hbr, hbr, hbr'⟩)) ?_
    rw [walkProd_join_tail σ hm₁ hsl'.ends.1,
      walkProd_join_tail σ hl₁ (hU.isWalkMap.ends _ _).1, walkProd_reverse σ hσ.inv, hval,
      hval', walkProd_cons_cons, walkProd_singleton, mul_one, ← hsq', hvalue]
    group
  · -- on the frontier
    have hzU := hmemU ht hz
    obtain ⟨hsw, -, hsl, hval⟩ := hdat z hzU
    obtain ⟨hbz, hτz⟩ := hτb z hzU hfr
    obtain ⟨hazU, hsupp, -⟩ := hcarrier z hzU
    obtain ⟨hv, hf⟩ := hU.walkProd_frontier hp hσ (hUd z hzU) hfr hsw.head hsw.last hsw.chain
      fun i hi => by
        obtain ⟨m, hm, -, hm'⟩ :=
          NormalSurfaces.Conjugacy.mem_tetrahedraSpace.1 (hsw.sheet i hi).1
        exact ⟨List.mem_flatten.2 ⟨m, hm, not_not.1 fun h => by simpa using hm' i h⟩,
          fun k hk => (hsw.support i hi k hk).elim id (hsupp k)⟩
    have hend : (κ (b z)).1 = f₁ (A (a z)) := by rw [hbz, hB.middle_pair (a z) hazU]
    refine hσ.moves (hσ.isFaceRel.dup (hσ.isFaceRel.dup (hσ.isFaceRel.rot hf))) hsl.ends.1 rfl
      hsl.ends.2.1 (by simp) (hsl.isChain_left hσ.isFaceRel)
      (List.isChain_pair.2 (by rw [hend]; exact hf)) ?_
    rw [hval, hv, hτz, List.map_singleton, walkProd_singleton, inv_one, mul_one, hend,
      walkProd_cons_cons, walkProd_singleton, mul_one]

end LowDimensionalTopology.Tower
