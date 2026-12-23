/-
Pieces over one target made matched by one subdivision of it.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.CutRetriangulate
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Matched
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.MatchedSource
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.MatchedWalks
import Canon.Lemmas.LowDimensionalTopology.Tower.InversePieces

/-!
# Matching two pieces

The weights and the functions of the images of the small faces of both frontiers cut the target
into cells.  Points of the cells subdivide the target, and each piece has a subdivision that
carries its frontier simplicially onto the boundary of that of the target, with the walks to it.

## Main results

* `LowDimensionalTopology.Tower.exists_matched_pieces`: two pieces over one target, matched.
-/

open Set Function AbstractSimplicialComplex NormalSurfaces NormalSurfaces.Retriangulate Manifold3
open Diagram (iteratedExp)
open NormalSurfaces.Conjugacy (faceSet mem_faceSet convex_faceSet)

noncomputable section

namespace LowDimensionalTopology.Tower

variable {s T : ℕ} {dY dR d : ℕ × List (List ℕ)} {X : Set (EuclideanSpace ℝ (Fin 3))}
  {g : EuclideanSpace ℝ (Fin 3) → Fin (dY.1 + 1) → ℝ}
  {P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)}
  {f : Fin (d.1 + 1) → Fin (dY.1 + 1)} {π : Fin (d.1 + 1) → Fin (d.1 + 1) → List (Fin (dY.1 + 1))}
  {R : (Fin (dR.1 + 1) → ℝ) →ₗ[ℝ] Fin (dY.1 + 1) → ℝ}

/-- The inverse of a subdivision: continuous, with boundedly many pieces, and onto the edge. -/
theorem IsSubdividedTarget.inverse (hR : IsSubdividedTarget T dY dR R) (hlab : dY.1 ≤ T) :
    ContinuousOn (invFunOn R (tetrahedraSpace dR)) (tetrahedraSpace dY) ∧
      HasPiecesOn (T * 3 ^ (T + 1)) (invFunOn R (tetrahedraSpace dR)) (tetrahedraSpace dY) ∧
      BijOn (invFunOn R (tetrahedraSpace dR)) (edgeSet (tetrahedraSpace dY))
        (edgeSet (tetrahedraSpace dR)) := by
  classical
  have : CompactSpace (tetrahedraSpace dR) := compactSpace_tetrahedraSpace
  have hcont : Continuous ((tetrahedraSpace dR).domRestrict R) :=
    R.continuous_of_finiteDimensional.comp continuous_subtype_val
  have hemb : Topology.IsEmbedding ((tetrahedraSpace dR).domRestrict R) :=
    (hcont.isClosedEmbedding fun a b h => Subtype.ext (hR.injOn a.2 b.2 h)).isEmbedding
  set G := invFunOn R (tetrahedraSpace dR)
  have hleft : ∀ z ∈ tetrahedraSpace dR, G (R z) = z := fun z hz =>
    hR.injOn.leftInvOn_invFunOn hz
  obtain ⟨φ, hφ⟩ := exists_homeomorph_image hemb
  refine ⟨?_, ?_, ?_⟩
  · rw [← hR.image_eq, continuousOn_iff_continuous_domRestrict]
    convert continuous_subtype_val.comp φ.symm.continuous using 1
    funext y
    obtain ⟨z, rfl⟩ := φ.surjective y
    simp [hφ, hleft _ z.2]
  · let Z : Fin (tetraList dR).length → Set (Fin (dR.1 + 1) → ℝ) :=
      fun t => faceSet dR.1 (tetraList dR)[(t : ℕ)]
    have hZ : (⋃ t, Z t) = tetrahedraSpace dR := by
      ext u
      simp only [mem_iUnion, mem_space_iff_faceSet, Z]
      constructor
      · rintro ⟨t, ht⟩
        obtain ⟨l, hl, he⟩ := mem_tetraList.1 (List.getElem_mem t.isLt)
        rw [← he, faceSet_sortLabels] at ht
        exact ⟨l, hl, ht⟩
      · rintro ⟨l, hl, hu⟩
        obtain ⟨t, ht, he⟩ := List.getElem_of_mem (mem_tetraList.2 ⟨l, hl, rfl⟩)
        exact ⟨⟨t, ht⟩, by rwa [he, faceSet_sortLabels]⟩
    have h := HasPiecesOn.invFunOn (f := R) (P := Z) (fun t => convex_faceSet _ _)
      (hasPiecesOn_affine R.toAffineMap _)
      (fun t => R.continuous_of_finiteDimensional.continuousOn) (by rw [hZ]; exact hR.injOn)
    rw [hZ, hR.image_eq, Module.finrank_fin_fun] at h
    exact h.mono (Nat.mul_le_mul hR.card_tetraList_le
      (Nat.pow_le_pow_right (by norm_num) (by simp; omega)))
  · rw [← hR.image_eq, edgeSet_image hemb]
    exact (hR.injOn.mono (edgeSet_subset _)).bijOn_image.symm
      ⟨by
        rintro _ ⟨z, hz, rfl⟩
        rw [hleft z (edgeSet_subset _ hz)], fun z hz => hleft z (edgeSet_subset _ hz)⟩

/-- **One side.**  A subdivided target that holds the images of the faces of a frontier as closed
unions of cells has the piece matched over it. -/
theorem IsPulledPiece.exists_matched_side {κ : Type*} [Fintype κ]
    {φ : κ → (Fin (dY.1 + 1) → ℝ) →ᵃ[ℝ] ℝ} (h : IsPulledPiece s dY X g d P f π) (hlab : dY.1 ≤ T)
    (hsT : s ≤ T)
    (hφ : ∀ S : Finset (Fin (d.1 + 1)), S.card ≤ 4 →
      IsSignClosed φ (frontierLinear g P '' closedFace S))
    {lab : (κ → SignType) → Fin (dR.1 + 1)} {pt : (κ → SignType) → Fin (dY.1 + 1) → ℝ}
    (hpt : ∀ τ, IsCellOf φ (tetrahedraSpace dY) τ →
      pt τ ∈ tetrahedraSpace dY ∧ signsAt φ (pt τ) = τ ∧ R (Pi.single (lab τ) 1) = pt τ)
    (hchain : ∀ c : Finset (κ → SignType), c.Nonempty →
      (∀ τ ∈ c, IsCellOf φ (tetrahedraSpace dY) τ) →
      (∀ τ ∈ c, ∀ τ' ∈ c, IsSignFace τ τ' ∨ IsSignFace τ' τ) →
      ∃ m ∈ dR.2, ∀ τ ∈ c, (lab τ : ℕ) ∈ m)
    (hR : IsSubdividedTarget T dY dR R)
    (hsize : 4 * ((2 * (d.1 + 2 + Fintype.card κ) + 1) ^ (d.1 + 1) + 1) ^ (d.1 + 2) ≤ T)
    {N : ℕ} (hN : T * 3 ^ (T + 1) * s ≤ N ∧ 30 * (s + 1) * iteratedExp 3 (T + 10) ≤ N ∧ T ≤ N) :
    ∃ g₀ : EuclideanSpace ℝ (Fin 3) → Fin (dR.1 + 1) → ℝ, EqOn g (R ∘ g₀) (frontier X) ∧
      ∃ e Q φ ω, IsMatchedPiece N dR X g₀ e Q φ ω := by
  obtain ⟨e, Rs, ν, he, he1, he2, hinj, himg, hfront⟩ := h.exists_matched_source hφ hpt hchain
  have hRs : IsSubdividedTarget T d e Rs := ⟨he,
    ((length_tetraList_le e).trans he2).trans
      ((Nat.le_mul_of_pos_left _ (by norm_num)).trans hsize),
    he1.trans hsize, hinj, himg⟩
  obtain ⟨φ, ω, hmap, hequiv, hwalk⟩ :=
    h.exists_matched_walks hlab hR hRs ν fun w hw hfw => (hfront w hw hfw).2
  obtain ⟨hcont, hpieces, hbij⟩ := hR.inverse hlab
  set G := invFunOn R (tetrahedraSpace dR)
  have hgY : MapsTo g (frontier X) (tetrahedraSpace dY) := fun z hz =>
    edgeSet_subset _ (h.bijOn.mapsTo hz)
  have hRG : ∀ y ∈ tetrahedraSpace dY, R (G y) = y := fun y hy =>
    invFunOn_eq (hR.image_eq.superset hy)
  have hle := hN.2.1
  have hspace : MapsTo Rs (tetrahedraSpace e) (tetrahedraSpace d) :=
    fun w hw => himg.subset (mem_image_of_mem Rs hw)
  -- a point of the frontier goes to the combination of the matching labels
  have hcomb : ∀ w ∈ tetrahedraSpace e, P (Rs w) ∈ frontier X →
      G (g (P (Rs w))) = ∑ i, w i • (Pi.single (ν i) 1 : Fin (dR.1 + 1) → ℝ) := fun w hw hfw => by
    obtain ⟨-, hvert, hsum⟩ := hfront w hw hfw
    rw [← h.map_combination (hspace hw) hfw hvert]
    exact hR.injOn.leftInvOn_invFunOn hsum
  have hsingle : ∀ w ∈ tetrahedraSpace e, P (Rs w) ∈ frontier X → ∀ i, w i ≠ 0 →
      G (g (P (Rs (Pi.single i 1)))) = Pi.single (ν i) 1 := fun w hw hfw i hi => by
    obtain ⟨-, hvert, hsum⟩ := hfront w hw hfw
    obtain ⟨l, hl, hsl⟩ := mem_space_iff_faceSet.1 hsum
    obtain ⟨_, -, hwl⟩ := mem_space_iff_faceSet.1 hw
    rw [← (hvert i hi).2.2]
    exact hR.injOn.leftInvOn_invFunOn (faceSet_member_subset hl (single_mem_faceSet
      (mem_of_mem_faceSet hsl (combination_ne_zero hwl.1.1 ν hi))))
  obtain ⟨-, hnull, hpre, hto⟩ := (isPathEquivalence_iff hmap).1 hequiv
  refine ⟨G ∘ g, fun z hz => (hRG _ (hgY hz)).symm, e, P ∘ₗ Rs, φ, ω,
    { isList := he
      card_tetraList_le := hRs.card_tetraList_le.trans hN.2.2
      card_label_le := hRs.card_label_le.trans hN.2.2
      injOn := h.injOn.comp hinj hspace
      image_eq := by rw [LinearMap.coe_comp, image_comp, himg, h.image_eq]
      frontier_faces := fun u hu v hv hsub hfu => (hfront u hu hfu).1 v hv hsub
      isPolyhedronWith := h.isPolyhedronWith.mono (hsT.trans hN.2.2)
      subset_closure_interior := h.subset_closure_interior
      isManifold := h.isManifold
      isIrreducible := h.isIrreducible
      pieces := (hpieces.comp h.pieces hgY).mono hN.1
      linear_frontier := fun w hw hfw => ?_
      continuousOn := hcont.comp h.continuousOn hgY
      bijOn := hbij.comp h.bijOn
      isWalkMap := { hmap with
        walk := fun a b hab => ⟨(hmap.walk a b hab).1, (hmap.walk a b hab).2.trans (by omega)⟩
        face := fun a b c habc => (hmap.face a b c habc).mono hle }
      approximates := fun w hw hfw i hi => ?_
      walk_frontier := fun w hw hfw => (hwalk w hw hfw).2
      null_of_image := hnull
      exists_preimage := hpre
      exists_path_to := hto
      vertex_frontier := fun w hw hfw i hi => ?_ }⟩
  · show G (g (P (Rs w))) = ∑ i, w i • G (g (P (Rs (Pi.single i 1))))
    rw [hcomb w hw hfw]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : w i = 0
    · simp [hi]
    · rw [hsingle w hw hfw i hi]
  · show G (g (P (Rs w))) (φ i) ≠ 0
    obtain ⟨_, -, hwl⟩ := mem_space_iff_faceSet.1 hw
    rw [hcomb w hw hfw, (hwalk w hw hfw).1 i hi]
    exact combination_ne_zero hwl.1.1 ν hi
  · show G (g (P (Rs (Pi.single i 1)))) = _
    rw [hsingle w hw hfw i hi, (hwalk w hw hfw).1 i hi]

/-- The numbers of the functions and the sizes of the subdivisions are below a tower of two. -/
theorem matched_size_le {s n q : ℕ} (hn : n ≤ s) (hq : q ≤ 2 ^ (2 * s + 12)) :
    4 * ((2 * q + 1) ^ (n + 1) + 1) ^ (n + 2) ≤ iteratedExp 2 (s + 10) := by
  have h₁ : (2 * q + 1) ^ (n + 1) + 1 ≤ 2 ^ ((2 * s + 14) * (s + 1) + 1) := by
    have hb : 2 * q + 1 ≤ 2 ^ (2 * s + 14) := by
      have h4 : 2 ^ (2 * s + 14) = 4 * 2 ^ (2 * s + 12) := by ring
      have := Nat.one_le_two_pow (n := 2 * s + 12)
      omega
    have h := (Nat.pow_le_pow_left hb (n + 1)).trans
      (Nat.pow_le_pow_right (Nat.two_pow_pos _) (Nat.add_le_add_right hn 1))
    rw [← pow_mul] at h
    have h2 : 2 ^ ((2 * s + 14) * (s + 1) + 1) = 2 * 2 ^ ((2 * s + 14) * (s + 1)) := by ring
    have := Nat.one_le_two_pow (n := (2 * s + 14) * (s + 1))
    omega
  calc 4 * ((2 * q + 1) ^ (n + 1) + 1) ^ (n + 2)
      ≤ 2 ^ 2 * (2 ^ ((2 * s + 14) * (s + 1) + 1)) ^ (s + 2) :=
        Nat.mul_le_mul (by norm_num) ((Nat.pow_le_pow_left h₁ _).trans
          (Nat.pow_le_pow_right (Nat.two_pow_pos _) (by omega)))
    _ = 2 ^ (((2 * s + 14) * (s + 1) + 1) * (s + 2) + 2) := by
        rw [← pow_mul, ← pow_add, add_comm]
    _ ≤ iteratedExp 2 (s + 10) := by
        rw [LowDimensionalTopology.iteratedExp_succ 1, LowDimensionalTopology.iteratedExp_succ 0,
          LowDimensionalTopology.iteratedExp_zero]
        refine Nat.pow_le_pow_right (by norm_num) ?_
        have h3 : s + 4 ≤ 2 ^ (s / 3 + 3) := by
          have := (Nat.lt_two_pow_self : s / 3 < 2 ^ (s / 3))
          rw [pow_add]
          omega
        have h4 : ((2 * s + 14) * (s + 1) + 1) * (s + 2) + 2 ≤ 2 * (s + 4) ^ 3 := by
          nlinarith
        refine h4.trans ((Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h3 3)).trans ?_)
        rw [← pow_mul, ← pow_succ']
        exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- The bounds of the walks and pieces are below the tower of the matching. -/
theorem matched_bound_le {s T : ℕ} (hT : T = iteratedExp 2 (s + 10)) :
    T * 3 ^ (T + 1) * s ≤ iteratedExp 20 (s + 10) ∧
      30 * (s + 1) * iteratedExp 3 (T + 10) ≤ iteratedExp 20 (s + 10) ∧
      T ≤ iteratedExp 20 (s + 10) := by
  have hx : 0 < s + 10 := by omega
  have hle : ∀ {j k}, j ≤ k → iteratedExp j (s + 10) ≤ iteratedExp k (s + 10) := fun hj =>
    LowDimensionalTopology.iteratedExp_le_iteratedExp hj le_rfl
  have hT3 : T + 10 ≤ iteratedExp 3 (s + 10) := by
    have := LowDimensionalTopology.self_le_iteratedExp 2 (s + 10)
    have : 2 * iteratedExp 2 (s + 10) ≤ iteratedExp 3 (s + 10) :=
      LowDimensionalTopology.two_mul_iteratedExp_le 2 hx
    omega
  have hs : ∀ k, s + 1 ≤ iteratedExp k (s + 10) := fun k =>
    le_trans (by omega) (LowDimensionalTopology.self_le_iteratedExp k (s + 10))
  have h30 : 30 ≤ iteratedExp 6 (s + 10) := by
    refine le_trans ?_ (hle (show 1 ≤ 6 by norm_num))
    rw [LowDimensionalTopology.iteratedExp_succ 0, LowDimensionalTopology.iteratedExp_zero]
    exact le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 10 ≤ s + 10 by omega))
  have h3T : T * 3 ^ (T + 1) ≤ iteratedExp 8 (s + 10) := by
    refine LowDimensionalTopology.iteratedExp_mul_le (k := 6) hx ?_ ?_
    · exact hT.trans_le (hle (by norm_num))
    · exact LowDimensionalTopology.iteratedExp_pow_le (k := 3) hx
        (le_trans (by omega) (LowDimensionalTopology.self_le_iteratedExp 3 (s + 10))) (by omega)
  have h3 : iteratedExp 3 (T + 10) ≤ iteratedExp 8 (s + 10) :=
    calc iteratedExp 3 (T + 10) ≤ iteratedExp 3 (iteratedExp 3 (s + 10)) :=
          LowDimensionalTopology.iteratedExp_mono_right 3 hT3
      _ = iteratedExp (3 + 3) (s + 10) := (LowDimensionalTopology.iteratedExp_add 3 3 _).symm
      _ ≤ _ := hle (by norm_num)
  exact ⟨(LowDimensionalTopology.iteratedExp_mul_le hx h3T ((Nat.le_succ s).trans (hs 8))).trans
      (hle (by norm_num)),
    (LowDimensionalTopology.iteratedExp_mul_le hx (LowDimensionalTopology.iteratedExp_mul_le hx h30 (hs 6)) h3).trans
      (hle (by norm_num)), hT.trans_le (hle (by norm_num))⟩

/-- **Matching.**  Two pieces pulled from one target are matched over one subdivision of it. -/
theorem exists_matched_pieces {s : ℕ} {dY d d' : ℕ × List (List ℕ)} {X X' g g' P P' f f' π π'}
    (hY : IsTetrahedronList dY) (hlab : dY.1 ≤ s)
    (h : IsPulledPiece s dY X g d P f π) (h' : IsPulledPiece s dY X' g' d' P' f' π') :
    ∃ (dR : ℕ × List (List ℕ)) (R : (Fin (dR.1 + 1) → ℝ) →ₗ[ℝ] Fin (dY.1 + 1) → ℝ)
      (g₀ g₀' : EuclideanSpace ℝ (Fin 3) → Fin (dR.1 + 1) → ℝ),
      IsSubdividedTarget (iteratedExp 20 (s + 10)) dY dR R ∧
      EqOn g (R ∘ g₀) (frontier X) ∧ EqOn g' (R ∘ g₀') (frontier X') ∧
      (∃ e Q φ ω, IsMatchedPiece (iteratedExp 20 (s + 10)) dR X g₀ e Q φ ω) ∧
      ∃ e Q φ ω, IsMatchedPiece (iteratedExp 20 (s + 10)) dR X' g₀' e Q φ ω := by
  classical
  obtain ⟨ψ, hψ⟩ := exists_frontierForms g P
  obtain ⟨ψ', hψ'⟩ := exists_frontierForms g' P'
  let Φ := Sum.elim (weightForms (dY.1 + 1)) (Sum.elim ψ ψ')
  let pt : (_ → SignType) → Fin (dY.1 + 1) → ℝ := fun τ =>
    if hτ : IsCellOf Φ (tetrahedraSpace dY) τ then hτ.choose else 0
  have hpt : ∀ τ, IsCellOf Φ (tetrahedraSpace dY) τ →
      pt τ ∈ tetrahedraSpace dY ∧ signsAt Φ (pt τ) = τ := fun τ hτ => by
    simp only [pt, dif_pos hτ]
    exact hτ.choose_spec
  obtain ⟨dR, R, lab, hlist, h1, h2, hinj, himg, hvert, hchain, -, -⟩ :=
    exists_signSubdivision (φ := Φ) (k := Sum.inl) hY (fun _ => rfl) hpt
  have hcard : 2 * s + 4 + Fintype.card (Option (Fin (dY.1 + 1)) ⊕
      (Finset (Fin (d.1 + 1)) × Fin (2 ^ 4 * (dY.1 + 2)) ⊕
        Finset (Fin (d'.1 + 1)) × Fin (2 ^ 4 * (dY.1 + 2)))) ≤ 2 ^ (2 * s + 12) := by
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin, Fintype.card_prod,
      Fintype.card_finset]
    have hp : dY.1 + 2 ≤ 2 ^ (s + 1) := (Nat.lt_two_pow_self (n := s + 1)).trans_le' (by omega)
    have hbound : ∀ n ≤ s, 2 ^ (n + 1) * (2 ^ 4 * (dY.1 + 2)) ≤ 2 ^ (2 * s + 6) := fun n hn => by
      calc 2 ^ (n + 1) * (2 ^ 4 * (dY.1 + 2)) ≤ 2 ^ (s + 1) * (2 ^ 4 * 2 ^ (s + 1)) :=
            Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega))
              (Nat.mul_le_mul_left _ hp)
        _ = _ := by rw [← pow_add, ← pow_add]; congr 1; omega
    have e1 := hbound d.1 h.card_label_le
    have e2 := hbound d'.1 h'.card_label_le
    have e3 : 2 ^ (2 * s + 12) = 64 * 2 ^ (2 * s + 6) := by ring
    have e4 := (Nat.lt_two_pow_self (n := 2 * s + 6))
    omega
  set T := iteratedExp 2 (s + 10) with hT
  have hsT : s ≤ T := le_trans (by omega) (LowDimensionalTopology.self_le_iteratedExp 2 (s + 10))
  have hB := matched_size_le hlab ((Nat.le_add_left _ (2 * s + 4)).trans hcard)
  have hR : IsSubdividedTarget T dY dR R := ⟨hlist,
    ((length_tetraList_le dR).trans h2).trans ((Nat.le_mul_of_pos_left _ (by norm_num)).trans hB),
    h1.trans hB, hinj, himg⟩
  have hN := matched_bound_le hT
  have hpt' : ∀ τ, IsCellOf Φ (tetrahedraSpace dY) τ →
      pt τ ∈ tetrahedraSpace dY ∧ signsAt Φ (pt τ) = τ ∧ R (Pi.single (lab τ) 1) = pt τ :=
    fun τ hτ => ⟨(hpt τ hτ).1, (hpt τ hτ).2, hvert τ hτ⟩
  obtain ⟨g₀, hg, hmatch⟩ := h.exists_matched_side (φ := Φ) (hlab.trans hsT) hsT
    (fun S hS => IsSignClosed.of_comp (e := Sum.inr ∘ Sum.inl) (hψ S hS)) hpt' hchain hR
    (matched_size_le h.card_label_le (le_trans (by have := h.card_label_le; omega) hcard)) hN
  obtain ⟨g₀', hg', hmatch'⟩ := h'.exists_matched_side (φ := Φ) (hlab.trans hsT) hsT
    (fun S hS => IsSignClosed.of_comp (e := Sum.inr ∘ Sum.inr) (hψ' S hS)) hpt' hchain hR
    (matched_size_le h'.card_label_le (le_trans (by have := h'.card_label_le; omega) hcard)) hN
  exact ⟨dR, R, g₀, g₀',
    ⟨hlist, hR.card_tetraList_le.trans hN.2.2, hR.card_label_le.trans hN.2.2, hinj, himg⟩,
    hg, hg', hmatch, hmatch'⟩

end LowDimensionalTopology.Tower
