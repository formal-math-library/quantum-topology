/-
The first level of effective rigidity.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.CutRetriangulate
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.AdaptedPiece
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.LevelTransport
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.WalkEquivalence
import Canon.Lemmas.LowDimensionalTopology.MoveBound.TowerArith
import Canon.Lemmas.LowDimensionalTopology.Tower.InversePieces
import Canon.Lemmas.LowDimensionalTopology.Tower.ManifoldFrontier
import Canon.Lemmas.LowDimensionalTopology.Tower.ModelList
import Canon.Lemmas.Manifold3.ClopenPiece
import Canon.Manifold3.SphereRecognition.Proofs.SpanComplex
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Connected
import Canon.Manifold3.TopologicalHaken.Proofs.BoundaryCriterion

/-!
# The first level

Two bounded maps of a piece of space and of its image to one model, homotopic to homeomorphisms
and one to one on the frontier, give a level of height `2 d + 3`: the model becomes a list of
tetrahedra, either piece is triangulated so that its map is simplexwise affine into tetrahedra of
the list, and the vertices go to vertices of the tetrahedra.

## Main results

* `LowDimensionalTopology.Tower.exists_pulled_side`: one side.
* `LowDimensionalTopology.Tower.exists_isLevel_entry`: the level.
-/

open Set Function NormalSurfaces NormalSurfaces.Conjugacy Manifold3 Diagram

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A manifold with boundary in space is the closure of its interior. -/
theorem subset_closure_interior_of_manifold {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hman : TopManifold.IsTopologicalManifold 3 P) :
    P ⊆ closure (interior P) := by
  intro x hx
  have h := hman.toOther.dense_manifoldInterior.closure_eq.symm.subset (mem_univ (⟨x, hx⟩ : P))
  refine closure_mono ?_ (image_closure_subset_closure_image continuous_subtype_val ⟨_, h, rfl⟩)
  rintro _ ⟨w, hw, rfl⟩
  by_contra hn
  have hb : w ∈ Canon.manifoldBoundary 3 P := by
    rw [← hman.boundary_eq_other, boundary_eq_preimage_frontier hman]
    exact ⟨subset_closure w.2, hn⟩
  exact hb hw

/-- The boundary of a space homeomorphic to a manifold in space is the image of the frontier. -/
theorem edgeSet_eq_image {V : Type*} [TopologicalSpace V] {Z : Set V}
    {P : Set (EuclideanSpace ℝ (Fin 3))} (hman : TopManifold.IsTopologicalManifold 3 P)
    (Θ : P ≃ₜ Z) : edgeSet Z = Subtype.val '' (Θ '' (Subtype.val ⁻¹' frontier P)) := by
  rw [edgeSet, ← TopManifold.image_boundary Θ, boundary_eq_preimage_frontier hman]

section Side

variable {n t N s : ℕ} {P : Set (EuclideanSpace ℝ (Fin 3))} {Y : Set (Fin n → ℝ)}
  {F : EuclideanSpace ℝ (Fin 3) → Fin n → ℝ} {f : C(P, Y)} {dY : ℕ × List (List ℕ)}
  {R : (Fin (dY.1 + 1) → ℝ) →ₗ[ℝ] Fin n → ℝ} {M : ℕ} {ψ : Fin M → (Fin n → ℝ) →ᵃ[ℝ] ℝ}
  (hP : IsPolyhedronWith t P) (hirr : Manifold3.IsIrreducible P)
  (hman : TopManifold.IsTopologicalManifold 3 P) (hF : HasPiecesOn N F P)
  (hFf : ∀ x : P, F x.1 = (f x).1) (hFi : InjOn F (frontier P))
  (hinj : InjOn R (tetrahedraSpace dY)) (himg : R '' tetrahedraSpace dY = Y)
  (hψ : ∀ m ∈ dY.2, IsSignClosed ψ (R '' faceSet dY.1 m))
  (Ψ : P ≃ₜ Y) (hΨ : f.Homotopic Ψ)
  (hFb : F '' frontier P = Subtype.val '' (Ψ '' (Subtype.val ⁻¹' frontier P)))
  (hs : 4 * (2 * ((128 * t + 2 * (n * N ^ 2) + 2) ^ 12 * (64 + M)) + 2) ^ 12 ≤ s)
  (hts : t ≤ s) (h2 : 2 ≤ s)
include hP hirr hman hF hFf hFi hinj himg hψ hΨ hFb hs hts h2

open scoped Classical in
/-- **One side of the first level.** -/
theorem exists_pulled_side :
    ∃ d Q φ π, IsPulledPiece s dY P (invFunOn R (tetrahedraSpace dY) ∘ F) d Q φ π := by
  have := compactSpace_tetrahedraSpace (d := dY)
  set w := invFunOn R (tetrahedraSpace dY)
  have hw : LeftInvOn w R (tetrahedraSpace dY) := hinj.leftInvOn_invFunOn
  have hFY : MapsTo F P Y := fun x hx => hFf ⟨x, hx⟩ ▸ (f ⟨x, hx⟩).2
  have hwY : ∀ y ∈ Y, w y ∈ tetrahedraSpace dY ∧ R (w y) = y := by
    intro y hy
    obtain ⟨u, hu, rfl⟩ := himg.symm.subset hy
    rw [hw hu]
    exact ⟨hu, rfl⟩
  have hFc : ContinuousOn F P := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp f.continuous).congr fun x => (hFf x).symm
  let RY : tetrahedraSpace dY → Y := fun u => ⟨R u.1, himg.subset (mem_image_of_mem R u.2)⟩
  let eY : tetrahedraSpace dY ≃ₜ Y :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective RY
      ⟨fun u v h => Subtype.ext (hinj u.2 v.2 (congrArg Subtype.val h)), fun y =>
        ⟨⟨w y, (hwY y y.2).1⟩, Subtype.ext (hwY y y.2).2⟩⟩)
      ((R.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _)
  have heY : ∀ y : Y, (eY.symm y : Fin (dY.1 + 1) → ℝ) = w y := fun y => by
    conv_rhs => rw [← eY.apply_symm_apply y]
    exact (hw (eY.symm y).2).symm
  -- the triangulation of the piece
  obtain ⟨d, Q, hd, hlen, hd1, hQinj, hQimg, hfront, hadapt⟩ :=
    exists_adapted_piece hP hF hFc (subset_closure_interior_of_manifold hman) ψ
  rw [Module.finrank_fin_fun] at hlen hd1
  have := compactSpace_tetrahedraSpace (d := d)
  let eP : tetrahedraSpace d ≃ₜ P :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective
      (fun u : tetrahedraSpace d => (⟨Q u.1, hQimg.subset (mem_image_of_mem Q u.2)⟩ : P))
      ⟨fun u v h => Subtype.ext (hQinj u.2 v.2 (congrArg Subtype.val h)), fun x => by
        obtain ⟨u, hu, hux⟩ := hQimg.symm.subset x.2
        exact ⟨⟨u, hu⟩, Subtype.ext hux⟩⟩)
      ((Q.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _)
  let Φ : C(tetrahedraSpace d, tetrahedraSpace dY) :=
    (eY.symm : C(Y, tetrahedraSpace dY)).comp (f.comp (eP : C(tetrahedraSpace d, P)))
  have hΦ : ∀ u : tetrahedraSpace d, (Φ u : Fin (dY.1 + 1) → ℝ) = w (F (Q u.1)) := fun u => by
    show (eY.symm (f (eP u)) : Fin (dY.1 + 1) → ℝ) = _
    rw [heY, ← hFf]
    rfl
  -- the target face and the affine map of every face
  have hcell : ∀ m ∈ d.2, ∃ K ∈ dY.2, ∃ A : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] (Fin (dY.1 + 1) → ℝ),
      EqOn (w ∘ F) A (Q '' faceSet d.1 m) ∧
        MapsTo (w ∘ F) (Q '' faceSet d.1 m) (faceSet dY.1 K) := by
    intro m hm
    obtain ⟨A, a, ha, hA, hmaps⟩ := hadapt m hm
    obtain ⟨K, hK, hKa⟩ := Conjugacy.mem_tetrahedraSpace.1 (hwY _ (hFY ha)).1
    have hwa : w (F a) ∈ faceSet dY.1 K := mem_faceSet.2 hKa
    have hKsub : faceSet dY.1 K ⊆ tetrahedraSpace dY := faceSet_subset hK (List.Subset.refl K)
    obtain ⟨B, hB⟩ := exists_affine_leftInverse (convex_faceSet dY.1 K) R.toAffineMap
      (hinj.mono hKsub)
    have hin := hmaps _ (hψ K hK) ⟨_, hwa, (hwY _ (hFY ha)).2⟩
    refine ⟨K, hK, B.comp A, fun x hx => ?_, fun x hx => ?_⟩ <;>
      obtain ⟨u, hu, hux⟩ := hin hx
    · rw [comp_apply, AffineMap.coe_comp, comp_apply, ← hA hx, ← hux, hw (hKsub hu)]
      exact (hB u hu).symm
    · rw [comp_apply, ← hux, hw (hKsub hu)]
      exact hu
  choose K hK A hA hAK using hcell
  -- vertices go to vertices of carriers
  have hpos : ∀ i : Fin (d.1 + 1), (∃ m ∈ d.2, (i : ℕ) ∈ m) →
      ∃ j, w (F (Q (Pi.single i 1))) j ≠ 0 := by
    rintro i ⟨m, hm, him⟩
    by_contra h
    push Not at h
    have h1 := (mem_faceSet.1 (hAK m hm (mem_image_of_mem Q (mem_faceSet.2
      ⟨single_mem_stdSimplex ℝ i, fun k hk => Pi.single_eq_of_ne (M := fun _ => ℝ)
        (fun e : k = i => hk (e ▸ him)) _⟩)))).1.2
    simp only [comp_apply, h] at h1
    simp at h1
  let φ : Fin (d.1 + 1) → Fin (dY.1 + 1) := fun i =>
    if h : ∃ j, w (F (Q (Pi.single i 1))) j ≠ 0 then h.choose else 0
  -- on a face the map is linear in the weights
  have hlin : ∀ u ∈ tetrahedraSpace d,
      w (F (Q u)) = ∑ i, u i • w (F (Q (Pi.single i 1))) := by
    intro u hu
    obtain ⟨m, hm, hum⟩ := Conjugacy.mem_tetrahedraSpace.1 hu
    have hL : ∀ v : Fin (d.1 + 1) → ℝ, A m hm (Q v) = (A m hm).linear (Q v) + A m hm 0 :=
      fun v => congrFun (A m hm).decomp (Q v)
    have h1 : w (F (Q u)) = A m hm (Q u) := hA m hm (mem_image_of_mem Q (mem_faceSet.2 hum))
    rw [h1, hL]
    calc (A m hm).linear (Q u) + A m hm 0
        = ∑ i, u i • ((A m hm).linear (Q (Pi.single i 1)) + A m hm 0) := by
          conv_lhs => rw [pi_eq_sum_univ' u]
          simp only [map_sum, map_smul, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul,
            hum.1.2, one_smul]
      _ = ∑ i, u i • w (F (Q (Pi.single i 1))) := Finset.sum_congr rfl fun i _ => by
          by_cases hi : (i : ℕ) ∈ m
          · rw [← hL, ← hA m hm (mem_image_of_mem Q (mem_faceSet.2
              ⟨single_mem_stdSimplex ℝ i, fun k hk => Pi.single_eq_of_ne (M := fun _ => ℝ)
                (fun e : k = i => hk (e ▸ hi)) _⟩))]
            rfl
          · rw [hum.2 i hi, zero_smul, zero_smul]
  have happrox : ∀ u ∈ tetrahedraSpace d, ∀ i, u i ≠ 0 → w (F (Q u)) (φ i) ≠ 0 := by
    intro u hu i hi
    obtain ⟨m, hm, hum⟩ := Conjugacy.mem_tetrahedraSpace.1 hu
    have hne : ∀ k, u k ≠ 0 → ∀ j, 0 ≤ w (F (Q (Pi.single k 1))) j := fun k hk j =>
      ((mem_faceSet.1 (hAK m hm (mem_image_of_mem Q (mem_faceSet.2
        ⟨single_mem_stdSimplex ℝ k, fun l hl => Pi.single_eq_of_ne (M := fun _ => ℝ)
          (fun e : l = k => hk (hum.2 k (e ▸ hl))) _⟩))))).1.1 j
    have hex : ∃ j, w (F (Q (Pi.single i 1))) j ≠ 0 :=
      hpos i ⟨m, hm, by_contra fun h => hi (hum.2 i h)⟩
    have hφ : w (F (Q (Pi.single i 1))) (φ i) ≠ 0 := by
      simp only [φ, dif_pos hex]
      exact hex.choose_spec
    rw [hlin u hu, Finset.sum_apply]
    refine (Finset.sum_pos' (fun k _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩).ne'
    · rcases eq_or_ne (u k) 0 with hk | hk
      · simp [hk]
      · exact mul_nonneg (hum.1.1 k) (hne k hk _)
    · exact mul_pos (lt_of_le_of_ne (hum.1.1 i) hi.symm)
        (lt_of_le_of_ne (hne i hi _) hφ.symm)
  -- the equivalence
  have hΦΨ : Φ.Homotopic ((eP.trans Ψ).trans eY.symm) :=
    (ContinuousMap.Homotopic.refl (eY.symm : C(Y, tetrahedraSpace dY))).comp
      (hΨ.comp (ContinuousMap.Homotopic.refl (eP : C(tetrahedraSpace d, P))))
  obtain ⟨hwalk, hnull, hpre, hto⟩ := exists_walkMap_of_homotopic Φ _ hΦΨ (fun l hl => by
    refine ⟨K l hl, hK l hl, fun u hu j hj => ?_⟩
    rw [hΦ]
    exact (mem_faceSet.1 (hAK l hl (mem_image_of_mem Q (mem_faceSet.2
      ⟨(Conjugacy.mem_tetrahedraSpace.1 u.2).choose_spec.2.1, hu⟩)))).2 j hj) φ
    fun u i hi => by rw [hΦ]; exact happrox u.1 u.2 i hi
  set π := fun a b : Fin (d.1 + 1) => if a = b then [φ a] else [φ a, φ b]
  refine ⟨d, Q, φ, π, hd, ((length_tetraList_le d).trans hlen).trans (le_trans (by omega) hs),
    hd1.trans hs, hQinj, hQimg, hfront, hP.mono hts,
    subset_closure_interior_of_manifold hman, hman, hirr, ?_,
    fun u hu _ => hlin u hu, ?_, ?_, ?_, fun u hu _ i hi => happrox u hu i hi,
    fun u _ _ a b _ _ hab => if_neg hab, hnull, hpre, hto⟩
  · refine (HasPiecesOn.mono_set (X := P) ?_ hP.isClosed.frontier_subset).mono
      (le_trans (Nat.le_mul_of_pos_left _ (by norm_num)) (le_trans (Nat.mul_le_mul_left 4 hlen) hs))
    refine ⟨fun j => A _ (List.getElem_mem j.isLt), fun x hx => ?_⟩
    obtain ⟨u, hu, rfl⟩ := hQimg.symm.subset hx
    obtain ⟨m, hm, hum⟩ := Conjugacy.mem_tetrahedraSpace.1 hu
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
    exact ⟨⟨j, hj⟩, hA _ hm (mem_image_of_mem Q (mem_faceSet.2 hum))⟩
  · refine ContinuousOn.mono ?_ hP.isClosed.frontier_subset
    rw [continuousOn_iff_continuous_domRestrict]
    refine ((continuous_subtype_val.comp eY.symm.continuous).comp f.continuous).congr fun x => ?_
    show (eY.symm (f x) : Fin (dY.1 + 1) → ℝ) = w (F x.1)
    rw [heY, hFf]
  · have hedge : R '' edgeSet (tetrahedraSpace dY) = F '' frontier P := by
      rw [hFb, edgeSet_eq_image hman (Ψ.trans eY.symm), image_image, image_image, image_image]
      refine image_congr fun x _ => ?_
      show R (eY.symm (Ψ x)).1 = (Ψ x).1
      exact congrArg Subtype.val (eY.apply_symm_apply (Ψ x))
    have hbij : BijOn w (R '' edgeSet (tetrahedraSpace dY)) (edgeSet (tetrahedraSpace dY)) :=
      BijOn.symm ⟨fun y hy => by
        obtain ⟨u, hu, rfl⟩ := hy
        rw [hw (edgeSet_subset _ hu)], fun u hu => hw (edgeSet_subset _ hu)⟩
          (hinj.mono (edgeSet_subset _)).bijOn_image
    exact hbij.comp (hedge ▸ hFi.bijOn_image)
  · exact ⟨hwalk.self, hwalk.ends, fun a b h => ⟨(hwalk.walk a b h).1,
      (hwalk.walk a b h).2.trans (by omega)⟩, fun a b c h => (hwalk.face a b c h).mono h2⟩

end Side

/-- The sizes of the first level are one tower of the data. -/
theorem entry_sizes_le {t N n M : ℕ} (hn : n ≤ t)
    (hM : M ≤ ((2 * (t * (2 ^ 4 * (t + 1))) + 1) ^ t + 1) ^ (t + 1) * (t + 1)) :
    4 * ((2 * (t * (2 ^ 4 * (t + 1))) + 1) ^ t + 1) ^ (t + 1) ≤ iteratedExp 60 (t + N + 10) ∧
      4 * (2 * ((128 * t + 2 * (n * N ^ 2) + 2) ^ 12 * (64 + M)) + 2) ^ 12 ≤
        iteratedExp 60 (t + N + 10) := by
  set x := t + N + 10 with hx
  have hx0 : 0 < x := by omega
  have small : ∀ {a j : ℕ}, a ≤ x → a ≤ iteratedExp j x := fun h =>
    h.trans (self_le_iteratedExp _ _)
  have up : ∀ {a j k : ℕ}, a ≤ iteratedExp j x → j ≤ k → a ≤ iteratedExp k x := fun h hjk =>
    h.trans (iteratedExp_le_iteratedExp hjk le_rfl)
  have const : ∀ {a j : ℕ}, a ≤ 1024 → 1 ≤ j → a ≤ iteratedExp j x := fun ha hj =>
    ha.trans ((Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show 10 ≤ x by omega)).trans
      (up (iteratedExp_succ 0 x).ge hj))
  have add : ∀ {a b j : ℕ}, a ≤ iteratedExp j x → b ≤ iteratedExp j x →
      a + b ≤ iteratedExp (j + 1) x := fun {a b j} ha hb => by
    have := two_mul_iteratedExp_le j hx0
    omega
  have h₁ : 2 * (t * (2 ^ 4 * (t + 1))) + 1 ≤ iteratedExp 8 x :=
    up (add (iteratedExp_mul_le (k := 5) hx0 (const (by norm_num) (by omega))
      (iteratedExp_mul_le (k := 3) hx0 (small (by omega)) (iteratedExp_mul_le (k := 1) hx0
        (const (by norm_num) le_rfl) (small (by omega))))) (const (by norm_num) (by omega))) le_rfl
  have h₂ : (2 * (t * (2 ^ 4 * (t + 1))) + 1) ^ t + 1 ≤ iteratedExp 12 x :=
    add (iteratedExp_pow_le hx0 h₁ (small (by omega))) (const (by norm_num) (by omega))
  have h₃ : ((2 * (t * (2 ^ 4 * (t + 1))) + 1) ^ t + 1) ^ (t + 1) ≤ iteratedExp 15 x :=
    iteratedExp_pow_le hx0 h₂ (small (by omega))
  have hM' : 64 + M ≤ iteratedExp 18 x :=
    add (const (by norm_num) (by omega))
      (hM.trans (iteratedExp_mul_le hx0 h₃ (small (by omega))))
  have h₄ : 128 * t + 2 * (n * N ^ 2) + 2 ≤ iteratedExp 11 x :=
    add (add (up (iteratedExp_mul_le (k := 1) hx0 (const (by norm_num) le_rfl)
      (small (by omega))) (show 3 ≤ 9 by norm_num))
      (up (iteratedExp_mul_le (k := 7) hx0 (const (by norm_num) (by omega))
        (up (iteratedExp_mul_le (k := 4) hx0 (small (by omega))
          (iteratedExp_pow_le (k := 1) hx0 (small (by omega)) (const (by norm_num) le_rfl)))
          (show 6 ≤ 7 by norm_num))) le_rfl))
      (const (by norm_num) (by omega))
  refine ⟨up (iteratedExp_mul_le hx0 (const (by norm_num) (by omega)) h₃) (by omega), ?_⟩
  have h₅ : 2 * ((128 * t + 2 * (n * N ^ 2) + 2) ^ 12 * (64 + M)) + 2 ≤ iteratedExp 23 x :=
    add (iteratedExp_mul_le (k := 20) hx0 (const (by norm_num) (by omega))
      (iteratedExp_mul_le (k := 18) hx0 (up (iteratedExp_pow_le hx0 h₄
        (const (by norm_num) (by omega))) (by omega)) hM')) (const (by norm_num) (by omega))
  exact up (iteratedExp_mul_le (k := 26) hx0 (const (by norm_num) (by omega))
    (iteratedExp_pow_le hx0 h₅ (const (by norm_num) (by omega)))) (by omega)

/-- **The first level.**  The hypothesis `hentry` of `exists_ladders_of_level` with 64 storeys. -/
theorem exists_isLevel_entry (d t N : ℕ) (P : Set (EuclideanSpace ℝ (Fin 3)))
    (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)) (n : ℕ) (Y : Set (Fin n → ℝ))
    (S : Finset (Finset (Fin n → ℝ))) (F F' : EuclideanSpace ℝ (Fin 3) → Fin n → ℝ)
    (f : C(P, Y)) (f' : C(H '' P, Y)) (Ψ : P ≃ₜ Y) (Ψ' : H '' P ≃ₜ Y)
    (hP : IsPolyhedronWith t P) (hP' : IsPolyhedronWith t (H '' P)) (_hconn : IsConnected P)
    (hirr : Manifold3.IsIrreducible P) (hman : TopManifold.IsTopologicalManifold 3 P)
    (_htor : ∀ x ∈ frontier P, Nonempty (connectedComponentIn (frontier P) x ≃ₜ Circle × Circle))
    (hD : HasDepthLE P d) (hn : n ≤ t) (hS : S.card ≤ t) (hS4 : ∀ s ∈ S, s.card ≤ 4)
    (hY : Y = ⋃ s ∈ S, convexHull ℝ (s : Set (Fin n → ℝ)))
    (_hg : HasPiecesOn N g (frontier P)) (_hgH : EqOn g H (frontier P))
    (hF : HasPiecesOn N F P) (hFf : ∀ x : P, F x.1 = (f x).1) (hFΨ : f.Homotopic Ψ)
    (hFi : InjOn F (frontier P))
    (hFb : F '' frontier P = Subtype.val '' (Ψ '' (Subtype.val ⁻¹' frontier P)))
    (hF' : HasPiecesOn N F' (H '' P)) (hF'f : ∀ x : H '' P, F' x.1 = (f' x).1)
    (hF'Ψ : f'.Homotopic Ψ') (hF'i : InjOn F' (frontier (H '' P)))
    (hF'b : F' '' frontier (H '' P) = Subtype.val '' (Ψ' '' (Subtype.val ⁻¹' frontier (H '' P))))
    (_hFF' : EqOn (F' ∘ g) F (frontier P)) :
    ∃ (s m : ℕ) (ι : (Fin n → ℝ) → Fin m → ℝ), s ≤ iteratedExp 64 (t + N + 10) ∧ m ≤ s ∧
      Injective ι ∧ IsLevel (2 * d + 3) s m P (H '' P) (ι ∘ F) (ι ∘ F') := by
  have hreg := subset_closure_interior_of_manifold hman
  obtain ⟨dY, R, M, ψ, hlY, hlen, hlab, hinj, himg, hM, hψ⟩ :=
    exists_model_list hreg (by rw [Module.finrank_fin_fun]; exact hn) hS hS4 hY Ψ
  obtain ⟨hb1, hb2⟩ := entry_sizes_le (N := N) hn hM
  set x := t + N + 10 with hx
  set s₀ := iteratedExp 60 x
  have hts : t ≤ s₀ := le_trans (by omega) (self_le_iteratedExp 60 x)
  have h2 : 2 ≤ s₀ := le_trans (by omega) (self_le_iteratedExp 60 x)
  have hirr' : Manifold3.IsIrreducible (H '' P) :=
    hirr.of_isOpenEmbedding_of_isClosed_range (H.image P).symm.isOpenEmbedding
      (by rw [(H.image P).symm.surjective.range_eq]; exact isClosed_univ)
  obtain ⟨dP, Q, φ, π, hside⟩ := exists_pulled_side hP hirr hman hF hFf hFi hinj himg hψ Ψ hFΨ
    hFb hb2 hts h2
  obtain ⟨dP', Q', φ', π', hside'⟩ := exists_pulled_side hP' hirr'
    (isTopologicalManifold_image hman H)
    hF' hF'f hF'i hinj himg hψ Ψ' hF'Ψ hF'b hb2 hts h2
  set w := invFunOn R (tetrahedraSpace dY)
  have hwR : ∀ y ∈ Y, R (w y) = y := fun y hy => invFunOn_eq (himg.symm.subset hy)
  -- the target
  have := compactSpace_tetrahedraSpace (d := dY)
  let Θ : P ≃ₜ tetrahedraSpace dY := Ψ.trans (Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective
      (fun u : tetrahedraSpace dY => (⟨R u.1, himg.subset (mem_image_of_mem R u.2)⟩ : Y))
      ⟨fun u v h => Subtype.ext (hinj u.2 v.2 (congrArg Subtype.val h)), fun y => by
        obtain ⟨u, hu, huy⟩ := himg.symm.subset y.2
        exact ⟨⟨u, hu⟩, Subtype.ext huy⟩⟩)
    ((R.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _)).symm
  let ε : (Fin (dY.1 + 1) → ℝ) →ₗ[ℝ] Fin (n + (dY.1 + 1)) → ℝ :=
    LinearMap.pi fun i => Fin.addCases (fun j => (LinearMap.proj j).comp R)
      (fun j => LinearMap.proj j) i
  let ι : (Fin n → ℝ) → Fin (n + (dY.1 + 1)) → ℝ := fun z => Fin.append z (w z)
  have hι : ∀ z ∈ Y, ι z = ε (w z) := fun z hz => by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [ι, ε, hwR z hz]
    · simp [ι, ε]
  refine ⟨iteratedExp 64 x, n + (dY.1 + 1), ι, le_rfl, ?_, fun a b h => funext fun j => by
    simpa [ι] using congrFun h (Fin.castAdd _ j), dY, ε, w ∘ F, w ∘ F',
    fun a b h => funext fun j => by
    simpa [ε] using congrFun h (Fin.natAdd n j), hlY, ?_, ?_, hman.of_homeomorph Θ, ?_,
    ⟨Subtype.val ∘ Θ.symm, Topology.IsEmbedding.subtypeVal.comp Θ.symm.isEmbedding⟩,
    ⟨d + 1, (hD.of_homeomorph Θ).hasStagesLE, Or.inl (by omega)⟩, fun z hz => ?_, fun z hz => ?_,
    ⟨dP, Q, φ, π, hside.mono (iteratedExp_le_iteratedExp (by omega) le_rfl)⟩,
    ⟨dP', Q', φ', π', hside'.mono (iteratedExp_le_iteratedExp (by omega) le_rfl)⟩⟩
  · have h1 : n + (dY.1 + 1) ≤ 2 * (2 * s₀) := by omega
    have h3 := two_mul_iteratedExp_le 60 (show 0 < x by omega)
    have h4 := two_mul_iteratedExp_le 61 (show 0 < x by omega)
    exact h1.trans ((Nat.mul_le_mul_left 2 h3).trans
      (h4.trans (iteratedExp_le_iteratedExp (by omega) le_rfl)))
  · exact (((length_tetraList_le dY).trans hlen).trans
      (Nat.le_mul_of_pos_left _ (by norm_num))).trans
        (hb1.trans (iteratedExp_le_iteratedExp (by omega) le_rfl))
  · exact hlab.trans (hb1.trans (iteratedExp_le_iteratedExp (by omega) le_rfl))
  · exact hirr.of_isOpenEmbedding_of_isClosed_range Θ.symm.isOpenEmbedding
      (by rw [Θ.symm.surjective.range_eq]; exact isClosed_univ)
  · exact hι _ (hFf ⟨z, hP.isClosed.frontier_subset hz⟩ ▸ (f _).2)
  · exact hι _ (hF'f ⟨z, hP'.isClosed.frontier_subset hz⟩ ▸ (f' _).2)

end LowDimensionalTopology.Tower
