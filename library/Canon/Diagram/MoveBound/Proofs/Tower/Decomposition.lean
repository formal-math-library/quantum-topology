/-
A bounded decomposition into geometric pieces, with bounded maps on their frontiers.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.GeometricClosure
import Canon.Diagram.MoveBound.Proofs.Tower.PieceClosures
import Canon.Diagram.MoveBound.Proofs.Tower.PieceGluing
import Canon.Lemmas.Riemannian.Geometrisation.Proofs.IrreducibleSurgery

/-!
# A bounded decomposition into geometric pieces

A homeomorphism `H` of space carries a polyhedron `M` with toral frontier to another, and is given
by a bounded map on the frontier.  Bounded minimal geometric families of tori in `M` and `H '' M`
are matched by a change of `H` inside `M`.  On each torus a bounded map homotopic to it is chosen,
and the homeomorphism is changed in bicollars to be equal to that map.  So the closed pieces are
bounded, and so is the map on their frontiers.

## Main results

* `LowDimensionalTopology.Tower.exists_homeomorph_of_eqOn_frontier`: a change of `H` inside `M`.
* `LowDimensionalTopology.Tower.exists_geometric_pieces`: the decomposition, from bounded minimal families,
  bounded maps of tori and the depth of the pieces.
-/

open Set Topology Diagram

noncomputable section

namespace LowDimensionalTopology.Tower

open Manifold3.GeometricDecompositionReduction (IsGeometricFamily)

/-- A homeomorphism of a closed set onto its image that agrees with `H` on the frontier is
continued by `H` outside. -/
theorem exists_homeomorph_of_eqOn_frontier {X : Type*} [TopologicalSpace X] {M : Set X}
    (hM : IsClosed M) (H : X ≃ₜ X) (φ : M ≃ₜ ↥(H '' M))
    (hφ : ∀ x : M, x.1 ∈ frontier M → (φ x : X) = H x) :
    ∃ H₀ : X ≃ₜ X, EqOn H₀ H (interior M)ᶜ ∧ ∀ x : M, H₀ x = φ x := by
  classical
  let F : X → X := fun x => if h : x ∈ M then φ ⟨x, h⟩ else H x
  let G : X → X := fun y => if h : y ∈ H '' M then φ.symm ⟨y, h⟩ else H.symm y
  have hF : EqOn F H (interior M)ᶜ := fun x hx => by
    by_cases h : x ∈ M
    · rw [show F x = φ ⟨x, h⟩ from dif_pos h, hφ ⟨x, h⟩ ⟨subset_closure h, hx⟩]
    · exact dif_neg h
  have hG : EqOn G H.symm (interior (H '' M))ᶜ := fun y hy => by
    by_cases h : y ∈ H '' M
    · obtain ⟨x, hx, rfl⟩ := h
      have hxf : x ∈ frontier M := ⟨subset_closure hx, fun h' => hy (by
        rw [← H.image_interior]; exact mem_image_of_mem H h')⟩
      have : φ ⟨x, hx⟩ = ⟨H x, x, hx, rfl⟩ := Subtype.ext (hφ ⟨x, hx⟩ hxf)
      rw [show G (H x) = φ.symm ⟨H x, x, hx, rfl⟩ from dif_pos ⟨x, hx, rfl⟩, ← this,
        φ.symm_apply_apply, H.symm_apply_apply]
    · exact dif_neg h
  have hFc : Continuous F := by
    rw [← continuousOn_univ, show (univ : Set X) = M ∪ (interior M)ᶜ from
      (eq_univ_of_forall fun x => (em (x ∈ M)).imp_right fun h h' => h (interior_subset h')).symm]
    refine ContinuousOn.union_of_isClosed ?_ (H.continuous.continuousOn.congr hF) hM
      isOpen_interior.isClosed_compl
    rw [continuousOn_iff_continuous_domRestrict]
    convert continuous_subtype_val.comp φ.continuous using 1
    exact funext fun x => dif_pos x.2
  have hGc : Continuous G := by
    rw [← continuousOn_univ, show (univ : Set X) = H '' M ∪ (interior (H '' M))ᶜ from
      (eq_univ_of_forall fun x => (em (x ∈ H '' M)).imp_right
        fun h h' => h (interior_subset h')).symm]
    refine ContinuousOn.union_of_isClosed ?_ (H.symm.continuous.continuousOn.congr hG)
      (H.isClosed_image.2 hM) isOpen_interior.isClosed_compl
    rw [continuousOn_iff_continuous_domRestrict]
    convert continuous_subtype_val.comp φ.symm.continuous using 1
    exact funext fun x => dif_pos x.2
  refine ⟨{ toFun := F, invFun := G, left_inv := fun x => ?_, right_inv := fun y => ?_
            continuous_toFun := hFc, continuous_invFun := hGc }, hF, fun x => dif_pos x.2⟩
  · by_cases h : x ∈ M
    · rw [show F x = φ ⟨x, h⟩ from dif_pos h,
        show G (φ ⟨x, h⟩) = φ.symm (φ ⟨x, h⟩) from dif_pos (φ ⟨x, h⟩).2, φ.symm_apply_apply]
    · simp [F, G, h]
  · by_cases h : y ∈ H '' M
    · rw [show G y = φ.symm ⟨y, h⟩ from dif_pos h,
        show F (φ.symm ⟨y, h⟩) = φ (φ.symm ⟨y, h⟩) from dif_pos (φ.symm ⟨y, h⟩).2,
        φ.apply_symm_apply]
    · have h' : H.symm y ∉ M := fun h' => h ⟨_, h', H.apply_symm_apply y⟩
      rw [show G y = H.symm y from dif_neg h, show F (H.symm y) = H (H.symm y) from dif_neg h',
        H.apply_symm_apply]

/-- The pieces on finitely many sets add. -/
theorem HasPiecesOn.biUnion {V W ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f : V → W} {K : ℕ} {s : Set ι} (hs : s.Finite)
    {Y : ι → Set V} (h : ∀ i ∈ s, HasPiecesOn K f (Y i)) :
    HasPiecesOn (s.ncard * K) f (⋃ i ∈ s, Y i) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨fun _ => AffineMap.const ℝ V 0, fun x hx => by simp at hx⟩
  | @insert a s ha hs ih =>
    rw [biUnion_insert, ncard_insert_of_notMem ha hs, add_mul, one_mul, add_comm]
    exact (h a (mem_insert a s)).union (ih fun i hi => h i (mem_insert_of_mem _ hi))

/-- The bound on the map on the frontiers of the pieces fits below `x ^ 110`. -/
theorem add_mul_iteratedExp_le {t N k : ℕ}
    (hk : k ≤ iteratedExp ((t + 10) ^ 108) (t + 10)) :
    N + k * iteratedExp 20 (iteratedExp ((t + 10) ^ 108) (t + 10) + 10) ≤
        iteratedExp ((t + N + 10) ^ 110) (t + N + 10) ∧
      2 * k + 1 ≤ iteratedExp ((t + N + 10) ^ 110) (t + N + 10) ∧
      iteratedExp ((t + 10) ^ 108) (t + 10) ≤ iteratedExp ((t + N + 10) ^ 110) (t + N + 10) := by
  set x := t + N + 10 with hx
  set a := x ^ 108 with ha
  have hpos : 0 < x := by omega
  have h1 : iteratedExp ((t + 10) ^ 108) (t + 10) ≤ iteratedExp a x :=
    iteratedExp_le_iteratedExp (Nat.pow_le_pow_left (by omega) 108) (by omega)
  have hxa : x ≤ iteratedExp a x := self_le_iteratedExp a x
  have h2 : 2 * iteratedExp a x ≤ iteratedExp (a + 1) x := two_mul_iteratedExp_le a hpos
  have h3 : iteratedExp 20 (iteratedExp ((t + 10) ^ 108) (t + 10) + 10) ≤
      iteratedExp (20 + (a + 1)) x := by
    rw [iteratedExp_add]
    exact iteratedExp_mono_right _ (by omega)
  have hle : a + 30 ≤ x ^ 110 :=
    calc a + 30 ≤ a * 31 := by
          have : 1 ≤ a := Nat.one_le_pow _ _ hpos
          omega
      _ ≤ x ^ 108 * x ^ 2 := Nat.mul_le_mul_left _ (le_trans (by norm_num : 31 ≤ 10 ^ 2)
          (Nat.pow_le_pow_left (by omega) 2))
      _ = x ^ 110 := (pow_add x 108 2).symm
  have h4 := iteratedExp_linear_le hpos
    (hk.trans (h1.trans (iteratedExp_le_iteratedExp (by omega : a ≤ 20 + (a + 1)) le_rfl))) h3
    (show N ≤ iteratedExp (20 + (a + 1)) x from
      le_trans (by omega) (self_le_iteratedExp _ x))
  have h5 : iteratedExp (20 + (a + 1) + 3) x ≤ iteratedExp (x ^ 110) x :=
    iteratedExp_le_iteratedExp (by omega) le_rfl
  have h6 : iteratedExp (a + 1) x ≤ iteratedExp (x ^ 110) x :=
    iteratedExp_le_iteratedExp (by omega) le_rfl
  have h7 : iteratedExp (a + 1 + 1) x ≤ iteratedExp (x ^ 110) x :=
    iteratedExp_le_iteratedExp (by omega) le_rfl
  have h8 := two_mul_iteratedExp_le (a + 1) hpos
  refine ⟨?_, ?_, h1.trans (le_trans (by omega) h6)⟩ <;> omega

/-- **The decomposition.**

`hminimal`: a polyhedral manifold with toral frontier has a minimal geometric family with boundedly
many tori, which, like the closures of its pieces, are bounded polyhedra.

`hchart`: a homeomorphism of space between polyhedral tori is homotopic on the torus to a bounded
bijection.

`hdepth`: the depth of the closed pieces in the sense of `D` is bounded
by the polyhedron. -/
theorem exists_geometric_pieces (D : ℕ → Set (EuclideanSpace ℝ (Fin 3)) → Prop)
    (hminimal : ∀ (t : ℕ) (M : Set (EuclideanSpace ℝ (Fin 3))), IsPolyhedronWith t M →
      IsConnected M → TopManifold.IsTopologicalManifold 3 M → Manifold3.IsIrreducible M →
      (∀ x ∈ frontier M, Nonempty (connectedComponentIn (frontier M) x ≃ₜ Circle × Circle)) →
      let B := iteratedExp ((t + 10) ^ 108) (t + 10)
      ∃ 𝒯 : Set (Set M), Minimal IsGeometricFamily 𝒯 ∧ 𝒯.ncard ≤ B ∧
        (∀ T ∈ 𝒯, IsPolyhedronWith B (Subtype.val '' T)) ∧
        ∀ x ∉ ⋃₀ 𝒯,
          IsPolyhedronWith B (closure (Subtype.val '' connectedComponentIn (⋃₀ 𝒯)ᶜ x)))
    (hchart : ∀ (t : ℕ) (T T' : Set (EuclideanSpace ℝ (Fin 3))), IsPolyhedronWith t T →
      IsPolyhedronWith t T' → Nonempty (T ≃ₜ Circle × Circle) →
      ∀ H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3), H '' T = T' →
      ∃ (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (hc : ContinuousOn g T)
        (hb : BijOn g T (H '' T)), HasPiecesOn (iteratedExp 20 (t + 10)) g T ∧
        (⟨hb.mapsTo.restrict, hc.mapsToRestrict hb.mapsTo⟩ : C(T, ↥(H '' T))).Homotopic
          (H.image T : C(T, ↥(H '' T))))
    (hdepth : ∀ (t : ℕ) (M : Set (EuclideanSpace ℝ (Fin 3))) (𝒯 : Set (Set M)),
      IsPolyhedronWith t M → IsConnected M → TopManifold.IsTopologicalManifold 3 M →
      Manifold3.IsIrreducible M →
      (∀ x ∈ frontier M, Nonempty (connectedComponentIn (frontier M) x ≃ₜ Circle × Circle)) →
      IsGeometricFamily 𝒯 → ∀ x ∉ ⋃₀ 𝒯,
        D ((100 * (t + 2)) ^ 16) (closure (Subtype.val '' connectedComponentIn (⋃₀ 𝒯)ᶜ x)))
    {t N : ℕ} {M : Set (EuclideanSpace ℝ (Fin 3))}
    {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)} (hM : IsPolyhedronWith t M)
    (hM' : IsPolyhedronWith t (H '' M)) (hconn : IsConnected M) (hirr : Manifold3.IsIrreducible M)
    (hman : TopManifold.IsTopologicalManifold 3 M)
    (htor : ∀ x ∈ frontier M, Nonempty (connectedComponentIn (frontier M) x ≃ₜ Circle × Circle))
    (hg : HasPiecesOn N g (frontier M)) (hgH : EqOn g H (frontier M)) :
    let B := iteratedExp ((t + N + 10) ^ 110) (t + N + 10)
    ∃ (l : ℕ) (P : Fin l → Set (EuclideanSpace ℝ (Fin 3)))
      (g₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (H₁ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)),
      l ≤ B ∧ M = ⋃ i, P i ∧ (∀ i j, i ≠ j → P i ∩ P j ⊆ frontier (P i)) ∧
      H₁ '' M = H '' M ∧ EqOn g H₁ (frontier M) ∧
      ∀ i, IsPolyhedronWith B (P i) ∧ IsPolyhedronWith B (H₁ '' P i) ∧ IsConnected (P i) ∧
        Manifold3.IsIrreducible (P i) ∧ TopManifold.IsTopologicalManifold 3 (P i) ∧
        (∀ x ∈ frontier (P i),
          Nonempty (connectedComponentIn (frontier (P i)) x ≃ₜ Circle × Circle)) ∧
        D ((100 * (t + 2)) ^ 16) (P i) ∧ HasPiecesOn B g₁ (frontier (P i)) ∧
        EqOn g₁ H₁ (frontier (P i)) ∧
        (Nonempty (Manifold3.SeifertFibration (P i)) ∨
          ∃ S : Hyperbolic.CompleteStructure
            ↥(univ \ TopManifold.boundary 3 (P i) : Set (P i)), S.volume < ⊤) := by
  classical
  intro B
  have hc := hM.isCompact
  -- the image is a manifold of the same kind
  have hman' : TopManifold.IsTopologicalManifold 3 ↥(H '' M) := hman.of_homeomorph (H.image M)
  have hirr' : Manifold3.IsIrreducible ↥(H '' M) := by
    have := hman.t2Space
    exact hirr.transfer_homeomorph (H.image M)
  have htor' : ∀ y ∈ frontier (H '' M),
      Nonempty (connectedComponentIn (frontier (H '' M)) y ≃ₜ Circle × Circle) := by
    rw [← H.image_frontier]
    rintro _ ⟨x, hx, rfl⟩
    rw [← H.image_connectedComponentIn hx]
    exact ⟨(H.image _).symm.trans (htor x hx).some⟩
  obtain ⟨𝒯, h𝒯, hk, hTP, hPP⟩ := hminimal t M hM hconn hman hirr htor
  obtain ⟨𝒯', h𝒯', -, hTP', hPP'⟩ :=
    hminimal t (H '' M) hM' (hconn.image H H.continuous.continuousOn) hman' hirr' htor'
  have hin := fun {T} hT => subset_interior_of_mem hc hman h𝒯.1 (T := T) hT
  -- a homeomorphism matching the tori
  obtain ⟨φ, hφ, hφ𝒯⟩ := exists_homeomorph_matched_tori hc hconn hman hirr htor
    (H.image M) h𝒯 h𝒯'
  obtain ⟨H₀, hH₀, hH₀φ⟩ := exists_homeomorph_of_eqOn_frontier hc.isClosed H φ fun x hx =>
    congrArg Subtype.val (hφ x hx)
  have hval : ∀ T : Set M, H₀ '' (Subtype.val '' T) = Subtype.val '' (φ '' T) := fun T => by
    rw [← image_comp, ← image_comp]
    exact image_congr fun x _ => hH₀φ x
  have hmem : ∀ T ∈ 𝒯, φ '' T ∈ 𝒯' := fun T hT => hφ𝒯 ▸ mem_image_of_mem _ hT
  -- bounded maps of the tori
  choose gT hgTc hgTb hgTP hgTh using fun T (hT : T ∈ 𝒯) => hchart _ _ _ (hTP T hT)
    (by rw [hval T]; exact hTP' _ (hmem T hT))
    ⟨(IsEmbedding.subtypeVal.homeomorphImage T).symm.trans (h𝒯.1.2.2.1 T hT).1.some⟩ H₀ rfl
  let g₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x =>
    if h : ∃ T ∈ 𝒯, x ∈ Subtype.val '' T then gT h.choose h.choose_spec.1 x else g x
  have hg₁T : ∀ T (hT : T ∈ 𝒯), EqOn g₁ (gT T hT) (Subtype.val '' T) := by
    rintro T hT _ ⟨x, hx, rfl⟩
    have hex : ∃ S ∈ 𝒯, (x : EuclideanSpace ℝ (Fin 3)) ∈ Subtype.val '' S := ⟨T, hT, x, hx, rfl⟩
    have heq : hex.choose = T := by
      by_contra hne
      obtain ⟨y, hy, hyx⟩ := hex.choose_spec.2
      exact (h𝒯.1.2.1 hex.choose_spec.1 hT hne).ne_of_mem hy hx (Subtype.ext hyx)
    simp only [g₁, dif_pos hex]
    congr 1
  have hg₁g : EqOn g₁ g (frontier M) := fun x hx => by
    refine dif_neg ?_
    rintro ⟨T, hT, hxT⟩
    exact hx.2 ((hin hT).2.2 hxT)
  obtain ⟨H₁, hH₁, hH₁M₀, hH₁T⟩ := exists_homeomorph_eqOn_of_homotopic h𝒯.1.1 h𝒯.1.2.1
    (fun T hT => ⟨(h𝒯.1.2.2.1 T hT).1, (h𝒯.1.2.2.1 T hT).2.1, (hin hT).2.2⟩) H₀ g₁
    fun T hT => ⟨(hgTc T hT).congr (hg₁T T hT), (hgTb T hT).congr (hg₁T T hT).symm, by
      convert hgTh T hT using 1
      exact ContinuousMap.ext fun x => Subtype.ext (hg₁T T hT x.2)⟩
  have hH₁M : H₁ '' M = H '' M := by
    rw [hH₁M₀]
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact hH₀φ ⟨x, hx⟩ ▸ (φ ⟨x, hx⟩).2
    · exact ⟨_, (φ.symm ⟨y, hy⟩).2, by rw [hH₀φ, φ.apply_symm_apply]⟩
  have hH₁fr : ∀ x ∈ frontier M, H₁ x = H x := fun x hx =>
    (hH₁ hx.2).trans (hH₀ hx.2)
  -- the pieces
  obtain ⟨l, x, hl, hx, hU, hmeet, hfr⟩ := exists_closed_pieces hc hconn hman h𝒯.1
  let ψ : M ≃ₜ ↥(H '' M) := (H₁.image M).trans (Homeomorph.setCongr hH₁M)
  have hψ : ∀ y : M, (ψ y : EuclideanSpace ℝ (Fin 3)) = H₁ y := fun y => rfl
  have hψval : ∀ S : Set M, H₁ '' (Subtype.val '' S) = Subtype.val '' (ψ '' S) := fun S => by
    rw [← image_comp, ← image_comp]
    exact image_congr fun y _ => (hψ y).symm
  have hψT : ψ '' ⋃₀ 𝒯 = ⋃₀ 𝒯' := by
    rw [image_sUnion, ← hφ𝒯]
    refine congrArg sUnion (image_congr fun T hT => ?_)
    refine image_injective.2 Subtype.val_injective ?_
    rw [← hψval, (hH₁T T hT).2, hval]
  have hψP : ∀ i, H₁ '' closure (Subtype.val '' connectedComponentIn (⋃₀ 𝒯)ᶜ (x i)) =
      closure (Subtype.val '' connectedComponentIn (⋃₀ 𝒯')ᶜ (ψ (x i))) := fun i => by
    rw [H₁.image_closure, hψval, ψ.image_connectedComponentIn (hx i),
      image_compl_eq ψ.bijective, hψT]
  have hxψ : ∀ i, ψ (x i) ∉ ⋃₀ 𝒯' := fun i h => hx i (by
    rw [← hψT] at h
    exact ψ.injective.mem_set_image.1 h)
  obtain ⟨hb₁, hb₂, hb₃⟩ := add_mul_iteratedExp_le (N := N) hk
  refine ⟨l, _, g₁, H₁, le_trans (by omega) hb₂, hU, hmeet, hH₁M,
    fun y hy => (hgH hy).trans (hH₁fr y hy).symm, fun i => ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ :=
    closedPiece_of_isGeometricFamily t M 𝒯 hM hconn hman hirr htor h𝒯.1 (x i) (hx i)
  refine ⟨(hPP _ (hx i)).mono hb₃, ?_, h₁, h₂, h₃, h₄,
    hdepth t M 𝒯 hM hconn hman hirr htor h𝒯.1 (x i) (hx i),
    ((((hg.congr hg₁g.symm).union (HasPiecesOn.biUnion h𝒯.1.1 fun T hT =>
      (hgTP T hT).congr (hg₁T T hT).symm)).mono_set (hfr i)).mono hb₁), fun y hy => ?_, h₅⟩
  · rw [hψP]
    exact (hPP' _ (hxψ i)).mono hb₃
  rcases hfr i hy with hyM | hyT
  · rw [hg₁g hyM, hgH hyM, hH₁fr y hyM]
  · obtain ⟨T, hT, hyT⟩ := mem_iUnion₂.1 hyT
    exact ((hH₁T T hT).1 hyT).symm

end LowDimensionalTopology.Tower
