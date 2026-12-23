/-
A bounded refinement of a family of tori into pieces that are geometric.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Tori.StepPieces
import Canon.Diagram.MoveBound.Proofs.Tower.Tori.StepChain
import Canon.Diagram.MoveBound.Proofs.Tower.Tori.TorusFamily
import Canon.Lemmas.LowDimensionalTopology.MoveBound.TowerArith
import Canon.Lemmas.Manifold3.ColourCover.Proofs.Hyperbolic

/-!
# The recursion at bounded tori

A closed piece reached by a chain of steps is geometric if it is geometrically atoroidal, and
otherwise has a bounded inner torus parallel to no component of its boundary.  The closed pieces at
that torus are bounded polyhedra reached by longer chains.  Chains have fewer than `N` steps, so
this stops with a bounded family of tori all of whose closed pieces are geometric.

## Main results

* `LowDimensionalTopology.Tower.stepBound_le`: one step costs `c + 12` storeys.
* `LowDimensionalTopology.Tower.exists_step_of_torus`: the chains at a torus.
* `LowDimensionalTopology.Tower.exists_refinedFamily`: **the recursion**.
-/

open Set Topology TopManifold Diagram
open scoped Manifold ContDiff

noncomputable section

namespace LowDimensionalTopology.Tower

open Manifold3.GeometricDecompositionReduction (IsGeometricAt)
open NormalSurfaces.TorusUniqueness (IsToralPiece IsGeomAtoroidal IsInnerTorus IsParallelBy
  BandFamily)

/-- A bounded inner torus parallel to no component of the boundary, in each polyhedral toral piece
that is not geometrically atoroidal. -/
def HasBoundedTori (c : ℕ) : Prop :=
  ∀ (u : ℕ) (P : Set (EuclideanSpace ℝ (Fin 3))), IsPolyhedronWith u P → IsConnected P →
    IsTopologicalManifold 3 P → Manifold3.IsIrreducible P →
    (∀ z ∈ frontier P, Nonempty (connectedComponentIn (frontier P) z ≃ₜ Circle × Circle)) →
    IsToralPiece P → ¬ IsGeomAtoroidal P →
    ∃ T ⊆ interior P, IsPolyhedronWith (iteratedExp c (u + 10)) T ∧
      IsInnerTorus (Subtype.val ⁻¹' T : Set P) ∧ ∀ b ∈ Canon.manifoldBoundary 3 P, ∀ W,
        ¬ IsParallelBy (Subtype.val ⁻¹' T : Set P)
          (connectedComponentIn (Canon.manifoldBoundary 3 P) b) W

/-- A step costs a fixed number of storeys. -/
theorem stepBound_le (c k u : ℕ) :
    1 + (128 * (u + iteratedExp c (u + 10)) + 2) ^ 12 *
        iteratedExp ((c + 12) * k + 2) ((128 * (u + iteratedExp c (u + 10)) + 2) ^ 12 + 10) ≤
      iteratedExp ((c + 12) * (k + 1) + 2) (u + 10) := by
  set y := u + 10
  have hy : 0 < y := by omega
  have hexp : ∀ {i j}, i ≤ j → iteratedExp i y ≤ iteratedExp j y := fun h =>
    iteratedExp_le_iteratedExp h le_rfl
  have h16 : ∀ j, 0 < j → 128 ≤ iteratedExp j y := fun j hj => by
    refine le_trans ?_ (hexp (show 1 ≤ j from hj))
    rw [iteratedExp_succ, iteratedExp_zero]
    exact le_trans (by norm_num : 128 ≤ 2 ^ 10) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hsum : u + iteratedExp c y ≤ iteratedExp (c + 1) y :=
    le_trans (by have := self_le_iteratedExp c y; omega) (two_mul_iteratedExp_le c hy)
  have h1 : (u + iteratedExp c y) * 128 + 2 ≤ iteratedExp (c + 4) y :=
    iteratedExp_linear_le hy hsum (h16 _ (by omega)) (le_trans (by norm_num) (h16 _ (by omega)))
  set a := (128 * (u + iteratedExp c y) + 2) ^ 12
  have h2 : a ≤ iteratedExp (c + 7) y :=
    iteratedExp_pow_le hy (le_of_eq_of_le (by ring) h1)
      (le_trans (by norm_num) (h16 _ (by omega)))
  have h3 : a + 10 ≤ iteratedExp (c + 8) y := le_trans
    (by have := h16 (c + 7) (by omega); omega) (two_mul_iteratedExp_le (c + 7) hy)
  have h4 : iteratedExp ((c + 12) * k + 2) (a + 10) ≤
      iteratedExp ((c + 12) * k + 2 + (c + 8)) y :=
    (iteratedExp_mono_right _ h3).trans (iteratedExp_add _ _ _).ge
  calc 1 + a * iteratedExp ((c + 12) * k + 2) (a + 10)
      = a * iteratedExp ((c + 12) * k + 2) (a + 10) + 1 := add_comm _ _
    _ ≤ iteratedExp ((c + 12) * k + 2 + (c + 8) + 3) y := iteratedExp_linear_le hy (h2.trans (hexp (by omega))) h4
        (le_trans (by omega : 1 ≤ y) (self_le_iteratedExp _ y))
    _ ≤ _ := hexp (by rw [show (c + 12) * (k + 1) = (c + 12) * k + (c + 12) by ring]; omega)

variable {M : Set (EuclideanSpace ℝ (Fin 3))} [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- **The chains at a torus.**  A piece reached by a chain with an inner torus parallel to no
component of its boundary takes a step, and the closed pieces at the torus are reached by the
longer chain. -/
theorem exists_step_of_torus (hc : IsCompact M) (hconn : IsConnected M)
    {S : BandFamily M} {y : M} {n : ℕ} (hch : S.HasStepChain y n)
    {P : Set (EuclideanSpace ℝ (Fin 3))} (hPcl : IsClosed P) (e : P ≃ₜ S.piece y)
    {T : Set (EuclideanSpace ℝ (Fin 3))} (hT : IsInnerTorus (Subtype.val ⁻¹' T : Set P))
    (hnp : ∀ b ∈ Canon.manifoldBoundary 3 P, ∀ W, ¬ IsParallelBy (Subtype.val ⁻¹' T : Set P)
      (connectedComponentIn (Canon.manifoldBoundary 3 P) b) W) :
    (∃ s : S.Step, s.x ∈ S.piece y) ∧ ∀ z ∈ P \ T, ∃ (S' : BandFamily M) (y' : M),
      S'.HasStepChain y' (n + 1) ∧
        Nonempty (↥(closure (connectedComponentIn (P \ T) z)) ≃ₜ ↥(S'.piece y')) := by
  have : CompactSpace M := isCompact_iff_compactSpace.1 hc
  have : ConnectedSpace M := isConnected_iff_connectedSpace.1 hconn
  have hman : IsTopologicalManifold 3 M := IsTopologicalManifold.of_chartedSpace
  have hy : y ∈ S.cut := hch.pos_and_mem.2
  -- the torus in the piece
  set TP : Set P := Subtype.val ⁻¹' T
  obtain ⟨⟨c, hce, hci, hcT⟩, hinj⟩ := hT
  have hT' : IsInnerTorus (e '' TP) := by
    refine ⟨⟨e ∘ c, e.isOpenEmbedding.comp hce, ?_, ?_⟩, Manifold3.IsPi1Injective.image e hinj⟩
    · rw [range_comp, ← Canon.image_manifoldInterior e]
      exact image_mono hci
    · rw [← hcT, ← range_comp]
      rfl
  have hnp' : ∀ b ∈ Canon.manifoldBoundary 3 ↥(S.piece y), ∀ W, ¬ IsParallelBy (e '' TP)
      (connectedComponentIn (Canon.manifoldBoundary 3 ↥(S.piece y)) b) W := by
    intro b hb W hW
    have hbd := Canon.image_manifoldBoundary (n := 3) e.symm
    refine hnp (e.symm b) (hbd.subset (mem_image_of_mem _ hb)) (e.symm '' W) ?_
    have h := hW.image e.symm.isEmbedding
    rwa [← image_comp, e.symm_comp_self, image_id, e.symm.image_connectedComponentIn hb, hbd] at h
  have hsep : ∀ c : (Circle × Circle) × ℝ → M, IsOpenEmbedding c →
      range c ⊆ (𝓡∂ 3).interior M → ∀ K : Set M, IsPreconnected K → (∀ u, c (u, 0) ∉ K) →
      ∀ a b, c (a, -1) ∈ K → c (b, 1) ∉ K := by
    intro c hc' hint K hK hKm a b ha hb
    have hdis : Disjoint (range c) (boundary 3 M) := by
      rw [TopManifold.boundary_eq_modelBoundary, ← ModelWithCorners.compl_interior]
      exact disjoint_compl_right.mono_left hint
    exact notMem_end_of_mem_end (isOpenEmbedding_val_comp hc.isClosed hman hc' hdis)
      (hK.image _ continuous_subtype_val.continuousOn)
      (fun u ⟨w, hw, hwu⟩ => hKm u (Subtype.ext hwu ▸ hw)) (mem_image_of_mem _ ha) b
      (mem_image_of_mem _ hb)
  obtain ⟨s, hsx, hs⟩ := S.exists_step_pieces hy hT' hnp' hsep
  have hsy : s.x ∈ S.piece y := hsx.symm ▸ S.mem_piece hy
  refine ⟨⟨s, hsy⟩, fun z hz => ?_⟩
  have hzT : e ⟨z, hz.1⟩ ∉ e '' TP := fun h => hz.2 (e.injective.mem_set_image.1 h :)
  obtain ⟨y', hy', hyy', ⟨g⟩⟩ := hs _ hzT
  refine ⟨s.next, y', hch.step s hsy hy' hyy', ?_⟩
  have himg : e '' closure (connectedComponentIn TPᶜ ⟨z, hz.1⟩) =
      closure (connectedComponentIn (e '' TP)ᶜ (e ⟨z, hz.1⟩)) := by
    rw [e.image_closure, e.image_connectedComponentIn (show (⟨z, hz.1⟩ : P) ∈ TPᶜ from hz.2),
      e.image_compl]
  have hval : closure (connectedComponentIn (P \ T) z) =
      Subtype.val '' closure (connectedComponentIn TPᶜ ⟨z, hz.1⟩) := by
    rw [← hPcl.isClosedEmbedding_subtypeVal.closure_image_eq,
      Manifold3.image_connectedComponentIn_of_isEmbedding IsEmbedding.subtypeVal
        (show (⟨z, hz.1⟩ : P) ∈ TPᶜ from hz.2)]
    congr 2
    ext w
    simp [TP]
  exact ⟨((Homeomorph.setCongr hval).trans (IsEmbedding.subtypeVal.homeomorphImage _).symm).trans
    (((e.image _).trans (Homeomorph.setCongr himg)).trans g)⟩

/-- **The recursion.**  Below a closed piece reached by a chain there is a bounded refinement of
the family all of whose closed pieces in it are geometric, when chains have fewer than `N`
steps. -/
theorem exists_refinedFamily {c : ℕ} (hstep : HasBoundedTori c) (hc : IsCompact M)
    (hconn : IsConnected M) (hirr : Manifold3.IsIrreducible M)
    (htor : ∀ z ∈ frontier M, Nonempty (connectedComponentIn (frontier M) z ≃ₜ Circle × Circle))
    {N : ℕ} (hN : ∀ (S : BandFamily M) (y : M) (n : ℕ), S.HasStepChain y n → ∀ s : S.Step,
      s.x ∈ S.piece y → n < N) :
    ∀ (k u n : ℕ) (𝒰 : Set (Set M)) (x : M) (P : Set (EuclideanSpace ℝ (Fin 3)))
      (S : BandFamily M) (y : M), N ≤ n + k → IsTorusFamily 𝒰 → x ∉ ⋃₀ 𝒰 →
      P = closure (Subtype.val '' connectedComponentIn (⋃₀ 𝒰)ᶜ x) → IsPolyhedronWith u P →
      IsToralPiece P → S.HasStepChain y n → Nonempty (P ≃ₜ S.piece y) →
      ∃ 𝒲, IsTorusFamily 𝒲 ∧ 𝒰 ⊆ 𝒲 ∧
        (∀ T ∈ 𝒲 \ 𝒰, T ⊆ connectedComponentIn (⋃₀ 𝒰)ᶜ x ∧
          IsPolyhedronWith (iteratedExp ((c + 12) * k + 2) (u + 10)) (Subtype.val '' T)) ∧
        (𝒲 \ 𝒰).ncard ≤ iteratedExp ((c + 12) * k + 2) (u + 10) ∧
        ∀ z ∈ connectedComponentIn (⋃₀ 𝒰)ᶜ x, z ∉ ⋃₀ 𝒲 → IsGeometricAt (⋃₀ 𝒲) z ∧
          IsPolyhedronWith (iteratedExp ((c + 12) * k + 2) (u + 10))
            (closure (Subtype.val '' connectedComponentIn (⋃₀ 𝒲)ᶜ z)) := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro u n 𝒰 x P S y hle h𝒰 hx hP hu hPtoral hch he
  have hman : IsTopologicalManifold 3 M := IsTopologicalManifold.of_chartedSpace
  obtain ⟨hPc, hPconn, hPirr, hPm, hPt, -⟩ :=
    piece_closure_component hc hconn hman hirr htor h𝒰.1 h𝒰.2.1 h𝒰.2.2 hx hP
  have hbase : u ≤ iteratedExp ((c + 12) * k + 2) (u + 10) :=
    le_trans (by omega) (self_le_iteratedExp _ _)
  by_cases hg : IsGeomAtoroidal P
  · -- a leaf
    refine ⟨𝒰, h𝒰, subset_rfl, fun T hT => absurd hT.1 hT.2, by simp, fun z hz hzU => ?_⟩
    have hzP : P = closure (Subtype.val '' connectedComponentIn (⋃₀ 𝒰)ᶜ z) := by
      rw [hP, connectedComponentIn_eq hz]
    refine ⟨isGeometricAt_of_closedPiece hc hconn hman hirr htor h𝒰 hzU hzP ?_,
      hzP ▸ hu.mono hbase⟩
    have := hPtoral.compactSpace
    have := hPtoral.connectedSpace
    exact Manifold3.seifert_or_finiteVolume_of_isGeomAtoroidal hPtoral hg
  -- a step
  obtain ⟨T, hTP, hTv, hTi, hnp⟩ := hstep u P hu hPconn hPm hPirr hPt hPtoral hg
  obtain ⟨e⟩ := he
  obtain ⟨⟨s, hs⟩, hchild⟩ :=
    exists_step_of_torus hc hconn hch hPc.isClosed e hTi hnp
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := Nat.exists_eq_succ_of_ne_zero fun hk => by
    have := hN S y n hch s hs
    omega
  set b := (128 * (u + iteratedExp c (u + 10)) + 2) ^ 12 with hb
  set R := iteratedExp ((c + 12) * k + 2) (b + 10) with hR
  set R₁ := iteratedExp ((c + 12) * (k + 1) + 2) (u + 10) with hR₁
  have hbound : 1 + b * R ≤ R₁ := stepBound_le c k u
  obtain ⟨hins, hTC⟩ := isTorusFamily_insert hc hconn hman h𝒰 hx hP hTP hTi hPm
  set T₀ : Set M := Subtype.val ⁻¹' T
  set 𝒰' := insert T₀ 𝒰
  obtain ⟨L, Q, hL, hQ, hcomp⟩ := exists_closures_components_diff hu hTv
  -- the children
  set C := connectedComponentIn (⋃₀ 𝒰)ᶜ x
  set 𝒞 := (fun z => connectedComponentIn (⋃₀ 𝒰')ᶜ z) '' (C \ T₀)
  have hmem : ∀ z ∈ C \ T₀, z ∉ ⋃₀ 𝒰' := by
    rintro z ⟨hzC, hzT⟩ ⟨U, rfl | hU, hzU⟩
    · exact hzT hzU
    · exact connectedComponentIn_subset _ _ hzC ⟨U, hU, hzU⟩
  have hzP : ∀ z ∈ C, (z : EuclideanSpace ℝ (Fin 3)) ∈ P := fun z hz =>
    hP ▸ subset_closure ⟨z, hz, rfl⟩
  have hclos : ∀ z ∈ C \ T₀, closure (Subtype.val '' connectedComponentIn (⋃₀ 𝒰')ᶜ z) =
      closure (connectedComponentIn (P \ T) z) := fun z hz =>
    closure_component_insert hc hman h𝒰 hx hP hPconn hPm hPirr hPt hTP hTi hz.1 hz.2
  have hidx : ∀ z ∈ C \ T₀,
      ∃ i, Q i = closure (Subtype.val '' connectedComponentIn (⋃₀ 𝒰')ᶜ z) := fun z hz => by
    rw [hclos z hz]
    exact hcomp z ⟨hzP z hz.1, hz.2⟩
  choose idx hidx using hidx
  have heq : ∀ z, ∀ hz : z ∈ C \ T₀, ∀ z', ∀ hz' : z' ∈ C \ T₀, idx z hz = idx z' hz' →
      connectedComponentIn (⋃₀ 𝒰')ᶜ z = connectedComponentIn (⋃₀ 𝒰')ᶜ z' := by
    intro z hz z' hz' hii
    have hmem' : (z : EuclideanSpace ℝ (Fin 3)) ∈
        closure (Subtype.val '' connectedComponentIn (⋃₀ 𝒰')ᶜ z') := by
      rw [← hidx z' hz', ← hii, hidx z hz]
      exact subset_closure ⟨z, mem_connectedComponentIn (hmem z hz), rfl⟩
    obtain ⟨w, hw, hwz⟩ := (closure_val_image hc.isClosed _).subset hmem'
    exact connectedComponentIn_eq_of_mem_closure (hmem z' hz') (Subtype.ext hwz ▸ hw) (hmem z hz)
  let rep : Fin L → Set M := fun i =>
    if h : ∃ z, ∃ hz : z ∈ C \ T₀, idx z hz = i then connectedComponentIn (⋃₀ 𝒰')ᶜ h.choose
    else ∅
  have h𝒞sub : 𝒞 ⊆ range rep := by
    rintro _ ⟨z, hz, rfl⟩
    have hex : ∃ z', ∃ hz' : z' ∈ C \ T₀, idx z' hz' = idx z hz := ⟨z, hz, rfl⟩
    refine ⟨idx z hz, ?_⟩
    simp only [rep, dif_pos hex]
    exact heq _ hex.choose_spec.choose z hz hex.choose_spec.choose_spec
  have h𝒞fin : 𝒞.Finite := (finite_range rep).subset h𝒞sub
  have h𝒞card : 𝒞.ncard ≤ b := by
    refine (ncard_le_ncard h𝒞sub (finite_range rep)).trans (le_trans ?_ hL)
    rw [← image_univ]
    exact (ncard_image_le finite_univ).trans (by simp [ncard_univ])
  have hkid : ∀ D ∈ 𝒞, ∃ 𝒲, IsTorusFamily 𝒲 ∧ 𝒰' ⊆ 𝒲 ∧
      (∀ U ∈ 𝒲 \ 𝒰', U ⊆ D ∧ IsPolyhedronWith R (Subtype.val '' U)) ∧ (𝒲 \ 𝒰').ncard ≤ R ∧
      ∀ z ∈ D, z ∉ ⋃₀ 𝒲 → IsGeometricAt (⋃₀ 𝒲) z ∧
        IsPolyhedronWith R (closure (Subtype.val '' connectedComponentIn (⋃₀ 𝒲)ᶜ z)) := by
    rintro _ ⟨z, hz, rfl⟩
    have hz' := hmem z hz
    obtain ⟨S', y', hch', ⟨g⟩⟩ := hchild z ⟨hzP z hz.1, hz.2⟩
    refine ih k (Nat.lt_succ_self k) b (n + 1) 𝒰' z _ S' y' (by omega) hins hz' rfl
      (hidx z hz ▸ hQ (idx z hz))
      ((piece_closure_component hc hconn hman hirr htor hins.1 hins.2.1 hins.2.2 hz' rfl
        ).2.2.2.2.2 (insert_nonempty _ _)) hch' ⟨(Homeomorph.setCongr (hclos z hz)).trans g⟩
  choose! 𝒲 hW using hkid
  obtain ⟨hV, hVeq⟩ := isTorusFamily_biUnion hins h𝒞fin
    (fun D hD => by obtain ⟨z, -, rfl⟩ := hD; exact ⟨z, rfl⟩) 𝒲
    fun D hD => ⟨(hW D hD).1, (hW D hD).2.1, fun U hU => ((hW D hD).2.2.1 U hU).1⟩
  set 𝒱 := 𝒰' ∪ ⋃ D ∈ 𝒞, 𝒲 D
  have hnew : 𝒱 \ 𝒰 ⊆ {T₀} ∪ ⋃ D ∈ 𝒞, 𝒲 D \ 𝒰' := by
    rintro U ⟨hU, hUn⟩
    by_cases hU' : U ∈ 𝒰'
    · exact .inl (hU'.resolve_right hUn)
    · obtain ⟨D, hD, hUD⟩ := mem_iUnion₂.1 (hU.resolve_left hU')
      exact .inr (mem_iUnion₂.2 ⟨D, hD, hUD, hU'⟩)
  have hDC : ∀ D ∈ 𝒞, D ⊆ C := by
    rintro _ ⟨z, hz, rfl⟩
    rw [show C = connectedComponentIn (⋃₀ 𝒰)ᶜ z from connectedComponentIn_eq hz.1]
    exact connectedComponentIn_mono _ (compl_subset_compl.2 (sUnion_mono (subset_insert _ _)))
  have hbR : 𝒞.ncard ≠ 0 → R ≤ R₁ := fun h0 => by
    have : R ≤ b * R := Nat.le_mul_of_pos_left R (by omega)
    omega
  refine ⟨𝒱, hV, (subset_insert _ _).trans subset_union_left, fun U hU => ?_, ?_,
    fun z hz hzV => ?_⟩
  · rcases hnew hU with hU' | hU'
    · rw [mem_singleton_iff.1 hU', image_preimage_eq_of_subset (by
        rw [Subtype.range_coe]
        exact (hTP.trans interior_subset).trans
          (hP ▸ closure_minimal (Subtype.coe_image_subset _ _) hc.isClosed))]
      exact ⟨hTC, hTv.mono (iteratedExp_le_iteratedExp
        (by rw [show (c + 12) * (k + 1) = (c + 12) * k + (c + 12) by ring]; omega) le_rfl)⟩
    · obtain ⟨D, hD, hUD⟩ := mem_iUnion₂.1 hU'
      exact ⟨((hW D hD).2.2.1 U hUD).1.trans (hDC D hD),
        ((hW D hD).2.2.1 U hUD).2.mono (hbR (ncard_ne_zero_of_mem hD h𝒞fin))⟩
  · have hfin : (⋃ D ∈ 𝒞, 𝒲 D \ 𝒰').Finite :=
      h𝒞fin.biUnion fun D hD => (hW D hD).1.1.sdiff
    refine (ncard_le_ncard hnew ((finite_singleton T₀).union hfin)).trans
      ((ncard_union_le _ _).trans (le_trans ?_ hbound))
    rw [ncard_singleton]
    refine Nat.add_le_add_left ?_ 1
    calc (⋃ D ∈ 𝒞, 𝒲 D \ 𝒰').ncard
        = (⋃ D ∈ h𝒞fin.toFinset, 𝒲 D \ 𝒰').ncard := by simp
      _ ≤ ∑ D ∈ h𝒞fin.toFinset, (𝒲 D \ 𝒰').ncard := Finset.set_ncard_biUnion_le _ _
      _ ≤ h𝒞fin.toFinset.card * R := by
          refine (Finset.sum_le_card_nsmul _ _ R fun D hD => ?_).trans_eq (smul_eq_mul _ _)
          exact (hW D (h𝒞fin.mem_toFinset.1 hD)).2.2.2.1
      _ ≤ b * R := Nat.mul_le_mul_right R (by rwa [← ncard_eq_toFinset_card _ h𝒞fin])
  · have hzT : z ∉ T₀ := fun h => hzV ⟨T₀, .inl (mem_insert _ _), h⟩
    have hD : connectedComponentIn (⋃₀ 𝒰')ᶜ z ∈ 𝒞 := ⟨z, ⟨hz, hzT⟩, rfl⟩
    have hzD : z ∈ connectedComponentIn (⋃₀ 𝒰')ᶜ z :=
      mem_connectedComponentIn (hmem z ⟨hz, hzT⟩)
    have heqz := hVeq _ hD z hzD hzV
    have hzW : z ∉ ⋃₀ 𝒲 (connectedComponentIn (⋃₀ 𝒰')ᶜ z) := fun ⟨U, hU, hzU⟩ =>
      hzV ⟨U, .inr (mem_biUnion hD hU), hzU⟩
    obtain ⟨hgeo, hpoly⟩ := (hW _ hD).2.2.2.2 z hzD hzW
    refine ⟨?_, heqz ▸ hpoly.mono (hbR (ncard_ne_zero_of_mem hD h𝒞fin))⟩
    unfold IsGeometricAt
    rw [heqz]
    exact hgeo

end LowDimensionalTopology.Tower

end
