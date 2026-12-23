/-
Two claspers of a cobordism in one piece.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Transfer.Transport
import Canon.Lemmas.Clasper.RestrictOpens
import Canon.Lemmas.Clasper.StackedTrees
import Canon.Lemmas.Clasper.SurgeryFamilyIndependence
import Canon.Lemmas.FiniteTypeFoundations.Topology.DisjointSurgeries
import Canon.Lemmas.FiniteTypeFoundations.Topology.SmoothPiece
import Canon.Lemmas.TopManifold.Boundary
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.Atlas
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.RelativeDiffeomorph

/-!
# Two claspers in one piece

Two claspers in two pieces of a cobordism need not be smooth for one smooth structure.  The
structure of the first piece extends near both claspers, and a compactly supported homeomorphism
of the second piece makes the second clasper smooth for it without changing its surgery.

## Main results

* `FiniteTypeFoundations.Cobordism.exists_clasper_of_localDiffeomorph`: a clasper moved to
  another piece.
* `FiniteTypeFoundations.Cobordism.IsYkSurgery.exists_common_piece`: two claspers in one piece.
-/

open Set Metric Topology TopManifold TopologicalSpace Clasper
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.Cobordism

open FiniteTypeFoundations.LocalDegree

variable {g f : ℕ} {M : Cobordism g f}

/-- A self-homeomorphism which fixes the parametrised boundary preserves the orientation. -/
theorem preservesOn_self (F : M.carrier ≃ₜ M.carrier) (hF : ∀ p, F (M.param p) = M.param p) :
    M.orientation.PreservesOn M.orientation F univ :=
  haveI := M.compactSpace
  haveI := M.connectedSpace
  FiniteTypeFoundations.preservesOn_of_param M.isTopologicalManifold M.isTopologicalManifold
    M.preservesBoundaryOrientation M.preservesBoundaryOrientation F hF

/-- An open part of a piece, as a piece. -/
def InteriorPiece.openPart (P : M.InteriorPiece) (U : Opens P.space.carrier) : M.InteriorPiece :=
  P.push isOpen_univ (φ := Homeomorph.refl M.carrier)
    ((Homeomorph.refl M.carrier).isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal)
    (preservesOn_self (Homeomorph.refl M.carrier) fun _ => rfl) U fun _ _ => trivial

/-- A piece moved by a self-homeomorphism of the cobordism which fixes the parametrisation. -/
def InteriorPiece.moved (P : M.InteriorPiece) (Φ : M.carrier ≃ₜ M.carrier)
    (hΦ : ∀ p, Φ (M.param p) = M.param p) : M.InteriorPiece :=
  haveI hM := M.isTopologicalManifold
  haveI hi := hM.isOpen_manifoldInterior
  haveI hemb : IsOpenEmbedding ((manifoldInterior 3 M.carrier).domRestrict Φ) :=
    Φ.isOpenEmbedding.comp hi.isOpenEmbedding_subtypeVal
  P.comp (N := M) hemb ((preservesOn_iff hM hM hi hemb).2 fun x _ hx =>
    (preservesOn_iff hM hM isOpen_univ
      (Φ.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal)).1
        (preservesOn_self Φ hΦ) x trivial hx)

/-- A moved piece carries the same surgeries. -/
theorem IsSurgeryAlong.moved {ι : Type} {P : M.InteriorPiece}
    {κ : ι → ℝ × ℂ → P.space.carrier} {N : Cobordism g f} (h : M.IsSurgeryAlong P κ N)
    (Φ : M.carrier ≃ₜ M.carrier) (hΦ : ∀ p, Φ (M.param p) = M.param p) :
    M.IsSurgeryAlong (P.moved Φ hΦ) κ N :=
  IsSurgeryRelBoundary.transport h Φ (Homeomorph.refl _) fun z => ⟨z, (hΦ z).symm, rfl⟩

/-- **A clasper moved to another piece** along a local diffeomorphism over the cobordism. -/
theorem exists_clasper_of_localDiffeomorph {P R : M.InteriorPiece} (O : Opens P.space.carrier)
    (h : O → R.space.carrier) (hh : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ h)
    (hv : ∀ x : O, R.map (h x) = P.map x)
    {G : GraphClasper P.space.orientation (∅ : Set P.space.carrier)} (hc : IsConnected G.carrier)
    (ha : G.IsAllowable) {U : Set P.space.carrier}
    {κ : Fin G.numEdges × Bool → ℝ × ℂ → P.space.carrier} (hκ : G.IsSurgeryTube U κ)
    (hUO : U ⊆ O) :
    ∃ G₁ : GraphClasper R.space.orientation (∅ : Set R.space.carrier),
      IsConnected G₁.carrier ∧ G₁.IsAllowable ∧ G₁.numNodes = G.numNodes ∧
      ∃ (U₁ : Set R.space.carrier) (κ₁ : Fin G₁.numEdges × Bool → ℝ × ℂ → R.space.carrier),
        G₁.IsSurgeryTube U₁ κ₁ ∧
          ∀ N, M.IsSurgeryAlong P κ N → M.IsSurgeryAlong R κ₁ N := by
  have : IsManifold (𝓡 3) 1 P.space.carrier := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold (𝓡 3) 1 R.space.carrier := IsManifold.of_le (n := ∞) (by simp)
  have : Nonempty O := hc.nonempty.elim fun w hw => ⟨⟨w, hUO (hκ.carrier_subset_tube hw)⟩⟩
  let G₀ := G.restrictOpens O (hκ.exists_isAtlas_of_subset hUO)
  have hinj : Function.Injective h := fun x y e =>
    Subtype.ext (P.isOrientedPiece.1.injective (by rw [← hv, ← hv, e]))
  have hor : (P.space.orientation.restrictOpens O).Preserves R.space.orientation h := fun x =>
    R.isOrientedPiece.preservesAt M.isTopologicalManifold (P.openPart O).isOrientedPiece (hh x)
      (Filter.Eventually.of_forall hv)
  have hint : ∀ x, h x ∈ (𝓡 3).interior R.space.carrier := fun x => by
    rw [ModelWithCorners.interior_eq_univ]; trivial
  let G₁ := G₀.map R.space.orientation ∅ h hh.contMDiff hinj hor hint fun _ => Iff.rfl
  have hc₁ : IsConnected G₁.carrier := by
    have e : G₁.carrier = h '' G₀.carrier := by
      simp only [GraphClasper.carrier, image_union, image_iUnion]
      rfl
    have hc₀ : IsConnected G₀.carrier := by
      rw [GraphClasper.carrier_restrictOpens]
      exact hc.preimage_of_isOpenMap Subtype.val_injective O.isOpen.isOpenMap_subtype_val
        fun y hy => ⟨⟨y, hUO (hκ.carrier_subset_tube hy)⟩, rfl⟩
    exact e ▸ hc₀.image _ hh.contMDiff.continuous.continuousOn
  refine ⟨G₁, hc₁, (GraphClasper.isAllowable_iff_of_connected hc₁).2
    ((GraphClasper.isAllowable_iff_of_connected hc).1 ha), rfl, _,
    fun i => h ∘ opensLift O (κ i), GraphClasper.IsSurgeryTube.map hh.contMDiff hinj hor hint
      (fun _ => Iff.rfl) (hκ.restrictOpens hUO), fun N hN => ?_⟩
  exact hN.congr fun i q hq => (hv _).trans (congrArg P.map
    (coe_opensLift (hUO (hκ.apply_mem i q.1 (mem_ball_zero_iff.1 hq.2).le))))

/-- A homeomorphism onto a manifold becomes regular on a given compact set after composition
with a compactly supported homeomorphism. -/
theorem exists_regular_on_compact {A B : Type*} [TopologicalSpace A] [T2Space A]
    [ChartedSpace Space A] [IsManifold (𝓡 3) ∞ A] [TopologicalSpace B] [ChartedSpace Space B]
    [IsManifold (𝓡 3) ∞ B] (F : A ≃ₜ B) {C : Set A} (hC : IsCompact C) :
    ∃ (T : A ≃ₜ A) (K : Set A), IsCompact K ∧ (∀ x ∉ K, T x = x) ∧
      C ⊆ Canon.Smoothing.regularSet (T.trans F) := by
  classical
  choose ι hι hιd hι0 using fun x : A => Canon.Smoothing.exists_isOpenEmbedding_apply_zero x
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover (fun x => ι x '' ball 0 (1 / 2))
    (fun x => (hι x).isOpenMap _ isOpen_ball)
    fun x _ => mem_iUnion.2 ⟨x, 0, mem_ball_self (by norm_num), hι0 x⟩
  suffices key : ∀ t : Finset A, ∃ (T : A ≃ₜ A) (K : Set A), IsCompact K ∧
      (∀ x ∉ K, T x = x) ∧
      ⋃ x ∈ t, ι x '' closedBall 0 (1 / 2) ⊆ Canon.Smoothing.regularSet (T.trans F) by
    obtain ⟨T, K, hK, hT, hreg⟩ := key t
    exact ⟨T, K, hK, hT, fun x hx => hreg ((biUnion_mono Subset.rfl fun y _ =>
      image_mono ball_subset_closedBall) (ht hx))⟩
  intro t
  induction t using Finset.induction_on with
  | empty => exact ⟨Homeomorph.refl A, ∅, isCompact_empty, fun _ _ => rfl, by simp⟩
  | @insert a t _ ih =>
    obtain ⟨T, K, hK, hT, hreg⟩ := ih
    obtain ⟨T', -, -, -, hT', -, hreg'⟩ := Canon.Smoothing.exists_regular_union (hι a) (hιd a)
      (T.trans F) (t.finite_toSet.isClosed_biUnion fun x _ =>
        ((isCompact_closedBall _ _).image (hι x).continuous).isClosed) hreg
      (show (1 / 2 : ℝ) < 1 by norm_num)
    refine ⟨T'.trans T, ι a '' closedBall 0 1 ∪ K,
      ((isCompact_closedBall _ _).image (hι a).continuous).union hK, fun x hx => ?_, ?_⟩
    · simp only [mem_union, not_or] at hx
      rw [Homeomorph.trans_apply, hT' x hx.1, hT x hx.2]
    · rw [Finset.set_biUnion_insert, union_comm]
      exact hreg'

variable {k m : ℕ} {N L : Cobordism g f}

/-- **Two claspers in one piece**: two surgeries of one cobordism are surgeries along claspers of
one piece. -/
theorem IsYkSurgery.exists_common_piece (hN : M.IsYkSurgery k N) (hL : M.IsYkSurgery m L) :
    ∃ (R : M.InteriorPiece) (G₁ G₂ : GraphClasper R.space.orientation (∅ : Set R.space.carrier)),
      (IsConnected G₁.carrier ∧ G₁.IsAllowable ∧ G₁.numNodes = k ∧
        ∃ U κ, G₁.IsSurgeryTube U κ ∧ M.IsSurgeryAlong R κ N) ∧
      IsConnected G₂.carrier ∧ G₂.IsAllowable ∧ G₂.numNodes = m ∧
        ∃ U κ, G₂.IsSurgeryTube U κ ∧ M.IsSurgeryAlong R κ L := by
  obtain ⟨P, G, hc, ha, hk, U, κ, hκ, hs⟩ := hN
  obtain ⟨Q, G', hc', ha', hm, U', κ', hκ', hs'⟩ := hL
  have hM := M.isTopologicalManifold
  have := hM.t2Space
  have := hM.secondCountableTopology
  have : IsManifold (𝓡 3) 1 P.space.carrier := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold (𝓡 3) 1 Q.space.carrier := IsManifold.of_le (n := ∞) (by simp)
  have hP := P.isOrientedPiece.1
  have hQ := Q.isOrientedPiece.1
  -- the smooth neighbourhood of the two claspers
  obtain ⟨W, cs, hmfd, hCW, V, gV, hV, hgV, hgVd⟩ :=
    Canon.Smoothing.exists_smoothNeighbourhood Canon.Smoothing.handleStraightens hP
      (K := G.carrier) G.isCompact_carrier
      ((G.isCompact_carrier.image hP.continuous).union (G'.isCompact_carrier.image hQ.continuous))
      fun x hx => (hM.2.2 x).resolve_right fun ⟨_, hb⟩ => by
        rcases hx with ⟨y, -, rfl⟩ | ⟨y, -, rfl⟩
        · exact P.map_mem_interior y hb
        · exact Q.map_mem_interior y hb
  have hWi : (W : Set M.carrier) ⊆ manifoldInterior 3 M.carrier := fun x hx _ =>
    notMem_boundary_of_mem_source ((W.openPartialHomeomorphSubtypeCoe ⟨⟨x, hx⟩⟩).symm.trans
      (chartAt Space (⟨x, hx⟩ : W))) ⟨by simpa using hx, by
        rw [mem_preimage]
        convert mem_chart_source Space (⟨x, hx⟩ : W) using 1
        exact (W.openPartialHomeomorphSubtypeCoe ⟨⟨x, hx⟩⟩).left_inv (x := ⟨x, hx⟩) trivial⟩
  obtain ⟨oW, hoW⟩ := exists_isOrientedPiece_subtype hM W hWi
  let R : M.InteriorPiece :=
    { space := { carrier := W, orientation := oW }
      map := Subtype.val
      isOrientedPiece := hoW }
  -- the first clasper
  obtain ⟨U₀, κ₀, hκ₀, hU₀⟩ := hκ.exists_isSurgeryTube_subset V.isOpen hV
  obtain ⟨G₁, hc₁, ha₁, hn₁, U₁, κ₁, hκ₁, hN₁⟩ := exists_clasper_of_localDiffeomorph (R := R) V
    gV hgVd hgV hc ha hκ₀ (hU₀.trans inter_subset_left)
  -- the second piece near its clasper, made smooth
  let VQ : Opens Q.space.carrier := ⟨Q.map ⁻¹' W, W.isOpen.preimage hQ.continuous⟩
  let W₂ : Opens W := ⟨Subtype.val ⁻¹' range Q.map,
    hQ.isOpen_range.preimage continuous_subtype_val⟩
  let e : VQ → W₂ := fun x => ⟨⟨Q.map x, x.2⟩, (x : Q.space.carrier), rfl⟩
  have he : IsOpenEmbedding e := by
    refine .of_comp _ W₂.isOpen.isOpenEmbedding_subtypeVal (.of_comp _
      W.isOpen.isOpenEmbedding_subtypeVal ?_)
    exact hQ.comp VQ.isOpen.isOpenEmbedding_subtypeVal
  let F : VQ ≃ₜ W₂ := he.isEmbedding.toHomeomorphOfSurjective fun ⟨⟨y, hyW⟩, z, hz⟩ =>
    ⟨⟨z, show Q.map z ∈ (W : Set M.carrier) from (hz : Q.map z = y) ▸ hyW⟩,
      Subtype.ext (Subtype.ext hz)⟩
  have hsub : G'.carrier ⊆ (VQ : Set Q.space.carrier) :=
    fun x hx => hCW (.inr (mem_image_of_mem _ hx))
  have hC₂ : IsCompact (Subtype.val ⁻¹' G'.carrier : Set VQ) :=
    VQ.isOpen.isOpenEmbedding_subtypeVal.isInducing.isCompact_preimage' G'.isCompact_carrier
      fun x hx => ⟨⟨x, hsub hx⟩, rfl⟩
  obtain ⟨T, K, hK, hTK, hreg⟩ := exists_regular_on_compact F hC₂
  obtain ⟨Φ, hΦ, -, hΦm⟩ := (Q.openPart VQ).exists_homeomorph_extend T hK hTK
  -- the moved piece
  let Q' : M.InteriorPiece := Q.moved Φ hΦm
  let S : Opens VQ := ⟨Canon.Smoothing.regularSet (T.trans F),
    Canon.Smoothing.isOpen_regularSet _⟩
  let O : Opens Q.space.carrier := ⟨Subtype.val '' (S : Set VQ),
    VQ.isOpen.isOpenMap_subtype_val _ S.isOpen⟩
  have hOV : ∀ x : O, (x : Q.space.carrier) ∈ VQ := fun x => by
    obtain ⟨y, -, hy⟩ := x.2
    exact hy ▸ y.2
  have hOS : ∀ x : O, (⟨x, hOV x⟩ : VQ) ∈ S := fun x => by
    obtain ⟨y, hy, hyx⟩ := x.2
    rwa [show (⟨x, hOV x⟩ : VQ) = y from Subtype.ext hyx.symm]
  let h : O → W := fun x => ((T.trans F) ⟨x, hOV x⟩ : W₂)
  have hd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ h := fun x => by
    have h₁ : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (fun y : O => (⟨y, hOV y⟩ : VQ)) x :=
      (VQ.isLocalDiffeomorph_val _).of_comp (continuous_subtype_val.subtype_mk _).continuousAt
        (O.isLocalDiffeomorph_val x)
    exact (h₁.comp (K := 𝓡 3) (P := W₂) (hOS x)).comp (K := 𝓡 3) (P := W)
      (W₂.isLocalDiffeomorph_val _)
  have hcsub : G'.carrier ⊆ (O : Set Q.space.carrier) := fun x hx =>
    ⟨⟨x, hsub hx⟩, hreg hx, rfl⟩
  obtain ⟨U₀', κ₀', hκ₀', hU₀'⟩ := hκ'.exists_isSurgeryTube_subset O.isOpen hcsub
  obtain ⟨G₂, hc₂, ha₂, hn₂, U₂, κ₂, hκ₂, hL₂⟩ := exists_clasper_of_localDiffeomorph (P := Q')
    (R := R) O h hd (fun x => (hΦ (⟨x.1, hOV x⟩ : VQ)).symm) hc' ha' hκ₀' (hU₀'.trans inter_subset_left)
  refine ⟨R, G₁, G₂, ⟨hc₁, ha₁, hn₁.trans hk, U₁, κ₁, hκ₁, hN₁ _ (hs.of_isSurgeryTube hκ hκ₀)⟩,
    hc₂, ha₂, hn₂.trans hm, U₂, κ₂, hκ₂, hL₂ _ ((hs'.of_isSurgeryTube hκ' hκ₀').moved Φ hΦm)⟩

end FiniteTypeFoundations.Cobordism

end
