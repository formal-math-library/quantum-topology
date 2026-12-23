/-
Competitors of the piece of a sutured manifold, in the sutured manifold.
-/
import Canon.Bridge.Proofs.Surface.ChiMinusDiscs
import Canon.Bridge.Proofs.Sutured.NotTaut.Basic
import Canon.Bridge.Proofs.Sutured.PieceBridge.DiscPart
import Canon.Lemmas.Manifold.HalfSpaceBoundaryPaths
import Canon.Other.Proofs.Lemmas.Manifold.Boundary.Sum
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LevelTopology

/-!
# Competitors in the sutured manifold

A competitor of the piece, read in the sutured manifold, is the zero level of a sided height
without sphere components.  Each of its disc components has a suture as rim, so with
incompressible `R(γ)` it makes the component of each side at that suture a disc, a different one
for different discs.

## Main results

* `Sutured.SuturedManifold.IsPieceModel.isSidedHeight_comp`: the sided height.
* `Sutured.SuturedManifold.IsPieceModel.exists_levelHomeomorph_comp`: its zero level.
* `Sutured.SuturedManifold.IsPieceModel.ncard_discComponents_le`: no more discs than in a side.
-/

open scoped Manifold ContDiff
open Set Filter Function Metric Topology

noncomputable section

namespace Sutured.SuturedManifold.IsPieceModel

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {N : Type} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {P : Canon.Sutured.Piece N} {e : M → N}
  {g : N → ℝ}

/-- The differential of the identification is onto. -/
theorem surjective_mfderiv (hm : γ.IsPieceModel P e) (x : M) :
    Surjective (mfderiv (𝓡∂ 3) (𝓡 3) e x) := by
  have h : Injective (mfderiv (𝓡∂ 3) (𝓡 3) e x).toLinearMap := hm.injective_mfderiv x
  have : FiniteDimensional ℝ (TangentSpace (𝓡∂ 3) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 3)))
  have : FiniteDimensional ℝ (TangentSpace (𝓡 3) (e x)) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 3)))
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).1 h

/-- A boundary point goes to the edge, and only such points do. -/
theorem mem_edge_iff (hm : γ.IsPieceModel P e) (x : M) :
    e x ∈ P.edge ↔ x ∈ (𝓡∂ 3).boundary M := by
  rw [← hm.image_boundary, hm.isEmbedding.injective.mem_set_image]

/-- A competitor is a sided height in the sutured manifold. -/
theorem isSidedHeight_comp (hm : γ.IsPieceModel P e) (hg : P.IsCompetitor g) :
    NotTaut.IsSidedHeight γ (g ∘ e) where
  contMDiff := hg.contMDiff.comp hm.contMDiff
  neg_of_mem x hx := by
    have hb := (hm.mem_edge_iff x).2 (γ.boundary_eq.superset (Or.inl (Or.inl (Or.inr hx))))
    have hs := hm.sign_le_neg_one x hx
    exact lt_of_le_of_ne (not_lt.1 fun h => absurd ((hg.pos_iff _ hb).1 h) (by linarith))
      fun h => absurd ((hg.zero_iff _ hb).1 h) (by linarith)
  pos_of_mem x hx := by
    have hb := (hm.mem_edge_iff x).2 (γ.boundary_eq.superset (Or.inl (Or.inl (Or.inl hx))))
    exact (hg.pos_iff _ hb).2 (zero_lt_one.trans_le (hm.one_le_sign x hx))
  regular x hx := by
    have hed : MDifferentiableAt (𝓡∂ 3) (𝓡 3) e x := (hm.contMDiff x).mdifferentiableAt (by simp)
    have hgd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g (e x) :=
      (hg.contMDiff _).mdifferentiableAt (by simp)
    have hchain := mfderiv_comp x hgd hed
    by_cases hb : x ∈ (𝓡∂ 3).boundary M
    · have hh : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) P.height (e x) :=
        (P.isCompactSide.contMDiff _).mdifferentiableAt (by simp)
      obtain ⟨w, hw⟩ := hg.transverse (e x) ((hm.mem_edge_iff x).2 hb) hx ((0 : ℝ), (1 : ℝ))
      obtain ⟨v, rfl⟩ := hm.surjective_mfderiv x w
      have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, g y)) (e x) :=
        ((P.isCompactSide.contMDiff.prodMk_space hg.contMDiff) _).mdifferentiableAt (by simp)
      have h1 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) P.height (e x) ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, g y)) (e x))) :=
        HasMFDerivAt.comp (e x) (g := Prod.fst) (f := fun y => (P.height y, g y))
          (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.hasMFDerivAt hd.hasMFDerivAt
      have h2 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) g (e x) ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, g y)) (e x))) :=
        HasMFDerivAt.comp (e x) (g := Prod.snd) (f := fun y => (P.height y, g y))
          (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.hasMFDerivAt hd.hasMFDerivAt
      have hw1 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height (e x) (mfderiv (𝓡∂ 3) (𝓡 3) e x v) = (0 : ℝ) := by
        rw [h1.mfderiv]; exact congrArg Prod.fst hw
      have hw2 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g (e x) (mfderiv (𝓡∂ 3) (𝓡 3) e x v) = (1 : ℝ) := by
        rw [h2.mfderiv]; exact congrArg Prod.snd hw
      refine ⟨v, fun _ => ?_, ?_⟩
      · -- the height is constant on the boundary, so its differential is a multiple of `v 0`
        let φ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (P.height ∘ e) x
        have hφ : φ = (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height (e x)).comp
            (mfderiv (𝓡∂ 3) (𝓡 3) e x) := mfderiv_comp x hh hed
        have hker : ∀ u : EuclideanSpace ℝ (Fin 3), u 0 = 0 → φ u = 0 := fun u hu =>
          Manifold.HalfSpace.mfderiv_eq_zero_of_const_on_boundary hb (hh.comp x hed)
            (Eventually.of_forall fun w hw => by
              show P.height (e w) = P.height (e x)
              rw [show P.height (e w) = 0 from (hm.mem_edge_iff w).2 hw,
                show P.height (e x) = 0 from (hm.mem_edge_iff x).2 hb]) hu
        let u₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
        have hsplit : ∀ u : EuclideanSpace ℝ (Fin 3), φ u = u 0 * φ u₀ := fun u => by
          have h := hker (u - u 0 • u₀) (by simp [u₀])
          rwa [map_sub, map_smul, sub_eq_zero, smul_eq_mul] at h
        have hne : φ u₀ ≠ 0 := fun h0 =>
          P.isCompactSide.regular (e x) ((hm.mem_edge_iff x).2 hb) <| by
            ext w
            obtain ⟨u, rfl⟩ := hm.surjective_mfderiv x w
            have hu : φ u = 0 := (hsplit u).trans (by rw [h0, mul_zero])
            rw [hφ] at hu
            exact hu
        have hv : φ v = 0 := by rw [hφ]; exact hw1
        exact (mul_eq_zero.1 ((hsplit v).symm.trans hv)).resolve_right hne
      · rw [hchain]
        exact fun h => one_ne_zero (α := ℝ) (hw2.symm.trans h)
    · have hside : 0 ≤ P.height (e x) := hm.range_eq.subset (mem_range_self x)
      obtain ⟨w, hw⟩ : ∃ w, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g (e x) w ≠ 0 := by
        by_contra! h
        exact hg.regular (e x) hside hx (ContinuousLinearMap.ext h)
      obtain ⟨v, rfl⟩ := hm.surjective_mfderiv x w
      exact ⟨v, fun h => absurd h hb, by rw [hchain]; exact hw⟩

/-- The zero level of the height of a competitor is the competitor, and no component of it is a
sphere. -/
theorem exists_levelHomeomorph_comp [T2Space N] (hm : γ.IsPieceModel P e)
    (hg : P.IsCompetitor g) :
    ∃ _ : ↥((g ∘ e) ⁻¹' {0}) ≃ₜ ↥(P.side ∩ g ⁻¹' {0}),
      ∀ x : ↥((g ∘ e) ⁻¹' {0}),
        IsEmpty (connectedComponent x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  let F : ↥((g ∘ e) ⁻¹' {0}) → ↥(P.side ∩ g ⁻¹' {0}) := fun x =>
    ⟨e x, hm.range_eq.subset (mem_range_self _), x.2⟩
  have hFc : Continuous F := (hm.contMDiff.continuous.comp continuous_subtype_val).subtype_mk _
  have hF : Bijective F := ⟨fun x y h =>
    Subtype.ext (hm.isEmbedding.injective (congrArg Subtype.val h)), fun n => by
    obtain ⟨x, hx⟩ := hm.range_eq.superset n.2.1
    exact ⟨⟨x, show g (e x) = 0 from hx ▸ n.2.2⟩, Subtype.ext hx⟩⟩
  have : CompactSpace ↥((g ∘ e) ⁻¹' {0}) := isCompact_iff_compactSpace.1
    (isClosed_singleton.preimage (hg.contMDiff.comp hm.contMDiff).continuous).isCompact
  let η := (show Continuous (Equiv.ofBijective F hF) from hFc).homeoOfEquivCompactToT2
  refine ⟨η, fun x => ⟨fun φ => (hg.not_sphere _ (η x).2).false ?_⟩⟩
  refine (Homeomorph.setCongr (connectedComponentIn_eq_image (η x).2)).trans
    ((IsEmbedding.subtypeVal.homeomorphImage _).symm.trans ?_)
  refine ((Homeomorph.setCongr (?_ : η '' connectedComponent x = connectedComponent (η x))).symm
    |>.trans (η.image _).symm).trans φ
  refine (η.continuous.image_connectedComponent_subset x).antisymm fun y hy => ?_
  have h := η.symm.continuous.image_connectedComponent_subset (η x) (mem_image_of_mem _ hy)
  rw [η.symm_apply_apply] at h
  exact ⟨_, h, η.apply_symm_apply y⟩

variable [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N]

/-- With incompressible `R(γ)` a competitor has no more discs than each of `R₊` and `R₋`. -/
theorem ncard_discComponents_le (hm : γ.IsPieceModel P e) (hT : γ.tori = ∅)
    (hI : Manifold3.IsLoopIncompressible γ.surfaceR) {R : Set M} {a : ℝ}
    (hs : γ.IsSideOfPiece P e R a) (hRc : IsClosed (γ.surfaceR \ R))
    (hfin : (Surface.discComponents R).Finite) (hg : P.IsCompetitor g) :
    (Surface.discComponents ↥((g ∘ e) ⁻¹' {0})).ncard ≤ (Surface.discComponents R).ncard := by
  classical
  set S : Set M := (g ∘ e) ⁻¹' {0}
  have hS := (hm.isSidedHeight_comp hg).toIsRegularHeight.isSmoothTwoSidedSurface
  have := hS.locallyConnectedSpace
  have hrange : ∀ x ∈ (𝓡∂ 3).boundary M, x ∈ S ↔ ∃ i, x ∈ range (γ.suture i) := fun x hx => by
    have hb := (hm.mem_edge_iff x).2 hx
    refine (hg.zero_iff _ hb).trans ⟨fun h => ?_, fun ⟨i, z, hz⟩ => ?_⟩
    · obtain ⟨i, z, hz⟩ := mem_iUnion.1 ((hm.sutures_eq hT).subset ⟨hb, h⟩)
      exact ⟨i, z, hm.isEmbedding.injective hz⟩
    · exact ((hm.sutures_eq hT).superset (mem_iUnion.2 ⟨i, z, congrArg e hz⟩)).2
  have hclo : ∀ i, IsCompact (range (γ.suture i)) := fun i =>
    isCompact_range ((γ.collar i).contMDiff.continuous.comp (.prodMk_left (0 : ℝ)))
  have hdisj : ∀ {i j}, i ≠ j → Disjoint (range (γ.suture i)) (range (γ.suture j)) :=
    fun {i j} h => (γ.collar_disjoint h).mono (range_comp_subset_range (fun z => (z, (0 : ℝ))) _)
      (range_comp_subset_range (fun z => (z, (0 : ℝ))) _)
  -- the disc of the side at a disc of the level
  have key : ∀ Z ∈ Surface.discComponents S, ∃ (i : Fin γ.numAnnuli) (x : R),
      (∃ v, (x : M) = γ.collar i (v, a)) ∧
      connectedComponent x ∈ Surface.discComponents R ∧
      (∀ j v, ∀ h : γ.collar j (v, a) ∈ R, ⟨_, h⟩ ∈ connectedComponent x → j = i) ∧
      ∀ v, ∃ h : γ.suture i v ∈ S, (⟨_, h⟩ : S) ∈ Z := by
    rintro Z ⟨s, rfl, ⟨ψ⟩⟩
    let k : closedBall (0 : ℂ) 1 → M := fun z => ((ψ.symm z : S) : M)
    have hk : IsEmbedding k :=
      (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).comp ψ.symm.isEmbedding
    have hkb : ∀ z, k z ∈ (𝓡∂ 3).boundary M ↔ ‖(z : ℂ)‖ = 1 := fun z => by
      rw [← Canon.manifoldBoundary_eq_boundary, ← hS.mem_boundary_iff (ψ.symm z : S),
        Canon.mem_manifoldBoundary_iff_of_isOpenEmbedding
          isOpen_connectedComponent.isOpenEmbedding_subtypeVal,
        ← Canon.image_manifoldBoundary ψ.symm, ψ.symm.injective.mem_set_image,
        Canon.mem_manifoldBoundary_closedDisc_iff]
    have hkS : ∀ z, k z ∈ S := fun z => (ψ.symm z : S).2
    let z₁ : closedBall (0 : ℂ) 1 := ⟨1, by simp⟩
    obtain ⟨i, hi⟩ := (hrange _ ((hkb z₁).2 (by simp [z₁]))).1 (hkS z₁)
    have hcirc : IsPreconnected (k '' {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1}) := by
      refine IsPreconnected.image ?_ _ hk.continuous.continuousOn
      rw [← IsEmbedding.subtypeVal.isInducing.isPreconnected_image,
        show Subtype.val '' {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} = sphere (0 : ℂ) 1 from
          Set.ext fun w => ⟨fun ⟨z, hz, e⟩ => e ▸ mem_sphere_zero_iff_norm.2 hz,
            fun hw => ⟨⟨w, sphere_subset_closedBall hw⟩, mem_sphere_zero_iff_norm.1 hw, rfl⟩⟩]
      exact isPreconnected_sphere (by simp [Complex.rank_real_complex]) 0 1
    have hsub : k '' {z | ‖(z : ℂ)‖ = 1} ⊆ range (γ.suture i) := by
      rintro _ ⟨z, hz, rfl⟩
      by_contra hzi
      obtain ⟨j, hj⟩ := (hrange _ ((hkb z).2 hz)).1 (hkS z)
      obtain ⟨y, -, hy, hy'⟩ := isPreconnected_closed_iff.1 hcirc (range (γ.suture i))
        (⋃ j ∈ {j | j ≠ i}, range (γ.suture j)) (hclo i).isClosed
        (isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ => (hclo j).isClosed)
        (fun y hy => by
          obtain ⟨z', hz', rfl⟩ := hy
          obtain ⟨j', hj'⟩ := (hrange _ ((hkb z').2 hz')).1 (hkS z')
          by_cases h : j' = i
          · exact Or.inl (h ▸ hj')
          · exact Or.inr (mem_iUnion₂.2 ⟨j', h, hj'⟩))
        ⟨k z₁, mem_image_of_mem k (by simp [z₁] : ‖(z₁ : ℂ)‖ = 1), hi⟩
        ⟨k z, mem_image_of_mem k hz, mem_iUnion₂.2 ⟨j, fun h => hzi (h ▸ hj), hj⟩⟩
      obtain ⟨j', hj', hy''⟩ := mem_iUnion₂.1 hy'
      exact disjoint_left.1 (hdisj hj') hy'' hy
    have hbd : ∀ v, γ.suture i v ∈ (𝓡∂ 3).boundary M := fun v =>
      γ.collar_subset i (mem_range_self _)
    have hin : ∀ v, γ.suture i v ∈ S := fun v => (hrange _ (hbd v)).2 ⟨i, v, rfl⟩
    have hZ : ∀ v, (⟨_, hin v⟩ : S) ∈ connectedComponent s := by
      have hpre : IsPreconnected (range fun v => (⟨_, hin v⟩ : S)) := isPreconnected_range
        (((γ.collar i).contMDiff.continuous.comp (.prodMk_left (0 : ℝ))).subtype_mk _)
      obtain ⟨v₁, hv₁⟩ := hi
      have hmem : (⟨_, hin v₁⟩ : S) ∈ connectedComponent s := by
        rw [show (⟨_, hin v₁⟩ : S) = ψ.symm z₁ from Subtype.ext hv₁]
        exact (ψ.symm z₁).2
      intro v
      exact connectedComponent_eq hmem ▸
        hpre.subset_connectedComponent (mem_range_self v₁) (mem_range_self v)
    have hki : k '' {z | ‖(z : ℂ)‖ = 1} = range (γ.suture i) := by
      refine subset_antisymm hsub ?_
      rintro _ ⟨v, rfl⟩
      have hk' : k (ψ ⟨_, hZ v⟩) = γ.suture i v := by simp [k]
      exact ⟨_, (hkb _).1 (hk'.symm ▸ hbd v), hk'⟩
    obtain ⟨x, hx, hdisc, huniq⟩ := hm.sideComponent_of_suture_disc hI hs hRc hk hkb hki
    exact ⟨i, x, hx, ⟨x, rfl, hdisc⟩, huniq, fun v => ⟨hin v, hZ v⟩⟩
  rcases (Surface.discComponents S).eq_empty_or_nonempty with hnil | ⟨Z₀, hZ₀⟩
  · simp [hnil]
  obtain ⟨i₀, x₀, -⟩ := key Z₀ hZ₀
  have : Nonempty (Fin γ.numAnnuli) := ⟨i₀⟩
  have : Nonempty R := ⟨x₀⟩
  choose! i x hx hD huniq hin using key
  refine ncard_le_ncard_of_injOn (fun Z => connectedComponent (x Z)) (fun Z hZ => hD Z hZ)
    (fun Z hZ Z' hZ' heq => ?_) hfin
  obtain ⟨v, hv⟩ := hx Z' hZ'
  have hmem : γ.collar (i Z') (v, a) ∈ R := hv ▸ (x Z').2
  have hii : i Z' = i Z := huniq Z hZ (i Z') v hmem (by
    rw [show connectedComponent (x Z) = connectedComponent (x Z') from heq,
      show (⟨_, hmem⟩ : R) = x Z' from Subtype.ext hv.symm]
    exact mem_connectedComponent)
  obtain ⟨h₁, hm₁⟩ := hin Z hZ 1
  obtain ⟨h₂, hm₂⟩ := hin Z' hZ' 1
  obtain ⟨s, rfl, -⟩ := hZ
  obtain ⟨s', rfl, -⟩ := hZ'
  refine (connectedComponent_eq hm₁).trans ((congrArg connectedComponent ?_).trans
    (connectedComponent_eq hm₂).symm)
  exact Subtype.ext (congrArg (fun j => γ.suture j 1) hii.symm)

end Sutured.SuturedManifold.IsPieceModel
